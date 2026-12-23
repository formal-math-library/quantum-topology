/-
Stabilisations of converging stable curves.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.Point
import Canon.Lemmas.GromovWitten.Tangent.ForgetCoordinate
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfDeformation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# Stabilisations of converging curves

When stable curves converge by maps then, along a subsequence, their stabilisations after the last
mark is forgotten converge by maps which follow the given ones, and the places of the last marks
converge.

## Main definitions

* `GromovWitten.Follows`: maps of the stabilised curves which follow maps of the curves.

## Main results

* `GromovWitten.exists_follows`: the stabilisations converge.
-/

open Filter Function Set Topology StableMappingClass.Moduli RiemannSurface
open StableMappingClass.Recon (twoPieces)
open FurtherTheory.DeligneMumford (pointSection)
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- **Curves whose classes converge** converge by maps. -/
theorem exists_isNearLimit_of_tendsto_mk {g n : ℕ} {C : StableNodalCurve g n}
    {D : ℕ → StableNodalCurve g n} (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop
      (𝓝 (StableNodalCurve.Moduli.mk C))) : ∃ h, IsNearLimit C D h := by
  have := C.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  obtain ⟨h, hh, -⟩ := CoverDiscs.exists_seq_isNearlyWithinBy hz (D := D) (P := fun _ _ => True)
    fun r hr ε hε => by
      have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
      filter_upwards [tendsto_mk_iff.1 hD (core z r) ε (isClosed_core fun s =>
        Metric.ball_subset_closedBall.trans
          ((Metric.closedBall_subset_closedBall hr1).trans (hz.1 s).2.2.2)).isCompact
        (disjoint_left.2 fun x hx hb => by
          obtain ⟨l, b, rfl⟩ := exists_branch_eq hb
          refine hx (.inl (l, b)) ⟨0, Metric.mem_ball_self hr.1, ?_⟩
          rw [← (hz.1 (.inl (l, b))).2.2.1, (z (.inl (l, b))).left_inv (hz.1 (.inl (l, b))).2.1]
          rfl) hε] with k hk
      obtain ⟨h, hh⟩ := isNearlyWithin_of_isDeformationWithin hz hr.1 hr1 hk
      exact ⟨h, hh, trivial⟩
  exact ⟨h, z, hz, hh⟩

/-- **Curves converge to a curve** by the maps composed with an isomorphism onto it. -/
theorem IsNearLimit.comp_iso {g n : ℕ} {C C' : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h)
    {γ : Biholomorph C'.carrier C.carrier} (hγ : IsNodalIso C' C γ) :
    IsNearLimit C' D fun k => h k ∘ γ.toEquiv := by
  obtain ⟨z, hz, hev⟩ := H
  have := C'.compactSpace
  obtain ⟨z', hz'⟩ := exists_isCoordinateSystem (specialPoint_injective C')
  refine ⟨z', hz', fun r hr ε hε => ?_⟩
  obtain ⟨s, hs, hs1⟩ := ((eventually_isNearlyWithinBy_comp_iso hγ hz hz' hr.1 hr.2).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact (hev s hs1 ε hε).mono fun k hk => hs ε _ _ hk

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
  {D' : ℕ → StableNodalCurve g (n + 1)} {D : ℕ → StableNodalCurve g n}
  {i₀ : C.carrier → C'.carrier} {j : ∀ k, (D k).carrier → (D' k).carrier}
  {h : ∀ k, C'.carrier → (D' k).carrier} {f : ∀ k, C.carrier → (D k).carrier} {i : Fin n}

/-- The maps `f k` of the stabilised curves follow the maps `h k` of the curves: off the special
points of the limit nearby points of it are carried to the same points by both. -/
structure Follows (i₀ : C.carrier → C'.carrier) (j : ∀ k, (D k).carrier → (D' k).carrier)
    (h : ∀ k, C'.carrier → (D' k).carrier) (f : ∀ k, C.carrier → (D k).carrier) : Prop where
  mapsTo : ∀ x, i₀ x ∉ C'.branchSet ∪ range C'.mark → ∀ V ∈ 𝓝 x, ∃ N ∈ 𝓝 (i₀ x), ∀ᶠ k in atTop,
    MapsTo (h k) N (j k '' (f k '' V))
  mapsTo_symm : ∀ x, i₀ x ∉ C'.branchSet ∪ range C'.mark → ∀ V ∈ 𝓝 (i₀ x), ∃ N ∈ 𝓝 x,
    ∀ᶠ k in atTop, MapsTo (fun y => j k (f k y)) N (h k '' V)

/-- A subsequence follows too. -/
theorem Follows.comp (H : Follows i₀ j h f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Follows i₀ (fun k => j (φ k)) (fun k => h (φ k)) fun k => f (φ k) :=
  ⟨fun x hx V hV => (H.mapsTo x hx V hV).imp fun _ hN =>
    ⟨hN.1, hφ.tendsto_atTop.eventually hN.2⟩, fun x hx V hV => (H.mapsTo_symm x hx V hV).imp
      fun _ hN => ⟨hN.1, hφ.tendsto_atTop.eventually hN.2⟩⟩

/-- Maps of the curves which glue maps of the stabilised curves are followed, up to an isomorphism
of the limit. -/
theorem exists_follows_of_isNearLimit (h₀ : IsStabilisationMap C' C i₀) (H : IsNearLimit C' D' h)
    {h' : ∀ k, C'.carrier → (D' k).carrier} (H' : IsNearLimit C' D' h') (hf : IsNearLimit C D f)
    (hfh : ∀ k x, h' k (i₀ x) = j k (f k x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : Biholomorph C'.carrier C'.carrier, IsNodalIso C' C' γ ∧
      ∃ δ : Biholomorph C.carrier C.carrier, (∀ x, i₀ (δ.toEquiv x) = γ.toEquiv (i₀ x)) ∧
        IsNearLimit C (fun k => D (φ k)) (fun k => f (φ k) ∘ δ.toEquiv) ∧
        Follows i₀ (fun k => j (φ k)) (fun k => h (φ k)) fun k => f (φ k) ∘ δ.toEquiv := by
  obtain ⟨φ, hφ, γ, hγ, hlim⟩ := H.exists_subseq H' (fun k => biholRefl _)
    fun k => isNodalIso_refl _
  obtain ⟨ψ, hψ, hlim'⟩ := (H.comp hφ).exists_subseq_symm (H'.comp hφ)
    (fun k => isNodalIso_refl _) hγ hlim
  obtain ⟨δ, hδ, hδγ⟩ := IsStabilisationMap.exists_isNodalIso h₀ h₀ hγ
  refine ⟨_, hφ.comp hψ, γ, hγ, δ, hδγ, (hf.comp (hφ.comp hψ)).comp_iso hδ,
    fun x hx V hV => ?_, fun x hx V hV => ?_⟩
  · obtain ⟨N, hN, hev⟩ := hlim (i₀ x) hx (i₀ '' (δ.toEquiv '' V)) (by
      rw [← hδγ]
      exact h₀.2.1.isOpenMap.image_mem_nhds ((biholHomeomorph δ).isOpenMap.image_mem_nhds hV))
    refine ⟨N, hN, (hψ.tendsto_atTop.eventually hev).mono fun k hk y hy => ?_⟩
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hvy⟩ := hk hy
    exact ⟨_, ⟨v, hv, rfl⟩, (hfh _ _).symm.trans hvy⟩
  · have hx' : i₀ (δ.toEquiv x) ∉ C'.branchSet ∪ range C'.mark := by
      rw [hδγ, ← hγ.image_special, γ.toEquiv.injective.mem_set_image]
      exact hx
    obtain ⟨N, hN, hev⟩ := hlim' _ hx' V (by rwa [hδγ, Equiv.symm_apply_apply])
    have hc : Continuous fun y => i₀ (δ.toEquiv y) :=
      h₀.2.1.continuous.comp δ.mdifferentiable_toFun.continuous
    refine ⟨_, hc.continuousAt.preimage_mem_nhds hN, hev.mono fun k hk y hy => ?_⟩
    have := hk hy
    change h' _ (i₀ (δ.toEquiv y)) ∈ _ at this
    rwa [hfh] at this

/-- The marks of converging curves tend to the mark of the limit. -/
theorem IsNearLimit.tendsToMark_mark (H : IsNearLimit C D f) (i : Fin n) :
    TendsToMark i f fun k => (D k).mark i := by
  intro K hK hKd
  obtain ⟨z, hz, hev⟩ := H
  obtain ⟨r, hr0, hKr⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, K ⊆ core z r :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hz.eventually_subset_core hK (by
      rwa [range_specialPoint]))).and (Ioc_mem_nhdsGT one_pos)).exists.imp fun r hr => ⟨hr.2, hr.1⟩
  filter_upwards [hev r hr0 1 one_pos] with k hk
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, -, hfree, -⟩ := hk
  refine mem_connectedComponentIn fun hm => ?_
  exact disjoint_left.1 hfree (image_mono hKr hm) (.inr ⟨i, rfl⟩)

/-- **The case of curves which stay stable** without their last mark. -/
theorem exists_follows_of_biholomorph (hg : 2 < 2 * g + n) (h₀ : IsStabilisationMap C' C i₀)
    (H : IsNearLimit C' D' h) (e : ∀ k, Biholomorph (D k).carrier (D' k).carrier)
    (he : ∀ k, IsStabilisationMap (D' k) (D k) (e k).toEquiv) {x₀ : C.carrier}
    (hx₀ : i₀ x₀ = verticalPoint C') (hi : x₀ ∉ C.branchSet ∪ range C.mark ∨ x₀ = C.mark i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ∀ k, C.carrier → (D (φ k)).carrier,
      IsNearLimit C (fun k => D (φ k)) f ∧
        Follows i₀ (fun k => ⇑(e (φ k)).toEquiv) (fun k => h (φ k)) f ∧
        TendsToPoint i f (fun k => (e (φ k)).toEquiv.symm ((D' (φ k)).mark (Fin.last n))) x₀ := by
  have hd := fun k => image_nodePairs_and_mark_eq (he k)
  obtain ⟨φ, hφ, h', h₁, h₂, h₃⟩ := exists_isNearLimit_forget hg h₀ e (fun k => (hd k).1)
    (fun k => (hd k).2) H.tendsto_mk
  obtain ⟨ψ, hψ, γ, hγ, δ, hδγ, hf, hfol⟩ := exists_follows_of_isNearLimit
    (j := fun k => ⇑(e (φ k)).toEquiv) h₀ (H.comp hφ) h₁ h₂ fun k x =>
      ((e (φ k)).toEquiv.apply_symm_apply _).symm
  refine ⟨fun k => φ (ψ k), hφ.comp hψ, _, hf, hfol, ?_⟩
  by_cases ht : ∃ p, IsTailPoint C' p
  · obtain ⟨p, hp⟩ := ht
    obtain ⟨hl, i', hi', rfl⟩ := h₀.exists_of_isTailPoint hp
    obtain rfl := h₀.2.1.injective (hx₀.trans hp.verticalPoint_eq)
    obtain rfl := C.injective_mark (hi.resolve_left fun h => h (.inr ⟨i', rfl⟩))
    refine .inr ⟨rfl, ?_⟩
    have := tendsToMark_forget hg h₀ hi' hl (fun k => e (φ (ψ k))) (fun k => (hd _).2)
      ((h₁.comp hψ).comp_iso hγ)
    refine (congrArg (TendsToMark i' · _) (funext fun k => funext fun x => ?_)).mp this
    exact congrArg (fun y => (e (φ (ψ k))).toEquiv.symm (h' (ψ k) y)) (hδγ x).symm
  · rw [verticalPoint_eq_mark (not_exists.1 ht)] at hx₀
    refine .inl ⟨notMem_special_of_apply_eq_last h₀ hx₀, fun U hU => Eventually.of_forall fun k =>
      ⟨x₀, mem_of_mem_nhds hU, ?_⟩⟩
    change (e _).toEquiv.symm (h' (ψ k) (i₀ (δ.toEquiv x₀))) = _
    rw [hδγ, hx₀, ← hγ.2, h₃]

/-- **Maps of the stabilised curves extend** to the curves on a section. -/
theorem exists_isNearLimit_extend {m : ℕ} {C' : StableNodalCurve g (m + 2)}
    {C : StableNodalCurve g (m + 1)} {D' : ℕ → StableNodalCurve g (m + 2)}
    {D : ℕ → StableNodalCurve g (m + 1)} {i₀ : C.carrier → C'.carrier}
    {j : ∀ k, (D k).carrier → (D' k).carrier} {f : ∀ k, C.carrier → (D k).carrier} {i : Fin (m + 1)}
    (h₀ : IsStabilisationMap C' C i₀)
    (hi₀ : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))))
    (hl₀ : C'.mark (Fin.last (m + 1)) ∉ range i₀) (hj : ∀ k, IsStabilisationMap (D' k) (D k) (j k))
    (hi : ∀ k, (D' k).mark i.castSucc ∈ connectedComponent ((D' k).mark (Fin.last (m + 1))))
    (hl : ∀ k, (D' k).mark (Fin.last (m + 1)) ∉ range (j k)) (hf : IsNearLimit C D f) :
    ∃ h : ∀ k, C'.carrier → (D' k).carrier, IsNearLimit C' D' h ∧
      ∀ k x, h k (i₀ x) = j k (f k x) := by
  obtain ⟨T, J, hJ, hG⟩ := h₀.exists_isGluingBy hi₀ hl₀
  choose S K hK hGK using fun k => (hj k).exists_isGluingBy (hi k) (hl k)
  have := subsingleton_moduli_zero_three
  choose e he using fun k => mk_eq_mk_iff.1 (Subsingleton.elim (StableNodalCurve.Moduli.mk T)
    (StableNodalCurve.Moduli.mk (S k)))
  let F : ∀ b k, (twoPieces C T b).carrier → (twoPieces (D k) (S k) b).carrier
    | false, k => f k
    | true, k => (e k).toEquiv
  have hF : ∀ b, IsNearLimit (twoPieces C T b) (fun k => twoPieces (D k) (S k) b) (F b) := by
    rintro (_ | _)
    · exact hf
    · have := T.compactSpace
      obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective T)
      exact ⟨z, hz, fun r hr ε hε => Eventually.of_forall fun k =>
        (isNearlyWithinBy_id hz hr.1 hr.2 hε.le).comp_iso (he k)⟩
  let G : ∀ k, C'.carrier → (D' k).carrier := fun k y =>
    let q := (Equiv.ofBijective _ hG.bijective).symm y
    K k q.1 (F q.1 k q.2)
  have hGJ : ∀ k b x, G k (J b x) = K k b (F b k x) := fun k b x => by
    have := (Equiv.ofBijective _ hG.bijective).symm_apply_apply ⟨b, x⟩
    change K k _ (F _ k _) = _
    rw [show J b x = Equiv.ofBijective _ hG.bijective ⟨b, x⟩ from rfl, this]
  exact ⟨G, IsNearLimit.glue hG (Ds := fun b k => twoPieces (D k) (S k) b) hGK hGJ hF,
    fun k x => (congrArg (G k) (congrFun hJ x).symm).trans
      ((hGJ k false x).trans (congrFun (hK k) (f k x)))⟩

/-- **The case of curves on a section.** -/
theorem exists_follows_of_tail {m : ℕ} (hg : 2 < 2 * g + (m + 1)) {C' : StableNodalCurve g (m + 2)}
    {C : StableNodalCurve g (m + 1)} {D' : ℕ → StableNodalCurve g (m + 2)}
    {D : ℕ → StableNodalCurve g (m + 1)} {i₀ : C.carrier → C'.carrier}
    {j : ∀ k, (D k).carrier → (D' k).carrier} {h : ∀ k, C'.carrier → (D' k).carrier}
    {i : Fin (m + 1)} (h₀ : IsStabilisationMap C' C i₀) (H : IsNearLimit C' D' h)
    (hj : ∀ k, IsStabilisationMap (D' k) (D k) (j k))
    (hi : ∀ k, (D' k).mark i.castSucc ∈ connectedComponent ((D' k).mark (Fin.last (m + 1))))
    (hl : ∀ k, (D' k).mark (Fin.last (m + 1)) ∉ range (j k)) :
    (C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))) ∧
        C'.mark (Fin.last (m + 1)) ∉ range i₀) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ∀ k, C.carrier → (D (φ k)).carrier,
        IsNearLimit C (fun k => D (φ k)) f ∧
          Follows i₀ (fun k => j (φ k)) (fun k => h (φ k)) f := by
  -- the image of the section is closed
  have ht : C'.mark i.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))) ∧
      C'.mark (Fin.last (m + 1)) ∉ range i₀ := by
    have := compactSpace_moduli g (m + 1)
    have := t2Space g (m + 2)
    exact (mk_mem_range_pointSection_iff hg h₀).1
      ((isCompact_range (pointSection i).continuous).isClosed.mem_of_tendsto H.tendsto_mk <|
        Eventually.of_forall fun k => (mk_mem_range_pointSection_iff hg (hj k)).2 ⟨hi k, hl k⟩)
  refine ⟨ht, ?_⟩
  have hcl : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop
      (𝓝 (StableNodalCurve.Moduli.mk C)) := by
    have := ((continuous_forgetClass_moduli hg).tendsto _).comp H.tendsto_mk
    rw [forgetClass_eq hg ⟨_, h₀⟩] at this
    exact this.congr fun k => forgetClass_eq hg ⟨_, hj k⟩
  obtain ⟨f, hf⟩ := exists_isNearLimit_of_tendsto_mk hcl
  obtain ⟨G, hG, hGf⟩ := exists_isNearLimit_extend h₀ ht.1 ht.2 hj hi hl hf
  obtain ⟨φ, hφ, -, -, δ, -, hf', hfol⟩ := exists_follows_of_isNearLimit h₀ H hG hf hGf
  exact ⟨φ, hφ, _, hf', hfol⟩

/-- **Stabilisations of converging curves converge**, with the places of the last marks. -/
theorem exists_follows (hg : 2 < 2 * g + n) (h₀ : IsStabilisationMap C' C i₀)
    (H : IsNearLimit C' D' h) (hj : ∀ k, IsStabilisationMap (D' k) (D k) (j k)) {x₀ : C.carrier}
    (hx₀ : i₀ x₀ = verticalPoint C') (hi : x₀ ∉ C.branchSet ∪ range C.mark ∨ x₀ = C.mark i)
    {x : ∀ k, (D k).carrier} (hx : ∀ k, j k (x k) = verticalPoint (D' k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ∀ k, C.carrier → (D (φ k)).carrier,
      IsNearLimit C (fun k => D (φ k)) f ∧ Follows i₀ (fun k => j (φ k)) (fun k => h (φ k)) f ∧
        TendsToPoint i f (fun k => x (φ k)) x₀ := by
  by_cases hf : ∃ᶠ k in atTop, ∃ p, IsTailPoint (D' k) p
  · obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop hf
    choose p hp using hp
    choose hl i' hi' hpi using fun k => (hj (φ k)).exists_of_isTailPoint (hp k)
    obtain ⟨i₁, hi₁⟩ : ∃ i₁, ∃ᶠ k in atTop, i' k = i₁ := by
      by_contra hn
      simp only [not_exists, not_frequently] at hn
      obtain ⟨k, hk⟩ := (eventually_all.2 hn).exists
      exact hk _ rfl
    obtain ⟨ψ, hψ, hiψ⟩ := extraction_of_frequently_atTop hi₁
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₁.2; omega⟩
    obtain ⟨ht, χ, hχ, f, hf, hfol⟩ := exists_follows_of_tail hg h₀ (H.comp (hφ.comp hψ))
      (fun k => hj (φ (ψ k))) (i := i₁) (fun k => hiψ k ▸ hi' (ψ k)) fun k => hl (ψ k)
    obtain rfl := h₀.2.1.injective (hx₀.trans (h₀.isTailPoint ht.1 ht.2).verticalPoint_eq)
    obtain rfl := C.injective_mark (hi.resolve_left fun h => h (.inr ⟨i₁, rfl⟩))
    refine ⟨_, hφ.comp (hψ.comp hχ), f, hf, hfol, .inr ⟨rfl, ?_⟩⟩
    refine (congrArg (TendsToMark i₁ f) (funext fun k => ?_)).mp (hf.tendsToMark_mark i₁)
    refine (hj _).2.1.injective ?_
    exact (congrArg (fun i => j _ ((D _).mark i)) (hiψ (χ k)).symm).trans
      ((hpi _).symm.trans ((hp _).verticalPoint_eq.symm.trans (hx _).symm))
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hf)
    have hlast : ∀ k, j (k + N) (x (k + N)) = (D' (k + N)).mark (Fin.last n) := fun k => by
      rw [hx, verticalPoint_eq_mark (not_exists.1 (hN _ (Nat.le_add_left N k)))]
    choose e he using fun k => exists_biholomorph_of_bijective (hj (k + N)).1 (hj (k + N)).2.1
      ⟨(hj (k + N)).2.1.injective, by
        obtain ⟨-, -, ⟨hs, -⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := hj (k + N)
        exacts [hs, absurd mem_connectedComponent (hr.subset ⟨_, hlast k⟩)]⟩
    have hsh : StrictMono fun k => k + N := fun _ _ h => Nat.add_lt_add_right h N
    obtain ⟨φ, hφ, f, hf, hfol, hpt⟩ := exists_follows_of_biholomorph hg h₀ (H.comp hsh) e
      (fun k => (he k).symm ▸ hj (k + N)) hx₀ hi
    refine ⟨_, hsh.comp hφ, f, hf, ?_, ?_⟩
    · exact (congrArg (Follows i₀ · _ f) (funext fun k => he (φ k))).mp hfol
    · refine (congrArg (TendsToPoint i f · x₀) (funext fun k => ?_)).mp hpt
      rw [Equiv.symm_apply_eq, he]
      exact (hlast (φ k)).symm

end GromovWitten
