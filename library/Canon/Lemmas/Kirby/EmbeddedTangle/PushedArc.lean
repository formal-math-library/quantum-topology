/-
An arc of a Kirby tangle is replaced by another one in a piece of a surface.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ArcIsotopy
import Canon.Lemmas.Kirby.EmbeddedTangle.FamilyExtension
import Canon.Lemmas.Kirby.EmbeddedTangle.IsotopicDrawn

/-!
# Replacing an arc of a Kirby tangle

An isotopy of the cube carries a Kirby tangle to a Kirby tangle, if the image of its framing is the
blackboard framing, up to the choice of the framing vectors in their half planes.  So an arc in a
piece of a surface may be replaced by another one.

## Main results

* `Kirby.CubeTangle.exists_isIsotopic_image`: a Kirby tangle carried by an isotopy.
* `Kirby.CubeTangle.exists_isIsotopic_strip`, `Kirby.CubeTangle.exists_agreeOutside`: an arc is
  replaced.
-/

open Set Function Filter Manifold TangleB StatementNotions
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- The velocity of a curve in a tangle is tangent to the tangle. -/
theorem exists_deriv_eq_smul_of_mem_carrier {a c : ℕ} (T : TangleB a c) {γ : ℝ → ℝ × ℝ × ℝ} {x : ℝ}
    (hγ : DifferentiableAt ℝ γ x) (h : ∀ᶠ s in 𝓝 x, γ s ∈ T.carrier) :
    ∃ v, (γ x, v) ∈ T.orientedCarrier ∧ ∃ r : ℝ, deriv γ x = r • v := by
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (𝓝[≠] x)
  have h𝒰' : (𝒰 : Filter ℝ) ≤ 𝓝 x := h𝒰.trans nhdsWithin_le_nhds
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ᶠ s in (𝒰 : Filter ℝ), ∃ t ∈ Icc (0 : ℝ) 1, T.comp κ t = γ s := by
    by_contra! h1
    obtain ⟨s, h2, h3⟩ := ((h.filter_mono h𝒰').and (eventually_all.2 h1)).exists
    obtain ⟨κ, t, ht, e⟩ := T.mem_carrier_iff_comp.1 h2
    exact h3 κ t ht e
  choose! τ hτ hτγ using fun s (hs : ∃ t ∈ Icc (0 : ℝ) 1, T.comp κ t = γ s) => hs
  obtain ⟨t, ht, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map τ)
    (le_principal_iff.2 (mem_map.2 (hκ.mono hτ)))
  replace hlim : Tendsto τ (𝒰 : Filter ℝ) (𝓝 t) := hlim
  have e0 : T.comp κ t = γ x :=
    tendsto_nhds_unique (((T.comp_contDiff κ).continuous.tendsto t).comp hlim)
      ((hγ.continuousAt.tendsto.mono_left h𝒰').congr' (hκ.mono fun s hs => (hτγ s hs).symm))
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hγ.hasDerivAt).mono_left h𝒰
  obtain ⟨r, hr⟩ := exists_eq_smul_deriv_of_tendsto (k := fun s => (s - x)⁻¹)
    ((T.comp_contDiff κ).differentiable (by simp) t) (T.comp_deriv_ne_zero κ ht) hlim
    (h1.congr' (hκ.mono fun s hs => by simp only [slope_def_module, hτγ s hs, e0]))
  refine ⟨deriv (T.comp κ) t, ?_, r, hr⟩
  rw [← e0]
  rcases κ with i | j
  · exact Or.inl ⟨i, t, ht, 1, one_pos, by simp [TangleB.comp]⟩
  · exact Or.inr ⟨j, t, 1, one_pos, by simp [TangleB.comp]⟩

namespace CubeTangle

variable {X Y : Finset ℝ}

/-- **A Kirby tangle is carried to a Kirby tangle** by an isotopy of the cube that carries the half
planes of the blackboard framing to half planes that contain `(0, -1, 0)`. -/
theorem exists_isIsotopic_image (K : CubeTangle X Y) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hb : ∀ p ∈ K.undotted, (Θ 1 p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈
      pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.undotted = Θ 1 '' K.undotted ∧
      K'.disks = (Θ 1 '' ·) '' K.disks := by
  obtain ⟨T, hT, hTf⟩ := exists_framedCarries (T := K.toKirbyTangle.toFramedTangleB)
    (by rwa [K.width_eq, K.height_eq])
  have hp := image_halfPlanes (hΘ.bijective 1).1 hT.orientedCarrier_eq.symm hTf.symm
  have hc : T.carrier = Θ 1 '' K.undotted := by
    rw [← image_fst_orientedCarrier, hT.orientedCarrier_eq, image_image, undotted,
      ← image_fst_orientedCarrier, image_image]
    rfl
  have hbT : ∀ p ∈ T.carrier, (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ halfPlanes T := fun p h => by
    obtain ⟨q, hq, rfl⟩ := hc.subset h
    exact hp ▸ hb q hq
  obtain ⟨T', hT', hb'⟩ := FramedTangleB.exists_isBlackboard (T₀ := T.toTangleB) fun q hq => by
    by_contra! h0
    have h1 : q.2 = -q.2.2.1 • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) :=
      Prod.ext (by simp [h0.1]) (Prod.ext (by simp) (by simp [h0.2]))
    have h2 : q.2.2.1 ≠ 0 := fun h2 =>
      T.snd_ne_zero_of_mem_orientedCarrier hq (h1.trans (by simp [h2]))
    obtain ⟨ν, v, hν, hv, s, r, hs, e⟩ := (mem_halfPlanes_iff (w := 0)
      (hbT q.1 (T.image_fst_orientedCarrier.subset (mem_image_of_mem _ hq))) hq).2
        ⟨1, q.2.2.1⁻¹, one_pos, by
          conv_rhs => rw [h1]
          simp [h2, Prod.mk_zero_zero]⟩
    refine T.ne_smul_of_mem_framing hν hv (-(r / s)) ?_
    have e' : s • ν = -(r • v) := eq_neg_of_add_eq_zero_left e.symm
    rw [← inv_smul_smul₀ hs.ne' ν, e', smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  have hcT : T'.carrier = T.carrier := by rw [hT']
  have hpT : halfPlanes T = halfPlanes T' := halfPlanes_eq_of_carrier_eq (by rw [hT']) (by rw [hT'])
    hcT.symm fun p h => ⟨_, hbT p h, mem_halfPlanes_of_isBlackboard hb' (hcT.symm.subset h)⟩
  have hv : T'.toTangleB.HasVerticalEnds := by
    rw [hT']
    have key : ∀ z, z = 0 ∨ z = K.toKirbyTangle.height → T.toTangleB.IsVerticalAt z := fun z hz =>
      (hT.isVerticalAt_and_isFlatAt_of_notMem hTf (by
        rcases hz with rfl | rfl <;> simp)).1 (K.hasVerticalEnds.isVerticalAt hz)
    exact hasVerticalEnds_of_isVerticalAt (key 0 (Or.inl rfl)) (key _ (Or.inr hT.height_eq))
  have hd : (range fun i => (Θ 1 ∘ K.toKirbyTangle.disk i) '' Metric.closedBall 0 1) =
      (Θ 1 '' ·) '' K.disks := by
    rw [disks, ← range_comp]
    exact congrArg range (funext fun i => image_comp _ _ _)
  have hΔ := hT.areSpanningDisks K.toKirbyTangle.areSpanningDisks
  rw [← hT'] at hΔ
  obtain ⟨hw, hh, ho⟩ : T'.width = K.toKirbyTangle.width ∧ T'.height = K.toKirbyTangle.height ∧
      T'.orientedCarrier = pushPair (Θ 1) '' K.toKirbyTangle.orientedCarrier := by
    rw [hT']
    exact ⟨hT.width_eq, hT.height_eq, hT.orientedCarrier_eq⟩
  obtain ⟨h₁, h₂, h₃, h₄, h⟩ := exists_isIsotopic_of_isMoved (K := K)
    (K' := .ofDisks T' _ hb' hΔ) hv ⟨hw, hh, Θ, by rwa [K.width_eq, K.height_eq], ho.symm,
      hp.trans hpT, hd.symm⟩
  exact ⟨_, h, hcT.trans hc, hd⟩

/-- **An arc is replaced by another one** in the plane `y = 0` of a slab, in which the direction `y`
is that of the blackboard framing, up to multiples of the velocities of the arcs.  The strip between
the arcs may pass through disks, if near the strip these consist of levels of the coordinate `x`. -/
theorem exists_isIsotopic_strip {K : CubeTangle X Y} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {f h : ℝ → ℝ}
    {R : Set (ℝ × ℝ)} {α β : ℝ} (hαβ : α < β) (hA : IsSlab A R)
    (hAb : ∀ q ∈ R, A (q.1, 0, q.2) ∈ openBox 1 1) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfh : graphStrip f h (Icc α β) ⊆ R)
    (hK : K.undotted ∩ (fun q => A (q.1, 0, q.2)) '' R = (fun x => A (x, 0, f x)) '' Icc α β)
    {J : Set ℝ} (hJ : IsClosed J) (hJI : J ⊆ Ioo α β) (hfh' : ∀ x ∉ J, f x = h x)
    (hb : ∀ g : ℝ → ℝ, g = f ∨ g = h → ∀ x ∈ J, ∃ c : ℝ, fderiv ℝ A (x, 0, g x) (0, 1, 0) =
      (0, 1, 0) + c • deriv (fun x => A (x, 0, g x)) x)
    (hd : ∀ Δ ∈ K.disks, ∀ q ∈ graphStrip f h J, ∀ᶠ v : ℝ × ℝ × ℝ in 𝓝 (q.1, 0, q.2),
      A v ∈ Δ ↔ A (v.1, 0, f v.1) ∈ Δ) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.disks = K.disks ∧
      K'.undotted = K.undotted \ (fun x => A (x, 0, f x)) '' Icc α β ∪
        (fun x => A (x, 0, h x)) '' Icc α β := by
  obtain ⟨Θ, hΘ, hΘe, hΘid, hΘΔ⟩ := exists_isSupportedFamily_strip hαβ hA hAb hf hh hfh hK hJ hJI
    hfh' (N := ⋂ Δ ∈ K.disks, interior {v | A v ∈ Δ ↔ A (v.1, 0, f v.1) ∈ Δ})
    ((finite_range _).isOpen_biInter fun _ _ => isOpen_interior) fun q hq =>
      mem_iInter₂.2 fun Δ hΔ => mem_interior_iff_mem_nhds.2 (hd Δ hΔ q hq)
  have hΘ' := fun x hx => fderiv_of_eventuallyEq_slab hA.1 hf hh
    ((hΘ.contDiff 1).differentiable (by simp)) (hΘe x hx)
  have hKf : (fun x => A (x, 0, f x)) '' Icc α β ⊆ K.undotted := hK.superset.trans inter_subset_left
  have hboard := fun p (hp : p ∈ K.undotted) =>
    mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp
  obtain ⟨K', hKK', hu, hd'⟩ := K.exists_isIsotopic_image (hΘ.mono inter_subset_right)
      fun p hp => by
    by_cases hpJ : p ∈ (fun x => A (x, 0, f x)) '' J
    · obtain ⟨x, hx, rfl⟩ := hpJ
      obtain ⟨v, hv, r, hr⟩ := exists_deriv_eq_smul_of_mem_carrier K.toKirbyTangle.toTangleB
        (γ := fun x => A (x, 0, f x))
        ((hA.1.comp (contDiff_id.prodMk (contDiff_const.prodMk hf))).differentiable (by simp) x)
        (eventually_of_mem (Icc_mem_nhds_iff.2 (hJI hx)) fun s hs => hKf (mem_image_of_mem _ hs))
      obtain ⟨e1, e2, e3⟩ := hΘ' x (Ioo_subset_Icc_self (hJI hx))
      obtain ⟨c, hc⟩ := hb f (Or.inl rfl) x hx
      obtain ⟨c', hc'⟩ := hb h (Or.inr rfl) x hx
      refine ⟨(A (x, 0, f x), (0, -1, 0) + ((c' - c) * r) • v), (mem_halfPlanes_iff (hboard _ hp)
        hv).2 ⟨1, _, one_pos, by rw [one_smul]⟩, Prod.ext rfl ?_⟩
      rw [hc, hc', map_add, map_smul, e3] at e2
      change fderiv ℝ (Θ 1) (A (x, 0, f x)) _ = _
      rw [mul_smul, ← hr, map_add, map_smul, e3,
        show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -(0, 1, 0) by simp, map_neg, eq_sub_of_add_eq e2]
      module
    · have e := hΘid p hp hpJ
      refine ⟨_, hboard p hp, Prod.ext rfl ?_⟩
      change fderiv ℝ (Θ 1) p _ = _
      rw [e.fderiv_eq, fderiv_id]
      rfl
  refine ⟨K', hKK', ?_, ?_⟩
  · rw [hd']
    refine (image_congr fun Δ hΔ => hΘΔ Δ fun q hq q' hq' e h1 => ?_).trans (image_id' _)
    have h2 := interior_subset (mem_iInter₂.1 hq Δ hΔ)
    have h3 := interior_subset (mem_iInter₂.1 hq' Δ hΔ)
    exact h3.2 (e ▸ h2.1 h1)
  · have hid : ∀ q ∈ K.undotted, q ∉ (fun x => A (x, 0, f x)) '' Icc α β → Θ 1 q = q :=
      fun q hq h1 => (hΘid q hq fun h2 =>
        h1 (image_mono (hJI.trans Ioo_subset_Icc_self) h2)).self_of_nhds
    rw [hu, ← sdiff_union_of_subset hKf, image_union, sdiff_union_of_subset hKf, image_image]
    refine congrArg₂ _ ((image_congr fun q hq => hid q hq.1 hq.2).trans (image_id' _))
      (image_congr fun x hx => (hΘ' x hx).1)

/-- **An arc is replaced by another one** in the image of a square. -/
theorem exists_agreeOutside {K : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {f h : ℝ → ℝ}
    (hp : IsFlatPiece p (Icc (-1) 1)) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hfh : ∀ x ∈ Icc (-1 : ℝ) 1, f x ∈ Icc (-1) 1 ∧ h x ∈ Icc (-1) 1)
    (hfh' : ∀ x, 1 / 2 ≤ |x| → f x = h x)
    (hK : K.undotted ∩ p '' Icc (-1) 1 = p '' graphOver 1 f) (hd : K.disks = ∅) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.disks = ∅ ∧
      K.AgreeOutside K' p (Icc (-1) 1) (graphOver 1 f) (graphOver 1 h) := by
  have h0 : ∀ x z : ℝ, pieceSlab p (x, 0, z) = p (x, z) := fun x z => by simp [pieceSlab]
  obtain ⟨K', hKK', hd', hu⟩ := K.exists_isIsotopic_strip (neg_lt_self one_pos)
    (isSlab_pieceSlab hp.1 hp.2.1 hp.2.2.2) (fun q hq => (h0 q.1 q.2).symm ▸ hp.2.2.1 hq) hf hh
    (fun q hq => by
      have h' := uIcc_subset_Icc (hfh _ hq.1).1 (hfh _ hq.1).2 hq.2
      exact ⟨⟨hq.1.1, h'.1⟩, hq.1.2, h'.2⟩) (by
      simp only [h0]
      exact hK.trans (image_image _ _ _))
    (isClosed_Icc (a := -(1 / 2)) (b := 1 / 2)) (Icc_subset_Ioo (by norm_num) (by norm_num))
    (fun x hx => hfh' x (by
      by_contra! h1
      exact hx (abs_le.1 h1.le)))
    (fun g _ x _ => ⟨0, by simp [fderiv_pieceSlab hp.1, Prod.mk_zero_zero]⟩)
    fun Δ hΔ => by simp [hd] at hΔ
  simp only [h0] at hu
  have hg : ∀ {g : ℝ → ℝ}, (∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ Icc (-1 : ℝ) 1) →
      (fun x => p (x, g x)) '' Icc (-1) 1 ⊆ p '' Icc (-1) 1 := fun hg => image_subset_iff.2
    fun x hx => mem_image_of_mem p ⟨⟨hx.1, (hg x hx).1⟩, hx.2, (hg x hx).2⟩
  have hf' := hg fun x hx => (hfh x hx).1
  have hh' := hg fun x hx => (hfh x hx).2
  refine ⟨K', hKK', hd'.trans hd, ?_, hK, ?_⟩
  · rw [hu, union_sdiff_distrib, sdiff_eq_empty.2 hh', union_empty, sdiff_sdiff,
      union_eq_self_of_subset_left hf']
  · rw [hu, union_inter_distrib_right, inter_eq_self_of_subset_left hh', sdiff_inter_right_comm, hK]
    simp [graphOver, image_image]

end CubeTangle

end Kirby

end
