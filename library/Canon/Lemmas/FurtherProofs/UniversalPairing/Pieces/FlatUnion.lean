/-
Flat bundles on a union along a collared subspace.
-/
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Exchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.UnionIntegral

/-!
# Flat bundles on a union along a collared subspace

A space is covered by two closed subsets `O` and `B` which meet in `S`, and a neighbourhood of `S`
in `O` is collapsed onto `S` by a homotopy.  Then two flat bundles on `O` and `B` with the same
restriction to `S` are the restrictions of exactly one flat bundle on the space.

## Main results

* `UniversalPairing.isFlatUnion_of_collapse`: flat bundles glue.
-/

open Function Set Topology Manifold BordismB FieldTheoryResults.UniversalPairing

open scoped ContDiff

noncomputable section

namespace UniversalPairing

/-- A function is continuous if it is so on two closed subspaces which cover the space. -/
theorem continuous_of_isClosedEmbedding {X Y Y' Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] {g : Y → X} {g' : Y' → X}
    (hg : IsClosedEmbedding g) (hg' : IsClosedEmbedding g') (h : ∀ x, x ∈ range g ∨ x ∈ range g')
    {f : X → Z} (hf : Continuous (f ∘ g)) (hf' : Continuous (f ∘ g')) : Continuous f := by
  refine continuous_iff_isClosed.2 fun K hK => ?_
  convert (hg.isClosedMap _ (hK.preimage hf)).union (hg'.isClosedMap _ (hK.preimage hf')) using 1
  ext x
  constructor
  · intro hx
    rcases h x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [.inl ⟨y, hx, rfl⟩, .inr ⟨y, hx, rfl⟩]
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [hy, hy]

variable {S O B C : Type} [TopologicalSpace S] [TopologicalSpace O] [TopologicalSpace B]
  [TopologicalSpace C]

/-- **Flat bundles glue along a collared subspace.** -/
theorem isFlatUnion_of_collapse {σ : C(S, O)} {τ : C(S, B)} {i : C(O, C)} {j : C(B, C)}
    (hσ : IsEmbedding σ) (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hseam : i.comp σ = j.comp τ) (hmeet : ∀ {o b}, i o = j b → ∃ s, σ s = o)
    (hcov : ∀ c, c ∈ range i ∨ c ∈ range j) {c₁ : C(O, O)}
    (F : (ContinuousMap.id O).Homotopy c₁) (hF : ∀ u s, F (u, σ s) = σ s) {N : Set O}
    (hN : IsOpen N) (hσN : ∀ s, σ s ∈ N) (hc : ∀ o ∈ N, c₁ o ∈ range σ) :
    IsFlatUnion σ τ i j := by
  classical
  refine ⟨hi.injective, hj.injective, hseam, hmeet, fun {G} _ ρ ρ' hρ => ?_⟩
  have hs : ∀ s, i (σ s) = j (τ s) := DFunLike.congr_fun hseam
  have hF1 : ∀ o, F (1, o) = c₁ o := F.apply_one
  -- the collapse of the union
  let κ : unitInterval × C → C := fun p => if h : ∃ o, i o = p.2 then i (F (p.1, h.choose)) else p.2
  have hκi : ∀ u o, κ (u, i o) = i (F (u, o)) := fun u o => by
    have h : ∃ o', i o' = i o := ⟨o, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h, hi.injective h.choose_spec]
  have hκj : ∀ u b, κ (u, j b) = j b := fun u b => by
    by_cases h : ∃ o, i o = j b
    · obtain ⟨o, ho⟩ := h
      obtain ⟨s, rfl⟩ := hmeet ho
      rw [← ho, hκi, hF]
    · exact dif_neg h
  have hκc : Continuous κ := by
    refine continuous_of_isClosedEmbedding (g := Prod.map (id : unitInterval → unitInterval) i)
      (g' := Prod.map (id : unitInterval → unitInterval) j) ?_ ?_ (fun p => ?_) ?_ ?_
    · exact ⟨IsEmbedding.id.prodMap hi.isEmbedding, by
        rw [range_prodMap, range_id]
        exact isClosed_univ.prod hi.isClosed_range⟩
    · exact ⟨IsEmbedding.id.prodMap hj.isEmbedding, by
        rw [range_prodMap, range_id]
        exact isClosed_univ.prod hj.isClosed_range⟩
    · rcases hcov p.2 with ⟨o, ho⟩ | ⟨b, hb⟩
      exacts [.inl ⟨(p.1, o), Prod.ext rfl ho⟩, .inr ⟨(p.1, b), Prod.ext rfl hb⟩]
    · exact (i.continuous.comp F.continuous).congr fun p => (hκi p.1 p.2).symm
    · exact (j.continuous.comp continuous_snd).congr fun p => (hκj p.1 p.2).symm
  let E : C(C, C) := ⟨fun c => κ (1, c), hκc.comp (Continuous.prodMk_right 1)⟩
  let K : (ContinuousMap.id C).Homotopy E :=
    { toFun := κ
      continuous_toFun := hκc
      map_zero_left := fun c => by
        rcases hcov c with ⟨o, rfl⟩ | ⟨b, rfl⟩
        · exact (hκi 0 o).trans (congrArg i (F.apply_zero o))
        · exact hκj 0 b
      map_one_left := fun c => rfl }
  have hEi : ∀ o, E (i o) = i (c₁ o) := fun o => (hκi 1 o).trans (congrArg i (hF1 o))
  have hEj : ∀ b, E (j b) = j b := hκj 1
  -- the open cover
  let U : Set C := (range j)ᶜ
  let V : Set C := (i '' Nᶜ)ᶜ
  have hU : IsOpen U := hj.isClosed_range.isOpen_compl
  have hV : IsOpen V := (hi.isClosedMap _ hN.isClosed_compl).isOpen_compl
  have hiV : ∀ o, i o ∈ V ↔ o ∈ N := fun o =>
    ⟨fun h => by_contra fun hn => h ⟨o, hn, rfl⟩, fun h ⟨o', ho', he⟩ => ho' (hi.injective he ▸ h)⟩
  have hjV : ∀ b, j b ∈ V := fun b ⟨o, ho, he⟩ => by
    obtain ⟨s, rfl⟩ := hmeet he
    exact ho (hσN s)
  have hUV : U ∪ V = univ := eq_univ_of_forall fun c => by
    by_cases h : c ∈ range j
    · obtain ⟨b, rfl⟩ := h
      exact .inr (hjV b)
    · exact .inl h
  have hUi : ∀ c ∈ U, c ∈ range i := fun c hcU => (hcov c).resolve_right hcU
  have hEV : ∀ c ∈ V, E c ∈ range j := fun c hcV => by
    rcases hcov c with ⟨o, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨s, hs'⟩ := hc o ((hiV o).1 hcV)
      exact ⟨τ s, by rw [hEi, ← hs', hs]⟩
    · exact ⟨b, (hEj b).symm⟩
  let eU : C(U, O) := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, C)).liftOfEmbedding
    hi.isEmbedding fun c => hUi c.1 c.2
  have heU : ∀ c : U, i (eU c) = c := fun c =>
    ContinuousMap.apply_liftOfEmbedding hi.isEmbedding _ _ c
  let eV : C(V, B) := (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding
    hj.isEmbedding fun c => hEV c.1 c.2
  have heV : ∀ c : V, j (eV c) = E c := fun c =>
    ContinuousMap.apply_liftOfEmbedding hj.isEmbedding _ _ c
  -- the two pulled back bundles agree near the surface
  let sN : C(N, S) := (c₁.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding hσ
    fun o => hc o.1 o.2
  have hsN : ∀ o : N, σ (sN o) = c₁ o := fun o => ContinuousMap.apply_liftOfEmbedding hσ _ _ o
  have agree : ∀ {a b : O} (p : Path a b) (hp : ∀ t, p t ∈ N),
      (ρ.comap c₁).toFun p = (ρ'.comap eV).toFun
        ((p.map i.continuous).subtypeMk fun t => (hiV _).2 (hp t)) := fun p hp => by
    have e1 : (ρ.comap c₁).toFun p =
        (ρ.comap σ).toFun ((p.subtypeMk hp).map sN.continuous) :=
      ρ.toFun_congr _ _ fun t => (hsN ⟨p t, hp t⟩).symm
    rw [e1, hρ]
    refine ρ'.toFun_congr _ _ fun t => hj.injective ?_
    change j (τ (sN ⟨p t, hp t⟩)) = j (eV ⟨i (p t), _⟩)
    rw [heV, hEi, ← hs, hsN]
  obtain ⟨Ψ, ⟨hΨU, hΨV⟩, hΨuniq⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV
    (ρ.comap (c₁.comp eU)) (ρ'.comap eV) fun {a b} p hp hp' => by
      have hN' : ∀ t, ((p.subtypeMk hp).map eU.continuous) t ∈ N := fun t =>
        (hiV _).1 (by
          change i (eU ⟨p t, hp t⟩) ∈ V
          rw [heU]
          exact hp' t)
      refine (agree _ hN').trans (ρ'.toFun_congr _ _ fun t => congrArg eV (Subtype.ext ?_))
      exact heU ⟨p t, hp t⟩
  -- the gauge transformation of the collapse
  let k : O → G := fun o => ρ.toFun (F.evalAt o)
  have hk : ∀ s, k (σ s) = 1 := fun s => by
    rw [← ρ.map_refl (σ s)]
    exact ρ.toFun_congr _ _ fun t => hF t s
  let k' : C → G := Function.extend i k 1
  have hki : ∀ o, k' (i o) = k o := fun o => hi.injective.extend_apply _ _ o
  have hkj : ∀ b, k' (j b) = 1 := fun b => by
    by_cases h : ∃ o, i o = j b
    · obtain ⟨o, ho⟩ := h
      obtain ⟨s, rfl⟩ := hmeet ho
      rw [← ho, hki, hk]
    · exact Function.extend_apply' _ _ _ h
  have hΨi : Ψ.comap i = ρ.gauge k := by
    have h1 : Ψ.comap i = ρ.comap c₁ := PathTransport.ext' fun γ => by
      refine VanKampen.extension_unique (hU.preimage i.continuous) hN
        (eq_univ_of_forall fun o => ?_) (Ψ := fun _ _ p => (Ψ.comap i).toFun p)
        (Φ := fun _ _ p => (ρ.comap c₁).toFun p) (fun p q => (Ψ.comap i).map_trans p q)
        (fun _ _ h => (Ψ.comap i).map_homotopic h) (fun p q => (ρ.comap c₁).map_trans p q)
        (fun _ _ h => (ρ.comap c₁).map_homotopic h) (fun p hp => ?_) γ
      · exact (hUV.symm ▸ mem_univ (i o) : i o ∈ U ∪ V).imp_right (hiV o).1
      · rcases hp with hp | hp
        · have e : (Ψ.comap i).toFun p = (ρ.comap (c₁.comp eU)).toFun
              ((p.map i.continuous).subtypeMk hp) := by
            rw [← hΨU]
            exact Ψ.toFun_congr _ _ fun _ => rfl
          exact e.trans (ρ.toFun_congr _ _ fun t => congrArg c₁ (hi.injective (heU ⟨i (p t), _⟩)))
        · rw [agree p hp, ← hΨV]
          exact Ψ.toFun_congr _ _ fun _ => rfl
    rw [h1, ρ.comap_eq_gauge_of_homotopy F]
    exact congrArg (PathTransport.gauge · k)
      (PathTransport.ext' fun γ => ρ.toFun_congr _ _ fun _ => rfl)
  have hΨj : Ψ.comap j = ρ' := PathTransport.ext' fun γ => by
    have e : (Ψ.comap j).toFun γ = (ρ'.comap eV).toFun
        ((γ.map j.continuous).subtypeMk fun t => hjV (γ t)) := by
      rw [← hΨV]
      exact Ψ.toFun_congr _ _ fun _ => rfl
    exact e.trans (ρ'.toFun_congr _ _ fun t => hj.injective ((heV ⟨j (γ t), _⟩).trans (hEj _)))
  refine ⟨Ψ.gauge fun c => (k' c)⁻¹, ⟨?_, ?_⟩, fun θ hθ => ?_⟩
  · rw [PathTransport.comap_gauge, hΨi, PathTransport.gauge_gauge]
    refine Eq.trans (congrArg ρ.gauge (funext fun o => ?_)) ρ.gauge_one
    rw [comp_apply, hki, mul_inv_cancel]
  · rw [PathTransport.comap_gauge, hΨj]
    refine Eq.trans (congrArg ρ'.gauge (funext fun b => ?_)) ρ'.gauge_one
    rw [comp_apply, hkj, inv_one]
  · have h1 : θ.comap E = Ψ := by
      refine hΨuniq _ ⟨PathTransport.ext' fun γ => ?_, PathTransport.ext' fun γ => ?_⟩
      · rw [← hθ.1]
        exact θ.toFun_congr _ _ fun t => (congrArg E (heU (γ t)).symm).trans (hEi _)
      · rw [← hθ.2]
        exact θ.toFun_congr _ _ fun t => (heV (γ t)).symm
    have h2 : ∀ c, θ.toFun (K.evalAt c) = k' c := fun c => by
      rcases hcov c with ⟨o, rfl⟩ | ⟨b, rfl⟩
      · rw [hki]
        change _ = ρ.toFun (F.evalAt o)
        rw [← hθ.1]
        exact θ.toFun_congr _ _ fun t => hκi t o
      · rw [hkj, ← θ.map_refl (j b)]
        exact θ.toFun_congr _ _ fun t => hκj t b
    have h3 : (fun c => θ.toFun (K.evalAt c) * (k' c)⁻¹) = fun _ => 1 := funext fun c => by
      rw [h2, mul_inv_cancel]
    rw [← h1, θ.comap_eq_gauge_of_homotopy K, PathTransport.gauge_gauge, h3,
      PathTransport.gauge_one]
    exact PathTransport.ext' fun γ => θ.toFun_congr _ _ fun _ => rfl

section SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : SigmaManifold S}

/-- The boundary has a collar in every neighbourhood. -/
theorem exists_collar_subset {a : EuclideanHalfSpace 1 × S.carrier → A.carrier} (ha : A.IsCollar a)
    {O : Set A.carrier} (hO : ∀ s, O ∈ 𝓝 (A.boundaryMap s)) :
    ∃ c : EuclideanHalfSpace 1 × S.carrier → A.carrier, IsOpenEmbedding c ∧ range c ⊆ O ∧
      ∀ s, c (halfLineMk 0, s) = A.boundaryMap s := by
  have hac : Continuous a := ha.1.contMDiff.continuous
  obtain ⟨V, W, hV, -, h0, hW, hVW⟩ := generalized_tube_lemma (s := {halfLineMk 0})
    isCompact_singleton (t := (univ : Set S.carrier)) isCompact_univ
    (isOpen_interior.preimage hac) (n := a ⁻¹' interior O) (by
      rintro ⟨t, s⟩ ⟨ht, -⟩
      obtain rfl : t = halfLineMk 0 := ht
      exact mem_interior_iff_mem_nhds.2 ((ha.2.2 s).symm ▸ hO s))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hV.preimage continuous_halfLineMk) 0
    (h0 rfl : halfLineMk 0 ∈ V)
  have hinj : Injective (shrunkCollar a δ) := injective_shrunkCollar ha.2.1 hδ
  have hloc := isLocalDiffeomorph_shrunkCollar ha.1 hδ
  refine ⟨shrunkCollar a δ, .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj
    hloc.isOpenMap, ?_, fun s => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := shrunkCollar_mem_image a hδ p
    rw [← hqp]
    refine interior_subset (hVW ⟨?_, hW (mem_univ q.2)⟩)
    have : halfLineCoord q.1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]
      exact hq
    simpa using hball this
  · rw [shrunkCollar_of_lt hδ, ha.2.2]
    change halfLineCoord (halfLineMk 0) < δ / 4
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    linarith

/-- The surface in a part of the manifold which contains it. -/
def seamInto {O : Set A.carrier} (hO : ∀ s, A.boundaryMap s ∈ O) : C(S.carrier, O) :=
  ⟨fun s => ⟨A.boundaryMap s, hO s⟩, (boundaryInclusion A).continuous.subtype_mk hO⟩

variable {B : SigmaManifold S} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  (O : Set A.carrier)

/-- The union of a part of `A` and of `B`, in a union of `A` and `B`. -/
def partialUnion (_ : A.IsUnionAlong B a b X i j) (O : Set A.carrier) : Set X.carrier :=
  i '' O ∪ range j

/-- The inclusion of the part of `A`. -/
def partialLeft : C(O, partialUnion h O) :=
  ⟨fun o => ⟨i o, .inl ⟨o, o.2, rfl⟩⟩,
    ((unionLeft h).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of `B`. -/
def partialRight : C(B.carrier, partialUnion h O) :=
  ⟨fun b => ⟨j b, .inr ⟨b, rfl⟩⟩, (unionRight h).continuous.subtype_mk _⟩

variable {O}

/-- **Flat bundles on a partial union** are pairs of bundles. -/
theorem isFlatUnion_partialUnion (hOc : IsClosed O) (hO : ∀ s, O ∈ 𝓝 (A.boundaryMap s)) :
    IsFlatUnion (seamInto fun s => mem_of_mem_nhds (hO s)) (boundaryInclusion B) (partialLeft h O)
      (partialRight h O) := by
  obtain ⟨ha, -, -, -, hi, hj, hcov, hmeet, -⟩ := id h
  obtain ⟨c, hc, hcO, hc0⟩ := exists_collar_subset ha hO
  let c' : EuclideanHalfSpace 1 × S.carrier → O := fun p => ⟨c p, hcO ⟨p, rfl⟩⟩
  have hc' : IsOpenEmbedding c' := by
    refine ⟨hc.isEmbedding.codRestrict O fun p => hcO ⟨p, rfl⟩, ?_⟩
    convert hc.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ O))) using 1
    ext o
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hOcomp : CompactSpace O := isCompact_iff_compactSpace.1 hOc.isCompact
  have h0 : ∀ s, c' (halfLineMk 0, s) = seamInto (fun s => mem_of_mem_nhds (hO s)) s := fun s =>
    Subtype.ext (hc0 s)
  refine isFlatUnion_of_collapse
    ((ContinuousMap.continuous _).isClosedEmbedding fun s t hst =>
      A.isBoundary_boundaryMap.2.1.injective (congrArg Subtype.val hst)).isEmbedding
    ((partialLeft h O).continuous.isClosedEmbedding fun o o' ho =>
      Subtype.ext (hi (congrArg Subtype.val ho)))
    ((partialRight h O).continuous.isClosedEmbedding fun b b' hb => hj (congrArg Subtype.val hb))
    (ContinuousMap.ext fun s => Subtype.ext ((hmeet _ _).2 ⟨s, rfl, rfl⟩)) (fun {o b} ho => ?_)
    (fun c => ?_) (collarCollapse hc') (fun u s => ?_)
    (N := c' '' {q | halfLineCoord q.1 < 1}) ?_ (fun s => ?_) ?_
  · obtain ⟨s, hs, -⟩ := (hmeet _ _).1 (congrArg Subtype.val ho)
    exact ⟨s, Subtype.ext hs.symm⟩
  · obtain ⟨c, ⟨o, ho, rfl⟩ | ⟨b, rfl⟩⟩ := c
    exacts [.inl ⟨⟨o, ho⟩, rfl⟩, .inr ⟨b, rfl⟩]
  · rw [← h0]
    exact collarCollapse_apply_zero hc' u s
  · exact hc'.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)
  · exact ⟨(halfLineMk 0, s), by simp [halfLineCoord_mk], h0 s⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨q.2, ?_⟩
    rw [← h0, ← (collarCollapse hc').apply_one]
    exact (collarCollapse_one_apply_of_le hc' (le_of_lt hq)).symm

end SigmaManifold

end UniversalPairing
