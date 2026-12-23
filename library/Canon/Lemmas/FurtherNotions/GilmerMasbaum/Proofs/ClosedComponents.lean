/-
The closed components of a 3-manifold with boundary a connected surface.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Bridge.Proofs.Skein.LinkRestrict
import Canon.Lemmas.Checks.PointStateSpace.EmptySurface
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.ConnectedBordism
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkOperator

/-!
# The closed components of a filling

A compact 3-manifold with boundary a connected surface is the disjoint union of its component at the
surface and of a closed 3-manifold.  So its vector is that of the component times the invariant of
the closed 3-manifold.

## Main results

* `FurtherNotions.GilmerMasbaum.isTangle_restrict`: the tangle of the component.
* `FurtherNotions.GilmerMasbaum.exists_mk_eq_smul_mk`: the vector.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.GilmerMasbaum

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The rectangles of a tangle lie in every open and closed part which contains their ends. -/
theorem arc_mem {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W] {k n m : ℕ}
    {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b a) {U : Set W} (hU : IsClopen U)
    (hξ : ∀ i, ξ i 0 ∈ U) (j : Fin m) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    a j q ∈ U := by
  obtain ⟨-, -, ha, -, -, -, -, hend, -⟩ := h
  obtain ⟨i, i', hi⟩ := hend j
  have h1 : a j (1, 0) ∈ U := (hi 0 (by norm_num)).2 ▸ hξ _
  exact (((isPreconnected_Icc.prod isPreconnected_Icc).image _
    (ha j).continuousOn).subset_isClopen hU ⟨_, mem_image_of_mem _ (by norm_num), h1⟩)
    (mem_image_of_mem _ hq)

/-- The bands and rectangles of a tangle restrict to an open and closed part of the manifold which
contains the ends. -/
theorem exists_isRelLinkParam_restrict {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]
    {U : Opens W} (hU : IsClosed (U : Set W)) {k n m : ℕ} {ξ : Fin k → ℝ → U}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam (𝓡∂ (2 + 1)) univ (fun i t => (ξ i t : W)) b a) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U) (a' : Fin m → ℝ × ℝ → U),
      IsRelLinkParam (𝓡∂ (2 + 1)) univ ξ b' a' ∧ bandSet b' = Subtype.val ⁻¹' bandSet b ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (a' j q : W) = a j q) ∧
      ∀ x : U, (∃ (j : Fin m) (t r : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ |r| ≤ 1 ∧ a j (t, r) = (x : W)) ↔
        ∃ (j : Fin m) (t r : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ |r| ≤ 1 ∧ a' j (t, r) = x := by
  classical
  have haU : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ U := fun j _ =>
    arc_mem h ⟨hU, U.2⟩ (fun i => (ξ i 0).2) j
  obtain ⟨hb, -, ha, had, hai, hab, hmem, hend, hall⟩ := h
  have hval : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Subtype.val : U → W) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hr : range (Subtype.val : U → W) = U := Subtype.range_coe
  obtain ⟨n', e, b', hei, hb', he⟩ := OtherBridge.exists_lift (f := (Subtype.val : U → W))
    (hr ▸ ⟨hU, U.2⟩) fun i => (hb.1 i).continuous
  let a' : Fin m → ℝ × ℝ → U := fun j q =>
    if hq : a j q ∈ U then ⟨a j q, hq⟩ else ⟨a j (1, 0), haU j _ (by norm_num)⟩
  have ha' : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (a' j q : W) = a j q := fun j q hq => by
    simp only [a', dif_pos (haU j q hq)]
  have hbs := OtherBridge.bandSet_lift (f := (Subtype.val : U → W)) Subtype.val_injective hb' he
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (a' j) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun j q hq => Manifold.contMDiffWithinAt_opens_iff.2
      ((ha j q hq).congr (fun q hq => ha' j q hq) (ha' j q hq))
  refine ⟨n', b', a', ⟨OtherBridge.isBandFamily_lift hval Subtype.val_injective hb hei hb',
    fun i s t _ => by rw [interior_univ]; exact mem_univ _, hsm, fun j q hq => ?_,
    fun j j' q hq q' hq' e' => hai j j' q hq q' hq' ?_, fun i j s t ht q hq e' =>
      hab (e i) j s t ht q hq ?_, fun j q hq => ⟨mem_univ _, ?_⟩, fun j => ?_, fun i => ?_⟩,
    hbs, ha', fun x => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))) q hq).uniqueMDiffWithinAt
    refine Injective.of_comp (f := mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : U → W)
      (a' j q)) ?_
    have h1 := (mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
      (f₁ := (Subtype.val : U → W) ∘ a' j) (fun q hq => ha' j q hq) (ha' j q hq)).symm.trans
      (mfderiv_comp_mfderivWithin q ((hval _).mdifferentiableAt (by simp))
        ((hsm j q hq).mdifferentiableWithinAt (by simp)) hu)
    exact (congrArg (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => Injective T) h1).mp
      (had j q hq)
  · rw [← ha' j q hq, ← ha' j' q' hq', e']
  · rw [← hb', e', ha' j q hq]
  · rw [← (hmem j q hq).2]
    simp only [regionBoundary, frontier_univ, empty_union, univ_inter]
    rw [ModelWithCorners.boundary_open, mem_preimage, ha' j q hq]
  · obtain ⟨i, i', hi⟩ := hend j
    refine ⟨i, i', fun t ht => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · exact (ha' j _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩).trans (hi t ht).1
    · exact (ha' j _ ⟨⟨zero_le_one, le_rfl⟩, ht⟩).trans (hi t ht).2
  · obtain ⟨j, h | h⟩ := hall i
    · exact ⟨j, .inl (Subtype.ext ((ha' j _ (by norm_num)).trans h))⟩
    · exact ⟨j, .inr (Subtype.ext ((ha' j _ (by norm_num)).trans h))⟩
  · constructor
    · rintro ⟨j, t, r, h0, h1, hr, hx⟩
      exact ⟨j, t, r, h0, h1, hr, Subtype.ext ((ha' j _ ⟨⟨h0, h1⟩, abs_le.1 hr⟩).trans hx)⟩
    · rintro ⟨j, t, r, h0, h1, hr, rfl⟩
      exact ⟨j, t, r, h0, h1, hr, (ha' j _ ⟨⟨h0, h1⟩, abs_le.1 hr⟩).symm⟩

/-- A tangle restricts to an open and closed part of the manifold which contains the collar. -/
theorem isTangle_restrict {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → W} {L : Set W} (hL : P.IsTangle c L)
    {U : Opens W} (hU : IsClosed (U : Set W)) (hc : ∀ q, c q ∈ U) :
    P.IsTangle (fun q => (⟨c q, hc q⟩ : U)) (Subtype.val ⁻¹' L) := by
  obtain ⟨⟨⟨n₀, m₀, b₀, a₀, ⟨⟨δ, hδ, h₀⟩, htr⟩, e₀⟩, n, m, b, a, h, e⟩, ε, hε, hL'⟩ := hL
  refine ⟨⟨?_, ?_⟩, ε, hε, fun q hq => hL' q hq⟩
  · subst e₀
    obtain ⟨n', b', a', h', hbs, ha', har⟩ := exists_isRelLinkParam_restrict hU
      (ξ := fun i t => ⟨c (Manifold.halfLineMk 0, P.cable i (δ i * t)), hc _⟩) h₀
    refine ⟨n', m₀, b', a', ⟨⟨δ, hδ, h'⟩, ?_⟩, ?_⟩
    · intro j q hq hq0 q' hq' hne p hp hpb hp0 e'
      obtain ⟨-, -, hsm, -⟩ := h'
      have hval : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Subtype.val : U → W) :=
        Manifold.isLocalDiffeomorph_subtype_val U
      refine htr j q hq hq0 q' hq' hne ((Subtype.val : U → W) ∘ p)
        (hval.contMDiff.comp_contMDiffOn hp) (fun u hu => ?_)
        ((congrArg Subtype.val hp0).trans (ha' j q hq)) ?_
      · have h1 := hpb u hu
        simp only [regionBoundary, frontier_univ, empty_union, univ_inter] at h1 ⊢
        rw [ModelWithCorners.boundary_open] at h1
        exact h1
      · have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hu0 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) 0 :=
          ((uniqueDiffOn_Icc one_pos) 0 hz).uniqueMDiffWithinAt
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
          (((uniqueDiffOn_Icc one_pos).prod
            (uniqueDiffOn_Icc (by norm_num))) q hq).uniqueMDiffWithinAt
        have h1 := mfderiv_comp_mfderivWithin (0 : ℝ) ((hval _).mdifferentiableAt (by simp))
          ((hp 0 hz).mdifferentiableWithinAt (by simp)) hu0
        have h2 := (mfderivWithin_congr (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
          (f₁ := (Subtype.val : U → W) ∘ a' j) (fun q hq => ha' j q hq) (ha' j q hq)).symm.trans
          (mfderiv_comp_mfderivWithin q ((hval _).mdifferentiableAt (by simp))
            ((hsm j q hq).mdifferentiableWithinAt (by simp)) hu)
        let D : U → EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
          fun x => mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : U → W) x
        have h3 := congrArg₂ (fun (x : U) (v : EuclideanSpace ℝ (Fin (2 + 1))) => D x v) hp0 e'
        have h1' := congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => T 1) h1
        have h2' := congrArg
          (fun T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => T (q' - q)) h2
        exact h1'.trans (h3.trans h2'.symm)
    · rw [hbs, preimage_union]
      congr 1
      ext x
      exact har x
  · subst e
    obtain ⟨n', b', a', h', hbs, -, har⟩ := exists_isRelLinkParam_restrict hU
      (ξ := fun i t => ⟨c (Manifold.halfLineMk 0, P.cable i t), hc _⟩) h
    refine ⟨n', m, b', a', h', ?_⟩
    rw [hbs, preimage_union]
    congr 1
    ext x
    exact har x

variable {p : ℕ} {A : ℂˣ}

/-- Two fillings whose glued values are proportional have proportional vectors. -/
theorem mk_eq_smul_mk_of_isGluedValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {F G : PointFilling P} {x : ℂ} (h : ∀ t : PointFilling.Test P, ∃ y,
      F.IsGluedValue p A t.2.1 t.2.2.1 (x * y) ∧ G.IsGluedValue p A t.2.1 t.2.2.1 y) :
    PointStateSpace.mk p A F = x • PointStateSpace.mk p A G := by
  have h0 := PointStateSpace.mkLinear_eq_zero_of_testEval hp hA
    (a := Finsupp.single F 1 - Finsupp.single G x) fun t => by
      obtain ⟨y, hF, hG⟩ := h t
      rw [map_sub, PointFilling.testEval_single, PointFilling.testEval_single,
        PointFilling.testValue_eq hp hA hF, PointFilling.testValue_eq hp hA hG, one_mul, sub_self]
  rwa [map_sub, PointStateSpace.mkLinear_single, PointStateSpace.mkLinear_single, one_smul,
    sub_eq_zero] at h0

/-- **The vector of a 3-manifold with boundary a connected surface** is that of its component at the
surface times the invariant of its closed components. -/
theorem exists_mk_eq_smul_mk [ConnectedSpace S.surface.carrier] (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hκ : kappa p A ≠ 0) (F : PointFilling P) :
    ∃ (R : ExtendedBordismB F.1.1 ExtendedSurface.empty)
      (L : FramedLink (𝓡∂ (2 + 1)) R.toBordismB.carrier) (x : ℂ) (G : PointFilling P),
      IsExtendedValue p A R L x ∧ ConnectedSpace G.2.1.toBordismB.carrier ∧
        PointStateSpace.mk p A F = x • PointStateSpace.mk p A G := by
  obtain ⟨⟨E, hE⟩, ⟨M, w⟩, LF, hLF⟩ := F
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  obtain ⟨s₀⟩ := ‹ConnectedSpace S.surface.carrier›.toNonempty
  have hM := M.isLocalDiffeomorph_outCollar
  let U : Opens M.carrier := ⟨connectedComponent (M.outCollar (Manifold.halfLineMk 0, s₀)),
    isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set M.carrier) := isClosed_connectedComponent
  let V : Opens M.carrier := ⟨(U : Set M.carrier)ᶜ, hU.isOpen_compl⟩
  have hV : IsClosed (V : Set M.carrier) := U.2.isClosed_compl
  have hoU : ∀ q, M.outCollar q ∈ U := fun q =>
    (isPreconnected_range hM.contMDiff.continuous).subset_connectedComponent
      (mem_range_self _) (mem_range_self q)
  have : IsEmpty E.surface.carrier := hE
  have he : IsEmpty ExtendedSurface.empty.surface.carrier := ExtendedSurface.isEmpty_surface_empty
  have h1 : IsEmpty (EuclideanHalfSpace 1 × ExtendedSurface.empty.surface.carrier) :=
    Prod.isEmpty_right
  have h2 : IsEmpty (EuclideanHalfSpace 1 × E.surface.carrier) := Prod.isEmpty_right
  have hbd : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary M.carrier ↔ x ∈ M.outCollar '' {q | q.1.1 0 = 0} :=
    fun x => by
      rw [M.boundary_eq]
      exact or_iff_right fun ⟨q, _⟩ => h2.elim q
  let M₀ : BordismB ExtendedSurface.empty.surface S.surface :=
    FurtherTheorems.StableTheory.part M U hU (c := isEmptyElim) (d := M.outCollar) isEmptyElim
      isEmptyElim isEmptyElim hM M.injective_outCollar M.reverses_outCollar
      (disjoint_left.2 fun _ ⟨q, _⟩ => isEmptyElim q) isEmptyElim hoU fun x _ => by
        rw [hbd]
        exact ⟨Or.inr, fun h => h.resolve_left fun ⟨q, _⟩ => isEmptyElim q⟩
  let R : BordismB E.surface ExtendedSurface.empty.surface :=
    FurtherTheorems.StableTheory.part M V hV (c := isEmptyElim) (d := isEmptyElim) isEmptyElim
      isEmptyElim isEmptyElim isEmptyElim isEmptyElim isEmptyElim
      (disjoint_left.2 fun _ ⟨q, _⟩ => isEmptyElim q) isEmptyElim isEmptyElim fun x hx => by
        rw [hbd]
        refine iff_of_false ?_ ?_
        · rintro ⟨q, -, rfl⟩
          exact hx (hoU q)
        · rintro (⟨q, _⟩ | ⟨q, _⟩) <;> exact isEmptyElim q
  have hg : BordismB.IsGluing R M₀ M Subtype.val Subtype.val :=
    .mk continuous_subtype_val continuous_subtype_val Subtype.val_injective Subtype.val_injective
      (eq_univ_of_forall fun x => (em (x ∈ U)).symm.imp (fun hx => ⟨⟨x, hx⟩, rfl⟩) fun hx =>
        ⟨⟨x, hx⟩, rfl⟩)
      (fun w₁ w₂ => iff_of_false (fun h => w₁.2 (h ▸ w₂.2)) fun ⟨y, _⟩ => he.elim y)
      (fun x _ => Manifold.isLocalDiffeomorph_subtype_val V x)
      (fun x _ => M.orientation.restrictOpens_preserves V x)
      (fun x _ => Manifold.isLocalDiffeomorph_subtype_val U x)
      (fun x _ => M.orientation.restrictOpens_preserves U x) (fun y => he.elim y)
      ⟨1, one_pos, fun q => isEmptyElim q⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  have hG : (⟨R, 0⟩ : ExtendedBordismB E ExtendedSurface.empty).IsGluing ⟨M₀, w⟩
      (⟨M, w⟩ : ExtendedBordismB E S) Subtype.val Subtype.val := by
    obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        ExtendedSurface.empty.surface.carrier ℝ 1) :=
      AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
    refine ⟨hg, β, hβ, ?_⟩
    rw [Subsingleton.elim (M₀.pullLagrangian S.lagrangian) ExtendedSurface.empty.lagrangian,
      LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
        rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply], sub_zero, zero_add]
  have hT₀ : P.IsTangle M₀.outCollar (Subtype.val ⁻¹' LF) := isTangle_restrict hLF hU hoU
  obtain ⟨L, hL⟩ : ∃ L : FramedLink (𝓡∂ (2 + 1)) R.carrier,
      (L : Set R.carrier) = Subtype.val ⁻¹' LF := by
    obtain ⟨⟨-, n, m, b, a, h, rfl⟩, -⟩ := hLF
    obtain ⟨L, hL⟩ := OtherBridge.exists_framedLink_preimage
      (Manifold.isLocalDiffeomorph_subtype_val V) Subtype.val_injective
      (by rw [Subtype.range_coe]; exact hV) ⟨bandSet b, n, b, h.1, rfl⟩
    refine ⟨L, hL.trans (Subset.antisymm (preimage_mono subset_union_left) ?_)⟩
    rintro x (hx | ⟨j, t, r, h0, h1, hr, hx⟩)
    · exact hx
    · exact (x.2 (hx ▸ arc_mem h ⟨hU, U.2⟩ (fun _ => hoU _) j ⟨⟨h0, h1⟩, abs_le.1 hr⟩)).elim
  have hT : (BandedPoints.empty ExtendedSurface.empty).IsTangle R.outCollar (L : Set R.carrier) :=
    (PointStateSpace.isTangle_empty_outCollar_iff ⟨R, 0⟩ _).2 ⟨L, rfl⟩
  have hset : LF = Subtype.val '' (L : Set R.carrier) ∪
      Subtype.val '' (Subtype.val ⁻¹' LF : Set M₀.carrier) := by
    refine Subset.antisymm (fun z hz => (em (z ∈ U)).symm.imp (fun hz' => ⟨⟨z, hz'⟩, ?_, rfl⟩)
      fun hz' => ⟨⟨z, hz'⟩, hz, rfl⟩) (union_subset ?_ (image_preimage_subset _ _))
    · rw [hL]
      exact hz
    · rw [hL]
      exact image_preimage_subset _ _
  let F : PointFilling P := ⟨⟨E, hE⟩, ⟨M, w⟩, LF, hLF⟩
  let G : PointFilling P := ⟨⟨ExtendedSurface.empty, he⟩, ⟨M₀, w⟩, Subtype.val ⁻¹' LF, hT₀⟩
  obtain ⟨x, hx⟩ := exists_isExtendedValue p A (⟨R, 0⟩ : ExtendedBordismB E ExtendedSurface.empty) L
  refine ⟨⟨R, 0⟩, L, x, G, hx, isConnected_iff_connectedSpace.1 isConnected_connectedComponent,
    mk_eq_smul_mk_of_isGluedValue hp hA (F := F) (G := G) ?_⟩
  rintro ⟨⟨E', hE'⟩, N, KN, hKN⟩
  obtain ⟨N', l₁, l₂, hN⟩ :=
    ExtendedBordismB.exists_extendedGluing (⟨M₀, w⟩ : ExtendedBordismB ExtendedSurface.empty S) N
  obtain ⟨K', hK'⟩ := hT₀.exists_framedLink_union hN.1 hKN
  obtain ⟨y, hy⟩ := exists_isExtendedValue p A N' K'
  refine ⟨y, (QuantumAction.isGluedValue_iff_of_isGluing
    (F := (⟨⟨E, hE⟩, ⟨R, 0⟩, L, hT⟩ : PointFilling (BandedPoints.empty ExtendedSurface.empty)))
    hLF hG hset hKN hN).2 ?_, N', K', l₁, l₂, hN, hK', hy⟩
  rw [union_comm, ← hK']
  exact (Checks.PointVectors.isGluedValue_iff hκ _ (L := L) rfl _).2 ⟨x, y, hx, hy, rfl⟩

end FurtherNotions.GilmerMasbaum
