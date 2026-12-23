/-
Symmetries of two four-manifolds with a common part have the same sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CommonPart

/-!
# Signs of symmetries which correspond

Two four-manifolds with bundles have an open part in common.  A symmetry of the first one moves
points of a compact subset of that part alone, and it corresponds to a symmetry of the second one
which reverses orientations of the linearised equations.  Then it reverses them as well, on whatever
equations with the same symbols.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.HasSign`: the sign of a symmetry on
  the linearised equations of a bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsReversing.hasSign`: **the sign of
  a symmetry** which corresponds to one that reverses orientations.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph M N}

namespace MetricFrame.IsIdentification

variable (h : T.IsIdentification T' j)
include h

/-- A metric on a part of a manifold is extended to an isometric manifold. -/
theorem exists_posDef {G : T.Stretch} (hG : ∀ x, (G.toFun x).PosDef) {χ : N → ℝ}
    (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ) (h01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hs : tsupport χ ⊆ j.target) :
    ∃ G' : T'.Stretch, (∀ y, (G'.toFun y).PosDef) ∧
      ∀ x ∈ j.source, χ (j x) = 1 → G'.toFun (j x) = G.toFun x := by
  have hp (y : N) : ((1 - χ y) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      χ y • G.toFun (j.symm y)).PosDef :=
    convex_posDef n Matrix.PosDef.one (hG _) (sub_nonneg.2 (h01 y).2) (h01 y).1
      (sub_add_cancel 1 _)
  refine ⟨⟨fun y => (1 - χ y) • (1 : Matrix (Fin n) (Fin n) ℝ) + χ y • G.toFun (j.symm y),
    fun y => (hp y).det_pos, fun k a b y hy => ContMDiffAt.contMDiffWithinAt ?_⟩, hp,
      fun x hx h1 => ?_⟩
  · have h1 (y : N) : (T'.turn k y * ((1 - χ y) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        χ y • G.toFun (j.symm y)) * (T'.turn k y)ᵀ) a b =
          (1 - χ y) * (1 : Matrix (Fin n) (Fin n) ℝ) a b +
            χ y * (T'.turn k y * G.toFun (j.symm y) * (T'.turn k y)ᵀ) a b := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        T'.turn_mul_transpose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [h1]
    refine ((contMDiffAt_const.sub hχ.contMDiffAt).mul contMDiffAt_const).add ?_
    by_cases hy' : y ∈ tsupport χ
    · exact hχ.contMDiffAt.mul ((h.contMDiffAt_turned (isSmoothFamily_const (P := ℝ) G) (l := 0)
        (hs hy') hy a b).comp y (contMDiffAt_const.prodMk contMDiffAt_id))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · simp [h1, j.left_inv hx]

/-- Maps which correspond have the same derivatives. -/
theorem derivMatrix_eq {r : M → M} {r' : N → N} {x : M} (hx : x ∈ j.source) (hrx : r x ∈ j.source)
    (hr : MDifferentiableAt I I r x) (hr' : MDifferentiableAt I' I' r' (j x))
    (hjr : r' ∘ j =ᶠ[𝓝 x] j ∘ r) : T'.derivMatrix T' r' (j x) = T.derivMatrix T r x := by
  refine T'.eq_of_sum_smul_frame_eq (x := r' (j x)) fun i => ?_
  have hj {x : M} (hx : x ∈ j.source) : MDifferentiableAt I I' j x :=
    (h.contMDiffAt hx).mdifferentiableAt (by simp)
  have h1 : mfderiv I' I' r' (j x) (mfderiv I I' j x (T.frame i x)) =
      mfderiv I I' j (r x) (mfderiv I I r x (T.frame i x)) :=
    congrArg (fun L : E →L[ℝ] E' => L (T.frame i x)) ((mfderiv_comp x hr' (hj hx)).symm.trans
      (hjr.mfderiv_eq.trans (mfderiv_comp x (hj hrx) hr)))
  have h2 (l : Fin n) : mfderiv I I' j (r x) (T.frame l (r x)) = (T'.frame l (r' (j x)) : E') :=
    (h.mfderiv_frame l _ hrx).trans
      (congrArg (fun y => (T'.frame l y : E')) hjr.self_of_nhds.symm)
  refine (T'.mfderiv_frame_eq_sum T' r' (j x) i).symm.trans
    ((congrArg (mfderiv I' I' r' (j x)) (h.mfderiv_frame i x hx).symm).trans (h1.trans ?_))
  refine (congrArg (mfderiv I I' j (r x)) (T.mfderiv_frame_eq_sum T r x i)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact (map_smul _ _ _).trans (congrArg (_ • ·) (h2 l))

end MetricFrame.IsIdentification

end Metric

/-- Isomorphisms of the values are determined by the action on one-forms. -/
private theorem clm_ext {L L' : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (h : ∀ v, toForm (L v) = toForm (L' v)) : L = L' :=
  ContinuousLinearMap.ext fun v => toForm.injective (h v)

private theorem valueTurn_one : valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  rw [valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, symbolMatrix]

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {r : OpenPartialHomeomorph M M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M}
  (h : F.IsEquivalence F r U C) {G : T.Stretch}

section Identity

variable {x : M} (hr : r =ᶠ[𝓝 x] id)
include hr

/-- The metric which is carried back where a symmetry is the identity. -/
private theorem comap_toFun (hG : (G.toFun x).PosDef) :
    (G.comap h.contMDiff h.det_derivMatrix_pos).toFun x = G.toFun x := by
  have h1 : G.comapMatrix T r x = G.toFun x := by
    rw [MetricFrame.Stretch.comapMatrix, MetricFrame.derivMatrix_eq_one hr, inv_one, mul_one,
      hr.self_of_nhds, id]
  have h2 : (G.toFun x)ᵀ = G.toFun x := by simpa using hG.isHermitian.eq
  have h3 : (G.comapMatrix T r x)ᵀ * G.comapMatrix T r x = G.toFun x * G.toFun x := by
    rw [h1, h2]
  exact (congrArg CFC.sqrt h3).trans (CFC.sqrt_mul_self _ hG.posSemidef.nonneg)

variable (hU : U x = .refl ℝ ℍ[ℝ])
include hU

omit [FiniteDimensional ℝ E] in
/-- The one-forms which correspond where a symmetry is the identity. -/
private theorem variation_eq_id : (h.variation x : ImaginaryForm 4 →L[ℝ] _) = .id ℝ _ :=
  clm_ext fun v => by
    refine (h.toForm_variation x v).trans ?_
    rw [MetricFrame.derivMatrix_eq_one hr, hU]
    exact congrArg (fun L : _ →L[ℝ] _ => L (toForm v)) formMap_one_id

/-- The values which correspond where a symmetry is the identity. -/
private theorem value_eq_id (hG : (G.toFun x).PosDef) {L : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (hL : ∀ v, toForm (L v) = formMap (valueTurn ((G.comap h.contMDiff
      h.det_derivMatrix_pos).turnAlong G r x)) (U x).symm (toForm v)) : L = .id ℝ _ :=
  clm_ext fun v => by
    rw [hL, MetricFrame.Stretch.turnAlong, comap_toFun h hr hG, MetricFrame.derivMatrix_eq_one hr,
      mul_one, hr.self_of_nhds, id, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit,
      valueTurn_one, hU]
    exact congrArg (fun L : _ →L[ℝ] _ => L (toForm v)) formMap_one_id

end Identity

variable {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {r' : OpenPartialHomeomorph N N} {U' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : Set N}
  (h' : F'.IsEquivalence F' r' U' C') {G₁ : T'.Stretch} {j : OpenPartialHomeomorph M N}
  (hj : T.IsIdentification T' j) {x : M} (hx : x ∈ j.source) (hrx : r x ∈ j.source)
  (hjr : r' ∘ j =ᶠ[𝓝 x] j ∘ r)

include hj hx hrx hjr

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem derivMatrix_eq (h : F.IsEquivalence F r U C) (h' : F'.IsEquivalence F' r' U' C') :
    T'.derivMatrix T' r' (j x) = T.derivMatrix T r x :=
  hj.derivMatrix_eq hx hrx (h.contMDiff.mdifferentiableAt (by simp))
    (h'.contMDiff.mdifferentiableAt (by simp)) hjr

/-- The metrics which are carried back correspond. -/
private theorem comap_eq (hG : G₁.toFun (j (r x)) = G.toFun (r x)) :
    (G₁.comap h'.contMDiff h'.det_derivMatrix_pos).toFun (j x) =
      (G.comap h.contMDiff h.det_derivMatrix_pos).toFun x := by
  have h1 : G₁.comapMatrix T' r' (j x) = G.comapMatrix T r x := by
    rw [MetricFrame.Stretch.comapMatrix, derivMatrix_eq hj hx hrx hjr h h']
    exact congrArg (· * _) ((congrArg G₁.toFun hjr.self_of_nhds).trans hG)
  show CFC.sqrt ((G₁.comapMatrix T' r' (j x))ᵀ * G₁.comapMatrix T' r' (j x)) = _
  rw [h1]
  rfl

variable (hU : U' (j x) = U x)
include hU

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem variation_eq :
    (h'.variation (j x) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) = h.variation x :=
  clm_ext fun v => by
    refine (h'.toForm_variation (j x) v).trans ((h.toForm_variation x v).trans ?_).symm
    rw [derivMatrix_eq hj hx hrx hjr h h', hU]

/-- The values which correspond. -/
private theorem value_eq (hG : G₁.toFun (j (r x)) = G.toFun (r x))
    {L L' : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (hL : ∀ v, toForm (L v) = formMap (valueTurn ((G.comap h.contMDiff
      h.det_derivMatrix_pos).turnAlong G r x)) (U x).symm (toForm v))
    (hL' : ∀ v, toForm (L' v) = formMap (valueTurn ((G₁.comap h'.contMDiff
      h'.det_derivMatrix_pos).turnAlong G₁ r' (j x))) (U' (j x)).symm (toForm v)) : L' = L :=
  clm_ext fun v => by
    have h1 : G₁.toFun (r' (j x)) = G.toFun (r x) :=
      (congrArg G₁.toFun hjr.self_of_nhds).trans hG
    rw [hL, hL', MetricFrame.Stretch.turnAlong, MetricFrame.Stretch.turnAlong,
      comap_eq h h' hj hx hrx hjr hG, derivMatrix_eq hj hx hrx hjr h h', h1, hU]

end Equivalence

/-- A cut-off function of a part which two manifolds have in common. -/
private theorem exists_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [T2Space N] {j : OpenPartialHomeomorph M N}
    (hj : ContMDiffOn I' I ∞ j.symm j.target) {C : Set M} (hC : IsCompact C) (hCj : C ⊆ j.source) :
    ∃ (f : M → ℝ) (f' : N → ℝ) (K : Set M), ContMDiff I 𝓘(ℝ) ∞ f ∧ ContMDiff I' 𝓘(ℝ) ∞ f' ∧
      IsCompact K ∧ K ⊆ j.source ∧ (∀ x ∈ C, f x = 1) ∧ (∀ x ∉ K, f x = 0) ∧
        (∀ y ∉ j '' K, f' y = 0) ∧ ∀ x ∈ j.source, f' (j x) = f x := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hCK, hKj⟩ := exists_compact_between hC j.open_source hCj
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hC.isClosed hCK
  have hK' : IsClosed (j '' K) := (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
  let f' (y : N) : ℝ := if y ∈ j '' K then f (j.symm y) else 0
  have h1 {y : N} (hy : y ∈ j.target) : f' y = f (j.symm y) := by
    by_cases hyK : y ∈ j '' K
    · exact if_pos hyK
    · refine (if_neg hyK).trans (hf0 _ fun h => hyK ⟨_, h, j.right_inv hy⟩).symm
  refine ⟨f, f', K, f.contMDiff, fun y => ?_, hK, hKj, fun x hx => hf1.self_of_nhdsSet x hx, hf0,
    fun y hy => if_neg hy, fun x hx => (h1 (j.map_source hx)).trans (by rw [j.left_inv hx])⟩
  by_cases hy : y ∈ j '' K
  · have hyt : y ∈ j.target := by
      obtain ⟨x, hx, rfl⟩ := hy
      exact j.map_source (hKj hx)
    refine (f.contMDiff.contMDiffAt.comp y (hj.contMDiffAt
      (j.open_target.mem_nhds hyt))).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hyt] with z hz using h1 hz
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK'.isOpen_compl.mem_nhds hy] with z hz using if_neg hz

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {r : OpenPartialHomeomorph M M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [SigmaCompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {r' : OpenPartialHomeomorph N N} {U' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : Set N}
  {h' : F'.IsEquivalence F' r' U' C'}

/-- **The sign of a symmetry** on linearised equations.  They vary along a path from a metric `G` to
the metric which is carried back, and the symmetry carries the first one to the last one. -/
def QuaternionBundle.IsEquivalence.HasSign (h : F.IsEquivalence F r U C) (s : ℤ) : Prop :=
  ∀ G : T.Stretch, (∀ x, (G.toFun x).PosDef) →
    let G' := G.comap h.contMDiff h.det_derivMatrix_pos
    ∀ (D : ℝ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
      (b : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) (o : Orientation D)
      (a : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets)
      (β : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
      (O : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) (s' : ℤ),
      Continuous D → (∀ t, IsFredholm (D t)) → F.imaginaryForms.IsLowerTerm b →
      (∀ t, F.imaginaryForms.HasSymbol (fun x => metricSymbol ((1 - Real.smoothTransition t) •
        G.toFun x + Real.smoothTransition t • G'.toFun x)) b (D t)) →
      o.IsTurned o 0 1 a β s' → F.imaginaryForms.IsMotion a β r (fun x => h.variation x) O →
      (∀ x v, toForm (O x v) = formMap (valueTurn (G'.turnAlong G r x)) (U x).symm (toForm v)) →
      s' = s

/-- **The sign of a symmetry** which corresponds to one that reverses orientations. -/
theorem QuaternionBundle.IsEquivalence.IsReversing.hasSign (hrev : h'.IsReversing)
    (h : F.IsEquivalence F r U C) (hr0 : ∀ x ∉ C, r x = x) {j : OpenPartialHomeomorph M N}
    (hj : F.toMetricBundle.IsIdentification F'.toMetricBundle j) (hCj : C ⊆ j.source)
    (hjr : ∀ x ∈ C, r' (j x) = j (r x) ∧ U' (j x) = U x)
    (hr' : ∀ y ∉ j '' C, r' y = y ∧ U' y = .refl ℝ ℍ[ℝ]) : h.HasSign (-1) := by
  intro G hG
  dsimp only
  intro D b o a β O s hD hf hb hσ ht hm hO
  obtain ⟨f, f', K, hfs, hfs', hK, hKj, hfC, hfK, hfK', hff'⟩ :=
    exists_cut (I := I) hj.contMDiffOn_symm h.isCompact hCj
  have hK' : IsCompact (j '' K) := hK.image_of_continuousOn (j.continuousOn.mono hKj)
  have hKj' : j '' K ⊆ j.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact j.map_source (hKj hx)
  -- the metric on the second manifold
  have hχ : tsupport (fun y => Real.smoothTransition (4 * f' y)) ⊆ j '' K :=
    closure_minimal (fun y hy => by_contra fun h => hy (by simp [hfK' y h])) hK'.isClosed
  obtain ⟨G₁, hG₁, hGG₁⟩ := hj.toIsIdentification.exists_posDef hG
    (χ := fun y => Real.smoothTransition (4 * f' y))
      (Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.mul hfs'))
      (fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) (hχ.trans hKj')
  obtain ⟨D', b', o', a', β', O', hD', hf₁', hb', hσ', ht', hm', hO'⟩ := hrev G₁ hG₁
  have hC := h.isCompact
  have hrC {x : M} (hx : x ∈ C) : r x ∈ C := by
    by_contra h1
    exact h1 (by rwa [r.injOn (h.mem_source (r x)) (h.mem_source x) (hr0 _ h1)])
  have hrj {x : M} (hx : x ∈ j.source) : r x ∈ j.source := by
    by_cases hxC : x ∈ C
    · exact hCj (hrC hxC)
    · rwa [hr0 x hxC]
  have hjr' {x : M} (hx : x ∈ j.source) : r' (j x) = j (r x) ∧ U' (j x) = U x := by
    by_cases hxC : x ∈ C
    · exact hjr x hxC
    · have h1 : j x ∉ j '' C := by
        rintro ⟨z, hz, hzx⟩
        exact hxC (j.injOn (hCj hz) hx hzx ▸ hz)
      rw [hr0 x hxC, h.lift_eq hxC]
      exact hr' _ h1
  have hne {x : M} (hx : x ∈ j.source) : r' ∘ j =ᶠ[𝓝 x] j ∘ r := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using (hjr' hy).1
  have hfr (x : M) : f (r x) = f x ∨ f (r x) = 1 := by
    by_cases hxC : x ∈ C
    · exact .inr (hfC _ (hrC hxC))
    · exact .inl (congrArg f (hr0 x hxC))
  have hG' {x : M} (hx : 1 / 4 ≤ f x) : G₁.toFun (j x) = G.toFun x := by
    have hxj : x ∈ j.source := hKj (by_contra fun h => by norm_num [hfK x h] at hx)
    refine hGG₁ x hxj (Real.smoothTransition.one_of_one_le ?_)
    rw [hff' x hxj]
    linarith
  have hGr {x : M} (hx : 1 / 4 ≤ f x) : G₁.toFun (j (r x)) = G.toFun (r x) :=
    hG' (by rcases hfr x with h | h <;> rw [h] <;> linarith)
  -- the points at which nothing moves
  have hxC {x : M} (hx : 4 * f x - 2 < 1 / 2) : x ∉ C := fun h => by norm_num [hfC x h] at hx
  have hyC {y : N} (hy : 4 * f' y - 2 < 1 / 2) : y ∉ j '' C := by
    rintro ⟨x, hx, rfl⟩
    rw [hff' x (hCj hx)] at hy
    exact hxC hy hx
  have hid {x : M} (hx : x ∉ C) : r =ᶠ[𝓝 x] id := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy using hr0 y hy
  have hid' {y : N} (hy : y ∉ j '' C) : r' =ᶠ[𝓝 y] id := by
    filter_upwards [(hC.image_of_continuousOn
      (j.continuousOn.mono hCj)).isClosed.isOpen_compl.mem_nhds hy] with z hz using (hr' z hz).1
  refine Orientation.IsTurned.eq_of_isLowerPart (h := fun x => 4 * f x - 2)
    (h' := fun y => 4 * f' y - 2) (j := j.restrOpen {x | 1 / 4 < f x}
      (isOpen_lt continuous_const hfs.continuous)) ?_ ?_ ?_ ?_ ?_ ?_ hb hb' hσ hσ' ?_ ?_ ?_ hD hD'
        hf hf₁' ht ht' hm hm' ?_ ?_ ?_
  · refine ⟨?_, ?_, fun x hx => ?_⟩
    · ext x
      refine ⟨fun hx => ?_, fun hx => ⟨hKj (by_contra fun h => ?_), ?_⟩⟩
      · have h1 : 1 / 4 < f x := hx.2
        show -(4 * f x - 2) < 1
        linarith
      · have h1 : -(4 * f x - 2) < 1 := hx
        norm_num [hfK x h] at h1
      · have h1 : -(4 * f x - 2) < 1 := hx
        show 1 / 4 < f x
        linarith
    · ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · have h1 : 1 / 4 < f (j.symm y) := hy.2
        rw [← hff' _ (j.map_target hy.1), j.right_inv hy.1] at h1
        show -(4 * f' y - 2) < 1
        linarith
      · have h1 : -(4 * f' y - 2) < 1 := hy
        have h2 : y ∈ j '' K := by_contra fun h => by norm_num [hfK' y h] at h1
        refine ⟨hKj' h2, ?_⟩
        show 1 / 4 < f (j.symm y)
        rw [← hff' _ (j.map_target (hKj' h2)), j.right_inv (hKj' h2)]
        linarith
    · have h1 : x ∈ j.source := hKj (by_contra fun h => by norm_num [hfK x h] at hx)
      show -(4 * f' (j x) - 2) = -(4 * f x - 2)
      rw [hff' x h1]
  · exact (hj.restrOpen _).forms.restrict _ _
  · exact (contMDiff_const.mul hfs).sub contMDiff_const
  · exact (contMDiff_const.mul hfs').sub contMDiff_const
  · refine hK.of_isClosed_subset (isClosed_le continuous_const
      ((continuous_const.mul hfs.continuous).sub continuous_const)) fun x hx => ?_
    by_contra h1
    norm_num [hfK x h1] at hx
  · refine hK'.of_isClosed_subset (isClosed_le continuous_const
      ((continuous_const.mul hfs'.continuous).sub continuous_const)) fun y hy => ?_
    by_contra h1
    norm_num [hfK' y h1] at hy
  · intro t x hx
    have h1 : 1 / 4 ≤ f x := le_of_lt hx.2
    exact congrArg metricSymbol (congrArg₂ (fun A B => (1 - Real.smoothTransition t) • A +
      Real.smoothTransition t • B) (hG' h1) (comap_eq h h' hj.toIsIdentification hx.1 (hrj hx.1)
        (hne hx.1) (hGr h1)))
  · intro t t' x hx
    simp only [comap_toFun h (hid (hxC hx)) (hG x), ← add_smul, sub_add_cancel]
  · intro t t' y hy
    simp only [comap_toFun h' (hid' (hyC hy)) (hG₁ y), ← add_smul, sub_add_cancel]
  · exact fun x hx => ⟨hr0 x (hxC hx), variation_eq_id h (hid (hxC hx)) (h.lift_eq (hxC hx)),
      value_eq_id h (hid (hxC hx)) (h.lift_eq (hxC hx)) (hG x) (hO x)⟩
  · exact fun y hy => ⟨(hr' y (hyC hy)).1, variation_eq_id h' (hid' (hyC hy)) (hr' y (hyC hy)).2,
      value_eq_id h' (hid' (hyC hy)) (hr' y (hyC hy)).2 (hG₁ y) (hO' y)⟩
  · intro x hx
    have h1 : 1 / 4 ≤ f x := by linarith
    have h2 : x ∈ j.source := hKj (by_contra fun h => by norm_num [hfK x h] at h1)
    have h3 := hj.toIsIdentification
    refine ⟨?_, (hjr' h2).1, variation_eq h h' h3 h2 (hrj h2) (hne h2) (hjr' h2).2,
      value_eq h h' h3 h2 (hrj h2) (hne h2) (hjr' h2).2 (hGr h1) (hO x) (hO' (j x))⟩
    rcases hfr x with h4 | h4 <;> rw [h4] <;> linarith

end Sign

end FurtherProofs.InstantonKnot
