/-
Images of families of metrics and perturbations under symmetries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Symmetry

/-!
# Images of families under symmetries

A symmetry of a four-manifold with a bundle carries a family of metrics and perturbations to another
one.  Let the perturbations be off the compact set on which the symmetry is not the identity.  Then
only the metrics change, and the symmetry may depend on the parameter.  Under one symmetry the
solutions correspond.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.IsOff P C`: the perturbations of the family `P` are off the
  set `C`.
* `FurtherProofs.InstantonKnot.Family.image`: **the image of a family**.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.isEquivalence`: symmetries are
  equivalences.
* `FurtherProofs.InstantonKnot.Family.isIsometry_image`: they are isometries of the metrics of the
  image and the given ones.
* `FurtherProofs.InstantonKnot.Family.isImage`: the problems correspond.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {C : Set M}

namespace QuaternionBundle.IsSymmetry

variable {r : Λ → Equiv.Perm M} {U : Λ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsSymmetry r U C) (l : Λ)
include h

theorem contMDiff_apply : ContMDiff I I ∞ (r l) := (h.diffeomorph l).contMDiff_toFun

/-- The derivatives keep the orientation. -/
theorem det_derivMatrix_pos (x : M) : 0 < (T.derivMatrix T (r l) x).det := by
  obtain ⟨B, hB, h1⟩ := h.exists_matrix l x
  rwa [T.eq_of_sum_smul_frame_eq (x := r l x) fun i =>
    (MetricFrame.mfderiv_frame_eq_sum T T (r l) x i).symm.trans (h1 i)]

/-- Near the points off `C` the symmetries are the identity. -/
theorem eventuallyEq (hC : IsClosed C) {x : M} (hx : x ∉ C) : r l =ᶠ[𝓝 x] id := by
  filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy using h.apply_eq l hy

/-- **Symmetries are equivalences.** -/
theorem isEquivalence [T2Space M] (hC : IsCompact C) :
    F.IsEquivalence F (h.diffeomorph l).toHomeomorph.toOpenPartialHomeomorph (U l) C where
  source_eq := rfl
  target_eq := rfl
  isPositive := h.isPositive l
  map_mul := h.map_mul l
  isCovered := h.isCovered l
  isCompact := hC
  isIdentification := by
    refine (F.isIdentification_ofSet hC.isClosed.isOpen_compl).of_eqOnSource ⟨?_, fun x hx => ?_⟩
    · show univ ∩ interior Cᶜ = Cᶜ
      rw [univ_inter, hC.isClosed.isOpen_compl.interior_eq]
    · exact h.apply_eq l (interior_subset hx.2)
  lift_eq := h.lift_eq l

omit h in
/-- Far out on the ends the symmetries are the identity. -/
theorem exists_apply_map_eq [FiniteDimensional ℝ E] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (h : F.IsSymmetry r U C) (hC : IsCompact C) {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*}
    [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J}
    {ε : κ → ℝ} (W : F.Ends S ε) : ∃ R, ∀ k t y, R < ε k * t →
      r l ((W.endAt k).map (t, y)) = (W.endAt k).map (t, y) := by
  obtain ⟨R, hR⟩ := (hC.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨max 0 R, fun k t y ht => h.apply_eq l fun hC => ?_⟩
  obtain ⟨h0, hR'⟩ := max_lt_iff.1 ht
  exact ((hR (mem_image_of_mem _ hC)).trans_lt hR').ne
    (W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map (t, y)).2 h0))

/-- The metric which is carried back where the symmetry is the identity. -/
private theorem comap_toFun [FiniteDimensional ℝ E] (hC : IsClosed C) (G : T.Stretch) {x : M}
    (hx : x ∉ C) : (G.comap (h.contMDiff_apply l) (h.det_derivMatrix_pos l)).toFun x =
      CFC.sqrt ((G.toFun x)ᵀ * G.toFun x) := by
  have h1 := h.eventuallyEq l hC hx
  have h2 : G.comapMatrix T (r l) x = G.toFun x := by
    rw [MetricFrame.Stretch.comapMatrix, MetricFrame.derivMatrix_eq_one h1, inv_one, mul_one,
      h1.eq_of_nhds, id]
  show CFC.sqrt ((G.comapMatrix T (r l) x)ᵀ * G.comapMatrix T (r l) x) = _
  rw [h2]

end QuaternionBundle.IsSymmetry

end Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {C : Set M}

/-- The perturbation vanishes near `C` and does not depend on the values of the connection there. -/
structure Perturbation.IsOff (P : Perturbation F) (C : Set M) : Prop where
  disjoint_closure : Disjoint (closure P.support) C
  congr {A B : M → FormSpace} : F.IsConnection A → F.IsConnection B → (∀ x ∉ C, A x = B x) →
    P.toFun A = P.toFun B

namespace Family

/-- The perturbations of the family vanish near `C`, and together they do not depend on the values
of the connection there. -/
structure IsOff (P : Family F Λ) (C : Set M) : Prop where
  fixedTerm : Disjoint (closure P.fixedTerm.support) C
  localTerm (m : P.Index) : Disjoint (closure (P.localTerm m).support) C
  term_eq {A B : M → FormSpace} : F.IsConnection A → F.IsConnection B → (∀ x ∉ C, A x = B x) →
    ∀ l, P.term l A = P.term l B

variable {P : Family F Λ}

/-- Families all of whose perturbations are off `C`. -/
theorem isOff (h : P.fixedTerm.IsOff C) (h' : ∀ m, (P.localTerm m).IsOff C) : P.IsOff C where
  fixedTerm := h.disjoint_closure
  localTerm m := (h' m).disjoint_closure
  term_eq hA hB hAB l := by
    funext x
    simp only [term, h.congr hA hB hAB, fun m => (h' m).congr hA hB hAB]

variable (hP : P.IsOff C)
include hP

theorem IsOff.comp {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) :
    (P.comp hf).IsOff C := ⟨hP.fixedTerm, hP.localTerm, fun hA hB h l => hP.term_eq hA hB h (f l)⟩

/-- On `C` there is no perturbation. -/
theorem IsOff.term_eq_zero {x : M} (hx : x ∈ C) (l : Λ) (A : M → FormSpace) :
    P.term l A x = 0 := by
  have h {Q : Perturbation F} (hQ : Disjoint (closure Q.support) C) : Q.toFun A x = 0 :=
    Q.eq_zero fun h => hQ.ne_of_mem (subset_closure h) hx rfl
  simp [term, h hP.fixedTerm, h (hP.localTerm _)]

omit [NormedSpace ℝ Λ'] in
/-- Near the points of `C` there is no perturbation. -/
theorem IsOff.eventually (l : Λ') {x : M} (hx : x ∈ C) : ∀ᶠ z : Λ' × M in 𝓝 (l, x),
    z.2 ∉ P.fixedTerm.support ∧ ∀ m, z.2 ∉ (P.localTerm m).support := by
  have h1 {Q : Perturbation F} (hQ : Disjoint (closure Q.support) C) :
      ∀ᶠ z : Λ' × M in 𝓝 (l, x), z.2 ∉ Q.support := by
    have h2 := isClosed_closure.isOpen_compl.eventually_mem fun h => hQ.ne_of_mem h hx rfl
    filter_upwards [h2.prod_inr_nhds l] with z hz h using hz (subset_closure h)
  exact (h1 hP.fixedTerm).and (eventually_all.2 fun m => h1 (hP.localTerm m))

variable [T2Space M] {r : Λ → Equiv.Perm M} {U : Λ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsSymmetry r U C) (hC : IsCompact C)
include h hC

/-- **The image of a family** under symmetries which may depend on the parameter. -/
def image : Family F Λ where
  metric l := (P.metric l).comap (h.contMDiff_apply l) (h.det_derivMatrix_pos l)
  isSmoothFamily_metric := P.isSmoothFamily_metric.comap h.contMDiff _ _
  core := P.core ∪ C
  isCompact_core := P.isCompact_core.union hC
  metric_eq_one l x hx := by
    rw [h.comap_toFun l hC.isClosed _ fun h => hx (.inr h), P.metric_eq_one l fun h => hx (.inl h)]
    simp
  fixedTerm := P.fixedTerm
  Index := P.Index
  localTerm := P.localTerm
  hasCompactDomain := P.hasCompactDomain
  support_subset m := (P.support_subset m).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  isSeparated l x := by
    by_cases hx : x ∈ C
    · exact .inr ((hP.eventually l hx).mono fun z hz => ⟨hz.1, fun m => .inr (hz.2 m)⟩)
    · refine (P.isSeparated l x).imp_left fun h1 => ?_
      filter_upwards [h1, (hC.isClosed.isOpen_compl.eventually_mem hx).prod_inr_nhds l] with z h1 h2
      rw [h.comap_toFun _ hC.isClosed _ h2, h.comap_toFun _ hC.isClosed _ h2, h1]

omit hP in
theorem posDef_image (hP : P.IsOff C) (l : Λ) (x : M) :
    (((P.image hP h hC).metric l).toFun x).PosDef :=
  (P.metric l).posDef_comap (h.contMDiff_apply l) (h.det_derivMatrix_pos l) x

/-- Off `C` the metric of the image is the given one. -/
theorem metric_image_toFun {l : Λ} {x : M} (hx : x ∉ C) (hG : ((P.metric l).toFun x).PosDef) :
    ((P.image hP h hC).metric l).toFun x = (P.metric l).toFun x :=
  MetricFrame.Stretch.comap_eq (h.eventuallyEq l hC.isClosed hx) _ (h.contMDiff_apply l)
    (h.det_derivMatrix_pos l) hG

theorem IsOver.image {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
    {Q : Perturbation F} (hW : P.IsOver W Q) : (P.image hP h hC).IsOver W Q where
  posDef := posDef_image h hC hP
  isAdapted := hW.isAdapted
  exists_isLocalOver := hW.exists_isLocalOver
  fixedTerm_eq := hW.fixedTerm_eq
  eventually_eq_one l x hx := by
    have hx' : x ∉ C := fun h => hP.fixedTerm.ne_of_mem (hW.fixedTerm_eq.symm ▸ hx) h rfl
    filter_upwards [hW.eventually_eq_one l hx, hC.isClosed.isOpen_compl.eventually_mem hx']
      with y hy hy'
    rw [metric_image_toFun hP h hC hy' (hW.posDef l y), hy]

/-- **The symmetries are isometries** of the metrics of the image and the given ones. -/
theorem isIsometry_image (l : Λ) : (T.stretch ((P.image hP h hC).metric l)).IsIsometry
    (T.stretch (P.metric l)) (h.diffeomorph l).toHomeomorph.toOpenPartialHomeomorph where
  contMDiffOn := (h.isPositive l).contMDiffOn
  contMDiffOn_symm := (h.isPositive l).contMDiffOn_symm
  exists_turn x hx := ⟨_, (P.metric l).comapTurn_mem (h.contMDiff_apply l)
    (h.det_derivMatrix_pos l) x, fun i => ((h.isEquivalence l hC).isBundleMap.stretch
      ((P.image hP h hC).metric l) (P.metric l) fun x _ => (P.metric l).comap_mul_derivMatrix
        (h.contMDiff_apply l) (h.det_derivMatrix_pos l) x).mfderiv_frame i hx⟩

omit h in
/-- **The image of a family** under one symmetry is its image as a problem. -/
theorem isImage {r : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsSymmetry (fun _ : Λ => r) (fun _ => U) C)
    (hG : ∀ l x, ((P.metric l).toFun x).PosDef) {c c' : Λ → (M → FormSpace) → Φ}
    (hc : ∀ l A, c' l ((h.isEquivalence 0 hC).carry A) = c l A) :
    (h.isEquivalence 0 hC).IsImage (P.problem c) ((P.image hP h hC).problem c') where
  isIsometry := isIsometry_image hP h hC
  term_eq l A x hA := by
    have h0 := h.isEquivalence 0 hC
    have h1 : P.term l (h0.carry A) = P.term l A := hP.term_eq (h0.isConnection_carry.2 hA) hA
      (fun x hx => (h0.carry_eq hx).trans (congrArg A (h.apply_eq 0 hx))) l
    refine (congrFun h1 x).trans ?_
    show P.term l A x = formMap (PropertyP.valueTurn (((P.image hP h hC).metric l).turnAlong
      (P.metric l) r x)) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A (r x))
    by_cases hx : x ∈ C
    · have hr : r x ∈ C := by_contra fun h2 => h2 (by rwa [r.injective (h.apply_eq 0 h2)])
      rw [hP.term_eq_zero hx, hP.term_eq_zero hr, map_zero]
    · have h2 : ((P.image hP h hC).metric l).turnAlong (P.metric l) r x = 1 := by
        rw [MetricFrame.Stretch.turnAlong, metric_image_toFun hP h hC hx (hG l x),
          MetricFrame.derivMatrix_eq_one (h.eventuallyEq 0 hC.isClosed hx), mul_one,
          h.apply_eq 0 hx, Matrix.mul_nonsing_inv _ ((P.metric l).det_pos x).ne'.isUnit]
      have h3 : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
        rw [valueTurn_eq_sum (one_mem _)]
        simp [Matrix.one_apply, symbolMatrix]
      rw [h2, h3, h.apply_eq 0 hx, h.lift_eq 0 hx]
      exact (congrArg (fun L : _ →L[ℝ] _ => L (P.term l A x)) formMap_one_id).symm
  condition_eq := hc

end Family

end FurtherProofs.InstantonKnot
