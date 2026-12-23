/-
The boundary operator on a boundary of dimension zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapsedValue
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConstantCollapse
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SplitCollapse
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.CollapsedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionLocality

/-!
# The boundary operator of a boundary of points

On a boundary of dimension zero the perturbation of the boundary operator is, up to each order of
the vertex variable, the sum of a collapse of fields to one composite field and of a collapse of
fields to a constant at a point, off which the other fields are taken.

## Main definitions

* `FurtherTheorems.BVBFVGluing.wordKernel`: the collapses to one composite field.
* `FurtherTheorems.BVBFVGluing.pointConstant`: the constants at the points.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_perturbativeBoundaryOperator_of_dim_zero`: the operator.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV.Union

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (oN : Manifold.Orientation (𝓡 n) N)

/-- The collapses of fields to one composite field, with fewer than `K` bulk vertices. -/
def wordKernel (K : ℕ) (S : List (G.variables ι).Point) :
    List (StateRing × List (G.variables ι).Point) :=
  (operatorKernel V G oN K S).filter fun c => !c.2.isEmpty

open Classical in
/-- The value of a form at a point, as a constant, when no fields are left. -/
def entryConstant (J : List ι) {q : ℕ} (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (y : N) : StateRing :=
  if J = [] then constantCoefficient
    ((Manifold.integral (𝓡 n) oN (fun z => if z = y then σ z else 0) : ℝ) : ℂ) 0 else 0

open Classical in
/-- The constant at the point `y` of the collapses that leave no field, with fewer than `K` bulk
vertices. -/
def pointConstant (K : ℕ) (S : List (G.variables ι).Point) (y : N) : StateRing :=
  ∑ inA : Bool, if IsOnPart G inA S then ∑ k' ∈ Finset.range K,
    PowerSeries.X ^ (k' + 1) * ∑ τ : Fin (k' + 1) → V.Monomial,
      ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA), collapseScalar V G inA τ S P *
        entryConstant oN (externalWord V G τ S P) (boundaryFaceForm V G S τ P oN inA) y
  else 0

variable {G}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
variable {V} in
open Classical in
/-- The value after a collapse in dimension zero. -/
theorem collapsedValue_of_dim_zero (hn : n = 0) [Fintype N] (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) (T : List (G.variables ι).Point) :
    collapsedValue G oN inA J q σ F T =
      listKernelValue ((collapsedEntry G oN inA J q σ).filter fun c => !c.2.isEmpty)
          (fun m => F (m ++ T)) +
        ∑ y, entryConstant oN J σ y * F (T.map (offPoint G y)) := by
  unfold collapsedValue collapsedEntry entryConstant
  by_cases hJ : J = []
  · rw [dif_neg (not_not.2 hJ), dif_neg (not_not.2 hJ), if_pos hn, finsum_eq_sum_of_fintype]
    simp only [if_pos hJ]
    split_ifs <;> simp [listKernelValue]
  · rw [dif_pos hJ, dif_pos hJ]
    simp only [if_neg hJ, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp [listKernelValue]

variable (G) in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- The value of the collapses to one composite field. -/
theorem listKernelValue_wordKernel (K : ℕ) (S : List (G.variables ι).Point)
    (g : List (G.variables ι).Point → StateRing) :
    listKernelValue (wordKernel V G oN K S) g = ∑ inA : Bool, if IsOnPart G inA S then
      ∑ k' ∈ Finset.range K, PowerSeries.X ^ (k' + 1) * ∑ τ : Fin (k' + 1) → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA), collapseScalar V G inA τ S P *
          listKernelValue ((collapsedEntry G oN inA (externalWord V G τ S P) _
            (boundaryFaceForm V G S τ P oN inA)).filter fun c => !c.2.isEmpty) g
      else 0 := by
  simp only [wordKernel, operatorKernel, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_append, listKernelValue_append, Fintype.sum_bool]
  refine congrArg₂ (· + ·) ?_ ?_
  all_goals
    split_ifs with h
    · rw [List.filter_flatMap, listKernelValue_flatMap, ← List.sum_toFinset _ List.nodup_range,
        List.toFinset_range]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [List.filter_flatMap, listKernelValue_flatMap, Finset.sum_map_toList,
        Finset.mul_sum, graphEntry, List.filter_map, Function.comp_def, listKernelValue_map_mul]
    · simp

variable (G) in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω_pert` on a boundary of dimension zero**, up to the order `K`. -/
theorem coeff_perturbativeBoundaryOperator_of_dim_zero (hn : n = 0) [Fintype N] {j K : ℕ}
    (hjK : j ≤ K) (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (perturbativeBoundaryOperator V G oN F l) =
      PowerSeries.coeff j (collapseField (wordKernel V G oN K) F l +
        constantCollapse (pointConstant V G oN K) (offPoint G) F l) := by
  classical
  have hfield : collapseField (wordKernel V G oN K) F l +
      constantCollapse (pointConstant V G oN K) (offPoint G) F l =
      ∑ k' ∈ Finset.range K, PowerSeries.X ^ (k' + 1) * collapseTerm V G oN k' F l := by
    simp only [collapseTerm_eq_splitSum_collapsedValue, ← splitSum_const_mul, splitSum_finset_sum,
      collapseField, constantCollapse, ← splitSum_add]
    refine splitSum_congr fun S T _ => ?_
    simp only [listKernelValue_wordKernel, pointConstant, collapsedValue_of_dim_zero oN hn,
      Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range K)]
    refine Finset.sum_congr rfl fun inA _ => ?_
    split_ifs
    · simp only [Finset.sum_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      refine congrArg (_ + ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun y _ => by ring
    · simp
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, hfield, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun k' => by simp; omega) fun _ _ => rfl

section Local

variable {V} {inA : Bool} {S : List (G.variables ι).Point} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  (P : HalfEdge V G τ S → Option (HalfEdge V G τ S))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
open Classical in
/-- **The face on fields taken off a point** is the face taken off that point. -/
theorem boundaryFaceForm_offPoint (hn : n = 0) (hS : IsOnPart G inA S) (hne : S ≠ []) (z : N) :
    (⟨_, boundaryFaceForm V G (S.map (offPoint G z)) τ
        (fieldRelabelJoins V (offPoint G z) (fst_offPoint z) S τ P) oN inA⟩ :
      Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) =
      ⟨_, fun y => if y = z then 0 else boundaryFaceForm V G S τ P oN inA y⟩ := by
  have hd : DiscreteTopology N := by
    subst hn
    exact ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N
  have hfield : ∀ x ∈ S, ∀ y, fieldAt (offPoint G z x) y =
      if y = z then (⟨(fieldAt x y).1, 0⟩ : HomForm (EuclideanSpace ℝ (Fin n)))
      else fieldAt x y := fun x hx y => by
    obtain ⟨J, hJ⟩ := hS x hx
    exact boundaryForm_offPoint hn z (l := [x]) (l' := [offPoint G z x]) (a := 0) (a' := 0) rfl
      (show (CompositeIndex.block? x.1).isSome by rw [hJ]; rfl) y
  have key : ∀ {q q' : ℕ} (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
      (σ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ), q' = q →
      (∀ y, (⟨q', (show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from σ' y)⟩ :
        HomForm (EuclideanSpace ℝ (Fin n))) =
          ⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from σ y)⟩) →
      (⟨q', σ'⟩ : Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨q, σ⟩ := by
    rintro q _ σ σ' rfl h
    exact congrArg (Sigma.mk _) (funext fun y => eq_of_heq (Sigma.mk.inj_iff.1 (h y)).2)
  refine key _ _ (boundaryFaceDegree_relabel _ _ S P) fun y => ?_
  by_cases hy : y = z
  · subst hy
    have hS' : IsOnPart G inA (S.map (offPoint G y)) := fun x hx => by
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
      rw [fst_offPoint]
      exact hS x₀ hx₀
    have hpos : 0 < boundaryCount G (S.map (offPoint G y)) := by
      rw [boundaryCount, boundaryPositions_of_isOnPart hS', List.length_finRange, List.length_map]
      exact List.length_pos_of_ne_nil hne
    have hoff : ∀ x ∈ S.map (offPoint G y), ∀ᶠ z in 𝓝 y, (fieldAt x z).2 = 0 := fun x hx => by
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
      rw [nhds_discrete]
      exact (congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin n)) => f.2 = 0)
        ((hfield x₀ hx₀ y).trans (if_pos rfl))).mpr rfl
    have h0 := faceForm_eq_zero_nhds (S.map (offPoint G y))
      (fieldRelabelJoins V (offPoint G y) (fst_offPoint y) S τ P) oN inA y ⟨0, hpos⟩
      (hoff _ (List.get_mem _ _))
    rw [if_pos rfl, h0]
    have h : ∀ {q q' : ℕ}, q' = q →
        (⟨q', 0⟩ : HomForm (EuclideanSpace ℝ (Fin n))) = ⟨q, 0⟩ := by
      rintro q _ rfl
      rfl
    exact h (boundaryFaceDegree_relabel _ _ S P)
  · rw [if_neg hy]
    refine faceForm_congr_nhds _ _ S P oN inA y fun x hx => ?_
    rw [nhds_discrete]
    exact (hfield x hx y).trans (if_neg hy)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A face with a field whose form is zero is zero. -/
theorem boundaryFaceForm_eq_zero_of_mem (hS : IsOnPart G inA S) {x : (G.variables ι).Point}
    (hx : x ∈ S) (h0 : x.2 = 0) (y : N) :
    boundaryFaceForm V G S τ P oN inA y = 0 := by
  obtain ⟨a, rfl⟩ := List.get_of_mem hx
  have ha : a ∈ boundaryPositions G S := by
    rw [boundaryPositions_of_isOnPart hS]
    exact List.mem_finRange a
  obtain ⟨b, hb⟩ := List.get_of_mem ha
  refine faceForm_eq_zero_nhds S P oN inA y b (Filter.Eventually.of_forall fun z => ?_)
  have hfield : ∀ x : (G.variables ι).Point, x.2 = 0 → (fieldAt x z).2 = 0 := by
    rintro ⟨⟨_, _, r⟩ | c, α⟩ h0
    · rfl
    · exact congrFun (congrArg Subtype.val h0) z
  exact hfield _ ((congrArg (fun a => (S.get a).2 = 0) hb).mpr h0)

end Local

section Degree

variable {V oN} {K : ℕ} {S : List (G.variables ι).Point} {y : N}

/-- The integral of a family of forms that are zero. -/
theorem integral_eq_zero_of_forall {q : ℕ}
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (h : ∀ y, σ y = 0) :
    Manifold.integral (𝓡 n) oN σ = 0 := by
  rw [funext h, Manifold.integral]
  split_ifs
  · exact finsum_eq_zero_of_forall_eq_zero fun c =>
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => smul_zero _)).trans
        (MeasureTheory.integral_zero _ _)
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A constant that is not zero comes from a face that is not zero at the point. -/
theorem exists_face_of_pointConstant_ne_zero (h : pointConstant V G oN K S y ≠ 0) :
    ∃ inA, IsOnPart G inA S ∧ y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      (G.variables ι).listDegree S = 1 ∧ ∀ x ∈ S, x.2 ≠ 0 := by
  classical
  unfold pointConstant at h
  obtain ⟨inA, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hS : IsOnPart G inA S := by
    by_contra hS
    exact h (if_neg hS)
  rw [if_pos hS] at h
  obtain ⟨k', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨τ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨P, hP, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  replace h := right_ne_zero_of_mul h
  have hP := (Finset.mem_filter.1 hP).2
  unfold entryConstant at h
  have hJ : externalWord V G τ S P = [] := by
    by_contra hJ
    exact h (if_neg hJ)
  rw [if_pos hJ] at h
  have hq : boundaryFaceDegree V G S τ P = n := by
    by_contra hq
    refine h ?_
    rw [Manifold.integral, dif_neg (by simpa using hq)]
    simp [constantCoefficient, hbarMonomial]
  have hy : boundaryFaceForm V G S τ P oN inA y ≠ 0 := fun hy => h (by
    rw [integral_eq_zero_of_forall fun z => ite_eq_right_iff.2 fun e => e ▸ hy]
    simp [constantCoefficient, hbarMonomial])
  have hc : y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P := by
    by_contra hc
    exact hy (if_neg hc)
  refine ⟨inA, hS, hc.1, ?_, fun x hx h0 => hy (boundaryFaceForm_eq_zero_of_mem oN P hS hx h0 y)⟩
  have hdeg := internalDegree_add hS hP
  have h0 : compositeDegree n inA 0 = n := by cases inA <;> simp [compositeDegree]
  rw [hJ, List.length_nil, h0] at hdeg
  have hc2 := hc.2
  rw [boundaryFaceDegree] at hq
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without fields there is no constant. -/
theorem pointConstant_nil : pointConstant V G oN K [] y = 0 := by
  by_contra h
  obtain ⟨-, -, -, h, -⟩ := exists_face_of_pointConstant_ne_zero h
  simp [GradedSpace.listDegree] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- In dimension zero the constants are at points of the part with `A`-fields. -/
theorem mem_aPart_of_pointConstant_ne_zero (hn : n = 0) (h : pointConstant V G oN K S y ≠ 0) :
    y ∈ G.aPart := by
  obtain ⟨_ | _, hS, hy, hdeg, -⟩ := exists_face_of_pointConstant_ne_zero h
  · refine absurd hdeg (ne_of_lt (lt_of_le_of_lt (b := 0) ?_ zero_lt_one))
    refine (List.sum_le_card_nsmul _ 0 fun d hd => ?_).trans (smul_zero _).le
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    obtain ⟨J, hJ⟩ := hS x hx
    rcases x with ⟨c | ⟨b, I, q⟩, α⟩
    · simp [CompositeIndex.block?] at hJ
    · obtain ⟨rfl, rfl⟩ : b = false ∧ I = J := by simpa [CompositeIndex.block?] using hJ
      show compositeDegree n false I.1.length - (q : ℤ) ≤ 0
      subst hn
      simp [compositeDegree]
  · exact hy

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A collapse gives one composite field**, of one degree less or with zero form, and with zero
form if one of the fields is zero. -/
theorem exists_of_mem_wordKernel {c : StateRing × List (G.variables ι).Point}
    (hc : c ∈ wordKernel V G oN K S) : ∃ w, c.2 = [w] ∧
      ((G.variables ι).degree w.1 = (G.variables ι).listDegree S - 1 ∨ w.2 = 0) ∧
      ((∃ x ∈ S, x.2 = 0) → w.2 = 0) := by
  classical
  obtain ⟨hc, hne⟩ := List.mem_filter.1 hc
  simp only [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with hS
  swap
  · simp at hc
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    Finset.mem_filter] at hc
  obtain ⟨k', -, τ, P, hP, hc⟩ := hc
  simp only [graphEntry, List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  unfold collapsedEntry at hd
  split_ifs at hd with hJ hσ hn'
  · obtain rfl := List.mem_singleton.1 hd
    refine ⟨_, rfl, ?_, fun ⟨x, hx, h0⟩ =>
      Subtype.ext (funext fun y => boundaryFaceForm_eq_zero_of_mem oN P hS hx h0 y)⟩
    by_cases hle : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P
    · refine Or.inl ?_
      have hdeg := internalDegree_add hS hP
      show compositeDegree n inA (externalWord V G τ S P).length -
        (boundaryFaceDegree V G S τ P : ℤ) = (G.variables ι).listDegree S - 1
      rw [boundaryFaceDegree, Nat.cast_sub hle]
      omega
    · exact Or.inr (Subtype.ext (funext fun y => if_neg fun h => hle h.2))
  · simp at hd
  · obtain rfl := List.mem_singleton.1 hd
    simp at hne
  · simp at hd

end Degree

section OffPoint

variable {V oN} {K : ℕ} {S : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- Fields taken off a point stay on their part. -/
theorem isOnPart_map_offPoint_iff (z : N) (inA : Bool) :
    IsOnPart G inA (S.map (offPoint G z)) ↔ IsOnPart G inA S := by
  simp only [IsOnPart, List.forall_mem_map, fst_offPoint]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
open Classical in
/-- A sum over the subgraphs on fields taken off a point. -/
theorem sum_collapsedGraphs_map_offPoint {inA : Bool} (hn : n = 0) (hS : IsOnPart G inA S)
    (hne : S ≠ []) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial) (z : N)
    (Φ : StateRing → List ι →
      (Σ q, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) → StateRing) :
    ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ (S.map (offPoint G z)) inA),
        Φ (collapseScalar V G inA τ _ P) (externalWord V G τ _ P)
          ⟨_, boundaryFaceForm V G (S.map (offPoint G z)) τ P oN inA⟩ =
      ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
        Φ (collapseScalar V G inA τ S P) (externalWord V G τ S P)
          ⟨_, fun y => if y = z then 0 else boundaryFaceForm V G S τ P oN inA y⟩ := by
  refine (Finset.sum_equiv (fieldRelabelJoins V (offPoint G z) (fst_offPoint z) S τ)
    (fun P => ?_) fun P _ => ?_).symm
  · simp [isCollapsedGraph_relabel]
  · rw [boundaryFaceForm_offPoint oN P hn hS hne z, externalWord_relabel]
    exact congrArg (fun c => Φ c _ _) (QuantisationTheory.BVBFV.collapseScalar_joinsRelabel
      (boundaryPositions_map _ (fst_offPoint z) S) (block_map _ (fst_offPoint z) S) P inA).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **Fields taken off a point** do not collapse to a constant there, and at the other points as
before. -/
theorem pointConstant_map_offPoint (hn : n = 0) (z y : N) :
    pointConstant V G oN K (S.map (offPoint G z)) y =
      if y = z then 0 else pointConstant V G oN K S y := by
  rcases eq_or_ne S [] with rfl | hne
  · rw [List.map_nil, pointConstant_nil, ite_self]
  have hentry : ∀ (J : List ι) {q : ℕ} (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
      entryConstant oN J (fun x => if x = z then 0 else σ x) y =
        if y = z then 0 else entryConstant oN J σ y := by
    intro J q σ
    unfold entryConstant
    split_ifs with hJ hy
    · subst hy
      rw [integral_eq_zero_of_forall fun x => by dsimp only; split_ifs <;> rfl]
      simp [constantCoefficient, hbarMonomial]
    · refine congrArg (fun f => constantCoefficient ((Manifold.integral (𝓡 n) oN f : ℝ) : ℂ) 0)
        (funext fun x => ?_)
      dsimp only
      by_cases hx : x = y
      · rw [if_pos hx, if_neg (hx ▸ hy), if_pos hx]
      · rw [if_neg hx, if_neg hx]
    · rfl
    · rfl
  have hsum : pointConstant V G oN K (S.map (offPoint G z)) y =
      ∑ inA : Bool, if IsOnPart G inA S then ∑ k' ∈ Finset.range K,
        PowerSeries.X ^ (k' + 1) * ∑ τ : Fin (k' + 1) → V.Monomial,
          ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA), collapseScalar V G inA τ S P *
            if y = z then 0 else
              entryConstant oN (externalWord V G τ S P) (boundaryFaceForm V G S τ P oN inA) y
      else 0 := by
    refine Finset.sum_congr rfl fun inA _ => ?_
    by_cases hS : IsOnPart G inA S
    · rw [if_pos hS, if_pos ((isOnPart_map_offPoint_iff z inA).2 hS)]
      refine Finset.sum_congr rfl fun k' _ => congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
      simp only [← hentry]
      exact sum_collapsedGraphs_map_offPoint hn hS hne τ z
        fun c J σ => c * entryConstant oN J σ.2 y
    · rw [if_neg hS, if_neg fun h => hS ((isOnPart_map_offPoint_iff z inA).1 h)]
  rw [hsum]
  split_ifs <;> simp [pointConstant]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
variable (oN) in
open Classical in
/-- The composite field with a form taken off a point. -/
theorem listKernelValue_collapsedEntry_offPoint (hn : n = 0) (inA : Bool) (J : List ι) {q : ℕ}
    {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x ∉ (bif inA then G.aPart else G.aPartᶜ), σ x = 0) (y : N)
    (g : List (G.variables ι).Point → StateRing) :
    listKernelValue ((collapsedEntry G oN inA J q fun x => if x = y then 0 else σ x).filter
        fun c => !c.2.isEmpty) g =
      listKernelValue ((collapsedEntry G oN inA J q σ).filter fun c => !c.2.isEmpty)
        fun m => g (m.map (offPoint G y)) := by
  have hσ' : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q :=
    ⟨isSmoothForm_of_dim_zero hn σ, hσ⟩
  have hoff : (fun x => if x = y then 0 else σ x) ∈
      sideForms n N (bif inA then G.aPart else G.aPartᶜ) q :=
    ⟨isSmoothForm_of_dim_zero hn _, fun x hx => by
      show (if x = y then 0 else σ x) = 0
      rw [hσ x hx, ite_self]⟩
  unfold collapsedEntry
  by_cases hJ : J ≠ []
  · rw [dif_pos hJ, dif_pos hJ, dif_pos hσ', dif_pos hoff]
    simp only [List.isEmpty_cons, Bool.not_false, List.filter_cons_of_pos, List.filter_nil,
      listKernelValue, List.map_cons, List.map_nil, offPoint]
    rw [dif_pos hoff]
  · rw [dif_neg hJ, dif_neg hJ]
    split_ifs <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
variable (oN) in
/-- In dimension zero a collapse without fields has no form on the part with `A`-fields. -/
theorem boundaryFaceForm_nil_eq_zero (hn : n = 0) {inA : Bool} {k' : ℕ}
    {τ : Fin (k' + 1) → V.Monomial}
    {P : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hP : IsCollapsedGraph V G τ [] inA P) {y : N} (hy : y ∈ G.aPart) :
    boundaryFaceForm V G [] τ P oN inA y = 0 := by
  classical
  by_cases hc : y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      k' * (n + 1) + boundaryCount G ([] : List (G.variables ι).Point) * n ≤
        internalDegree V G τ [] P
  swap
  · exact if_neg hc
  obtain rfl : inA = true := by
    by_contra h
    obtain rfl : inA = false := by simpa using h
    exact hc.1 hy
  have hdeg := internalDegree_add (fun x hx => absurd hx List.not_mem_nil) hP
  have h2 := hc.2
  refine ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := EuclideanSpace ℝ (Fin n)) ?_ _
  rw [finrank_euclideanSpace_fin, boundaryFaceDegree]
  subst hn
  simp only [GradedSpace.listDegree, compositeDegree, List.map_nil, List.sum_nil] at hdeg h2 ⊢
  simp at hdeg
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Collapses of fields taken off a point** give composite fields taken off it. -/
theorem listKernelValue_wordKernel_map_offPoint (hn : n = 0) {y : N} (hy : y ∈ G.aPart)
    (g : List (G.variables ι).Point → StateRing) :
    listKernelValue (wordKernel V G oN K (S.map (offPoint G y))) g =
      listKernelValue (wordKernel V G oN K S) fun m => g (m.map (offPoint G y)) := by
  classical
  rw [listKernelValue_wordKernel, listKernelValue_wordKernel]
  refine Finset.sum_congr rfl fun inA _ => ?_
  by_cases hS : IsOnPart G inA S
  swap
  · rw [if_neg hS, if_neg fun h => hS ((isOnPart_map_offPoint_iff y inA).1 h)]
  rw [if_pos hS, if_pos ((isOnPart_map_offPoint_iff y inA).2 hS)]
  refine Finset.sum_congr rfl fun k' _ => congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  have hoff : ∀ P : HalfEdge V G τ S → Option (HalfEdge V G τ S),
      ∀ x ∉ (bif inA then G.aPart else G.aPartᶜ), boundaryFaceForm V G S τ P oN inA x = 0 :=
    fun P x hx => if_neg fun h => hx h.1
  simp only [← listKernelValue_collapsedEntry_offPoint oN hn inA _ (hoff _)]
  rcases eq_or_ne S [] with rfl | hne
  · refine Finset.sum_congr rfl fun P hP => ?_
    have h0 := boundaryFaceForm_nil_eq_zero oN hn (Finset.mem_filter.1 hP).2 hy
    rw [show (fun x => if x = y then 0 else boundaryFaceForm V G [] τ P oN inA x) =
      boundaryFaceForm V G [] τ P oN inA from funext fun x => by
        split_ifs with hx
        · rw [hx, h0]
        · rfl]
    rfl
  · exact sum_collapsedGraphs_map_offPoint hn hS hne τ y fun c J σ =>
      c * listKernelValue ((collapsedEntry G oN inA J σ.1 σ.2).filter fun c => !c.2.isEmpty) g

end OffPoint

end FurtherTheorems.BVBFVGluing

end
