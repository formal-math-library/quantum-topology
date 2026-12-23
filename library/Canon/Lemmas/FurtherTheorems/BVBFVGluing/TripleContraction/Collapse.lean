/-
Collapses of one vertex of the interaction with a triple contraction.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointKernel
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.TripleContraction.Model
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.FaceGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Product
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints

/-!
# One vertex at the right end

On the field of the word `3, 4` at the right end of the interval one vertex can collapse in one way:
its fields `B₃` and `B₄` are joined to the letters, and the field of `0, 1, 2` is left.  On this one
the vertex `B₀ A¹ B₁ A² B₂ A⁵ A⁶` leaves the field of `1, 2, 5, 6`.  The integrals over the faces
are signs.

## Main definitions

* `FurtherTheorems.BVBFVGluing.mate`: the insertion to which one can be joined.
* `FurtherTheorems.BVBFVGluing.TripleContraction.endField`: the field of a word at the right end.

## Main results

* `FurtherTheorems.BVBFVGluing.isCollapsedGraph_iff_eq_mate`: when there is at most one graph.
* `FurtherTheorems.BVBFVGluing.TripleContraction.exists_collapseTerm_eq`: the collapse of one vertex.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV.TwoVertexNeeded

/-- A product of forms without vectors is the product of their values. -/
theorem wedgeValue_eq_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : List (HomForm V)) {N : ℕ} (hN : N = 0) (w : Fin N → V) :
    wedgeValue L w = (L.map fun f => f.2 fun _ => 0).prod := by
  subst hN
  induction L with
  | nil => exact wedgeValue_nil_no_vectors w
  | cons f L ih => rw [List.map_cons, List.prod_cons, ← ih, ← wedgeValue_cons_no_vectors]

/-- A function without vectors is a form. -/
theorem formOfValues_apply_of_degree_zero {d q : ℕ} (hq : q = 0)
    (f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ) (v : Fin q → EuclideanSpace ℝ (Fin d)) :
    formOfValues f v = f v := by
  subst hq
  rw [formOfValues_eq (ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f v))
    fun w => congrArg f (Subsingleton.elim v w)]
  rfl

/-- The relative positions of one vertex and at most one point of a boundary of dimension zero. -/
theorem setIntegral_relativeDomain {m : ℕ} (hm : m ≤ 1) (a : ℝ) :
    ∫ _ in relativeDomain (n := 0) (k' := 0) m, a = a := by
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm
  have hpoint : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
    rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
    exact congrArg _ (Subsingleton.eq_univ_of_nonempty
      ((nonempty_Icc.2 zero_le_one).image _ : (parallelepiped _).Nonempty)).symm
  rw [setIntegral_const, show relativeDomain (n := 0) (k' := 0) m = univ from
      eq_univ_of_forall fun u => ⟨fun v => v.elim0,
        fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, Function.injective_of_subsingleton _⟩,
    Measure.real, Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [volume_pi, Measure.pi_univ, hpoint]

section Mates

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {ι : Type} [DecidableEq ι] {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ}
  {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}

/-- The first insertion that can be joined to an insertion. -/
def mate (h : HalfEdge V G τ S) : Option (HalfEdge V G τ S) :=
  (insertionList V G τ S).find? (joins h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Joining is symmetric. -/
theorem joins_comm (h h' : HalfEdge V G τ S) (e : joins h h' = true) : joins h' h = true := by
  rw [joins_iff] at e ⊢
  exact ⟨e.1.symm.imp (fun ⟨i, a, b⟩ => ⟨i, b, a⟩) fun ⟨i, a, b⟩ => ⟨i, b, a⟩,
    fun g g' a b => (e.2 g' g b a).symm⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **If no insertion can be joined to two others, there is at most one collapsing graph.** -/
theorem isCollapsedGraph_iff_eq_mate
    (hu : ∀ h h' : HalfEdge V G τ S, joins h h' = true → mate h = some h') (inA : Bool)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    IsCollapsedGraph V G τ S inA P ↔
      P = mate ∧ ∀ h : HalfEdge V G τ S, mate h = none → h.field.isLeft = !inA := by
  have hmate : ∀ {h h' : HalfEdge V G τ S}, mate h = some h' → joins h h' = true :=
    fun e => List.find?_some e
  have hside : ∀ h : HalfEdge V G τ S, (∃ i, h.field = if inA then Sum.inr i else Sum.inl i) ↔
      h.field.isLeft = !inA := fun h => by
    cases inA <;> rcases h.field with i | i <;> simp
  constructor
  · rintro ⟨hP, hext⟩
    have h₁ : P = mate := by
      funext h
      cases e : P h with
      | some h' => exact (hu h h' ((joins_iff h h').2 (hP h h' e).2)).symm
      | none =>
        by_contra hne
        obtain ⟨h', e'⟩ := Option.ne_none_iff_exists'.1 (Ne.symm hne)
        have hj := hmate e'
        cases e'' : P h' with
        | none =>
          have a := (hside h).1 (hext h e)
          have b := (hside h').1 (hext h' e'')
          obtain ⟨⟨i, c, d⟩ | ⟨i, c, d⟩, -⟩ := (joins_iff h h').1 hj <;> simp [c, d] at a b <;>
            simp [a] at b
        | some h'' =>
          have a := hu h' h'' ((joins_iff h' h'').2 (hP h' h'' e'').2)
          rw [hu h' h (joins_comm h h' hj)] at a
          obtain rfl := Option.some_injective _ a
          rw [(hP h' h e'').1] at e
          exact Option.some_ne_none _ e
    subst h₁
    exact ⟨rfl, fun h e => (hside h).1 (hext h e)⟩
  · rintro ⟨rfl, hext⟩
    exact ⟨fun h h' e => ⟨hu h' h (joins_comm h h' (hmate e)), (joins_iff h h').1 (hmate e)⟩,
      fun h e => (hside h).2 (hext h e)⟩

end Mates

namespace TripleContraction

open Manifold IntervalForms IntervalModel IntervalPropagator IntervalBoundary

/-- The Feynman rules on the boundary. -/
abbrev ruleData : GaugeData 0 space.M space.N := data.boundaryData mixedGauge.propagator

/-- The right end. -/
abbrev rightPoint : space.N := (Sum.inr 0 : Ends)

/-- The sign of a truth value. -/
def signOf (s : Bool) : ℝ := bif s then 1 else -1

/-- The composite field of a word with a sign as its value at the right end. -/
abbrev endField (J : {J : List (Fin 7) // J ≠ []}) (s : Bool) :
    (ruleData.variables (Fin 7)).Point :=
  ⟨Sum.inr (false, J, 0), (⟨endFun 0 (signOf s), isSmoothForm_endFun 0 _,
    fun _ hy => endFun_eq_zero_left _ (not_not.1 hy)⟩ : sideForms 0 space.N ruleData.aPartᶜ 0)⟩

/-- The words that collapse to each other. -/
def word : Fin 3 → {J : List (Fin 7) // J ≠ []} :=
  ![⟨[3, 4], List.cons_ne_nil _ _⟩, ⟨[0, 1, 2], List.cons_ne_nil _ _⟩,
    ⟨[1, 2, 5, 6], List.cons_ne_nil _ _⟩]

/-- The monomials at which they do. -/
def vertex : Fin 2 → interaction.Monomial := ![(none : Option (Fin 2 × Fin 2)), some (0, 0)]

set_option synthInstance.maxSize 4000 in
/-- On the field of a word there is one collapsing graph with one vertex. -/
theorem mate_data : ∀ (r : Fin 2) (s : Bool) (t : Option (Fin 2 × Fin 2)),
    (∀ h h' : HalfEdge interaction ruleData (fun _ : Fin (0 + 1) => t)
      [endField (word r.castSucc) s], joins h h' = true → mate h = some h') ∧
    ((∀ h : HalfEdge interaction ruleData (fun _ : Fin (0 + 1) => t)
      [endField (word r.castSucc) s], mate h = none → h.field.isLeft = !false) ↔ t = vertex r) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- Without fields there is none. -/
theorem mate_nil_data : ∀ t : Option (Fin 2 × Fin 2),
    (∀ h h' : HalfEdge interaction ruleData (fun _ : Fin (0 + 1) => t) [],
      joins h h' = true → mate h = some h') ∧
    ∀ inA : Bool, ¬ ∀ h : HalfEdge interaction ruleData (fun _ : Fin (0 + 1) => t) [],
      mate h = none → h.field.isLeft = !inA := by
  decide +kernel

/-- The external fields. -/
theorem externalWord_mate : ∀ (r : Fin 2) (s : Bool),
    externalWord interaction ruleData (fun _ : Fin (0 + 1) => vertex r)
      [endField (word r.castSucc) s] mate = (word r.succ).1 := by
  decide +kernel

/-- The face has no form degree. -/
theorem boundaryFaceDegree_mate : ∀ (r : Fin 2) (s : Bool),
    boundaryFaceDegree interaction ruleData [endField (word r.castSucc) s]
      (fun _ : Fin (0 + 1) => vertex r) mate = 0 := by
  decide +kernel

/-- The edges go from the vertex to the end. -/
theorem edge_data : ∀ (r : Fin 2) (s : Bool)
    (h h' : HalfEdge interaction ruleData (fun _ : Fin (0 + 1) => vertex r)
      [endField (word r.castSucc) s]),
    mate h = some h' → h.field.isLeft → Sum.isRight h ∧ Sum.isLeft h' := by
  decide +kernel

/-- The integrand of the graph is the product of the signs of its coefficient and its field. -/
theorem eventually_boundaryFaceIntegrand (r : Fin 2) (s : Bool) {q : ℕ} (hq : q = 0)
    (v : Fin q → EuclideanSpace ℝ (Fin 0))
    (u : ConfigurationVector 0 0 (boundaryCount ruleData [endField (word r.castSucc) s])) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryFaceIntegrand interaction ruleData [endField (word r.castSucc) s]
      (fun _ : Fin (0 + 1) => vertex r) mate rightPoint v t u = sign (vertex r) * signOf s := by
  have hu : u ∈ relativeDomain (n := 0) (k' := 0)
      (boundaryCount ruleData [endField (word r.castSucc) s]) :=
    ⟨fun v => v.elim0, fun a b _ => Subsingleton.elim (α := Fin 1) a b,
      fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩
  have hbase : ∀ w : EuclideanSpace ℝ (Fin 0), collapseBase rightPoint w = rightPoint :=
    fun w => extChartAt_symm_of_dim_zero _ _
  filter_upwards [eventually_collapseMap_ne (P := space) (G := ruleData) (y := rightPoint) rfl
    hu (a := Sum.inl 0) (a' := Sum.inr (⟨0, Nat.one_pos⟩ : Fin 1)) Sum.inl_ne_inr] with t ht
  have hlt : ∀ a b, coord ((collapsePoints ruleData rightPoint t (0, u)).1 a) <
      coord (ruleData.incl ((collapsePoints ruleData rightPoint t (0, u)).2 b)) := fun a b => by
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hone : ∀ z : space.N, z = rightPoint → coord (ruleData.incl z) = 1 := by
      rintro _ rfl
      rfl
    refine lt_of_le_of_ne ((unitInterval.le_one _).trans (hone _ (hbase _)).ge) fun h => ht ?_
    exact Subtype.ext h
  rw [boundaryFaceIntegrand, wedgeValue_eq_prod _ (by subst hq; rfl), List.map_map, internalFactors,
    List.map_append, List.prod_append]
  refine (congrArg₂ (· * ·) (x' := sign (vertex r) * signOf s) (y' := (1 : ℝ)) ?_
    (List.prod_eq_one fun a ha => ?_)).trans (mul_one _)
  · have hfield : ∀ z : space.N, z = rightPoint → endFun 0 (signOf s) z ![] = signOf s := by
      rintro _ rfl
      rfl
    exact congrArg ((sign (vertex r) : ℝ) * ·) ((mul_one _).trans (hfield _ (hbase _)))
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hf
    split at hh
    · next h' i e hi =>
      obtain rfl := Option.some_injective _ hh
      obtain ⟨hr, hl⟩ := edge_data r s h h' e (by rw [hi]; rfl)
      rcases h with g | ⟨b, p⟩
      · exact absurd hr Bool.false_ne_true
      rcases h' with g' | b'
      swap
      · exact absurd hl Bool.false_ne_true
      exact (eta_apply _ _ fun i => i.elim0).trans (if_pos (hlt g'.1 b))
    · exact absurd hh (Option.some_ne_none _).symm

/-- A form of degree zero off the left end whose value at the right end is a sign. -/
theorem exists_eq_endFun {q : ℕ} (hq : q = 0)
    (σ : (y : space.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (h₀ : ∀ y ∈ leftEnd, σ y = 0)
    (h₁ : ∀ v, σ rightPoint v ^ 2 = 1) :
    ∃ s, (⟨q, σ⟩ : Σ q, (y : space.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) =
      ⟨0, endFun 0 (signOf s)⟩ := by
  subst hq
  obtain ⟨s, hs⟩ : ∃ s, σ rightPoint ![] = signOf s := by
    rcases sq_eq_one_iff.1 (h₁ ![]) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨s, congrArg (Sigma.mk 0) (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)⟩
  rcases y with y | y
  · rw [h₀ _ ⟨y, rfl⟩]
    rfl
  · obtain rfl : y = 0 := Subsingleton.elim _ _
    rw [Subsingleton.elim v ![]]
    exact hs

/-- **The face of the graph** is a sign at the right end. -/
theorem exists_boundaryFaceForm_eq (r : Fin 2) (s : Bool) : ∃ s' : Bool,
    (⟨_, boundaryFaceForm interaction ruleData [endField (word r.castSucc) s]
        (fun _ : Fin (0 + 1) => vertex r) mate space.boundaryOrientation false⟩ :
      Σ q, (y : space.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) = ⟨0, endFun 0 (signOf s')⟩ := by
  classical
  refine exists_eq_endFun (boundaryFaceDegree_mate r s) _ (fun y hy => if_neg fun h => h.1 hy)
    fun v => ?_
  have hint : ∫ u in relativeDomain (boundaryCount ruleData [endField (word r.castSucc) s]),
      limUnder (𝓝[>] (0 : ℝ)) (fun t => boundaryFaceIntegrand interaction ruleData
        [endField (word r.castSucc) s] (fun _ : Fin (0 + 1) => vertex r) mate rightPoint v t u) =
      sign (vertex r) * signOf s := by
    simp only [fun u => (tendsto_const_nhds.congr' ((eventually_boundaryFaceIntegrand r s
      (boundaryFaceDegree_mate r s) v u).mono fun _ h => h.symm)).limUnder_eq]
    exact setIntegral_relativeDomain le_rfl _
  unfold boundaryFaceForm
  erw [if_pos ⟨fun h => h.elim fun _ h' => Sum.inl_ne_inr h', Nat.zero_le _⟩,
    formOfValues_apply_of_degree_zero (boundaryFaceDegree_mate r s), hint]
  have hunit : ∀ u : ℤˣ, ((u : ℤ) : ℝ) ^ 2 = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hframe : ∀ j, relativeSign space.boundaryOrientation rightPoint j ^ 2 = 1 := fun j => by
    rw [relativeSign, ← pow_mul, mul_comm, pow_mul]
    unfold Manifold.frameSign
    split_ifs <;> simp
  have hsign : (sign (vertex r) : ℝ) ^ 2 = 1 := by
    have h : ∀ t : Option (Fin 2 × Fin 2), sign t ^ 2 = 1 := by decide
    exact_mod_cast h (vertex r)
  have hs : signOf s ^ 2 = 1 := by cases s <;> simp [signOf]
  rw [mul_pow, mul_pow, mul_pow, hunit, hframe, hsign, hs]
  norm_num

/-- The factor of a collapse is a power of `ħ` times a number that is not zero. -/
theorem exists_collapseScalar_eq {τ : Fin (0 + 1) → interaction.Monomial}
    {S : List (ruleData.variables (Fin 7)).Point}
    (P : HalfEdge interaction ruleData τ S → Option (HalfEdge interaction ruleData τ S)) :
    ∃ (z : ℂ) (e : ℤ), z ≠ 0 ∧
      collapseScalar interaction ruleData false τ S P = constantCoefficient z e := by
  refine ⟨_, _, ?_, rfl⟩
  have hb : ∀ b q, blockConstant 0 b q ≠ 0 := fun b q => by cases b <;> simp [blockConstant]
  simp [Finset.prod_ne_zero_iff, hb]

/-- **One vertex collapses on the field of a word** to the field of the next one, with a factor that
is not zero. -/
theorem exists_collapseTerm_eq (r : Fin 2) (s : Bool) : ∃ (z : ℂ) (e : ℤ) (s' : Bool), z ≠ 0 ∧
    ∀ F : List (ruleData.variables (Fin 7)).Point → StateRing,
      collapseTerm interaction ruleData space.boundaryOrientation 0 F
          [endField (word r.castSucc) s] =
        constantCoefficient z e * F [endField (word r.succ) s'] := by
  classical
  obtain ⟨s', hs'⟩ := exists_boundaryFaceForm_eq r s
  obtain ⟨z, e, hz, hscalar⟩ := exists_collapseScalar_eq (τ := fun _ => vertex r)
    (S := [endField (word r.castSucc) s]) mate
  refine ⟨z, e, s', hz, fun F => ?_⟩
  have hτ : ∀ τ : Fin (0 + 1) → interaction.Monomial, τ = fun _ => τ 0 := fun τ =>
    funext fun i => congrArg τ (Subsingleton.elim (α := Fin 1) i 0)
  have hnil : ∀ (inA : Bool) (τ : Fin (0 + 1) → interaction.Monomial),
      Finset.univ.filter (IsCollapsedGraph interaction ruleData τ [] inA) = ∅ := fun inA τ => by
    rw [hτ τ]
    obtain ⟨hu, hno⟩ := mate_nil_data (τ 0)
    exact Finset.filter_eq_empty_iff.2 fun P _ hP =>
      hno inA ((isCollapsedGraph_iff_eq_mate hu inA P).1 hP).2
  have hvalue : ∀ (J : List (Fin 7))
      (σ : Σ q, (y : space.N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ),
      J = (word r.succ).1 → σ = ⟨0, endFun 0 (signOf s')⟩ →
        collapsedValue ruleData space.boundaryOrientation false J σ.1 σ.2 F [] =
          F [endField (word r.succ) s'] := by
    rintro _ _ rfl rfl
    rw [collapsedValue, dif_pos (word r.succ).2]
    exact dif_pos (endField (word r.succ) s').2.2
  rw [collapseTerm_eq_splitSum_collapsedValue, splitSum_cons]
  simp only [splitSum_nil, hnil, Fintype.sum_bool, Finset.sum_empty, Finset.sum_const_zero,
    ite_self, mul_zero, add_zero]
  rw [if_neg, if_pos, zero_add]
  · refine (Finset.sum_eq_single (fun _ => vertex r) (fun τ _ hne => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · obtain ⟨hu, hiff⟩ := mate_data r s (τ 0)
      rw [hτ τ] at hne ⊢
      refine Finset.sum_eq_zero fun P hP => absurd ?_ hne
      exact congrArg (fun t _ => t) (hiff.1 ((isCollapsedGraph_iff_eq_mate hu false P).1
        (Finset.mem_filter.1 hP).2).2)
    · obtain ⟨hu, hiff⟩ := mate_data r s (vertex r)
      refine (Finset.sum_eq_single_of_mem mate (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isCollapsedGraph_iff_eq_mate hu false mate).2 ⟨rfl, hiff.2 rfl⟩⟩) fun P hP hne => absurd
          ((isCollapsedGraph_iff_eq_mate hu false P).1 (Finset.mem_filter.1 hP).2).1 hne).trans ?_
      rw [hscalar]
      exact congrArg (_ * ·) (hvalue _ ⟨_, _⟩ (externalWord_mate r s) hs')
  · intro x hx
    rw [List.mem_singleton.1 hx]
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨J, hJ⟩ := h _ List.mem_cons_self
    exact Bool.false_ne_true (congrArg Prod.fst (Option.some_injective _ hJ))

end TripleContraction

end FurtherTheorems.BVBFVGluing

end
