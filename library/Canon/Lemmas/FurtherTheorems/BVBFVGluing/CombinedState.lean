/-
The state of gauge data whose representatives are combinations of others.
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Substitution

/-!
# Combined representatives

Let gauge data have other residual coordinates, with representatives that are combinations of those
of given gauge data in the same degree.  Then its state is the given one, read through the
substitution of the coefficients.  The forms need not be smooth.

## Main definitions

* `FurtherTheorems.BVBFVGluing.withResidual`: gauge data with other residual coordinates.
* `FurtherTheorems.BVBFVGluing.coefficientMap`: the substitution, component by component.

## Main results

* `FurtherTheorems.BVBFVGluing.comap_feynmanState_withResidual`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  (G : GaugeData n M N) {ρ : Type} [Fintype ρ] (deg : ρ → ℕ)
  (χ : (t : ρ) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg t)]→L[ℝ] ℝ)
  (χ' : (t : ρ) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg t)]→L[ℝ] ℝ)

/-- The gauge data with other residual coordinates and their representatives. -/
@[reducible]
def withResidual : GaugeData n M N where
  incl := G.incl
  aPart := G.aPart
  Res := ρ
  deg := deg
  chi := χ
  chiDual := χ'
  eta := G.eta

/-- The gauge data with both kinds of residual coordinates. -/
@[reducible]
def withBoth : GaugeData n M N where
  incl := G.incl
  aPart := G.aPart
  Res := ρ ⊕ G.Res
  deg := Sum.elim deg G.deg
  chi
    | Sum.inl t => χ t
    | Sum.inr r => G.chi r
  chiDual
    | Sum.inl t => χ' t
    | Sum.inr r => G.chiDual r
  eta := G.eta

variable {ι : Type}

/-- The new coordinates among both. -/
def newPoint : ((withResidual G deg χ χ').variables ι).Point →
    ((withBoth G deg χ χ').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The given coordinates among both. -/
def givenPoint : (G.variables ι).Point → ((withBoth G deg χ χ').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem preservesForms_newPoint : PreservesForms (newPoint G deg χ χ' (ι := ι)) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [newPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem preservesForms_givenPoint : PreservesForms (givenPoint G deg χ χ' (ι := ι)) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [givenPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The substitution that sends a new coordinate to the given ones of its component, kind and
degree, with coefficients `A`. -/
def coefficientMap (A : Bool → ρ → G.Res → ℝ) :
    GradedMap ((withResidual G deg χ χ').variables ι) (G.variables ι) 0 where
  components
    | Sum.inl (b, i, t) => (Finset.univ.filter fun r => G.deg r = deg t).toList.map fun r =>
        ⟨Sum.inl (b, i, r), A b t r • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n N (bif a.1 then G.aPart else G.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (b, i, t), _, h => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      rw [Finset.mem_toList, Finset.mem_filter] at hr
      show coordinateDegree G.deg (b, i, r) = coordinateDegree deg (b, i, t) + 0
      simp [coordinateDegree, hr.2]
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

variable {G deg χ χ'} {A : Bool → ρ → G.Res → ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The image of a residual coordinate. -/
theorem coefficientMap_apply (b : Bool) (i : ι) (t : ρ) (v : ℝ) :
    (coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩ =
      (Finset.univ.filter fun r => G.deg r = deg t).toList.map fun r =>
        (⟨Sum.inl (b, i, r), (A b t r * v : ℝ)⟩ : (G.variables ι).Point) := by
  simp only [GradedMap.apply, coefficientMap, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A sum over the images of a residual coordinate. -/
theorem sum_coefficientMap_apply {E : Type*} [AddCommMonoid E]
    (hA : ∀ b t r, G.deg r ≠ deg t → A b t r = 0) {T : (G.variables ι).Point → E}
    (hT : ∀ j, T ⟨j, 0⟩ = 0) (b : Bool) (i : ι) (t : ρ) (v : ℝ) :
    (((coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩).map T).sum =
      ∑ r, T (⟨Sum.inl (b, i, r), (A b t r * v : ℝ)⟩ : (G.variables ι).Point) := by
  refine (congrArg (fun L => (List.map T L).sum) (coefficientMap_apply b i t v)).trans
    ((congrArg List.sum List.map_map).trans ((Finset.sum_map_toList _ _).trans
      (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_)))
  have h0 : A b t r * v = 0 := by
    rw [hA b t r fun h => hr (Finset.mem_filter.2 ⟨Finset.mem_univ r, h⟩), zero_mul]
  exact (congrArg (fun d : ℝ => T (⟨Sum.inl (b, i, r), d⟩ : (G.variables ι).Point)) h0).trans (hT _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A new coordinate and its images have forms adding up, if its representative is the combination
of the given ones. -/
theorem coefficientMap_formSums
    (hχ : ∀ (t : ρ) (x : M) (v : Fin (deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : G.deg r = deg t then
        A true t r * G.chi r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : ρ) (x : M) (v : Fin (n + 1 - deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : G.deg r = deg t then
        A false t r * G.chiDual r x (v ∘ Fin.cast (by rw [h])) else 0)
    (x : ((withResidual G deg χ χ').variables ι).Point) :
    (∃ y, (coefficientMap G deg χ χ' A).apply x = [y] ∧
        givenPoint G deg χ χ' y = newPoint G deg χ χ' x) ∨
      CompositeIndex.block? x.1 = none ∧
        (∀ y ∈ (coefficientMap G deg χ χ' A).apply x,
          IsSameKind (givenPoint G deg χ χ' y) (newPoint G deg χ χ' x)) ∧
        IsFormSum (newPoint G deg χ χ' x) fun j =>
          givenPoint G deg χ χ' (((coefficientMap G deg χ χ' A).apply x).get j) := by
  rcases x with ⟨⟨b, i, t⟩ | a, v⟩
  swap
  · exact Or.inl ⟨⟨Sum.inr a, v⟩, by simp [GradedMap.apply, coefficientMap]; rfl, rfl⟩
  have happly := coefficientMap_apply (χ := χ) (χ' := χ') (A := A) b i t v
  refine Or.inr ⟨rfl, fun y hy => ?_, fun z => ?_⟩
  · rw [show (coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩ = _ from happly] at hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    rw [Finset.mem_toList, Finset.mem_filter] at hr
    refine ⟨rfl, ?_, ?_, fun b' i' => ?_⟩
    · show coordinateDegree G.deg (b, i, r) = coordinateDegree deg (b, i, t)
      simp [coordinateDegree, hr.2]
    · show variableFormDegree (withBoth G deg χ χ') (Sum.inl (b, i, Sum.inr r)) =
        variableFormDegree (withBoth G deg χ χ') (Sum.inl (b, i, Sum.inl t))
      cases b <;> simp [variableFormDegree, hr.2]
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
  let s := (Finset.univ.filter fun r => G.deg r = deg t).toList
  have hlen : ((coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩).length =
      s.length := by
    rw [show (coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩ = _ from happly]
    exact List.length_map _
  have hget : ∀ j, ((coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩).get j =
      ⟨Sum.inl (b, i, s.get (Fin.cast hlen j)),
        (A b t (s.get (Fin.cast hlen j)) * (show ℝ from v) : ℝ)⟩ :=
    fun j => (List.get_of_eq happly j).trans (by simp; rfl)
  have hdeg : ∀ j, G.deg (s.get (Fin.cast hlen j)) = deg t := fun j =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 (List.get_mem s _))).2
  have hread : ∀ {p q : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) (h : p = q),
      (∀ u : ℝ, (⟨p, u • a⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
          ⟨q, u • (h ▸ a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)⟩) ∧
        ∀ w, (h ▸ a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) w =
          a (w ∘ Fin.cast h) := by
    rintro p q a rfl
    exact ⟨fun u => rfl, fun w => rfl⟩
  -- one sum over the coordinates of the degree, for forms `T` read in the degree of `t`
  suffices key : ∀ (q : ℕ) (T : G.Res → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
      (∀ r, G.deg r ≠ deg t → T r = 0) →
      (residualForm (G := withBoth G deg χ χ')
        (l := [newPoint G deg χ χ' ⟨Sum.inl (b, i, t), v⟩]) 0 z =
          ⟨q, (show ℝ from v) • ∑ r, A b t r • T r⟩) →
      (∀ r, G.deg r = deg t → residualForm (G := withBoth G deg χ χ')
        (l := [givenPoint G deg χ χ' ⟨Sum.inl (b, i, r),
          (A b t r * (show ℝ from v) : ℝ)⟩]) 0 z =
          ⟨q, (A b t r * (show ℝ from v)) • T r⟩) →
      ∃ q : ℕ, ∃ B : Fin ((coefficientMap G deg χ χ' A).apply
          ⟨Sum.inl (b, i, t), v⟩).length → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ,
        residualForm (G := withBoth G deg χ χ')
            (l := [newPoint G deg χ χ' ⟨Sum.inl (b, i, t), v⟩]) 0 z =
          ⟨q, ∑ j, B j⟩ ∧
        ∀ j, residualForm (G := withBoth G deg χ χ') (l := [givenPoint G deg χ χ'
          (((coefficientMap G deg χ χ' A).apply ⟨Sum.inl (b, i, t), v⟩).get j)])
            0 z = ⟨q, B j⟩ by
    cases b
    · refine key (n + 1 - deg t) (fun r => if h : G.deg r = deg t then
        (congrArg (n + 1 - ·) h) ▸ (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from G.chiDual r z) else 0) (fun r h => dif_neg h) ?_ ?_
      · refine congrArg (Sigma.mk (n + 1 - deg t))
          (congrArg ((show ℝ from v) • ·) (ContinuousAlternatingMap.ext fun w => ?_))
        refine (hχ' t z w).trans ?_
        erw [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : G.deg r = deg t
        · simp only [dif_pos h]
          refine congrArg (A false t r * ·) ?_
          exact ((hread _ (congrArg (n + 1 - ·) h)).2 w).symm
        · simp only [dif_neg h, smul_zero]
          rfl
      · intro r h
        simp only [dif_pos h]
        exact (hread _ (congrArg (n + 1 - ·) h)).1 _
    · refine key (deg t) (fun r => if h : G.deg r = deg t then
        h ▸ (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r z) else 0) (fun r h => dif_neg h) ?_ ?_
      · refine congrArg (Sigma.mk (deg t))
          (congrArg ((show ℝ from v) • ·) (ContinuousAlternatingMap.ext fun w => ?_))
        refine (hχ t z w).trans ?_
        erw [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : G.deg r = deg t
        · simp only [dif_pos h]
          exact congrArg (A true t r * ·) ((hread _ h).2 w).symm
        · simp only [dif_neg h, smul_zero]
          rfl
      · intro r h
        simp only [dif_pos h]
        exact (hread _ h).1 _
  intro q T hT h₁ h₂
  refine ⟨q, fun j => (A b t (s.get (Fin.cast hlen j)) * (show ℝ from v)) •
    T (s.get (Fin.cast hlen j)), h₁.trans (congrArg (Sigma.mk q) ?_), fun j =>
      (congrArg (fun y => residualForm (G := withBoth G deg χ χ') (l := [givenPoint G deg χ χ' y])
        0 z) (hget j)).trans (h₂ _ (hdeg j))⟩
  let f := fun r => (A b t r * (show ℝ from v)) • T r
  refine Eq.symm
    ((Fintype.sum_equiv (finCongr hlen) _ (fun j => f (s.get j)) fun _ => rfl).trans ?_)
  rw [show ∑ j, f (s.get j) = (s.map f).sum by
      rw [← List.sum_ofFn]
      exact congrArg List.sum
        (List.map_ofFn.symm.trans (congrArg (List.map f) (List.ofFn_get s))),
    Finset.sum_map_toList, Finset.sum_filter_of_ne fun r _ hne => by_contra fun hr => hne (by
      show (A b t r * _) • T r = 0
      rw [hT r hr, smul_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_comm]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {V : Interaction n M ι}

/-- **The state of combined representatives is the given one read through the substitution.** -/
theorem comap_feynmanState_withResidual
    (hχ : ∀ (t : ρ) (x : M) (v : Fin (deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : G.deg r = deg t then
        A true t r * G.chi r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : ρ) (x : M) (v : Fin (n + 1 - deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : G.deg r = deg t then
        A false t r * G.chiDual r x (v ∘ Fin.cast (by rw [h])) else 0)
    (hconv : FeynmanStateConverges V G oM oN) :
    FeynmanStateConverges V (withResidual G deg χ χ') oM oN ∧
      comap (coefficientMap G deg χ χ' A) (feynmanState V G oM oN) =
        feynmanState V (withResidual G deg χ χ') oM oN :=
  comap_feynmanState_of_formSums (preservesForms_newPoint G deg χ χ')
    (preservesForms_givenPoint G deg χ χ') (coefficientMap G deg χ χ' A)
    (coefficientMap_formSums hχ hχ') hconv

end FurtherTheorems.BVBFVGluing
