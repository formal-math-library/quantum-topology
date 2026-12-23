import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeAssembly

/-!
# Conjugations of the boundary operator are invertible

A conjugation of the boundary operator is the identity modulo the vertex variable, so it is a
bijection on the formal functionals symmetric in the letters. Without interaction the conjugations
include the changes of scale of the boundary fields.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.BVBFVTests

section Series

variable {R : Type*} [CommRing R] {L : Type*} (u : (L → PowerSeries R) → L → PowerSeries R)

/-- The operator `D` with `u F = F - X D F`. -/
def defect (F : L → PowerSeries R) : L → PowerSeries R :=
  fun l => PowerSeries.mk fun m => PowerSeries.coeff (m + 1) (F l - u F l)

variable {u} {F : L → PowerSeries R}

theorem X_smul_defect (h : ∀ l, PowerSeries.coeff 0 (u F l) = PowerSeries.coeff 0 (F l)) :
    (PowerSeries.X : PowerSeries R) • defect u F = F - u F := by
  funext l
  refine PowerSeries.ext fun m => ?_
  change PowerSeries.coeff m (PowerSeries.X * _) = PowerSeries.coeff m (F l - u F l)
  cases m with
  | zero => rw [PowerSeries.coeff_zero_X_mul, map_sub, h, sub_self]
  | succ m => rw [PowerSeries.coeff_succ_X_mul, defect, PowerSeries.coeff_mk]

theorem X_smul_cancel {F F' : L → PowerSeries R}
    (h : (PowerSeries.X : PowerSeries R) • F = (PowerSeries.X : PowerSeries R) • F') : F = F' := by
  funext l
  exact PowerSeries.X_mul_cancel (congrFun h l)

/-- The series `F₀ + X F₁ + X² F₂ + ⋯`. -/
def seriesSum (F : ℕ → L → PowerSeries R) : L → PowerSeries R :=
  fun l => PowerSeries.mk fun m => ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff (m - k) (F k l)

theorem seriesSum_eq (F : ℕ → L → PowerSeries R) :
    seriesSum F = F 0 + (PowerSeries.X : PowerSeries R) • seriesSum fun k => F (k + 1) := by
  funext l
  refine PowerSeries.ext fun m => ?_
  change PowerSeries.coeff m (PowerSeries.mk _) = PowerSeries.coeff m (F 0 l + PowerSeries.X * _)
  rw [PowerSeries.coeff_mk, map_add]
  cases m with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, seriesSum, PowerSeries.coeff_mk, Finset.sum_range_succ']
    simp [add_comm]

/-- A linear operator on a submodule that is the identity modulo the variable. -/
structure IsUnipotentOn (u : (L → PowerSeries R) → L → PowerSeries R)
    (S : Submodule (PowerSeries R) (L → PowerSeries R)) : Prop where
  map_mem : ∀ F ∈ S, u F ∈ S
  map_add : ∀ F ∈ S, ∀ F' ∈ S, u (F + F') = u F + u F'
  map_smul : ∀ F ∈ S, ∀ a : PowerSeries R, u (a • F) = a • u F
  coeff_zero : ∀ F ∈ S, ∀ l, PowerSeries.coeff 0 (u F l) = PowerSeries.coeff 0 (F l)
  mem_of_X_smul_mem : ∀ F, (PowerSeries.X : PowerSeries R) • F ∈ S → F ∈ S
  seriesSum_mem : ∀ F : ℕ → L → PowerSeries R, (∀ k, F k ∈ S) → seriesSum F ∈ S

variable {S : Submodule (PowerSeries R) (L → PowerSeries R)} (hu : IsUnipotentOn u S)

include hu

theorem IsUnipotentOn.defect_mem (hF : F ∈ S) : defect u F ∈ S :=
  hu.mem_of_X_smul_mem _
    ((X_smul_defect (hu.coeff_zero F hF)).symm ▸ S.sub_mem hF (hu.map_mem F hF))

/-- An operator that is the identity modulo the variable is injective. -/
theorem IsUnipotentOn.injOn : Set.InjOn u S := by
  have key : ∀ m, ∀ F ∈ S, u F = 0 → ∀ l, PowerSeries.coeff m (F l) = 0 := by
    intro m
    induction m with
    | zero =>
      intro F hF h l
      rw [← hu.coeff_zero F hF, h]
      simp
    | succ m ih =>
      intro F hF h l
      have h1 := X_smul_defect (hu.coeff_zero F hF)
      rw [h, sub_zero] at h1
      have h2 : u (defect u F) = 0 := by
        refine X_smul_cancel ?_
        rw [← hu.map_smul _ (hu.defect_mem hF), h1, h, smul_zero]
      rw [← h1]
      exact (PowerSeries.coeff_succ_X_mul _ _).trans (ih _ (hu.defect_mem hF) h2 l)
  intro F hF F' hF' h
  have h1 : u (F - F') = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul (PowerSeries R) F',
      hu.map_add _ hF _ (S.smul_mem _ hF'), hu.map_smul _ hF', h, neg_one_smul, add_neg_cancel]
  exact sub_eq_zero.1 (funext fun l => PowerSeries.ext fun m => by
    rw [key m _ (S.sub_mem hF hF') h1 l]
    simp)

/-- An operator that is the identity modulo the variable is surjective. -/
theorem IsUnipotentOn.surjOn : Set.SurjOn u S S := by
  let D := defect u
  have hD : ∀ F ∈ S, ∀ k, D^[k] F ∈ S := fun F hF k => by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hu.defect_mem ih
  have key : ∀ m, ∀ F ∈ S, ∀ l,
      PowerSeries.coeff m (u (seriesSum fun k => D^[k] F) l) = PowerSeries.coeff m (F l) := by
    intro m
    induction m with
    | zero =>
      intro F hF l
      rw [hu.coeff_zero _ (hu.seriesSum_mem _ (hD F hF)), seriesSum_eq]
      simp
    | succ m ih =>
      intro F hF l
      have hF' := hu.seriesSum_mem _ (hD (D F) (hu.defect_mem hF))
      have h := congrFun (X_smul_defect (hu.coeff_zero F hF)) l
      rw [seriesSum_eq]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
      rw [hu.map_add _ hF _ (S.smul_mem _ hF'), hu.map_smul _ hF']
      have h' : F l = u F l + PowerSeries.X * D F l := by
        rw [show PowerSeries.X * D F l = F l - u F l from h, add_sub_cancel]
      rw [h']
      refine (_root_.map_add (PowerSeries.coeff (m + 1)) _ _).trans (Eq.trans ?_
        (_root_.map_add (PowerSeries.coeff (m + 1)) _ _).symm)
      refine congrArg _ ((PowerSeries.coeff_succ_X_mul _ _).trans
        ((ih _ (hu.defect_mem hF) l).trans (PowerSeries.coeff_succ_X_mul _ _).symm))
  exact fun F hF => ⟨_, hu.seriesSum_mem _ (hD F hF), funext fun l => PowerSeries.ext fun m =>
    key m F hF l⟩

end Series

section Conjugation

open BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type}

variable (ι) in
/-- The formal functionals symmetric in the letters of composite fields. -/
abbrev symmetricFunctionals (G : GaugeData n M N) :
    Submodule StateRing (List (G.variables ι).Point → StateRing) :=
  formalFunctionals (G.variables ι) StateRing ⊓ wordSymmetricSubmodule G StateRing

theorem seriesSum_mem_symmetricFunctionals {G : GaugeData n M N}
    {F : ℕ → List (G.variables ι).Point → StateRing} (hF : ∀ k, F k ∈ symmetricFunctionals ι G) :
    seriesSum F ∈ symmetricFunctionals ι G := by
  have h : ∀ K, ∑ k ∈ Finset.range K, (PowerSeries.X ^ k : StateRing) • F k ∈
      symmetricFunctionals ι G := fun K =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  have e : ∀ K, EqUpTo K (∑ k ∈ Finset.range K, (PowerSeries.X ^ k : StateRing) • F k)
      (seriesSum F) := fun K l j hj => by
    have h1 : ∀ k, PowerSeries.coeff j (((PowerSeries.X ^ k : StateRing) • F k) l) =
        if k ≤ j then PowerSeries.coeff (j - k) (F k l) else 0 := fun k =>
      PowerSeries.coeff_X_pow_mul' _ _ _
    rw [Finset.sum_apply, map_sum, seriesSum, PowerSeries.coeff_mk]
    simp only [h1]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hj)) fun k _ hk =>
      if_neg fun hkj => hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkj))]
    exact Finset.sum_congr rfl fun k hk => if_pos (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
  exact ⟨mem_formalFunctionals_of_eqUpTo fun K => ⟨_, (h K).1, e K⟩,
    mem_wordSymmetricSubmodule_of_eqUpTo G fun K => ⟨_, (h K).2, e K⟩⟩

/-- The functional divided by the vertex variable. -/
def shift : StateRing →+ StateRing where
  toFun f := PowerSeries.mk fun m => PowerSeries.coeff (m + 1) f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem coeff_shift (f : StateRing) (m : ℕ) :
    PowerSeries.coeff m (shift f) = PowerSeries.coeff (m + 1) f := by
  simp [shift]

theorem mem_symmetricFunctionals_of_X_smul_mem {G : GaugeData n M N}
    {F : List (G.variables ι).Point → StateRing}
    (hF : (PowerSeries.X : StateRing) • F ∈ symmetricFunctionals ι G) :
    F ∈ symmetricFunctionals ι G := by
  have h : shift ∘ ((PowerSeries.X : StateRing) • F) = F := funext fun l =>
    PowerSeries.ext fun m => (coeff_shift _ m).trans (PowerSeries.coeff_succ_X_mul _ _)
  rw [← h]
  exact ⟨comp_mem_formalFunctionals shift (fun c f => by ext; simp [shift]) hF.1,
    comp_mem_wordSymmetricSubmodule G shift hF.2⟩

/-- The change of scale of the boundary fields: the coefficients of `k` fields times `c k`. -/
def scaleFields {W : GradedSpace} (c : ℕ → StateRing) (F : List W.Point → StateRing) :
    List W.Point → StateRing :=
  fun l => c l.length * F l

theorem boundaryDeRhamAux_scaleFields (G : GaugeData n M N) (c : ℕ → StateRing)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) : ∀ pre,
      boundaryDeRhamAux G (scaleFields c F) pre l =
        c (pre.length + l.length) * boundaryDeRhamAux G F pre l := by
  induction l with
  | nil => intro pre; simp [boundaryDeRhamAux]
  | cons x l ih =>
    intro pre
    have h : ((boundaryDifferential G x).map fun y => scaleFields c F (pre ++ y :: l)).sum =
        c (pre.length + (x :: l).length) *
          ((boundaryDifferential G x).map fun y => F (pre ++ y :: l)).sum := by
      rw [← List.sum_map_mul_left]
      simp [scaleFields]
    rw [boundaryDeRhamAux, boundaryDeRhamAux, ih, h, List.length_append, List.length_cons,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1]
    ring

/-- The unperturbed boundary operator does not depend on the propagator. -/
theorem boundaryDeRhamAux_boundaryData (G : GaugeData n M N)
    (η η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (F : List ((G.boundaryData η).variables ι).Point → StateRing)
    (l : List ((G.boundaryData η).variables ι).Point) : ∀ pre,
      boundaryDeRhamAux (G.boundaryData η') F pre l =
        boundaryDeRhamAux (G.boundaryData η) F pre l := by
  induction l with
  | nil => intro pre; rfl
  | cons x l ih =>
    intro pre
    refine (boundaryDeRhamAux.eq_2 ..).trans (Eq.trans ?_ (boundaryDeRhamAux.eq_2 ..).symm)
    refine congrArg₂ (· + ·) ?_ (ih _)
    obtain ⟨(r | c), v⟩ := x <;> rfl

variable [T2Space N] [CompactSpace N] {G : GaugeData n M N} {V : Interaction n M ι}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {oN : Manifold.Orientation (𝓡 n) N}
  {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
    List ((G.boundaryData η).variables ι).Point → StateRing}

/-- **A conjugation of the boundary operator is invertible** on the formal functionals symmetric in
the letters. -/
theorem bijOn_of_isBoundaryConjugation (hu : IsBoundaryConjugation G η V oN u) :
    Set.BijOn u (symmetricFunctionals ι (G.boundaryData η))
      (symmetricFunctionals ι (G.boundaryData η)) := by
  have h : IsUnipotentOn u (symmetricFunctionals ι (G.boundaryData η)) :=
    { map_mem := fun F hF => ⟨(hu F hF.1 hF.2).1, (hu F hF.1 hF.2).2.1⟩
      map_add := fun F hF F' hF' => (hu F hF.1 hF.2).2.2.1 F' hF'.1 hF'.2
      map_smul := fun F hF => (hu F hF.1 hF.2).2.2.2.1
      coeff_zero := fun F hF => (hu F hF.1 hF.2).2.2.2.2.2.1
      mem_of_X_smul_mem := fun F => mem_symmetricFunctionals_of_X_smul_mem
      seriesSum_mem := fun F => seriesSum_mem_symmetricFunctionals }
  exact ⟨fun F hF => h.map_mem F hF, h.injOn, h.surjOn⟩

theorem boundaryOperator_of_isEmpty [IsEmpty V.Monomial] (G : GaugeData n M N)
    (F : List (G.variables ι).Point → StateRing) :
    boundaryOperator V G oN F = boundaryDeRhamOperator G F := by
  funext l
  have hp : perturbativeBoundaryOperator V G oN F l = 0 := by
    ext K
    simp [perturbativeBoundaryOperator, collapseTerm]
  rw [boundaryOperator, Pi.add_apply, hp, add_zero]

/-- **Without interaction the changes of scale of the boundary fields are conjugations.** -/
theorem isBoundaryConjugation_scaleFields [IsEmpty V.Monomial] {c : ℕ → StateRing}
    (hc : ∀ k, PowerSeries.coeff 0 (c k) = 1) : IsBoundaryConjugation G η V oN (scaleFields c) := by
  intro F hF hW
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA w w' a b q α => ?_, fun F' _ _ => ?_, fun a => ?_, fun m hm l hl => ?_,
    fun l => ?_, ?_⟩
  · simp [scaleFields, hF.1 pre post i v v', mul_add]
  · simp [scaleFields, hF.2.1 pre post i a v]
  · simp only [scaleFields, hF.2.2 pre post x y, List.length_append, List.length_cons]
    ring
  · simp only [scaleFields, hW pre post inA w w' a b q α, List.length_append, List.length_cons]
    ring
  · exact funext fun l => mul_add _ _ _
  · exact funext fun l => mul_left_comm _ _ _
  · simp [scaleFields, hm l hl]
  · rw [scaleFields, PowerSeries.coeff_mul]
    simp [hc]
  · have h1 : ∀ l, boundaryOperator V (G.boundaryData G.eta) oN F l =
        boundaryDeRhamOperator (G.boundaryData η) F l := fun l =>
      (congrFun (boundaryOperator_of_isEmpty (G.boundaryData G.eta) F) l).trans
        (congrArg (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * ·)
          (boundaryDeRhamAux_boundaryData G η G.eta F l []))
    have h2 : ∀ l, boundaryDeRhamOperator (G.boundaryData η) (scaleFields c F) l =
        c l.length * boundaryDeRhamOperator (G.boundaryData η) F l := fun l => by
      rw [boundaryDeRhamOperator, boundaryDeRhamAux_scaleFields, List.length_nil, Nat.zero_add,
        mul_left_comm, boundaryDeRhamOperator]
    funext l
    refine (congrArg (c l.length * ·) (h1 l)).trans ((h2 l).symm.trans ?_)
    exact (congrFun (boundaryOperator_of_isEmpty (G.boundaryData η) (scaleFields c F)) l).symm

end Conjugation

end FurtherNotions.BVBFVTests

end
