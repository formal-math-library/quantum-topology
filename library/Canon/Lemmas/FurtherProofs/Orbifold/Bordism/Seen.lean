/-
The numbers of bordisms over orbifolds on complex cycles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Order
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ChainMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Reindex

/-!
# Numbers of bordisms over orbifolds on cycles

The numbers of solutions on a bordism are evaluated on complex cycles at its incoming ends and
cocycles at its outgoing ends.  Whether the value vanishes depends on the classes alone.  If the
bordism is cut in two along one neck, then what the first part leaves at the neck is a cycle, and
the second part is evaluated on it.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.IsCycle`, `FurtherProofs.Orbifold.FloerSlice.IsCocycle`:
  complex cycles and cocycles of one degree.
* `FurtherProofs.Orbifold.Bordism.IsSeen X a φ`: the numbers of solutions on the bordism do not
  vanish on cycles and cocycles.
* `FurtherProofs.Orbifold.Entries.rest`: what is left at the last outgoing end.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.isSeen_iff`: isomorphic bordisms.
* `FurtherProofs.Orbifold.Bordism.IsCylinder.isSeen_iff`: cylinders.
* `FurtherProofs.Orbifold.Bordism.IsComposite.isSeen_iff_sum`: composites.
* `FurtherProofs.Orbifold.Bordism.IsComposite.isSeen_iff`: **composites with one neck**.
-/

open Function Matrix Finset

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (evaluation IsInDegree IsChainMap)

namespace FloerSlice

variable (N : FloerSlice)

/-- The differential over the complex numbers. -/
def complexDifferential : Matrix N.Generator N.Generator ℂ := N.differential.map (↑)

theorem degree_of_complexDifferential_ne_zero (s t : N.Generator)
    (h : N.complexDifferential s t ≠ 0) : N.degree t = N.degree s + 1 :=
  degree_of_differential_ne_zero fun h1 => h (by simp [complexDifferential, h1])

theorem degree_of_transpose_ne_zero (s t : N.Generator)
    (h : N.complexDifferentialᵀ s t ≠ 0) : N.degree t = N.degree s + 1 := by
  rw [N.degree_of_complexDifferential_ne_zero t s h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Complex cycles of one degree. -/
structure IsCycle (p : ZMod 2) (a : N.Generator → ℂ) : Prop where
  isInDegree : IsInDegree N.degree p a
  vecMul_eq_zero : a ᵥ* N.complexDifferential = 0

/-- Complex cocycles of one degree. -/
structure IsCocycle (p : ZMod 2) (φ : N.Generator → ℂ) : Prop where
  isInDegree : IsInDegree N.degree p φ
  vecMul_eq_zero : φ ᵥ* N.complexDifferentialᵀ = 0

/-- A chain on which all cocycles vanish is a boundary. -/
theorem exists_eq_vecMul {a : N.Generator → ℂ}
    (h : ∀ q φ, N.IsCocycle q φ → ∑ s, a s * φ s = 0) : ∃ b, a = b ᵥ* N.complexDifferential := by
  by_contra! hb
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range N.complexDifferential.vecMulLinear) (fun ⟨b, h⟩ => hb b h.symm)
    inferInstance
  obtain ⟨φ, h1⟩ : ∃ φ : N.Generator → ℂ, ∀ b, f b = ∑ s, b s * φ s :=
    ⟨_, f.pi_apply_eq_sum_univ⟩
  have h2 : φ ᵥ* N.complexDifferentialᵀ = 0 := funext fun s => by
    have h3 : f (Pi.single s 1 ᵥ* N.complexDifferential) = 0 :=
      LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hf' ⟨_, rfl⟩)
    rw [h1, single_one_vecMul] at h3
    exact (sum_congr rfl fun t _ => mul_comm _ _).trans h3
  refine hf ?_
  rw [h1, ← InstantonKnot.sum_degreePart N.degree φ]
  simp only [Finset.sum_apply, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun q _ => h q _ ⟨InstantonKnot.isInDegree_degreePart _ _ _,
    InstantonKnot.degreePart_vecMul_eq_zero N.degree_of_transpose_ne_zero h2 q⟩

end FloerSlice

theorem cast_signedSum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (T : ∀ i, Matrix (S i) (S i) ℤ) (f : (∀ i, S i) → ℤ) (x : ∀ i, S i) (r : ι → ℕ)
    (d : ∀ i, S i → ZMod 2) : ((signedSum T f x r d : ℤ) : ℂ) =
      InstantonKnot.signedSum (fun i => (T i).map (↑)) (fun x => (f x : ℂ)) x r d := by
  have h (p : ZMod 2) : ((degreeSign p : ℤ) : ℂ) = InstantonKnot.degreeSign p := by
    unfold degreeSign InstantonKnot.degreeSign
    split <;> simp
  simp [signedSum, InstantonKnot.signedSum, h]

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The entries as complex numbers. -/
def Entries.complex (c : Entries N N') (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) : ℂ :=
  c x y

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ι → ℕ} {r' : κ → ℕ}
  {c c' : Entries N N'} {a : ∀ i, (N i).Generator → ℂ} {φ : ∀ k, (N' k).Generator → ℂ}
  {p : ι → ZMod 2} {q : κ → ZMod 2}

/-- Homotopic matrices have the same values on cycles, up to one sign. -/
theorem Entries.IsHomotopic.exists_evaluation_eq (h : IsHomotopic r r' c c') : ∃ e : ℤˣ,
    ∀ (a : ∀ i, (N i).Generator → ℂ) (φ : ∀ k, (N' k).Generator → ℂ),
      (∀ i, a i ᵥ* (N i).complexDifferential = 0) →
      (∀ k, φ k ᵥ* (N' k).complexDifferentialᵀ = 0) →
        evaluation c'.complex a φ = (e : ℤ) * evaluation c.complex a φ := by
  obtain ⟨e, b, hb⟩ := h
  refine ⟨e, fun a φ ha hφ => ?_⟩
  rw [← InstantonKnot.evaluation_mul, ← sub_eq_zero, ← InstantonKnot.evaluation_sub]
  refine InstantonKnot.evaluation_eq_zero_of_forall_eq (r := r) (r' := r')
    (d := fun i => (N i).degree) (d' := fun k => (N' k).degree)
    (fun i => (N i).degree_of_complexDifferential_ne_zero)
    (fun k => (N' k).degree_of_transpose_ne_zero) b.complex (fun _ _ => 1) (fun _ _ => 1)
    (fun x y => ?_) ha hφ
  have h1 := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ hb x y)
  simp only [Entries.boundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply,
    Entries.differentialRight, Entries.differentialLeft, Int.cast_add, Int.cast_sub,
    cast_signedSum] at h1
  rw [one_mul, one_mul]
  refine Eq.trans ?_ h1.symm
  simp [Entries.complex, Units.smul_def]

namespace Bordism

variable {X X' : Bordism N N'}

/-- The numbers of a bordism are a chain map. -/
theorem IsCount.isChainMap (hc : IsCount X r r' c) :
    IsChainMap r r' (fun i => (N i).degree) (fun k => (N' k).degree)
      (fun i => (N i).complexDifferential) (fun k => (N' k).complexDifferentialᵀ) c.complex := by
  refine ⟨fun _ _ => 1, fun _ _ => one_ne_zero, fun x y => ?_⟩
  have h1 := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ hc.differentialRight_eq x y)
  simp only [Entries.differentialRight, Entries.differentialLeft, cast_signedSum] at h1
  rw [one_mul]
  exact h1

variable (X) in
/-- The numbers of solutions on `X` do not vanish on the cycles `a` and the cocycles `φ`. -/
def IsSeen (a : ∀ i, (N i).Generator → ℂ) (φ : ∀ k, (N' k).Generator → ℂ) : Prop :=
  ∃ r r' c, IsCount X r r' c ∧ evaluation c.complex a φ ≠ 0

theorem IsIsomorphism.isSeen_iff_evaluation {j U} (h : X.IsIsomorphism X' j U)
    (hc : IsCount X' r r' c) (ha : ∀ i, (N i).IsCycle (p i) (a i))
    (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) : X.IsSeen a φ ↔ evaluation c.complex a φ ≠ 0 := by
  have key {r₁ r₁' c₁} (h₁ : IsCount X r₁ r₁' c₁) :
      evaluation c₁.complex a φ ≠ 0 ↔ evaluation c.complex a φ ≠ 0 := by
    obtain ⟨σ, hσ⟩ := h₁.exists_order hc.1 hc.2.1
    obtain ⟨e, he⟩ := (h.isHomotopic hσ hc).exists_evaluation_eq
    rw [he a φ (fun i => (ha i).vecMul_eq_zero) fun k => (hφ k).vecMul_eq_zero]
    have h2 := InstantonKnot.evaluation_degree (fun p q => ((σ p q : ℤ) : ℂ)) c₁.complex
      (fun i => (ha i).isInDegree) fun k => (hφ k).isInDegree
    have h3 : Entries.complex (fun x y => (σ (degrees x) (degrees y) : ℤ) * c₁ x y) =
        fun x y => ((σ (fun i => (N i).degree (x i)) fun k => (N' k).degree (y k) : ℤ) : ℂ) *
          c₁.complex x y := funext fun x => funext fun y => Int.cast_mul _ _
    rw [h3, h2]
    simp
  refine ⟨fun ⟨_, _, _, h₁, h2⟩ => (key h₁).1 h2, fun h2 => ?_⟩
  obtain ⟨c₁, h₁⟩ := X.exists_isCount hc.1 hc.2.1
  exact ⟨_, _, _, h₁, (key h₁).2 h2⟩

theorem IsCount.isSeen_iff (hc : IsCount X r r' c) (ha : ∀ i, (N i).IsCycle (p i) (a i))
    (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) : X.IsSeen a φ ↔ evaluation c.complex a φ ≠ 0 :=
  X.isIsomorphism_refl.isSeen_iff_evaluation hc ha hφ

theorem IsIsomorphism.isSeen_iff {j U} (h : X.IsIsomorphism X' j U)
    (ha : ∀ i, (N i).IsCycle (p i) (a i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) :
    X.IsSeen a φ ↔ X'.IsSeen a φ := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat ι
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat κ
  obtain ⟨c, hc⟩ := X'.exists_isCount hr hr'
  exact (h.isSeen_iff_evaluation hc ha hφ).trans (hc.isSeen_iff ha hφ).symm

theorem isSeen_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
    (e : ι' ≃ ι) (e' : κ' ≃ κ) (ha : ∀ i, (N i).IsCycle (p i) (a i))
    (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) :
    (X.reindex e e').IsSeen (fun i => a (e i)) (fun k => φ (e' k)) ↔ X.IsSeen a φ := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat ι
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat κ
  obtain ⟨c, hc⟩ := (X.reindex e e').exists_isCount (hr.comp e.injective) (hr'.comp e'.injective)
  have h1 : IsCount X r r' fun x y => c (fun i => x (e i)) fun k => y (e' k) := hc.of_reindex
  have h2 := hc.isSeen_iff (a := fun i => a (e i)) (φ := fun k => φ (e' k)) (fun i => ha (e i))
    fun k => hφ (e' k)
  have h3 := h1.isSeen_iff ha hφ
  have h4 := InstantonKnot.evaluation_reindex e e' c.complex a φ
  rw [← h4] at h2
  exact h2.trans h3.symm

theorem IsCylinder.isSeen_iff {N : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (h : X.IsCylinder) {a φ : N.Generator → ℂ} {p q : ZMod 2} (ha : N.IsCycle p a)
    (hφ : N.IsCocycle q φ) : X.IsSeen (fun _ => a) (fun _ => φ) ↔ ∑ s, a s * φ s ≠ 0 := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat Unit
  obtain ⟨c, hc⟩ := X.exists_isCount hr hr
  rw [hc.isSeen_iff (fun _ => ha) fun _ => hφ]
  obtain ⟨e, he⟩ := (h.isHomotopic hc).exists_evaluation_eq
  rw [he _ _ (fun _ => ha.vecMul_eq_zero) fun _ => hφ.vecMul_eq_zero,
    mul_ne_zero_iff_left (by simp)]
  refine not_congr (Eq.congr_left ?_)
  refine (InstantonKnot.evaluation_apply _ _ _).trans ?_
  rw [← (Equiv.funUnique Unit N.Generator).symm.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [← (Equiv.funUnique Unit N.Generator).symm.sum_comp]
  simp [Entries.complex, one_apply]

/-- Boundaries are not seen. -/
theorem not_isSeen {i : ι} {b : (N i).Generator → ℂ} (hb : a i = b ᵥ* (N i).complexDifferential)
    (ha : ∀ i, (N i).IsCycle (p i) (a i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) :
    ¬ X.IsSeen a φ := by
  rintro ⟨r, r', c, hc, h⟩
  rw [← update_eq_self i a, hb] at h
  exact h (hc.isChainMap.evaluation_eq_zero (fun i => (N i).degree_of_complexDifferential_ne_zero)
    (fun k => (N' k).degree_of_transpose_ne_zero) b (fun j _ => (ha j).vecMul_eq_zero)
      fun k => (hφ k).vecMul_eq_zero)

/-- Cycles which differ by boundaries are seen together. -/
theorem isSeen_update_iff {X : Bordism N N'} {i : ι} {a' b : (N i).Generator → ℂ}
    (ha : ∀ i, (N i).IsCycle (p i) (a i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k))
    (ha' : (N i).IsCycle (p i) a') (hb : a' = a i + b ᵥ* (N i).complexDifferential) :
    X.IsSeen (update a i a') φ ↔ X.IsSeen a φ := by
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat ι
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat κ
  obtain ⟨c, hc⟩ := X.exists_isCount hr hr'
  have h1 (j) : (N j).IsCycle (p j) (update a i a' j) := by
    obtain rfl | hj := eq_or_ne j i
    · rwa [update_self]
    · rw [update_of_ne hj]
      exact ha j
  rw [hc.isSeen_iff h1 hφ, hc.isSeen_iff ha hφ, hb, MultilinearMap.map_update_add, update_eq_self,
    _root_.add_apply, hc.isChainMap.evaluation_eq_zero
      (fun i => (N i).degree_of_complexDifferential_ne_zero)
      (fun k => (N' k).degree_of_transpose_ne_zero) b (fun j _ => (ha j).vecMul_eq_zero)
      fun k => (hφ k).vecMul_eq_zero, add_zero]

end Bordism

section Rest

theorem signedSum_unit {S : Type*} [Fintype S] (T : Matrix S S ℂ) (f : (Unit → S) → ℂ) (s : S)
    (r : Unit → ℕ) (d : Unit → S → ZMod 2) :
    InstantonKnot.signedSum (S := fun _ : Unit => S) (fun _ => T) f (fun _ => s) r d =
      ∑ t, T s t * f fun _ => t := by
  have h (t : S) : update (fun _ : Unit => s) () t = fun _ => t := funext fun _ => by simp
  simp [InstantonKnot.signedSum, InstantonKnot.degreeSign, h]

variable {K : FloerSlice}

/-- What is left at the last outgoing end of cycles and cocycles at the other ends. -/
def Entries.rest (c : Entries N (Sum.elim N' fun _ : Unit => K)) (a : ∀ i, (N i).Generator → ℂ)
    (φ : ∀ k, (N' k).Generator → ℂ) (s : K.Generator) : ℂ :=
  evaluation (fun x y => c.complex x (Sum.rec y fun _ => s)) a φ

theorem Entries.evaluation_eq_sum_rest (c : Entries N (Sum.elim N' fun _ : Unit => K))
    (a : ∀ i, (N i).Generator → ℂ) (φ : ∀ k, (N' k).Generator → ℂ) (ψ : K.Generator → ℂ) :
    evaluation c.complex a (Sum.rec φ fun _ => ψ) = ∑ s, c.rest a φ s * ψ s := by
  refine (InstantonKnot.evaluation_eq_sum_inr c.complex a _).trans
    (Fintype.sum_equiv (Equiv.funUnique Unit K.Generator) _ _ fun s => ?_)
  rw [Fintype.prod_unique]
  rfl

theorem Bordism.IsCount.isCycle_rest {X : Bordism N (Sum.elim N' fun _ : Unit => K)}
    {r' : κ ⊕ Unit → ℕ} {c : Entries N (Sum.elim N' fun _ : Unit => K)} (hc : IsCount X r r' c)
    (hr' : ∀ k, r' (.inl k) < r' (.inr ())) {t : ZMod 2}
    (ht : ∀ x y, c x y ≠ 0 → ∑ k, degrees y k = ∑ i, degrees x i + t)
    (ha : ∀ i, (N i).IsCycle (p i) (a i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) :
    K.IsCycle (∑ i, p i + t + ∑ k, q k) (c.rest a φ) := by
  refine ⟨fun s hs => ?_, funext fun s => ?_⟩
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h =>
      hs ((InstantonKnot.evaluation_apply _ a φ).trans h)
    obtain ⟨y, -, hxy⟩ := exists_ne_zero_of_sum_ne_zero hx
    have h1 := prod_ne_zero_iff.1 (right_ne_zero_of_mul hxy)
    have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hxy))
    have h3 := ht x (Sum.rec y fun _ => s) fun h => left_ne_zero_of_mul (left_ne_zero_of_mul hxy)
      (by simp [Entries.complex, h])
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at h3
    have h4 : ∑ k, q k + K.degree s = ∑ i, p i + t := by
      refine Eq.trans (congrArg (· + _) (sum_congr rfl fun k _ => ?_))
        (h3.trans (congrArg (· + t) (sum_congr rfl fun i _ => ?_)))
      · exact ((hφ k).isInDegree _ (h1 k (mem_univ k))).symm
      · exact (ha i).isInDegree _ (h2 i (mem_univ i))
    rw [← h4, add_comm (∑ k, q k), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · have h1 := hc.isChainMap.signedSum_inr_eq_zero (fun k _ => hr' k) (fun i => (ha i).isInDegree)
      (fun k => (hφ k).isInDegree) (fun i => (ha i).vecMul_eq_zero)
      (fun k => (hφ k).vecMul_eq_zero) fun _ => s
    have h2 : ∑ t, K.complexDifferential t s * c.rest a φ t = 0 :=
      (signedSum_unit K.complexDifferentialᵀ (fun t => c.rest a φ (t ())) s _ _).symm.trans h1
    exact (sum_congr rfl fun t _ => mul_comm _ _).trans h2

/-- What is left of cycles and cocycles is a boundary if the bordism sees no cocycle beside them. -/
theorem Bordism.IsCount.exists_rest_eq_vecMul_iff {X : Bordism N (Sum.elim N' fun _ : Unit => K)}
    {r' : κ ⊕ Unit → ℕ} {c : Entries N (Sum.elim N' fun _ : Unit => K)} (hc : IsCount X r r' c)
    (ha : ∀ i, (N i).IsCycle (p i) (a i)) (hφ : ∀ k, (N' k).IsCocycle (q k) (φ k)) :
    (∃ b, c.rest a φ = b ᵥ* K.complexDifferential) ↔
      ∀ q ψ, K.IsCocycle q ψ → ¬ X.IsSeen a (Sum.rec φ fun _ => ψ) := by
  have h1 {q' ψ} (hψ : K.IsCocycle q' ψ) :
      X.IsSeen a (Sum.rec φ fun _ => ψ) ↔ ∑ s, c.rest a φ s * ψ s ≠ 0 := by
    rw [← c.evaluation_eq_sum_rest]
    exact hc.isSeen_iff (q := Sum.elim q fun _ => q') ha (Sum.rec hφ fun _ => hψ)
  refine ⟨fun ⟨b, hb⟩ q' ψ hψ h => (h1 hψ).1 h ?_, fun h => K.exists_eq_vecMul fun q' ψ hψ =>
    not_not.1 (mt (h1 hψ).2 (h q' ψ hψ))⟩
  have h2 := hψ.vecMul_eq_zero
  rw [vecMul_transpose] at h2
  rw [hb]
  exact (dotProduct_mulVec b K.complexDifferential ψ).symm.trans (by rw [h2, dotProduct_zero])

theorem Entries.exists_linearMap_rest (c : Entries N (Sum.elim N' fun _ : Unit => K))
    (a : ∀ i, (N i).Generator → ℂ) (φ : ∀ k, (N' k).Generator → ℂ) (i : ι) :
    ∃ f : ((N i).Generator → ℂ) →ₗ[ℂ] K.Generator → ℂ, ∀ α, f α = c.rest (update a i α) φ :=
  ⟨{  toFun := fun α => c.rest (update a i α) φ
      map_add' := fun α β => funext fun s => by
        simp only [Entries.rest, MultilinearMap.map_update_add]
        rfl
      map_smul' := fun z α => funext fun s => by
        simp only [Entries.rest, MultilinearMap.map_update_smul]
        rfl }, fun _ => rfl⟩

end Rest

section Composite

variable {ι₁ ι₂ κ₁ κ₂ η : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq η]
  {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}
  {r₁ : ι₁ ⊕ Empty → ℕ} {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ Empty → ℕ}

/-- **Composites** see what is left of cycles and cocycles at the necks. -/
theorem Bordism.IsComposite.isSeen_iff_sum {K : η → FloerSlice}
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K)}
    {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)} [Nonempty L.Space] [Nonempty R.Space]
    {left right e e'} (h : X.IsComposite L R left right e e')
    {l : Entries (Sum.elim N₁ noSlice) (Sum.elim N₁' K)}
    {b : Entries (Sum.elim N₂ K) (Sum.elim N₂' noSlice)} (hl : IsCount L r₁ r₁' l)
    (hb : IsCount R r₂ r₂' b) (hr₁ : ∀ k j, r₁' (.inl k) < r₁' (.inr j))
    (hr₂ : ∀ i j, r₂ (.inl i) < r₂ (.inr j))
    (hr : ∀ i j, r₁' (.inr i) < r₁' (.inr j) → r₂ (.inr i) < r₂ (.inr j))
    {a : ∀ i, (Sum.elim N₁ N₂ i).Generator → ℂ} {φ : ∀ k, (Sum.elim N₁' N₂' k).Generator → ℂ}
    {p : ι₁ ⊕ ι₂ → ZMod 2} {q : κ₁ ⊕ κ₂ → ZMod 2}
    (ha : ∀ i, (Sum.elim N₁ N₂ i).IsCycle (p i) (a i))
    (hφ : ∀ k, (Sum.elim N₁' N₂' k).IsCocycle (q k) (φ k)) :
    X.IsSeen a φ ↔ ∑ s : ∀ k, (K k).Generator,
      evaluation (fun x y => l.complex x (Sum.rec y s)) (Sum.rec (fun i => a (.inl i)) isEmptyElim)
        (fun k => φ (.inl k)) *
      evaluation (fun y x => b.complex (Sum.rec x s) y) (Sum.rec (fun k => φ (.inr k)) isEmptyElim)
        (fun i => a (.inr i)) ≠ 0 := by
  obtain ⟨r, hr'⟩ := Countable.exists_injective_nat (ι₁ ⊕ ι₂)
  obtain ⟨r', hr''⟩ := Countable.exists_injective_nat (κ₁ ⊕ κ₂)
  obtain ⟨n, σ, hn, -, hX⟩ := h.exists_isCount hr' hr'' hr₁ hr₂ hr hl hb
  have h1 := InstantonKnot.evaluation_degree (fun p q => (n * (σ p q : ℤ) : ℂ))
    (fun (x : ∀ i, (Sum.elim N₁ N₂ i).Generator)
        (y : ∀ k, (Sum.elim N₁' N₂' k).Generator) => ∑ s : ∀ k, (K k).Generator,
          l.complex (Sum.rec (fun i => x (.inl i)) isEmptyElim) (Sum.rec (fun k => y (.inl k)) s) *
            b.complex (Sum.rec (fun i => x (.inr i)) s) (Sum.rec (fun k => y (.inr k)) isEmptyElim))
    (fun i => (ha i).isInDegree) fun k => (hφ k).isInDegree
  have h2 : (n * (σ p q : ℤ) : ℂ) ≠ 0 := by simpa using hn
  refine (hX.isSeen_iff ha hφ).trans (Iff.trans ?_ (mul_ne_zero_iff_left h2))
  refine not_congr (Eq.congr_left ((congrArg (fun c => evaluation c _ _)
    (funext fun x => funext fun y => ?_)).trans (h1.trans (congrArg _ ?_))))
  · simp only [Entries.complex, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    rfl
  · refine (InstantonKnot.evaluation_sum univ _ _ _).trans (sum_congr rfl fun s _ => ?_)
    have h3 := InstantonKnot.evaluation_mul_evaluation (Q := fun i => (Sum.elim N₁ N₂ i).Generator)
      (R := fun k => (Sum.elim N₁' N₂' k).Generator)
      (fun x y => l.complex (Sum.rec x isEmptyElim) (Sum.rec y s))
      (fun x y => b.complex (Sum.rec x s) (Sum.rec y isEmptyElim)) a φ
    have h4 := InstantonKnot.evaluation_eq_of_isEmpty (fun y x => b.complex (Sum.rec x s) y)
      (Sum.rec (fun k => φ (.inr k)) isEmptyElim : ∀ k, (Sum.elim N₂' noSlice k).Generator → ℂ)
      fun i => a (.inr i)
    have h5 := InstantonKnot.evaluation_eq_of_isEmpty (fun x y => l.complex x (Sum.rec y s))
      (Sum.rec (fun i => a (.inl i)) isEmptyElim : ∀ i, (Sum.elim N₁ noSlice i).Generator → ℂ)
      fun k => φ (.inl k)
    exact h3.trans (congrArg₂ (· * ·) h5.symm
      ((InstantonKnot.evaluation_swap _ _ _).symm.trans h4.symm))

/-- **Composites with one neck.**  What is left at the neck of cycles and cocycles of one part is
seen by the other part if all of them are seen by the composite. -/
theorem Bordism.IsComposite.isSeen_iff {K : FloerSlice}
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)}
    {R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)} [Nonempty L.Space]
    [Nonempty R.Space] {left right e e'} (h : X.IsComposite L R left right e e')
    {r₁' : κ₁ ⊕ Unit → ℕ}
    {l : Entries (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)} (hl : IsCount L r₁ r₁' l)
    (hr : ∀ k, r₁' (.inl k) < r₁' (.inr ())) {a₁ : ∀ i, (N₁ i).Generator → ℂ}
    {a₂ : ∀ i, (N₂ i).Generator → ℂ} {φ₁ : ∀ k, (N₁' k).Generator → ℂ}
    {φ₂ : ∀ k, (N₂' k).Generator → ℂ} {p₁ : ι₁ → ZMod 2} {p₂ : ι₂ → ZMod 2} {q₁ : κ₁ → ZMod 2}
    {q₂ : κ₂ → ZMod 2} (ha₁ : ∀ i, (N₁ i).IsCycle (p₁ i) (a₁ i))
    (ha₂ : ∀ i, (N₂ i).IsCycle (p₂ i) (a₂ i)) (hφ₁ : ∀ k, (N₁' k).IsCocycle (q₁ k) (φ₁ k))
    (hφ₂ : ∀ k, (N₂' k).IsCocycle (q₂ k) (φ₂ k)) :
    X.IsSeen (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) ↔
      R.IsSeen (Sum.rec a₂ fun _ => l.rest (Sum.rec a₁ isEmptyElim) φ₁)
        (Sum.rec φ₂ isEmptyElim) := by
  obtain ⟨r₂', hr₂'⟩ := Countable.exists_injective_nat (κ₂ ⊕ Empty)
  obtain ⟨b, hb⟩ := R.exists_isCount (InstantonKnot.sumOrder_injective (ι := ι₂) (κ := Unit)) hr₂'
  obtain ⟨t, ht⟩ := hl.exists_degree
  obtain ⟨u, hu⟩ : ∃ u, K.IsCycle u (l.rest (Sum.rec a₁ isEmptyElim) φ₁) :=
    ⟨_, hl.isCycle_rest hr ht (p := Sum.elim p₁ isEmptyElim) (Sum.rec ha₁ isEmptyElim) hφ₁⟩
  have h1 := h.isSeen_iff_sum hl hb (fun k _ => hr k) InstantonKnot.sumOrder_inl_lt
    (fun _ _ h => (lt_irrefl _ h).elim) (a := Sum.rec a₁ a₂) (φ := Sum.rec φ₁ φ₂)
    (p := Sum.elim p₁ p₂) (q := Sum.elim q₁ q₂) (Sum.rec ha₁ ha₂) (Sum.rec hφ₁ hφ₂)
  generalize hf : l.rest (Sum.rec a₁ isEmptyElim) φ₁ = f at hu ⊢
  have h2 := hb.isSeen_iff (p := Sum.elim p₂ fun _ => u) (q := Sum.elim q₂ isEmptyElim)
    (a := Sum.rec a₂ fun _ => f) (φ := Sum.rec φ₂ isEmptyElim) (Sum.rec ha₂ fun _ => hu)
    (Sum.rec hφ₂ isEmptyElim)
  refine h1.trans (Iff.trans (not_congr (Eq.congr_left ?_)) h2.symm)
  rw [← InstantonKnot.evaluation_swap b.complex]
  have h3 := InstantonKnot.evaluation_eq_sum_inr (fun y x => b.complex x y)
    (Sum.rec φ₂ isEmptyElim) (Sum.rec a₂ fun _ => f)
  refine Eq.trans (sum_congr rfl fun s _ => ?_) h3.symm
  rw [mul_comm, Fintype.prod_unique]
  exact congrArg _ (congrFun hf (s ()))

end Composite

end FurtherProofs.Orbifold
