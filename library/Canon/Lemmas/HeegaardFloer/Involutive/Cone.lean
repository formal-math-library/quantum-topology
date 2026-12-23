/-
Elements, gradings and classes of the involutive mapping cone.
-/
import Canon.HeegaardFloer.Involutive
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact

/-!
# The involutive mapping cone

Elements of the cone `C ⊕ Q C` in terms of the two summands, and membership in the kernel and in
`Q L` after the localisation at `U` in terms of classes.

## Main results

* `HeegaardFloer.Involutive.Cone.commute`: `U` commutes with the differential of the cone.
* `HeegaardFloer.Involutive.Cone.toLocalized_eq_zero`: the kernel of the localisation.
* `HeegaardFloer.Involutive.Cone.mem_qLocalized`: the classes that become multiples of `Q`.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive.Cone

variable {B B' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {k : ℤ}

/-- An element of the cone has the form `x + Q y`. -/
theorem exists_eq_add (z : B ⊕ B →₀ ZMod 2) : ∃ x y, z = inclFirst B x + inclSecond B y := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by rw [map_add, map_add]; abel⟩
  | single b r =>
    rcases b with b | b
    · exact ⟨Finsupp.single b r, 0, by simp [inclFirst]⟩
    · exact ⟨0, Finsupp.single b r, by simp [inclSecond]⟩

/-- The two summands of an element of the cone are determined by it. -/
theorem add_eq_zero_iff {x y : B →₀ ZMod 2} :
    inclFirst B x + inclSecond B y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ⟨Finsupp.ext fun b => ?_, Finsupp.ext fun b => ?_⟩, ?_⟩
  · simpa [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun h (Sum.inl b)
  · simpa [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun h (Sum.inr b)
  · rintro ⟨rfl, rfl⟩
    simp

/-- Two elements of the cone are equal exactly when both summands are. -/
theorem add_inj {x y x' y' : B →₀ ZMod 2} :
    inclFirst B x + inclSecond B y = inclFirst B x' + inclSecond B y' ↔ x = x' ∧ y = y' := by
  rw [← sub_eq_zero, add_sub_add_comm, ← map_sub, ← map_sub, add_eq_zero_iff, sub_eq_zero,
    sub_eq_zero]

/-- The second summand is embedded in the cone. -/
theorem inclSecond_eq_zero_iff {y : B →₀ ZMod 2} : inclSecond B y = 0 ↔ y = 0 := by
  simpa using add_eq_zero_iff (x := (0 : B →₀ ZMod 2)) (y := y)

/-- Two linear maps out of the cone that agree on both summands agree. -/
theorem lhom_ext {N : Type*} [AddCommMonoid N] [Module (ZMod 2) N]
    {f g : (B ⊕ B →₀ ZMod 2) →ₗ[ZMod 2] N} (h₁ : ∀ x, f (inclFirst B x) = g (inclFirst B x))
    (h₂ : ∀ y, f (inclSecond B y) = g (inclSecond B y)) : f = g :=
  LinearMap.ext fun z => by
    obtain ⟨x, y, rfl⟩ := exists_eq_add z
    rw [map_add, map_add, h₁, h₂]

/-- The differential on the first summand. -/
theorem differential_inclFirst (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    differential δ ι (inclFirst B v) = inclFirst B (δ v) + inclSecond B (v + ι v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul, ← smul_add]
    congr 1
    simp [differential, inclFirst, inclSecond, Finsupp.linearCombination_single,
      Finsupp.mapDomain_add]

/-- `U` on the first summand. -/
theorem coneU_inclFirst (U : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    coneU U (inclFirst B v) = inclFirst B (U v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul]
    congr 1
    simp [coneU, inclFirst, Finsupp.linearCombination_single]

/-- A power of `U` acts on each summand. -/
theorem coneU_pow_apply (n : ℕ) (x y : B →₀ ZMod 2) :
    (coneU U ^ n) (inclFirst B x + inclSecond B y) =
      inclFirst B ((U ^ n) x) + inclSecond B ((U ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, map_add, coneU_inclFirst, coneU_inclSecond]
    simp only [Module.End.mul_apply]

/-- A power of `U` on the second summand. -/
theorem coneU_pow_inclSecond (n : ℕ) (y : B →₀ ZMod 2) :
    (coneU U ^ n) (inclSecond B y) = inclSecond B ((U ^ n) y) := by
  simpa using coneU_pow_apply (U := U) n 0 y

/-- The differential of `x + Q y`. -/
theorem differential_apply (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (x y : B →₀ ZMod 2) :
    differential δ ι (inclFirst B x + inclSecond B y) =
      inclFirst B (δ x) + inclSecond B (δ y + (x + ι x)) := by
  rw [map_add, differential_inclFirst, differential_inclSecond, map_add (inclSecond B) (δ y)]
  abel

/-- The cycles of the cone. -/
theorem differential_eq_zero_iff {x y : B →₀ ZMod 2} :
    differential δ ι (inclFirst B x + inclSecond B y) = 0 ↔ δ x = 0 ∧ δ y + (x + ι x) = 0 := by
  rw [differential_apply, add_eq_zero_iff]

/-- `U` commutes with the differential of the cone. -/
theorem commute (h : Commute U δ) (h' : Commute U ι) :
    Commute (coneU U) (differential δ ι) := by
  have e : ∀ v, U (δ v) = δ (U v) := fun v => LinearMap.congr_fun h.eq v
  have e' : ∀ v, U (ι v) = ι (U v) := fun v => LinearMap.congr_fun h'.eq v
  refine lhom_ext (fun x => ?_) fun y => ?_
  · simp [Module.End.mul_apply, differential_inclFirst, coneU_inclFirst, coneU_inclSecond, e, e']
  · simp [Module.End.mul_apply, differential_inclSecond, coneU_inclSecond, e]

/-- The differential of the cone of a chain map squares to zero. -/
theorem differential_mul_self (hd : δ * δ = 0) (hc : ι * δ = δ * ι) :
    differential δ ι * differential δ ι = 0 := by
  refine lhom_ext (fun x => ?_) fun y => ?_
  · rw [Module.End.mul_apply, differential_inclFirst, LinearMap.zero_apply, differential_apply]
    refine add_eq_zero_iff.2 ⟨LinearMap.congr_fun hd x, ?_⟩
    rw [map_add, show ι (δ x) = δ (ι x) from LinearMap.congr_fun hc x, ← add_assoc,
      add_right_comm (δ x), ← two_smul (ZMod 2) (δ x), show (2 : ZMod 2) = 0 from rfl]
    rw [zero_smul, zero_add, ← two_smul (ZMod 2) (δ (ι x)), show (2 : ZMod 2) = 0 from rfl,
      zero_smul]
  · rw [Module.End.mul_apply, differential_inclSecond, differential_inclSecond,
      LinearMap.zero_apply, show δ (δ y) = 0 from LinearMap.congr_fun hd y, map_zero]

/-- A homogeneous map carries degree `k` to degree `k + s`. -/
theorem map_mem_supported {gr' : B' → ℤ} {s : ℤ}
    {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hf : IsHomogeneous gr gr' s f)
    {x : B →₀ ZMod 2} (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k}) :
    f x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr' b = k + s} := by
  classical
  rw [← Finsupp.sum_single x, map_finsuppSum]
  refine sum_mem fun b hb => ?_
  simp only
  rw [show Finsupp.single b (x b) = x b • Finsupp.single b (1 : ZMod 2) by simp, map_smul]
  refine Submodule.smul_mem _ _ fun q hq => ?_
  rw [Set.mem_ofPred_eq, hf b q hq, show gr b = k from hx hb]

/-- A class goes to zero in the localisation exactly when a power of `U` kills it. -/
theorem toLocalized_eq_zero (v : homology U δ ι) :
    toLocalized U δ ι v = 0 ↔ ∃ m : ℕ, (X ^ m : (ZMod 2)[X]) • v = 0 := by
  rw [toLocalized, IsLocalizedModule.eq_zero_iff (Submonoid.powers (X : (ZMod 2)[X]))]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, h⟩
    exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    exact ⟨⟨_, m, rfl⟩, h⟩

/-- A class lies in `Q L` exactly when a power of `U` times it is `Q` times a class. -/
theorem mem_qLocalized (v : homology U δ ι) :
    toLocalized U δ ι v ∈ qLocalized U δ ι ↔
      ∃ (m : ℕ) (w : homology U δ ι), (X ^ m : (ZMod 2)[X]) • v = qMap U δ ι w := by
  constructor
  · rintro ⟨a, ha⟩
    induction a using LocalizedModule.induction_on with
    | h w s =>
      obtain ⟨_, m, rfl⟩ := s
      rw [LocalizedModule.map_mk, toLocalized, LocalizedModule.mkLinearMap_apply,
        LocalizedModule.mk_eq] at ha
      obtain ⟨⟨_, j, rfl⟩, hu⟩ := ha
      refine ⟨j + m, (X ^ j : (ZMod 2)[X]) • w, ?_⟩
      rw [map_smul, pow_add, mul_smul]
      simp only [Submonoid.smul_def, one_smul] at hu
      exact hu.symm
  · rintro ⟨m, w, hw⟩
    refine ⟨LocalizedModule.mk w ⟨_, m, rfl⟩, ?_⟩
    rw [LocalizedModule.map_mk, toLocalized, LocalizedModule.mkLinearMap_apply,
      LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, hw]⟩

/-- `Q` carries cycles of the cone to cycles. -/
theorem differential_coneQ {z : B ⊕ B →₀ ZMod 2} (hz : differential δ ι z = 0) :
    differential δ ι (coneQ B z) = 0 := by
  rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hz, map_zero]

/-- `Q` acts on classes as on cycles. -/
theorem qMap_cycleClass (h : Commute (coneU U) (differential δ ι)) (z : B ⊕ B →₀ ZMod 2)
    (hz : differential δ ι z = 0) :
    qMap U δ ι (cycleClass h z hz) = cycleClass h (coneQ B z) (differential_coneQ hz) :=
  rfl

end HeegaardFloer.Involutive.Cone
