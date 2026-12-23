import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Doubling
import Mathlib.Topology.Connected.PathConnected

/-!
# Absorption of an involution

Families of operators that contain an involution infinitely often do not change, up to homotopy,
when the involution is added to them or when they are conjugated by a unitary operator.  Only the
algebra of this statement is here: the families lie in a topological star ring, and small elements
are those in the kernel of a homomorphism.

## Main definitions

* `FurtherNotions.Absorption`: the setting.
* `FurtherNotions.Absorption.Carries`: the families that contain the involution.

## Main results

* `FurtherNotions.Absorption.Carries.joinedIn_conj`: such a family is joined to its conjugates.
* `FurtherNotions.Absorption.Carries.joinedIn_sum`: it is joined to its sum with the involution.
* `FurtherNotions.Absorption.carries_of_grading`: if the gradation is even, all families contain the
  involution.
-/

noncomputable section

open scoped unitInterval

namespace FurtherNotions

section Transfer

variable {A : Type*} [Ring A] {e f j : A}

/-- Twice the element that is one on the even vectors and the product of two odd elements on the odd
ones. -/
def transfer (e f j : A) : A := 1 + e + (1 - e) * (f * j)

/-- It carries the one odd involution to the other. -/
lemma mul_transfer (hf : f * f = 1) (hj : j * j = 1) (hfe : f * e = -(e * f)) :
    f * transfer e f j = transfer e f j * j := by
  have r {a b c : A} (h : a * b = -(b * a)) : a * (b * c) = -(b * (a * c)) := by
    rw [mul_mul_eq h, neg_mul, mul_assoc]
  simp only [transfer, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, mul_assoc, hfe, r hfe,
    mul_mul_eq hf, hj]
  abel

/-- Its half is isometric. -/
lemma star_transfer_mul [StarRing A] (he : e * e = 1) (hf : f * f = 1) (hj : j * j = 1)
    (hfe : f * e = -(e * f)) (hje : j * e = -(e * j)) (he' : star e = e) (hf' : star f = f)
    (hj' : star j = j) : star (transfer e f j) * transfer e f j = 4 := by
  have r {a b c : A} (h : a * b = -(b * a)) : a * (b * c) = -(b * (a * c)) := by
    rw [mul_mul_eq h, neg_mul, mul_assoc]
  simp only [transfer, star_add, star_sub, star_mul, star_one, he', hf', hj', mul_add, mul_sub,
    add_mul, sub_mul, mul_one, one_mul, mul_assoc, he, mul_mul_eq he, hfe, r hfe, r hje,
    mul_mul_eq hf, hj, mul_neg, neg_mul]
  rw [show (4 : A) = 1 + 1 + 1 + 1 by norm_num]
  abel

end Transfer

/-- A topological star ring with a subring of even elements and a set of families.  Even elements
conjugate families if they are unitary up to small elements, those in the kernel of a homomorphism.
Two isometries that commute with an involution `J` double the ring. -/
structure Absorption (R Q : Type*) [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    [TopologicalSpace R] [Ring Q] [StarRing Q] where
  /-- The even elements. -/
  even : StarSubalgebra ℝ R
  /-- The families. -/
  family : Set R
  /-- The homomorphism that sends the small elements to zero. -/
  proj : R →+* Q
  proj_star : ∀ a, proj (star a) = star (proj a)
  star_eq : ∀ F ∈ family, star F = F
  conj_mem : ∀ a ∈ even, proj a ∈ unitary Q → ∀ F ∈ family, a * F * star a ∈ family
  joinedIn : ∀ F ∈ family, ∀ F' ∈ family, proj F = proj F' → JoinedIn family F F'
  /-- The involution. -/
  J : R
  J_mem : J ∈ family
  /-- The first isometry. -/
  s : R
  /-- The second isometry. -/
  t : R
  s_mem : s ∈ even
  t_mem : t ∈ even
  isDoubling : IsDoubling s t
  s_mul_J : s * J = J * s
  t_mul_J : t * J = J * t
  diag_mem : ∀ F ∈ family, diag s t F J ∈ family
  exists_repeat : ∀ u ∈ even, u ∈ unitary R → ∃ y ∈ even, y ∈ unitary R ∧ diag s t u y = y
  exists_select : ∀ a ∈ even, ∀ b ∈ even, ∃ p ∈ even, ∃ q ∈ even, star p * p = 1 ∧ star q * q = 1 ∧
    q * J = J * q ∧ proj (star (a * q) * p) = 0 ∧ proj (star (b * q) * p) = 0

namespace Absorption

variable {R Q : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    [TopologicalSpace R] [Ring Q] [StarRing Q] (D : Absorption R Q)

/-- The element that takes the sum of a family and the involution to the family, if the involution
is the part of the family on the range of `g`. -/
def absorber (g : R) : R :=
  (1 - g * star g + g * D.s * star g) * star D.s + g * D.t * star D.t

/-- Even elements that are isometric up to small elements and carry the involution to a family. -/
structure Carries (F g : R) : Prop where
  /-- The element is even. -/
  mem : g ∈ D.even
  /-- It is isometric up to small elements. -/
  isometric : star (D.proj g) * D.proj g = 1
  /-- It carries the involution to the family. -/
  carries : D.proj F * D.proj g = D.proj g * D.proj D.J

variable {D} {F F' a g k u : R}

lemma proj_star_mul (hk : star k * k = 1) : star (D.proj k) * D.proj k = 1 := by
  rw [← D.proj_star, ← map_mul, hk, map_one]

lemma proj_mem_unitary (hu : u ∈ unitary R) : D.proj u ∈ unitary Q := by
  rw [Unitary.mem_iff, ← D.proj_star, ← map_mul, ← map_mul, Unitary.star_mul_self_of_mem hu,
    Unitary.mul_star_self_of_mem hu, map_one]
  exact ⟨rfl, rfl⟩

lemma proj_smul (r : ℝ) (h : D.proj a = 0) : D.proj (r • a) = 0 := by
  rw [← smul_one_mul, map_mul, h, mul_zero]

section Joined

variable [IsTopologicalRing R]

/-- A family is joined to its conjugates along a path of unitary elements. -/
lemma joinedIn_of_path [ContinuousStar R] {a : ℝ → R} (hc : Continuous a)
    (ha : ∀ θ, a θ ∈ D.even) (hu : ∀ θ, D.proj (a θ) ∈ unitary Q) (hF : F ∈ D.family) :
    JoinedIn D.family (a 0 * F * star (a 0)) (a (Real.pi / 2) * F * star (a (Real.pi / 2))) :=
  ⟨⟨⟨fun r : I => a (Real.pi / 2 * r) * F * star (a (Real.pi / 2 * r)), by fun_prop⟩, by simp,
    by simp⟩, fun r => D.conj_mem _ (ha _) (hu _) F hF⟩

/-- A path of families is conjugated by a unitary element. -/
lemma _root_.JoinedIn.conj (h : JoinedIn D.family F F') (ha : a ∈ D.even)
    (hu : D.proj a ∈ unitary Q) : JoinedIn D.family (a * F * star a) (a * F' * star a) := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨⟨⟨fun r => a * γ r * star a, by fun_prop⟩, by simp, by simp⟩, fun r =>
    D.conj_mem _ ha hu _ (hγ r)⟩

end Joined

lemma isDoubling_proj : IsDoubling (D.proj D.s) (D.proj D.t) := D.isDoubling.map D.proj D.proj_star

lemma absorber_mem (hg : g ∈ D.even) : D.absorber g ∈ D.even :=
  add_mem (mul_mem (add_mem (sub_mem (one_mem _) (mul_mem hg (star_mem hg)))
    (mul_mem (mul_mem hg D.s_mem) (star_mem hg))) (star_mem D.s_mem))
    (mul_mem (mul_mem hg D.t_mem) (star_mem D.t_mem))

lemma absorber_mem_unitary (hg : star g * g = 1) : D.absorber g ∈ unitary R :=
  D.isDoubling.change_mem_unitary (D.isDoubling.absorb hg)

lemma proj_absorber : D.proj (D.absorber g) =
    (1 - D.proj g * star (D.proj g) + D.proj g * D.proj D.s * star (D.proj g)) *
      star (D.proj D.s) + D.proj g * D.proj D.t * star (D.proj D.t) := by
  simp [absorber, D.proj_star]

lemma proj_absorber_mem_unitary (hg : star (D.proj g) * D.proj g = 1) :
    D.proj (D.absorber g) ∈ unitary Q := by
  rw [proj_absorber]
  exact isDoubling_proj.change_mem_unitary (isDoubling_proj.absorb hg)

lemma Carries.proj_conj_absorber (hF : F ∈ D.family) (h : D.Carries F g) :
    D.proj (D.absorber g * diag D.s D.t F D.J * star (D.absorber g)) = D.proj F := by
  rw [map_mul, map_mul, D.proj_star, proj_absorber, map_diag _ D.proj_star,
    isDoubling_proj.change_conj]
  exact isDoubling_proj.diag_absorb h.isometric (by rw [← D.proj_star, D.star_eq F hF])
    (by rw [← D.proj_star, D.star_eq _ D.J_mem]) h.carries (by rw [← map_mul, D.s_mul_J, map_mul])
    (by rw [← map_mul, D.t_mul_J, map_mul])

variable [IsTopologicalRing R] [ContinuousStar R] [ContinuousSMul ℝ R]

/-- A family is joined to its sum with the involution, conjugated by a unitary element. -/
lemma Carries.joinedIn_absorber (hg : D.Carries F g) (hF : F ∈ D.family) (hk : k ∈ D.even)
    (hk₁ : star k * k = 1) (h : D.proj (star g * k) = 0) : JoinedIn D.family F
      (D.absorber k * diag D.s D.t F D.J * star (D.absorber k)) := by
  have hs := D.diag_mem F hF
  let b (θ : ℝ) : R := Real.cos θ • g + Real.sin θ • k
  have hb (θ : ℝ) : b θ ∈ D.even :=
    add_mem (SMulMemClass.smul_mem _ hg.mem) (SMulMemClass.smul_mem _ hk)
  have hb₁ (θ : ℝ) : star (D.proj (b θ)) * D.proj (b θ) = 1 := by
    have h₁ : D.proj (star k * g) = 0 := by
      have := congrArg star h
      rwa [← D.proj_star, star_mul, star_star, star_zero] at this
    have h₂ : D.proj (star g * g - 1) = 0 := by
      rw [map_sub, map_mul, D.proj_star, hg.isometric, map_one, sub_self]
    have e : (Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • (1 : R) = 1 := by
      rw [← pow_two, ← pow_two, Real.cos_sq_add_sin_sq, one_smul]
    have e₁ : star (b θ) * b θ = 1 + (Real.cos θ * Real.cos θ) • (star g * g - 1) +
        (Real.cos θ * Real.sin θ) • (star g * k) + (Real.cos θ * Real.sin θ) • (star k * g) := by
      simp only [b, star_add, star_smul, star_trivial, mul_add, add_mul, smul_mul_assoc,
        mul_smul_comm, hk₁]
      linear_combination (norm := module) e
    rw [← D.proj_star, ← map_mul, e₁, map_add, map_add, map_add, proj_smul _ h, proj_smul _ h₁,
      proj_smul _ h₂, map_one, add_zero, add_zero, add_zero]
  have hj := joinedIn_of_path (a := fun θ => D.absorber (b θ)) (by unfold absorber b; fun_prop)
    (fun θ => absorber_mem (hb θ)) (fun θ => proj_absorber_mem_unitary (hb₁ θ)) hs
  simp only [b, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_add] at hj
  exact (D.joinedIn F hF _ (D.conj_mem _ (absorber_mem hg.mem)
    (proj_absorber_mem_unitary hg.isometric) _ hs) (hg.proj_conj_absorber hF).symm).trans hj

/-- A family is joined to itself conjugated by a unitary element on one summand. -/
lemma joinedIn_conj_diag (hF : F ∈ D.family) (hu : u ∈ D.even) (hu₁ : u ∈ unitary R) :
    JoinedIn D.family F (diag D.s D.t u 1 * F * star (diag D.s D.t u 1)) := by
  obtain ⟨y, hy, hy₁, e⟩ := D.exists_repeat u hu hu₁
  have hj := joinedIn_of_path continuous_swindle (swindle_mem D.s_mem D.t_mem hy)
    (fun θ => proj_mem_unitary (D.isDoubling.swindle_mem_unitary hy₁ θ)) hF
  rwa [D.isDoubling.swindle_zero hy₁, D.isDoubling.swindle_pi_div_two hy₁ e, one_mul, star_one,
    mul_one] at hj

omit [IsTopologicalRing R] [ContinuousStar R] [ContinuousSMul ℝ R] in
lemma Carries.mul (hg : D.Carries F g) (hk : k ∈ D.even) (hk₁ : star k * k = 1)
    (hkJ : k * D.J = D.J * k) : D.Carries F (g * k) where
  mem := mul_mem hg.mem hk
  isometric := by
    rw [map_mul, star_mul, mul_assoc, mul_mul_eq hg.isometric, one_mul, proj_star_mul hk₁]
  carries := by
    rw [map_mul, ← mul_assoc, hg.carries, mul_assoc, mul_assoc, ← map_mul, ← hkJ, map_mul]

omit [IsTopologicalRing R] [ContinuousStar R] [ContinuousSMul ℝ R] in
lemma Carries.conj (hg : D.Carries F g) (hu : u ∈ D.even) (hu₁ : u ∈ unitary R) :
    D.Carries (u * F * star u) (u * g) := by
  have h : star (D.proj u) * D.proj u = 1 := proj_star_mul (Unitary.star_mul_self_of_mem hu₁)
  refine ⟨mul_mem hu hg.mem, ?_, ?_⟩
  · rw [map_mul, star_mul, mul_assoc, mul_mul_eq h, one_mul, hg.isometric]
  · rw [map_mul, map_mul, map_mul, D.proj_star, mul_assoc, mul_mul_eq h, one_mul, mul_assoc,
      hg.carries, mul_assoc]

/-- **A family that contains the involution is joined to its conjugates by unitary elements.** -/
theorem Carries.joinedIn_conj (hg : D.Carries F g) (hF : F ∈ D.family) (hu : u ∈ D.even)
    (hu₁ : u ∈ unitary R) : JoinedIn D.family F (u * F * star u) := by
  obtain ⟨p, hp, q, hq, hp₁, hq₁, hqJ, h₁, h₂⟩ :=
    D.exists_select g hg.mem (u * g) (mul_mem hu hg.mem)
  have j₁ := (hg.mul hq hq₁ hqJ).joinedIn_absorber hF hp hp₁ h₁
  have j₂ := ((hg.conj hu hu₁).mul hq hq₁ hqJ).joinedIn_absorber
    (D.conj_mem u hu (proj_mem_unitary hu₁) F hF) hp hp₁ h₂
  have e : diag D.s D.t (u * F * star u) D.J =
      diag D.s D.t u 1 * diag D.s D.t F D.J * star (diag D.s D.t u 1) := by
    rw [star_diag, D.isDoubling.diag_mul, D.isDoubling.diag_mul, star_one, one_mul, mul_one]
  rw [e] at j₂
  exact (j₁.trans ((joinedIn_conj_diag (D.diag_mem F hF) hu hu₁).conj (absorber_mem hp)
    (proj_mem_unitary (absorber_mem_unitary hp₁)))).trans j₂.symm

omit [IsTopologicalRing R] [ContinuousStar R] [ContinuousSMul ℝ R] in
lemma carries_diag (F : R) : D.Carries (diag D.s D.t F D.J) D.t where
  mem := D.t_mem
  isometric := isDoubling_proj.star_mul_right
  carries := by rw [← map_mul, ← map_mul, D.isDoubling.diag_mul_right]

/-- **A family that contains the involution is joined to its sum with the involution.** -/
theorem Carries.joinedIn_sum (hg : D.Carries F g) (hF : F ∈ D.family) :
    JoinedIn D.family F (diag D.s D.t F D.J) := by
  obtain ⟨p, hp, q, hq, hp₁, hq₁, hqJ, h₁, -⟩ := D.exists_select g hg.mem g hg.mem
  exact ((hg.mul hq hq₁ hqJ).joinedIn_absorber hF hp hp₁ h₁).trans
    ((carries_diag F).joinedIn_conj (D.diag_mem F hF) (absorber_mem hp)
      (absorber_mem_unitary hp₁)).symm

omit [IsTopologicalRing R] [ContinuousStar R] [ContinuousSMul ℝ R] in
/-- **If an even involution anticommutes with the families, they all contain the involution.** -/
theorem carries_of_grading {ε : R} (h₁ : ε * ε = 1) (h₂ : star ε = ε) (hε : ε ∈ D.even)
    (hF : F ∈ D.family) (hF₁ : D.proj F * D.proj F = 1) (hF₂ : F * ε = -(ε * F))
    (hJ₁ : D.J * D.J = 1) (hJ₂ : D.J * ε = -(ε * D.J)) (hFJ : F * D.J ∈ D.even) :
    D.Carries F ((1 / 2 : ℝ) • transfer ε F D.J) := by
  have e₁ : D.proj ε * D.proj ε = 1 := by rw [← map_mul, h₁, map_one]
  have e₂ : D.proj D.J * D.proj D.J = 1 := by rw [← map_mul, hJ₁, map_one]
  have e₃ : D.proj F * D.proj ε = -(D.proj ε * D.proj F) := by
    rw [← map_mul, hF₂, map_neg, map_mul]
  have e₄ : D.proj D.J * D.proj ε = -(D.proj ε * D.proj D.J) := by
    rw [← map_mul, hJ₂, map_neg, map_mul]
  have e₅ : D.proj (transfer ε F D.J) = transfer (D.proj ε) (D.proj F) (D.proj D.J) := by
    simp [transfer]
  refine ⟨SMulMemClass.smul_mem _
    (add_mem (add_mem (one_mem _) hε) (mul_mem (sub_mem (one_mem _) hε) hFJ)), ?_, ?_⟩
  · have h : star ((1 / 2 : ℝ) • transfer ε F D.J) * ((1 / 2 : ℝ) • transfer ε F D.J) =
        1 + (1 / 4 : ℝ) • (star (transfer ε F D.J) * transfer ε F D.J - 4) := by
      have h : (1 / 4 : ℝ) • (4 : R) = 1 := by
        rw [← map_ofNat (algebraMap ℝ R) 4, Algebra.algebraMap_eq_smul_one, smul_smul]
        norm_num
      rw [star_smul, star_trivial, smul_mul_smul_comm, smul_sub, h]
      norm_num
    rw [← D.proj_star, ← map_mul, h, map_add, map_one, proj_smul, add_zero]
    rw [map_sub, map_mul, D.proj_star, e₅, star_transfer_mul e₁ hF₁ e₂ e₃ e₄
      (by rw [← D.proj_star, h₂]) (by rw [← D.proj_star, D.star_eq F hF])
      (by rw [← D.proj_star, D.star_eq _ D.J_mem]), map_ofNat, sub_self]
  · rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine proj_smul _ ?_
    rw [map_sub, map_mul, map_mul, e₅, mul_transfer hF₁ e₂ e₃, sub_self]

end Absorption

end FurtherNotions
