/-
The steps of a string at a fusion vertex of the Walker–Wang model.
-/
import Canon.Lemmas.FusionTheory.Duality
import Mathlib.Analysis.Real.Sqrt

/-!
# Fusion vertices as mirrored splitting vertices

A junction of a string with label `s` on an edge with the labels `U` before it and `D` after it
is a vector of `V s D U` or of `V D s U`. Bending the string turns it into a junction of the
string with the dual label `s'` on the edge with the labels exchanged, a vector of `V s' U D` or
of `V U s' D`. With one pair vector `q ∈ V s' s 1` for both sides these translations
`junctionLeft` and `junctionRight` are unitary.

In these coordinates a slide of the string round a corner of a fusion vertex, an F-symbol with
square roots of quantum dimensions, is the transpose of the slide of the dual string round the
mirrored corner of a splitting vertex, which runs the other way.

## Main results

* `FusionTheory.fusionSlide_rootFirst`: from the root to the first leg.
* `FusionTheory.fusionSlide_middle`: from the first leg to the second.
* `FusionTheory.fusionSlide_secondRoot`: from the second leg to the root.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M) {s s' : M}

/-- Bending a junction whose string points to the left: from `V s D U` to `V s' U D`. -/
noncomputable def junctionLeft (q : T.V s' s T.one) (D U : M) :
    Matrix (T.V s D U) (T.V s' U D) ℂ :=
  ((Real.sqrt (T.qdim s * T.qdim D / T.qdim U) : ℝ) : ℂ) • T.bendLeft q D U

/-- Bending a junction whose string points to the right: from `V D s U` to `V U s' D`. -/
noncomputable def junctionRight (q : T.V s' s T.one) (D U : M) :
    Matrix (T.V D s U) (T.V U s' D) ℂ :=
  ((Real.sqrt (T.qdim s * T.qdim U / T.qdim D) : ℝ) : ℂ) • (T.bendRight q U D)ᴴ

variable (q : T.V s' s T.one)

/-- A pair vector relates labels of equal quantum dimension. -/
theorem qdim_eq_of_V_one (q : T.V s' s T.one) : T.qdim s' = T.qdim s := by
  obtain rfl := eq_dual_of_V_one_left T q
  exact qdim_dual T s

/-- `junctionLeft` is unitary, on the rows. -/
theorem junctionLeft_mul_conjTranspose (D U : M) :
    T.junctionLeft q D U * (T.junctionLeft q D U)ᴴ = 1 := by
  have hs := T.qdim_pos s
  have hD := T.qdim_pos D
  have hU := T.qdim_pos U
  rw [junctionLeft, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    bendLeft_mul_conjTranspose, smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    div_mul_div_cancel₀ hU.ne', div_self (mul_pos hs hD).ne', Complex.ofReal_one, one_smul]

/-- `junctionLeft` is unitary, on the columns. -/
theorem conjTranspose_mul_junctionLeft (D U : M) :
    (T.junctionLeft q D U)ᴴ * T.junctionLeft q D U = 1 := by
  have hs := T.qdim_pos s
  have hD := T.qdim_pos D
  have hU := T.qdim_pos U
  rw [junctionLeft, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_mul_bendLeft, smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    div_mul_div_cancel₀ hU.ne', div_self (mul_pos hs hD).ne', Complex.ofReal_one, one_smul]

/-- `junctionRight` is unitary, on the rows. -/
theorem junctionRight_mul_conjTranspose (D U : M) :
    T.junctionRight q D U * (T.junctionRight q D U)ᴴ = 1 := by
  have hs := T.qdim_pos s
  have hD := T.qdim_pos D
  have hU := T.qdim_pos U
  rw [junctionRight, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, conjTranspose_mul_bendRight, smul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), T.qdim_eq_of_V_one q, mul_comm (T.qdim U),
    div_mul_div_cancel₀ hD.ne', div_self (mul_pos hs hU).ne', Complex.ofReal_one, one_smul]

/-- `junctionRight` is unitary, on the columns. -/
theorem conjTranspose_mul_junctionRight (D U : M) :
    (T.junctionRight q D U)ᴴ * T.junctionRight q D U = 1 := by
  have hs := T.qdim_pos s
  have hD := T.qdim_pos D
  have hU := T.qdim_pos U
  rw [junctionRight, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, bendRight_mul_conjTranspose, smul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), T.qdim_eq_of_V_one q, mul_comm (T.qdim U),
    div_mul_div_cancel₀ hD.ne', div_self (mul_pos hs hU).ne', Complex.ofReal_one, one_smul]

/-- The bends round a corner between the root and the first leg, before normalisation: the
pentagon equation of `s' s a₁ b`. -/
theorem sum_star_F_mul_bendLeft {a₀ a₁ b c₀ c : M} (x' : T.V a₁ b c) (ψa : T.V s a₁ a₀)
    (x : T.V a₀ b c₀) (ω : T.V s' c₀ c) :
    ∑ ψc, star (T.F s a₁ b c₀ ⟨a₀, ψa, x⟩ ⟨c, ψc, x'⟩) * T.bendLeft q c c₀ ψc ω =
      ∑ η, T.bendLeft q a₁ a₀ ψa η * T.F s' a₀ b c ⟨a₁, η, x'⟩ ⟨c₀, ω, x⟩ := by
  classical
  calc ∑ ψc, star (T.F s a₁ b c₀ ⟨a₀, ψa, x⟩ ⟨c, ψc, x'⟩) * T.bendLeft q c c₀ ψc ω
      = ∑ r : Σ t, T.V s t c₀ × T.V a₁ b t, star (T.F s a₁ b c₀ ⟨a₀, ψa, x⟩ r) *
          ∑ g : T.V T.one r.1 c, T.F T.one a₁ b c ⟨a₁, T.unitR a₁, x'⟩ ⟨r.1, g, r.2.2⟩ *
            T.F s' s r.1 c ⟨T.one, q, g⟩ ⟨c₀, ω, r.2.1⟩ := by
        rw [Fintype.sum_sigma, Fintype.sum_eq_single c, Fintype.sum_prod_type]
        · refine Finset.sum_congr rfl fun ψc _ => ?_
          rw [Fintype.sum_eq_single x']
          · rw [Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg,
              F_vacuum_left, if_pos rfl, one_mul]
            rfl
          · intro z hz
            rw [Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg,
              F_vacuum_left, if_neg (Ne.symm hz), zero_mul, mul_zero]
        · intro t ht
          have : IsEmpty (T.V T.one t c) := ⟨fun g => ht (T.vacuum_left t c g)⟩
          exact Finset.sum_eq_zero fun w _ => by simp
    _ = ∑ r : Σ t, T.V s t c₀ × T.V a₁ b t, star (T.F s a₁ b c₀ ⟨a₀, ψa, x⟩ r) *
          ∑ e, ∑ h : T.V s' e a₁, ∑ i : T.V s a₁ e, ∑ j : T.V e b c₀,
            T.F s' s a₁ a₁ ⟨T.one, q, T.unitR a₁⟩ ⟨e, h, i⟩ *
              T.F s' e b c ⟨a₁, h, x'⟩ ⟨c₀, ω, j⟩ * T.F s a₁ b c₀ ⟨e, i, j⟩ r := by
        refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
        exact T.pentagon s' s a₁ b c T.one a₁ c₀ r.1 q (T.unitR a₁) x' ω r.2.1 r.2.2
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.sum_comm (γ := (Σ t, T.V s t c₀ × T.V a₁ b t))]
        simp only [mul_comm (star _), mul_assoc, ← Finset.mul_sum, T.F_mul_star]
        rw [Fintype.sum_eq_single a₀]
        · refine Finset.sum_congr rfl fun η _ => ?_
          rw [Fintype.sum_eq_single ψa, Fintype.sum_eq_single x, if_pos rfl, mul_one]
          · rfl
          · intro j hj
            rw [if_neg (by simpa using hj), mul_zero]
          · intro i hi
            rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
            rw [if_neg (by simp [hi]), mul_zero]
        · intro e he
          refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
          rw [if_neg (fun h' => he (congrArg Sigma.fst h')), mul_zero]

/-- The bends round the corner between the two legs, before normalisation: the pentagon equation
of `a₀ s' s b₀`. -/
theorem sum_F_mul_star_bendRight {a₀ a₁ b₀ b₁ c : M} (x' : T.V a₀ b₀ c) (ψ : T.V s b₀ b₁)
    (x : T.V a₁ b₁ c) (χ' : T.V a₀ s' a₁) :
    ∑ χ, T.F a₁ s b₀ c ⟨a₀, χ, x'⟩ ⟨b₁, x, ψ⟩ * (T.bendRight q a₀ a₁)ᴴ χ χ' =
      ∑ η, T.bendLeft q b₀ b₁ ψ η * star (T.F a₀ s' b₁ c ⟨a₁, χ', x⟩ ⟨b₀, x', η⟩) := by
  classical
  let W : (Σ p, T.V a₀ s' p × T.V p s a₀) → ℂ := fun l =>
    star (T.F a₀ s' s a₀ l ⟨T.one, T.unitL a₀, q⟩)
  have hB : ∀ σ (a' : T.V a₀ σ c) (b' : T.V s' b₁ σ),
      ∑ l, W l * ∑ g : T.V l.1 b₁ c, T.F l.1 s b₀ c ⟨a₀, l.2.2, x'⟩ ⟨b₁, g, ψ⟩ *
          T.F a₀ s' b₁ c ⟨l.1, l.2.1, g⟩ ⟨σ, a', b'⟩ =
        ∑ j : T.V T.one b₀ σ, T.F a₀ T.one b₀ c ⟨a₀, T.unitL a₀, x'⟩ ⟨σ, a', j⟩ *
          T.F s' s b₀ σ ⟨T.one, q, j⟩ ⟨b₁, b', ψ⟩ := by
    intro σ a' b'
    have hp : ∀ l : (Σ p, T.V a₀ s' p × T.V p s a₀),
        (∑ g : T.V l.1 b₁ c, T.F l.1 s b₀ c ⟨a₀, l.2.2, x'⟩ ⟨b₁, g, ψ⟩ *
          T.F a₀ s' b₁ c ⟨l.1, l.2.1, g⟩ ⟨σ, a', b'⟩) =
        ∑ r, ∑ h : T.V a₀ r a₀, ∑ i : T.V s' s r, ∑ j : T.V r b₀ σ,
          T.F a₀ s' s a₀ l ⟨r, h, i⟩ * T.F a₀ r b₀ c ⟨a₀, h, x'⟩ ⟨σ, a', j⟩ *
            T.F s' s b₀ σ ⟨r, i, j⟩ ⟨b₁, b', ψ⟩ := fun l =>
      T.pentagon a₀ s' s b₀ c l.1 a₀ σ b₁ l.2.1 l.2.2 x' a' b' ψ
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := (Σ p, T.V a₀ s' p × T.V p s a₀))]
    simp only [W, mul_assoc]
    simp only [← mul_assoc (star _) (T.F a₀ s' s a₀ _ _), ← Finset.sum_mul, T.star_F_mul]
    have := T.subsingleton_V_one s' s
    rw [Fintype.sum_eq_single T.one]
    · rw [Fintype.sum_eq_single (T.unitL a₀) fun h hh => absurd (T.unitL_unique a₀ h) hh,
        Fintype.sum_subsingleton _ q]
      exact Finset.sum_congr rfl fun j _ => by rw [if_pos rfl, one_mul]
    · intro r hr
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (fun he => hr (congrArg Sigma.fst he).symm), zero_mul]
  calc ∑ χ, T.F a₁ s b₀ c ⟨a₀, χ, x'⟩ ⟨b₁, x, ψ⟩ * (T.bendRight q a₀ a₁)ᴴ χ χ'
      = ∑ r : (Σ σ, T.V a₀ σ c × T.V s' b₁ σ), star (T.F a₀ s' b₁ c ⟨a₁, χ', x⟩ r) *
          ∑ l, W l * ∑ g : T.V l.1 b₁ c, T.F l.1 s b₀ c ⟨a₀, l.2.2, x'⟩ ⟨b₁, g, ψ⟩ *
            T.F a₀ s' b₁ c ⟨l.1, l.2.1, g⟩ r := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.sum_comm (γ := (Σ σ, T.V a₀ σ c × T.V s' b₁ σ))]
        simp only [mul_comm (star _), mul_assoc, ← Finset.mul_sum, T.F_mul_star]
        rw [Fintype.sum_sigma, Fintype.sum_eq_single a₁, Fintype.sum_prod_type, Finset.sum_comm]
        · refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Fintype.sum_eq_single χ', Fintype.sum_eq_single x, if_pos rfl, mul_one]
          · exact mul_comm _ _
          · intro g hg
            rw [if_neg (by simpa using hg), mul_zero]
          · intro χ₁ hχ
            rw [Finset.sum_eq_zero fun g _ => ?_, mul_zero]
            rw [if_neg (by simp [hχ]), mul_zero]
        · intro p hp
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [Finset.sum_eq_zero fun g _ => ?_, mul_zero]
          rw [if_neg (fun h' => hp (congrArg Sigma.fst h')), mul_zero]
    _ = ∑ r : (Σ σ, T.V a₀ σ c × T.V s' b₁ σ), star (T.F a₀ s' b₁ c ⟨a₁, χ', x⟩ r) *
          ∑ j : T.V T.one b₀ r.1, T.F a₀ T.one b₀ c ⟨a₀, T.unitL a₀, x'⟩ ⟨r.1, r.2.1, j⟩ *
            T.F s' s b₀ r.1 ⟨T.one, q, j⟩ ⟨b₁, r.2.2, ψ⟩ := by
        exact Finset.sum_congr rfl fun r _ => congrArg _ (hB r.1 r.2.1 r.2.2)
    _ = _ := by
        rw [Fintype.sum_sigma, Fintype.sum_eq_single b₀, Fintype.sum_prod_type, Finset.sum_comm]
        · refine Finset.sum_congr rfl fun η _ => ?_
          rw [Fintype.sum_eq_single x']
          · rw [Fintype.sum_eq_single (T.unitR b₀) fun j hj => absurd (T.unitR_unique b₀ j) hj,
              F_vacuum_middle, if_pos rfl, one_mul]
            exact mul_comm _ _
          · intro z hz
            rw [Fintype.sum_eq_single (T.unitR b₀) fun j hj => absurd (T.unitR_unique b₀ j) hj,
              F_vacuum_middle, if_neg (Ne.symm hz), zero_mul, mul_zero]
        · intro σ hσ
          have : IsEmpty (T.V T.one b₀ σ) := ⟨fun j => hσ (T.vacuum_left b₀ σ j).symm⟩
          exact Finset.sum_eq_zero fun w _ => by simp

/-- The bends round a corner between the second leg and the root, before normalisation: the
pentagon equation of `a b₁ s' s`. -/
theorem sum_star_F_mul_star_bendRight {a b₀ b₁ c₀ c₁ : M} (x' : T.V a b₁ c₁) (χc : T.V c₀ s c₁)
    (x : T.V a b₀ c₀) (η : T.V b₁ s' b₀) :
    ∑ χb, star (T.F a b₀ s c₁ ⟨c₀, x, χc⟩ ⟨b₁, x', χb⟩) * (T.bendRight q b₁ b₀)ᴴ χb η =
      ∑ ω, (T.bendRight q c₁ c₀)ᴴ χc ω * T.F a b₁ s' c₀ ⟨c₁, x', ω⟩ ⟨b₀, x, η⟩ := by
  classical
  let W : (Σ p, T.V a b₁ p × T.V p s' c₀) → ℂ := fun l =>
    star (T.F a b₁ s' c₀ l ⟨b₀, x, η⟩)
  have hp : ∀ l : (Σ p, T.V a b₁ p × T.V p s' c₀),
      (∑ g : T.V l.1 T.one c₁, T.F l.1 s' s c₁ ⟨c₀, l.2.2, χc⟩ ⟨T.one, g, q⟩ *
        T.F a b₁ T.one c₁ ⟨l.1, l.2.1, g⟩ ⟨b₁, x', T.unitL b₁⟩) =
      ∑ r, ∑ h : T.V a r c₀, ∑ i : T.V b₁ s' r, ∑ j : T.V r s b₁,
        T.F a b₁ s' c₀ l ⟨r, h, i⟩ * T.F a r s c₁ ⟨c₀, h, χc⟩ ⟨b₁, x', j⟩ *
          T.F b₁ s' s b₁ ⟨r, i, j⟩ ⟨T.one, T.unitL b₁, q⟩ := fun l =>
    T.pentagon a b₁ s' s c₁ l.1 c₀ b₁ T.one l.2.1 l.2.2 χc x' (T.unitL b₁) q
  have key : ∑ l, W l * (∑ g : T.V l.1 T.one c₁,
        T.F l.1 s' s c₁ ⟨c₀, l.2.2, χc⟩ ⟨T.one, g, q⟩ *
          T.F a b₁ T.one c₁ ⟨l.1, l.2.1, g⟩ ⟨b₁, x', T.unitL b₁⟩) =
      ∑ j, T.F a b₀ s c₁ ⟨c₀, x, χc⟩ ⟨b₁, x', j⟩ * T.bendRight q b₁ b₀ η j := by
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := (Σ p, T.V a b₁ p × T.V p s' c₀))]
    simp only [W, mul_assoc]
    simp only [← mul_assoc (star _) (T.F a b₁ s' c₀ _ _), ← Finset.sum_mul, T.star_F_mul]
    rw [Fintype.sum_eq_single b₀]
    · rw [Fintype.sum_eq_single x]
      · rw [Fintype.sum_eq_single η]
        · exact Finset.sum_congr rfl fun j _ => by rw [if_pos rfl, one_mul]; rfl
        · intro i hi
          exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by simpa using Ne.symm hi), zero_mul]
      · intro h hh
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [if_neg (by simp [Ne.symm hh]), zero_mul]
    · intro r hr
      exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => by
          rw [if_neg (fun he => hr (congrArg Sigma.fst he).symm), zero_mul]
  have hL : ∑ l, W l * (∑ g : T.V l.1 T.one c₁,
        T.F l.1 s' s c₁ ⟨c₀, l.2.2, χc⟩ ⟨T.one, g, q⟩ *
          T.F a b₁ T.one c₁ ⟨l.1, l.2.1, g⟩ ⟨b₁, x', T.unitL b₁⟩) =
      ∑ ω, star (T.F a b₁ s' c₀ ⟨c₁, x', ω⟩ ⟨b₀, x, η⟩) * T.bendRight q c₁ c₀ ω χc := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single c₁, Fintype.sum_prod_type, Finset.sum_comm]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Fintype.sum_eq_single x']
      · rw [Fintype.sum_eq_single (T.unitL c₁) fun g hg => absurd (T.unitL_unique c₁ g) hg,
          F_vacuum_right, if_pos rfl, mul_one]
        rfl
      · intro z hz
        rw [Fintype.sum_eq_single (T.unitL c₁) fun g hg => absurd (T.unitL_unique c₁ g) hg,
          F_vacuum_right, if_neg hz, mul_zero, mul_zero]
    · intro p hp
      have : IsEmpty (T.V p T.one c₁) := ⟨fun g => hp (T.vacuum_right p c₁ g)⟩
      exact Finset.sum_eq_zero fun w _ => by simp
  have h := congrArg star (key.symm.trans hL)
  simp only [star_sum, star_mul', star_star] at h
  simp only [conjTranspose_apply]
  exact h.trans (Finset.sum_congr rfl fun ω _ => mul_comm _ _)

/-- At a fusion vertex the slide from the root to the first leg, between junctions pointing to
the left, is the transpose of the slide of the dual string from the first leg of a splitting
vertex to its root. -/
theorem fusionSlide_rootFirst {a₀ a₁ b c₀ c : M} (x' : T.V a₁ b c) (ψa : T.V s a₁ a₀)
    (x : T.V a₀ b c₀) (ω : T.V s' c₀ c) :
    ∑ ψc, ((Real.sqrt (T.qdim a₁ * T.qdim c₀ / (T.qdim a₀ * T.qdim c)) : ℝ) : ℂ) *
        star (T.F s a₁ b c₀ ⟨a₀, ψa, x⟩ ⟨c, ψc, x'⟩) * T.junctionLeft q c c₀ ψc ω =
      ∑ η, T.junctionLeft q a₁ a₀ ψa η * T.F s' a₀ b c ⟨a₁, η, x'⟩ ⟨c₀, ω, x⟩ := by
  have := T.qdim_pos s
  have := T.qdim_pos a₀
  have := T.qdim_pos a₁
  have := T.qdim_pos c₀
  have := T.qdim_pos c
  have hsc : (Real.sqrt (T.qdim a₁ * T.qdim c₀ / (T.qdim a₀ * T.qdim c)) : ℂ) *
      (Real.sqrt (T.qdim s * T.qdim c / T.qdim c₀) : ℂ) =
      (Real.sqrt (T.qdim s * T.qdim a₁ / T.qdim a₀) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  simp only [junctionLeft, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← T.sum_star_F_mul_bendLeft q x' ψa x ω, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψc _ => ?_
  rw [← hsc]
  ring

/-- At a fusion vertex the slide from the first leg to the second is the transpose of the slide
of the dual string from the second leg of a splitting vertex to the first. -/
theorem fusionSlide_middle {a₀ a₁ b₀ b₁ c : M} (x' : T.V a₀ b₀ c) (ψ : T.V s b₀ b₁)
    (x : T.V a₁ b₁ c) (χ' : T.V a₀ s' a₁) :
    ∑ χ, ((Real.sqrt (T.qdim a₁ * T.qdim b₀ / (T.qdim a₀ * T.qdim b₁)) : ℝ) : ℂ) *
        T.F a₁ s b₀ c ⟨a₀, χ, x'⟩ ⟨b₁, x, ψ⟩ * T.junctionRight q a₁ a₀ χ χ' =
      ∑ η, T.junctionLeft q b₀ b₁ ψ η * star (T.F a₀ s' b₁ c ⟨a₁, χ', x⟩ ⟨b₀, x', η⟩) := by
  have := T.qdim_pos s
  have := T.qdim_pos a₀
  have := T.qdim_pos a₁
  have := T.qdim_pos b₀
  have := T.qdim_pos b₁
  have hsc : (Real.sqrt (T.qdim a₁ * T.qdim b₀ / (T.qdim a₀ * T.qdim b₁)) : ℂ) *
      (Real.sqrt (T.qdim s * T.qdim a₀ / T.qdim a₁) : ℂ) =
      (Real.sqrt (T.qdim s * T.qdim b₀ / T.qdim b₁) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  simp only [junctionLeft, junctionRight, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← T.sum_F_mul_star_bendRight q x' ψ x χ', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← hsc]
  ring

/-- At a fusion vertex the slide from the second leg to the root, between junctions pointing to
the right, is the transpose of the slide of the dual string from the root of a splitting vertex
to its second leg. -/
theorem fusionSlide_secondRoot {a b₀ b₁ c₀ c₁ : M} (x' : T.V a b₁ c₁) (χc : T.V c₀ s c₁)
    (x : T.V a b₀ c₀) (η : T.V b₁ s' b₀) :
    ∑ χb, ((Real.sqrt (T.qdim b₀ * T.qdim c₁ / (T.qdim b₁ * T.qdim c₀)) : ℝ) : ℂ) *
        star (T.F a b₀ s c₁ ⟨c₀, x, χc⟩ ⟨b₁, x', χb⟩) * T.junctionRight q b₀ b₁ χb η =
      ∑ ω, T.junctionRight q c₀ c₁ χc ω * T.F a b₁ s' c₀ ⟨c₁, x', ω⟩ ⟨b₀, x, η⟩ := by
  have := T.qdim_pos s
  have := T.qdim_pos b₀
  have := T.qdim_pos b₁
  have := T.qdim_pos c₀
  have := T.qdim_pos c₁
  have hsc : (Real.sqrt (T.qdim b₀ * T.qdim c₁ / (T.qdim b₁ * T.qdim c₀)) : ℂ) *
      (Real.sqrt (T.qdim s * T.qdim b₁ / T.qdim b₀) : ℂ) =
      (Real.sqrt (T.qdim s * T.qdim c₁ / T.qdim c₀) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  simp only [junctionRight, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← T.sum_star_F_mul_star_bendRight q x' χc x η, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun χb _ => ?_
  rw [← hsc]
  ring

end FusionTheory
