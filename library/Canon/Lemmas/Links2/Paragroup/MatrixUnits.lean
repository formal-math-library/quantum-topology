/-
Homomorphisms from the algebra of strings of one length.
-/
import Canon.Lemmas.Links2.Paragroup.StringTrace

/-!
# Homomorphisms from the algebra of strings of one length

The strings of length `n` are matrix units, so a homomorphism from their algebra to a star-algebra
is the same as a system of matrix units indexed by the pairs of paths with a common end.

* `Published2.Paragroup.StringGraph.ofUnits`: the homomorphism given by a system of matrix units.
* `Published2.Paragroup.StringGraph.hom_ext`: a homomorphism is determined by its values at strings.
-/

open Matrix

namespace Published2.Paragroup.StringGraph

variable {V : Type} {Γ : StringGraph V} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
  [StarModule ℂ 𝔄] {n : ℕ}

noncomputable instance : Fintype (Σ v, Γ.Path n v) := Fintype.ofFinite _

/-- Every element of the algebra of strings is a combination of strings. -/
theorem sum_sigma_smul_string (x : Γ.Level n) :
    ∑ p : Σ v, Γ.Path n v, ∑ q : Γ.Path n p.1, x p.1 p.2 q • string p.2 q = x := by
  classical
  ext v a b
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, string_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨v, a⟩, Finset.sum_eq_single b]
  · simp
  · intro q _ hq
    simp [hq]
  · simp
  · intro p _ hp
    exact Finset.sum_eq_zero fun q _ => if_neg fun h => hp h.1
  · simp

theorem hom_ext {B : Type*} [Semiring B] [Algebra ℂ B] [Star B] {f g : Γ.Level n →⋆ₐ[ℂ] B}
    (h : ∀ v (p q : Γ.Path n v), f (string p q) = g (string p q)) : f = g := by
  ext x
  rw [← sum_sigma_smul_string x]
  simp only [map_sum, map_smul, h]

/-- A system of matrix units indexed by the pairs of paths of length `n` with a common end. -/
structure IsUnits (m : ∀ v, Γ.Path n v → Γ.Path n v → 𝔄) : Prop where
  star_eq : ∀ v p q, star (m v p q) = m v q p
  mul_eq : ∀ v p q r, m v p q * m v q r = m v p r
  mul_eq_zero : ∀ v w p q (p' q' : Γ.Path n w), (⟨v, q⟩ : Σ v, Γ.Path n v) ≠ ⟨w, p'⟩ →
    m v p q * m w p' q' = 0
  sum_eq : ∑ p : Σ v, Γ.Path n v, m p.1 p.2 p.2 = 1

/-- The homomorphism from the algebra of strings that carries them to given matrix units. -/
noncomputable def ofUnits (m : ∀ v, Γ.Path n v → Γ.Path n v → 𝔄) (hm : IsUnits m) :
    Γ.Level n →⋆ₐ[ℂ] 𝔄 where
  toFun x := ∑ p : Σ v, Γ.Path n v, ∑ q : Γ.Path n p.1, x p.1 p.2 q • m p.1 p.2 q
  map_one' := by
    rw [← hm.sum_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro q _ hq
      simp [Matrix.one_apply_ne hq.symm]
    · simp
  map_mul' x y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h (r : Γ.Path n p.1) : x p.1 p.2 r • m p.1 p.2 r *
        (∑ p' : Σ v, Γ.Path n v, ∑ q : Γ.Path n p'.1, y p'.1 p'.2 q • m p'.1 p'.2 q) =
          ∑ q : Γ.Path n p.1, (x p.1 p.2 r * y p.1 r q) • m p.1 p.2 q := by
      rw [Finset.mul_sum, Finset.sum_eq_single ⟨p.1, r⟩, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun q _ => by rw [smul_mul_smul_comm, hm.mul_eq]
      · intro p' _ hp'
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun q _ => by
          rw [smul_mul_smul_comm, hm.mul_eq_zero _ _ _ _ _ _ hp'.symm, smul_zero]
      · simp
    rw [Finset.sum_mul, Finset.sum_congr rfl fun r _ => h r, Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_smul, Pi.mul_apply, mul_apply]
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one r (A := 𝔄), ← hm.sum_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.2]
    · simp [Matrix.algebraMap_eq_diagonal]
    · intro q _ hq
      simp [Matrix.algebraMap_eq_diagonal, hq.symm]
    · simp
  map_star' x := by
    let e : (Σ p : Σ v, Γ.Path n v, Γ.Path n p.1) ≃ Σ p : Σ v, Γ.Path n v, Γ.Path n p.1 :=
      ⟨fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    simp only [star_sum, star_smul, hm.star_eq]
    rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
    exact Fintype.sum_equiv e _ _ fun p => rfl

theorem ofUnits_string (m : ∀ v, Γ.Path n v → Γ.Path n v → 𝔄) (hm : IsUnits m) {v : V}
    (p q : Γ.Path n v) : ofUnits m hm (string p q) = m v p q := by
  classical
  change ∑ a : Σ v, Γ.Path n v, ∑ b : Γ.Path n a.1, string p q a.1 a.2 b • m a.1 a.2 b = _
  rw [Finset.sum_eq_single ⟨v, p⟩, Finset.sum_eq_single q]
  · simp [string_apply]
  · intro b _ hb
    simp [string_apply, hb.symm]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by rw [string_apply, if_neg fun h => ha h.1.symm, zero_smul]
  · simp

theorem string_mul_mul_string {v : V} (x : Γ.Level n) (a p q b : Γ.Path n v) :
    string a p * x * string q b = x v p q • string a b := by
  ext w : 1
  obtain rfl | hw := eq_or_ne w v
  · simp [string_apply_self, Matrix.single_mul_mul_single]
  · simp [string_apply_ne hw]

theorem string_mul_mul_string_of_ne {v w : V} (h : v ≠ w) (x : Γ.Level n) (a p : Γ.Path n v)
    (q b : Γ.Path n w) : string a p * x * string q b = 0 := by
  ext u : 1
  obtain rfl | hu := eq_or_ne u v
  · simp [string_apply_ne h]
  · simp [string_apply_ne hu]

omit [StarModule ℂ 𝔄] in
/-- A homomorphism is injective as soon as it does not vanish at a string with equal paths. -/
theorem injective_of_string_ne_zero (f : Γ.Level n →⋆ₐ[ℂ] 𝔄)
    (h : ∀ v (p : Γ.Path n v), f (string p p) ≠ 0) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext v p q
  have h2 := congrArg f (string_mul_mul_string x p p q p)
  rw [map_mul, map_mul, hx, mul_zero, zero_mul, map_smul] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right (h v p)

/-- A Jones projection is a combination of strings whose paths end with a step and its reverse. -/
theorem jonesProj_eq_sum_string (Γ : StringGraph V) (n : ℕ) :
    Γ.jonesProj n = ∑ p : Σ v, Γ.Path n v, ∑ e : EdgeTo Γ.graph p.1, ∑ f : EdgeTo Γ.graph p.1,
      ((√(Γ.weight e.source * Γ.weight f.source) / (Γ.eigenvalue * Γ.weight p.1) : ℝ) : ℂ) •
        string (p.2.detour e) (p.2.detour f) := by
  ext v : 1
  rw [Finset.sum_apply]
  refine Fintype.sum_of_injective (fun p : Γ.Path n v => (⟨v, p⟩ : Σ v, Γ.Path n v))
    sigma_mk_injective _ _ (fun p hp => ?_) fun p => ?_
  · have hv : v ≠ p.1 := fun h => hp (by subst h; exact ⟨p.2, rfl⟩)
    simp [Finset.sum_apply, string_apply_ne hv]
  · simp [Finset.sum_apply, string_apply_self]

end Published2.Paragroup.StringGraph
