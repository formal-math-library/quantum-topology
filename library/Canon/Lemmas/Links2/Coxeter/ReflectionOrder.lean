import Canon.Lemmas.Coxeter.GeometricLiftable

/-!
# The order of a product of two reflections

Two reflections of a real vector space whose mirrors meet at the angle `π / m` have a product of
order dividing `m`.
-/

namespace Published2.Coxeter

open Module CoxeterMatrix

variable {V S : Type*} [AddCommGroup V] [Module ℝ V] {M : CoxeterMatrix S} {s t : S}

/-- Two reflections `v ↦ v - f(v) x` and `v ↦ v - g(v) y` whose mirrors meet at the angle `π / m`,
where `m = m_st` is an entry of a Coxeter matrix, satisfy the Coxeter relation of `s` and `t`. -/
theorem preReflection_mul_preReflection_pow (h0 : M s t ≠ 0) (hst : s ≠ t) {x y : V}
    {f g : Dual ℝ V} (hf : f x = 2) (hg : g y = 2) (hfy : f y = -2 * Real.cos (Real.pi / M s t))
    (hgx : g x = -2 * Real.cos (Real.pi / M s t)) :
    (preReflection x f * preReflection y g) ^ M s t = 1 := by
  classical
  set c := Real.cos (Real.pi / M s t) with hc
  have hm : (1 : ℝ) < M s t := by
    have := M.off_diagonal s t hst
    exact_mod_cast (by lia : 1 < M s t)
  have hc : 1 - c ^ 2 ≠ 0 := by
    rw [hc, ← Real.sin_sq]
    exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos hm)) 2).ne'
  have hss (r : S) : M.geometricRoot r (Finsupp.single r 1) = 2 := by
    simp [geometricRoot, geometricCartanMatrix]
  have hs' : M.geometricRoot s (Finsupp.single t 1) = -2 * c := by
    simp [geometricRoot, geometricCartanMatrix, M.symmetric t s, h0, c]
  have ht' : M.geometricRoot t (Finsupp.single s 1) = -2 * c := by
    simp [geometricRoot, geometricCartanMatrix, h0, c]
  let Ψ : (S →₀ ℝ) →ₗ[ℝ] V := Finsupp.linearCombination ℝ fun r => if r = s then x else y
  have hΨs : Ψ (Finsupp.single s 1) = x := by simp [Ψ]
  have hΨt : Ψ (Finsupp.single t 1) = y := by simp [Ψ, hst.symm]
  have key (k : ℕ) : ∀ (v : V) (v' : S →₀ ℝ), M.geometricRoot s v' = f v →
      M.geometricRoot t v' = g v → ((preReflection x f * preReflection y g) ^ k) v - v =
        Ψ (((M.geometricReflection s * M.geometricReflection t) ^ k) v' - v') := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v v' h1 h2
      have h := ih ((preReflection x f * preReflection y g) v)
        ((M.geometricReflection s * M.geometricReflection t) v')
        (by simp only [Module.End.mul_apply, geometricReflection, preReflection_apply, map_sub,
          map_smul, h1, h2, hss, hs', hf, hfy])
        (by simp only [Module.End.mul_apply, geometricReflection, preReflection_apply, map_sub,
          map_smul, h1, h2, hss, hs', ht', hg, hfy, hgx])
      have h' : (preReflection x f * preReflection y g) v - v =
          Ψ ((M.geometricReflection s * M.geometricReflection t) v' - v') := by
        simp only [Module.End.mul_apply, geometricReflection, preReflection_apply, map_sub,
          map_smul, h1, h2, hs', hfy, hΨs, hΨt]
        abel
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply _ _ v',
        ← sub_add_sub_cancel, h, h', ← map_add, sub_add_sub_cancel]
  ext v
  have h := key (M s t) v (((f v + c * g v) / (2 * (1 - c ^ 2))) • Finsupp.single s 1 +
      ((g v + c * f v) / (2 * (1 - c ^ 2))) • Finsupp.single t 1)
    (by rw [map_add, map_smul, map_smul, hss, hs', smul_eq_mul, smul_eq_mul]; field_simp; ring)
    (by rw [map_add, map_smul, map_smul, hss, ht', smul_eq_mul, smul_eq_mul]; field_simp; ring)
  rw [M.isLiftable_geometricReflection s t, Module.End.one_apply, sub_self, map_zero] at h
  exact sub_eq_zero.1 h

end Published2.Coxeter
