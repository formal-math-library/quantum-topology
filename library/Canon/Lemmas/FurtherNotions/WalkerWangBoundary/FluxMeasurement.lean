/-
Flux measurement on a boundary torus.
-/
import Canon.HigherFusion.WalkerWang.SMatrix
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ClosedString

/-!
# Flux measurement on a boundary torus

On a solid torus the strings along a closed curve that cannot be contracted on the boundary permute
the ground states as anyons fuse: in an orthonormal basis `e` of the ground space, the string with
label `s` takes `e t` to the sum of the `e u` with the fusion multiplicities. The same strings tell
the ground states apart: in another basis `f` the string with label `t` has the eigenvalue
`S_xt / S_x1` on `f x`.

## Main results

* `FurtherNotions.WalkerWang.star_hopfChar`, `FurtherNotions.WalkerWang.sum_hopfChar_mul_star`: the
  characters of a modular theory are orthogonal.
* `FurtherNotions.WalkerWang.SurfaceString.exists_orthonormalBasis_fusion`: closed strings permute the
  ground states as anyons fuse.
* `FurtherNotions.WalkerWang.SurfaceString.exists_orthonormalBasis_flux`: flux measurement.
-/

set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory HigherFusion.WalkerWang LatticeConjectures

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- Fusion with the vacuum. -/
theorem card_V_one_left (T : FusionTheory M) (a c : M) :
    Fintype.card (T.V T.one a c) = if a = c then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.card_eq_one_iff.2 ⟨T.unitR a, T.unitR_unique a⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun g => h (T.vacuum_left a c g)⟩

/-- The vacuum has dimension one. -/
theorem qdim_one (T : FusionTheory M) : T.qdim T.one = 1 := by
  have h := T.sum_card_V_mul_qdim T.one T.one
  simp only [card_V_one_left, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact (mul_eq_left₀ (T.qdim_pos T.one).ne').1 h.symm

/-- The value of the Hopf link is symmetric. -/
theorem qdim_mul_hopfChar (x a : M) :
    (T.qdim x : ℂ) * hopfChar B x a = T.qdim a * hopfChar B a x := by
  have h : ∀ y, (T.qdim y : ℂ) ≠ 0 := fun y => Complex.ofReal_ne_zero.2 (T.qdim_pos y).ne'
  simp only [hopfChar, mul_inv_cancel_left₀ (h _), monodromyPhase, B.card_V_comm x a,
    mul_comm (T.topologicalSpin B x)]

/-- A loop with the vacuum label has the value one. -/
theorem hopfChar_one_right (x : M) : hopfChar B x T.one = 1 := by
  have h := qdim_mul_hopfChar B x T.one
  rw [hopfChar_one, qdim_one, Complex.ofReal_one, one_mul] at h
  exact (mul_eq_left₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos x).ne')).1 h

/-- The dual label has the conjugate value. -/
theorem star_hopfChar (x a : M) : star (hopfChar B x a) = hopfChar B x (T.dual a) := by
  have hn : ∑ z, star (hopfChar B x z) * hopfChar B x z ≠ 0 := fun h => by
    have h' : ∑ z, Complex.normSq (hopfChar B x z) = 0 := by
      rw [← Complex.ofReal_eq_zero, Complex.ofReal_sum, ← h]
      exact Finset.sum_congr rfl fun z _ => Complex.normSq_eq_conj_mul_self
    refine one_ne_zero ((hopfChar_one_right B x).symm.trans ?_)
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ => Complex.normSq_nonneg _).1 h' T.one (Finset.mem_univ _))
  refine mul_right_cancel₀ hn ?_
  calc star (hopfChar B x a) * ∑ z, star (hopfChar B x z) * hopfChar B x z
      = ∑ z, ∑ r, (Fintype.card (T.V a z r) : ℂ) * star (hopfChar B x r) * hopfChar B x z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_assoc, mul_comm (star _) (star _), ← star_mul, hopfChar_mul, star_sum,
          Finset.sum_mul]
        simp only [star_mul', star_natCast]
    _ = hopfChar B x (T.dual a) * ∑ z, star (hopfChar B x z) * hopfChar B x z := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, hopfChar_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [T.card_V_dual_left a z r]
        ring

/-- The characters of different labels are orthogonal if the braiding is nondegenerate. -/
theorem sum_hopfChar_mul_star (hB : B.IsNondegenerate) (x y : M) :
    ∑ a, (T.qdim x * hopfChar B x a) * star (T.qdim y * hopfChar B y a : ℂ) =
      if x = y then ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) else 0 := by
  calc ∑ a, (T.qdim x * hopfChar B x a) * star (T.qdim y * hopfChar B y a : ℂ)
      = ∑ a, ∑ z, (Fintype.card (T.V x (T.dual y) z) : ℂ) * T.qdim z *
          (T.qdim a * hopfChar B z a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [qdim_mul_hopfChar B x, qdim_mul_hopfChar B y, star_mul', star_hopfChar,
          Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, hopfChar_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        linear_combination (-(Fintype.card (T.V x (T.dual y) z) : ℂ) * T.qdim a) *
          qdim_mul_hopfChar B z a
    _ = (Fintype.card (T.V x (T.dual y) T.one) : ℂ) * T.qdim T.one *
          ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, sum_qdim_mul_hopfChar B hB]
        simp
    _ = _ := by
        rw [Modular.card_V_dual_right, T.dual_dual, card_V_one_left, qdim_one]
        by_cases h : x = y
        · simp [h]
        · simp [h, Ne.symm h]

/-- **The regular representation in characters.** Operators that act on an orthonormal basis by the
fusion rules of a modular theory have an orthonormal basis of common eigenvectors, with the
characters as eigenvalues. -/
theorem exists_orthonormalBasis_hopfChar (hB : B.IsNondegenerate) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] (e : OrthonormalBasis M ℂ G)
    {W : M → G →ₗ[ℂ] G} (hW : ∀ t s, W t (e s) = ∑ u, (Fintype.card (T.V t s u) : ℂ) • e u) :
    ∃ f : OrthonormalBasis M ℂ G, ∀ x t, W t (f x) = hopfChar B x t • f x := by
  have hpos : 0 < ∑ a, T.qdim a * T.qdim a :=
    Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a)) ⟨T.one, Finset.mem_univ _⟩
  set r : ℝ := Real.sqrt (∑ a, T.qdim a * T.qdim a) with hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
  have hrr : (r : ℂ) * r = ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hr, Real.mul_self_sqrt hpos.le]
  let v : M → G := fun x => ∑ a, ((r : ℂ)⁻¹ * star (T.qdim x * hopfChar B x a : ℂ)) • e a
  have hv : Orthonormal ℂ v := by
    refine orthonormal_iff_ite.2 fun x y => ?_
    rw [e.orthonormal.inner_sum]
    have h := sum_hopfChar_mul_star B hB x y
    calc _ = (r : ℂ)⁻¹ * (r : ℂ)⁻¹ *
          ∑ a, (T.qdim x * hopfChar B x a) * star (T.qdim y * hopfChar B y a : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, ← Complex.star_def, star_star, star_inv₀, Complex.star_def,
            Complex.conj_ofReal]
          ring
      _ = _ := by
          rw [h, ← hrr]
          split_ifs
          · field_simp
          · exact mul_zero _
  have : Nonempty M := ⟨T.one⟩
  refine ⟨(basisOfOrthonormalOfCardEqFinrank hv
    (Module.finrank_eq_card_basis e.toBasis).symm).toOrthonormalBasis (by simpa using hv),
    fun x t => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  simp only [v, map_sum, map_smul, hW, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg star (hopfChar_mul B x (T.dual t) u)
  rw [star_mul', star_hopfChar, T.dual_dual, star_sum] at h
  rw [star_mul', mul_left_comm, mul_left_comm (hopfChar B x t), h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul', star_mul', star_natCast, T.card_V_dual_left t a u]
  ring

/-- The value of a linked loop is a ratio of entries of the S-matrix. -/
theorem hopfChar_eq_div (x t : M) :
    hopfChar B x t = normalizedSMatrix B x t / normalizedSMatrix B x T.one := by
  have h0 : ∀ y, (T.qdim y : ℂ) ≠ 0 := fun y => Complex.ofReal_ne_zero.2 (T.qdim_pos y).ne'
  have hr : ((Real.sqrt (∑ a, T.qdim a * T.qdim a) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Finset.sum_pos
      (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a)) ⟨T.one, Finset.mem_univ _⟩)).ne'
  have hS : ∀ y, normalizedSMatrix B x y =
      ((Real.sqrt (∑ a, T.qdim a * T.qdim a) : ℝ) : ℂ)⁻¹ * (T.qdim x * hopfChar B x y) := by
    intro y
    rw [hopfChar, mul_inv_cancel_left₀ (h0 x), normalizedSMatrix]
    simp only [monodromyPhase, mul_div_assoc]
  rw [hS, hS, hopfChar_one_right, mul_one, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero (inv_ne_zero hr) (h0 x))]

variable {D : Type u} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} [Fintype P]

/-- **Closed strings permute the ground states as anyons fuse.** On a boundary torus the strings
along a closed curve that does not separate it act on an orthonormal basis of the ground space by
the fusion multiplicities. -/
theorem SurfaceString.exists_orthonormalBasis_fusion (hB : B.IsNondegenerate)
    {L : PlaquetteCurves Γ P} (hL : IsBoundedCellulation L 1) (C : SurfaceString L)
    (hC : C.IsNonseparating) :
    ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ s t,
      C.op T B b s (e t) = ∑ u, (Fintype.card (T.V s t u) : ℂ) • (e u).1 := by
  obtain ⟨e, he⟩ := C.exists_orthonormalBasis_op T B b hB hL hC
  refine ⟨e, fun s t => ?_⟩
  have h := congrArg (fun f => f (e T.one).1) (C.op_mul_op T B b hC.1 s t)
  simpa only [mul_apply_eq_comp, _root_.sum_apply, smul_apply, he] using h

/-- **Flux measurement.** On a boundary torus the strings along a closed curve that does not
separate it have an orthonormal basis of common eigenvectors among the ground states. Their
eigenvalues are the ratios `S_xt / S_x1` of entries of the S-matrix, which tell the ground states
apart. -/
theorem SurfaceString.exists_orthonormalBasis_flux (hB : B.IsNondegenerate)
    {L : PlaquetteCurves Γ P} (hL : IsBoundedCellulation L 1) (C : SurfaceString L)
    (hC : C.IsNonseparating) :
    ∃ f : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ t x, C.op T B b t (f x) =
      (normalizedSMatrix B x t / normalizedSMatrix B x T.one) • (f x).1 := by
  obtain ⟨e, he⟩ := C.exists_orthonormalBasis_fusion B b hB hL hC
  let W : M → L.groundSpace T B b →ₗ[ℂ] L.groundSpace T B b := fun t =>
    e.toBasis.constr ℂ fun s => ∑ u, (Fintype.card (T.V t s u) : ℂ) • e u
  have hW : ∀ t s, W t (e s) = ∑ u, (Fintype.card (T.V t s u) : ℂ) • e u := fun t s => by
    rw [← e.coe_toBasis]
    exact e.toBasis.constr_basis ℂ _ s
  have hCW : ∀ t, (C.op T B b t).toLinearMap ∘ₗ (L.groundSpace T B b).subtype =
      (L.groundSpace T B b).subtype ∘ₗ W t := fun t =>
    e.toBasis.ext fun s => by simpa [hW] using he t s
  obtain ⟨f, hf⟩ := exists_orthonormalBasis_hopfChar B hB e hW
  refine ⟨f, fun t x => ?_⟩
  have h := LinearMap.congr_fun (hCW t) (f x)
  simp only [LinearMap.comp_apply, hf, map_smul] at h
  rw [← hopfChar_eq_div]
  exact h

end FurtherNotions.WalkerWang
