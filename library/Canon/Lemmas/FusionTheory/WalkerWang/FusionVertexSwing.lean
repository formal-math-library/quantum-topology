/-
The swings of a string over the legs of a fusion vertex of the Walker–Wang model.
-/
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVertex

/-!
# Swings at a mirrored vertex

A swing of the string `s` over or under a leg that leaves the vertex is, in the junctions bent by
`junctionLeft` and `junctionRight`, the transpose of a swing of the dual string `s'` that turns
back round a leg coming in, and conversely: the twist `θ_s` of the turning back is the
discrepancy between the exchanges of a string and of its bent copy. The swing keeps its sheet.
A swing coming in that does not turn back differs from one that does by the twist, a phase.

The proof combines two hexagon equations with a vacuum channel: they express the clockwise
exchange of `x` with `s'` followed by a bend in two ways.

## Main results

* `FusionTheory.transpose_R_mul_junctionRight`, `FusionTheory.map_star_R_mul_junctionRight`: a
  leg going out, under and over.
* `FusionTheory.map_star_R_mul_junctionLeft`, `FusionTheory.transpose_R_mul_junctionLeft`: a leg
  coming in, under and over.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) {s s' : M}

namespace Braiding

/-- The two hexagon equations of a strand passing a pair: bending and exchanging commute up to
the exchange of the pair. -/
theorem bendRight_mul_map_star_R (p : T.V s s' T.one) (q : T.V s' s T.one) (x u : M) :
    T.bendRight p x u * (B.R u s' x).map star =
      star (B.R s s' T.one p q) • (B.R x s u * (T.bendLeft q x u).map star) := by
  classical
  have := T.subsingleton_V_one s' s
  let Y : (Σ r, T.V s' r x × T.V x s r) → ℂ := fun t =>
    ∑ l, B.R x s t.1 t.2.2 l * star (T.bendLeft q x t.1 l t.2.1)
  let Z : (Σ r, T.V s' r x × T.V x s r) → ℂ := fun t =>
    ∑ g', T.bendRight p x t.1 t.2.2 g' * star (B.R t.1 s' x g' t.2.1)
  let Φ : ∀ P, Matrix (T.V s' x P) (T.V P s x) ℂ := fun P =>
    of fun i j => ∑ t, T.F s' x s x ⟨P, i, j⟩ t * Y t
  have hY : ∀ P, B.R x s' P * Φ P = T.bendRight q x P := by
    intro P
    ext i j
    let W : (Σ Q, T.V s' Q x × T.V s x Q) → ℂ := fun t =>
      star (T.F s' s x x ⟨T.one, q, T.unitR x⟩ t)
    have hex := fun t : (Σ Q, T.V s' Q x × T.V s x Q) =>
      B.hexagon x s' s x P t.1 i j t.2.1 t.2.2
    calc (B.R x s' P * Φ P) i j
        = ∑ t : (Σ Q, T.V s' Q x × T.V s x Q), W t * ∑ i' : T.V s' x P, ∑ m : T.V x s t.1,
            B.R x s' P i i' * T.F s' x s x ⟨P, i', j⟩ ⟨t.1, t.2.1, m⟩ *
              B.R x s t.1 m t.2.2 := by
          simp only [Matrix.mul_apply, Φ, Y, of_apply, Finset.mul_sum, Fintype.sum_sigma,
            Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Eq.trans ?_ Finset.sum_comm
          refine Finset.sum_congr rfl fun i' _ => ?_
          simp only [W, bendLeft, of_apply]
          refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_).trans
            (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun (m : T.V x s Q) (l : T.V s x Q) =>
                star (T.F s' s x x ⟨T.one, q, T.unitR x⟩ ⟨Q, k, l⟩) *
                  (B.R x s' P i i' * T.F s' x s x ⟨P, i', j⟩ ⟨Q, k, m⟩ * B.R x s Q m l)))
          ring
      _ = ∑ t, W t * ∑ r, ∑ g : T.V x r x, ∑ h : T.V s' s r, ∑ g' : T.V r x x,
            T.F x s' s x ⟨P, i, j⟩ ⟨r, g, h⟩ * B.R x r x g g' *
              T.F s' s x x ⟨r, h, g'⟩ t := by
          exact Finset.sum_congr rfl fun t _ => congrArg _ (hex t)
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [Finset.sum_comm (γ := (Σ Q, T.V s' Q x × T.V s x Q))]
          simp only [W, mul_comm (star _), mul_assoc, ← Finset.mul_sum, T.F_mul_star]
          rw [Fintype.sum_eq_single T.one]
          · rw [Fintype.sum_eq_single (T.unitL x) fun g hg => absurd (T.unitL_unique x g) hg,
              Fintype.sum_subsingleton _ q,
              Fintype.sum_eq_single (T.unitR x) fun g hg => absurd (T.unitR_unique x g) hg,
              B.R_vacuum_right, if_pos rfl, one_mul, mul_one]
            rfl
          · intro r hr
            refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
            rw [Finset.sum_eq_zero fun g' _ => ?_, mul_zero]
            rw [if_neg (fun he => hr (congrArg Sigma.fst he)), mul_zero]
  have hΦ : ∀ P, Φ P = (B.R x s' P)ᴴ * T.bendRight q x P := fun P => by
    rw [← hY, ← Matrix.mul_assoc, B.conjTranspose_mul_R, Matrix.one_mul]
  have hZ : ∀ l : (Σ P, T.V s' x P × T.V P s x),
      ∑ t, T.F s' x s x l t * Z t = star (B.R s s' T.one p q) * ∑ t, T.F s' x s x l t * Y t := by
    rintro ⟨P, i, j⟩
    have h := B.hexagon_clockwise s' x s x P T.one i j (T.unitL x) p
    rw [show ∑ t, T.F s' x s x ⟨P, i, j⟩ t * Y t = Φ P i j from rfl, hΦ, Matrix.mul_apply,
      Finset.mul_sum]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun i' _ => ?_))
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h' _ => ?_
      simp only [Z, Finset.mul_sum, conjTranspose_apply, bendRight, of_apply]
      exact Finset.sum_congr rfl fun g' _ => by ring
    · rw [Fintype.sum_subsingleton _ q]
      simp only [conjTranspose_apply, bendRight, of_apply]
      ring
  ext h g
  have key := congrArg (fun f : (Σ P, T.V s' x P × T.V P s x) → ℂ =>
    ∑ l, star (T.F s' x s x l ⟨u, g, h⟩) * f l) (funext hZ)
  simp only [Finset.mul_sum] at key
  rw [Finset.sum_comm, Finset.sum_comm (γ := (Σ P, T.V s' x P × T.V P s x))] at key
  simp only [mul_left_comm (star (T.F _ _ _ _ _ _)) (star (B.R _ _ _ _ _)), ← mul_assoc (star
    (T.F _ _ _ _ _ _)), ← Finset.mul_sum, ← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
  simpa only [Z, Y, Matrix.mul_apply, map_apply, Matrix.smul_apply, smul_eq_mul] using key

end Braiding

variable (q : T.V s' s T.one)

include q in
/-- The two labels of a pair have the same topological spin. -/
theorem topologicalSpin_eq_of_V_one : T.topologicalSpin B s' = T.topologicalSpin B s := by
  obtain rfl := eq_dual_of_V_one_left T q
  exact B.topologicalSpin_dual s

/-- A leg going out, the string under it: the swing is the transposed swing of the dual string
that turns back round a leg coming in, under it. -/
theorem transpose_R_mul_junctionRight (x u : M) :
    (B.R x s u)ᵀ * T.junctionRight q x u =
      star (T.topologicalSpin B s) • (T.junctionLeft q x u * (B.R u s' x)ᴴ) := by
  obtain rfl := eq_dual_of_V_one_left T q
  set p := T.cup s
  set ρ := B.R s (T.dual s) T.one p q
  set us := T.F s (T.dual s) s s ⟨T.one, p, T.unitR s⟩ ⟨T.one, T.unitL s, q⟩
  have hρ : T.topologicalSpin B s * ρ = (T.qdim s : ℂ) * us := B.topologicalSpin_mul_R p q
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp (by rw [B.norm_R_one]; exact one_ne_zero)
  have hus : us ≠ 0 := T.zigzag_ne_zero p q
  have hs := T.qdim_pos s
  have hx := T.qdim_pos x
  have hu := T.qdim_pos u
  have hRR : (B.R x s u)ᵀ * (B.R x s u).map star = 1 := by
    have h := congrArg transpose (B.conjTranspose_mul_R x s u)
    rwa [transpose_mul, transpose_one] at h
  have hconj : (T.bendRight p x u).map star * B.R u (T.dual s) x =
      ρ • ((B.R x s u).map star * T.bendLeft q x u) := by
    ext i j
    have h := congrArg star (congrFun (congrFun (B.bendRight_mul_map_star_R p q x u) i) j)
    simpa [Matrix.mul_apply] using h
  have h1 : (B.R x s u)ᵀ * (T.bendRight p x u).map star =
      ρ • (T.bendLeft q x u * (B.R u (T.dual s) x)ᴴ) := by
    calc (B.R x s u)ᵀ * (T.bendRight p x u).map star
        = (B.R x s u)ᵀ * ((T.bendRight p x u).map star * B.R u (T.dual s) x) *
            (B.R u (T.dual s) x)ᴴ := by
          simp only [Matrix.mul_assoc, B.R_mul_conjTranspose, Matrix.mul_one]
      _ = _ := by
          rw [hconj, Matrix.mul_smul, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.smul_mul]
  have h2 : ((T.qdim x / (T.qdim u * T.qdim s) : ℝ) : ℂ) • (T.bendRight p x u).map star =
      us • (T.bendRight q u x)ᴴ := by
    have h := congrArg (· * (T.bendRight q u x)ᴴ) (T.map_star_bendRight_mul (a := x) (c := u) p q)
    simp only [Matrix.mul_assoc, T.bendRight_mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at h
    rwa [qdim_dual] at h
  have h3 : T.topologicalSpin B s • ((B.R x s u)ᵀ * (T.bendRight q u x)ᴴ) =
      ((T.qdim x / T.qdim u : ℝ) : ℂ) • (T.bendLeft q x u * (B.R u (T.dual s) x)ᴴ) := by
    have h := congrArg ((B.R x s u)ᵀ * ·) h2
    simp only [Matrix.mul_smul, h1, smul_smul] at h
    refine smul_right_injective _ hus ?_
    change us • _ = us • _
    rw [smul_comm, ← h, smul_smul, smul_smul]
    congr 1
    rw [mul_left_comm, hρ]
    push_cast
    rw [div_mul_eq_mul_div, mul_comm (T.qdim s : ℂ) us, ← mul_assoc,
      mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  have hθ := B.star_topologicalSpin_mul s
  rw [junctionRight, junctionLeft, Matrix.mul_smul, Matrix.smul_mul, smul_comm (star _),
    ← one_smul ℂ ((B.R x s u)ᵀ * _), ← hθ, mul_smul, h3, smul_comm (star _), smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [eq_comm, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- A leg going out, the string over it. -/
theorem map_star_R_mul_junctionRight (x u : M) :
    (B.R s x u).map star * T.junctionRight q x u =
      T.topologicalSpin B s • (T.junctionLeft q x u * B.R s' u x) := by
  obtain ⟨B', hR, hθ⟩ := B.exists_reversed
  have h := transpose_R_mul_junctionRight B' q x u
  rw [hθ, star_star, hR, hR, conjTranspose_conjTranspose] at h
  exact h

/-- A leg coming in, the string under it, turning back: the transposed swing of the dual string
under a leg going out. -/
theorem map_star_R_mul_junctionLeft (x u : M) :
    star (T.topologicalSpin B s) • ((B.R x s u).map star * T.junctionLeft q x u) =
      T.junctionRight q x u * B.R u s' x := by
  have h := congrArg (fun X => (B.R x s u).map star * X * B.R u s' x)
    (transpose_R_mul_junctionRight B q x u)
  have h1 : (B.R x s u).map star * (B.R x s u)ᵀ = 1 := by
    have h := congrArg (fun X => X.map star) (B.R_mul_conjTranspose x s u)
    ext i j
    have h' := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h'
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul] at h
  simp only [Matrix.mul_assoc, B.conjTranspose_mul_R, Matrix.mul_one] at h
  exact h.symm

/-- A leg coming in, the string over it, turning back. -/
theorem transpose_R_mul_junctionLeft (x u : M) :
    T.topologicalSpin B s • ((B.R s x u)ᵀ * T.junctionLeft q x u) =
      T.junctionRight q x u * (B.R s' u x)ᴴ := by
  obtain ⟨B', hR, hθ⟩ := B.exists_reversed
  have h := map_star_R_mul_junctionLeft B' q x u
  rw [hθ, star_star, hR, hR] at h
  rwa [show ((B.R s x u)ᴴ).map star = (B.R s x u)ᵀ by ext; simp] at h

end FusionTheory
