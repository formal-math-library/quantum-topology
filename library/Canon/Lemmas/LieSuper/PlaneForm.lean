import Canon.Lemmas.LieSuper.GThree
import Canon.LieSuper.Metrized

/-!
# Invariant forms on `F(4)` and `G(3)`

A Lie superalgebra `G ⊕ M` made from a Lie algebra `G`, a module `M` and a pairing
`P : M × M → G` (`LieSuperalgebraB.ofPairing`) carries the even form `κ ⊕ ω` for a symmetric
invariant form `κ` on `G` and an antisymmetric form `ω` on `M`; this form is supersymmetric, and
it is invariant as soon as `κ(a, P(m, n)) = ω(a m, n)`.

For `sl(2) ⊕ K ⊕ (k² ⊗ V)` (`LieSuperalgebraB.planeExtension`) the form is made of the trace form
of `sl(2)`, a symmetric invariant form `κ` on `K` and the product of the symplectic form of the
plane with the form `B` of `V`; the condition is `β κ(X, Φ(s, t)) = -2 α c B(X s, t)`.

* `LieSuperalgebraB.planeExtension_isMetrized`: the resulting metrized Lie superalgebra.
* `LieSuperalgebraB.gThree_isMetrized`, `LieSuperalgebraB.fFour_isMetrized`: the exceptional Lie
  superalgebras `G(3)` and `F(4)` are metrized, by the forms
  `3 tr(A A') - 2 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)` and
  `4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`.
-/

namespace LieSuperalgebraB

open Matrix LieAlgebra.SpecialLinear LieAlgebra.Orthogonal

/-! ### Forms on a Lie superalgebra made from a pairing -/

section OfPairingForm

variable {R : Type*} [CommRing R] {G M : Type*} [LieRing G] [LieAlgebra R G] [AddCommGroup M]
  [Module R M] {act : G →ₗ[R] M →ₗ[R] M} {P : M →ₗ[R] M →ₗ[R] G}
  (hact : ∀ a b m, act ⁅a, b⁆ m = act a (act b m) - act b (act a m))
  (hsymm : ∀ m n, P m n = P n m)
  (hequi : ∀ a m n, ⁅a, P m n⁆ = P (act a m) n + P m (act a n))
  (hcub : ∀ l m n, act (P m n) l + act (P n l) m + act (P l m) n = 0)
  (κ : LinearMap.BilinForm R G) (ω : LinearMap.BilinForm R M)

/-- The bilinear form on `G × M` that is `κ` on `G` and `ω` on `M`, with `G` and `M`
orthogonal. -/
def pairingForm : LinearMap.BilinForm R (G × M) :=
  κ.compl₁₂ (LinearMap.fst R G M) (LinearMap.fst R G M) +
    ω.compl₁₂ (LinearMap.snd R G M) (LinearMap.snd R G M)

/-- The formula for `pairingForm`. -/
theorem pairingForm_apply (x y : G × M) : pairingForm κ ω x y = κ x.1 y.1 + ω x.2 y.2 :=
  rfl

/-- The form `κ ⊕ ω` is even. -/
theorem ofPairing_isEvenForm :
    (ofPairing act P hact hsymm hequi hcub).IsEvenForm (pairingForm κ ω) := by
  intro x hx y hy
  have h1 : x.2 = 0 := (mem_ofPairing_part_zero hact hsymm hequi hcub).1 hx
  have h2 : y.1 = 0 := (mem_ofPairing_part_one hact hsymm hequi hcub).1 hy
  simp [pairingForm_apply, h1, h2]

/-- The form `κ ⊕ ω` is supersymmetric when `κ` is symmetric and `ω` is antisymmetric. -/
theorem ofPairing_isSupersymmetricForm (hκ : ∀ a b, κ a b = κ b a)
    (hω : ∀ m n, ω m n = -ω n m) :
    (ofPairing act P hact hsymm hequi hcub).IsSupersymmetricForm (pairingForm κ ω) := by
  intro i j x y hx hy
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · have h1 : x.2 = 0 := (mem_ofPairing_part_zero hact hsymm hequi hcub).1 hx
    have h2 : y.2 = 0 := (mem_ofPairing_part_zero hact hsymm hequi hcub).1 hy
    simp [pairingForm_apply, h1, h2, hκ x.1 y.1]
  · have h1 : x.2 = 0 := (mem_ofPairing_part_zero hact hsymm hequi hcub).1 hx
    have h2 : y.1 = 0 := (mem_ofPairing_part_one hact hsymm hequi hcub).1 hy
    simp [pairingForm_apply, h1, h2]
  · have h1 : x.1 = 0 := (mem_ofPairing_part_one hact hsymm hequi hcub).1 hx
    have h2 : y.2 = 0 := (mem_ofPairing_part_zero hact hsymm hequi hcub).1 hy
    simp [pairingForm_apply, h1, h2]
  · have h1 : x.1 = 0 := (mem_ofPairing_part_one hact hsymm hequi hcub).1 hx
    have h2 : y.1 = 0 := (mem_ofPairing_part_one hact hsymm hequi hcub).1 hy
    simp [pairingForm_apply, h1, h2, ZMod.val_one, hω x.2 y.2]

/-- The form `κ ⊕ ω` is invariant when `κ` is symmetric and invariant, `ω` is antisymmetric and
`κ(a, P(m, n)) = ω(a m, n)`. -/
theorem ofPairing_isInvariantForm (hκ : ∀ a b, κ a b = κ b a)
    (hκi : ∀ a b c, κ ⁅a, b⁆ c = κ a ⁅b, c⁆) (hω : ∀ m n, ω m n = -ω n m)
    (hadj : ∀ a m n, κ a (P m n) = ω (act a m) n) :
    (ofPairing act P hact hsymm hequi hcub).IsInvariantForm (pairingForm κ ω) := by
  rintro ⟨a, l⟩ ⟨b, m⟩ ⟨c, n⟩
  have h1 : κ (P l m) c = -ω l (act c m) := by rw [hκ, hsymm l m, hadj, hω]
  have h2 : ω (act b l) n = -ω l (act b n) := by rw [← hadj, hsymm l n, hadj, hω]
  simp only [ofPairing_bracket, pairingForm_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply]
  rw [hκi, hadj a m n, h1, h2]
  ring

/-- The form `κ ⊕ ω` is non-degenerate when `κ` and `ω` are. -/
theorem pairingForm_nondegenerate (hκ : κ.Nondegenerate) (hω : ω.Nondegenerate) :
    (pairingForm κ ω).Nondegenerate := by
  constructor
  · intro x hx
    refine Prod.ext (hκ.1 x.1 fun b => ?_) (hω.1 x.2 fun n => ?_)
    · simpa [pairingForm_apply] using hx (b, 0)
    · simpa [pairingForm_apply] using hx (0, n)
  · intro y hy
    refine Prod.ext (hκ.2 y.1 fun a => ?_) (hω.2 y.2 fun m => ?_)
    · simpa [pairingForm_apply] using hy (a, 0)
    · simpa [pairingForm_apply] using hy (0, m)

end OfPairingForm

/-! ### Forms on `sl(2) ⊕ K ⊕ (k² ⊗ V)` -/

section PlaneForm

variable {F : Type*} [Field F] {K V : Type*} [LieRing K] [LieAlgebra F K] [AddCommGroup V]
  [Module F V]

/-- The form `α tr(A A') + β κ(X, X')` on `sl(2) × K`. -/
def planeEvenForm (α β : F) (κ : LinearMap.BilinForm F K) :
    LinearMap.BilinForm F (sl (Fin 2) F × K) :=
  LinearMap.mk₂ F
    (fun a b =>
      α * Matrix.trace ((a.1 : Matrix (Fin 2) (Fin 2) F) * (b.1 : Matrix (Fin 2) (Fin 2) F)) +
        β * κ a.2 b.2)
    (fun a a' b => by
      simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, Matrix.add_mul,
        Matrix.trace_add, map_add, LinearMap.add_apply]
      ring)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Matrix.smul_mul,
        Matrix.trace_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun a b b' => by
      simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, Matrix.mul_add,
        Matrix.trace_add, map_add]
      ring)
    (fun r a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Matrix.mul_smul,
        Matrix.trace_smul, map_smul, smul_eq_mul]
      ring)

/-- The formula for `planeEvenForm`. -/
theorem planeEvenForm_apply (α β : F) (κ : LinearMap.BilinForm F K) (a b : sl (Fin 2) F × K) :
    planeEvenForm α β κ a b =
      α * Matrix.trace ((a.1 : Matrix (Fin 2) (Fin 2) F) * (b.1 : Matrix (Fin 2) (Fin 2) F)) +
        β * κ a.2 b.2 :=
  rfl

/-- The form `δ (B(s₁, t₂) - B(s₂, t₁))` on `k² ⊗ V`, written as `V × V`. -/
def planeOddForm (δ : F) (B : LinearMap.BilinForm F V) : LinearMap.BilinForm F (V × V) :=
  LinearMap.mk₂ F (fun T T' => δ * (B T.1 T'.2 - B T.2 T'.1))
    (fun T₁ T₂ T' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun r T T' => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun T T₁ T₂ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun r T T' => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

/-- The formula for `planeOddForm`. -/
theorem planeOddForm_apply (δ : F) (B : LinearMap.BilinForm F V) (T T' : V × V) :
    planeOddForm δ B T T' = δ * (B T.1 T'.2 - B T.2 T'.1) :=
  rfl

variable {ρ : K →ₗ[F] V →ₗ[F] V} {B : V →ₗ[F] V →ₗ[F] F} {Φ : V →ₗ[F] V →ₗ[F] K} {c : F}
  (hρ : ∀ X Y v, ρ ⁅X, Y⁆ v = ρ X (ρ Y v) - ρ Y (ρ X v))
  (hBs : ∀ s t, B s t = B t s) (hBρ : ∀ X s t, B (ρ X s) t + B s (ρ X t) = 0)
  (hΦa : ∀ s t, Φ s t = -Φ t s)
  (hΦρ : ∀ X s t, ⁅X, Φ s t⁆ = Φ (ρ X s) t + Φ s (ρ X t))
  (hF : ∀ s t u, ρ (Φ t u) s + ρ (Φ s u) t = c • (B t u • s + B s u • t - (2 * B s t) • u))

/-- The Lie superalgebra `sl(2) ⊕ K ⊕ (k² ⊗ V)` is metrized by the form
`α tr(A A') + β κ(X, X') - 2 α c (B(s₁, t₂) - B(s₂, t₁))` when `κ` is a symmetric invariant form
on `K` with `β κ(X, Φ(s, t)) = -2 α c B(X s, t)`, the form `B` is non-degenerate, `K` acts
faithfully and `2`, `α`, `c` are invertible. -/
theorem planeExtension_isMetrized (h2 : (2 : F) ≠ 0) {α β : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (κ : LinearMap.BilinForm F K) (hκs : ∀ X Y, κ X Y = κ Y X)
    (hκi : ∀ X Y Z, κ ⁅X, Y⁆ Z = κ X ⁅Y, Z⁆)
    (hadj : ∀ X s t, β * κ X (Φ s t) = -2 * α * c * B (ρ X s) t)
    (hB : ∀ s, (∀ t, B s t = 0) → s = 0) (hρf : ∀ X, (∀ v, ρ X v = 0) → X = 0) :
    (planeExtension hρ hBs hBρ hΦa hΦρ hF).IsMetrized
      (pairingForm (planeEvenForm α β κ) (planeOddForm (-2 * α * c) B)) := by
  have hδ : -2 * α * c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h2) hα) hc
  have hsym : ∀ a b : sl (Fin 2) F × K, planeEvenForm α β κ a b = planeEvenForm α β κ b a :=
    fun a b => by rw [planeEvenForm_apply, planeEvenForm_apply, Matrix.trace_mul_comm, hκs]
  have hanti : ∀ T T' : V × V,
      planeOddForm (-2 * α * c) B T T' = -planeOddForm (-2 * α * c) B T' T := fun T T' => by
    rw [planeOddForm_apply, planeOddForm_apply, hBs T'.1 T.2, hBs T'.2 T.1]
    ring
  have hinv : ∀ a b d : sl (Fin 2) F × K,
      planeEvenForm α β κ ⁅a, b⁆ d = planeEvenForm α β κ a ⁅b, d⁆ := fun a b d => by
    simp only [planeEvenForm_apply, LieAlgebra.Prod.bracket_apply, sl_bracket, hκi, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (b.1 : Matrix (Fin 2) (Fin 2) F)
      ((a.1 : Matrix (Fin 2) (Fin 2) F) * (d.1 : Matrix (Fin 2) (Fin 2) F)), Matrix.mul_assoc]
  have hadj' : ∀ (a : sl (Fin 2) F × K) (T T' : V × V),
      planeEvenForm α β κ a (planePair B Φ c T T') =
        planeOddForm (-2 * α * c) B (planeAct ρ a T) T' := fun a T T' => by
    have h1 := hadj a.2 T.1 T'.2
    have h2' := hadj a.2 T.2 T'.1
    have htr := sl_two_apply_one_one a.1
    simp only [planeEvenForm_apply, planeOddForm_apply, planePair_apply, planeAct_apply,
      planeMoment_apply, SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, htr]
    linear_combination h1 - h2'
  have hκl : ∀ a : sl (Fin 2) F × K, (∀ b, planeEvenForm α β κ a b = 0) → a = 0 := by
    intro a ha
    refine Prod.ext (Subtype.ext ?_) (hρf a.2 fun v => hB _ fun t => ?_)
    · have e1 := ha (⟨Matrix.single 0 1 1,
        LinearMap.mem_ker.2 (by simp)⟩, 0)
      have e2 := ha (⟨Matrix.single 1 0 1,
        LinearMap.mem_ker.2 (by simp)⟩, 0)
      have e3 := ha (⟨Matrix.single 0 0 1 - Matrix.single 1 1 1,
        LinearMap.mem_ker.2 (by simp)⟩, 0)
      have htr := sl_two_apply_one_one a.1
      simp only [planeEvenForm_apply, map_zero, mul_zero, add_zero, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.sub_apply] at e1 e2 e3
      simp at e1 e2 e3
      have h10 : (a.1 : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
        rcases e1 with h | h
        · exact absurd h hα
        · exact h
      have h01 : (a.1 : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
        rcases e2 with h | h
        · exact absurd h hα
        · exact h
      have h00 : (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
        rcases e3 with h | h
        · exact absurd h hα
        · rw [htr] at h
          have h' : (2 : F) * (a.1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by linear_combination h
          exact (mul_eq_zero.1 h').resolve_left h2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, htr]
    · have e := ha (0, Φ v t)
      simp only [planeEvenForm_apply, ZeroMemClass.coe_zero, Matrix.trace_zero, mul_zero,
        zero_add] at e
      rw [hadj] at e
      exact (mul_eq_zero.1 e).resolve_left hδ
  have hωl : ∀ T : V × V, (∀ T', planeOddForm (-2 * α * c) B T T' = 0) → T = 0 := by
    intro T hT
    refine Prod.ext (hB _ fun t => ?_) (hB _ fun t => ?_)
    · have e := hT (0, t)
      simp only [planeOddForm_apply, map_zero, sub_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hδ
    · have e := hT (t, 0)
      simp only [planeOddForm_apply, map_zero, zero_sub, mul_neg, neg_eq_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hδ
  refine ⟨pairingForm_nondegenerate _ _ ⟨hκl, fun b hb => hκl b fun a => ?_⟩
      ⟨hωl, fun T' hT' => hωl T' fun T => ?_⟩,
    ofPairing_isEvenForm _ _ _ _ _ _,
    ofPairing_isSupersymmetricForm _ _ _ _ _ _ hsym hanti,
    ofPairing_isInvariantForm _ _ _ _ _ _ hsym hinv hanti hadj'⟩
  · rw [hsym]
    exact hb a
  · rw [hanti, hT' T, neg_zero]

end PlaneForm

/-! ### The trace form of a Lie algebra of matrices -/

section TraceForm

attribute [local instance] LieRing.ofAssociativeRing

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace form `(X, Y) ↦ tr (X Y)` on a Lie algebra of matrices. -/
def traceFormOn (K : LieSubalgebra F (Matrix n n F)) : LinearMap.BilinForm F K :=
  LinearMap.mk₂ F (fun X Y => Matrix.trace ((X : Matrix n n F) * (Y : Matrix n n F)))
    (fun X X' Y => by simp [Matrix.add_mul])
    (fun r X Y => by simp)
    (fun X Y Y' => by simp [Matrix.mul_add])
    (fun r X Y => by simp)

/-- The formula for `traceFormOn`. -/
theorem traceFormOn_apply (K : LieSubalgebra F (Matrix n n F)) (X Y : K) :
    traceFormOn K X Y = Matrix.trace ((X : Matrix n n F) * (Y : Matrix n n F)) :=
  rfl

/-- The trace form is symmetric. -/
theorem traceFormOn_comm (K : LieSubalgebra F (Matrix n n F)) (X Y : K) :
    traceFormOn K X Y = traceFormOn K Y X := by
  rw [traceFormOn_apply, traceFormOn_apply, Matrix.trace_mul_comm]

/-- The trace form is invariant. -/
theorem traceFormOn_lie (K : LieSubalgebra F (Matrix n n F)) (X Y Z : K) :
    traceFormOn K ⁅X, Y⁆ Z = traceFormOn K X ⁅Y, Z⁆ := by
  simp only [traceFormOn_apply, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Y : Matrix n n F) ((X : Matrix n n F) * (Z : Matrix n n F)),
    Matrix.mul_assoc]

end TraceForm

/-! ### The invariant form of `G(3)` -/

section GThreeForm

variable {F : Type*} [Field F]

/-- For a derivation `X` of the cross product, `tr (X D(e_r, e_s)) = -12 X_{s r}`. -/
theorem trace_mul_octDMat [CharZero F] {X : Matrix (Fin 7) (Fin 7) F}
    (hX : X ∈ gTwoSubmodule F) (r s : Fin 7) :
    Matrix.trace (X * octDMat F r s) = -12 * X s r := by
  have h := congrFun (congrFun (sum_smul_octDMat_of_mem hX) s) r
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [neg_mul, ← h, Finset.sum_comm, ← Finset.sum_neg_distrib, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [octDMat_apply, octDMat_apply, octD_exchange, octD_swap, Int.cast_neg, mul_neg]

/-- For a derivation `X` of the cross product, `tr (X D(s, t)) = -12 ⟨X s, t⟩`. -/
theorem trace_mul_octDerivation [CharZero F] {X : Matrix (Fin 7) (Fin 7) F}
    (hX : X ∈ gTwoSubmodule F) (s t : Fin 7 → F) :
    Matrix.trace (X * octDerivation s t) = -12 * ((X *ᵥ s) ⬝ᵥ t) := by
  rw [octDerivation_eq_sum]
  simp only [Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, trace_mul_octDMat hX,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

/-- The Lie superalgebra `G(3)` is metrized, in characteristic zero, by the form
`3 tr(A A') - 2 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`. -/
theorem gThree_isMetrized [CharZero F] :
    (gThree F).IsMetrized (pairingForm (planeEvenForm 3 (-2) (traceFormOn (gTwo F)))
      (planeOddForm 24 (dotProductBilin F F))) := by
  have e : (24 : F) = -2 * 3 * -4 := by norm_num
  rw [e]
  refine planeExtension_isMetrized _ _ _ _ _ _ two_ne_zero (by norm_num) (by norm_num)
    (traceFormOn (gTwo F)) (traceFormOn_comm _) (traceFormOn_lie _) (fun X s t => ?_)
    (fun v hv => ?_) gTwoAct_faithful
  · rw [traceFormOn_apply]
    change (-2 : F) * Matrix.trace ((X : Matrix (Fin 7) (Fin 7) F) * octDerivation s t) = _
    rw [trace_mul_octDerivation (coe_mem_gTwoSubmodule X), gTwoAct_apply,
      dotProductBilin_apply_apply]
    ring
  · funext i
    have h := hv (Pi.single i 1)
    simpa using h

end GThreeForm

/-! ### The invariant form of `F(4)` -/

section FFourForm

variable {F : Type*} [Field F]

/-- For skew-symmetric `X`, `Σ X_ij (γ_i γ_j - γ_j γ_i) = 2 Σ X_ij γ_i γ_j`. -/
theorem sum_smul_octComm (X : so (Fin 7) F) :
    ∑ i, ∑ j, (X : Matrix (Fin 7) (Fin 7) F) i j • octComm F j i =
      (2 : F) • cliffordSum F (X : Matrix (Fin 7) (Fin 7) F) := by
  have hX' : ∀ a b, (X : Matrix (Fin 7) (Fin 7) F) a b = -(X : Matrix (Fin 7) (Fin 7) F) b a :=
    fun a b => by
      have h := congrFun (congrFun (coe_transpose_so X) b) a
      simpa using h
  simp only [octComm, smul_sub, Finset.sum_sub_distrib, cliffordSum_apply, two_smul]
  rw [sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hX' j i, neg_smul, neg_neg]

/-- For `X` in `so(7)` and two spinors, `tr (X Φ(s, t)) = -8 ⟨X s, t⟩`. -/
theorem trace_mul_spinPair [CharZero F] (X : so (Fin 7) F) (s t : Fin 8 → F) :
    Matrix.trace ((X : Matrix (Fin 7) (Fin 7) F) * (spinPair F s t : Matrix (Fin 7) (Fin 7) F)) =
      -8 * (spinAct F X s ⬝ᵥ t) := by
  have h : Matrix.trace ((X : Matrix (Fin 7) (Fin 7) F) *
      (spinPair F s t : Matrix (Fin 7) (Fin 7) F)) =
      t ⬝ᵥ ((∑ i, ∑ j, (X : Matrix (Fin 7) (Fin 7) F) i j • octComm F j i) *ᵥ s) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, spinPair_apply,
      Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [h, sum_smul_octComm, spinAct_apply, spinMatrix_apply, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, dotProduct_comm t]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The Lie superalgebra `F(4)` is metrized by the form
`4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`. -/
theorem fFour_isMetrized [CharZero F] :
    (fFour F).IsMetrized (pairingForm (planeEvenForm 4 (-3) (traceFormOn (so (Fin 7) F)))
      (planeOddForm 24 (dotProductBilin F F))) := by
  have e : (24 : F) = -2 * 4 * -3 := by norm_num
  rw [e]
  refine planeExtension_isMetrized _ _ _ _ _ _ two_ne_zero (by norm_num) (by norm_num)
    (traceFormOn (so (Fin 7) F)) (traceFormOn_comm _) (traceFormOn_lie _) (fun X s t => ?_)
    (fun v hv => ?_) spinAct_faithful
  · rw [traceFormOn_apply, trace_mul_spinPair, dotProductBilin_apply_apply]
    ring
  · funext i
    have h := hv (Pi.single i 1)
    simpa using h

end FFourForm

end LieSuperalgebraB
