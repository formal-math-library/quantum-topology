/-
The symplectic form along the families at the reducible classes of genus two.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.LiouvilleCoordinates
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.ReducibleFamily
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RootVelocity
import Canon.Lemmas.FurtherNotions.HitchinOperator.Volume

/-!
# The symplectic form near the reducible classes

The classes for `(2, 2, 0)` near a reducible one that is not central are those of a family with six
real parameters.  The symplectic form along the family is the two-form of the relator.  At the
reducible class that two-form is a multiple of the standard symplectic form of the parameters, so
that the Gram determinant of the symplectic form is bounded below near it.

## Main definitions

* `FurtherNotions.HitchinFormula.quatHom`: a representation as a homomorphism to the quaternions.

## Main results

* `FurtherNotions.HitchinFormula.symplecticForm_family`: the symplectic form along a smooth family.
* `FurtherNotions.HitchinFormula.exists_wordForm_abelianRep`: the two-form at the reducible class.
* `FurtherNotions.HitchinFormula.exists_le_gramDet`: the bound for the Gram determinant.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Metric Quaternion Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A representation in `SU(2)` as a homomorphism from the free group to the quaternions. -/
def quatHom (ρ : Tip.Rep) : FreeGroup (Fin 2 × Fin 2) →* ℍ[ℝ] :=
  Tip.quat.comp (FreeGroup.lift fun x => ρ.1 (some x))

/-- The value of the homomorphism at a generator. -/
@[simp] theorem quatHom_of (ρ : Tip.Rep) (x : Fin 2 × Fin 2) :
    quatHom ρ (FreeGroup.of x) = Tip.quad ρ x := by
  simp [quatHom, Tip.quad]

/-- The value at an inverse is the conjugate quaternion. -/
theorem quatHom_inv (ρ : Tip.Rep) (w : FreeGroup (Fin 2 × Fin 2)) :
    quatHom ρ w⁻¹ = star (quatHom ρ w) := by
  rw [quatHom, MonoidHom.comp_apply, map_inv, Tip.quat_inv]
  rfl

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → Tip.Rep} {p : P}

/-- The values of a smooth family of representations are smooth. -/
theorem contDiffAt_quatHom (h : ContDiffAt ℝ ∞ (fun y => Tip.quad (G y)) p)
    (w : FreeGroup (Fin 2 × Fin 2)) : ContDiffAt ℝ ∞ (fun y => quatHom (G y) w) p := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using contDiffAt_const
  | of x => simpa only [quatHom_of] using contDiffAt_pi.1 h x
  | inv_of x hx =>
    simp only [quatHom_inv]
    exact Tip.contDiff_star.contDiffAt.comp p hx
  | mul x z hx hz => simpa only [map_mul] using hx.mul hz

open scoped Matrix.Norms.Operator in
/-- The two-form of a word on the matrices is that on the quaternions. -/
theorem wordForm_holonomyHom {τ : ℍ[ℝ] →L[ℝ] ℝ} (hτ : ∀ q, τ q = 2 * q.re)
    {F : P → IrreducibleRep 2 2 0} (hF : ∀ᶠ q in 𝓝 p, (F q).1 = G q)
    (h : ContDiffAt ℝ ∞ (fun y => Tip.quad (G y)) p) (L : List ((Fin 2 × Fin 2) × Bool)) (v w : P) :
    wordForm (traceRe 2) (fun q => holonomyHom (F q)) L p v w =
      wordForm τ (fun q => quatHom (G q)) L p v w := by
  let φ : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap toMatrix.toLinearMap
  have h0 : ∀ a b, traceRe 2 (φ a * φ b) = τ (a * b) := fun a b => by
    rw [hτ]
    exact (congrArg (traceRe 2) (map_mul toMatrix a b).symm).trans
      (congrArg Complex.re (trace_toMatrix (a * b)))
  have h1 : ∀ q, (F q).1 = G q → ∀ x, holonomyHom (F q) x = φ (quatHom (G q) x) :=
    fun q hq x => by
      rw [← hq]
      exact (Tip.toMatrix_quat _).symm
  have h2 : ∀ v x, variation (fun q => holonomyHom (F q)) p v x =
      φ (variation (fun q => quatHom (G q)) p v x) := fun v x => by
    have h3 : (fun q => holonomyHom (F q) x) =ᶠ[𝓝 p] fun q => φ (quatHom (G q) x) :=
      hF.mono fun q hq => h1 q hq x
    have h4 := (φ.hasFDerivAt.comp p
      ((contDiffAt_quatHom h x).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h3
    rw [variation, h4.fderiv, h1 p hF.self_of_nhds]
    exact (map_mul toMatrix _ _).symm
  simp only [wordForm, h2]
  exact Finset.sum_congr rfl fun l _ => congrArg₂ (· - ·) (h0 _ _) (h0 _ _)

end Family

section Velocity

variable {c s : Fin 2 × Fin 2 → ℝ} (hs : 0 < s (0, 0)) (v : Tip.AbelianCoord)

/-- The first height does not change. -/
theorem fderiv_heights_zero : fderiv ℝ (fun y => Tip.heights c s y (0, 0)) 0 v = 0 := by
  simp [Tip.heights]

/-- The other heights change with the last coordinates. -/
theorem fderiv_heights_one (j : Fin 2) :
    fderiv ℝ (fun y => Tip.heights c s y (1, j)) 0 v = v.2 j := by
  let ℓ : Tip.AbelianCoord →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Fin 2 × Fin 2 → ℝ) (Fin 2 → ℝ))
  have h : (fun y => Tip.heights c s y (1, j)) = ℓ := funext fun y => by fin_cases j <;> rfl
  rw [h, ℓ.fderiv]
  rfl

include hs in
/-- The velocity of the coplanar quadruples at an abelian one. -/
theorem hasDerivAt_abelianFamily : HasDerivAt (fun u : ℝ => Tip.abelianFamily c s (u • v))
    (fun x => Tip.flat (-(v.1 x * s x), v.1 x * c x,
      fderiv ℝ (fun y => Tip.heights c s y x) 0 v)) 0 := by
  refine hasDerivAt_pi.2 fun x => ?_
  have hl : HasDerivAt (fun u : ℝ => u • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun u : ℝ => (u • v).1 x) (v.1 x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v.1 x)
  have h2 : HasDerivAt (fun u : ℝ => Tip.heights c s (u • v) x)
      (fderiv ℝ (fun y => Tip.heights c s y x) 0 v) 0 :=
    ((Tip.contDiffAt_heights (Tip.isRegularCoord_zero hs) x).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ v).symm
  have h3 : HasDerivAt (fun u : ℝ => √(1 - (u • v).1 x ^ 2 - Tip.heights c s (u • v) x ^ 2)) 0 0 :=
    ((((h1.pow 2).const_sub 1).sub (h2.pow 2)).sqrt (by simp [Tip.heights_zero])).congr_deriv
      (by simp [Tip.heights_zero])
  exact (Tip.flat.hasFDerivAt.comp_hasDerivAt 0 (((h3.mul_const (c x)).sub
    (h1.mul_const (s x))).prodMk (((h3.mul_const (s x)).add (h1.mul_const (c x))).prodMk
      h2))).congr_deriv (by simp)

end Velocity

section Form

variable {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep} (hr : 0 < r)
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
  (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0)) {τ : ℍ[ℝ] →L[ℝ] ℝ}
  (hτ : ∀ q, τ q = 2 * q.re)
include hr hG hcs hs

include hτ in
/-- The two-form of a handle along the family. -/
theorem wordForm_handle_abelianRep (i : Fin 2) (v w : Tip.AbelianCoord) :
    wordForm τ (fun y => quatHom (G y))
      [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)] 0 v w =
    -4 * (v.1 ((i, 0) + x₀) * w.1 ((i, 1) + x₀) - v.1 ((i, 1) + x₀) * w.1 ((i, 0) + x₀) +
      (fderiv ℝ (fun y => Tip.heights c s y ((i, 0) + x₀)) 0 v *
          fderiv ℝ (fun y => Tip.heights c s y ((i, 1) + x₀)) 0 w -
        fderiv ℝ (fun y => Tip.heights c s y ((i, 1) + x₀)) 0 v *
          fderiv ℝ (fun y => Tip.heights c s y ((i, 0) + x₀)) 0 w)) := by
  set A : Fin 2 × Fin 2 → ℂ := fun x => ⟨c x, s x⟩ with hAdef
  have hA : ∀ x, ‖A x‖ = 1 := fun x => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← hcs x]
    simp [A, sq]
  have hA0 : ∀ x, Tip.abelianFamily c s 0 x = A x := fun x => by
    rw [Tip.abelianFamily_zero]
    ext <;> simp [A]
  obtain ⟨-, hsl, hG0⟩ := hG 0 (mem_ball_self hr)
  have hq := Tip.contDiffAt_quad_abelianRep hG (mem_ball_self hr)
  -- the square root of the product of two members
  set i' := i + x₀.1 with hi'
  have hprod : Tip.sym (Tip.abelianFamily c s 0 (i', 0)) (Tip.abelianFamily c s 0 (i', 1)) =
      ((A (i', 0) * A (i', 1) : ℂ) : ℍ[ℝ]) := by
    rw [hA0, hA0]
    ext <;> simp [Tip.sym] <;> ring
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := exists_half_eq (q := A (i', 0) * A (i', 1))
    (by rw [norm_mul, hA, hA, one_mul]) (by rw [← hprod]; exact hsl i')
  -- the values
  have hval : ∀ x, Tip.quad (G 0) x = ((ε x * A (x + x₀) : ℂ) : ℍ[ℝ]) := fun x => by
    rw [hG0, Tip.shift_apply, (Tip.isCommuting_of_eq_zero rfl).toRep_eq hsl, hA0]
    ext <;> simp
  -- the variations
  set η : Tip.AbelianCoord → Fin 2 × Fin 2 → ℝ := fun v x =>
    fderiv ℝ (fun y => Tip.heights c s y x) 0 v with hη
  set g : Tip.AbelianCoord → ℝ := fun v =>
    ((A (i', 0)).re * η v (i', 1) + (A (i', 1)).re * η v (i', 0)) / (2 * q.re) with hg
  have hvar : ∀ v j, variation (fun y => quatHom (G y)) 0 v (FreeGroup.of (i, j)) =
      imQuat (v.1 ((i, j) + x₀)) (A ((i, j) + x₀) * conj q * (conj q * η v ((i, j) + x₀) +
        g v * (A ((i, j) + x₀) - conj (A ((i, j) + x₀))))) := fun v j => by
    obtain ⟨X, hX, hX'⟩ := exists_hasDerivAt_toRep (hasDerivAt_abelianFamily hs v) hA
      (fun x => by rw [zero_smul, hA0]) (by rwa [zero_smul]) (fun x => rfl) hq1 hq3 hq2 (j + x₀.2)
    have hl : HasDerivAt (fun u : ℝ => u • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h1 := ((contDiffAt_quatHom hq (FreeGroup.of (i, j))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ v).symm
    have h2 : (fun u : ℝ => quatHom (G (u • v)) (FreeGroup.of (i, j))) =ᶠ[𝓝 0]
        fun u => ε (i, j) • Tip.toRep (Tip.abelianFamily c s (u • v)) (i', j + x₀.2) := by
      have h3 : ∀ᶠ u : ℝ in 𝓝 0, u • v ∈ ball (0 : Tip.AbelianCoord) r :=
        hl.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by simpa using hr))
      filter_upwards [h3] with u hu
      rw [quatHom_of, (hG _ hu).2.2, Tip.shift_apply]
      rfl
    have h3 := h1.unique ((hX.const_smul (ε (i, j))).congr_of_eventuallyEq h2)
    rw [variation, h3, quatHom_inv, quatHom_of, hval]
    refine Eq.trans ?_ hX'
    have h4 : star ((ε (i, j) * A ((i, j) + x₀) : ℂ) : ℍ[ℝ]) =
        ε (i, j) • ((conj (A ((i, j) + x₀)) : ℂ) : ℍ[ℝ]) := by
      ext <;> simp [mul_comm]
    rw [h4, smul_mul_smul_comm, hε, one_smul]
    rfl
  have hnorm : ∀ x, ‖(ε x * A (x + x₀) : ℂ)‖ = 1 := fun x => by
    rw [← norm_coe_eq_one_iff, ← hval]
    exact Tip.isUnitary_quad _ x
  have hsq : ∀ x, (ε x * A (x + x₀) : ℂ) ^ 2 = A (x + x₀) ^ 2 := fun x => by
    have h1 : (ε x * ε x : ℂ) = 1 := by exact_mod_cast hε x
    linear_combination A (x + x₀) ^ 2 * h1
  refine wordForm_handle hτ (fun x => (contDiffAt_quatHom hq x).differentiableAt (by simp))
    (hnorm (i, 0)) (hnorm (i, 1)) ((quatHom_of _ _).trans (hval _))
    ((quatHom_of _ _).trans (hval _)) hq2 hq3 (hA _) (B := A ((i, 1) + x₀)) ?_ (hsq _) (hsq _)
    (g := g) (t := fun v => v.1 ((i, 0) + x₀)) (s := fun v => v.1 ((i, 1) + x₀))
    (h := fun v => η v ((i, 0) + x₀)) (k := fun v => η v ((i, 1) + x₀)) ?_ (fun v => hvar v 0)
    (fun v => hvar v 1) v w
  · obtain ⟨i₀, j₀⟩ := x₀
    fin_cases j₀
    · exact hq4
    · exact (mul_comm _ _).trans hq4
  · intro v
    have h1 : 2 * g v * q.re = (A (i', 0)).re * η v (i', 1) + (A (i', 1)).re * η v (i', 0) := by
      simp only [hg]
      field_simp
    rw [h1]
    obtain ⟨i₀, j₀⟩ := x₀
    fin_cases j₀
    · rfl
    · exact add_comm _ _

include hτ in
/-- **The two-form of the relator along the family** is at the abelian class a multiple of the
standard symplectic form of the parameters. -/
theorem exists_wordForm_abelianRep : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ v w : Tip.AbelianCoord,
    wordForm τ (fun y => quatHom (G y)) (surfaceWord 2) 0 v w =
      σ * (v.1 (0, 0) * w.1 (0, 1) - v.1 (0, 1) * w.1 (0, 0) +
        (v.1 (1, 0) * w.1 (1, 1) - v.1 (1, 1) * w.1 (1, 0)) +
          (v.2 0 * w.2 1 - v.2 1 * w.2 0)) := by
  have hB := mem_ball_self (x := (0 : Tip.AbelianCoord)) hr
  have hq := Tip.contDiffAt_quad_abelianRep hG hB
  have hρ : ∀ x, DifferentiableAt ℝ (fun y => quatHom (G y) x) 0 := fun x =>
    (contDiffAt_quatHom hq x).differentiableAt (by simp)
  let L : Fin 2 → List ((Fin 2 × Fin 2) × Bool) := fun i =>
    [((i, 0), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]
  have hL : surfaceWord 2 = L 0 ++ L 1 := rfl
  -- the values at the commutators
  have h1 : quatHom (G 0) (FreeGroup.mk (L 0)) = 1 := by
    have hc : Tip.IsCommuting (Tip.quad (G 0)) := by
      rw [(hG 0 hB).2.2, (Tip.isSymmetry_shift hε x₀).isCommuting_iff,
        Tip.isCommuting_toRep_iff (hG 0 hB).2.1]
      exact Tip.isCommuting_of_eq_zero rfl
    have h2 : FreeGroup.mk (L 0) = FreeGroup.of (0, 0) * FreeGroup.of (0, 1) *
        (FreeGroup.of (0, 0))⁻¹ * (FreeGroup.of (0, 1))⁻¹ := rfl
    have h3 := fun x => Tip.mul_star_of_norm (Tip.isUnitary_quad (G 0) x)
    rw [h2, map_mul, map_mul, map_mul, quatHom_inv, quatHom_inv, quatHom_of, quatHom_of,
      (hc (0, 0) (0, 1)).eq, mul_assoc (Tip.quad (G 0) (0, 1)), h3, mul_one, h3]
  have h2 : ∀ v, variation (fun y => quatHom (G y)) 0 v (FreeGroup.mk (L 1)) =
      -variation (fun y => quatHom (G y)) 0 v (FreeGroup.mk (L 0)) := fun v => by
    have h3 : (fun y => quatHom (G y) (FreeGroup.mk (L 0) * FreeGroup.mk (L 1))) = fun _ => 1 := by
      funext y
      rw [FreeGroup.mul_mk, ← hL, quatHom, MonoidHom.comp_apply, lift_variety,
        QuantumRep.SUn.Deformation.centre_zero, map_one]
    have h4 := variation_mul v (hρ (FreeGroup.mk (L 0))) (hρ (FreeGroup.mk (L 1)))
    rw [h1, quatHom_inv, h1, star_one, mul_one, one_mul, variation, h3] at h4
    simp at h4
    exact eq_neg_of_add_eq_zero_right h4.symm
  have hτc : ∀ a b, τ (a * b) = τ (b * a) := fun a b => by
    rw [hτ, hτ]
    simp
    ring
  have h3 : ∀ v w, wordForm τ (fun y => quatHom (G y)) (surfaceWord 2) 0 v w =
      wordForm τ (fun y => quatHom (G y)) (L 0) 0 v w +
        wordForm τ (fun y => quatHom (G y)) (L 1) 0 v w := fun v w => by
    rw [hL, wordForm_append hτc hρ h1, h2, h2, mul_neg, mul_neg, map_neg, map_neg, hτc]
    ring
  have h4 := wordForm_handle_abelianRep hr hG hcs hs hτ
  obtain ⟨i, j⟩ := x₀
  refine ⟨if j = 0 then -4 else 4, by split_ifs <;> norm_num, fun v w => ?_⟩
  rw [h3, h4, h4]
  fin_cases i <;> fin_cases j <;> simp [fderiv_heights_zero, fderiv_heights_one] <;> ring

end Form

section Liouville

open scoped Matrix.Norms.Operator in
/-- The symplectic form along a smooth family of representations. -/
theorem symplecticForm_family {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → IrreducibleRep g n d} {p : P}
    (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q) (v w : P) : letI := Q.charted
    MDifferentiableAt 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p ∧
      Q.symplecticForm (F p).toModuli
        (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p v)
        (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p w) =
      2 * ampleMultiple n d * (1 / (16 * π ^ 2)) *
        wordForm (traceRe n) (fun q => holonomyHom (F q)) (surfaceWord g) p v w := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  have hd := (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
    hF.self_of_nhds).mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff hg (F p)
  have h := hL.mfderiv_family hF hd
  have h2 := IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq
    ⟨_, variation_mem_tangentCocycles hF v⟩ ⟨_, variation_mem_tangentCocycles hF w⟩
  rw [← h, ← h, atiyahBottPairing_variation hF, ← mul_assoc] at h2
  exact ⟨hd, h2⟩

end Liouville

section Density

variable {c s ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep}
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
include hG

/-- The irreducible members of the family are a smooth family of irreducible representations. -/
theorem exists_isSmoothFamilyAt {y : Tip.AbelianCoord} (hy : y ∈ ball 0 r) (h0 : y.2 ≠ 0) :
    ∃ F : Tip.AbelianCoord → IrreducibleRep 2 2 0, ∀ᶠ q in 𝓝 y, (F q).1 = G q ∧
      IsSmoothFamilyAt 𝓘(ℝ, Tip.AbelianCoord) F q := by
  classical
  have h1 : ∀ᶠ q in 𝓝 y, q ∈ ball 0 r ∧ Quotient.mk'' (G q) ∈ irreducibleModuli 2 2 0 := by
    filter_upwards [isOpen_ball.mem_nhds hy, continuous_snd.continuousAt.eventually_ne h0]
      with q hq h using ⟨hq, (mk_abelianRep_mem_iff hG hq).2 h⟩
  let F : Tip.AbelianCoord → IrreducibleRep 2 2 0 := fun q =>
    if hq : Quotient.mk'' (G q) ∈ irreducibleModuli 2 2 0 then ⟨G q, isIrreducible_of_mk_mem hq⟩
    else ⟨G y, isIrreducible_of_mk_mem h1.self_of_nhds.2⟩
  have hF : ∀ᶠ q in 𝓝 y, (F q).1 = G q := h1.mono fun q hq => by simp only [F, dif_pos hq.2]
  refine ⟨F, ?_⟩
  filter_upwards [hF.eventually_nhds, h1] with q hq hq1
  have h2 := Tip.contDiffAt_entries (Tip.contDiffAt_quad_abelianRep hG hq1.1)
  exact ⟨hq.self_of_nhds, fun a i j =>
    ((contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 h2 a) i) j).congr_of_eventuallyEq
      (hq.mono fun y hy => by simp [IrreducibleRep.holonomy, entries, hy])).contMDiffAt⟩

/-- **The symplectic form along the family**: its Gram determinant is bounded below near the
abelian class. -/
theorem exists_le_gramDet (hr : 0 < r) (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0))
    (Q : QuantumModuli 2 2 0) {C : ℝ} (hC : C ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ Tip.AbelianCoord) {f : Tip.AbelianCoord → irreducibleModuli 2 2 0}
    (hf : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, y.2 ≠ 0 → (f y).1 = Quotient.mk'' (G y)) :
    letI := Q.charted
    ∃ δ > 0, ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), y.2 ≠ 0 →
      MDifferentiableAt 𝓘(ℝ, Tip.AbelianCoord) (𝓡 (moduliDim 2 2)) f y ∧
        δ ≤ gramDet (fun m => C • Q.symplecticForm m) b f y := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ[ℝ] →L[ℝ] ℝ, ∀ q, τ q = 2 * q.re :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun q => 2 * q.re
        map_add' := fun p q => by simp; ring
        map_smul' := fun a q => by simp; ring }, fun q => rfl⟩
  set K : ℝ := C * (2 * ampleMultiple 2 0 * (1 / (16 * π ^ 2))) with hK
  have hK0 : K ≠ 0 := mul_ne_zero hC (mul_ne_zero (ampleMultiple_pos Q).ne' (by positivity))
  let W : Tip.AbelianCoord → Matrix ι ι ℝ := fun y i j =>
    K * wordForm τ (fun y => quatHom (G y)) (surfaceWord 2) y (b i) (b j)
  have hW : ContinuousAt (fun y => (W y).det) 0 := by
    have h1 := Tip.contDiffAt_quad_abelianRep hG (mem_ball_self hr)
    have h2 : ContinuousAt W 0 := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (contDiffAt_wordForm (contDiffAt_quatHom h1) _ _ _).continuousAt.const_mul K
    exact continuous_id.matrix_det.continuousAt.comp h2
  have hW0 : 0 < (W 0).det := by
    obtain ⟨σ, hσ, hform⟩ := exists_wordForm_abelianRep hr hG hcs hs hτ
    let B : Tip.AbelianCoord →ₗ[ℝ] Tip.AbelianCoord →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun v w => v.1 (0, 0) * w.1 (0, 1) - v.1 (0, 1) * w.1 (0, 0) +
        (v.1 (1, 0) * w.1 (1, 1) - v.1 (1, 1) * w.1 (1, 0)) + (v.2 0 * w.2 1 - v.2 1 * w.2 0))
      (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
      (fun _ _ _ => by simp; ring)
    have hB : ∀ i j, W 0 i j = K * σ * B (b i) (b j) := fun i j => by
      simp only [W, hform, mul_assoc]
      rfl
    refine FurtherNotions.HitchinOperator.det_pos_of_skew (fun i j => ?_) fun v hv => ?_
    · simp only [W, hform]
      ring
    · have h1 : B.flip (∑ j, v j • b j) = 0 := b.ext fun i => by
        have h2 : ∑ j, W 0 i j * v j = 0 := congrFun hv i
        simp only [hB, mul_assoc, ← Finset.mul_sum] at h2
        have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hK0)).resolve_left hσ
        rw [LinearMap.flip_apply, map_sum, LinearMap.zero_apply, ← h3]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have h2 : ∑ j, v j • b j = 0 := by
        generalize ∑ j, v j • b j = u at h1
        have h2 (w : Tip.AbelianCoord) : B w u = 0 := LinearMap.congr_fun h1 w
        refine Prod.ext (funext fun x => ?_) (funext fun j => ?_)
        · have h3 := h2 (Pi.single (x.1, x.2 + 1) 1, 0)
          obtain ⟨i, j⟩ := x
          fin_cases i <;> fin_cases j <;> simpa [B] using h3
        · have h3 := h2 (0, Pi.single (j + 1) 1)
          fin_cases j <;> simpa [B] using h3
      exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent v h2)
  refine ⟨(W 0).det / 2, half_pos hW0, ?_⟩
  filter_upwards [hW.eventually_const_lt (half_lt_self hW0), ball_mem_nhds 0 hr] with y hy hyB h0
  obtain ⟨F, hF⟩ := exists_isSmoothFamilyAt hG hyB h0
  have h1 : f =ᶠ[𝓝 y] fun q => (F q).toModuli := by
    filter_upwards [hF, isOpen_ball.mem_nhds hyB, continuous_snd.continuousAt.eventually_ne h0]
      with q hq hqB hq0
    exact Subtype.ext ((hf q hqB hq0).trans (congrArg Quotient.mk'' hq.1.symm))
  have h2 := symplecticForm_family Q (hF.mono fun q hq => hq.2)
  refine ⟨(h2 0 0).1.congr_of_eventuallyEq h1, ?_⟩
  have h3 : gramDet (fun m => C • Q.symplecticForm m) b f y = (W y).det := by
    rw [gramDet, h1.mfderiv_eq, h1.self_of_nhds]
    refine congrArg Matrix.det (funext fun i => funext fun j => ?_)
    refine (congrArg (C * ·) (h2 (b i) (b j)).2).trans ?_
    rw [wordForm_holonomyHom hτ (hF.mono fun q hq => hq.1)
      (Tip.contDiffAt_quad_abelianRep hG hyB), ← mul_assoc]
  rw [h3]
  exact hy.le

end Density

end FurtherNotions.HitchinFormula
