/-
The coloured invariants of a framed knot along a tube around a torus knot, over a field.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Homfly.TorusPlethysm.Proofs
import Canon.Lemmas.BareCurves.Value.UnknotValue
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy
import Canon.Lemmas.Homfly.TorusPlethysm.PlaneEval
import Canon.Lemmas.LMOV.Congruence.PowerSum
import Canon.Lemmas.FurtherProofs.SkeinCount.IdempotentUnique

/-!
# The coloured invariants of torus knots over a field

A framed knot that is the core of a tube around the torus knot `T(m, n)` is a satellite of it with a
core for its pattern.  Closed idempotents carried along the tube are combinations of closed
idempotents of the unknot, with the coefficients of the plethysm by the power sum of degree `m`, and
the value of a closed idempotent in the plane is a product over hooks and contents.

* `Homfly.TorusKnot.isColouredInvariant_of_isTorusKnotTube`: the formula of Rosso and Jones over a
  field, with a root `w` of order `m` of the parameter `s`.
-/

noncomputable section

namespace Homfly.TorusKnot

open Set YoungDiagram HeckeAlgebraB HeckeAlgebraB.ContentRep TorusPlethysm

/-- **The value in the plane of a closed idempotent** is the product over the hooks and contents of
its diagram. -/
theorem planeValue_idempotentClosure_of_transcendental {K : Type} [Field K] [Algebra ℚ K]
    {v s : Kˣ} (hs : Transcendental ℤ (s : K)) (hv : (v : K) ^ 2 ≠ 1)
    (hz : IsUnit ((s : K) - ((s⁻¹ : Kˣ) : K)))
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) univ fun _ : Fin 1 => id) {μ : YoungDiagram}
    {Q} (hQ : Annulus.IsIdempotentClosure 1 v s μ Q) :
    planeValue 1 v hz (ClosedSkein.pushMap hI 1 v _ fun _ => Q) =
      LowDimensionalTopology.hookContent s v⁻¹ μ := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨U, hU, -⟩ := exists_std_rowReading μ (rfl : μ.cells.card = _)
  let F : ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K :=
    planeValue 1 v hz ∘ₗ
      (MultilinearMap.ofSubsingleton K _ _ (0 : Fin 1)).symm (ClosedSkein.pushMap hI 1 v _)
  have hF : ∀ n β, F (Annulus.closure 1 v _ n (SkeinAlgebra.ofBraid _ _ β)) =
      skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ β) := by
    intro n β
    have h := TorusPlethysm.apply_pushMap_closure 1 v s hz
      (congrArg ((s : K) - ·) (Units.val_inv_eq_inv_val s)) hv
      (fun L => planeValue_mk (F := univ) 1 v hz L) hI n (MonoidAlgebra.single β 1)
    rw [braidSkeinClass_single, braidSkeinClass_single, one_smul, one_smul] at h
    exact h
  have h := BareCurves.apply_matUnit_eq_hookContent hs hv ht U
    (f := F.comp (Annulus.closure 1 v _ _)) fun β => hF _ β
  rw [heckeToSkein_apply, LinearMap.comp_apply, ← hQ.eq_closure_matUnit ht hU, hU] at h
  exact h

/-- Homomorphisms carry the quotients over hooks and contents to each other: the product with the
denominators cleared. -/
theorem map_mul_prod_bracket {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) {v s : Rˣ}
    {v' s' : Fˣ} (hv : φ v = v') (hs : φ s = s') (μ : YoungDiagram) :
    φ (∏ c ∈ μ.cells, (((s ^ (μ.hookLength c : ℤ) : Rˣ) : R) -
        ((s ^ (-(μ.hookLength c : ℤ)) : Rˣ) : R))) = ∏ c ∈ μ.cells, bracket s' (μ.hookLength c) ∧
    φ (∏ c ∈ μ.cells, (((v⁻¹ * s ^ ((c.2 : ℤ) - c.1) : Rˣ) : R) -
        (((v⁻¹ * s ^ ((c.2 : ℤ) - c.1))⁻¹ : Rˣ) : R))) =
      ∏ c ∈ μ.cells, bracket (v'⁻¹ * s' ^ ((c.2 : ℤ) - c.1)) 1 := by
  have ev : Units.map (φ : R →* F) v = v' := Units.ext hv
  have es : Units.map (φ : R →* F) s = s' := Units.ext hs
  have hφ (u : Rˣ) : φ u = Units.map (φ : R →* F) u := rfl
  constructor <;> rw [map_prod] <;> refine Finset.prod_congr rfl fun c _ => ?_
  · rw [map_sub, hφ, hφ, map_zpow, map_zpow, es]
    rfl
  · rw [map_sub, hφ, hφ, map_inv, map_mul, map_inv, map_zpow, es, ev, bracket, zpow_one, zpow_neg,
      zpow_one]

section Generic

variable {m : ℕ} {R : Type*} [CommRing R] [Algebra (MvPolynomial (Fin 2) ℤ) R]
  [IsLocalization (denominators m) R] {v w : Rˣ}
  (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (.X 0))
  (hw : (w : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (.X 1))

include hv in
/-- The value in the plane of a closed idempotent, with the denominators cleared. -/
theorem planeValue_mul_prod (hm : 0 < m)
    (hI : IsEmbeddingFamily (fun _ => Annulus.region) univ fun _ : Fin 1 => id) {μ : YoungDiagram}
    {Q} (hQ : Annulus.IsIdempotentClosure 1 v (w ^ m) μ Q) :
    planeValue 1 v (isUnit_sub_inv hw) (ClosedSkein.pushMap hI 1 v _ fun _ => Q) *
        ∏ c ∈ μ.cells, ((((w ^ m) ^ (μ.hookLength c : ℤ) : Rˣ) : R) -
          (((w ^ m) ^ (-(μ.hookLength c : ℤ)) : Rˣ) : R)) =
      ∏ c ∈ μ.cells, (((v⁻¹ * (w ^ m) ^ ((c.2 : ℤ) - c.1) : Rˣ) : R) -
        (((v⁻¹ * (w ^ m) ^ ((c.2 : ℤ) - c.1))⁻¹ : Rˣ) : R)) := by
  obtain ⟨K, iF, iC, σ, hinj, hst, k, -, hvk⟩ := exists_embedding hv hw hm
  set v' : Kˣ := Units.map (σ : R →* K) v
  set s' : Kˣ := Units.map (σ : R →* K) (w ^ m)
  have hs' : σ ((w ^ m : Rˣ) : R) = (s' : K) := rfl
  have h : ParamMap σ 1 v (((w ^ m : Rˣ) : R) - ((w ^ m)⁻¹ : Rˣ)) 1 v'
      ((s' : K) - ((s'⁻¹ : Kˣ) : K)) := by
    refine ⟨by simp, rfl, ?_⟩
    rw [map_sub, ← map_inv]
    rfl
  have hst' : Transcendental ℤ (s' : K) := by
    have e : (s' : K) = σ w ^ m := by simp [s']
    exact e ▸ hst
  have hz' : IsUnit ((s' : K) - ((s'⁻¹ : Kˣ) : K)) := h.map_z ▸ (isUnit_sub_inv hw).map σ
  have hv2 : (v' : K) ^ 2 ≠ 1 := fun e => hvk.pow two_pos
    (show IsAlgebraic k ((v' : K) ^ 2) from e ▸ isAlgebraic_one)
  obtain ⟨zi, hzi⟩ := (isUnit_sub_inv hw (m := m)).exists_left_inv
  refine hinj ?_
  rw [map_mul, map_apply_eq_apply_map h (exists_mk_eq_smul_empty 1 v _ hzi)
    (planeValue_empty 1 v (isUnit_sub_inv hw)) (planeValue_empty 1 v' hz'),
    ClosedSkein.map_pushMap h,
    planeValue_idempotentClosure_of_transcendental hst' hv2 hz' hI (hQ.map h hs'),
    (map_mul_prod_bracket (v := v) (v' := v') σ rfl hs' μ).1,
    (map_mul_prod_bracket (v := v) (v' := v') σ rfl hs' μ).2,
    LowDimensionalTopology.hookContent, Finset.prod_div_distrib, div_mul_cancel₀]
  refine Finset.prod_ne_zero_iff.2 fun c hc => bracket_ne_zero (fun j hj e => ?_)
    (Nat.cast_ne_zero.2 (LMOV.Congruence.hookLength_pos hc).ne')
  obtain ⟨i, hi, hi'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨j, hj, e⟩)
  exact hst'.pow hi (show IsAlgebraic ℤ ((s' : K) ^ i) by
    rw [← Units.val_pow_eq_pow_val, hi']
    exact isAlgebraic_one)

end Generic

variable {F : Type*} [Field F]

/-- **The specialisations of the coefficients** in a field: `v` goes to any unit and `w` to any unit
none of whose powers `2 m r` is one. -/
theorem exists_ringHom {m : ℕ} {R : Type*} [CommRing R] [Algebra (MvPolynomial (Fin 2) ℤ) R]
    [IsLocalization (denominators m) R] {v w : Rˣ}
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (.X 0))
    (hw : (w : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (.X 1)) (v' w' : Fˣ)
    (h : ∀ r : ℕ, w' ^ (2 * m * (r + 1)) ≠ 1) : ∃ φ : R →+* F, φ v = v' ∧ φ w = w' := by
  let g : MvPolynomial (Fin 2) ℤ →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) ![(v' : F), w']
  have hg0 : g (.X 0) = v' := by simp [g]
  have hg1 : g (.X 1) = w' := by simp [g]
  have hle : denominators m ≤ (IsUnit.submonoid F).comap g.toMonoidHom := by
    refine Submonoid.closure_le.2 ?_
    rintro P (⟨i, rfl⟩ | ⟨r, rfl⟩) <;> show IsUnit (g _)
    · fin_cases i
      · exact hg0 ▸ Units.isUnit _
      · exact hg1 ▸ Units.isUnit _
    · rw [map_sub, map_pow, map_one, hg1, isUnit_iff_ne_zero, sub_ne_zero]
      exact fun e => h r (Units.ext (by simpa using e))
  have hu : ∀ y : denominators m, IsUnit (g y) := fun y => hle y.2
  refine ⟨IsLocalization.lift hu, ?_, ?_⟩
  · rw [hv, IsLocalization.lift_eq, hg0]
  · rw [hw, IsLocalization.lift_eq, hg1]

/-- The coefficients of the formula of Morton and Manchón. -/
theorem exists_generic (m : ℕ) : ∃ (v w : (Localization (denominators m))ˣ),
    (v : Localization (denominators m)) = algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 0) ∧
    (w : Localization (denominators m)) = algebraMap (MvPolynomial (Fin 2) ℤ) _ (.X 1) :=
  ⟨(IsLocalization.map_units _
      (⟨_, Submonoid.subset_closure (Or.inl ⟨0, rfl⟩)⟩ : denominators m)).unit,
    (IsLocalization.map_units _
      (⟨_, Submonoid.subset_closure (Or.inl ⟨1, rfl⟩)⟩ : denominators m)).unit, rfl, rfl⟩

/-- A change of coefficients carries invariants to invariants. -/
theorem isColouredInvariant_map {R R' : Type*} [CommRing R] [CommRing R'] {v s : Rˣ} {v' s' : R'ˣ}
    (σ : R →+* R') (hv : σ v = v') (hs : σ s = s')
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {μ : YoungDiagram} {c : R}
    (hc : SkeinCount.IsColouredInvariant v s K μ c) :
    SkeinCount.IsColouredInvariant v' s' K μ (σ c) := by
  have hs' : σ ((s⁻¹ : Rˣ) : R) = ((s'⁻¹ : R'ˣ) : R') := by
    rw [← (Units.ext hs : Units.map (σ : R →* R') s = s')]
    rfl
  have h : ParamMap σ 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)) 1 v' ((s' : R') - ((s'⁻¹ : R'ˣ) : R')) :=
    ⟨by simp, hv, by rw [map_sub, hs, hs']⟩
  obtain ⟨E, hE, W, hW, e⟩ := hc
  refine ⟨E, hE, ClosedSkein.map h W, hW.map h hs, ?_⟩
  rw [← ClosedSkein.map_pushMap h, e, LinearMap.map_smulₛₗ, ClosedSkein.map_mk]

/-- **The formula of Rosso and Jones** over a field.  A knot framed by the torus `T(m, n)` lies on
has for its invariant coloured by `lam` the sum over the diagrams `μ` of the plethysm of `s_lam` by
`p_m`, each with the factor `w ^ (n κ_μ)` and the product of `μ` over hooks and contents. -/
theorem isColouredInvariant_of_isTorusKnotTube {m : ℕ} (hm : 0 < m) {n : ℤ}
    (hmn : Int.gcd m n = 1) {v w : Fˣ} (hw : ∀ r : ℕ, w ^ (2 * m * (r + 1)) ≠ 1)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hK : IsTubularFamily K fun _ => E) (hE : Annulus.IsTorusKnotTube m n E) (lam : YoungDiagram) :
    ∃ c : YoungDiagram →₀ ℤ,
      (∀ ψ, SymmetricFunction.IsPowerSumPlethysm m ψ →
        ψ (SymmetricFunction.schur ℤ lam) =
          c.sum fun μ a => a • SymmetricFunction.schur ℤ μ) ∧
      SkeinCount.IsColouredInvariant v (w ^ m) K lam (c.sum fun μ a =>
        (a : F) * ((v ^ (-(n * lam.cells.card)) * w ^ (n * (2 * μ.contentSum)) : Fˣ) : F) *
          LowDimensionalTopology.hookContent (w ^ m) v⁻¹ μ) := by
  obtain ⟨v₀, w₀, hv₀, hw₀⟩ := exists_generic m
  obtain ⟨φ, hφv, hφw⟩ := exists_ringHom hv₀ hw₀ v w hw
  obtain ⟨-, ⟨Q, hQ⟩, -, -, ⟨X₀, hX₀, -⟩, -, hall⟩ :=
    Annulus.pushMap_idempotentClosure_torusKnot_proved m hm n hmn _ v₀ w₀ hv₀ hw₀
  obtain ⟨-, -, hX⟩ := hall Q hQ
  obtain ⟨hI, -, hlam⟩ := hX X₀ hX₀
  obtain ⟨c, -, hc, -, hsat⟩ := hlam lam
  obtain ⟨-, hE', hP, -⟩ := hsat E hE.1 hE
  have hφs : φ ((w₀ ^ m : (Localization (denominators m))ˣ) : Localization (denominators m)) =
      ((w ^ m : Fˣ) : F) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hφw, Units.val_pow_eq_pow_val]
  have hX₀' (y) : X₀ y = planeValue 1 v₀ (isUnit_sub_inv hw₀) y := by
    conv_rhs => rw [← hX₀.2 y, map_smul, planeValue_empty, smul_eq_mul, mul_one]
  have hval (μ) : φ (X₀ (ClosedSkein.pushMap hI 1 v₀ _ fun _ => Q μ)) =
      LowDimensionalTopology.hookContent (w ^ m) v⁻¹ μ := by
    have e := congrArg φ (planeValue_mul_prod hv₀ hw₀ hm hI (hQ μ))
    rw [map_mul, (map_mul_prod_bracket (v := v₀) φ hφv hφs μ).1,
      (map_mul_prod_bracket (v := v₀) φ hφv hφs μ).2] at e
    rw [hX₀', LowDimensionalTopology.hookContent, Finset.prod_div_distrib, eq_div_iff, e]
    refine Finset.prod_ne_zero_iff.2 fun c hc h0 => hw (μ.hookLength c - 1) ?_
    have h1 : (w ^ m) ^ (μ.hookLength c : ℤ) = (w ^ m) ^ (-(μ.hookLength c : ℤ)) :=
      Units.ext (sub_eq_zero.1 h0)
    rw [Nat.sub_add_cancel (LMOV.Congruence.hookLength_pos hc),
      mul_comm 2 m, mul_assoc, pow_mul, two_mul, pow_add]
    rw [zpow_natCast, zpow_neg, zpow_natCast] at h1
    nth_rewrite 1 [h1]
    exact inv_mul_cancel _
  refine ⟨c, hc, ?_⟩
  have h := isColouredInvariant_map φ hφv hφs (K := K) (μ := lam)
    ⟨fun _ => E, hK, Q lam, hQ lam, (hX₀.2 _).symm⟩
  convert h using 1
  refine Eq.trans ?_ (congrArg φ hP).symm
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_mul, map_intCast, hval]
  congr 2
  have ev : Units.map (φ : _ →* F) v₀ = v := Units.ext hφv
  have ew : Units.map (φ : _ →* F) w₀ = w := Units.ext hφw
  exact congrArg Units.val (show v ^ (-(n * (lam.cells.card : ℤ))) * w ^ (n * (2 * μ.contentSum)) =
    Units.map (φ : _ →* F) (v₀ ^ (-(n * (lam.cells.card : ℤ))) * w₀ ^ (n * (2 * μ.contentSum))) by
      rw [map_mul, map_zpow, map_zpow, ev, ew])

end Homfly.TorusKnot
