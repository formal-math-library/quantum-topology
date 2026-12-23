/-
An acyclic doubled page of a designed cube gives vanishing twisted tilde homology.
-/
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.FloerLinks.Detection.Degeneration.Twisted
import Canon.Lemmas.FloerLinks.Detection.TwistedGrid.Coefficients
import Canon.Lemmas.FloerLinks.Detection.TwistedGrid.Weights
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.Descent
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.LaurentExact
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.ResolutionExact

/-!
# From the doubled page to twisted tilde homology

Kill the variable of the column `c` in the cube of a designed grid and twist by `t = 1 + T`.  The
coefficients in `T` of the resolution at all blocks deform the cube with square `(2 T + T ^ 2)`
times the square of the variable `U` of the row.  If the doubled first page of the cube is acyclic,
the resolution is exact over Laurent series at `T = s ε ^ 2` with all variables zero, and so is
the twisted weighted matrix at the crossings; so twisted tilde homology vanishes.

## Main results

* `FloerLinks.Detection.isExactMatrix_eval_of_page`.
* `FloerLinks.Detection.exists_twistedTildeVanishes_of_page`.
-/

open Matrix Dowlin Dowlin.Family Grid Grid.BraidGrid

attribute [local instance] MvPolynomial.invertibleTwo

namespace FloerLinks.Detection

variable {ι' : Type} [Fintype ι'] {K : Type*} [Field K]

omit [Fintype ι'] in
/-- Killing one variable is onto, with kernel its multiples. -/
theorem exists_killVariable [DecidableEq ι'] (a : ι') :
    ∃ ψ : MvPolynomial ι' K →+* MvPolynomial {x // x ≠ a} K, Function.Surjective ψ ∧
      (∀ P, ψ P = 0 ↔ MvPolynomial.X a ∣ P) ∧ (∀ q, ψ (MvPolynomial.C q) = MvPolynomial.C q) ∧
        ∀ x, MvPolynomial.constantCoeff (ψ (MvPolynomial.X x)) = 0 := by
  obtain ⟨hs, hk⟩ := killNone_surjective_and_ker (K := K) (τ := {x // x ≠ a})
  let e : MvPolynomial ι' K ≃ₐ[K] MvPolynomial (Option {x // x ≠ a}) K :=
    MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe a).symm
  refine ⟨(MvPolynomial.aeval fun o : Option {x // x ≠ a} =>
      o.elim (0 : MvPolynomial {x // x ≠ a} K) MvPolynomial.X).toRingHom.comp
    e.toRingEquiv.toRingHom, hs.comp e.surjective, fun P => ?_, fun q => by simp [e], fun x => ?_⟩
  · refine (hk (e P)).trans ?_
    rw [← map_dvd_iff e (a := MvPolynomial.X a),
      show e (MvPolynomial.X a) = MvPolynomial.X none by simp [e]]
  · by_cases hx : x = a <;> simp [e, hx, Equiv.optionSubtypeNe_symm_apply]

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {hm : 0 < m} {S : SignAssignment (size w)}
  {g : (Fin w.length → Bool) → Equiv.Perm (Fin (size w)) → ℤ} {shift : ℤ}
  {base : (Braid.closureDiagram (flipWord w)).State}
  {gen : ∀ s, {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ}

/-- The height never falls along an entry of a resolution at all blocks. -/
theorem stateHeight_designedVertex_le {A : Type*} [CommRing A]
    (F : Family A w.length (Equiv.Perm (Fin (size w)))) (κ : A)
    (x y : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)))
    (h : F.total κ (sgn w) x y ≠ 0) :
    Dowlin.stateHeight (designedVertex w x) ≤ Dowlin.stateHeight (designedVertex w y) := by
  have hle : Family.cubeVertex (sgn w) w.length le_rfl x ≤
      Family.cubeVertex (sgn w) w.length le_rfl y := by
    by_contra hc
    exact h (Family.total_eq_zero_of_not_le _ _ _ x y hc)
  refine Int.ofNat_le.2 (Finset.card_le_card fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Bool.eq_true_of_true_le (hi ▸ hle (i.cast (length_flipWord w)))

/-- A change of rings acts on the resolution at all blocks of the twisted grid. -/
theorem map_total_twistedBlockGrid {k B B' : Type*} [CommRing k] [CommRing B] [CommRing B']
    [Invertible (2 : B)] [Invertible (2 : B')] (φ : MvPolynomial (Fin (size w)) k →+* B) (t : B)
    {R c : Fin (size w)} (hR : ∀ j, R ∉ pointRows (blockPoint w j)) (ψ : B →+* B') :
    (((twistedBlockGrid w φ t R c hR hm).family S).total ⅟2 (sgn w)).map ψ =
      ((twistedBlockGrid w (ψ.comp φ) (ψ t) R c hR hm).family S).total ⅟2 (sgn w) := by
  rw [← total_mapFamily, map_invOf_two, ← family_mapGrid, mapGrid_twistedBlockGrid]

/-- Without a twist the resolution at all blocks is the image of the cube. -/
theorem total_twistedBlockGrid_one {B : Type*} [CommRing B] [Invertible (2 : B)]
    (φ : MvPolynomial (Fin (size w)) ℚ →+* B) {R c : Fin (size w)}
    (hR : ∀ j, R ∉ pointRows (blockPoint w j)) (hO : c ≠ (diagram w (crossings w)).O.symm R)
    (hX : c ≠ (diagram w (crossings w)).X.symm R) :
    ((twistedBlockGrid w φ 1 R c hR hm).family S).total ⅟2 (sgn w) =
      (designedMatrix w hm S).map φ := by
  rw [twistedBlockGrid_one w φ R c hR hm hO hX, family_mapGrid, ← map_invOf_two φ, total_mapFamily]
  rfl

/-- **Exactness at the parameter**: a matrix over `R[T]` keeping a height, of square
`(2 T + T ^ 2) U ^ 2`, whose constant coefficient has acyclic doubled page, is exact over Laurent
series at `T = s ε ^ 2` with all variables zero. -/
theorem isExactMatrix_eval_of_page {σ : Type*} [Fintype σ] [DecidableEq σ]
    (N : Matrix σ σ (Polynomial (MvPolynomial ι' K))) (v : σ → ℤ)
    (hv : ∀ i k, N i k ≠ 0 → v i ≤ v k) (a : ι') (s : K)
    (hsq : N * N = (Polynomial.C (2 * (MvPolynomial.X a : MvPolynomial ι' K) ^ 2) * Polynomial.X +
      Polynomial.C ((MvPolynomial.X a : MvPolynomial ι' K) ^ 2) * Polynomial.X ^ 2) • 1)
    (hpage : IsDoubledPageAcyclic (heightFiltration v) (coeffMap N 0) (MvPolynomial.X a)
      (MvPolynomial.C (-2 * s))) :
    IsExactMatrix (N.map (Polynomial.eval₂RingHom ((HahnSeries.C : K →+* LaurentSeries K).comp
      MvPolynomial.constantCoeff) (HahnSeries.single 2 s))) := by
  classical
  set u : MvPolynomial ι' K := MvPolynomial.X a with hu
  set q : Polynomial (MvPolynomial ι' K) :=
    Polynomial.C (2 * u ^ 2) * Polynomial.X + Polynomial.C (u ^ 2) * Polynomial.X ^ 2 with hq
  obtain ⟨M, hM2, hM⟩ : ∃ M, 2 ≤ M ∧ ∀ i j, (N i j).natDegree < M :=
    ⟨(Finset.univ.sup fun ij : σ × σ => (N ij.1 ij.2).natDegree) + 2, by omega, fun i j =>
      Nat.lt_succ_of_le (Nat.le_succ_of_le
        (Finset.le_sup (f := fun ij : σ × σ => (N ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))))⟩
  obtain ⟨lo, hi, hlo, hhi⟩ := exists_heightFiltration_eq_top_bot (R := MvPolynomial ι' K) v
  have hureg : ∀ r, u * r = 0 → r = 0 := fun r hr =>
    (mul_eq_zero.1 hr).resolve_left (MvPolynomial.X_ne_zero a)
  have hqd : ∀ j, u ∣ q.coeff j := fun j => by
    rw [hq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self u two_ne_zero) _) _)
      (dvd_mul_of_dvd_left (dvd_pow_self u two_ne_zero) _)
  have hcoeff : q.coeff 0 = 0 ∧ q.coeff 1 = 2 * u ^ 2 := by
    simp only [hq, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    simp [Polynomial.coeff_X_pow]
  have hseries : ∀ (x : ℤ → σ → MvPolynomial ι' K) (N₀ : ℤ), (∀ n < N₀, x n = 0) →
      (∀ n, ∃ z, seriesMap (coeffMap N) (MvPolynomial.C s) M x n = u • z) →
      ∃ (y : ℤ → σ → MvPolynomial ι' K) (N' : ℤ), (∀ n < N', y n = 0) ∧
        ∀ n, ∃ z, x n - seriesMap (coeffMap N) (MvPolynomial.C s) M y n = u • z :=
    fun x N₀ hx hcyc => exists_seriesMap_sub_smul (H := heightFiltration v) (w := 2)
      (c := MvPolynomial.C (-2 * s)) (heightFiltration_antitone v) hlo hhi
      (fun p n => heightFiltration_le_comap v hv p n)
      (fun n z hz => mem_heightFiltration_of_smul_mem v hureg hz)
      (fun z => by rw [coeffMap_zero_coeffMap_zero hsq, hcoeff.1, zero_smul])
      (fun z => by
        rw [coeffMap_coeffMap_add hsq, hcoeff.2, smul_smul, smul_smul, mul_assoc, pow_two])
      (fun z n => exists_seriesMap_coeffMap_sq hsq hqd hM _ z n) hM2
      (by rw [map_mul, map_neg, map_ofNat]; ring) hpage hx hcyc
  obtain ⟨ψ, hψs, hψk, hψC, hψ0⟩ := exists_killVariable (K := K) a
  have hex := isExactMatrix_eval_of_series hψs hψk N (MvPolynomial.C s) hM hseries
  rw [hψC] at hex
  have hsq₁ : ∀ Φ : Polynomial (MvPolynomial ι' K) →+* LaurentSeries (MvPolynomial {x // x ≠ a} K),
      Φ q = 0 → N.map Φ * N.map Φ = 0 := fun Φ hΦ => by
    rw [← Matrix.map_mul, hsq]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hΦ, zero_mul,
      Matrix.zero_apply]
  have hψu : ψ u = 0 := (hψk u).2 dvd_rfl
  have hC : ∀ P, Polynomial.eval₂RingHom ((HahnSeries.C : _ →+* LaurentSeries _).comp ψ)
      (HahnSeries.single 2 (MvPolynomial.C s)) (Polynomial.C P) = HahnSeries.C (ψ P) := fun P =>
    Polynomial.eval₂_C _ _
  have hex₂ := hex.map_constantCoeff (hsq₁ _ (by
    rw [hq, map_add, map_mul _ (Polynomial.C _), map_mul _ (Polynomial.C _), hC, hC,
      map_mul ψ, map_pow ψ, hψu]
    simp))
  rw [Matrix.map_map] at hex₂
  refine (congrArg (fun f => IsExactMatrix (N.map f)) ?_).mp hex₂
  rw [← RingHom.coe_comp]
  refine congrArg DFunLike.coe (Polynomial.ringHom_ext (fun P => ?_) ?_)
  · have hP : MvPolynomial.constantCoeff (ψ P) = MvPolynomial.constantCoeff P :=
      RingHom.congr_fun (MvPolynomial.ringHom_ext
        (f := MvPolynomial.constantCoeff.comp ψ) (g := MvPolynomial.constantCoeff)
        (fun r => by simp [hψC]) (fun x => by simp [hψ0])) P
    refine HahnSeries.ext (funext fun k => ?_)
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]
  · refine HahnSeries.ext (funext fun k => ?_)
    rcases eq_or_ne k 2 with rfl | hk <;> simp [*]

/-- **Vanishing from the page**: if, with the variable of `c` killed, the doubled first page of
the designed cube is acyclic at the variable of the `O` of the row `R`, then some twist of the
designed grid has vanishing tilde homology over the rational functions. -/
theorem exists_twistedTildeVanishes_of_page [CharZero K]
    (h : IsDesignedCube w hm S g shift base gen) {R c : Fin (size w)}
    (hR : ∀ j, R ∉ pointRows (blockPoint w j)) (hc : ∀ j, c ∉ pointCols (blockPoint w j))
    (hO : c ≠ (diagram w (crossings w)).O.symm R) (hX : c ≠ (diagram w (crossings w)).X.symm R)
    {φ : MvPolynomial (Fin (size w)) ℚ →+* MvPolynomial {x // x ≠ c} K}
    (hφc : φ (MvPolynomial.X c) = 0) (hφX : ∀ x : {x // x ≠ c}, φ (MvPolynomial.X x.1) =
      MvPolynomial.X x)
    {s : K} (hs : s ≠ 0)
    (hpage : IsDoubledPageAcyclic
      (heightFiltration fun x => Dowlin.stateHeight (h.model.vertex x))
      (h.model.matrix.map φ).vecMulLinear
      (MvPolynomial.X ⟨(diagram w (crossings w)).O.symm R, Ne.symm hO⟩)
      (MvPolynomial.C (-2 * s) : MvPolynomial {x // x ≠ c} K))
    {l : ℕ} (e : (diagram w (crossings w)).Component ≃ Fin l) :
    ∃ τ : Fin l → RatFunc ℚ, TwistedTildeVanishes (diagram w (crossings w)) e τ := by
  classical
  let ιB : MvPolynomial (Fin (size w)) ℚ →+* Polynomial (MvPolynomial {x // x ≠ c} K) :=
    Polynomial.C.comp φ
  let : Invertible (2 : Polynomial (MvPolynomial {x // x ≠ c} K)) :=
    (Invertible.map ιB (2 : MvPolynomial (Fin (size w)) ℚ)).copy 2 (map_ofNat ιB 2).symm
  let : Invertible (2 : MvPolynomial {x // x ≠ c} K) :=
    (Invertible.map φ (2 : MvPolynomial (Fin (size w)) ℚ)).copy 2 (map_ofNat φ 2).symm
  obtain ⟨N, hN⟩ : ∃ N,
      N = ((twistedBlockGrid w ιB (1 + Polynomial.X) R c hR hm).family S).total ⅟2 (sgn w) :=
    ⟨_, rfl⟩
  set a : {x // x ≠ c} := ⟨(diagram w (crossings w)).O.symm R, Ne.symm hO⟩
  have hua : φ (MvPolynomial.X ((diagram w (crossings w)).O.symm R)) = MvPolynomial.X a :=
    hφX a
  have hsq : N * N = (Polynomial.C (2 * (MvPolynomial.X a : MvPolynomial _ K) ^ 2) * Polynomial.X +
      Polynomial.C ((MvPolynomial.X a : MvPolynomial _ K) ^ 2) * Polynomial.X ^ 2) • 1 := by
    rw [hN, Family.total_mul_self, totalOmega_twistedBlockGrid w ιB _ R c hR hc hm S hO hX]
    refine congrArg (· • (1 : Matrix _ _ _)) ?_
    simp only [ιB, RingHom.comp_apply, map_mul, hφc, hua, map_zero, zero_mul, mul_zero, sub_zero,
      map_pow, map_ofNat]
    ring
  -- the constant coefficient is the cube
  have h0 : coeffMap N 0 = (h.model.matrix.map φ).vecMulLinear := by
    rw [coeffMap, hN, show (fun f : Polynomial (MvPolynomial {x // x ≠ c} K) => f.coeff 0) =
      Polynomial.evalRingHom 0 from funext fun f => Polynomial.coeff_zero_eq_eval_zero f,
      map_total_twistedBlockGrid,
      show (Polynomial.evalRingHom 0).comp ιB = φ from RingHom.ext fun P => by simp [ιB],
      show Polynomial.evalRingHom (0 : MvPolynomial {x // x ≠ c} K) (1 + Polynomial.X) = 1 by simp,
      total_twistedBlockGrid_one φ hR hO hX]
    rfl
  have hex := isExactMatrix_eval_of_page N _
    (fun i k hik => stateHeight_designedVertex_le _ _ i k (hN ▸ hik)) a s hsq (h0 ▸ hpage)
  -- the variables at zero, at the parameter `1 + s ε ^ 2`
  set Φ : Polynomial (MvPolynomial {x // x ≠ c} K) →+* LaurentSeries K :=
    Polynomial.eval₂RingHom ((HahnSeries.C : K →+* LaurentSeries K).comp
      MvPolynomial.constantCoeff) (HahnSeries.single 2 s) with hΦ
  have hζ : ∀ x, (Φ.comp ιB) (MvPolynomial.X x) = 0 := fun x => by
    by_cases hx : x = c
    · subst hx
      simp [ιB, hφc]
    · simp [hΦ, ιB, hφX ⟨x, hx⟩]
  let : Invertible (2 : LaurentSeries K) :=
    (Invertible.map (Φ.comp ιB) (2 : MvPolynomial (Fin (size w)) ℚ)).copy 2
      (map_ofNat (Φ.comp ιB) 2).symm
  rw [hN, map_total_twistedBlockGrid,
    show Φ (1 + Polynomial.X) = 1 + HahnSeries.single 2 s by simp [hΦ]] at hex
  have hω : ((twistedBlockGrid w (Φ.comp ιB) (1 + HahnSeries.single 2 s) R c hR
      hm).family S).totalOmega ⅟2 = 0 := by
    rw [totalOmega_twistedBlockGrid w _ _ R c hR hc hm S hO hX, map_mul, hζ, hζ c]
    ring
  have hval := isExactMatrix_value_of_total hω _ hex
  rw [value_twistedBlockGrid w _ _ R c hR hc hm S] at hval
  exact exists_twistedTildeVanishes_of_laurent (diagram w (crossings w)) hs S hO hX hζ hval e

end FloerLinks.Detection
