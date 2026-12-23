/-
The functions on the orbit of a stable representation of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.UnitaryAverage
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The functions on a stable orbit

The endomorphisms of a `θ`-stable representation `x` of the doubled quiver are scalars, and the
orbit of `x` with the weight `∏ det ^ (-θ)` is closed, so that each function of `∏ GL_(d v)` that
scalars keep, such as an entry of `g_s` times an entry of `g_t⁻¹`, is a polynomial in the weight and
the entries of `g x g⁻¹`.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_scalar_of_commute`: the endomorphisms.
* `FurtherProofs.QuiverAzumaya.exists_orbit_polynomial`: the functions.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial ShortProofs.QuiverStability

open scoped nonZeroDivisors

universe u v w w'

/-- A finitely generated submodule of a domain over a smaller domain has a form that does not vanish
at a given nonzero generator. -/
theorem exists_linearMap_span {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [Algebra S R] [FaithfulSMul S R] {σ : Type*} [Finite σ] (g : σ → R) {s : σ} (hs : g s ≠ 0) :
    ∃ μ : Submodule.span S (Set.range g) →ₗ[S] S,
      μ ⟨g s, Submodule.subset_span ⟨s, rfl⟩⟩ ≠ 0 := by
  let K := FractionRing S
  let F := FractionRing R
  let _ : Algebra K F := FractionRing.liftAlgebra S F
  have hs' : algebraMap R F (g s) ≠ 0 := fun h =>
    hs (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero K hs'
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S⁰
    fun s => μ (algebraMap R F (g s))
  let ψ : Submodule.span S (Set.range g) →ₗ[S] K := (b : S) • (μ.restrictScalars S ∘ₗ
    (IsScalarTower.toAlgHom S R F).toLinearMap ∘ₗ Submodule.subtype _)
  have hψ : ∀ n, ψ n ∈ LinearMap.range (Algebra.linearMap S K) := by
    rintro ⟨n, hn⟩
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨s, rfl⟩ := hn
      obtain ⟨t, ht⟩ := hb s
      exact ⟨t, ht⟩
    | zero => exact (map_zero ψ).symm ▸ zero_mem _
    | add m n hm hn h₁ h₂ => exact (map_add ψ ⟨m, hm⟩ ⟨n, hn⟩).symm ▸ add_mem h₁ h₂
    | smul c n hn h => exact (map_smul ψ c ⟨n, hn⟩).symm ▸ Submodule.smul_mem _ c h
  let e := LinearEquiv.ofInjective (Algebra.linearMap S K) (IsFractionRing.injective S K)
  refine ⟨e.symm.toLinearMap ∘ₗ ψ.codRestrict _ hψ, fun h => hμ ?_⟩
  have h1 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff e.symm).1 h)
  have h2 : (b : S) • μ (algebraMap R F (g s)) = 0 := h1
  exact (smul_eq_zero.1 h2).resolve_left (nonZeroDivisors.coe_ne_zero b)

/-- Matrices over a larger domain that carry one representation to another give such matrices over
the domain itself. -/
theorem exists_intertwiner {Q : SourceTargetQuiver.{u, v}} [Finite Q.I₀] {d : Q.I₀ → ℕ} {S : Type w}
    {R : Type w'} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
    [FaithfulSMul S R]
    {x y : Q.Entry d → S} (G : VertexMatrices Q d R)
    (hG : ∀ a, G (Q.doubledSource a) * arrowMatrix (algebraMap S R ∘ x) a =
      arrowMatrix (algebraMap S R ∘ y) a * G (Q.doubledTarget a)) {t : Q.I₀} {k l : Fin (d t)}
    (hkl : G t k l ≠ 0) :
    ∃ h : VertexMatrices Q d S, h t k l ≠ 0 ∧ ∀ a, h (Q.doubledSource a) * arrowMatrix x a =
      arrowMatrix y a * h (Q.doubledTarget a) := by
  obtain ⟨μ, hμ⟩ := exists_linearMap_span (S := S) (fun p : BasisEntry Q d => G p.1 p.2.1 p.2.2)
    (s := ⟨t, k, l⟩) hkl
  refine ⟨fun v => Matrix.of fun i j => μ ⟨G v i j, Submodule.subset_span ⟨⟨v, i, j⟩, rfl⟩⟩, hμ,
    fun a => Matrix.ext fun i j => ?_⟩
  have e := congrFun (congrFun (hG a) i) j
  simp only [Matrix.mul_apply, arrowMatrix, Matrix.of_apply, Function.comp_apply] at e ⊢
  simp only [mul_comm _ (x _), ← smul_eq_mul, ← map_smul, ← map_sum]
  refine congrArg μ (Subtype.ext ?_)
  simpa [Algebra.smul_def, mul_comm] using e

section Orbit

variable {Q : SourceTargetQuiver.{u, v}} [Fintype Q.I₀] {d : Q.I₀ → ℕ}

/-- A function on `GL_d` times an affine space that vanishes at all points is zero. -/
theorem BasisRing.eq_zero_of_forall_point {τ : Type w} {r : BasisRing Q d τ}
    (h : ∀ ε : BasisRing Q d τ →ₐ[ℂ] ℂ, ε r = 0) : r = 0 := by
  obtain ⟨⟨P, m⟩, hP⟩ := IsLocalization.surj (Submonoid.powers (genericDet Q d τ)) r
  have hzero : P * genericDet Q d τ = 0 := MvPolynomial.funext fun y => by
    rw [map_zero, map_mul]
    by_cases hy : eval y (genericDet Q d τ) = 0
    · rw [hy, mul_zero]
    · let f : MvPolynomial (BasisEntry Q d ⊕ τ) ℂ →ₐ[ℂ] ℂ := aeval y
      have hf : ∀ p : Submonoid.powers (genericDet Q d τ), IsUnit (f p) := by
        rintro ⟨_, n, rfl⟩
        rw [map_pow]
        exact (isUnit_iff_ne_zero.2 hy).pow n
      have h1 := h (IsLocalization.liftAlgHom (M := Submonoid.powers (genericDet Q d τ))
        (f := f) hf)
      have h2 := congrArg (IsLocalization.liftAlgHom (M := Submonoid.powers (genericDet Q d τ))
        (f := f) hf) hP
      rw [map_mul, h1, zero_mul] at h2
      have h3 : f P = 0 := by
        rw [h2, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
        rfl
      have h4 : eval y P = 0 := h3
      rw [h4, zero_mul]
  have hP0 : P = 0 := (mul_eq_zero.1 hzero).resolve_right genericDet_ne_zero
  rw [hP0, map_zero] at hP
  exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 hP

/-- Scalars do not change the weight. -/
theorem weightUnit_eq_of_smul {R : Type w} [CommRing R] {θ : Q.I₀ → ℤ}
    (hθ : ∑ v, θ v * (d v : ℤ) = 0) (c : Rˣ) {g h : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ}
    (hgh : ∀ v, (g v).val = (c : R) • (h v).val) : weightUnit θ g = weightUnit θ h := by
  have hdet : ∀ v, Units.map Matrix.detMonoidHom (g v) =
      c ^ (d v : ℤ) * Units.map Matrix.detMonoidHom (h v) := fun v => Units.ext <| by
    change (g v).val.det = _
    rw [hgh, Matrix.det_smul, Fintype.card_fin, zpow_natCast]
    rfl
  simp only [weightUnit, hdet, mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul]
  rw [prod_zpow_eq_zpow_sum, show ∑ v, (d v : ℤ) * -θ v = 0 by
    simpa [mul_comm] using hθ, zpow_zero, one_mul]

/-- The point of the orbit of `y` at the bases `g`, with its weight. -/
def orbitPoint {R : Type w} [CommRing R] (θ : Q.I₀ → ℤ) (y : Q.Entry d → R)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) : Option (Q.Entry d) → R :=
  fun o => o.elim (weightUnit θ g : R) (changeBasis g y)

/-- Ring homomorphisms carry points of orbits to such points. -/
theorem map_orbitPoint {R : Type w} {R' : Type w'} [CommRing R] [CommRing R'] (φ : R →+* R')
    (θ : Q.I₀ → ℤ) (y : Q.Entry d → R) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) :
    φ ∘ orbitPoint θ y g =
      orbitPoint θ (φ ∘ y) fun v => Units.map φ.mapMatrix.toMonoidHom (g v) := funext fun o => by
  cases o with
  | none => exact congrArg Units.val (map_weightUnit φ θ g)
  | some e => exact congrFun (map_changeBasis φ g y) e

/-- The polynomials translated by bases `g`. -/
def translate (θ : Q.I₀ → ℤ) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) :
    MvPolynomial (Option (Q.Entry d)) ℂ →ₐ[ℂ] MvPolynomial (Option (Q.Entry d)) ℂ :=
  aeval fun o => o.elim (C (weightUnit θ g : ℂ) * X none)
    (changeBasis (fun v => Units.map
      (C : ℂ →+* MvPolynomial (Option (Q.Entry d)) ℂ).mapMatrix.toMonoidHom (g v)) (X ∘ some))

/-- The values of a translated polynomial on the orbit. -/
theorem eval_translate (θ : Q.I₀ → ℤ) (g k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    (y : Q.Entry d → ℂ) (P : MvPolynomial (Option (Q.Entry d)) ℂ) :
    eval (orbitPoint θ y k) (translate θ g P) = eval (orbitPoint θ y fun v => g v * k v) P := by
  have h : (aeval (orbitPoint θ y k)).comp (translate θ g) =
      aeval (R := ℂ) (orbitPoint θ y fun v => g v * k v) := MvPolynomial.algHom_ext fun o => by
    rw [AlgHom.comp_apply, translate, aeval_X, aeval_X]
    cases o with
    | none =>
      change aeval (orbitPoint θ y k) (C (weightUnit θ g : ℂ) * X none) =
        ((weightUnit θ fun v => g v * k v : ℂˣ) : ℂ)
      rw [map_mul, aeval_C, aeval_X, weightUnit_mul, Units.val_mul]
      rfl
    | some e =>
      refine (congrFun (map_changeBasis (aeval (orbitPoint θ y k) :
        MvPolynomial (Option (Q.Entry d)) ℂ →ₐ[ℂ] ℂ).toRingHom _ _) e).trans ?_
      change _ = changeBasis (fun v => g v * k v) y e
      rw [changeBasis_mul]
      refine congrFun (congrArg₂ changeBasis (funext fun v => Units.ext (Matrix.ext fun i j => ?_))
        (funext fun e => ?_)) e
      · exact aeval_C _ _
      · exact aeval_X _ _
  exact AlgHom.congr_fun h P

end Orbit

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}

/-- **The endomorphisms of a stable representation are scalars.** -/
theorem exists_scalar_of_commute (hx : FramedCoordinateRing.IsStablePoint θ x)
    (h : VertexMatrices Q d ℂ)
    (hh : ∀ a, h (Q.doubledSource a) * arrowMatrix (coordinates x) a =
      arrowMatrix (coordinates x) a * h (Q.doubledTarget a)) :
    ∃ c : ℂ, ∀ v, h v = c • (1 : Matrix _ _ ℂ) := by
  obtain ⟨hθ, ⟨w, hw⟩, hst⟩ := hx
  have : Nonempty (Fin (d w)) := ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.vecMulLinear (h w))
  obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  -- the endomorphism `h - c` has a kernel at `w`
  let g : ∀ v, (Fin (d v) → ℂ) →ₗ[ℂ] (Fin (d v) → ℂ) := fun v =>
    Matrix.vecMulLinear (h v - c • 1)
  have hg : ∀ v y, g v y = y ᵥ* h v - c • y := fun v y => by
    simp [g]
  have hcomm : ∀ a y, g (Q.doubledTarget a) (y ᵥ* arrowMatrix (coordinates x) a) =
      g (Q.doubledSource a) y ᵥ* arrowMatrix (coordinates x) a := fun a y => by
    rw [hg, hg, Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hh,
      Matrix.smul_vecMul]
  have hker : LinearMap.ker (g w) ≠ ⊥ := fun hb => hu0 <| by
    have : u ∈ LinearMap.ker (g w) := by
      rw [LinearMap.mem_ker, hg, sub_eq_zero]
      exact Module.End.mem_eigenspace_iff.1 hu
    rwa [hb, Submodule.mem_bot] at this
  suffices hall : ∀ v, LinearMap.ker (g v) = ⊤ from fun v => by
    have h0 : h v - c • 1 = 0 := Matrix.ext fun i j => by
      have := congrFun (LinearMap.congr_fun (LinearMap.ker_eq_top.1 (hall v)) (Pi.single i 1)) j
      simpa [g, Matrix.single_one_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    exact sub_eq_zero.1 h0
  by_contra! hne
  obtain ⟨v, hv⟩ := hne
  have h1 := hst (fun v => LinearMap.ker (g v)) (fun a y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    exact (hcomm a y).trans (by rw [hy, Matrix.zero_vecMul])) ⟨w, hker⟩ ⟨v, hv⟩
  have h2 := hst (fun v => LinearMap.range (g v)) (fun a y hy => by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z ᵥ* arrowMatrix (coordinates x) a, hcomm a z⟩)
    ⟨v, fun hb => hv (LinearMap.ker_eq_top.2 (LinearMap.range_eq_bot.1 hb))⟩
    ⟨w, fun ht => hker (LinearMap.ker_eq_bot_iff_range_eq_top.2 ht)⟩
  have h3 : ∀ v, (Module.finrank ℂ (LinearMap.range (g v)) : ℤ) +
      Module.finrank ℂ (LinearMap.ker (g v)) = d v := fun v => by
    have := LinearMap.finrank_range_add_finrank_ker (g v)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact_mod_cast this
  have h4 := add_neg h2 h1
  rw [← Finset.sum_add_distrib] at h4
  simp only [← mul_add, h3, hθ, lt_self_iff_false] at h4

/-- The endomorphisms of a stable representation over a larger ring are scalars. -/
theorem exists_scalar_of_commute_map (hx : FramedCoordinateRing.IsStablePoint θ x) {F : Type w}
    [CommRing F] [Algebra ℂ F] (h : VertexMatrices Q d F)
    (hh : ∀ a, h (Q.doubledSource a) * arrowMatrix (algebraMap ℂ F ∘ coordinates x) a =
      arrowMatrix (algebraMap ℂ F ∘ coordinates x) a * h (Q.doubledTarget a)) :
    ∃ c : F, ∀ v, h v = c • (1 : Matrix _ _ F) := by
  have key : ∀ μ : F →ₗ[ℂ] ℂ, ∃ c : ℂ, ∀ v, (h v).map μ = c • (1 : Matrix _ _ ℂ) := fun μ => by
    refine exists_scalar_of_commute hx (fun v => (h v).map μ) fun a => Matrix.ext fun i j => ?_
    have e := congrArg μ (congrFun (congrFun (hh a) i) j)
    simp only [Matrix.mul_apply, map_sum, arrowMatrix, Matrix.of_apply, Function.comp_apply,
      ← Algebra.smul_def, ← Algebra.commutes, map_smul, smul_eq_mul] at e
    simpa [Matrix.mul_apply, arrowMatrix, mul_comm] using e
  obtain ⟨w, hw⟩ := hx.2.1
  let o : Fin (d w) := ⟨0, Nat.pos_of_ne_zero hw⟩
  refine ⟨h w o o, fun v => Matrix.ext fun i j => ?_⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun μ => ?_)
  obtain ⟨c, hc⟩ := key μ
  have h1 := congrFun (congrFun (hc v) i) j
  have h2 := congrFun (congrFun (hc w) o) o
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 h2 ⊢
  rw [map_sub, h1]
  split_ifs with hij
  · rw [mul_one, mul_one, h2, if_pos trivial, mul_one, sub_self]
  · rw [mul_zero, mul_zero, map_zero, sub_self]

omit [DecidableEq Q.I₀] [Fintype Q.I₁] in
/-- The values at given bases of the polynomials in the generic point of an orbit. -/
theorem eval_genericPoint (y : Q.Entry d → ℂ) {g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ}
    {ε : BasisRing Q d PEmpty.{1} →ₐ[ℂ] ℂ}
    (hε : ∀ v, Units.map
      (ε.toRingHom.mapMatrix : Matrix (Fin (d v)) (Fin (d v)) _ →+* _).toMonoidHom
        (genericBasis PEmpty.{1} v) = g v) (P : MvPolynomial (Option (Q.Entry d)) ℂ) :
    ε (aeval (orbitPoint θ (algebraMap ℂ _ ∘ y) (genericBasis PEmpty.{1})) P) =
      eval (orbitPoint θ y g) P := by
  have h := map_orbitPoint ε.toRingHom θ (algebraMap ℂ _ ∘ y) (genericBasis PEmpty.{1})
  rw [funext hε, show ε.toRingHom ∘ algebraMap ℂ _ ∘ y = y from
    funext fun e => ε.commutes (y e)] at h
  rw [← h, ← coe_aeval_eq_eval]
  exact comp_aeval_apply (f := orbitPoint θ (algebraMap ℂ _ ∘ y) (genericBasis PEmpty.{1})) ε P

/-- **The functions on a stable orbit are quotients of polynomials**: one polynomial, not zero on
the orbit, carries all entries of `g_s` times entries of `g_t⁻¹` in given column and row to
polynomials. -/
theorem exists_multiplier (hx : FramedCoordinateRing.IsStablePoint θ x) (s t : Q.I₀) (j : Fin (d s))
    (k : Fin (d t)) :
    ∃ P₀ : MvPolynomial (Option (Q.Entry d)) ℂ,
      (∃ g, eval (orbitPoint θ (coordinates x) g) P₀ ≠ 0) ∧ ∀ i l,
        ∃ P : MvPolynomial (Option (Q.Entry d)) ℂ, ∀ g, eval (orbitPoint θ (coordinates x) g) P =
          eval (orbitPoint θ (coordinates x) g) P₀ * ((g s).val i j * (g t)⁻¹.val k l) := by
  let R := BasisRing Q d PEmpty.{1}
  let G : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ := fun v => genericBasis PEmpty.{1} v
  let z : Option (Q.Entry d) → R := orbitPoint θ (algebraMap ℂ R ∘ coordinates x) G
  let S : Subalgebra ℂ R := (aeval z : _ →ₐ[ℂ] R).range
  obtain ⟨k', hk'⟩ : ∃ k', (G t).val k k' ≠ 0 := by
    by_contra! h
    have h1 := congrFun (congrFun (G t).mul_inv k) k
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun k' _ => by rw [h k', zero_mul],
      Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  obtain ⟨h, hh, hx'⟩ := exists_intertwiner (S := S) (x := algebraMap ℂ S ∘ coordinates x)
    (y := fun e => ⟨z (some e), X (some e), aeval_X _ _⟩) (fun v => (G v).val) (fun a => by
      change (G (Q.doubledSource a)).val * arrowMatrix (algebraMap ℂ R ∘ coordinates x) a =
        (G (Q.doubledSource a)).val * arrowMatrix (algebraMap ℂ R ∘ coordinates x) a *
          (G (Q.doubledTarget a))⁻¹.val * (G (Q.doubledTarget a)).val
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]) hk'
  let H : VertexMatrices Q d R := fun v => (h v).map S.val
  let xR : Q.Entry d → R := algebraMap ℂ R ∘ coordinates x
  have hH : ∀ a, H (Q.doubledSource a) * arrowMatrix xR a =
      (G (Q.doubledSource a)).val * arrowMatrix xR a * (G (Q.doubledTarget a))⁻¹.val *
        H (Q.doubledTarget a) := fun a => by
    have e := congrArg (fun M => Matrix.map M S.val) (hx' a)
    simp only [Matrix.map_mul] at e
    exact e
  obtain ⟨c, hc⟩ := exists_scalar_of_commute_map hx (fun v => (G v)⁻¹.val * H v) fun a => by
    rw [Matrix.mul_assoc, hH, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (G _)⁻¹.val,
      Units.inv_mul, Matrix.one_mul]
  have hc' : ∀ v, H v = c • (G v).val := fun v => by
    rw [← Matrix.one_mul (H v), ← Units.mul_inv (G v), Matrix.mul_assoc, hc, Matrix.mul_smul,
      Matrix.mul_one]
  have hc0 : c ≠ 0 := fun h0 => hh <| Subtype.ext <| by
    have := congrFun (congrFun (hc' t) k) k'
    rwa [h0, zero_smul] at this
  have hadj : c • (H t).adjugate = (H t).det • (G t)⁻¹.val := by
    rw [← Matrix.mul_one (c • (H t).adjugate), ← Units.mul_inv (G t), ← Matrix.mul_assoc,
      Matrix.smul_mul, ← Matrix.mul_smul, ← hc', Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul]
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, aeval z P₀ = (H t).det := by
    obtain ⟨P₀, hP₀⟩ := (h t).det.2
    exact ⟨P₀, hP₀.trans (S.val.map_det (h t))⟩
  refine ⟨P₀, ?_, fun i l => ?_⟩
  · by_contra! h0
    have h1 : (H t).det = 0 := BasisRing.eq_zero_of_forall_point fun ε => by
      rw [← hP₀]
      exact (eval_genericPoint (coordinates x) (fun v => rfl) P₀).trans (h0 _)
    rw [hc', Matrix.det_smul] at h1
    exact mul_ne_zero (pow_ne_zero _ hc0)
      ((Matrix.isUnit_iff_isUnit_det _).1 (G t).isUnit).ne_zero h1
  · obtain ⟨P, hP⟩ := (h s i j * (h t).adjugate k l).2
    refine ⟨P, fun g => ?_⟩
    obtain ⟨ε, hε, -⟩ := exists_evaluation (Q := Q) (d := d) (τ := PEmpty.{1}) g PEmpty.elim
    have hP' : aeval z P = H s i j * (H t).adjugate k l := by
      refine hP.trans (congrArg (H s i j * ·) ?_)
      exact congrFun (congrFun (S.val.map_adjugate (h t)) k) l
    have hadj' : c * (H t).adjugate k l = (H t).det * (G t)⁻¹.val k l :=
      congrFun (congrFun hadj k) l
    have e : aeval z P = aeval z P₀ * ((G s).val i j * (G t)⁻¹.val k l) := by
      rw [hP', hP₀, hc' s, Matrix.smul_apply, smul_eq_mul]
      linear_combination (G s).val i j * hadj'
    rw [← eval_genericPoint _ hε, ← eval_genericPoint _ hε]
    refine (congrArg ε e).trans ?_
    rw [map_mul, map_mul, ← hε s, ← hε t]
    rfl

/-- **A point of a valuation ring on a stable orbit**: if a point of the orbit over a larger field
lies in a valuation ring, some complex point of the orbit kills all polynomials whose values lie in
the maximal ideal. -/
theorem exists_orbitPoint_of_valuationSubring (hx : FramedCoordinateRing.IsStablePoint θ x)
    {F : Type w} [Field F] [Algebra ℂ F] (O : ValuationSubring F)
    (hO : ∀ c : ℂ, algebraMap ℂ F c ∈ O) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ)
    (hg : ∀ o, orbitPoint θ (algebraMap ℂ F ∘ coordinates x) g o ∈ O) :
    ∃ k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ, ∀ P : MvPolynomial (Option (Q.Entry d)) ℂ,
      aeval (orbitPoint θ (algebraMap ℂ F ∘ coordinates x) g) P ∈ O.nonunits →
        eval (orbitPoint θ (coordinates x) k) P = 0 := by
  obtain ⟨-, k, hk⟩ := exists_integral_basis O hO hx.1 ((isStablePoint_iff θ x).1 hx).2.2 g
    (fun e => hg (some e)) ((O.valuation_le_one_iff _).2 (hg none))
  let kF : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (ofIntegral O).toMonoidHom (k v)
  let xF : Q.Entry d → F := algebraMap ℂ F ∘ coordinates x
  -- the two bases differ by a scalar
  have hk' : ∀ a, (g (Q.doubledSource a)).val * arrowMatrix xF a * (g (Q.doubledTarget a))⁻¹.val =
      (kF (Q.doubledSource a)).val * arrowMatrix xF a * (kF (Q.doubledTarget a))⁻¹.val := fun a =>
    congrArg (fun y => arrowMatrix y a) hk
  obtain ⟨c, hc⟩ := exists_scalar_of_commute_map hx (fun v => (kF v)⁻¹.val * (g v).val) fun a => by
    change _ * arrowMatrix xF a = arrowMatrix xF a * _
    calc _ = (kF (Q.doubledSource a))⁻¹.val * ((g (Q.doubledSource a)).val * arrowMatrix xF a *
          (g (Q.doubledTarget a))⁻¹.val) * (g (Q.doubledTarget a)).val := by
          simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      _ = _ := by
          rw [hk']
          simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hc' : ∀ v, (g v).val = c • (kF v).val := fun v => by
    rw [← Matrix.one_mul (g v).val, ← Units.mul_inv (kF v), Matrix.mul_assoc, hc, Matrix.mul_smul,
      Matrix.mul_one]
  have hc0 : c ≠ 0 := fun h0 => by
    obtain ⟨w, hw⟩ := hx.2.1
    have : Nonempty (Fin (d w)) := ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    exact (g w).ne_zero (by rw [hc', h0, zero_smul])
  have hgk : orbitPoint θ xF g = orbitPoint θ xF kF := funext fun o => by
    cases o with
    | none => exact congrArg Units.val (weightUnit_eq_of_smul hx.1 (Units.mk0 c hc0) hc')
    | some e => exact congrFun hk e
  let T : Set F := Set.range (fun p : BasisEntry Q d => ((k p.1).val p.2.1 p.2.2 : F)) ∪
    Set.range (fun p : BasisEntry Q d => ((k p.1)⁻¹.val p.2.1 p.2.2 : F))
  obtain ⟨ε, hε⟩ := exists_point_of_valuationSubring O hO T
    ((Set.finite_range _).union (Set.finite_range _)) (by
      rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> exact SetLike.coe_mem _)
  let val : Algebra.adjoin ℂ T →+* F := (Algebra.adjoin ℂ T).val.toRingHom
  let kA : VertexMatrices Q d (Algebra.adjoin ℂ T) := fun v => Matrix.of fun i j =>
    ⟨((k v).val i j : F), Algebra.subset_adjoin (.inl ⟨⟨v, i, j⟩, rfl⟩)⟩
  let kA' : VertexMatrices Q d (Algebra.adjoin ℂ T) := fun v => Matrix.of fun i j =>
    ⟨((k v)⁻¹.val i j : F), Algebra.subset_adjoin (.inr ⟨⟨v, i, j⟩, rfl⟩)⟩
  have hval : ∀ v, (kA v).map val = (kF v).val := fun v => rfl
  have hval' : ∀ v, (kA' v).map val = (kF v)⁻¹.val := fun v => rfl
  let kU : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) (Algebra.adjoin ℂ T))ˣ := fun v =>
    ⟨kA v, kA' v, Matrix.map_injective Subtype.val_injective (by
      change Matrix.map _ val = Matrix.map _ val
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hval, hval', Units.mul_inv]),
    Matrix.map_injective Subtype.val_injective (by
      change Matrix.map _ val = Matrix.map _ val
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hval, hval', Units.inv_mul])⟩
  let k₀ : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ := fun v =>
    Units.map (ε.toRingHom.mapMatrix : Matrix (Fin (d v)) (Fin (d v)) _ →+* _).toMonoidHom (kU v)
  refine ⟨k₀, fun P hP => ?_⟩
  let p : Option (Q.Entry d) → Algebra.adjoin ℂ T :=
    orbitPoint θ (algebraMap ℂ _ ∘ coordinates x) kU
  have hp : val ∘ p = orbitPoint θ xF g := by
    rw [hgk, map_orbitPoint]
    exact congrArg (orbitPoint θ xF) (funext fun v => Units.ext (hval v))
  have hp' : (ε : Algebra.adjoin ℂ T → ℂ) ∘ p = orbitPoint θ (coordinates x) k₀ :=
    (map_orbitPoint ε.toRingHom θ _ kU).trans
      (congrArg (orbitPoint θ · k₀) (funext fun e => ε.commutes _))
  have h : ε (aeval p P) = 0 := hε _ <| by
    have e : (Algebra.adjoin ℂ T).val (aeval p P) = aeval (val ∘ p) P :=
      comp_aeval_apply (f := p) (Algebra.adjoin ℂ T).val P
    rw [hp] at e
    rw [← e] at hP
    exact hP
  rw [← hp', ← coe_aeval_eq_eval, ← h]
  exact (comp_aeval_apply (f := p) ε P).symm

/-- **The functions on a stable orbit are polynomials**: an entry of `g_s` times an entry of `g_t⁻¹`
is a polynomial in the entries of `g x g⁻¹` and the weight `∏ det ^ (-θ)` of `g`. -/
theorem exists_orbit_polynomial (hx : FramedCoordinateRing.IsStablePoint θ x) (s t : Q.I₀)
    (i j : Fin (d s)) (k l : Fin (d t)) :
    ∃ P : MvPolynomial (Option (Q.Entry d)) ℂ, ∀ g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ,
      eval (fun o => o.elim (weightUnit θ g : ℂ) (changeBasis g (coordinates x))) P =
        (g s).val i j * (g t)⁻¹.val k l := by
  let R := BasisRing Q d PEmpty.{1}
  let F := FractionRing R
  let gF : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (algebraMap R F).mapMatrix.toMonoidHom (genericBasis PEmpty.{1} v)
  let z : Option (Q.Entry d) → F := orbitPoint θ (algebraMap ℂ F ∘ coordinates x) gF
  let J : Ideal (MvPolynomial (Option (Q.Entry d)) ℂ) :=
    { carrier := {P | ∀ i l, ∃ P' : MvPolynomial (Option (Q.Entry d)) ℂ, ∀ g,
        eval (orbitPoint θ (coordinates x) g) P' =
          eval (orbitPoint θ (coordinates x) g) P * ((g s).val i j * (g t)⁻¹.val k l)}
      zero_mem' := fun i l => ⟨0, fun g => by simp⟩
      add_mem' := fun {P P'} hP hP' i l => by
        obtain ⟨A, hA⟩ := hP i l
        obtain ⟨B, hB⟩ := hP' i l
        exact ⟨A + B, fun g => by rw [map_add, map_add, hA, hB, add_mul]⟩
      smul_mem' := fun c P hP i l => by
        obtain ⟨A, hA⟩ := hP i l
        exact ⟨c * A, fun g => by rw [smul_eq_mul, map_mul, map_mul, hA, mul_assoc]⟩ }
  by_cases hJ : ∃ P ∈ J, aeval z P = 1
  · obtain ⟨P, hP, hP1⟩ := hJ
    obtain ⟨P', hP'⟩ := hP i l
    refine ⟨P', fun g => (hP' g).trans ?_⟩
    obtain ⟨ε, hε, -⟩ := exists_evaluation (Q := Q) (d := d) (τ := PEmpty.{1}) g PEmpty.elim
    let zR : Option (Q.Entry d) → R :=
      orbitPoint θ (algebraMap ℂ R ∘ coordinates x) (genericBasis PEmpty.{1})
    have hz : algebraMap R F ∘ zR = z := (map_orbitPoint (algebraMap R F) θ _ _).trans
      (congrArg (orbitPoint θ · gF) (funext fun e => (IsScalarTower.algebraMap_apply ℂ R F _).symm))
    have hR : aeval zR P = 1 := IsFractionRing.injective R F <| by
      rw [map_one, ← hP1, ← hz]
      exact (aeval_algebraMap_apply F zR P).symm
    rw [← eval_genericPoint _ hε, hR, map_one, one_mul]
  push Not at hJ
  obtain ⟨O, hOC, hzO, hO⟩ := exists_valuationSubring_of_image z J hJ
  obtain ⟨k₀, hk₀⟩ := exists_orbitPoint_of_valuationSubring hx O hOC gF hzO
  obtain ⟨P₀, ⟨g₁, hg₁⟩, hP₀⟩ := exists_multiplier hx s t j k
  refine (hg₁ ?_).elim
  have h := hk₀ (translate θ (fun v => g₁ v * (k₀ v)⁻¹) P₀) (hO _ ?_)
  · rw [eval_translate] at h
    simpa using h
  · intro i l
    choose A hA using hP₀
    let h : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ := fun v => g₁ v * (k₀ v)⁻¹
    refine ⟨∑ i', ∑ l', C ((h s)⁻¹.val i i' * (h t).val l' l) * translate θ h (A i' l'),
      fun g => ?_⟩
    have h₁ : (g s).val i j = ∑ i', (h s)⁻¹.val i i' * (h s * g s).val i' j := by
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel_left]
    have h₂ : (g t)⁻¹.val k l = ∑ l', (h t * g t)⁻¹.val k l' * (h t).val l' l := by
      rw [← Matrix.mul_apply, ← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    simp only [map_sum, map_mul, eval_C, eval_translate, hA]
    rw [h₁, h₂, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring

end FurtherProofs.QuiverAzumaya

end
