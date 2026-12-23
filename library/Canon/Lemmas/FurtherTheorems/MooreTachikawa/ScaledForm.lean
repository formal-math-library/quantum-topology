/-
Scalings of Poisson varieties and the weight of the symplectic form.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticForm
import Canon.Lemmas.DerivedGeometry.SingularSupport.Devissage.SmoothLocus
import Canon.Lemmas.ShortProofs.GoodLocus.OrbitMap
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# Scalings of the symplectic form

The varieties of Moore and Tachikawa have an action `ψ` of `ℂ^×` with `ψ_t^* ω = t⁻² ω` for their
symplectic form `ω`.  The library states this law for the Poisson bracket, which exists on singular
varieties too.  Here the two laws are compared.

## Main definitions

* `PoissonAlgebra.IsFormOn`: the symplectic form of a bracket on a basic open set.
* `PoissonAlgebra.IsPullbackForm`: the pullback of a form along an isomorphism.

## Main results

* `FurtherTheorems.MooreTachikawa.exists_scaling_iff_isPullbackForm`: an action of `ℂ^×` is a scaling
  exactly when it scales the symplectic form with weight `-2`.
-/

open KaehlerDifferential
open LaurentPolynomial (T)

noncomputable section

namespace PoissonAlgebra

section Conjugate

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

/-- The two-form `ω'` is the pullback of `ω` along the isomorphism of varieties that is `φ` on
functions: its value at fields `X'`, `Y'` is that of `ω` at the fields `X`, `Y` to which they
correspond. -/
def IsPullbackForm (φ : B ≃ₐ[ℂ] B') (ω : Derivation ℂ B B →ₗ[B] Derivation ℂ B B →ₗ[B] B)
    (ω' : Derivation ℂ B' B' →ₗ[B'] Derivation ℂ B' B' →ₗ[B'] B') : Prop :=
  ∀ X Y X' Y', (∀ b, X' (φ b) = φ (X b)) → (∀ b, Y' (φ b) = φ (Y b)) → ω' X' Y' = φ (ω X Y)

/-- Vector fields correspond along an isomorphism. -/
theorem exists_corresponding (φ : B ≃ₐ[ℂ] B') (X : Derivation ℂ B B) :
    ∃ X' : Derivation ℂ B' B', ∀ b, X' (φ b) = φ (X b) := by
  let f : B' →ₗ[ℂ] B' := φ.toLinearMap ∘ₗ (X : B →ₗ[ℂ] B) ∘ₗ φ.symm.toLinearMap
  have hf (b : B') : f b = φ (X (φ.symm b)) := rfl
  exact ⟨Derivation.mk' f fun a b => by simp [hf], fun b => (hf (φ b)).trans (by simp)⟩

/-- Vector fields correspond along an isomorphism, in the other direction. -/
theorem exists_corresponding_symm (φ : B ≃ₐ[ℂ] B') (X' : Derivation ℂ B' B') :
    ∃ X : Derivation ℂ B B, ∀ b, X' (φ b) = φ (X b) := by
  obtain ⟨X, hX⟩ := exists_corresponding φ.symm X'
  exact ⟨X, fun b => by simpa using congrArg φ (hX (φ b)).symm⟩

end Conjugate

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)

/-- The two-form `ω` on the vector fields over `D(f)` is the symplectic form of the bracket:
`ω(X, Y) = Y a` for each function `a` and its Hamiltonian field `X = {a, ·}`. -/
def IsFormOn (f : A) (ω : Derivation ℂ (Localization.Away f) (Localization.Away f)
    →ₗ[Localization.Away f] Derivation ℂ (Localization.Away f) (Localization.Away f)
    →ₗ[Localization.Away f] Localization.Away f) : Prop :=
  ∀ a X, (∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)) →
    ∀ Y, ω X Y = Y (algebraMap A _ a)

/-- A function has a Hamiltonian field on each basic open set. -/
theorem exists_hamiltonian (f a : A) : ∃ X : Derivation ℂ (Localization.Away f)
    (Localization.Away f), ∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b) := by
  have : Algebra.FormallyEtale A (Localization.Away f) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  exact ⟨linearMapEquivDerivation ℂ _ (P.cotangentPairing _ (D ℂ _ (algebraMap A _ a))),
    P.cotangentPairing_D _ a⟩

/-- On a smooth open set where the bracket is nondegenerate, the Hamiltonian fields generate the
vector fields. -/
theorem span_hamiltonian_eq_top [Algebra.FiniteType ℂ A] (f : A)
    [Algebra.Smooth ℂ (Localization.Away f)]
    (h : ∀ (m : Ideal A) [m.IsMaximal], f ∉ m → P.IsNondegenerateAt m) :
    Submodule.span (Localization.Away f) {X : Derivation ℂ (Localization.Away f)
      (Localization.Away f) | ∃ a, ∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)} =
        ⊤ := by
  let B := Localization.Away f
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  obtain ⟨ω, ⟨-, -, hb, hω⟩, -⟩ := (P.existsUnique_form_iff f).2 h
  refine eq_top_iff.2 fun X _ => ?_
  obtain ⟨x, hx⟩ := (Module.bijective_dual_eval B Ω[B⁄ℂ]).2
    ((linearMapEquivDerivation ℂ B).toLinearMap.dualMap (ω X))
  have hX (Y : Derivation ℂ B B) : ω X Y = Y.liftKaehlerDifferential x := by
    refine Eq.trans ?_ congr($hx Y.liftKaehlerDifferential).symm
    exact congrArg (ω X) ((linearMapEquivDerivation ℂ B).apply_symm_apply Y).symm
  have hxs : x ∈ Submodule.span B (Set.range fun a : A => D ℂ B (algebraMap A B a)) :=
    (span_D_algebraMap ℂ A B).ge trivial
  suffices ∃ Z ∈ Submodule.span B {X : Derivation ℂ B B |
      ∃ a, ∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)},
      ∀ Y, ω Z Y = Y.liftKaehlerDifferential x by
    obtain ⟨Z, hZ, h1⟩ := this
    rwa [hb.1 (LinearMap.ext fun Y => (hX Y).trans (h1 Y).symm)]
  clear hX hx
  induction hxs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨Z, hZ⟩ := P.exists_hamiltonian f a
    exact ⟨Z, Submodule.subset_span ⟨a, hZ⟩, fun Y =>
      (hω a Z hZ Y).trans (Y.liftKaehlerDifferential_comp_D _).symm⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Z, hZ, h1⟩ := hx
    obtain ⟨W, hW, h2⟩ := hy
    exact ⟨Z + W, add_mem hZ hW, fun Y => by simp [h1, h2]⟩
  | smul c x _ hx =>
    obtain ⟨Z, hZ, h1⟩ := hx
    exact ⟨c • Z, Submodule.smul_mem _ _ hZ, fun Y => by simp [h1]⟩

variable {P}

/-- An automorphism that scales the bracket scales the symplectic form. -/
theorem isPullbackForm_smul (hP : P.IsHolomorphicSymplecticVariety) {τ : A →ₐ[ℂ] A} {c : ℂ}
    (hτ : ∀ a b, c • τ (P.bracket a b) = P.bracket (τ a) (τ b)) {f g : A}
    [Algebra.Smooth ℂ (Localization.Away f)] {φ : Localization.Away f ≃ₐ[ℂ] Localization.Away g}
    (hφ : ∀ a, φ (algebraMap A _ a) = algebraMap A _ (τ a)) {ω ω'} (hω : P.IsFormOn f ω)
    (hω' : P.IsFormOn g ω') : IsPullbackForm φ ω (c • ω') := by
  have := hP.finiteType
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ A :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FormallyEtale A (Localization.Away f) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  intro X Y X' Y' hX hY
  have hs := (P.span_hamiltonian_eq_top f fun m hm hs => hP.nondegenerate m
    (Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ ⟨m, hm.isPrime⟩
      (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 ‹_› hs))).ge (Submodule.mem_top (x := X))
  have hsm {B : Type} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] (a : A) :
      algebraMap A B (c • a) = c • algebraMap A B a := map_smul (IsScalarTower.toAlgHom ℂ A B) c a
  -- fields that correspond to the same field agree
  have hext {X X' X'' : Derivation ℂ _ _} (h' : ∀ b, X' (φ b) = φ (X b))
      (h'' : ∀ b, X'' (φ b) = φ (X b)) : X' = X'' := Derivation.ext fun b => by
    obtain ⟨b, rfl⟩ := φ.surjective b
    rw [h', h'']
  induction hs using Submodule.span_induction generalizing X' with
  | mem X h =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨Z', hZ'⟩ := P.exists_hamiltonian g (τ a)
    obtain ⟨Z, hZ⟩ := exists_corresponding_symm φ Z'
    have h1 : Z = c • X := by
      refine (P.eq_linearMapEquivDerivation (a := c • a) fun b => φ.injective ?_).trans
        (P.eq_linearMapEquivDerivation (a := c • a) fun b => ?_).symm
      · rw [← hZ, hφ, hφ, hZ', ← hτ, ← map_smul τ, ← LinearMap.smul_apply, ← map_smul P.bracket]
      · rw [Derivation.smul_apply, ha, map_smul, LinearMap.smul_apply, hsm]
    have h2 : Z' = c • X' := hext hZ fun b => by
      rw [Derivation.smul_apply, hX, h1, Derivation.smul_apply, map_smul]
    calc (c • ω') X' Y' = ω' Z' Y' := by rw [h2]; simp
      _ = φ (ω X Y) := by rw [hω' (τ a) Z' hZ', ← hφ, hY, hω a X ha]
  | zero =>
    rw [hext (X := 0) (X'' := 0) hX fun b => by simp]
    simp
  | add X₁ X₂ _ _ h₁ h₂ =>
    obtain ⟨X₁', hX₁⟩ := exists_corresponding φ X₁
    obtain ⟨X₂', hX₂⟩ := exists_corresponding φ X₂
    rw [hext hX (X'' := X₁' + X₂') fun b => by simp [hX₁, hX₂]]
    simp only [map_add, LinearMap.add_apply, h₁ X₁' hX₁, h₂ X₂' hX₂]
  | smul r X _ h =>
    obtain ⟨X₀, hX₀⟩ := exists_corresponding φ X
    rw [hext hX (X'' := φ r • X₀) fun b => by simp [hX₀]]
    rw [map_smul, LinearMap.smul_apply, h X₀ hX₀, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, map_mul]

/-- An automorphism that scales the symplectic form scales the bracket. -/
theorem smul_bracket_of_isPullbackForm (hP : P.IsHolomorphicSymplecticVariety) {τ : A ≃ₐ[ℂ] A}
    {c : ℂ} (h : ∀ (f g : A) (_ : Algebra.Smooth ℂ (Localization.Away f))
      (φ : Localization.Away f ≃ₐ[ℂ] Localization.Away g),
      (∀ a, φ (algebraMap A _ a) = algebraMap A _ (τ a)) →
        ∀ ω ω', P.IsFormOn f ω → P.IsFormOn g ω' → IsPullbackForm φ ω (c • ω')) (a b : A) :
    c • τ (P.bracket a b) = P.bracket (τ a) (τ b) := by
  have := hP.finiteType
  have := hP.isReduced
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ A :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  suffices c • τ (P.bracket a b) - P.bracket (τ a) (τ b) ∈ nilradical A by
    rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at this
  rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro p hp
  have hp' : p.IsPrime := hp.1.1
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hle⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (Algebra.mem_smoothLocus_of_mem_minimalPrimes ℂ ⟨p, hp'⟩ hp) Algebra.isOpen_smoothLocus
  have hsm := Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hle
  let φ : Localization.Away (τ.symm g) ≃ₐ[ℂ] Localization.Away g :=
    IsLocalization.algEquivOfAlgEquiv (M := .powers (τ.symm g)) (T := .powers g) _ _ τ
      (by rw [Submonoid.map_powers, τ.apply_symm_apply])
  have hφ (x) : φ (algebraMap A _ x) = algebraMap A _ (τ x) :=
    IsLocalization.algEquivOfAlgEquiv_eq _ x
  have hsm' : Algebra.Smooth ℂ (Localization.Away (τ.symm g)) := .of_equiv φ.symm
  have hform := (P.isHolomorphicSymplecticVariety_iff.1 hP).2.2
  obtain ⟨ω, ⟨-, -, -, hω⟩, -⟩ := hform (τ.symm g) hsm'
  obtain ⟨ω', ⟨-, -, hb, hω'⟩, -⟩ := hform g hsm
  obtain ⟨X, hX⟩ := P.exists_hamiltonian (τ.symm g) a
  obtain ⟨X', hX'⟩ := exists_corresponding φ X
  obtain ⟨Z', hZ'⟩ := P.exists_hamiltonian g (τ a)
  have hZ : Z' = c • X' := hb.1 <| LinearMap.ext fun Y' => by
    obtain ⟨Y, hY⟩ := exists_corresponding_symm φ Y'
    have h1 := h _ g hsm' φ hφ ω ω' hω hω' X Y X' Y' hX' hY
    rw [hω a X hX, ← hY, hφ, ← hω' (τ a) Z' hZ'] at h1
    rw [← h1]
    simp
  have hz := hZ' (τ b)
  rw [hZ, Derivation.smul_apply, ← hφ, hX', hX, hφ] at hz
  have hz' : algebraMap A (Localization.Away g)
      (c • τ (P.bracket a b) - P.bracket (τ a) (τ b)) = 0 := by
    rw [map_sub, ← hz, sub_eq_zero]
    exact map_smul (IsScalarTower.toAlgHom ℂ A (Localization.Away g)) c _
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (.powers g) _ _).1 hz'
  exact (hp'.mem_or_mem (hn ▸ p.zero_mem)).resolve_left fun h1 => hg (hp'.mem_of_pow_mem n h1)

end PoissonAlgebra

namespace FurtherTheorems.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- **The scaling has weight `-2` on the symplectic form.**  An action `ψ` of `ℂ^×` on a holomorphic
symplectic variety scales the bracket as in `Scaling` exactly when `ψ_t^* ω = t⁻² ω` for the
symplectic form `ω` on the smooth locus.  The point `t` acts on functions through `ψ_{t⁻¹}`: it is
the isomorphism `φ` of the functions on an open set `D(f)` with those on its translate `D(g)`, and
the pullback of `ω` along this isomorphism is `t² ω`. -/
theorem exists_scaling_iff_isPullbackForm (hP : P.IsHolomorphicSymplecticVariety)
    {C : RightComodule ℂ (LaurentPolynomial ℂ) A} (hC : C.IsAlgebraCoaction) :
    (∃ s : Scaling P, s.coaction = C) ↔
      ∀ (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (f g : A) (_ : Algebra.Smooth ℂ (Localization.Away f))
        (φ : Localization.Away f ≃ₐ[ℂ] Localization.Away g),
        (∀ a, φ (algebraMap A _ a) = algebraMap A _ (hC.point t a)) →
          ∀ ω ω', P.IsFormOn f ω → P.IsFormOn g ω' →
            PoissonAlgebra.IsPullbackForm φ ω (t (T 2) • ω') := by
  have hpt (t x) : C.formAction (AlgHom.toLinearMap t) x = hC.point t x := (hC.point_apply t x).symm
  constructor
  · rintro ⟨s, rfl⟩ t f g _ φ hφ ω ω' hω hω'
    exact PoissonAlgebra.isPullbackForm_smul hP
      (fun a b => by simpa only [hpt] using s.scale_bracket t a b) hφ hω hω'
  · intro h
    refine ⟨⟨C, hC.coact_one, hC.coact_mul, fun t a b => ?_⟩, rfl⟩
    let γ : AffineGroup.Points ℂ (LaurentPolynomial ℂ) ℂ := .of t
    let τ : A ≃ₐ[ℂ] A := AlgEquiv.ofAlgHom (hC.point γ.hom) (hC.point γ⁻¹.hom)
      (by rw [← ShortProofs.GoodLocus.point_mul, mul_inv_cancel, ShortProofs.GoodLocus.point_one])
      (by rw [← ShortProofs.GoodLocus.point_mul, inv_mul_cancel, ShortProofs.GoodLocus.point_one])
    rw [hpt, hpt, hpt]
    exact PoissonAlgebra.smul_bracket_of_isPullbackForm hP (τ := τ) (h t) a b

end FurtherTheorems.MooreTachikawa
