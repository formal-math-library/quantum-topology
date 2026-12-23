/-
The hat complex and the complex `CF⁻` of a model of the symmetric product under a biholomorphism
of the model.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The Floer complexes under a biholomorphism of the model

Let `q : S^d → X` and `q' : S^d → X'` be two models of the symmetric product of a Riemann
surface, and let `Ψ` be a biholomorphism of `X` onto `X'` with `Ψ ∘ q = q'` that carries a path
`J` of almost complex structures on `X` to a path `J'` on `X'`.  Then `Ψ` matches the
generators, the classes of Whitney disks with their Maslov indices and multiplicities, and the
moduli spaces of holomorphic disks of the two models; so the differentials of the two models
are conjugate, and the hat homologies are isomorphic.  The complexes of a Heegaard diagram do
not depend on the model in which they are computed.

## Main results

* `HeegaardFloer.ComplexTransport.linearCombination_domLCongr`: a family of sums over generators,
  reindexed along a bijection of the generators, is conjugate to the family.
* `HeegaardFloer.ComplexTransport.nonempty_differentialHomology_equiv`: conjugate endomorphisms
  have isomorphic homology.
* `HeegaardFloer.ComplexTransport.generatorEquiv`: the bijection of the generators.
* `HeegaardFloer.ComplexTransport.hasClassMultiplicity_classEquiv_iff`: matching classes have the
  same multiplicities.
* `HeegaardFloer.ComplexTransport.diskCount_classEquiv`: the counts of holomorphic disks agree.
* `HeegaardFloer.ComplexTransport.nonempty_hatFloerHomology_model_equiv`: the hat homologies of
  the two models are isomorphic.
* `HeegaardFloer.ComplexTransport.minusDifferential_model_domLCongr`: the differentials `∂⁻` of
  the two models are conjugate.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer
namespace ComplexTransport

section Algebra

variable {R : Type*} [Semiring R] {G G' : Type*}

/-- A sum of multiples of generators, reindexed along a bijection of the generators. -/
theorem domLCongr_finsum_single (e : G ≃ G') (f : G → R) :
    (Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] (G' →₀ R)) (∑ᶠ y, Finsupp.single y (f y)) =
      ∑ᶠ y', Finsupp.single y' (f (e.symm y')) := by
  have h1 := AddMonoidHom.map_finsum_of_injective
    (((Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] (G' →₀ R)) : (G →₀ R) →ₗ[R] (G' →₀ R)) :
      (G →₀ R) →+ (G' →₀ R))
    (Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] (G' →₀ R)).injective
    (fun y => Finsupp.single y (f y))
  refine h1.trans ?_
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun y => ?_
  simp

/-- The endomorphism of the free module on a set of generators that sends a generator `x` to the
sum of the `c x y · y` is carried, by a bijection `e` of the generators, to the endomorphism
given by the coefficients `c' (e x) (e y) = c x y`. -/
theorem linearCombination_domLCongr (e : G ≃ G') {c : G → G → R} {c' : G' → G' → R}
    (h : ∀ x y, c' (e x) (e y) = c x y) (v : G →₀ R) :
    Finsupp.linearCombination R (fun x' => ∑ᶠ y', Finsupp.single y' (c' x' y'))
        ((Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] (G' →₀ R)) v) =
      (Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] (G' →₀ R))
        (Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y (c x y)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single x r =>
    rw [Finsupp.domLCongr_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, domLCongr_finsum_single]
    congr 1
    refine finsum_congr fun y' => ?_
    rw [← h, e.apply_symm_apply]

end Algebra

section Homology

variable {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V']
  [Module (ZMod 2) V']

/-- Conjugate endomorphisms have isomorphic homology. -/
theorem nonempty_differentialHomology_equiv (L : V ≃ₗ[ZMod 2] V') {δ : V →ₗ[ZMod 2] V}
    {δ' : V' →ₗ[ZMod 2] V'} (h : ∀ c, δ' (L c) = L (δ c)) :
    Nonempty (differentialHomology δ ≃ₗ[ZMod 2] differentialHomology δ') := by
  have hK : (LinearMap.ker δ).map (L : V →ₗ[ZMod 2] V') = LinearMap.ker δ' := by
    ext c'
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [h, hc, map_zero]
    · intro hc'
      refine ⟨L.symm c', L.injective ?_, L.apply_symm_apply c'⟩
      rw [← h, L.apply_symm_apply, hc', map_zero]
  let eK : ↥(LinearMap.ker δ) ≃ₗ[ZMod 2] ↥(LinearMap.ker δ') := L.ofSubmodules _ _ hK
  have heK : ∀ k : ↥(LinearMap.ker δ), ((eK k : ↥(LinearMap.ker δ')) : V') = L k := fun k => rfl
  have hR : ((LinearMap.range δ).comap (LinearMap.ker δ).subtype).map
      (eK : ↥(LinearMap.ker δ) →ₗ[ZMod 2] ↥(LinearMap.ker δ')) =
      (LinearMap.range δ').comap (LinearMap.ker δ').subtype := by
    ext k'
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨k, ⟨v, hv⟩, rfl⟩
      exact ⟨L v, by rw [h, hv, heK]⟩
    · rintro ⟨v', hv'⟩
      refine ⟨eK.symm k', ⟨L.symm v', L.injective ?_⟩, eK.apply_symm_apply k'⟩
      rw [← h, L.apply_symm_apply, hv', ← heK, eK.apply_symm_apply]
  exact ⟨Submodule.Quotient.equiv _ _ eK hR⟩

end Homology

open ModuliTransport MaslovTransport

section Generators

variable {S : Type*} {d : ℕ} {X X' : Type*} {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}

/-- A point lies on the torus of a family of curves exactly when its image under an injective
map of the models that commutes with the quotient maps does. -/
theorem mem_torus_model_iff {Φ : X → X'} (hΦ : Function.Injective Φ) (hq : ∀ p, Φ (q p) = q' p)
    (γ : Fin d → Set S) (x : X) : Φ x ∈ torus.model q' γ ↔ x ∈ torus.model q γ := by
  constructor
  · rintro ⟨p, hp, hx⟩
    exact ⟨p, hp, hΦ ((hq p).trans hx)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (hq p).symm⟩

/-- The bijection between the generators of two models of the symmetric product given by a
bijection of the models that commutes with the quotient maps. -/
def generatorEquiv (Φ : X ≃ X') (hq : ∀ p, Φ (q p) = q' p) (a b : Fin d → Set S) :
    ↥(torus.model q a ∩ torus.model q b) ≃ ↥(torus.model q' a ∩ torus.model q' b) :=
  Φ.subtypeEquiv fun x =>
    and_congr (mem_torus_model_iff Φ.injective hq a x).symm
      (mem_torus_model_iff Φ.injective hq b x).symm

/-- The bijection between the generators takes a generator `x` to its image `Φ x`. -/
@[simp]
theorem coe_generatorEquiv (Φ : X ≃ X') (hq : ∀ p, Φ (q p) = q' p) (a b : Fin d → Set S)
    (x : ↥(torus.model q a ∩ torus.model q b)) : (generatorEquiv Φ hq a b x : X') = Φ x :=
  rfl

end Generators

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X']
  [ChartedSpace (Fin d → ℂ) X'] {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X'] in
/-- A disk and its composite with an injective continuous map of the models that commutes with
the quotient maps have the same multiplicities at every point of the surface. -/
theorem hasMultiplicity_comp_iff {f : C(X, X')} (hf : Function.Injective f)
    (hq : ∀ p, f (q p) = q' p) (w : S) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (n : ℤ) :
    HasMultiplicity q' w (f.comp u) n ↔ HasMultiplicity q w u n := by
  have key : ∀ p z, q' p = diskExtension (f.comp u) z ↔ q p = diskExtension u z := fun p z => by
    rw [MaslovTransport.diskExtension_comp, ← hq p]
    exact hf.eq_iff
  simp only [HasMultiplicity, IsTransverseCrossing, key]

variable (e : X ≃ₜ X') (hq : ∀ p, e (q p) = q' p) (a b : Fin d → Set S) {x y : X}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [ChartedSpace (Fin d → ℂ) X]
  [ChartedSpace (Fin d → ℂ) X'] in
include hq in
/-- A map of the closed disk is a Whitney disk exactly when its composite with a homeomorphism
of the models that commutes with the quotient maps is one. -/
theorem isWhitneyDisk_comp_iff (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    IsWhitneyDisk (torus.model q' a) (torus.model q' b) (e x) (e y) ((e : C(X, X')).comp u) ↔
      IsWhitneyDisk (torus.model q a) (torus.model q b) x y u := by
  refine ⟨fun h => ?_, isWhitneyDisk_comp _ (mapsTo_torus e hq a) (mapsTo_torus e hq b) rfl rfl⟩
  have h2 := isWhitneyDisk_comp (e.symm : C(X', X)) (mapsTo_symm_torus e hq a)
    (mapsTo_symm_torus e hq b) (e.symm_apply_apply x) (e.symm_apply_apply y) h
  have h3 : (e.symm : C(X', X)).comp ((e : C(X, X')).comp u) = u :=
    ContinuousMap.ext fun z => e.symm_apply_apply (u z)
  rwa [h3] at h2

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X'] in
/-- A class of Whitney disks and its image under a homeomorphism of two models of the symmetric
product over their quotient maps have the same multiplicities at every point of the surface. -/
theorem hasClassMultiplicity_classEquiv_iff (w : S)
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) :
    HasClassMultiplicity q' a b w (classEquiv e hq a b x y φ) n ↔
      HasClassMultiplicity q a b w φ n := by
  induction φ using Quot.ind with
  | _ u =>
    constructor
    · rintro ⟨v', hv', hvu, hn⟩
      have hv : IsWhitneyDisk (torus.model q a) (torus.model q b) x y
          ((e.symm : C(X', X)).comp v') :=
        isWhitneyDisk_comp _ (mapsTo_symm_torus e hq a) (mapsTo_symm_torus e hq b)
          (e.symm_apply_apply x) (e.symm_apply_apply y) hv'
      refine ⟨_, hv, ?_, ?_⟩
      · exact (congrArg (classEquiv e hq a b x y).symm hvu).trans
          ((classEquiv e hq a b x y).symm_apply_apply _)
      · rw [← hasMultiplicity_comp_iff (f := (e : C(X, X'))) e.injective hq]
        have h2 : (e : C(X, X')).comp ((e.symm : C(X', X)).comp v') = v' :=
          ContinuousMap.ext fun z => e.apply_symm_apply (v' z)
        rw [h2]
        exact hn
    · rintro ⟨v, hv, hvu, hn⟩
      exact ⟨_, _, congrArg (classEquiv e hq a b x y) hvu,
        (hasMultiplicity_comp_iff (f := (e : C(X, X'))) e.injective hq w v n).2 hn⟩

end Classes

section Disks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X']
  [ChartedSpace (Fin d → ℂ) X'] {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Ψ : X ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X') (hq : ∀ p, Ψ (q p) = q' p)
  (a b : Fin d → Set S)
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
include hq in
/-- The unparametrised moduli spaces of a class of Whitney disks and of its image under a
biholomorphism of the models that carries `J` to `J'` have the same number of points. -/
theorem ncard_unparametrizedModuli_classEquiv (h : Intertwines (realDiffeomorph Ψ) J J')
    (x y : X) (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) :
    (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus.model q' a) (torus.model q' b) (Ψ x) (Ψ y)
      (classEquiv Ψ.toHomeomorph hq a b x y φ)).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ).ncard :=
  ncard_unparametrizedModuli_eq h (fun u => isWhitneyDisk_comp_iff Ψ.toHomeomorph hq a b u)
    fun u hu hu' => by
      have e1 : classEquiv Ψ.toHomeomorph hq a b x y (Quot.mk _ ⟨u, hu⟩) =
          Quot.mk _ ⟨compEquiv (realDiffeomorph Ψ) u, hu'⟩ := rfl
      constructor
      · intro hyp
        exact (classEquiv Ψ.toHomeomorph hq a b x y).injective (e1.trans hyp)
      · rintro rfl
        exact e1.symm

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
include hq in
/-- A class of Whitney disks and its image under a biholomorphism of two models of the symmetric
product over their quotient maps have the same Maslov indices. -/
theorem hasClassMaslovIndex_classEquiv_iff {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ) :
    HasClassMaslovIndex q' a b (classEquiv Ψ.toHomeomorph hq a b x y φ) μ ↔
      HasClassMaslovIndex q a b φ μ :=
  MaslovTransport.hasClassMaslovIndex_classEquiv_iff
    (⟨Ψ.toEquiv, Ψ.contMDiff.of_le le_top, Ψ.symm.contMDiff.of_le le_top⟩ :
      X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X') hq a b φ μ

/-- The count of holomorphic disks of Maslov index one between two points of a model is the
count between their images under a biholomorphism of the models that carries `J` to `J'`. -/
theorem diskCount_classEquiv (h : Intertwines (realDiffeomorph Ψ) J J') (x y : X)
    {P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    {P' : WhitneyClass (torus.model q' a) (torus.model q' b) (Ψ x) (Ψ y) → Prop}
    (hP : ∀ φ, P' (classEquiv Ψ.toHomeomorph hq a b x y φ) ↔ P φ) :
    diskCount q' a b J' (Ψ x) (Ψ y) P' = diskCount q a b J x y P := by
  unfold diskCount
  refine (finsum_comp_equiv (classEquiv Ψ.toHomeomorph hq a b x y)).symm.trans
    (finsum_congr fun φ => ?_)
  simp only [ncard_unparametrizedModuli_classEquiv Ψ hq a b h x y φ]
  classical
  exact if_congr (and_congr (hasClassMaslovIndex_classEquiv_iff Ψ hq a b φ 1) (hP φ)) rfl rfl

include hq in
/-- **The hat homology does not depend on the model of the symmetric product.**  A
biholomorphism of two models that commutes with the quotient maps and carries the path `J` to
the path `J'` gives an isomorphism of the hat homologies. -/
theorem nonempty_hatFloerHomology_model_equiv (h : Intertwines (realDiffeomorph Ψ) J J')
    (w : Fin k → S) :
    Nonempty (hatFloerHomology.model q a b w J ≃ₗ[ZMod 2] hatFloerHomology.model q' a b w J') := by
  unfold hatFloerHomology.model
  refine nonempty_differentialHomology_equiv
    (Finsupp.domLCongr (generatorEquiv Ψ.toEquiv hq a b)) fun v => ?_
  refine linearCombination_domLCongr (generatorEquiv Ψ.toEquiv hq a b) (fun x y => ?_) v
  exact diskCount_classEquiv Ψ hq a b h (x : X) (y : X) fun φ =>
    and_congr
      (forall_congr' fun μ => imp_congr (hasClassMaslovIndex_classEquiv_iff Ψ hq a b φ μ) Iff.rfl)
      (forall₂_congr fun p _ => forall_congr' fun n =>
        iff_congr (hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph hq a b p φ n) Iff.rfl)

/-- The differential `∂⁻` of a model of the symmetric product is carried to the differential of
another model by a biholomorphism of the models that commutes with the quotient maps and
carries the path `J` to the path `J'`. -/
theorem minusDifferential_model_domLCongr {l : ℕ} (h : Intertwines (realDiffeomorph Ψ) J J')
    (w : Fin l → S)
    (v : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential.model q' a b w J'
        ((Finsupp.domLCongr (generatorEquiv Ψ.toEquiv hq a b) :
          (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _) v) =
      (Finsupp.domLCongr (generatorEquiv Ψ.toEquiv hq a b) :
        (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _)
        (minusDifferential.model q a b w J v) := by
  unfold minusDifferential.model
  refine linearCombination_domLCongr (generatorEquiv Ψ.toEquiv hq a b) (fun x y => ?_) v
  refine finsum_congr fun m => congrArg (MvPolynomial.monomial m) ?_
  exact diskCount_classEquiv Ψ hq a b h (x : X) (y : X) fun φ =>
    and_congr
      (forall_congr' fun μ => imp_congr (hasClassMaslovIndex_classEquiv_iff Ψ hq a b φ μ) Iff.rfl)
      (forall₂_congr fun i n =>
        iff_congr (hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph hq a b (w i) φ n) Iff.rfl)

end Disks

end ComplexTransport
end HeegaardFloer
