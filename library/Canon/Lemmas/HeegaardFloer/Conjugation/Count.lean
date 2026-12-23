/-
The counts of holomorphic disks of conjugate diagrams agree.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.HeegaardFloer.Conjugation.Maslov
import Canon.Lemmas.HeegaardFloer.Conjugation.Moduli
import Canon.Lemmas.HeegaardFloer.Conjugation.Multiplicity

/-!
# Counts of disks of conjugate diagrams

For families of curves exchanged by an antiholomorphic homeomorphism `h` and paths of almost
complex structures that correspond by `J'_{1-s} = -J_s`, conjugation of disks is a bijection of
classes from `x` to `y` with those from `Sym h x` to `Sym h y`; it keeps Maslov indices,
multiplicities and moduli spaces, so the coefficients of the differentials agree.

## Main results

* `HeegaardFloer.Conjugation.levelCount_symHomeomorph`: the coefficients agree.
-/

open Set Metric
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The second torus goes to the first new torus. -/
theorem IsConjugateCurves.image_upper (H : IsConjugateCurves h a b a' b') :
    symHomeomorph h d '' torus b = torus a' :=
  let ⟨_, hσ⟩ := H.lower
  image_torus h hσ

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The first torus goes to the second new torus. -/
theorem IsConjugateCurves.image_lower (H : IsConjugateCurves h a b a' b') :
    symHomeomorph h d '' torus a = torus b' :=
  let ⟨_, hσ⟩ := H.upper
  image_torus h hσ

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The bijection of the classes of disks from `x` to `y` with those between the images. -/
noncomputable def IsConjugateCurves.classEquiv (H : IsConjugateCurves h a b a' b')
    (x y : SymmetricProductSpace S d) :
    WhitneyClass (torus a) (torus b) x y ≃
      WhitneyClass (torus a') (torus b') (symHomeomorph h d x) (symHomeomorph h d y) :=
  Conjugation.classEquiv (symHomeomorph h d) H.image_upper H.image_lower x y

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The start and the end of a Whitney disk lie in both sets. -/
theorem mem_inter_of_isWhitneyDisk {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk A B x y u) :
    x ∈ B ∧ y ∈ B := by
  refine ⟨?_, ?_⟩
  · have h1 : (-Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact hu.1 ⟨_, h1⟩ rfl ▸ hu.2.2.2 ⟨_, h1⟩ (by simp) (by simp)
  · have h1 : (Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact hu.2.1 ⟨_, h1⟩ rfl ▸ hu.2.2.2 ⟨_, h1⟩ (by simp) (by simp)

/-- A class and its conjugate have the same Maslov indices. -/
theorem hasClassMaslovIndex_classEquiv_iff (H : IsConjugateCurves h a b a' b')
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk a' b' (H.classEquiv x y φ) μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ := by
  constructor
  · rintro ⟨v', hv', hvu, hμ⟩
    have hxy := mem_inter_of_isWhitneyDisk hv'
    have h2 := isWhitneyDisk_conjDisk (symMap h.symm d)
      (mapsTo_symm _ H.image_lower) (mapsTo_symm _ H.image_upper)
      ((symHomeomorph h d).symm_apply_apply x) ((symHomeomorph h d).symm_apply_apply y) hv'
    refine ⟨_, h2, ?_, ?_⟩
    · exact (congrArg (H.classEquiv x y).symm hvu).trans
        ((H.classEquiv x y).symm_apply_apply φ)
    · have h3 := hasMaslovIndex_conjDisk H.symm hxy.1 hxy.2 hμ
      rwa [show symHomeomorph h.symm d (symHomeomorph h d x) = x from
          (symHomeomorph h d).symm_apply_apply x,
        show symHomeomorph h.symm d (symHomeomorph h d y) = y from
          (symHomeomorph h d).symm_apply_apply y] at h3
  · rintro ⟨v, hv, rfl, hμ⟩
    have hxy := mem_inter_of_isWhitneyDisk hv
    exact ⟨_, isWhitneyDisk_conjDisk _ (mapsTo_iff_image_subset.2 H.image_upper.le)
      (mapsTo_iff_image_subset.2 H.image_lower.le) rfl rfl hv, rfl,
      hasMaslovIndex_conjDisk H hxy.1 hxy.2 hμ⟩

omit [Nonempty S] [Nonempty S'] in
/-- A class and its conjugate have the same multiplicities at a point and at its image. -/
theorem hasClassMultiplicity_classEquiv_iff (H : IsConjugateCurves h a b a' b') (w : S)
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk a' b' (h w) (H.classEquiv x y φ) n ↔
      HasClassMultiplicity SymmetricProductSpace.mk a b w φ n := by
  constructor
  · rintro ⟨v', hv', hvu, hn⟩
    have h2 := isWhitneyDisk_conjDisk (symMap h.symm d)
      (mapsTo_symm _ H.image_lower) (mapsTo_symm _ H.image_upper)
      ((symHomeomorph h d).symm_apply_apply x) ((symHomeomorph h d).symm_apply_apply y) hv'
    refine ⟨_, h2, ?_, ?_⟩
    · exact (congrArg (H.classEquiv x y).symm hvu).trans
        ((H.classEquiv x y).symm_apply_apply φ)
    · have h3 := hasMultiplicity_conjDisk H.anti.symm hn
      rwa [h.symm_apply_apply] at h3
  · rintro ⟨v, hv, rfl, hn⟩
    exact ⟨_, isWhitneyDisk_conjDisk _ (mapsTo_iff_image_subset.2 H.image_upper.le)
      (mapsTo_iff_image_subset.2 H.image_lower.le) rfl rfl hv, rfl,
      hasMultiplicity_conjDisk H.anti hn⟩

/-- **The coefficients of the differential between two points and between their images agree**,
for smooth paths that correspond under conjugation. -/
theorem levelCount_symHomeomorph (H : IsConjugateCurves h a b a' b') (z : S)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hconj : IntertwinesConjugate (symDiffeomorph H.anti d) J J')
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a' b' (h z) J' (symHomeomorph h d x)
        (symHomeomorph h d y) n =
      levelCount SymmetricProductSpace.mk a b z J x y n := by
  unfold levelCount
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  unfold diskCount
  refine (finsum_comp_equiv (H.classEquiv x y)).symm.trans (finsum_congr fun φ => ?_)
  have hn : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus a') (torus b') (symHomeomorph h d x)
      (symHomeomorph h d y) (H.classEquiv x y φ)).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).ncard :=
    ncard_unparametrizedModuli_eq hconj hJ hJ' H.image_upper H.image_lower φ
  have hM := hasClassMaslovIndex_classEquiv_iff H φ
  have hN := hasClassMultiplicity_classEquiv_iff H z φ
  have hiff := and_congr (hM 1) (and_congr
    (forall_congr' fun μ => imp_congr (hM μ) (Iff.refl (μ = 1)))
    (forall_congr' fun k => iff_congr (hN k) (Iff.refl (k = n))))
  split_ifs with h1 h2 h2
  · exact congrArg (fun k : ℕ => (k : ZMod 2)) hn
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

end Conjugation
end HeegaardFloer
