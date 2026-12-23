/-
Holomorphic disks and their moduli spaces under a diffeomorphism of the target manifold.
-/
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# Moduli spaces of holomorphic disks under a diffeomorphism

Let `Φ` be a diffeomorphism of a smooth manifold `X` onto a smooth manifold `X'`, and let `J`,
`J'` be families of endomorphisms of the tangent spaces of `X` and of `X'` that `Φ` intertwines:
`dΦ ∘ J_s = J'_s ∘ dΦ`.  Then a map `u` of the closed disk into `X` is `J`-holomorphic exactly
when `Φ ∘ u` is `J'`-holomorphic, the family `J` is a smooth path of almost complex structures
exactly when `J'` is, and composition with `Φ` is a bijection between the orbits of the
translations.  So the moduli spaces of matching classes of Whitney disks have the same number of
points.  A biholomorphism of complex manifolds is such a diffeomorphism for the two complex
structures.

## Main results

* `HeegaardFloer.ModuliTransport.Intertwines Φ J J'`: the diffeomorphism `Φ` carries `J` to `J'`.
* `HeegaardFloer.ModuliTransport.isHolomorphicDisk_comp_iff`: holomorphic disks correspond.
* `HeegaardFloer.ModuliTransport.isAlmostComplexPath_iff`: smooth paths of almost complex
  structures correspond.
* `HeegaardFloer.ModuliTransport.isTranslate_comp_iff`: translates correspond.
* `HeegaardFloer.ModuliTransport.unparametrizedModuli_eq_image`,
  `HeegaardFloer.ModuliTransport.ncard_unparametrizedModuli_eq`: the unparametrised moduli
  spaces of matching classes correspond, and have the same number of points.
* `HeegaardFloer.ModuliTransport.realDiffeomorph`,
  `HeegaardFloer.ModuliTransport.intertwines_smul_I`: a biholomorphism is a diffeomorphism of the
  underlying smooth real manifolds, and it carries multiplication by `i` to multiplication by
  `i`.
-/

open scoped Manifold ContDiff

open Metric

namespace HeegaardFloer
namespace ModuliTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X']

/-- The diffeomorphism `Φ` of `X` onto `X'` carries the family `J` of endomorphisms of the
tangent spaces of `X` to the family `J'` on `X'`: its derivative intertwines them,
`dΦ ∘ J_s = J'_s ∘ dΦ`. -/
def Intertwines (Φ : X ≃ₘ^∞⟮I, I⟯ X')
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p) : Prop :=
  ∀ (s : ℝ) (p : X) (v : TangentSpace I p),
    mfderiv I I Φ p (J s p v) = J' s (Φ p) (mfderiv I I Φ p v)

variable {Φ : X ≃ₘ^∞⟮I, I⟯ X'} {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p}

/-- The derivative of a diffeomorphism after the derivative of its inverse is the identity. -/
theorem mfderiv_mfderiv_symm (Φ : X ≃ₘ^∞⟮I, I⟯ X') (p' : X') (w : TangentSpace I p') :
    mfderiv I I Φ (Φ.symm p') (mfderiv I I Φ.symm p' w) = w :=
  congrArg (fun L : TangentSpace I p' →L[ℝ] TangentSpace I p' => L w)
    ((Φ.toOpenPartialHomeomorph_mdifferentiable (by simp)).comp_symm_deriv (x := p')
      (Set.mem_univ _))

/-- The derivative of a diffeomorphism is injective. -/
theorem mfderiv_injective (Φ : X ≃ₘ^∞⟮I, I⟯ X') (p : X) :
    Function.Injective (mfderiv I I Φ p) :=
  (Φ.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective (x := p)
    (Set.mem_univ _)

/-- The derivative of a diffeomorphism is surjective. -/
theorem mfderiv_surjective (Φ : X ≃ₘ^∞⟮I, I⟯ X') (p : X) :
    Function.Surjective (mfderiv I I Φ p) :=
  (Φ.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_surjective (x := p)
    (Set.mem_univ _)

/-- If a diffeomorphism carries `J` to `J'`, its inverse carries `J'` to `J`. -/
theorem Intertwines.symm (h : Intertwines Φ J J') : Intertwines Φ.symm J' J := by
  intro s p' v'
  apply mfderiv_injective Φ (Φ.symm p')
  rw [h, mfderiv_mfderiv_symm, mfderiv_mfderiv_symm]
  have e := Φ.apply_symm_apply p'
  have key : ∀ (a b : X') (_ : a = b) (w : E), J' s a w = J' s b w := by
    rintro a b rfl w
    rfl
  exact (key _ _ e v').symm

/-- The composite of a holomorphic disk with a diffeomorphism that carries `J` to `J'` is
holomorphic for `J'`. -/
theorem isHolomorphicDisk_comp (h : Intertwines Φ J J') {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk I J u) :
    IsHolomorphicDisk I J' ((Φ.toHomeomorph : C(X, X')).comp u) := by
  have hext : diskExtension ((Φ.toHomeomorph : C(X, X')).comp u) = Φ ∘ diskExtension u :=
    funext (MaslovTransport.diskExtension_comp _ u)
  rw [IsHolomorphicDisk, hext]
  refine ⟨Φ.contMDiff.comp_contMDiffOn hu.1, fun z hz => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) z :=
    (hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt I I Φ (diskExtension u z) := Φ.mdifferentiable (by simp) _
  rw [mfderiv_comp z hΦ hd]
  change mfderiv I I Φ (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I) =
    J' (stripCoordinate z) (Φ (diskExtension u z))
      (mfderiv I I Φ (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ)))
  rw [hu.2 z hz, h]

/-- A map of the closed disk is holomorphic for `J` exactly when its composite with a
diffeomorphism that carries `J` to `J'` is holomorphic for `J'`. -/
theorem isHolomorphicDisk_comp_iff (h : Intertwines Φ J J') {u : C(closedBall (0 : ℂ) 1, X)} :
    IsHolomorphicDisk I J' ((Φ.toHomeomorph : C(X, X')).comp u) ↔ IsHolomorphicDisk I J u := by
  refine ⟨fun hu => ?_, isHolomorphicDisk_comp h⟩
  have h2 := isHolomorphicDisk_comp h.symm hu
  have e : (Φ.symm.toHomeomorph : C(X', X)).comp ((Φ.toHomeomorph : C(X, X')).comp u) = u := by
    ext z
    exact Φ.symm_apply_apply (u z)
  rwa [e] at h2

/-- Translates correspond under composition with an injective continuous map. -/
theorem isTranslate_comp_iff {f : C(X, X')} (hf : Function.Injective f)
    {u v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate (f.comp u) (f.comp v) ↔ IsTranslate u v := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun z z' hz => hf (h z z' hz)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun z z' hz => congrArg f (h z z' hz)⟩

section Path

variable [IsManifold I ∞ X] [IsManifold I ∞ X']

/-- A diffeomorphism that carries `J` to `J'` carries a smooth path of almost complex structures
to a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_of_intertwines (h : Intertwines Φ J J')
    (hJ : IsAlmostComplexPath I J) : IsAlmostComplexPath I J' := by
  refine ⟨fun s hs p' v' => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = p' := ⟨Φ.symm p', Φ.apply_symm_apply p'⟩
    obtain ⟨v, rfl⟩ := mfderiv_surjective Φ p v'
    rw [← h, ← h, hJ.1 s hs p v, map_neg]
  · have hT : ContMDiff I.tangent I.tangent ∞ (tangentMap I I Φ) :=
      Φ.contMDiff.contMDiff_tangentMap le_rfl
    have hS : ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (Prod.map (id : ℝ → ℝ) (tangentMap I I Φ.symm)) :=
      contMDiff_id.prodMap (Φ.symm.contMDiff.contMDiff_tangentMap le_rfl)
    have hst : Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (TangentBundle I X')) ⊆
        Prod.map (id : ℝ → ℝ) (tangentMap I I Φ.symm) ⁻¹'
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (TangentBundle I X))) :=
      fun a ha => ⟨ha.1, Set.mem_univ _⟩
    have hcomp := hT.comp_contMDiffOn (hJ.2.comp hS.contMDiffOn hst)
    refine hcomp.congr fun a _ => ?_
    obtain ⟨s, ⟨p', v'⟩⟩ := a
    have key : ∀ (a b : X') (_ : a = b) (w : E),
        (⟨a, J' s a w⟩ : TangentBundle I X') = ⟨b, J' s b w⟩ := by
      rintro a b rfl w
      rfl
    have e1 : mfderiv I I Φ (Φ.symm p') (J s (Φ.symm p') (mfderiv I I Φ.symm p' v')) =
        J' s (Φ (Φ.symm p')) v' := by
      rw [h, mfderiv_mfderiv_symm]
    change (⟨p', J' s p' v'⟩ : TangentBundle I X') =
      ⟨Φ (Φ.symm p'), mfderiv I I Φ (Φ.symm p') (J s (Φ.symm p') (mfderiv I I Φ.symm p' v'))⟩
    rw [e1]
    exact (key _ _ (Φ.apply_symm_apply p') v').symm

/-- For a diffeomorphism that carries `J` to `J'`, the family `J'` is a smooth path of almost
complex structures exactly when `J` is. -/
theorem isAlmostComplexPath_iff (h : Intertwines Φ J J') :
    IsAlmostComplexPath I J' ↔ IsAlmostComplexPath I J :=
  ⟨isAlmostComplexPath_of_intertwines h.symm, isAlmostComplexPath_of_intertwines h⟩

end Path

section Moduli

/-- Composition with a diffeomorphism, as a bijection between the maps of the closed disk into
`X` and into `X'`. -/
noncomputable def compEquiv (Φ : X ≃ₘ^∞⟮I, I⟯ X') :
    C(closedBall (0 : ℂ) 1, X) ≃ C(closedBall (0 : ℂ) 1, X') where
  toFun u := (Φ.toHomeomorph : C(X, X')).comp u
  invFun v := (Φ.symm.toHomeomorph : C(X', X)).comp v
  left_inv u := by
    ext z
    exact Φ.symm_apply_apply (u z)
  right_inv v := by
    ext z
    exact Φ.apply_symm_apply (v z)

/-- The image of a disc `u` under the bijection is the disc `z ↦ Φ (u z)`. -/
@[simp]
theorem compEquiv_apply (Φ : X ≃ₘ^∞⟮I, I⟯ X') (u : C(closedBall (0 : ℂ) 1, X))
    (z : closedBall (0 : ℂ) 1) : compEquiv Φ u z = Φ (u z) :=
  rfl

/-- The translates of the composite of a disk with a diffeomorphism are the composites of the
translates of the disk. -/
theorem image_setOf_isTranslate (Φ : X ≃ₘ^∞⟮I, I⟯ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    compEquiv Φ '' {v | IsTranslate u v} = {v' | IsTranslate (compEquiv Φ u) v'} := by
  ext v'
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (isTranslate_comp_iff (f := (Φ.toHomeomorph : C(X, X'))) Φ.injective).2 hv
  · intro hv'
    refine ⟨(compEquiv Φ).symm v', ?_, (compEquiv Φ).apply_symm_apply v'⟩
    refine (isTranslate_comp_iff (f := (Φ.toHomeomorph : C(X, X'))) Φ.injective).1 ?_
    have e : (Φ.toHomeomorph : C(X, X')).comp ((compEquiv Φ).symm v') = v' :=
      (compEquiv Φ).apply_symm_apply v'
    rw [e]
    exact hv'

variable [IsManifold I ∞ X] [IsManifold I ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X}
  {x' y' : X'} {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα' Tβ' x' y'}

/-- A disk lies in the moduli space of the class `φ` for `J` exactly when its composite with a
diffeomorphism that carries `J` to `J'` lies in the moduli space for `J'` of the class `φ'`,
when composition with the diffeomorphism matches the Whitney disks of the two pairs of sets and
the class `φ` with the class `φ'`. -/
theorem compEquiv_mem_moduliSpace_iff (h : Intertwines Φ J J')
    (hW : ∀ u, IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u) ↔ IsWhitneyDisk Tα Tβ x y u)
    (hφ : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyDisk Tα Tβ x y u)
      (hu' : IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u)),
      Quot.mk _ ⟨compEquiv Φ u, hu'⟩ = φ' ↔ Quot.mk _ ⟨u, hu⟩ = φ)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    compEquiv Φ u ∈ moduliSpace I J' Tα' Tβ' x' y' φ' ↔ u ∈ moduliSpace I J Tα Tβ x y φ := by
  constructor
  · rintro ⟨hJ', hu', hq, hh⟩
    exact ⟨(isAlmostComplexPath_iff h).1 hJ', (hW u).1 hu', (hφ u _ hu').1 hq,
      (isHolomorphicDisk_comp_iff h).1 hh⟩
  · rintro ⟨hJ, hu, hq, hh⟩
    exact ⟨(isAlmostComplexPath_iff h).2 hJ, (hW u).2 hu, (hφ u hu _).2 hq,
      (isHolomorphicDisk_comp_iff h).2 hh⟩

/-- The unparametrised moduli space of the class `φ'` for `J'` is the image, under composition
with a diffeomorphism that carries `J` to `J'`, of the unparametrised moduli space of the class
`φ` for `J`. -/
theorem unparametrizedModuli_eq_image (h : Intertwines Φ J J')
    (hW : ∀ u, IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u) ↔ IsWhitneyDisk Tα Tβ x y u)
    (hφ : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyDisk Tα Tβ x y u)
      (hu' : IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u)),
      Quot.mk _ ⟨compEquiv Φ u, hu'⟩ = φ' ↔ Quot.mk _ ⟨u, hu⟩ = φ) :
    unparametrizedModuli I J' Tα' Tβ' x' y' φ' =
      (fun O => compEquiv Φ '' O) '' unparametrizedModuli I J Tα Tβ x y φ := by
  ext O'
  constructor
  · rintro ⟨u', hu', rfl⟩
    obtain ⟨u, rfl⟩ := (compEquiv Φ).surjective u'
    exact ⟨_, ⟨u, (compEquiv_mem_moduliSpace_iff h hW hφ u).1 hu', rfl⟩,
      image_setOf_isTranslate Φ u⟩
  · rintro ⟨O, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨compEquiv Φ u, (compEquiv_mem_moduliSpace_iff h hW hφ u).2 hu,
      image_setOf_isTranslate Φ u⟩

/-- The unparametrised moduli spaces of matching classes, for a diffeomorphism that carries `J`
to `J'`, have the same number of points. -/
theorem ncard_unparametrizedModuli_eq (h : Intertwines Φ J J')
    (hW : ∀ u, IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u) ↔ IsWhitneyDisk Tα Tβ x y u)
    (hφ : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyDisk Tα Tβ x y u)
      (hu' : IsWhitneyDisk Tα' Tβ' x' y' (compEquiv Φ u)),
      Quot.mk _ ⟨compEquiv Φ u, hu'⟩ = φ' ↔ Quot.mk _ ⟨u, hu⟩ = φ) :
    (unparametrizedModuli I J' Tα' Tβ' x' y' φ').ncard =
      (unparametrizedModuli I J Tα Tβ x y φ).ncard := by
  rw [unparametrizedModuli_eq_image h hW hφ]
  exact Set.ncard_image_of_injective _ (Set.image_injective.2 (compEquiv Φ).injective)

end Moduli

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Y Y' : Type*} [TopologicalSpace Y]
  [ChartedSpace F Y] [TopologicalSpace Y'] [ChartedSpace F Y']

/-- A holomorphic map of complex manifolds is smooth for the underlying real structures. -/
theorem contMDiff_real {f : Y → Y'} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f :=
  fun x => ⟨(hf x).1, ((hf x).2.restrict_scalars ℝ).of_le le_top⟩

/-- A biholomorphism of complex manifolds, as a diffeomorphism of the underlying smooth real
manifolds. -/
def realDiffeomorph (Ψ : Y ≃ₘ^ω⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ Y') : Y ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ Y' where
  toEquiv := Ψ.toEquiv
  contMDiff_toFun := contMDiff_real Ψ.contMDiff
  contMDiff_invFun := contMDiff_real Ψ.symm.contMDiff

/-- The diffeomorphism of the underlying real manifolds has the values of the biholomorphism. -/
@[simp]
theorem realDiffeomorph_apply (Ψ : Y ≃ₘ^ω⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ Y') (y : Y) :
    realDiffeomorph Ψ y = Ψ y :=
  rfl

/-- The derivative of a holomorphic map for the underlying real structures commutes with
multiplication by `i`. -/
theorem mfderiv_real_smul_I {f : Y → Y'} {y : Y} (hf : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) f y)
    (v : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y
        (((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F) v) =
      ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y v) := by
  have hc := hf.hasMFDerivAt
  set D : F →L[ℂ] F := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) f y with hD
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, F) 𝓘(ℂ, F) y f) D
      (Set.range 𝓘(ℂ, F)) (extChartAt 𝓘(ℂ, F) y y) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) f y (D.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  exact D.map_smul Complex.I v

/-- A biholomorphism carries the complex structure to the complex structure: multiplication by
`i` on the tangent spaces, the same for all parameters. -/
theorem intertwines_smul_I (Ψ : Y ≃ₘ^ω⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ Y') :
    Intertwines (realDiffeomorph Ψ)
      (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F))
      (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F)) :=
  fun _ p v => mfderiv_real_smul_I (Ψ.mdifferentiable (by simp) p) v

end Complex

end ModuliTransport
end HeegaardFloer
