import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.Tower
import Canon.Lemmas.Links3.Algebra.ProjectiveCover
import Canon.Published3.Algebra.Syzygy
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Syzygies of the trivial module

The proof takes the kernel of the augmentation of any projective module, where the syzygy of the
trivial module is the kernel of its projective cover. The two differ by a projective summand.

* `isSyzygy_trivialModule_iff`: the syzygy of the trivial module is the kernel of an augmentation
  that is a projective cover.
* `exists_iso_omega_iff`: the kernels of the augmentations of projective modules are the sums of the
  syzygy of the trivial module and a projective module.
* `isSyzygy_omega_iff`: the kernel of the augmentation of a projective module of finite dimension is
  the syzygy exactly when the augmentation is a projective cover.
* `exists_not_isSyzygy_omega`: not every augmentation of a projective module is one.
-/

universe u

namespace Published3.Links.TrivialModuleSyzygy

open CategoryTheory Limits Bialgebra GarsideBaxter.FiniteGeneration Links.ProjectiveCover

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {N N' : ModuleCat.{u} H}

/-- An epimorphism onto the trivial module is the augmentation of an augmented module. -/
theorem exists_augmented {P : ModuleCat.{u} H} (p : P ⟶ trivialModule k H) (hp : Epi p) :
    ∃ g : P, trivialModuleEquiv k H (p g) = 1 := by
  obtain ⟨g, hg⟩ := (ModuleCat.epi_iff_surjective p).1 hp ((trivialModuleEquiv k H).symm 1)
  exact ⟨g, by rw [hg, LinearEquiv.apply_symm_apply]⟩

/-- The syzygy of the trivial module is the kernel of the augmentation of an augmented module whose
augmentation is a projective cover. -/
theorem isSyzygy_trivialModule_iff : IsSyzygy (trivialModule k H) N ↔
    ∃ P : Augmented k H, IsProjectiveCover P.aug ∧ Nonempty (N ≅ P.omega) := by
  constructor
  · rintro ⟨⟨P, p, hp⟩, ⟨e⟩⟩
    obtain ⟨g, hg⟩ := exists_augmented p hp.2.1
    exact ⟨⟨P, p, g, hg⟩, hp, ⟨e ≪≫ ModuleCat.kernelIsoKer p⟩⟩
  · rintro ⟨P, hP, ⟨e⟩⟩
    exact ⟨⟨P.obj, P.aug, hP⟩, ⟨e ≪≫ (ModuleCat.kernelIsoKer P.aug).symm⟩⟩

/-- The augmentation of an augmented module is an epimorphism. -/
theorem epi_aug (P : Augmented k H) : Epi P.aug :=
  (ModuleCat.epi_iff_surjective _).2 P.aug_surjective

/-- The kernels of the augmentations of projective modules are the sums of the syzygy of the trivial
module and a projective module. -/
theorem exists_iso_omega_iff (h : IsSyzygy (trivialModule k H) N) :
    (∃ P : Augmented k H, Projective P.obj ∧ Nonempty (N' ≅ P.omega)) ↔
      ∃ Q : ModuleCat.{u} H, Projective Q ∧ Nonempty (N' ≅ N ⊞ Q) := by
  obtain ⟨c, ⟨e⟩⟩ := h
  constructor
  · rintro ⟨P, hP, ⟨e'⟩⟩
    obtain ⟨f, -, -, hf, ⟨e₁⟩⟩ := exists_factor c hP P.aug (epi_aug P)
    exact ⟨kernel f, hf, ⟨e' ≪≫ (ModuleCat.kernelIsoKer P.aug).symm ≪≫ e₁ ≪≫
      biprod.mapIso e.symm (Iso.refl _)⟩⟩
  · rintro ⟨Q, hQ, ⟨e'⟩⟩
    have := c.isProjectiveCover.1
    have := c.isProjectiveCover.2.1
    obtain ⟨g, hg⟩ := exists_augmented (biprod.desc c.π (0 : Q ⟶ _))
      (epi_of_epi_fac (f := biprod.inl) (h := c.π) (by simp))
    exact ⟨⟨c.P ⊞ Q, biprod.desc c.π 0, g, hg⟩, inferInstanceAs (Projective (c.P ⊞ Q)),
      ⟨e' ≪≫ biprod.mapIso e (Iso.refl Q) ≪≫ (kernelDesc c.π 0 0 (by simp)).symm ≪≫
        ModuleCat.kernelIsoKer _⟩⟩

open scoped ModuleCat in
/-- The kernel of the augmentation of a projective module of finite dimension is the syzygy of the
trivial module exactly when the augmentation is a projective cover. -/
theorem isSyzygy_omega_iff (P : Augmented k H) (hP : Projective P.obj) [Module.Finite k P.obj] :
    IsSyzygy (trivialModule k H) P.omega ↔ IsProjectiveCover P.aug := by
  refine ⟨?_, fun h => isSyzygy_trivialModule_iff.2 ⟨P, h, ⟨Iso.refl _⟩⟩⟩
  rintro ⟨c, ⟨e⟩⟩
  obtain ⟨f, hf, hfe, -, ⟨e'⟩⟩ := exists_factor c hP P.aug (epi_aug P)
  have : IsZero (kernel f) := by
    let K : ModuleCat.{u} H := kernel f
    let φ : P.omega ≃ₗ[H] P.omega × K :=
      ((ModuleCat.kernelIsoKer P.aug).symm ≪≫ e' ≪≫ biprod.mapIso e.symm (Iso.refl K) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
    have h1 : Module.Finite k P.omega := Module.Finite.of_injective
      (P.omegaInclusion.hom.restrictScalars k) Subtype.val_injective
    have h2 : Module.Finite k (P.omega × K) := Module.Finite.equiv (φ.restrictScalars k)
    have h3 : Module.Finite k K :=
      Module.Finite.of_surjective (LinearMap.snd k P.omega K) Prod.snd_surjective
    have h4 := (φ.restrictScalars k).finrank_eq
    rw [Module.finrank_prod, left_eq_add, Module.finrank_zero_iff] at h4
    exact ModuleCat.isZero_of_subsingleton K
  have : Mono f := Preadditive.mono_of_isZero_kernel f this
  have : IsIso f := isIso_of_mono_of_epi f
  refine ⟨hP, epi_aug P, fun Q g hg => ?_⟩
  rw [← hf, ← Category.assoc] at hg
  have := c.isProjectiveCover.2.2 _ hg
  rw [← Category.comp_id g, ← IsIso.hom_inv_id f, ← Category.assoc]
  infer_instance

variable (k H) in
/-- The free module of rank two with the counit of the first coordinate is an augmented module whose
augmentation is not a projective cover. -/
theorem exists_not_isProjectiveCover_aug : ∃ P : Augmented k H,
    Projective P.obj ∧ Module.Finite H P.obj ∧ ¬ IsProjectiveCover P.aug := by
  refine ⟨{ obj := ModuleCat.of H (H × H)
            aug := ModuleCat.ofHom (X := H × H) (Y := trivialModule k H)
              ((counitAlgHom k H).augmentationLinearMap ∘ₗ LinearMap.fst H H H)
            gen := (1, 0)
            aug_gen := map_one (counitAlgHom k H) },
    inferInstanceAs (Projective (ModuleCat.of H (H × H))),
    inferInstanceAs (Module.Finite H (H × H)), fun h => ?_⟩
  have h1 := h.2.2 (Q := ModuleCat.of H H) (ModuleCat.ofHom (LinearMap.inl H H H))
    ((ModuleCat.epi_iff_surjective _).2 fun c =>
      ⟨algebraMap k H c, (counitAlgHom k H).commutes c⟩)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 h1 ((0, 1) : H × H)
  have h2 : (0 : H) = 1 := congrArg Prod.snd hx
  exact zero_ne_one (α := k) (by rw [← map_zero (counitAlgHom k H), h2, map_one])

open scoped ModuleCat in
variable (k H) in
/-- The kernel of the augmentation of a projective module need not be the syzygy of the trivial
module. -/
theorem exists_not_isSyzygy_omega [Module.Finite k H] :
    ∃ P : Augmented k H, Projective P.obj ∧ ¬ IsSyzygy (trivialModule k H) P.omega := by
  obtain ⟨P, hP, h, hc⟩ := exists_not_isProjectiveCover_aug k H
  have : Module.Finite k P.obj := Module.Finite.trans H P.obj
  exact ⟨P, hP, fun h' => hc ((isSyzygy_omega_iff P hP).1 h')⟩

end Published3.Links.TrivialModuleSyzygy
