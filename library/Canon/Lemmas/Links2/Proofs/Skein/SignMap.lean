import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Canon.Lemmas.Links2.SkeinSign.Converse
import Canon.Lemmas.Links2.SkeinSign.LinkingSign
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.CharacterRing.SignAssembly
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.LinkingSign.Sign
import Canon.Published2.SkeinSign.Isomorphism

/-!
# Barrett's isomorphism

The proofs multiply the class of every framed link by a sign, which gives a linear map from the
skein module with parameter `A` to the one with parameter `-A`, and a homomorphism of skein algebras
if the sign is multiplicative for stacking.  It is the only linear map with these values, and for
the sign given by a spin structure it is the official isomorphism of Barrett.

In a connected manifold every sign that is multiplicative for disjoint unions is given by a spin
structure, and any other sign is the product of such a sign with a function of the class in the
first homology with coefficients `ℤ/2`.  In a thickened connected surface a sign is multiplicative
for stacking exactly when it is multiplicative for disjoint unions, so that the homomorphism of the
proofs is always the official isomorphism of a spin structure.

## Main results

* `Published2.Links.SkeinSign.eq_signMap`, `Published2.Links.SkeinSign.signMap_sign`,
  `Published2.Links.SkeinSign.signEquiv_sign`, `Published2.Links.SkeinSign.exists_signMap_eq`,
  `Published2.Links.SkeinSign.exists_signMap_mk_eq`: skein modules.
* `Published2.Links.SkeinSign.exists_linkingSignMap_eq`: the sign given by self-linking numbers in
  `ℝ³`.
* `Published2.Links.SkeinSign.isSignFunction_of_stack`: the signs of a thickened surface.
* `Published2.Links.SkeinSign.signHom_sign`, `Published2.Links.SkeinSign.exists_signHom_eq`: skein
  algebras.
-/

open Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinSign

open Published2.SkeinSign

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} (R : Type*) [CommRing R] (A : Rˣ)
  {s : FramedLink I M → ℤˣ}
  (h₁ : ∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L')
  (h₂ : ∀ L L₀ L₁ : FramedLink I M, IsSkeinTriple o L L₀ L₁ → s L₀ = -s L ∧ s L₁ = -s L)
  (h₃ : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L)

/-- **The change of sign of the parameter** of a skein module given by a sign of framed links is the
only linear map that sends the class of every framed link `L` to `s(L)` times the class of `L`. -/
theorem eq_signMap (φ : SkeinModule o R A →ₗ[R] SkeinModule o R (-A))
    (hφ : ∀ L, φ (SkeinModule.mk o R A L) = ((s L : ℤ) : R) • SkeinModule.mk o R (-A) L) :
    φ = SkeinModule.signMap o R A s h₁ h₂ h₃ (-A) rfl :=
  SkeinModule.hom_ext _ _ _ fun L =>
    (hφ L).trans (SkeinModule.signMap_mk o R A s h₁ h₂ h₃ (-A) rfl L).symm

variable [T2Space M] (hE : Module.finrank ℝ E = 3)

/-- For the sign given by a spin structure it is **Barrett's isomorphism**. -/
theorem signMap_sign (σ : RigidSpinStructure o) :
    have h := σ.isSignFunction_sign (M := M) hE.symm
    SkeinModule.signMap o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
      (-A) rfl = (moduleEquiv hE σ R A).toLinearMap :=
  rfl

/-- The same for the isomorphism of the proofs. -/
theorem signEquiv_sign (σ : RigidSpinStructure o) :
    have h := σ.isSignFunction_sign (M := M) hE.symm
    SkeinModule.signEquiv o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
      (-A) rfl = moduleEquiv hE σ R A :=
  rfl

/-- In a connected manifold the change of sign of the parameter given by a sign that is
multiplicative for disjoint unions is Barrett's isomorphism for a spin structure. -/
theorem exists_signMap_eq [ConnectedSpace M] (hs : IsSignFunction o s) :
    ∃ σ : RigidSpinStructure o, SkeinModule.signMap o R A s hs.eq_of_isotopic
      hs.eq_neg_of_smoothing hs.eq_of_trivialUnion (-A) rfl =
        (moduleEquiv hE σ R A).toLinearMap := by
  obtain ⟨-, σ, rfl⟩ := isBarrettSign_iff_exists_sign.1 ((isBarrettSign_iff hE.symm).2 hs)
  exact ⟨σ, rfl⟩

/-- In a connected manifold with a spin structure `σ` the change of sign of the parameter given by
any sign is Barrett's isomorphism for `σ`, multiplied on the class of a framed link by a sign that
depends only on the class of the link in the first homology with coefficients `ℤ/2`. -/
theorem exists_signMap_mk_eq [ConnectedSpace M] (σ : RigidSpinStructure o) (x : M) :
    ∃ g : ModTwoClass M x → ℤˣ, (∀ L, s L = g (L.modTwoClass x) * σ.sign L) ∧
      ∀ L, SkeinModule.signMap o R A s h₁ h₂ h₃ (-A) rfl (SkeinModule.mk o R A L) =
        ((g (L.modTwoClass x) : ℤ) : R) • moduleEquiv hE σ R A (SkeinModule.mk o R A L) := by
  have h := σ.isSignFunction_sign (M := M) hE.symm
  obtain ⟨g, hg⟩ := exists_eq_modTwoClass (f := fun L => s L * σ.sign L) o hE x
    (fun L L' hL => by rw [h₁ L L' hL, h.eq_of_isotopic L L' hL])
    (fun L L₀ L₁ hL => by
      rw [(h₂ L L₀ L₁ hL).1, (h₂ L L₀ L₁ hL).2, (h.eq_neg_of_smoothing L L₀ L₁ hL).1,
        (h.eq_neg_of_smoothing L L₀ L₁ hL).2, neg_mul_neg]
      exact ⟨rfl, rfl⟩)
    (fun L L' hL => by rw [h₃ L L' hL, h.eq_of_trivialUnion L L' hL])
  have hs (L : FramedLink I M) : s L = g (L.modTwoClass x) * σ.sign L := by
    rw [← hg, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨g, hs, fun L => ?_⟩
  rw [SkeinModule.signMap_mk, hs, Units.val_mul, Int.cast_mul, mul_smul]
  exact congrArg _ (SkeinModule.signMap_mk o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing
    h.eq_of_trivialUnion (-A) rfl L).symm

omit [T2Space M] in
/-- The parity of the total self-linking number is a sign function of the framed links of a part of
`ℝ³`. -/
theorem isSignFunction_linkingSign {J : M → EuclideanSpace ℝ (Fin 3)} (hJ : ContMDiff I (𝓡 3) ∞ J)
    (hinj : Function.Injective J) (ho : o.Preserves (Manifold.Orientation.euclidean 3) J) :
    IsSignFunction o fun L : FramedLink I M =>
      (L.map J : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).linkingSign where
  eq_of_isotopic _ _ h := (h.map hJ hinj ho).linkingSign_eq
  eq_neg_of_smoothing _ _ _ h := (h.map hJ hinj ho).linkingSign_eq
  eq_of_trivialUnion _ _ h := (h.map hJ hinj ho).linkingSign_eq
  eq_mul_of_union L L' L'' hd hu := by
    refine linkingSign_union ?_ ?_
    · rw [FramedLink.coe_map hJ hinj ho, FramedLink.coe_map hJ hinj ho]
      exact (Set.disjoint_image_iff hinj).2 hd
    · rw [FramedLink.coe_map hJ hinj ho, FramedLink.coe_map hJ hinj ho,
        FramedLink.coe_map hJ hinj ho, hu, Set.image_union]

/-- **The change of sign of the parameter** given by self-linking numbers in `ℝ³` is, for a
connected part of `ℝ³`, Barrett's isomorphism for a spin structure. -/
theorem exists_linkingSignMap_eq [ConnectedSpace M] {J : M → EuclideanSpace ℝ (Fin 3)}
    (hJ : ContMDiff I (𝓡 3) ∞ J) (hinj : Function.Injective J)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) J) :
    ∃ σ : RigidSpinStructure o, SkeinModule.linkingSignMap o R A hJ hinj ho (-A) rfl =
      (moduleEquiv hE σ R A).toLinearMap :=
  exists_signMap_eq R A hE (isSignFunction_linkingSign hJ hinj ho)

include h₁ h₂ h₃ in
/-- Two framed links with the same class at `A = -1` have the same sign if they have the same value
of one sign function. -/
theorem sign_eq_of_mk_eq {t : FramedLink I M → ℤˣ} (ht : IsSignFunction o t) {K K' : FramedLink I M}
    (h : SkeinModule.mk o ℂ (-1) K = SkeinModule.mk o ℂ (-1) K') (htK : t K = t K') :
    s K = s K' := by
  have hφ := SkeinModule.signEquiv_mk o ℂ (-1) s h₁ h₂ h₃ (- -1) rfl
  have hψ := SkeinModule.signEquiv_mk o ℂ (-1) t ht.eq_of_isotopic ht.eq_neg_of_smoothing
    ht.eq_of_trivialUnion (- -1) rfl
  have hu (u : ℤˣ) : ((u : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 u.ne_zero
  have h1 := congrArg (SkeinModule.signEquiv o ℂ (-1) t ht.eq_of_isotopic ht.eq_neg_of_smoothing
    ht.eq_of_trivialUnion (- -1) rfl) h
  rw [hψ, hψ, htK] at h1
  have h2 := smul_right_injective _ (hu (t K')) h1
  have h0 : SkeinModule.mk o ℂ (- -1) K' ≠ 0 := fun h0 => by
    have h3 : SkeinModule.mk o ℂ (-1) K' = 0 :=
      (SkeinModule.signEquiv o ℂ (-1) t ht.eq_of_isotopic ht.eq_neg_of_smoothing
        ht.eq_of_trivialUnion (- -1) rfl).map_eq_zero_iff.1 (by rw [hψ, h0, smul_zero])
    have h4 := congrArg (SkeinModule.augmentation o ℂ (-1) (by norm_num)) h3
    rw [SkeinModule.augmentation_mk, map_zero] at h4
    exact pow_ne_zero _ (by norm_num) h4
  have h3 := congrArg (SkeinModule.signEquiv o ℂ (-1) s h₁ h₂ h₃ (- -1) rfl) h
  rw [hφ, hφ, h2] at h3
  exact Units.ext (Int.cast_injective (smul_left_injective ℂ h0 h3))

end Module

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F} {s : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℤˣ}

omit [FiniteDimensional ℝ E] in
/-- The two parts of a stack are disjoint. -/
theorem disjoint_stack (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    Disjoint (L₁.stack ∅ : Set (F × ℝ)) (FramedLink.stack ∅ L₂ : Set (F × ℝ)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ (⟨p, -, rfl⟩ | ⟨p, hp, -⟩) (⟨q, hq, -⟩ | ⟨q, -, h⟩)
  exacts [hq, ((Height.down_neg q.2).trans (Height.up_pos p.2)).ne (congrArg Prod.snd h), hp, hp]

/-- A sign function of a thickened surface is multiplicative for stacking. -/
theorem sign_stack (hs : IsSignFunction (thickenedOrientation o) s)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : s (L₁.stack L₂) = s L₁ * s L₂ := by
  rw [← hs.eq_of_isotopic _ _ (FramedLink.stack_empty_isotopic L₁),
    ← hs.eq_of_isotopic _ _ (FramedLink.empty_stack_isotopic L₂)]
  exact hs.eq_mul_of_union _ _ _ (disjoint_stack L₁ L₂) (by simp [FramedLink.coe_stack])

/-- The empty link has sign `1`. -/
theorem sign_empty (hs : IsSignFunction (thickenedOrientation o) s) : s ∅ = 1 :=
  left_eq_mul.1 (hs.eq_mul_of_union ∅ ∅ ∅ (by simp) (by simp))

variable (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The change of sign of the parameter** of a skein algebra given by a spin structure of the
thickened surface is Barrett's isomorphism. -/
theorem signHom_sign (σ : RigidSpinStructure (thickenedOrientation o)) :
    have h := σ.isSignFunction_sign (M := F × ℝ) (by simp [hE])
    SkeinAlgebra.signHom R σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
      (sign_stack h) (sign_empty h) A (-A) rfl = (algebraEquiv hE σ R A).toAlgHom :=
  rfl

variable [ConnectedSpace F] [SecondCountableTopology F]
  (h₁ : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), L.IsotopicB L' → s L = s L')
  (h₂ : ∀ L L₀ L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
    IsSkeinTriple (thickenedOrientation o) L L₀ L₁ → s L₀ = -s L ∧ s L₁ = -s L)
  (h₃ : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
    IsTrivialUnion (thickenedOrientation o) L L' → s L' = s L)

include hE h₁ h₂ h₃ in
/-- **The signs of a thickened surface.** For a connected surface a sign of the framed links of its
thickening that is multiplicative for stacking is multiplicative for disjoint unions. -/
theorem isSignFunction_of_stack (hm : ∀ L₁ L₂, s (L₁.stack L₂) = s L₁ * s L₂) :
    IsSignFunction (thickenedOrientation o) s := by
  have hE' : Module.finrank ℝ (E × ℝ) = 3 := by simp [hE]
  refine ⟨h₁, h₂, h₃, fun L L' L'' hd hu => ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (F × ℝ))
  obtain ⟨t, t₁, t₂, t₃, t₄⟩ := exists_sign_framedLink (thickenedOrientation o) hE'
  have ht : IsSignFunction (thickenedOrientation o) t := ⟨t₁, t₂, t₃, t₄⟩
  obtain ⟨ψ, -, hψ, -⟩ := exists_linearEquiv_charRing_of_exists_linearEquiv _ x
    (exists_linearEquiv_groupSkeinAlgebra (thickenedOrientation o) hE' x)
    (CharacterVariety.GroupSkeinAlgebra.toCharRing_injective ℂ (FundamentalGroup (F × ℝ) x))
  have h : SkeinModule.mk (thickenedOrientation o) ℂ (-1) L'' =
      SkeinModule.mk (thickenedOrientation o) ℂ (-1) (L.stack L') := ψ.injective <| by
    rw [hψ L L' L'' hd hu,
      ← SkeinModule.mk_eq_of_isotopic _ ℂ (-1) (FramedLink.stack_empty_isotopic L),
      ← SkeinModule.mk_eq_of_isotopic _ ℂ (-1) (FramedLink.empty_stack_isotopic L')]
    exact (hψ _ _ _ (disjoint_stack L L') (by simp [FramedLink.coe_stack])).symm
  rw [← hm]
  exact sign_eq_of_mk_eq h₁ h₂ h₃ ht h ((t₄ L L' L'' hd hu).trans (sign_stack ht L L').symm)

/-- **The change of sign of the parameter** of the skein algebra of a connected surface is always
Barrett's isomorphism for a spin structure of the thickened surface. -/
theorem exists_signHom_eq (hm : ∀ L₁ L₂, s (L₁.stack L₂) = s L₁ * s L₂) (h₀ : s ∅ = 1) :
    ∃ σ : RigidSpinStructure (thickenedOrientation o),
      SkeinAlgebra.signHom R s h₁ h₂ h₃ hm h₀ A (-A) rfl = (algebraEquiv hE σ R A).toAlgHom := by
  have hE' : 3 = Module.finrank ℝ (E × ℝ) := by simp [hE]
  obtain ⟨-, σ, rfl⟩ := isBarrettSign_iff_exists_sign.1
    ((isBarrettSign_iff hE').2 (isSignFunction_of_stack hE h₁ h₂ h₃ hm))
  exact ⟨σ, rfl⟩

end Algebra

end Published2.Links.SkeinSign
