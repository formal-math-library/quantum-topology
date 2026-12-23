/-
The vertical Euler class of the universal bundle of closed surfaces does not depend on the choices.
-/
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction
import Canon.Lemmas.StableMappingClass.BoundaryTwist.OneCircle
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Unique
import Canon.Lemmas.StableMappingClass.Capping.Existence
import Canon.Lemmas.StableMappingClass.Capping.SurfaceChange
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.ExtensionClass.Transport
import Canon.Lemmas.StableMappingClass.FibreIntegral.CappingTransfer
import Canon.Lemmas.StableMappingClass.Gluing.CappingDiffeo
import Canon.Lemmas.StableMappingClass.Gluing.ComplConnected
import Canon.Lemmas.StableMappingClass.Kappa.InnerAutomorphism
import Canon.Lemmas.Surface.BorderedClassification
import Canon.FurtherTheorems.MMMClass

/-!
# The vertical Euler class of the universal bundle of closed surfaces

The Euler class is defined through a surface with boundary that is capped by a disc around the
marked point.  Two such cappings differ by a diffeomorphism of the closed surface that fixes the
point, which acts on the mapping classes by an inner automorphism, so any capping may be taken.

## Main results

* `FurtherTheorems.MMMClass.IsEulerClass.isExtensionClass`: any capping gives the class.
* `FurtherTheorems.MMMClass.IsEulerClass.map_congr`: the class is natural for diffeomorphisms.
* `FurtherTheorems.MMMClass.existsUnique_isEulerClass`: there is exactly one class.
-/

open Set Function groupCohomology CategoryTheory StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.MMMClass

variable {k : Type} [CommRing k] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {x : S}

/-- A diffeomorphism of the surface itself acts trivially on the cohomology of its mapping class
group. -/
theorem map_congr_self (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (ho : o.Preserves o h) {P : Set S} (hP : h '' P = P)
    {n : ℕ} (a : groupCohomology (Rep.trivial k (Surface.Mod o P) k) n) :
    groupCohomology.map (Published2.MappingClass.congr h ho hP).toMonoidHom
      (𝟙 (Rep.trivial k (Surface.Mod o P) k)) n a = a := by
  let η : Surface.diffeoGroup o P :=
    ⟨h.toHomeomorph, ⟨⟨h.contMDiff, h.symm.contMDiff, ho⟩, fun y hy => ?_⟩, hP⟩
  · have e : Published2.MappingClass.congr h ho hP = MulAut.conj (QuotientGroup.mk η) := by
      refine MulEquiv.ext fun φ => ?_
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
      rfl
    rw [e]
    exact map_conj _ a
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

/-- **The Euler class is natural** for orientation-preserving diffeomorphisms. -/
theorem IsEulerClass.map_congr {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    {o' : Manifold.Orientation (𝓡 2) S'} {x' : S'}
    {e : groupCohomology (Rep.trivial k (Surface.Mod o' ({x'} : Set S')) k) 2}
    (he : IsEulerClass k o' x' e) (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (ho : o.Preserves o' h)
    (hx : h '' {x} = {x'}) :
    IsEulerClass k o x (groupCohomology.map (Published2.MappingClass.congr h ho hx).toMonoidHom
      (𝟙 (Rep.trivial k (Surface.Mod o ({x} : Set S)) k)) 2 e) := by
  obtain ⟨S₁, i₁, i₂, i₃, o₁, f, cap, t, hf, hxf, hcap, ht, he⟩ := he
  have hx' : h.symm '' {x'} = {x} := by
    rw [← hx, image_image]
    simp
  have hxx : h x = x' := by simpa using hx
  have hcap' := hcap.congr_comp h.symm ho.diffeomorph_symm hx'
  refine ⟨S₁, i₁, i₂, i₃, o₁, h.symm ∘ f, _, t, hf.congr_comp h.symm ho.diffeomorph_symm, ?_,
    hcap', ht, ?_⟩
  · rintro ⟨p, hp⟩
    exact hxf ⟨p, by rw [← hxx, ← hp]; simp⟩
  · rw [congr_symm h ho hx hx']
    exact he.map_mulEquiv (q' := (Published2.MappingClass.congr h ho hx).symm.toMonoidHom.comp cap)
      (MulEquiv.refl _) (Published2.MappingClass.congr h ho hx).symm fun _ => rfl

/-- **Any capping gives the Euler class** of a closed surface: the class of the central extension by
the left boundary twist does not depend on the surface with boundary, on the gluing or on the
capping. -/
theorem IsEulerClass.isExtensionClass {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) {S₁ : Type} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {f : S₁ → S}
    {cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod o ({x} : Set S)}
    {t : Surface.Mod o₁ (∅ : Set S₁)} (hf : IsGluingOn o₁ o f 0 1) (hx : x ∉ range f)
    (hcap : IsPointedExtensionHom o₁ o x cap f) (ht : IsLeftBoundaryTwist o₁ t) :
    IsExtensionClass cap t e := by
  obtain ⟨S₂, _, _, _, o₂, f₂, cap₂, t₂, hf₂, hx₂, hcap₂, ht₂, he⟩ := he
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  have h₁ := hf.isOfType_of_disc hS
  have h₂ := hf₂.isOfType_of_disc hS
  have := h₁.compactSpace
  have := h₁.t2Space
  have := h₂.t2Space
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o₁ o₂ h₁ h₂
  have hb := (isPathConnected_boundary_model_of_isOfType h₁).isConnected.isPreconnected
  have hb₂ := (isPathConnected_boundary_model_of_isOfType h₂).isConnected.isPreconnected
  -- the second capping as one of the first surface
  have hf₃ := hf₂.comp_congr Φ hΦ
  have hcap₃ := hcap₂.comp_congr Φ hΦ
  have hx₃ : x ∉ range (f₂ ∘ Φ) := fun ⟨p, hp⟩ => hx₂ ⟨_, hp⟩
  -- a diffeomorphism that compares the gluings and fixes the point
  obtain ⟨y, hy⟩ := (isPathConnected_boundary_model_of_isOfType h₁).nonempty
  obtain ⟨b, hbe, -, -, -, hbr, -⟩ := exists_boundaryAction_eq_conj hb ht hy
  have : Nonempty S₁ := ⟨y⟩
  obtain ⟨h, k, hs, hs', ho, hhk⟩ := exists_diffeomorph_comp_eq_of_isGluingOn hf hf₃
  have hhx : h x ∉ range (f₂ ∘ Φ) := by
    rintro ⟨p, hp⟩
    obtain ⟨p, rfl⟩ := (k : S₁ ≃ₜ S₁).surjective p
    exact hx ⟨p, h.injective ((hhk p).trans hp)⟩
  obtain ⟨φ, hφx, hφf, hφo⟩ := exists_diffeomorph_apply_eq_fixing_range hf₃.isClosedEmbedding
    hf₃.contMDiff hf₃.preserves (bottomCircle hbe.continuous)
    (fun z w hzw => (Prod.ext_iff.1 (hbe.injective hzw)).1) hbr hhx hx₃
  let H : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S := (⟨h.toEquiv, hs, hs'⟩ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S).trans φ
  have hHo : o.Preserves o H := Manifold.Orientation.Preserves.diffeomorph_trans
    (f := (⟨h.toEquiv, hs, hs'⟩ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)) ho hφo
  have hHx : H '' {x} = {x} := image_singleton.trans (congrArg singleton hφx)
  let K : S₁ ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S₁ := ⟨(k : S₁ ≃ₜ S₁).toEquiv, Surface.contMDiff_of_mem_diffeoGroup k.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup k.2⟩
  have hK : o₁.Preserves o₁ K := k.2.1.1.2.2
  -- the two cappings along one gluing are equal
  have hcomp : (Published2.MappingClass.congr H hHo hHx).toMonoidHom.comp cap =
      (cap₂.comp (Published2.MappingClass.congr Φ hΦ (image_empty Φ)).toMonoidHom).comp
        (Published2.MappingClass.congr K hK (image_empty K)).toMonoidHom := by
    have h1 := hcap.congr_comp H hHo hHx
    have h2 := hcap₃.comp_congr K hK
    rw [show H ∘ f = (f₂ ∘ Φ) ∘ K from
      funext fun p => (congrArg φ (hhk p)).trans (hφf ((k : S₁ ≃ₜ S₁) p))] at h1
    exact MonoidHom.ext fun ψ => (h1 ψ _).2 ((h2 ψ _).1 rfl)
  let a : Surface.Mod o₁ (∅ : Set S₁) ≃* Surface.Mod o₂ (∅ : Set S₂) :=
    (Published2.MappingClass.congr K hK (image_empty K)).trans
      (Published2.MappingClass.congr Φ hΦ (image_empty Φ))
  have hat : a t = t₂ := ((ht.congr K hK).congr Φ hΦ).eq_of_isPreconnected hb₂ ht₂
  have h3 := he.map_mulEquiv (q' := cap) a.symm (Published2.MappingClass.congr H hHo hHx).symm
    fun ψ => (MulEquiv.eq_symm_apply _).2
      ((DFunLike.congr_fun hcomp (a.symm ψ)).trans (congrArg cap₂ (a.apply_symm_apply ψ)))
  rw [← hat, a.symm_apply_apply] at h3
  exact map_congr_self H hHo hHx e ▸ h3

/-- On a connected surface without boundary an orientation-preserving diffeomorphism carries one
given point to another. -/
theorem exists_diffeomorph_image_singleton [T2Space S] [ConnectedSpace S]
    (o : Manifold.Orientation (𝓡 2) S) (x y : S) :
    ∃ h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, o.Preserves o h ∧ h '' {x} = {y} := by
  obtain ⟨h, hh, -, ho, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ x) (mem_univ y)
  exact ⟨h, ho o, image_singleton.trans (congrArg singleton hh)⟩

variable (k) in
/-- **There is exactly one Euler class** at each point of a closed surface of positive genus. -/
theorem existsUnique_isEulerClass {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (o : Manifold.Orientation (𝓡 2) S) (x : S) : ∃! e, IsEulerClass k o x e := by
  have := hS.t2Space
  have := hS.connectedSpace
  obtain ⟨S₁, _, _, _, o₁, Sg, f, x₀, cap, t, h₁, hf, hxf, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact g
  obtain ⟨e, he⟩ := exists_isExtensionClass (k := k) hs hc (not_isOfFinOrder_boundaryTwist h₁ hg ht)
    hk
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType o Sg.orientation hS Sg.isOfType
  obtain ⟨h, ho, hx⟩ := exists_diffeomorph_image_singleton o x (Φ.symm x₀)
  refine existsUnique_of_exists_of_unique ⟨_, IsEulerClass.map_congr (o := o) (x := x)
    ⟨S₁, _, _, _, o₁, f, cap, t, hf, hxf, hcap, ht, he⟩ (h.trans Φ) (ho.diffeomorph_trans hΦ) ?_⟩
    fun e e' he he' => ?_
  · rw [Diffeomorph.coe_trans, image_comp, hx, image_singleton, Φ.apply_symm_apply]
  · obtain ⟨S₂, _, _, _, o₂, f₂, cap₂, t₂, hf₂, hx₂, hcap₂, ht₂, he'⟩ := he'
    exact (he.isExtensionClass hS hf₂ hx₂ hcap₂ ht₂).unique he'

end FurtherTheorems.MMMClass
