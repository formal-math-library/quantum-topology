/-
Colimits of a family of diagrams depending on a parameter.
-/
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Colimits depending on a parameter

In a quasicategory `E` the cones on `K`-indexed diagrams, taken over the point, lie over the
diagrams, and a colimit cone is initial over them.  So a family of diagrams `H : X ⊗ K ⟶ E`, each of which has a colimit, has
a map `X ⟶ E` of colimits with a family of colimit cones: the colimit functor.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.

## Main results

* `InfinityCat.relativeCones.isInitialOver_toDiagrams_terminalFrom`: colimit cones are initial over diagrams.
* `InfinityCat.exists_colimitFamily`: the colimit of a family of diagrams.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K E : SSet.{u}} [SSet.Quasicategory E]

/-- A colimit cocone, as a cone over the point, is initial over the diagrams. -/
theorem relativeCones.isInitialOver_toDiagrams_terminalFrom
    {z : (relativeCones (terminal.from E) K) _⦋0⦌}
    (hz : IsColimitCocone (relativeCones.coneAt z) (relativeCones.apexAt z)) :
    IsInitialOver (relativeCones.toDiagrams (terminal.from E) K) z := by
  intro n σ τ hστ hσ
  subst hσ
  obtain ⟨F, w, hFG, hwv, hF₀, hF₁⟩ := exists_cone_extension (relativeDiagrams.diagram τ)
    (relativeCones.cone σ) (relativeCones.apex σ)
    (by rw [← relativeCones.diagram_comp_toDiagrams, hστ, relativeDiagrams.diagram_natural])
    (relativeCones.ι₁_cone σ) (by
      rw [relativeCones.coneAt_app] at hz
      exact hz)
  obtain ⟨l, hl, hlv⟩ := relativeCones.exists_hom F w hF₁ (terminal.hom_ext _ _)
  refine ⟨l, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)⟩
  · rw [relativeCones.cone_natural, hl, hFG]
  · rw [← hwv, ← hlv]
    exact Category.assoc _ _ _
  · rw [relativeCones.diagram_comp_toDiagrams, hl, hF₀]

/-- **The colimit functor.**  A family of diagrams in a quasicategory, each of which has a
colimit, has a family of colimit cocones, whose cone points form a map out of the parameters. -/
theorem exists_colimitFamily {X : SSet.{u}} (H : K ⊗ X ⟶ E)
    (hH : ∀ x : X _⦋0⦌, ∃ (h : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₀ ≫ h = lift (𝟙 K) (SSet.const x) ≫ H ∧ IsColimitCocone h y) :
    ∃ (G : (K ⊗ X) ⊗ Δ[1] ⟶ E) (a : X ⟶ E), ι₀ ≫ G = H ∧ ι₁ ≫ G = snd K X ≫ a ∧
      ∀ x : X _⦋0⦌, IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x) := by
  obtain ⟨D, hD, -⟩ := relativeDiagrams.exists_hom (p := terminal.from E) H (terminal.from X)
    (terminal.hom_ext _ _)
  have hz : ∀ x : X _⦋0⦌, ∃ z : (relativeCones (terminal.from E) K) _⦋0⦌,
      IsColimitCocone (relativeCones.coneAt z) (relativeCones.apexAt z) ∧
        (relativeCones.toDiagrams (terminal.from E) K).app _ z = D.app _ x := by
    intro x
    obtain ⟨h, y, h₀, hy⟩ := hH x
    obtain ⟨g, hg, hgv⟩ := relativeCones.exists_hom (p := terminal.from E)
      (fst K Δ[0] ▷ Δ[1] ≫ h) (SSet.const y)
      (by rw [ι₁_comp_assoc, hy.1, SSet.comp_const, SSet.comp_const]) (terminal.hom_ext _ _)
    have hx : SSet.yonedaEquiv.symm x = SSet.const x := SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const x).symm)
    refine ⟨g.app _ (SSet.yonedaEquiv (𝟙 _)), ?_, ?_⟩
    · rw [relativeCones.coneAt_app, hg, ← Category.assoc, ← comp_whiskerRight, lift_fst,
        id_whiskerRight, Category.id_comp]
      rw [show relativeCones.apexAt (g.app _ (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = y from
        congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) hgv |>.trans
          (SSet.yonedaEquiv_const y)]
      exact hy
    · have e : g ≫ relativeCones.toDiagrams (terminal.from E) K = SSet.yonedaEquiv.symm x ≫ D := by
        refine relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)
        rw [relativeCones.diagram_comp_toDiagrams, hg, relativeDiagrams.diagram_natural, hD,
          ι₀_comp_assoc, h₀, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          Category.comp_id, SSet.comp_const]
        refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · simp
        · rw [lift_snd, whiskerLeft_snd, hx, SSet.comp_const]
      have e' := congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) e
      refine e'.trans (congrArg (D.app _) ?_)
      rw [hx]
      exact SSet.yonedaEquiv_const x
  choose c hc₁ hc₂ using hz
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex c
  obtain ⟨F, hF, hFH⟩ := IsInitialOver.exists_extension
    (π := relativeCones.toDiagrams (terminal.from E) K) (vertexSubcomplex X)
    mem_vertexSubcomplex f D
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_
      obtain ⟨x, rfl⟩ := exists_eq_map_const b
      change (relativeCones.toDiagrams _ K).app d (f.app d _) = D.app d (X.map _ x)
      refine (congrArg ((relativeCones.toDiagrams _ K).app d) ((NatTrans.naturality_apply f _ _).trans
        (congrArg (fun z => (relativeCones (terminal.from E) K).map _ z) (hf x)))).trans ?_
      refine (NatTrans.naturality_apply (relativeCones.toDiagrams _ K) _ _).trans ?_
      refine (congrArg (fun z => (relativeDiagrams (terminal.from E) K).map _ z) (hc₂ x)).trans ?_
      exact (NatTrans.naturality_apply D _ _).symm)
    (fun n b _ _ => by
      rw [hf]
      exact relativeCones.isInitialOver_toDiagrams_terminalFrom (hc₁ _))
  refine ⟨relativeCones.cone F, relativeCones.apex F, ?_, relativeCones.ι₁_cone F, fun x => ?_⟩
  · rw [← relativeCones.diagram_comp_toDiagrams, hFH, hD]
  · have h := hc₁ x
    have e : c x = F.app _ x := by
      rw [← hf x, ← hF]
      rfl
    rw [e, relativeCones.coneAt_app] at h
    exact h

end InfinityCat
