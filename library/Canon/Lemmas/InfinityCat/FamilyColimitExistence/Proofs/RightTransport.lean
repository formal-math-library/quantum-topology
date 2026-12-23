import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.PrLDuality.RightMaps
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection

/-!
# Right adjoint transport in a family of presentable infinity-categories

If the fibres of a coCartesian fibration are presentable and its associated functors preserve
small colimits, these have right adjoints, so there are Cartesian lifts, and over each edge a
morphism of `PrR` with a transformation to the identity that has Cartesian components (Lurie,
*Higher topos theory*, Corollary 5.2.2.5 and Corollary 5.5.2.9).

## Main results

* `InfinityCat.hasRightAdjointTransport_of_presentable`
* `InfinityCat.exists_cartesian_transformation`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)

include hp hfib hF in
/-- The transports have right adjoints. -/
theorem hasRightAdjointTransport_of_presentable : HasRightAdjointTransport p := fun s t f => by
  obtain ⟨hC, hs⟩ := hfib s
  obtain ⟨hD, ht⟩ := hfib t
  obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
  obtain ⟨σ, -, ha⟩ := exists_section_terminalPart
    (hasTerminalArrows_of_preservesSmallColimits hs ht (hF s t f T hT))
  exact ⟨hC, hD, T, _, hT, ha⟩

include hp hfib hF in
/-- **Cartesian transformations from morphisms of `PrR`.** -/
theorem exists_cartesian_transformation [Quasicategory S] {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ (G : (fibre p t : SSet.{u}) ⟶ fibre p s) (h : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ X),
      IsRightMap.{w} G ∧ h ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
        ι₀ ≫ h = G ≫ (fibre p s).ι ∧ ι₁ ≫ h = (fibre p t).ι ∧
        ∀ d, SSet.IsCartesianEdge p
          (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h)) := by
  have := hp.1
  obtain ⟨hC, hs⟩ := hfib s
  obtain ⟨hD, ht⟩ := hfib t
  obtain ⟨T, hT⟩ := hp.exists_isAssociatedFunctor f
  obtain ⟨h, hh, hh₀, hh₁⟩ := hT
  let e : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm f.edge
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = s :=
    (yonedaEquiv_symm_app_zero _).trans f.src_eq
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = t :=
    (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  choose q hq₀ hqp hq using fun d : (fibre p t : SSet.{u}) _⦋0⦌ =>
    exists_isCartesianEdge_of_adjunction hp (hasRightAdjointTransport_of_presentable hp hfib hF) f
      d.1 ((vertex_mem_fibre_iff _ _ _).1 d.2)
  obtain ⟨G, h', ⟨adj⟩, hp', h₀, h₁, hq'⟩ := exists_adjunction_of_isCartesianEdge (p := p)
    (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) e (fibre p s).ι
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₀))),
      Subcomplex.lift_ι _ _⟩)
    (fibre p t).ι ((fibre_ι_comp p t).trans (congrArg SSet.const he₁.symm))
    (fun g hg => ⟨Subcomplex.lift g (range_le_fibre _ _ _ (hg.trans (congrArg SSet.const he₁))),
      Subcomplex.lift_ι _ _⟩)
    (ObjectProperty.homMk T) h
    (by rw [Equiv.apply_symm_apply]; exact hh) hh₀ hh₁
    q (fun d => (hqp d).trans (Equiv.apply_symm_apply _ _).symm) hq₀ hq
  exact ⟨G.hom, h', isRightMap_of_adjunction hs ht adj, hp', h₀, h₁, fun d => hq' d ▸ hq d⟩

end InfinityCat
