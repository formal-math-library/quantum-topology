import Canon.Lemmas.InfinityCat.AdjunctionRetract

/-!
# Left adjoints preserving compact objects

If the right adjoint of an adjunction of quasicategories preserves `κ`-filtered colimits, the left
adjoint carries `κ`-compact objects to `κ`-compact objects: over each colimit cocone the arrows
out of `F x` are a retract up to homotopy of the arrows out of `x` to the image cocone, and
compactness says that a base change of these is a weak equivalence.

See more: Lurie, *Higher topos theory*, Proposition 5.5.7.2 (1); Gaitsgory–Rozenblyum, Chapter 1,
Lemma 7.1.5.

## Main results

* `InfinityCat.Adjunction.isCardinalCompact_app`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A left adjoint whose right adjoint preserves `κ`-filtered colimits carries `κ`-compact
objects to `κ`-compact objects. -/
theorem isCardinalCompact_app (adj : InfinityCat.Adjunction F G) {κ : Cardinal.{w}}
    (hG : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D.obj)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone c →
        MapsToColimit G.hom c)
    {x : C.obj _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} κ x) :
    SSet.IsCardinalCompact.{w} κ (F.hom.app _ x) := by
  intro K hK p c hfil hcol
  obtain ⟨c', -, hl, hc'⟩ := hG K hK p c hfil hcol
  have hcoc : coconeHomotopy c' = coconeHomotopy c ≫ G.hom := by
    rw [← coconeHomotopy_coconeSpaceMap]
    exact congrArg (fun l => ((Δ[1] : SSet.{u}) ◁
      (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm l))) ≫ (ihom.ev Δ[1]).app C.obj)
      (hl.trans (coconeLegs_coconeSpaceMap G.hom p c).symm)
  obtain ⟨Φ, Ψ, H, -, hΦ, hΨ, ⟨H₀, H₁, hH⟩, -⟩ := adj.exists_comma_equivalence x
  obtain ⟨rA, hA⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj) (coconeHomotopy c) (Category.comp_id _)
  obtain ⟨rM, hM⟩ := exists_isPullback_comma_precomp (SSet.const (X := Δ[0]) x) G.hom
    (coconeHomotopy c) hcoc.symm
  exact isWeakEquivalence_fst_of_retract_over hA hM _ Φ hΦ Ψ hΨ H H₀ H₁ hH
    (hx K hK (p ≫ G.hom) c' hfil hc')

end InfinityCat.Adjunction
