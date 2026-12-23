import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.PrRLimits.OrthTransformation
import Canon.Lemmas.InfinityCat.OverSliceColimit

/-!
# Colimits of small diagrams of compact objects

The apex of a colimit cocone on a diagram with fewer than `κ` cells whose values at vertices are
`κ`-compact is `κ`-compact: a lift of the cone to a slice is good with its base, and restriction
to the cone point loses nothing (Lurie, *Higher topos theory*, Corollary 5.3.4.15).

## Main results

* `InfinityCat.IsGoodDiagram.restrict_of_isOrth`: goodness passes to orthogonal subdiagrams.
* `InfinityCat.IsColimitCocone.isCardinalCompact`: the closure.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A part of a good diagram that is orthogonal to all fat slices over objects is good. -/
theorem IsGoodDiagram.restrict_of_isOrth {D K N N' : SSet.{u}} {π : K ⟶ D} (i : N' ⟶ N)
    (q : N ⟶ D) (h : ∀ z : D _⦋0⦌, IsOrth (altSliceOver.forget (yonedaEquiv.symm z : Δ[0] ⟶ D)) q i)
    (hq : IsGoodDiagram π q) : IsGoodDiagram π (i ≫ q) := by
  intro n k u v hu hv
  rw [Category.comp_id] at hv
  subst hv
  rw [comp_const] at hu
  obtain ⟨u', -, hu'⟩ := sliceOver.exists_lift_of_isOrth i q h (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex)
    (k := k) (Subcomplex.isInitialBot.to _) u (Subcomplex.isInitialBot.hom_ext _ _) hu
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hw, hwp⟩ := hq n k u' (SSet.const k)
    (by rw [← sliceOver.restrict_proj i (q' := i ≫ q) rfl, reassoc_of% hu', hu, comp_const])
    (Category.comp_id _)
  exact ⟨k', e, H, U ≫ sliceOver.restrict π i rfl, hH, hH₀,
    by rw [Category.assoc, sliceOver.restrict_proj, hU],
    by rw [reassoc_of% hU₀, hu'], w ≫ sliceOver.restrict π i rfl,
    by rw [reassoc_of% hw], by rw [Category.assoc, sliceOver.restrict_proj, hwp]⟩

/-- **The apex of a colimit cocone on fewer than `κ` cells with compact values is compact.** -/
theorem IsColimitCocone.isCardinalCompact {C : SSet.{u}} [Quasicategory C] {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) {J : SSet.{u}} (hJ : HasCardinalLT (Σ n, J.nonDegenerate n) κ)
    {h : J ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)
    (hv : ∀ j : J _⦋0⦌, SSet.IsCardinalCompact.{w} κ ((ι₀ ≫ h).app _ j)) :
    SSet.IsCardinalCompact.{w} κ x := by
  refine isCardinalCompact_of_isGoodDiagram hκ.aleph0_le fun K hKs hK y π hπ g hg => ?_
  have := hK.1
  have := quasicategory_altSliceOver y
  have := mono_coneBase J
  have hx := hh.1
  -- the lift of the cone with point `g`
  obtain ⟨e⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) (cone J)
    (altSliceOver (yonedaEquiv.symm y))
  obtain ⟨G, hG, -, hGp⟩ := (LiftsHomotopiesFromOne.altSliceOver_forget y).isOrth_conePoint
    (coneDesc h x hx) (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (SSet.const g) e
    (by rw [const_comp, conePoint, coneDesc, pushout.inr_desc, comp_const, hg])
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  let H : cone J ⟶ altSliceOver (yonedaEquiv.symm y) :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
  have hH : conePoint J ≫ H = SSet.const g := by
    have h' := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[0] : SSet.{u})) ≫ ·) hG
    simp only [comp_const] at h'
    rw [← h', ← Category.assoc, ← Category.assoc]
    congr 1
  have hHp : H ≫ altSliceOver.forget _ = coneDesc h x hx := by
    rw [Category.assoc, hGp, lift_snd_assoc, Category.id_comp]
  let hD : J ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm y) := pushout.inl _ _ ≫ H
  have hD₁ : ι₁ ≫ hD = SSet.const g := by
    rw [← Category.assoc, pushout.condition, Category.assoc]
    exact (congrArg (_ ≫ ·) hH).trans (comp_const _ _)
  have hcol : InfinityCat.IsColimitCocone hD g := by
    refine IsColimitCocone.of_comp_forget hD₁ ?_
    rw [hg, show hD ≫ altSliceOver.forget _ = h by
      rw [Category.assoc, hHp, coneDesc, pushout.inl_desc]]
    exact hh
  have hHD : H = coneDesc hD g hD₁ :=
    pushout.hom_ext (by rw [coneDesc, pushout.inl_desc]) (by rw [coneDesc, pushout.inr_desc]; exact hH)
  have hbase : IsGoodDiagram π (coneBase J ≫ H) := by
    refine IsGoodDiagram.of_vertices hK hκ _ (fun j => ?_) hJ
    rw [const_comp]
    refine (hv j).isGoodDiagram hκ.aleph0_le hK hπ ?_
    refine Eq.trans ?_ (congrArg (fun φ : J ⟶ C => φ.app _ j) (coneBase_coneDesc h x hx))
    exact congrArg (fun φ : cone J ⟶ C => φ.app _ ((coneBase J).app _ j)) hHp
  rw [← hH]
  refine IsGoodDiagram.restrict_of_isOrth _ _
    (fun z => (LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_conePoint H)
    (IsGoodDiagram.of_restrict (coneBase J) rfl hbase
      (sliceOver.eventuallyTrivial_of_isOrth _ _ fun z => ?_))
  rw [hHD]
  exact isOrth_coneBase hD g hcol hD₁ z

end InfinityCat
