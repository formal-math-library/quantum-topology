import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.SliceTransport
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.FurtherTheory.LeftKanExtension.EquivalentVertices
import Canon.Lemmas.Links3.Proofs.InfinityCat.UniqueSliceSimplices

/-!
# Parts of slices over a simplicial subset

Let `D` be a simplicial subset of a quasicategory `W`. The slices over equivalent vertices of `W`,
and the two forms of the slice over one vertex, are equivalent on the parts over `D`. If `D` is full
and a map to `W` has unique simplices and enough values in `D`, this also compares the slices of the
source of the map with those of `W`.

## Main results

* `Published3.Links.SliceParts.exists_isEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open InfinityCat.altSliceOver (mapOn IsHomotopicOver ofSlim mapOn_ι mapOn_fromPreimage)

noncomputable section

namespace Published3.Links.SliceParts

section Over

variable {W A B : SSet.{u}} (D : W.Subcomplex) [Quasicategory (D : SSet.{u})] {α : A ⟶ W}
  {β : B ⟶ W}

/-- The part of a right fibration over a quasicategory is a quasicategory. -/
theorem quasicategory_preimage (hβ : IsRightFibration_o β) :
    Quasicategory (D.preimage β : SSet.{u}) :=
  have := (hβ.fromPreimage D).innerFibration
  quasicategory_of_innerFibration (D.fromPreimage β)

/-- Maps to a right fibration that are homotopic over the base are naturally equivalent on the
parts over a simplicial subset. -/
theorem areNaturallyEquivalent_mapOn (hβ : IsRightFibration_o β) {f g : A ⟶ B} (hf : f ≫ β = α)
    (hg : g ≫ β = α) (H : IsHomotopicOver β f g) :
    AreNaturallyEquivalent (mapOn D f hf) (mapOn D g hg) := by
  have := quasicategory_preimage D hβ
  obtain ⟨H, h₀, h₁, hH⟩ := H
  have hle : Subcomplex.range ((D.preimage α).ι ▷ Δ[1] ≫ H) ≤ D.preimage β := by
    rintro m _ ⟨⟨a, t⟩, rfl⟩
    exact altSliceOver.mem_preimage_of_over D (α := fst _ _ ≫ α) (by rw [hH, hf])
      (a := ((a.1, t) : (A ⊗ Δ[1]).obj m)) a.2
  refine (hβ.fromPreimage D).areNaturallyEquivalent_of_over (Subcomplex.lift _ hle)
    ((cancel_mono (D.preimage β).ι).1 ?_) ((cancel_mono (D.preimage β).ι).1 ?_)
    ((cancel_mono D.ι).1 ?_)
  · rw [Category.assoc, Subcomplex.lift_ι, mapOn_ι, ι₀_comp_assoc, h₀]
  · rw [Category.assoc, Subcomplex.lift_ι, mapOn_ι, ι₁_comp_assoc, h₁]
  · rw [mapOn_fromPreimage, Category.assoc, Subcomplex.fromPreimage_ι, Category.assoc,
      Subcomplex.fromPreimage_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc, hH, hf,
      whiskerRight_fst_assoc]

/-- Maps of right fibrations over the base that are inverse to each other up to homotopies over the
base are equivalences on the parts over a simplicial subset. -/
theorem isEquivalence_mapOn (hα : IsRightFibration_o α) (hβ : IsRightFibration_o β) {f : A ⟶ B}
    {g : B ⟶ A} (hf : f ≫ β = α) (hg : g ≫ α = β) {d : A ⟶ A} (h₁ : IsHomotopicOver α (f ≫ g) d)
    (h₂ : IsHomotopicOver α (𝟙 A) d) (h₃ : IsHomotopicOver β (g ≫ f) (𝟙 B)) :
    IsEquivalence (mapOn D f hf) ∧ IsEquivalence (mapOn D g hg) := by
  have := quasicategory_preimage D hα
  have := quasicategory_preimage D hβ
  have hd : d ≫ α = α := by
    obtain ⟨H, -, rfl, hH⟩ := h₂
    rw [Category.assoc, hH, ι₁_fst_assoc, Category.id_comp]
  have e₁ : AreNaturallyEquivalent (𝟙 _) (mapOn D f hf ≫ mapOn D g hg) :=
    (areNaturallyEquivalent_mapOn D hα (Category.id_comp α) hd h₂).trans
      (areNaturallyEquivalent_mapOn D hα (by rw [Category.assoc, hg, hf]) hd h₁).symm
  have e₂ : AreNaturallyEquivalent (mapOn D g hg ≫ mapOn D f hf) (𝟙 _) :=
    areNaturallyEquivalent_mapOn D hβ (by rw [Category.assoc, hf, hg]) (Category.id_comp β) h₃
  exact ⟨⟨inferInstance, inferInstance, _, e₁, e₂⟩,
    ⟨inferInstance, inferInstance, _, e₂.symm, e₁.symm⟩⟩

end Over

section Slices

variable {W : SSet.{u}} [Quasicategory W] (D : W.Subcomplex) [Quasicategory (D : SSet.{u})]

/-- The two forms of the slice over a vertex are equivalent on the parts over a simplicial
subset. -/
theorem exists_isEquivalence_ofSlim (x : W _⦋0⦌) :
    ∃ (ψ : altSliceOver (yonedaEquiv.symm x) ⟶ overVertex x)
      (hψ : ψ ≫ overVertex.forget x = altSliceOver.forget _), IsEquivalence (mapOn D ψ hψ) ∧
        IsEquivalence (mapOn D (ofSlim x) (altSliceOver.ofSlim_forget x)) := by
  obtain ⟨ψ, d, hψ, h₃, h₁, h₂⟩ := altSliceOver.exists_inverse_ofSlim x
  exact ⟨ψ, hψ, isEquivalence_mapOn D (isRightFibration_altSliceOver_forget x)
    (isRightFibration_overVertex_forget x) hψ (altSliceOver.ofSlim_forget x) h₁ h₂ h₃⟩

open FurtherTheory.LeftKanExtension in
/-- The slices over equivalent vertices are equivalent on the parts over a simplicial subset. -/
theorem exists_isEquivalence_alongEdge {x y : W _⦋0⦌} {e : Edge x y} (he : IsInvertibleEdge e) :
    ∃ (ψ : altSliceOver (yonedaEquiv.symm x) ⟶ altSliceOver (yonedaEquiv.symm y))
      (hψ : ψ ≫ altSliceOver.forget _ = altSliceOver.forget _), IsEquivalence (mapOn D ψ hψ) := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨ψ, hψ⟩ := exists_isAlongEdge e
  obtain ⟨ψ', hψ'⟩ := exists_isAlongEdge I.inv
  obtain ⟨H, h₀, h₁, hH⟩ := hψ.exists_homotopy I.homInvId hψ'
  obtain ⟨H', h₀', h₁', hH'⟩ := hψ'.exists_homotopy I.invHomId hψ
  refine ⟨ψ, hψ.comp_forget, (isEquivalence_mapOn D (isRightFibration_altSliceOver_forget x)
    (isRightFibration_altSliceOver_forget y) hψ.comp_forget hψ'.comp_forget (d := 𝟙 _)
    ⟨H, h₀, h₁, ?_⟩ ⟨fst _ _, ι₀_fst _, ι₁_fst _, ?_⟩ ⟨H', h₀', h₁', ?_⟩).1⟩
  · rw [hH, Category.assoc, hψ'.comp_forget, hψ.comp_forget]
  · rw [Category.id_comp]
  · rw [hH', Category.assoc, hψ.comp_forget, hψ'.comp_forget]

end Slices

section Values

open UniqueSimplices (HasUniqueSimplices)

variable {U W : SSet.{u}} {f : U ⟶ W} (hf : HasUniqueSimplices f) (D : W.Subcomplex)

/-- An invertible edge between vertices of a full simplicial subset is one of the subset. -/
theorem exists_isInvertibleEdge_full {R : W _⦋0⦌ → Prop} (hD : D = W.fullSubcomplex_o R)
    {x y : (D : SSet.{u}) _⦋0⦌} (e : Edge x.1 y.1) (he : IsInvertibleEdge e) :
    ∃ e' : Edge x y, IsInvertibleEdge e' := by
  subst hD
  obtain ⟨e', he'⟩ := exists_edge_fullSubcomplex e
  refine ⟨e', HomologyTheories.isInvertibleEdge_of_map (W.fullSubcomplex_o R).ι (fun z hz => ?_) e'
    (isInvertibleEdge_of_edge_eq he'.symm he)⟩
  refine ⟨⟨z, fun i => ?_⟩, rfl⟩
  obtain ⟨v, hv⟩ := hz i
  exact hv ▸ prop_of_mem_fullSubcomplex v.2

include hf

/-- The restriction of a map over the base with unique simplices to the parts over a simplicial
subset has unique simplices. -/
theorem hasUniqueSimplices_mapOn {S : SSet.{u}} (E : S.Subcomplex) {α : U ⟶ S} {β : W ⟶ S}
    (h : f ≫ β = α) : HasUniqueSimplices (mapOn E f h) := by
  subst h
  exact hf.fromPreimage (E.preimage β)

variable [Quasicategory U] [Quasicategory W] {R : W _⦋0⦌ → Prop} (hD : D = W.fullSubcomplex_o R)
  (hR : ∀ w, R w → ∃ (v : U _⦋0⦌) (e : Edge (f.app _ v) w), R (f.app _ v) ∧ IsInvertibleEdge e)

include hD hR

/-- A map with unique simplices is an equivalence on the parts over a full simplicial subset if each
vertex of the subset is equivalent to a value in it. -/
theorem isEquivalence_fromPreimage : IsEquivalence (D.fromPreimage f) := by
  subst hD
  have := SSet.quasicategory_fullSubcomplex R
  have : Quasicategory ((W.fullSubcomplex_o R).preimage f : SSet.{u}) := by
    rw [preimage_fullSubcomplex]
    exact SSet.quasicategory_fullSubcomplex _
  refine (hf.fromPreimage _).isEquivalence fun y => ?_
  obtain ⟨v, e, hv, he⟩ := hR y.1 (prop_of_mem_fullSubcomplex y.2)
  exact ⟨⟨v, mem_fullSubcomplex_of_prop hv⟩, exists_isInvertibleEdge_full _ rfl e he⟩

/-- The slices over a vertex and over its image under a map with unique simplices are equivalent on
the parts over a full simplicial subset if each vertex of the subset is equivalent to a value in
it. -/
theorem isEquivalence_mapTo (x : U _⦋0⦌) :
    IsEquivalence (mapOn D (overVertex.mapTo f x) (overVertex.mapTo_forget f x)) := by
  subst hD
  have hq := isRightFibration_overVertex_forget (f.app _ x)
  have := SSet.quasicategory_fullSubcomplex R
  have := quasicategory_preimage (W.fullSubcomplex_o R) hq
  have := quasicategory_overVertex (f.app _ x)
  have := (isEquivalence_fromPreimage hf _ rfl hR).1
  have : Quasicategory ((W.fullSubcomplex_o R).preimage (overVertex.forget x ≫ f) : SSet.{u}) :=
    quasicategory_preimage ((W.fullSubcomplex_o R).preimage f)
      (isRightFibration_overVertex_forget x)
  refine (hasUniqueSimplices_mapOn (hf.mapTo x) _ _).isEquivalence fun y => ?_
  obtain ⟨v, e, hv, he⟩ := hR _ (prop_of_mem_fullSubcomplex y.2)
  obtain ⟨z, e', he'⟩ := hq.exists_edge_lift_tgt y.1 e
  have hinv : IsInvertibleEdge e' := (Export.Higher.isInvertibleEdge_iff _).2
    (hq.isEquivalenceEdge_of_map e' (isEquivalenceEdge_of_edge_eq he'.symm
      ((Export.Higher.isInvertibleEdge_iff _).1 he)))
  obtain ⟨g, hg⟩ := hf.exists_edge (a := v) (b := x) (Edge.mk z.1
    ((overVertex.forget_app_eq_δ z).symm.trans ((e'.map (overVertex.forget _)).src_eq.symm.trans
      ((congrArg (W.δ 1) he').trans e.src_eq)))
    ((congrArg (fun g => W.map (Quiver.Hom.op g) z.1)
      (show SimplexCategory.δ (0 : Fin 2) = _ by ext i; fin_cases i; rfl)).trans z.2))
  obtain rfl : (overVertex.mapTo f x).app _ (overVertex.ofEdge g) = z := Subtype.ext hg
  have hmem : overVertex.ofEdge g ∈
      ((W.fullSubcomplex_o R).preimage (overVertex.forget x ≫ f)).obj (op ⦋0⦌) := by
    show f.app _ ((overVertex.forget x).app _ (overVertex.ofEdge g)) ∈
      (W.fullSubcomplex_o R).obj (op ⦋0⦌)
    rw [overVertex.forget_ofEdge]
    exact mem_fullSubcomplex_of_prop hv
  exact ⟨⟨_, hmem⟩, exists_isInvertibleEdge_full _ (preimage_fullSubcomplex _ R) e' hinv⟩

/-- **Slices along a map with unique simplices.** Let each vertex of a full simplicial subset of
the target be equivalent to a value in it. Then the slice over a vertex `x` of the source and the
slice over a vertex equivalent to the image of `x` are equivalent on the parts over this subset, by
a map over the target. -/
theorem exists_isEquivalence (x : U _⦋0⦌) {y : W _⦋0⦌} {e : Edge (f.app _ x) y}
    (he : IsInvertibleEdge e) :
    ∃ Φ : (D.preimage (altSliceOver.forget (yonedaEquiv.symm x) ≫ f) : SSet.{u}) ⟶
      (D.preimage (overVertex.forget y) : SSet.{u}), IsEquivalence Φ ∧
        Φ ≫ D.fromPreimage (overVertex.forget y) = D.fromPreimage _ := by
  have := (isEquivalence_fromPreimage hf D hD hR).1
  have := (isEquivalence_fromPreimage hf D hD hR).2.1
  obtain ⟨ψ, hψ, h₁, -⟩ := exists_isEquivalence_ofSlim (D.preimage f) x
  have h₂ := isEquivalence_mapTo hf D hD hR x
  obtain ⟨-, -, -, h₃⟩ := exists_isEquivalence_ofSlim D (f.app _ x)
  obtain ⟨χ, hχ, h₄⟩ := exists_isEquivalence_alongEdge D he
  obtain ⟨ψ', hψ', h₅, -⟩ := exists_isEquivalence_ofSlim D y
  refine ⟨_, h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅))), ?_⟩
  have h : (mapOn D (overVertex.mapTo f x) (overVertex.mapTo_forget f x) ≫
      mapOn D (ofSlim (f.app _ x)) (altSliceOver.ofSlim_forget _) ≫ mapOn D χ hχ ≫
        mapOn D ψ' hψ') ≫ D.fromPreimage (overVertex.forget y) = D.fromPreimage _ := by
    simp only [Category.assoc, mapOn_fromPreimage]
  exact (Category.assoc _ _ _).trans ((congrArg (mapOn (D.preimage f) ψ hψ ≫ ·) h).trans
    (congrArg (· ≫ D.fromPreimage f) (mapOn_fromPreimage (D.preimage f) ψ hψ)))

end Values

end Published3.Links.SliceParts
