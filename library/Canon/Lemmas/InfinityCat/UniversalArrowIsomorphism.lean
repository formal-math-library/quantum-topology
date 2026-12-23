import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows along isomorphisms

Isomorphisms of the source and of the target carry universal arrows to universal arrows.

## Main results

* `InfinityCat.MapSpace.exists_iso_of_iso`: an isomorphism gives isomorphisms of mapping spaces.
* `InfinityCat.IsUniversalArrow.of_isos`: the transport of universal arrows.
* `InfinityCat.IsUniversalArrow.of_endpoints_eq`: universality depends only on the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C C' D D' : SSet.{u}}

/-- An isomorphism gives isomorphisms of the mapping spaces. -/
theorem MapSpace.exists_iso_of_iso (b : C ≅ C') {x y : C _⦋0⦌} {x' y' : C' _⦋0⦌}
    (hx : b.hom.app _ x = x') (hy : b.hom.app _ y = y') :
    ∃ P : SSet.mapSpace C x y ≅ SSet.mapSpace C' x' y',
      MapSpace.family P.hom = mapSpaceEval C x y ≫ b.hom := by
  subst hx hy
  have hinv : ∀ z : C _⦋0⦌, b.inv.app _ (b.hom.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app b.hom_inv_id (op ⦋0⦌)) z
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (a := b.hom.app _ x) (b := b.hom.app _ y)
    (mapSpaceEval C x y ≫ b.hom) (by rw [MapSpace.ι₀_eval_assoc, const_comp])
    (by rw [MapSpace.ι₁_eval_assoc, const_comp])
  obtain ⟨ψ, hψ⟩ := MapSpace.exists_family_eq (a := x) (b := y)
    (mapSpaceEval C' (b.hom.app _ x) (b.hom.app _ y) ≫ b.inv)
    (by rw [MapSpace.ι₀_eval_assoc, const_comp, hinv])
    (by rw [MapSpace.ι₁_eval_assoc, const_comp, hinv])
  refine ⟨⟨φ, ψ, MapSpace.hom_ext_family ?_, MapSpace.hom_ext_family ?_⟩, hφ⟩
  · rw [MapSpace.family_id, MapSpace.family_comp, hψ, ← Category.assoc, ← MapSpace.family, hφ,
      Category.assoc, b.hom_inv_id, Category.comp_id]
  · rw [MapSpace.family_id, MapSpace.family_comp, hφ, ← Category.assoc, ← MapSpace.family, hψ,
      Category.assoc, b.inv_hom_id, Category.comp_id]

/-- **Isomorphisms carry universal arrows to universal arrows.** -/
theorem IsUniversalArrow.of_isos [Quasicategory C] [Quasicategory C'] [Quasicategory D]
    [Quasicategory D'] {G : D ⟶ C} {G' : D' ⟶ C'} (a : D ≅ D') (b : C ≅ C')
    (h : a.hom ≫ G' = G ≫ b.hom) {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsUniversalArrow G e) (e' : Edge (b.hom.app _ c) (G'.app _ (a.hom.app _ d)))
    (he' : e'.edge = b.hom.app _ e.edge) : IsUniversalArrow G' e' := by
  intro y'
  obtain ⟨y, rfl⟩ : ∃ y, a.hom.app _ y = y' :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app a.inv_hom_id (op ⦋0⦌)) y'⟩
  obtain ⟨φ, ⟨σ, h₂, h₀, h₁⟩, hφ⟩ := he y
  obtain ⟨g, hg, hg'⟩ := (MapSpace.isHomotopyEquivalence_iff φ).1 hφ
  obtain ⟨P, hP⟩ := MapSpace.exists_iso_of_iso a (x := d) (y := y) rfl rfl
  obtain ⟨Q, hQ⟩ := MapSpace.exists_iso_of_iso b (x := c) (y := G.app _ y)
    (y' := G'.app _ (a.hom.app _ y)) rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.symm (op ⦋0⦌)) y :)
  have hev : (P.inv ▷ Δ[1]) ≫ mapSpaceEval D d y ≫ a.hom =
      mapSpaceEval D' (a.hom.app _ d) (a.hom.app _ y) := by
    rw [← hP, ← MapSpace.family_comp, P.inv_hom_id, MapSpace.family_id]
  refine ⟨P.inv ≫ φ ≫ Q.hom, ⟨(P.inv ▷ Δ[2]) ≫ σ ≫ b.hom, ?_, ?_, ?_⟩,
    (MapSpace.isHomotopyEquivalence_iff _).2 ⟨Q.inv ≫ g ≫ P.hom, ?_, ?_⟩⟩
  · rw [whisker_exchange_assoc, reassoc_of% h₂, whiskerRight_snd_assoc, he',
      SSet.yonedaEquiv_symm_comp]
  · rw [whisker_exchange_assoc, reassoc_of% h₀, ← h, ← hev]
    simp only [Category.assoc]
  · rw [whisker_exchange_assoc, reassoc_of% h₁, ← hQ]
    simp only [MapSpace.family, ← comp_whiskerRight_assoc]
  · have e₁ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq hg P.hom) P.inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, Iso.inv_hom_id] using e₁
  · have e₁ := MapSpace.comp_cls_eq (MapSpace.cls_comp_eq hg' Q.hom) Q.inv
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp, Iso.inv_hom_id] using e₁

/-- Universality depends only on the edge. -/
theorem IsUniversalArrow.of_endpoints_eq {G : D ⟶ C} {c c' : C _⦋0⦌} {d d' : D _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (hc : c = c') (hd : d = d')
    (e' : Edge c' (G.app _ d')) (h : e'.edge = e.edge) : IsUniversalArrow G e' := by
  subst hc hd
  rwa [Edge.ext h]

end InfinityCat
