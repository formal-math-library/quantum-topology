import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Diagrams of torsors over diagrams of algebras

A diagram of torsors can be pushed along a transformation of its diagram of algebras, strictly
over the new diagram.  Transformations over the identity between diagrams of torsors are
determined by, and extend from, a part of the index that has an arrow to every object, naturally.

## Main definitions

* `LanglandsSpectral.LocallyTrivialTorsor.pushDiagram`: the pushed diagram.

## Main results

* `LanglandsSpectral.LocallyTrivialTorsor.isIso_of_isIso_base`
* `LanglandsSpectral.LocallyTrivialTorsor.natTrans_ext_of_counit`
* `LanglandsSpectral.LocallyTrivialTorsor.exists_natTrans_of_counit`
-/

noncomputable section

universe u v w v' w'

open CategoryTheory
open HopfAlgebra

open DerivedGeometry DerivedGeometry.LocallyTrivialTorsor

namespace LanglandsSpectral.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Maps out of the target of a map are determined by their bases and composites with it. -/
theorem hom_ext_of_comp {a b c : LocallyTrivialTorsor k H} (φ : a ⟶ b) {g g' : b ⟶ c}
    (h : g.base = g'.base) (h' : φ ≫ g = φ ≫ g') : g = g' := by
  obtain ⟨gb, gm⟩ := g
  obtain ⟨gb', gm'⟩ := g'
  obtain rfl : gb = gb' := h
  obtain ⟨e, -, hu⟩ := φ.map.existsUnique_extend (χ := gb.hom) (χ' := (φ.base ≫ gb).hom)
    (fun _ ↦ rfl) (gm.comp φ.map fun _ ↦ rfl)
  exact congrArg (LocallyTrivialTorsor.Hom.mk gb) ((hu gm rfl).trans
    (hu gm' (congrArg (fun m : a ⟶ c ↦ m.map.toAlgHom) h').symm).symm)

/-- A map extends along a map out of the same source. -/
theorem exists_hom_comp_eq {a b c : LocallyTrivialTorsor k H} (φ : a ⟶ b) (ψ : a ⟶ c)
    (χ : b.base ⟶ c.base) (h : φ.base ≫ χ = ψ.base) :
    ∃ g : b ⟶ c, g.base = χ ∧ φ ≫ g = ψ := by
  obtain ⟨e, he, -⟩ := φ.map.existsUnique_extend (χ := χ.hom) (χ' := ψ.base.hom)
    (fun x ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x).symm) ψ.map
  exact ⟨⟨χ, e⟩, rfl, Hom.ext h he⟩

/-- A map over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_base {a b : LocallyTrivialTorsor k H} (φ : a ⟶ b) [IsIso φ.base] :
    IsIso φ := by
  obtain ⟨g, hg, hφg⟩ := exists_hom_comp_eq φ (𝟙 a) (CategoryTheory.inv φ.base)
    (IsIso.hom_inv_id φ.base)
  refine ⟨g, hφg, hom_ext_of_comp φ ?_ (by
    rw [reassoc_of% hφg, Category.comp_id])⟩
  change g.base ≫ φ.base = 𝟙 b.base
  rw [hg, IsIso.inv_hom_id]

/-- The torsor pushed along a map of algebras. -/
def pushObj (a : LocallyTrivialTorsor k H) {B : CommAlgCat.{u} k} (f : a.base ⟶ B) :
    LocallyTrivialTorsor k H :=
  ⟨B, a.torsor.baseChange f.hom, a.isLocallyTrivial.of_hom (a.torsor.baseChangeHom f.hom)⟩

/-- The map to the pushed torsor. -/
def pushHom (a : LocallyTrivialTorsor k H) {B : CommAlgCat.{u} k} (f : a.base ⟶ B) :
    a ⟶ pushObj a f :=
  ⟨f, a.torsor.baseChangeHom f.hom⟩

variable {K : Type w} [Category.{v} K] {D : K ⥤ CommAlgCat.{u} k}
  (G : K ⥤ LocallyTrivialTorsor k H) (β : G ⋙ forget k H ⟶ D)

/-- The map of pushed torsors of an arrow exists. -/
theorem exists_pushMap {z z' : K} (f : z ⟶ z') :
    ∃ g : pushObj (G.obj z) (β.app z) ⟶ pushObj (G.obj z') (β.app z'),
      g.base = D.map f ∧
        pushHom (G.obj z) (β.app z) ≫ g = G.map f ≫ pushHom (G.obj z') (β.app z') :=
  exists_hom_comp_eq _ _ _ (β.naturality f).symm

/-- The map of pushed torsors of an arrow, over the new diagram. -/
def pushMap {z z' : K} (f : z ⟶ z') :
    pushObj (G.obj z) (β.app z) ⟶ pushObj (G.obj z') (β.app z') where
  base := D.map f
  map :=
    have h := congrArg CommAlgCat.Hom.hom (exists_pushMap G β f).choose_spec.1
    ⟨(exists_pushMap G β f).choose.map.toAlgHom, (exists_pushMap G β f).choose.map.isEquivariant,
      fun x ↦ ((exists_pushMap G β f).choose.map.map_algebraMap x).trans
        (congrArg _ (DFunLike.congr_fun h x))⟩

/-- The defining equation of the map of pushed torsors. -/
theorem pushHom_pushMap {z z' : K} (f : z ⟶ z') :
    pushHom (G.obj z) (β.app z) ≫ pushMap G β f = G.map f ≫ pushHom (G.obj z') (β.app z') := by
  have e : pushMap G β f = (exists_pushMap G β f).choose :=
    Hom.ext (exists_pushMap G β f).choose_spec.1.symm rfl
  rw [e]
  exact (exists_pushMap G β f).choose_spec.2

/-- **The diagram of torsors pushed along a transformation**, strictly over its target. -/
def pushDiagram : K ⥤ LocallyTrivialTorsor k H where
  obj z := pushObj (G.obj z) (β.app z)
  map f := pushMap G β f
  map_id z := hom_ext_of_comp (pushHom (G.obj z) (β.app z)) (D.map_id z)
    ((pushHom_pushMap G β _).trans (by
      rw [G.map_id, Category.id_comp]
      exact (Category.comp_id _).symm))
  map_comp {x y z} f g := hom_ext_of_comp (pushHom (G.obj x) (β.app x)) (D.map_comp f g)
    ((pushHom_pushMap G β _).trans (by
      rw [G.map_comp, Category.assoc, ← pushHom_pushMap G β g, ← Category.assoc,
        ← pushHom_pushMap G β f, Category.assoc]))

/-- The maps to the pushed diagram. -/
def toPushDiagram : G ⟶ pushDiagram G β where
  app z := pushHom (G.obj z) (β.app z)
  naturality _ _ f := (pushHom_pushMap G β f).symm

variable {G} {G' : K ⥤ LocallyTrivialTorsor k H} {K₀ : Type w'} [Category.{v'} K₀] {ι : K₀ ⥤ K}
  {π : K ⥤ K₀} (ε : π ⋙ ι ⟶ 𝟭 K)

include ε in
/-- Transformations with the same bases that agree on the part are equal. -/
theorem natTrans_ext_of_counit {θ θ' : G ⟶ G'}
    (hb : ∀ z, (θ.app z).base = (θ'.app z).base)
    (h : ∀ z₀, θ.app (ι.obj z₀) = θ'.app (ι.obj z₀)) : θ = θ' :=
  NatTrans.ext (funext fun z ↦ hom_ext_of_comp (G.map (ε.app z)) (hb z)
    ((θ.naturality (ε.app z)).trans ((congrArg (· ≫ G'.map (ε.app z)) (h (π.obj z))).trans
      (θ'.naturality (ε.app z)).symm)))

/-- **A transformation on the part extends**, over prescribed bases. -/
theorem exists_natTrans_of_counit (η : ι ⋙ π ≅ 𝟭 K₀)
    (hη : ∀ z₀, ι.map (η.hom.app z₀) = ε.app (ι.obj z₀))
    (b : G ⋙ forget k H ⟶ G' ⋙ forget k H) (θ₀ : ι ⋙ G ⟶ ι ⋙ G')
    (hθ₀ : ∀ z₀, (θ₀.app z₀).base = b.app (ι.obj z₀)) :
    ∃ θ : G ⟶ G', (∀ z, (θ.app z).base = b.app z) ∧ ∀ z₀, θ.app (ι.obj z₀) = θ₀.app z₀ := by
  have hex : ∀ z, ∃ g : G.obj z ⟶ G'.obj z, g.base = b.app z ∧
      G.map (ε.app z) ≫ g = θ₀.app (π.obj z) ≫ G'.map (ε.app z) := fun z ↦
    exists_hom_comp_eq _ _ _ ((b.naturality (ε.app z)).trans
      (congrArg (fun m ↦ m ≫ (G' ⋙ forget k H).map (ε.app z)) (hθ₀ (π.obj z)).symm))
  choose g hgb hg using hex
  refine ⟨⟨g, fun z z' f ↦ hom_ext_of_comp (G.map (ε.app z)) ?_ ?_⟩, hgb, fun z₀ ↦ ?_⟩
  · change (G.map f).base ≫ (g z').base = (g z).base ≫ (G'.map f).base
    rw [hgb, hgb]
    exact b.naturality f
  · have e : G.map (ε.app z) ≫ G.map f = G.map (ι.map (π.map f)) ≫ G.map (ε.app z') := by
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (ε.naturality f).symm
    have n : G.map (ι.map (π.map f)) ≫ θ₀.app (π.obj z') =
        θ₀.app (π.obj z) ≫ G'.map (ι.map (π.map f)) := θ₀.naturality (π.map f)
    rw [reassoc_of% e, hg, reassoc_of% n, ← G'.map_comp, reassoc_of% (hg z), ← G'.map_comp]
    exact congrArg (fun m ↦ θ₀.app (π.obj z) ≫ G'.map m) (ε.naturality f)
  · refine hom_ext_of_comp (G.map (ε.app (ι.obj z₀))) ((hgb _).trans (hθ₀ z₀).symm) ?_
    rw [hg, ← hη]
    exact (θ₀.naturality (η.hom.app z₀)).symm

end LanglandsSpectral.LocallyTrivialTorsor

end
