import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.ToManifolds

/-!
# Rigid isomorphisms of constructible bundles with given fibres

The isomorphisms of constructible bundles with given fibres that are the identity over the vertices
form a simplicial groupoid.

## Main definitions

* `HigherFusion.FibredBundle.IsRigid f`: the isomorphism `f` is the identity over the vertices.
* `HigherFusion.FibredBundle.rigidGroupoid D`: the simplicial groupoid.
* `HigherFusion.FibredBundle.rigidGroupoidι D`: its functor to all isomorphisms.
-/

open CategoryTheory

noncomputable section

namespace HigherFusion.FibredBundle

open ConstructibleBundle
open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

variable {P Q : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → WalledFibre} {b b' b'' : Family D P}

/-- A map of bundles with given fibres is rigid if it is the identity over the vertices. -/
def IsRigid (f : b.toConstructible ⟶ b'.toConstructible) : Prop :=
  ∀ j, ∀ x ∈ b.U j, x.2.2 = 1 → Hom.map f j x = x.1 ∧ ∀ t, Hom.mapFrame f j x t = 1

/-- The identity is rigid. -/
theorem isRigid_id (b : Family D P) : IsRigid (𝟙 b.toConstructible) := fun j x hx _ =>
  Hom.eq_id_iff.1 (Eq.refl (𝟙 b.toConstructible)) j x ⟨(b.mem_cubeSpace hx).1, hx⟩

/-- Composites of rigid maps are rigid. -/
theorem IsRigid.comp {f : b.toConstructible ⟶ b'.toConstructible}
    {g : b'.toConstructible ⟶ b''.toConstructible} (hf : IsRigid f) (hg : IsRigid g) :
    IsRigid (f ≫ g) := fun j x hx hx' => by
  have h := Hom.comp_eq_iff.1 (Eq.refl (f ≫ g)) j x ⟨(b.mem_cubeSpace hx).1, hx⟩
  have h₁ := hf j x hx hx'
  have e : (Hom.map f j x, x.2) = x := Prod.ext h₁.1 rfl
  have hx₁ := (Hom.map_mem f ⟨(b.mem_cubeSpace hx).1, hx⟩).2
  have h₂ := hg j _ hx₁ hx'
  refine ⟨h.1.symm.trans (h₂.1.trans h₁.1), fun t => (h.2 t).symm.trans ?_⟩
  rw [h₂.2, h₁.2, mul_one]

/-- Inverses of rigid isomorphisms are rigid. -/
theorem IsRigid.inv {e : b.toConstructible ≅ b'.toConstructible} (he : IsRigid e.hom) :
    IsRigid e.inv := fun j x hx hx' => by
  have hx₀ : x ∈ (b'.toConstructible.unzip j).space := ⟨(b'.mem_cubeSpace hx).1, hx⟩
  have h := Hom.comp_eq_iff.1 e.inv_hom_id j x hx₀
  have h' := isRigid_id b' j x hx hx'
  have h₁ := he j _ (Hom.map_mem e.inv hx₀).2 hx'
  refine ⟨h₁.1.symm.trans (h.1.trans h'.1), fun t => ?_⟩
  have h₂ := (h.2 t).trans (h'.2 t)
  rwa [h₁.2, one_mul] at h₂

/-- The bundles with the fibres `D` whose link maps are constructible bundles. -/
def Rigid (D : Fin (n + 1) → WalledFibre) (P : ParameterSpace) : Type :=
  {b : Family D P // b.toConstructible.HasConstructibleLinks}

/-- Their category, with the rigid isomorphisms. -/
instance : Category (Rigid D P) where
  Hom b b' := {e : b.1.toConstructible ≅ b'.1.toConstructible // IsRigid e.hom}
  id b := ⟨Iso.refl _, isRigid_id b.1⟩
  comp e f := ⟨e.1 ≪≫ f.1, e.2.comp f.2⟩
  id_comp e := Subtype.ext (Iso.refl_trans e.1)
  comp_id e := Subtype.ext (Iso.trans_refl e.1)
  assoc e f g := Subtype.ext (Iso.trans_assoc e.1 f.1 g.1)

instance : IsGroupoid (Rigid D P) where
  all_isIso e := ⟨⟨e.1.symm, e.2.inv⟩, Subtype.ext e.1.self_symm_id, Subtype.ext e.1.symm_self_id⟩

/-- The families over the parameters `P` given by those over `Q`. -/
def Rigid.pull (g : P.Point → Q.Point) (hg : IsSmooth g) : Rigid D Q ⥤ Rigid D P where
  obj b := ⟨b.1.pull g hg, b.2.pull hg⟩
  map {b _} e := ⟨(pullFunctor n g hg).mapIso e.1, fun j x hx => e.2 j (x.1, g x.2.1, x.2.2) hx⟩

/-- Equal maps of the parameters give equal functors. -/
theorem Rigid.pull_congr {g g' : P.Point → Q.Point} (h : g = g') (hg : IsSmooth g)
    (hg' : IsSmooth g') : Rigid.pull (D := D) g hg = Rigid.pull g' hg' := by
  subst h
  rfl

variable (D) in
/-- The simplicial groupoid of the bundles with the fibres `D` whose link maps are constructible
bundles, and of their rigid isomorphisms. -/
def rigidGroupoid : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (Rigid D (simplex L.unop.len))
  map α := (Rigid.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)).toCatHom
  map_id L := congrArg Functor.toCatHom (Rigid.pull_congr (D := D) (simplexMap_id L.unop.len)
    (isSmooth_simplexMap _) (ParameterSpace.contDiff_vec_retract _))
  map_comp α β := congrArg Functor.toCatHom (Rigid.pull_congr (D := D)
    (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) (isSmooth_simplexMap _)
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)))

variable (D) in
/-- Rigid isomorphisms as isomorphisms of constructible bundles, for fixed parameters. -/
def Rigid.toBundles (L : SimplexCategoryᵒᵖ) :
    Rigid D (simplex L.unop.len) ⥤ (bundleGroupoid linkedBundles n).obj L where
  obj b := (⟨⟨b.1.toConstructible, b.2⟩⟩ : Core (ObjectProperty.FullSubcategory
    (linkedBundles.holds : ConstructibleBundle (simplex L.unop.len) n → Prop)))
  map e := ⟨ObjectProperty.isoMk _ e.1⟩

variable (D) in
/-- Rigid isomorphisms as isomorphisms of constructible bundles. -/
def rigidGroupoidι : rigidGroupoid D ⟶ bundleGroupoid linkedBundles n where
  app L := (Rigid.toBundles D L).toCatHom
  naturality _ _ _ := rfl

end HigherFusion.FibredBundle

end
