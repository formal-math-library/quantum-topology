import Canon.ClassicalLanglands.TorsorMap
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GluingClasses
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant

/-!
# Trivialised torsors and gluing

Let `j : U ⟶ Y` and `i : D ⟶ Y` be maps along which torsors and their maps glue over a common part
`D'` of `U` and `D`.  Then a torsor on `Y` trivialised on `U` is the same as a torsor on `D`
trivialised on `D'`: the other one is glued from it and the trivial torsor on `U`.

## Main results

* `FurtherNotions.TorsorGluing.Glues.pullback_bijective`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open AlgebraicGeometry.TrivialisedTorsor
open BeilinsonDrinfeldGrassmannian (isBaseChange_section isBaseChange_trivial lift_one_section
  section_comp_eq)
open scoped MonObj

namespace FurtherNotions.TorsorGluing

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U D D' : Over B} {v : D' ⟶ U} {l : D' ⟶ D}
  {j : U ⟶ Y} {i : D ⟶ Y}

variable (G v l j i) in
/-- Torsors and their maps glue along `j` and `i`: a torsor on `U` and one on `D` with a common
restriction to `D'` come from a torsor on `Y`, and so do their maps, in one way. -/
structure Glues : Prop where
  /-- Torsors glue. -/
  exists_torsor : ∀ {P : SchemeTorsor G U} {Q : SchemeTorsor G D} {M : SchemeTorsor G D'}
    (eP : MapOver v M P) (eQ : MapOver l M Q), ∃ (N : SchemeTorsor G Y) (a : MapOver j P N)
      (b : MapOver i Q N), eP.hom ≫ a.hom = eQ.hom ≫ b.hom
  /-- Maps glue. -/
  existsUnique_hom : ∀ {P : SchemeTorsor G U} {Q : SchemeTorsor G D} {M : SchemeTorsor G D'}
    (eP : MapOver v M P) (eQ : MapOver l M Q) {N₁ N₂ : SchemeTorsor G Y} (a₁ : MapOver j P N₁)
    (b₁ : MapOver i Q N₁) (_ : eP.hom ≫ a₁.hom = eQ.hom ≫ b₁.hom) (a₂ : MapOver j P N₂)
    (b₂ : MapOver i Q N₂) (_ : eP.hom ≫ a₂.hom = eQ.hom ≫ b₂.hom),
      ∃! m : N₁ ⟶ N₂, a₁.hom ≫ m.hom = a₂.hom ∧ b₁.hom ≫ m.hom = b₂.hom

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (G U) in
/-- The unit section of the trivial torsor. -/
def unitSection : U ⟶ (SchemeTorsor.trivial G U).tot :=
  lift (𝟙 U) (1 : U ⟶ G)

@[reassoc (attr := simp)]
theorem unitSection_proj : unitSection G U ≫ (SchemeTorsor.trivial G U).proj = 𝟙 U :=
  lift_fst _ _

/-- The translates of a section over `U`, as a map from the trivial torsor on `U`. -/
def sectionMap (a : TrivialisedTorsor G j) : MapOver j (SchemeTorsor.trivial G U) a.torsor :=
  have h := a.triv_proj ▸ isBaseChange_section a.torsor a.triv
  ⟨lift (fst U G ≫ a.triv) (snd U G) ≫ a.torsor.act, h.isPullback, h.act⟩

variable (G) in
/-- The map of trivial torsors over a map of their bases. -/
def trivialMap (v : D' ⟶ U) : MapOver v (SchemeTorsor.trivial G D') (SchemeTorsor.trivial G U) :=
  ⟨lift (fst D' G ≫ v) (snd D' G), (isBaseChange_trivial v).isPullback,
    (isBaseChange_trivial v).act⟩

/-- The unit section goes to the section. -/
@[reassoc (attr := simp)]
theorem unitSection_sectionMap (a : TrivialisedTorsor G j) :
    unitSection G U ≫ (sectionMap a).hom = a.triv :=
  lift_one_section a.torsor a.triv

/-- The unit sections of trivial torsors correspond. -/
@[reassoc (attr := simp)]
theorem unitSection_trivialMap (v : D' ⟶ U) :
    unitSection G D' ≫ (trivialMap G v).hom = v ≫ unitSection G U := by
  change lift (𝟙 D') (1 : D' ⟶ G) ≫ lift (fst D' G ≫ v) (snd D' G) = v ≫ lift (𝟙 U) (1 : U ⟶ G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- Maps out of a trivial torsor with one value on the unit section are equal. -/
theorem trivial_hom_ext {P : SchemeTorsor G Y} {f f' : U ⟶ Y}
    {m : MapOver f (SchemeTorsor.trivial G U) P} {m' : MapOver f' (SchemeTorsor.trivial G U) P}
    (h : unitSection G U ≫ m.hom = unitSection G U ≫ m'.hom) : m.hom = m'.hom := by
  have e : lift (fst U G ≫ unitSection G U) (snd U G) ≫ (SchemeTorsor.trivial G U).act = 𝟙 _ := by
    change lift (fst U G ≫ lift (𝟙 U) (1 : U ⟶ G)) (snd U G) ≫
      lift (fst (U ⊗ G) G ≫ fst U G) ((fst (U ⊗ G) G ≫ snd U G) * snd (U ⊗ G) G) = 𝟙 (U ⊗ G)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.comp_one]
  refine (Category.id_comp m.hom).symm.trans (Eq.trans ?_ (Category.id_comp m'.hom))
  rw [show 𝟙 (SchemeTorsor.trivial G U).tot = _ from e.symm]
  exact section_comp_eq (unitSection G U) m.act_hom m'.act_hom h

/-- **If torsors glue along `j` and `i`**, then torsors trivialised along `j` are the same as
torsors on `D` trivialised on the common part. -/
theorem Glues.pullback_bijective (h : Glues G v l j i) (w : v ≫ j = l ≫ i) :
    Function.Bijective fun c : Class G j => c.pullback i v w := by
  refine ⟨fun c c' hc => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_toClass_eq c
    obtain ⟨b, rfl⟩ := exists_toClass_eq c'
    obtain ⟨e, he⟩ := toClass_eq_iff.1 hc
    have hw (a' : TrivialisedTorsor G j) (q : MapOver i (a.torsor.pullback i) a'.torsor)
        (hq : (a.pullback i v w).triv ≫ q.hom = v ≫ a'.triv) :
        (trivialMap G v).hom ≫ (sectionMap a').hom =
          (sectionMap (a.pullback i v w)).hom ≫ q.hom := by
      refine trivial_hom_ext (m := (trivialMap G v).comp (sectionMap a'))
        (m' := (sectionMap (a.pullback i v w)).comp q) ?_
      refine (unitSection_trivialMap_assoc _ _).trans ?_
      rw [unitSection_sectionMap, ← hq]
      exact (unitSection_sectionMap_assoc _ _).symm
    obtain ⟨m, hm, -⟩ := (h.existsUnique_hom (trivialMap G v) (sectionMap (a.pullback i v w))
      (sectionMap a) (.ofPullback a.torsor i) (hw a _ (a.pullback_triv_fst i v w)) (sectionMap b)
      ((MapOver.ofIso e).compOver (.ofPullback b.torsor i) (Category.id_comp _)) (hw b _
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.torsor.pullbackFst i) he)).trans
          (b.pullback_triv_fst i v w)))).exists
    refine toClass_eq_iff.2 ⟨asIso m, ?_⟩
    rw [asIso_hom, ← unitSection_sectionMap a, ← unitSection_sectionMap b, Category.assoc, hm]
  · obtain ⟨a, rfl⟩ := exists_toClass_eq c
    obtain ⟨N, p, q, hpq⟩ := h.exists_torsor (trivialMap G v) (sectionMap a)
    refine ⟨toClass ⟨N, unitSection G U ≫ p.hom, ?_⟩,
      (toClass_eq_pullback w q.hom q.isPullback q.act_hom ?_).symm⟩
    · rw [Category.assoc, p.isPullback.w, unitSection_proj_assoc]
    · refine (congrArg (· ≫ q.hom) (unitSection_sectionMap a).symm).trans ?_
      rw [Category.assoc, ← hpq, unitSection_trivialMap_assoc]

end FurtherNotions.TorsorGluing
