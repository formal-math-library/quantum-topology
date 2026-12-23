import Canon.Lemmas.LanglandsTheory.SegalLocal.InnerDiscs
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts

/-!
# The bundles of a part on discs of the whole

Along an isomorphism of algebras the disc of a node around all labels of a part, punctured at
some, is the disc around the images of these labels, punctured at theirs.  So the bundles of the
part at these nodes move there, with their restrictions.

## Main definitions

* `LanglandsTheory.partHom`, `LanglandsTheory.partBundle`, `LanglandsTheory.fromPart`

## Main results

* `LanglandsTheory.exists_partRestrict`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Transport

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Z : Over B} {Q : SchemeTorsor G Y'}
  {P : SchemeTorsor G Y} {S : SchemeTorsor G Z}

/-- Over an isomorphism of bases a map of torsors factors through every other. -/
theorem exists_mapOver_factor {a : Y' ⟶ Y} [IsIso a] (e : MapOver a Q P) {c : Y' ⟶ Z}
    (t : MapOver c Q S) {b : Y ⟶ Z} (w : a ≫ b = c) :
    ∃ t' : MapOver b P S, e.hom ≫ t'.hom = t.hom := by
  let v := e.lift (MapOver.idMap P rfl) (inv a) (IsIso.inv_hom_id a)
  have hv : v.hom ≫ e.hom = 𝟙 _ := MapOver.lift_hom_fst e _ _ _
  have : IsIso e.hom := e.isPullback.isIso_fst_of_isIso
  have hv' : e.hom ≫ v.hom = 𝟙 _ := by rw [← cancel_mono e.hom, Category.assoc, hv]; simp
  refine ⟨v.compOver t ((IsIso.inv_comp_eq _).2 w.symm), ?_⟩
  show e.hom ≫ v.hom ≫ t.hom = _
  rw [reassoc_of% hv']

/-- Over an isomorphism of bases maps out of a torsor are determined by composites. -/
theorem hom_ext_of_iso {a : Y' ⟶ Y} [IsIso a] (e : MapOver a Q P) {W : Over B} {u v : P.tot ⟶ W}
    (h : e.hom ≫ u = e.hom ≫ v) : u = v :=
  have : IsIso e.hom := e.isPullback.isIso_fst_of_isIso
  (cancel_epi e.hom).1 h

end Transport

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}

section Proper

variable [IsProper X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ρ ⟶ B.operation) (φ : R ⟶ B.algebra)
  (hp : ∀ i, B.points i = testHom φ ≫ x (labelMap f i)) {Q : Set (Label ρ)}
  (hQ : Set.range (labelMap f) = Q) {J J' : Set (Label ρ)}

include hp hQ in
/-- The map from the disc around the labels of the part punctured at some. -/
def partHom (m : ChainNode B.operation) (h : J ⊆ Q) :
    innerDisc x h ⟶ (aroundAll m (labelMap f ⁻¹' J)).disc B.points where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, hQ ▸ Set.mem_range_self i, rfl⟩, (hp i).symm⟩
  mem_punctured p hp' := by
    obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp'
    obtain ⟨i, rfl⟩ : j ∈ Set.range (labelMap f) := hQ ▸ h hj
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hj, hp i⟩)

/-- Along an isomorphism of algebras it is an isomorphism. -/
theorem isIso_partHom [IsIso φ] (m : ChainNode B.operation) (h : J ⊆ Q) :
    IsIso (functionsTestHom X (partHom f φ hp hQ m h)) := by
  have : IsIso (partHom f φ hp hQ m h) := by
    refine ⟨⟨inv φ, fun q hq => ?_, fun p hp' => Or.inl ?_⟩, ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      obtain ⟨i, rfl⟩ : j ∈ Set.range (labelMap f) := hQ ▸ hj
      exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, Set.mem_univ i, rfl⟩,
        (congrArg (testHom (inv φ) ≫ ·) (hp i)).trans (LanglandsSpectral.testHom_inv_comp φ _)⟩
    · obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp'
      exact (ChainNode.mem_pointsAt _).2 ⟨_, hi,
        ((congrArg (testHom (inv φ) ≫ ·) (hp i)).trans
          (LanglandsSpectral.testHom_inv_comp φ _)).symm⟩
    · exact PuncturedDiscData.Hom.ext (IsIso.hom_inv_id φ)
    · exact PuncturedDiscData.Hom.ext (IsIso.inv_hom_id φ)
  exact inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
    ((PuncturedDiscData.functionsFunctor.map _).op)))

/-- The bundle of the part at a node around all labels, on the disc of the whole. -/
def partBundle [IsIso φ] (m : ChainNode B.operation) (h : J ⊆ Q) :
    SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj (innerDisc x h))) :=
  have := isIso_partHom f φ hp hQ m h
  (B.torsor (aroundAll m (labelMap f ⁻¹' J))).pullback
    (inv (functionsTestHom X (partHom f φ hp hQ m h)))

/-- The identification with the bundle of the part. -/
def fromPart [IsIso φ] (m : ChainNode B.operation) (h : J ⊆ Q) :
    MapOver (functionsTestHom X (partHom f φ hp hQ m h))
      (B.torsor (aroundAll m (labelMap f ⁻¹' J))) (partBundle f φ hp hQ m h) :=
  have := isIso_partHom f φ hp hQ m h
  (MapOver.ofPullback _ _).lift (MapOver.idMap _ rfl)
    (functionsTestHom X (partHom f φ hp hQ m h)) (IsIso.hom_inv_id _)

/-- Nodes of the part restrict when their changes are among the punctured labels. -/
theorem aroundAll_preimage_le {m m' : ChainNode B.operation} (hJ : J ⊆ J')
    (hc : changedLabels m m' ⊆ labelMap f ⁻¹' J') :
    aroundAll m (labelMap f ⁻¹' J) ≤ aroundAll m' (labelMap f ⁻¹' J') :=
  ⟨subset_rfl, fun _ hj _ => hJ hj, fun a ha _ hj _ => hc ⟨a, ha, hj⟩⟩

variable [IsIso φ]

/-- The bundles of the part keep its restrictions. -/
theorem exists_partRestrict {m m' : ChainNode B.operation} (hJ : J ⊆ J') (h₀ : J ⊆ Q)
    (h' : J' ⊆ Q)
    (hle : aroundAll m (labelMap f ⁻¹' J) ≤ aroundAll m' (labelMap f ⁻¹' J')) :
    ∃ r : MapOver (functionsTestHom X (innerPunct x hJ h₀ h')) (partBundle f φ hp hQ m' h')
        (partBundle f φ hp hQ m h₀),
      (fromPart f φ hp hQ m' h').hom ≫ r.hom =
        (B.restrict hle).hom ≫ (fromPart f φ hp hQ m h₀).hom := by
  have := isIso_partHom f φ hp hQ m' h'
  refine exists_mapOver_factor (fromPart f φ hp hQ m' h')
    ((B.restrict hle).compOver (fromPart f φ hp hQ m h₀) rfl) ?_
  exact (ChainPoint.functionsTestHom_comp (innerPunct x hJ h₀ h') (partHom f φ hp hQ m' h')
    (innerPunct x hJ h₀ h' ≫ partHom f φ hp hQ m' h') rfl).trans
    (ChainPoint.functionsTestHom_comp _ _ _
      ((Category.comp_id φ).trans (Category.id_comp φ).symm)).symm

end Proper

end LanglandsTheory

end
