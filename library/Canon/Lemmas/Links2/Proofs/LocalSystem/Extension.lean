import Canon.Other.Proofs.Lemmas.Topology.LocalSystem
import Canon.Published2.LocalSystem.Cover

/-!
# Local systems on a directed basis of open sets and on a directed open cover

Two constructions turn a diagram of isomorphisms into a functor on the fundamental groupoid of `X`.
One takes a family `B` of open sets, indexed by a preorder `J` and directed downwards at each point,
and a functor `L : J ⥤ C`. The other takes a functor `U` from a category `J'` to the open sets whose
members around each point form a cofiltered category, and a functor on the opposite of `J'`.

They agree for every `B` and `L`. If `B` is monotone, take `U = B` and the inverses of the maps of
`L`; in general take the open subsets of the members of `B`. Both cases are refinements of `B`, and
for each refinement the functors, the stalks and the parallel transport are the same.

## Main results

* `Published2.Links.LocalSystem.isCofiltered_around_iff`, `isCofiltered_piece_iff`: the conditions
  on the covers agree.
* `Published2.Links.LocalSystem.extendIso`: the functors on the fundamental groupoid agree.
* `Published2.Links.LocalSystem.transport_comp_stalkCompare`: parallel transport agrees.
-/

open CategoryTheory TopologicalSpace Opposite Canon
open Published2.LocalSystem.Cover

noncomputable section

namespace Published2.Links.LocalSystem

universe u v

variable {X : Type*} [TopologicalSpace X] {J : Type*} [Preorder J] {C : Type u} [Category.{v} C]
  {B : J → Opens X}

/-- A functor `U` from a category `J'` to the open sets refines the family `B` along `φ : J' ⥤ J`
when `U j'` lies in `B (φ j')` and every `B j` lies in some `U j'` with `φ j' ≤ j`. -/
structure IsRefinement {J' : Type*} [Category* J'] (φ : J' ⥤ J) (U : J' ⥤ Opens X)
    (B : J → Opens X) : Prop where
  le : ∀ j', U.obj j' ≤ B (φ.obj j')
  exists_le : ∀ j, ∃ j', φ.obj j' ≤ j ∧ B j ≤ U.obj j'

/-- A monotone family of open sets, as a functor, refines itself. -/
theorem isRefinement_self (hB : Monotone B) : IsRefinement (𝟭 J) hB.functor B :=
  ⟨fun _ => le_rfl, fun j => ⟨j, le_rfl, le_rfl⟩⟩

/-- The members of a directed open cover, indexed by a preorder, that contain a point form a
cofiltered category. -/
theorem isCofiltered_around {J' : Type*} [Preorder J'] {U : J' ⥤ Opens X} {x : X}
    (h₀ : ∃ j, x ∈ U.obj j)
    (h : ∀ i j, x ∈ U.obj i → x ∈ U.obj j → ∃ k, k ≤ i ∧ k ≤ j ∧ x ∈ U.obj k) :
    IsCofiltered (Around U x) where
  nonempty := h₀.elim fun j hj => ⟨⟨j, hj⟩⟩
  cone_objs i j := by
    obtain ⟨k, hi, hj, hk⟩ := h i.1 j.1 i.2 j.2
    exact ⟨⟨k, hk⟩, ⟨homOfLE hi⟩, ⟨homOfLE hj⟩, trivial⟩
  cone_maps i _ _ _ :=
    ⟨i, 𝟙 i, congrArg (𝟙 i ≫ ·) (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩

/-- For a monotone family `B` the two ways to say that it is a directed open cover agree. -/
theorem isCofiltered_around_iff (hB : Monotone B) :
    (∀ x, IsCofiltered (Around hB.functor x)) ↔ IsDownDirectedCover B := by
  refine ⟨fun h => ⟨fun x => ?_, fun i j x hi hj => ?_⟩, fun h x => ?_⟩
  · obtain ⟨k⟩ := (h x).nonempty
    exact ⟨k.1, k.2⟩
  · obtain ⟨k, p, q, -⟩ := (h x).cone_objs ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨k.1, leOfHom p.hom, leOfHom q.hom, k.2⟩
  · exact isCofiltered_around (h.covers x) fun i j hi hj => h.directed hi hj

/-- The open subsets of the members of a family `B` of open sets. -/
abbrev Piece (B : J → Opens X) : Type _ :=
  {q : J × Opens X // q.2 ≤ B q.1}

/-- The index of a piece. -/
def pieceIndex (B : J → Opens X) : Piece B ⥤ J :=
  Monotone.functor (f := fun q => q.1.1) fun _ _ h => h.1

/-- The open set of a piece. -/
def pieceOpens (B : J → Opens X) : Piece B ⥤ Opens X :=
  Monotone.functor (f := fun q => q.1.2) fun _ _ h => h.2

/-- Any family of open sets is refined by the open subsets of its members. -/
theorem isRefinement_piece (B : J → Opens X) : IsRefinement (pieceIndex B) (pieceOpens B) B :=
  ⟨fun q => q.2, fun j => ⟨⟨(j, B j), le_rfl⟩, le_rfl, le_rfl⟩⟩

/-- A family of open sets is a directed open cover if and only if the open subsets of its members
are one. -/
theorem isCofiltered_piece_iff :
    (∀ x, IsCofiltered (Around (pieceOpens B) x)) ↔ IsDownDirectedCover B := by
  refine ⟨fun h => ⟨fun x => ?_, fun i j x hi hj => ?_⟩, fun h x => ?_⟩
  · obtain ⟨k⟩ := (h x).nonempty
    exact ⟨k.1.1.1, k.1.2 k.2⟩
  · obtain ⟨k, p, q, -⟩ := (h x).cone_objs ⟨⟨(i, B i), le_rfl⟩, hi⟩ ⟨⟨(j, B j), le_rfl⟩, hj⟩
    exact ⟨k.1.1.1, (leOfHom p.hom).1, (leOfHom q.hom).1, k.1.2 k.2⟩
  · refine isCofiltered_around ?_ fun p q hp hq => ?_
    · obtain ⟨j, hj⟩ := h.covers x
      exact ⟨⟨(j, B j), le_rfl⟩, hj⟩
    · obtain ⟨k, hkp, hkq, hk⟩ := h.directed (p.2 hp) (q.2 hq)
      exact ⟨⟨(k, B k ⊓ (p.1.2 ⊓ q.1.2)), inf_le_left⟩, ⟨hkp, inf_le_right.trans inf_le_left⟩,
        ⟨hkq, inf_le_right.trans inf_le_right⟩, hk, hp, hq⟩

variable {J' : Type*} [Category* J'] (L : J ⥤ C) [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)]

/-- The values of a diagram of isomorphisms on the members of a refinement, with the inverses of the
maps of the diagram as restriction maps. -/
def restrictions (φ : J' ⥤ J) : J'ᵒᵖ ⥤ C where
  obj j := L.obj (φ.obj j.unop)
  map f := inv (L.map (φ.map f.unop))
  map_id j := by simp
  map_comp f g := by simp

instance (φ : J' ⥤ J) {i j : J'ᵒᵖ} (f : i ⟶ j) : IsIso ((restrictions L φ).map f) :=
  inferInstanceAs (IsIso (inv (L.map (φ.map f.unop))))

variable {φ : J' ⥤ J} {U : J' ⥤ Opens X} [∀ x : X, IsCofiltered (Around U x)]

/-- The isomorphism from the value on a member of the refinement to the stalk. -/
def memberIso (i : J') (x : X) (hx : x ∈ U.obj i) :
    L.obj (φ.obj i) ≅ stalk U (restrictions L φ) x :=
  asIso (X := (restrictions L φ).obj (op i)) (toStalk U (restrictions L φ) i x hx)

/-- The isomorphisms to the stalk are compatible with the maps of the diagram. -/
theorem map_memberIso {k i : J'} (f : k ⟶ i) (x : X) (hk : x ∈ U.obj k) (hi : x ∈ U.obj i) :
    L.map (φ.map f) ≫ (memberIso L i x hi).hom = (memberIso L k x hk).hom := by
  have h := map_toStalk U (restrictions L φ) f x hk
  rw [show (memberIso L i x hi).hom = (restrictions L φ).map f.op ≫ (memberIso L k x hk).hom from
    h.symm]
  exact IsIso.hom_inv_id_assoc (L.map (φ.map f)) _

/-- The isomorphism from the value at `j` to a stalk can be computed at each member of the
refinement that lies below `j`. -/
theorem map_inv_map_memberIso {j : J} {i i' : J'} (hi : φ.obj i ≤ j) (hi' : φ.obj i' ≤ j) {x : X}
    (hx : x ∈ U.obj i) (hx' : x ∈ U.obj i') :
    L.map (homOfLE hi') ≫ inv (L.map (homOfLE hi)) ≫ (memberIso L i x hx).hom =
      (memberIso L i' x hx').hom := by
  obtain ⟨k, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs (⟨i, hx⟩ : Around U x) ⟨i', hx'⟩
  have hp : L.map (φ.map q.hom) ≫ L.map (homOfLE hi') =
      L.map (φ.map p.hom) ≫ L.map (homOfLE hi) := by
    rw [← L.map_comp, ← L.map_comp]
    rfl
  rw [← cancel_epi (L.map (φ.map q.hom)), reassoc_of% hp, map_memberIso L q.hom x k.2 hx',
    IsIso.hom_inv_id_assoc, map_memberIso L p.hom x k.2 hx]

variable (h : IsRefinement φ U B)

/-- The isomorphism from the value of the diagram at `j` to the stalk at a point of `B j`. -/
def germIso (j : J) (x : X) (hx : x ∈ B j) : L.obj j ≅ stalk U (restrictions L φ) x :=
  (asIso (L.map (homOfLE (h.exists_le j).choose_spec.1))).symm ≪≫
    memberIso L _ x ((h.exists_le j).choose_spec.2 hx)

/-- The isomorphism to the stalk, computed at a member of the refinement below `j`. -/
theorem map_germIso {j : J} {i : J'} (hij : φ.obj i ≤ j) {x : X} (hi : x ∈ U.obj i) (hx : x ∈ B j) :
    L.map (homOfLE hij) ≫ (germIso L h j x hx).hom = (memberIso L i x hi).hom :=
  map_inv_map_memberIso L _ hij _ hi

/-- The monodromy functor of the local system on the refinement extends the diagram. -/
def coverExtension : LocalSystemExtension B L where
  functor := monodromyFunctor U (restrictions L φ)
  germ := germIso L h
  map_germ {i j} hij x hi hj := by
    have hi' := (h.exists_le i).choose_spec
    refine (cancel_epi (L.map (homOfLE hi'.1))).1 ?_
    refine ((L.map_comp_assoc _ _ _).symm.trans ?_).trans
      (map_germIso L h hi'.1 (hi'.2 hi) hi).symm
    exact map_germIso L h (hi'.1.trans hij) (hi'.2 hi) hj
  germ_map j x y p hx hy hp :=
    (Category.assoc _ _ _).trans (congrArg _ (toStalk_transport U (restrictions L φ) _ _ p
      fun t => (h.exists_le j).choose_spec.2 (hp t)))

/-- **The functors on the fundamental groupoid.**  The functor built from the diagram `L` on a
directed basis `B` is isomorphic to the monodromy functor of the local system given by `L` on a
directed open cover that refines `B`. -/
def extendIso (hB : IsDownDirectedCover B) : (LocalSystemExtension.extend L hB).functor ≅
    monodromyFunctor U (restrictions L φ) :=
  LocalSystemExtension.mapIso hB (Iso.refl L) (.extend L hB) (coverExtension L h)

/-- **The stalks.**  The value of the functor built from the diagram at a point is isomorphic to the
stalk of the local system there. -/
def stalkCompare (hB : IsDownDirectedCover B) (x : X) :
    LocalSystemExtension.stalk L hB x ≅ stalk U (restrictions L φ) x :=
  (extendIso L h hB).app ⟨x⟩

/-- The isomorphism of the stalks is the one given by the values of the diagram around the point. -/
theorem stalkIso_stalkCompare (hB : IsDownDirectedCover B) (i : J') (x : X) (hx : x ∈ U.obj i) :
    (LocalSystemExtension.stalkIso L hB (h.le i hx)).hom ≫ (stalkCompare L h hB x).hom =
      toStalk U (restrictions L φ) i x hx := by
  refine (LocalSystemExtension.germ_mapHom hB (𝟙 L) (.extend L hB) (coverExtension L h) _ x
    (h.le i hx)).trans ((Category.id_comp _).trans ?_)
  refine Eq.trans ?_ (map_germIso L h le_rfl hx (h.le i hx))
  exact ((congrArg (· ≫ _) (L.map_id _)).trans (Category.id_comp _)).symm

/-- **Parallel transport.**  The transport of the morphisms from `c` to the stalks is composition
with the parallel transport of the local system. -/
theorem transport_comp_stalkCompare (hB : IsDownDirectedCover B) (c : C) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (f : c ⟶ LocalSystemExtension.stalk L hB x) :
    LocalSystemExtension.transport L hB c γ f ≫ (stalkCompare L h hB y).hom =
      (f ≫ (stalkCompare L h hB x).hom) ≫ transport U (restrictions L φ) γ := by
  have hf := LocalSystemExtension.transport_precomp L hB _ f γ (𝟙 _)
  rw [Category.comp_id] at hf
  rw [hf, Category.assoc, Category.assoc]
  exact congrArg (f ≫ ·) ((extendIso L h hB).hom.naturality (X := ⟨x⟩) (Y := ⟨y⟩) γ)

end Published2.Links.LocalSystem
