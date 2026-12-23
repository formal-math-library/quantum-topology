import Canon.Lemmas.InfinityCat.ObjectPieces

/-!
# Two legs of a cospan in a small thin category

Two sets of objects of a thin category, each with a least object, whose meet has a least object
and which have no arrows between their parts outside the meet. Maps over a base out of their
union are fibre products of maps out of the legs, so restriction between two such unions with
matching least objects is a weak equivalence into a left fibration.

## Main definitions and results

* `InfinityCat.CospanLegs`, `InfinityCat.CospanLegs.IsLocal`.
* `InfinityCat.CospanLegs.isWeakEquivalence_precomp_union`.
* `InfinityCat.CospanLegs.isLocal_of_functor`, `InfinityCat.CospanLegs.isLocal_of_isLocalAlong`:
  locality from a smaller diagram, and from locality along a cospan.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- Two sets of objects with least objects, meeting in one with a least object and otherwise
unrelated. -/
structure CospanLegs (I : Type) [SmallCategory I] where
  /-- The left leg. -/
  P : Set I
  /-- The right leg. -/
  Q : Set I
  /-- The least object of the left leg. -/
  left : I
  /-- The least object of the right leg. -/
  right : I
  /-- The least object of the meet. -/
  mid : I
  left_mem : left ∈ P
  right_mem : right ∈ Q
  mid_mem : mid ∈ P ∩ Q
  left_le : ∀ i ∈ P, Nonempty (left ⟶ i)
  right_le : ∀ i ∈ Q, Nonempty (right ⟶ i)
  mid_le : ∀ i ∈ P ∩ Q, Nonempty (mid ⟶ i)
  hom_to : ∀ i ∈ P, ∀ j ∈ Q, Nonempty (i ⟶ j) → i ∈ Q ∨ j ∈ P
  hom_from : ∀ i ∈ P, ∀ j ∈ Q, Nonempty (j ⟶ i) → i ∈ Q ∨ j ∈ P

namespace CospanLegs

variable {I J : Type} [SmallCategory I] [SmallCategory J] {B : SSet.{u}} {F : Over B}

/-- The union of the legs is covered by them. -/
theorem bicartSq (c : CospanLegs I) :
    SSet.Subcomplex.BicartSq (objectSubcomplex.{u} (c.P ∩ c.Q)) (objectSubcomplex c.P)
      (objectSubcomplex c.Q) (objectSubcomplex (c.P ∪ c.Q)) :=
  bicartSq_objectSubcomplex c.hom_to c.hom_from

/-- A left fibration is local along the legs when maps out of the diagram restrict to maps out of
their union by a weak equivalence. -/
def IsLocal (c : CospanLegs I) (d : nerve (AsSmall.{u} I) ⟶ B) (F : Over B) : Prop :=
  HigherCat.IsWeakEquivalence
    (mapOver.precomp (objectSubcomplex.{u} (c.P ∪ c.Q)).ι (rfl : _ ≫ d = _) F.hom)

/-- The union of the legs is carried into the union. -/
theorem map_union {c' : CospanLegs J} {c : CospanLegs I} (φ : J ⥤ I)
    (hP : ∀ j ∈ c'.P, φ.obj j ∈ c.P) (hQ : ∀ j ∈ c'.Q, φ.obj j ∈ c.Q) :
    ∀ j ∈ c'.P ∪ c'.Q, φ.obj j ∈ c.P ∪ c.Q :=
  fun j hj => hj.imp (hP j) (hQ j)

variable [Quiver.IsThin I] [Quiver.IsThin J]

/-- Restriction between unions of legs with matching least objects is a weak equivalence. -/
theorem isWeakEquivalence_precomp_union (c' : CospanLegs J) (c : CospanLegs I) (φ : J ⥤ I)
    (hP : ∀ j ∈ c'.P, φ.obj j ∈ c.P) (hQ : ∀ j ∈ c'.Q, φ.obj j ∈ c.Q)
    (hl : φ.obj c'.left = c.left) (hr : φ.obj c'.right = c.right) (hm : φ.obj c'.mid = c.mid)
    (d : nerve (AsSmall.{u} I) ⟶ B) (hF : SSet.leftFibrations F.hom) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (pieceMap.{u} φ (map_union φ hP hQ))
      (pieceMap_ι_assoc φ _ d) F.hom) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hF.kanComplex_mapOver g
  let d' : nerve (AsSmall.{u} J) ⟶ B := smallMap φ ≫ d
  have sq := LeftLocalization.isPullback_precomp_union (q := F.hom) d c.bicartSq
  have sq' := LeftLocalization.isPullback_precomp_union (q := F.hom) d' c'.bicartSq
  have : Fibration (LeftLocalization.sieveRes d F.hom c.bicartSq.le₁₂) :=
    hF.fibration_precomp _ _
  have : Fibration (LeftLocalization.sieveRes d' F.hom c'.bicartSq.le₁₂) :=
    hF.fibration_precomp _ _
  have hPQ : ∀ j ∈ c'.P ∩ c'.Q, φ.obj j ∈ c.P ∩ c.Q := fun j hj => ⟨hP j hj.1, hQ j hj.2⟩
  have leg : ∀ {S : Set J} {T : Set I} (h : ∀ j ∈ S, φ.obj j ∈ T) {j : J} (hj : j ∈ S)
      (hS : ∀ k ∈ S, Nonempty (j ⟶ k)) (hT : ∀ k ∈ T, Nonempty (φ.obj j ⟶ k)),
      HigherCat.IsWeakEquivalence (mapOver.precomp (pieceMap.{u} φ h)
        (pieceMap_ι_assoc φ _ d) F.hom) := fun {S T} h j hj hS hT =>
    mapOver.isWeakEquivalence_precomp_of_vertex hF _ _ (pieceMap_objectVertex φ h hj)
      (leftAnodyne_const_objectVertex (h j hj) hT) (leftAnodyne_const_objectVertex hj hS)
  refine Export.isWeakEquivalence_of_isPullback_cospan
    (α := mapOver.precomp (pieceMap.{u} φ hP) (pieceMap_ι_assoc φ _ d) F.hom)
    (β := mapOver.precomp (pieceMap.{u} φ hQ) (pieceMap_ι_assoc φ _ d) F.hom)
    (γ := mapOver.precomp (pieceMap.{u} φ hPQ) (pieceMap_ι_assoc φ _ d) F.hom)
    (leg hP c'.left_mem c'.left_le (hl ▸ c.left_le))
    (leg hQ c'.right_mem c'.right_le (hr ▸ c.right_le))
    (leg hPQ c'.mid_mem c'.mid_le (hm ▸ c.mid_le)) ?_ ?_ sq sq' ?_ ?_
  all_goals
    simp only [LeftLocalization.sieveRes, mapOver.precomp_precomp]
    exact LeftLocalization.precomp_congr ((cancel_mono (Subcomplex.ι _)).1 (by
      simp only [Category.assoc, pieceMap_ι, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι_assoc])) _ _

/-- **Locality from a smaller diagram** with matching least objects, the least of all
included. -/
theorem isLocal_of_functor (c' : CospanLegs J) (c : CospanLegs I) (φ : J ⥤ I)
    (hP : ∀ j ∈ c'.P, φ.obj j ∈ c.P) (hQ : ∀ j ∈ c'.Q, φ.obj j ∈ c.Q)
    (hl : φ.obj c'.left = c.left) (hr : φ.obj c'.right = c.right) (hm : φ.obj c'.mid = c.mid)
    {a : J} (ha : ∀ j, Nonempty (a ⟶ j)) (ha' : ∀ i, Nonempty (φ.obj a ⟶ i))
    (d : nerve (AsSmall.{u} I) ⟶ B) (hF : SSet.leftFibrations F.hom)
    (h : c'.IsLocal (smallMap φ ≫ d) F) : c.IsLocal d F := by
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_precomp_union c' c φ hP hQ hl hr hm d hF) ?_
  have hφ := mapOver.isWeakEquivalence_precomp_of_vertex hF (smallMap.{u} φ)
    (rfl : smallMap.{u} φ ≫ d = _) (smallMap_mk₀ φ a) (leftAnodyne_const_mk₀ ha')
    (leftAnodyne_const_mk₀ ha)
  convert hφ.comp h using 1
  rw [mapOver.precomp_precomp, mapOver.precomp_precomp]
  exact LeftLocalization.precomp_congr (pieceMap_ι _ _) _ _

omit [Quiver.IsThin I] [Quiver.IsThin J] in
/-- The legs of the cospan itself. -/
def walkingCospan : CospanLegs WalkingCospan where
  P := {c | c ≠ WalkingCospan.right}
  Q := {c | c ≠ WalkingCospan.left}
  left := WalkingCospan.left
  right := WalkingCospan.right
  mid := WalkingCospan.one
  left_mem := nofun
  right_mem := nofun
  mid_mem := ⟨nofun, nofun⟩
  left_le := by
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hc rfl).elim]
  right_le := by
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inr⟩, (hc rfl).elim, ⟨𝟙 _⟩]
  mid_le := by
    rintro (_ | _ | _) hc
    exacts [⟨𝟙 _⟩, (hc.2 rfl).elim, (hc.1 rfl).elim]
  hom_to := by
    rintro (_ | _ | _) hi (_ | _ | _) hj ⟨f⟩ <;> 
      first | (simp_all; done) | exact (nomatch f)
  hom_from := by
    rintro (_ | _ | _) hi (_ | _ | _) hj ⟨f⟩ <;>
      first | (simp_all; done) | exact (nomatch f)

omit [Quiver.IsThin J] in
/-- **Locality from locality along a cospan.** -/
theorem isLocal_of_isLocalAlong (c : CospanLegs I) (ψ : WalkingCospan ⥤ I)
    (hl : ψ.obj WalkingCospan.left = c.left) (hr : ψ.obj WalkingCospan.right = c.right)
    (hm : ψ.obj WalkingCospan.one = c.mid) (d : nerve (AsSmall.{u} I) ⟶ B)
    (hF : SSet.leftFibrations F.hom)
    (h : IsLocalAlong (Over.homMk (smallMap.{u} ψ) : Over.mk (smallMap.{u} ψ ≫ d) ⟶ Over.mk d) F) :
    c.IsLocal d F := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hF.kanComplex_mapOver g
  have hP : ∀ j ∈ walkingCospan.P, ψ.obj j ∈ c.P := by
    rintro (_ | _ | _) hj
    exacts [hm ▸ c.mid_mem.1, hl ▸ c.left_mem, (hj rfl).elim]
  have hQ : ∀ j ∈ walkingCospan.Q, ψ.obj j ∈ c.Q := by
    rintro (_ | _ | _) hj
    exacts [hm ▸ c.mid_mem.2, (hj rfl).elim, hr ▸ c.right_mem]
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_precomp_union walkingCospan c ψ hP hQ hl hr hm d hF) ?_
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at h
  have hU : objectSubcomplex.{u} (walkingCospan.P ∪ walkingCospan.Q) = ⊤ := by
    have hU : ∀ j : WalkingCospan, j ∈ walkingCospan.P ∪ walkingCospan.Q := by
      rintro (_ | _ | _)
      exacts [Or.inl nofun, Or.inl nofun, Or.inr nofun]
    exact top_unique fun _ x _ => (mem_objectSubcomplex_iff x).2 fun i => hU _
  have : IsIso (objectSubcomplex.{u} (walkingCospan.P ∪ walkingCospan.Q)).ι := by
    rw [hU]
    infer_instance
  have hι : HigherCat.IsWeakEquivalence (mapOver.precomp
      (objectSubcomplex.{u} (walkingCospan.P ∪ walkingCospan.Q)).ι
      (rfl : _ ≫ smallMap.{u} ψ ≫ d = _) F.hom) := by
    refine LeftLocalization.isWeakEquivalence_precomp_leftAnodyne hF _ ?_ _
    intro X T q hq
    infer_instance
  have h' : HigherCat.IsWeakEquivalence
      (mapOver.precomp (smallMap.{u} ψ) (rfl : smallMap.{u} ψ ≫ d = _) F.hom) := h
  convert h'.comp hι using 1
  rw [mapOver.precomp_precomp]
  refine Eq.trans ?_ (mapOver.precomp_precomp _ _ _ _ _).symm
  exact LeftLocalization.precomp_congr (pieceMap_ι _ _) _ _

end CospanLegs

end InfinityCat

end
