/-
Realised algebroids lift along strictly surjective weak equivalences.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Lifts of algebroids

A weak equivalence of Morita contexts with one object is fully faithful on 2-morphisms.  If it is
surjective on objects and 1-morphisms, all algebroids lift, functorially by choice, and an algebroid
and the chosen lift of its image are the two halves of one algebroid.  So the transport of realised
algebroids is a weak equivalence of nerves.

## Main definitions

* `Algebroid.chosenLift`: a lift of an algebroid.
* `Algebroid.joined`: an algebroid joined to the lift of its image.

## Main results

* `Algebroid.exists_lift`: algebroids lift to given lifts of their objects and multiplications.
* `isWeakEquivalence_transport_of_surjective`: the transport is a weak equivalence of nerves.
-/

universe w v u

open CategoryTheory HigherFusion HigherCat

namespace FurtherProofs.MultifusionClassification

/-- The source of a composite. -/
theorem left_hcomp {B : Type*} [Bicategory B] (p q : Quiver.Total B) :
    (hcomp p q).left = p.left := by
  rw [hcomp]
  split <;> rfl

/-- The target of a composite. -/
theorem right_hcomp {B : Type*} [Bicategory B] {p q : Quiver.Total B} (h : p.right = q.left) :
    (hcomp p q).right = q.right := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨b', c, q⟩ := q
  cases h
  rw [← arr_comp_eq]

section Cells

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
  (hF : ∀ x y, (F.map x y).IsEquivalence)

include hF

/-- 2-morphisms lift along a functor that is full on 2-morphisms. -/
theorem exists_mapCell_eq {p q : Quiver.Total B} (hl : p.left = q.left) (hr : p.right = q.right)
    {c : Cell C} (hp : arr c.dom = mapArr F p) (hq : arr c.cod = mapArr F q) :
    ∃ d : Cell B, arr d.dom = p ∧ arr d.cod = q ∧ mapCell F d = c := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨a', b', q⟩ := q
  obtain ⟨s, t, g, g', θ⟩ := c
  cases hl; cases hr; cases hp; cases hq
  have := hF a b
  exact ⟨cell ((F.map a b).preimage θ), rfl, rfl, mapCell_preimage F θ⟩

/-- Lifts of 2-morphisms along a functor that is faithful on 2-morphisms are unique. -/
theorem eq_of_mapCell {c d : Cell B} (hdom : arr c.dom = arr d.dom) (hcod : arr c.cod = arr d.cod)
    (h : mapCell F c = mapCell F d) : c = d := by
  obtain ⟨a, b, p, q, θ⟩ := c
  obtain ⟨a', b', p', q', θ'⟩ := d
  cases hdom; cases hcod
  have := hF a b
  exact congrArg cell ((F.map a b).map_injective (eq_of_cell h))

end Cells

namespace Algebroid

variable {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)} {G : Type v}
  (Φ : LinearGrayCat.Functor D D') (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)

include hΦ in
/-- Algebroids with the same objects, multiplications and images are equal. -/
theorem ext_of_map {A B : Algebroid D G} (ho : A.obj = B.obj) (hm : A.mul = B.mul)
    (h : A.map Φ = B.map Φ) : A = B := by
  refine Algebroid.ext ho hm ?_
  funext g h l m
  refine eq_of_mapCell (Φ.fn 0 0) hΦ ?_ ?_ (congrFun (congrFun (congrFun (congrFun
    (congrArg Algebroid.assoc ‹_›) g) h) l) m)
  · rw [A.assoc_dom, B.assoc_dom, ho, hm]
  · rw [A.assoc_cod, B.assoc_cod, ho, hm]

include hΦ in
/-- An algebroid lifts to given lifts of its objects and multiplications. -/
theorem exists_lift (B : Algebroid D' G) {o : G → G → D.hom 0 0}
    {m : G → G → G → Quiver.Total (D.hom 0 0)}
    (hm : ∀ g h l, (m g h l).left = D.tensor (o g h) (o h l) ∧ (m g h l).right = o g l ∧
      mapArr (Φ.fn 0 0) (m g h l) = B.mul g h l) :
    ∃ A : Algebroid D G, A.obj = o ∧ A.mul = m ∧ A.map Φ = B := by
  have ho (g h : G) : Φ.obj 0 0 (o g h) = B.obj g h := by
    rw [← (hm g g h).2.1, ← B.mul_right g g h, ← (hm g g h).2.2]
    rfl
  have key (g h l n : G) : ∃ d : Cell (D.hom 0 0),
      arr d.dom = hcomp (rightArr D (o l n) (m g h l)) (m g l n) ∧
        arr d.cod = hcomp (leftArr D (o g h) (m h l n)) (m g h n) ∧
          mapCell (Φ.fn 0 0) d = B.assoc g h l n := by
    have h₁ : (rightArr D (o l n) (m g h l)).right = (m g l n).left :=
      (congrArg (D.tensor · _) (hm g h l).2.1).trans (hm g l n).1.symm
    have h₂ : (leftArr D (o g h) (m h l n)).right = (m g h n).left :=
      (congrArg (D.tensor _) (hm h l n).2.1).trans (hm g h n).1.symm
    refine exists_mapCell_eq (Φ.fn 0 0) hΦ ?_ ?_ ?_ ?_
    · rw [left_hcomp, left_hcomp]
      exact (congrArg (D.tensor · _) (hm g h l).1).trans
        ((D.tensor_assoc _ _ _).trans (congrArg (D.tensor _) (hm h l n).1).symm)
    · rw [right_hcomp h₁, right_hcomp h₂, (hm g l n).2.1, (hm g h n).2.1]
    · rw [B.assoc_dom, mapArr_hcomp _ h₁, mapArr_rightArr, (hm g h l).2.2, (hm g l n).2.2, ho]
    · rw [B.assoc_cod, mapArr_hcomp _ h₂, mapArr_leftArr, (hm h l n).2.2, (hm g h n).2.2, ho]
  choose d hd₁ hd₂ hd using key
  refine ⟨⟨o, m, d, fun g h l => (hm g h l).1, fun g h l => (hm g h l).2.1, hd₁, hd₂,
    fun g h l n => ?_⟩, rfl, rfl, Algebroid.ext (funext₂ ho) (funext₃ fun g h l => (hm g h l).2.2)
      (funext₃ fun g h l => funext (hd g h l))⟩
  have := hΦ (d g h l n).src (d g h l n).tgt
  have h : IsIso (mapCell (Φ.fn 0 0) (d g h l n)).hom := hd g h l n ▸ B.isIso_assoc g h l n
  exact (isIso_iff_of_reflects_iso _ ((Φ.fn 0 0).map _ _)).1 h

end Algebroid

variable {k : Type u} [Field k] {z z' : BimoduleContext k 0} (θ : z ⟶ z')

/-- A chosen lift of an object. -/
noncomputable def liftObj (Y : (gray z').hom 0 0) : (gray z).hom 0 0 :=
  @Classical.epsilon _ ⟨(gray z).unit 0⟩ fun X => θ.1.functor.obj 0 0 X = Y

/-- A chosen lift of a 1-morphism between given objects. -/
noncomputable def liftArr (X Y : (gray z).hom 0 0) (p : Quiver.Total ((gray z').hom 0 0)) :
    Quiver.Total ((gray z).hom 0 0) :=
  @Classical.epsilon _ ⟨idArr X⟩ fun q =>
    q.left = X ∧ q.right = Y ∧ mapArr (θ.1.functor.fn 0 0) q = p

namespace IsStrictlySurjective

variable {θ} (hθ : IsStrictlySurjective θ)

include hθ

theorem obj_liftObj (Y : (gray z').hom 0 0) : θ.1.functor.obj 0 0 (liftObj θ Y) = Y :=
  Classical.epsilon_spec (p := fun X => θ.1.functor.obj 0 0 X = Y) (hθ.obj_surjective Y)

/-- The ends and the image of a chosen lift. -/
theorem liftArr_spec {X Y : (gray z).hom 0 0} {p : Quiver.Total ((gray z').hom 0 0)}
    (hX : θ.1.functor.obj 0 0 X = p.left) (hY : θ.1.functor.obj 0 0 Y = p.right) :
    (liftArr θ X Y p).left = X ∧ (liftArr θ X Y p).right = Y ∧
      mapArr (θ.1.functor.fn 0 0) (liftArr θ X Y p) = p := by
  refine Classical.epsilon_spec (p := fun q => q.left = X ∧ q.right = Y ∧
    mapArr (θ.1.functor.fn 0 0) q = p) ?_
  obtain ⟨a, b, p⟩ := p
  cases hX; cases hY
  obtain ⟨q, rfl⟩ := hθ.map_surjective X Y p
  exact ⟨arr q, rfl, rfl, rfl⟩

end IsStrictlySurjective

namespace Algebroid

variable {G H : Type u}

/-- Chosen lifts of the multiplications of an algebroid between lifts of its objects. -/
noncomputable def liftMul (B : Algebroid (gray z') G) (o : G → G → (gray z).hom 0 0) (g h l : G) :
    Quiver.Total ((gray z).hom 0 0) :=
  liftArr θ ((gray z).tensor (o g h) (o h l)) (o g l) (B.mul g h l)

variable {θ} (hθ : IsStrictlySurjective θ)

include hθ in
/-- The ends and the images of the lifts. -/
theorem liftMul_spec (B : Algebroid (gray z') G) {o : G → G → (gray z).hom 0 0}
    (ho : ∀ g h, θ.1.functor.obj 0 0 (o g h) = B.obj g h) (g h l : G) :
    (liftMul θ B o g h l).left = (gray z).tensor (o g h) (o h l) ∧
      (liftMul θ B o g h l).right = o g l ∧
        mapArr (θ.1.functor.fn 0 0) (liftMul θ B o g h l) = B.mul g h l :=
  hθ.liftArr_spec (by rw [θ.1.functor.obj_tensor, ho, ho, B.mul_left]) (by rw [ho, B.mul_right])

include hθ in
/-- An algebroid lifts to the chosen lifts of its objects and multiplications. -/
theorem exists_chosenLift (B : Algebroid (gray z') G) : ∃ A : Algebroid (gray z) G,
    (A.obj = fun g h => liftObj θ (B.obj g h)) ∧
      A.mul = liftMul θ B (fun g h => liftObj θ (B.obj g h)) ∧ A.map θ.1.functor = B :=
  exists_lift _ (θ.2.isEquivalence 0 0) B (liftMul_spec hθ B fun g h => hθ.obj_liftObj (B.obj g h))

/-- A lift of an algebroid. -/
noncomputable def chosenLift (B : Algebroid (gray z') G) : Algebroid (gray z) G :=
  (exists_chosenLift hθ B).choose

theorem map_chosenLift (B : Algebroid (gray z') G) : (chosenLift hθ B).map θ.1.functor = B :=
  (exists_chosenLift hθ B).choose_spec.2.2

/-- Lifts are natural. -/
theorem restrict_chosenLift (B : Algebroid (gray z') G) (φ : H → G) :
    (chosenLift hθ B).restrict φ = chosenLift hθ (B.restrict φ) := by
  have h := (exists_chosenLift hθ B).choose_spec
  have h' := (exists_chosenLift hθ (B.restrict φ)).choose_spec
  exact ext_of_map _ (θ.2.isEquivalence 0 0)
    ((congrArg (fun o g h => o (φ g) (φ h)) h.1).trans h'.1.symm)
    ((congrArg (fun o g h l => o (φ g) (φ h) (φ l)) h.2.1).trans h'.2.1.symm)
    ((congrArg (restrict φ) h.2.2).trans h'.2.2.symm)

/-- The objects of an algebroid and the chosen lifts of their images. -/
noncomputable def joinedObj (θ : z ⟶ z') (A : Algebroid (gray z) G) (g h : Bool × G) :
    (gray z).hom 0 0 :=
  if g.1 ∧ h.1 then A.obj g.2 h.2 else liftObj θ (θ.1.functor.obj 0 0 (A.obj g.2 h.2))

/-- The multiplications of an algebroid and chosen lifts of their images. -/
noncomputable def joinedMul (θ : z ⟶ z') (A : Algebroid (gray z) G) (g h l : Bool × G) :
    Quiver.Total ((gray z).hom 0 0) :=
  if g.1 ∧ h.1 ∧ l.1 then A.mul g.2 h.2 l.2 else
    liftMul θ ((A.map θ.1.functor).restrict Prod.snd) (joinedObj θ A) g h l

include hθ in
/-- An algebroid and the chosen lift of its image are the two halves of one algebroid. -/
theorem exists_joined (A : Algebroid (gray z) G) : ∃ B : Algebroid (gray z) (Bool × G),
    B.obj = joinedObj θ A ∧ B.mul = joinedMul θ A ∧
      B.map θ.1.functor = (A.map θ.1.functor).restrict Prod.snd := by
  refine exists_lift _ (θ.2.isEquivalence 0 0) _ fun g h l => ?_
  rw [joinedMul]
  split_ifs with hg
  · refine ⟨?_, ?_, rfl⟩
    · rw [A.mul_left, joinedObj, joinedObj, if_pos ⟨hg.1, hg.2.1⟩, if_pos hg.2]
    · rw [A.mul_right, joinedObj, if_pos ⟨hg.1, hg.2.2⟩]
  · refine liftMul_spec hθ _ (fun g h => ?_) g h l
    rw [joinedObj]
    split
    exacts [rfl, hθ.obj_liftObj _]

/-- An algebroid joined to the lift of its image. -/
noncomputable def joined (A : Algebroid (gray z) G) : Algebroid (gray z) (Bool × G) :=
  (exists_joined hθ A).choose

theorem map_joined (A : Algebroid (gray z) G) :
    (joined hθ A).map θ.1.functor = (A.map θ.1.functor).restrict Prod.snd :=
  (exists_joined hθ A).choose_spec.2.2

/-- The first copy. -/
theorem restrict_true_joined (A : Algebroid (gray z) G) : (joined hθ A).restrict (true, ·) = A := by
  have h := (exists_joined hθ A).choose_spec
  exact ext_of_map _ (θ.2.isEquivalence 0 0)
    ((congrArg (fun o g h => o (true, g) (true, h)) h.1).trans
      (funext₂ fun _ _ => if_pos ⟨rfl, rfl⟩))
    ((congrArg (fun o g h l => o (true, g) (true, h) (true, l)) h.2.1).trans
      (funext₃ fun _ _ _ => if_pos ⟨rfl, rfl, rfl⟩)) (congrArg (restrict (true, ·)) h.2.2)

/-- The second copy. -/
theorem restrict_false_joined (A : Algebroid (gray z) G) :
    (joined hθ A).restrict (false, ·) = chosenLift hθ (A.map θ.1.functor) := by
  have h := (exists_joined hθ A).choose_spec
  have h' := (exists_chosenLift hθ (A.map θ.1.functor)).choose_spec
  have ho (g h : G) : joinedObj θ A (false, g) (false, h) = liftObj θ _ :=
    if_neg fun h => Bool.false_ne_true h.1
  refine ext_of_map _ (θ.2.isEquivalence 0 0)
    ((congrArg (fun o g h => o (false, g) (false, h)) h.1).trans ((funext₂ ho).trans h'.1.symm))
    ((congrArg (fun o g h l => o (false, g) (false, h) (false, l)) h.2.1).trans (Eq.trans
      (funext₃ fun g h l => (if_neg fun h => Bool.false_ne_true h.1).trans ?_) h'.2.1.symm))
    ((congrArg (restrict (false, ·)) h.2.2).trans h'.2.2.symm)
  rw [liftMul, liftMul, ho, ho, ho]
  rfl

/-- Joining is natural. -/
theorem restrict_joined (A : Algebroid (gray z) G) (φ : H → G) :
    (joined hθ A).restrict (Prod.map id φ) = joined hθ (A.restrict φ) := by
  have h := (exists_joined hθ A).choose_spec
  have h' := (exists_joined hθ (A.restrict φ)).choose_spec
  exact ext_of_map _ (θ.2.isEquivalence 0 0)
    ((congrArg (fun o g h => o (Prod.map id φ g) (Prod.map id φ h)) h.1).trans h'.1.symm)
    ((congrArg (fun o g h l => o (Prod.map id φ g) (Prod.map id φ h) (Prod.map id φ l))
      h.2.1).trans h'.2.1.symm)
    ((congrArg (restrict (Prod.map id φ)) h.2.2).trans h'.2.2.symm)

end Algebroid

namespace RealizedAlgebroid

variable {θ} (hθ : IsStrictlySurjective θ)

/-- The lifts of realised algebroids. -/
noncomputable def lift : RealizedAlgebroid z' ⥤ RealizedAlgebroid z where
  obj B := ⟨B.index, B.nonempty, .chosenLift hθ B.toAlgebroid, .of_map hθ <| by
    rw [Algebroid.map_chosenLift]
    exact B.isRealized⟩
  map {A B} f := ⟨f.1, (congrArg (Algebroid.chosenLift hθ) f.2).trans
    (Algebroid.restrict_chosenLift hθ _ _).symm⟩

/-- Realised algebroids joined to the lifts of their images. -/
noncomputable def join : RealizedAlgebroid z ⥤ RealizedAlgebroid z where
  obj A := ⟨Bool × A.index, have := A.nonempty; inferInstance, .joined hθ A.toAlgebroid,
    .of_map hθ <| by
      rw [Algebroid.map_joined]
      exact (A.isRealized.map θ).restrict _⟩
  map {A B} f := ⟨Prod.map id f.1, (congrArg (Algebroid.joined hθ) f.2).trans
    (Algebroid.restrict_joined hθ _ _).symm⟩

/-- The first copy. -/
noncomputable def toJoin : 𝟭 (RealizedAlgebroid z) ⟶ join hθ where
  app A := ⟨(true, ·), (Algebroid.restrict_true_joined hθ _).symm⟩

/-- The second copy. -/
noncomputable def liftToJoin : transport θ ⋙ lift hθ ⟶ join hθ where
  app A := ⟨(false, ·), (Algebroid.restrict_false_joined hθ _).symm⟩

/-- The images of the lifts. -/
noncomputable def liftTransport : lift hθ ⋙ transport θ ⟶ 𝟭 (RealizedAlgebroid z') where
  app B := ⟨id, Algebroid.map_chosenLift hθ _⟩

end RealizedAlgebroid

/-- **Algebroids lift along strictly surjective weak equivalences**: the transport is a weak
equivalence of nerves. -/
theorem isWeakEquivalence_transport_of_surjective {z z' : BimoduleContext k 0} (θ : z ⟶ z')
    (h : IsStrictlySurjective θ) : IsWeakEquivalence (nerveMap (RealizedAlgebroid.transport θ)) :=
  isWeakEquivalence_nerveMap_of_zigzag _ (RealizedAlgebroid.lift h)
    (.trans (.of_hom (RealizedAlgebroid.liftToJoin h)) (.of_inv (RealizedAlgebroid.toJoin h)))
    (.of_hom (RealizedAlgebroid.liftTransport h))

end FurtherProofs.MultifusionClassification
