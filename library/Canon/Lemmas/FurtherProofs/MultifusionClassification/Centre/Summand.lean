import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Sums and summands of central endomorphisms

Endomorphisms of the units that together are summands of a finite sum of central endomorphisms
are central: their half-braidings are cut out of the given ones.  So the central endomorphisms of
a linear Gray category have finite biproducts and split idempotents as soon as the endomorphisms of
the units have them.

## Main results

* `CentralEnd.ofSummands`: a sum of summands of central endomorphisms.
* `CentralEnd.hasFiniteBiproducts`, `CentralEnd.isIdempotentComplete`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}

open ShortProofs.HigherFusion.WittBimodule

variable (D) in
/-- The right action commutes with 2-morphisms between endomorphisms of the unit. -/
theorem legsComm_swapRight {z z' : D.EndUnit i} (θ : z ⟶ z') {x y : D.hom i j} (f : x ⟶ y) :
    LegsComm (D.swapRight z f) (D.swapRight z' f) ((D.actRight x).map θ)
      ((D.actRight y).map θ) := by
  have h := congrArg cell (D.interchange_natural_left θ f)
  simp at h
  apply eq_of_cell
  simp
  exact h

namespace CentralEnd

section Cover

variable {A : Type*} [Fintype A] (z : A → D.CentralEnd) {y : ∀ i, D.EndUnit i}
  (p : ∀ a i, (z a).app i ⟶ y i) (s : ∀ a i, y i ⟶ (z a).app i)
  (hs : ∀ i, ∑ a, s a i ≫ p a i = 𝟙 (y i))

include hs in
/-- 2-morphisms out of the image of a covered endomorphism. -/
theorem hom_ext_of_cover {C : Type*} [Category C] [Preadditive C] (F : D.EndUnit i ⥤ C) [F.Additive]
    {c : C} {f g : F.obj (y i) ⟶ c} (h : ∀ a, F.map (p a i) ≫ f = F.map (p a i) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← hs i, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_comp, Category.assoc, h, Category.assoc]

/-- A family of endomorphisms that is covered by central ones, with half-braidings that are
compatible with theirs. -/
def ofCover (h : ∀ {i j} (x : D.hom i j), (D.actRight x).obj (y i) ≅ (D.actLeft x).obj (y j))
    (hp : ∀ a {i j} (x : D.hom i j), (D.actRight x).map (p a i) ≫ (h x).hom =
      ((z a).halfBraiding x).hom ≫ (D.actLeft x).map (p a j)) : D.CentralEnd where
  app := y
  halfBraiding := h
  natural {i j x x'} f := by
    have : (postcomp x f).Additive := ⟨LocallyLinear.add_whiskerRight (k := k) _ _ _⟩
    refine hom_ext_of_cover z p s hs (D.actRight x ⋙ postcomp x f) fun a => ?_
    change (D.actRight x).map (p a i) ▷ f ≫ _ = (D.actRight x).map (p a i) ▷ f ≫ _
    have h₁ : _ ≫ _ = _ ≫ _ := legsComm_swapRight D (p a i) f
    have h₂ : _ ≫ _ = _ ≫ _ := legsComm_swapLeft D (p a j) f
    rw [← comp_whiskerRight_assoc, hp, reassoc_of% h₁, ← whiskerLeft_comp, hp,
      comp_whiskerRight_assoc, h₂, whiskerLeft_comp, ← reassoc_of% (z a).natural f]
  tensor {i j l} x x' := by
    refine hom_ext_of_cover z p s hs (D.actRight (D.tensor x x')) fun a => ?_
    rw [hp]
    have h₁ := congrArg (fun θ => cell (((D.right x').map x x).map θ)) (hp a x)
    have h₂ := congrArg (fun θ => cell (((D.left x).map x' x').map θ)) (hp a x')
    simp at h₁ h₂
    apply eq_of_cell
    simp [cell_halfBraiding_tensor]
    rw [vcomp_assoc, ← h₂, ← vcomp_assoc, leftCell_rightCell, ← h₁, vcomp_assoc]
    all_goals simp [leftArr_rightArr]

variable (e : ∀ a b, z a ⟶ z b) (he : ∀ a b i, (e a b).app i = p a i ≫ s b i)

/-- The half-braiding of a sum of summands. -/
def sumHom (x : D.hom i j) : (D.actRight x).obj (y i) ⟶ (D.actLeft x).obj (y j) :=
  ∑ a, (D.actRight x).map (s a i) ≫ ((z a).halfBraiding x).hom ≫ (D.actLeft x).map (p a j)

include hs he

/-- The half-braiding of a sum of summands extends those of the parts. -/
theorem map_comp_sumHom (a : A) (x : D.hom i j) :
    (D.actRight x).map (p a i) ≫ sumHom z p s x =
      ((z a).halfBraiding x).hom ≫ (D.actLeft x).map (p a j) := by
  rw [sumHom, Preadditive.comp_sum]
  have h b : (D.actRight x).map (p a i) ≫ (D.actRight x).map (s b i) ≫
      ((z b).halfBraiding x).hom ≫ (D.actLeft x).map (p b j) =
        ((z a).halfBraiding x).hom ≫ (D.actLeft x).map (p a j ≫ s b j ≫ p b j) := by
    rw [← Functor.map_comp_assoc, ← he, reassoc_of% (e a b).comm, he, ← Functor.map_comp,
      Category.assoc]
  rw [Finset.sum_congr rfl fun b _ => h b, ← Preadditive.comp_sum, ← Functor.map_sum,
    ← Preadditive.comp_sum, hs, Category.comp_id]

/-- The half-braiding of a sum of summands restricts to those of the parts. -/
theorem sumHom_comp_map (a : A) (x : D.hom i j) :
    sumHom z p s x ≫ (D.actLeft x).map (s a j) =
      (D.actRight x).map (s a i) ≫ ((z a).halfBraiding x).hom := by
  rw [sumHom, Preadditive.sum_comp]
  have h b : ((D.actRight x).map (s b i) ≫ ((z b).halfBraiding x).hom ≫
      (D.actLeft x).map (p b j)) ≫ (D.actLeft x).map (s a j) =
        (D.actRight x).map ((s b i ≫ p b i) ≫ s a i) ≫ ((z a).halfBraiding x).hom := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← he, ← (e b a).comm, he,
      ← Functor.map_comp_assoc, Category.assoc]
  rw [Finset.sum_congr rfl fun b _ => h b, ← Preadditive.sum_comp, ← Functor.map_sum,
    ← Preadditive.sum_comp, hs, Category.id_comp]

/-- The half-braiding of a sum of summands, as an isomorphism. -/
def sumIso (x : D.hom i j) : (D.actRight x).obj (y i) ≅ (D.actLeft x).obj (y j) where
  hom := sumHom z p s x
  inv := ∑ a, (D.actLeft x).map (s a j) ≫ ((z a).halfBraiding x).inv ≫ (D.actRight x).map (p a i)
  hom_inv_id := by
    have h a : sumHom z p s x ≫ (D.actLeft x).map (s a j) ≫ ((z a).halfBraiding x).inv ≫
        (D.actRight x).map (p a i) = (D.actRight x).map (s a i ≫ p a i) := by
      rw [reassoc_of% sumHom_comp_map z p s hs e he, Iso.hom_inv_id_assoc, Functor.map_comp]
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun a _ => h a, ← Functor.map_sum, hs,
      (D.actRight x).map_id]
  inv_hom_id := by
    have h a : ((D.actLeft x).map (s a j) ≫ ((z a).halfBraiding x).inv ≫
        (D.actRight x).map (p a i)) ≫ sumHom z p s x = (D.actLeft x).map (s a j ≫ p a j) := by
      rw [Category.assoc, Category.assoc, map_comp_sumHom z p s hs e he, Iso.inv_hom_id_assoc,
        Functor.map_comp]
    rw [Preadditive.sum_comp, Finset.sum_congr rfl fun a _ => h a, ← Functor.map_sum, hs,
      (D.actLeft x).map_id]

/-- A sum of summands of central endomorphisms is central. -/
def ofSummands : D.CentralEnd :=
  ofCover z p s hs (sumIso z p s hs e he) fun a _ _ x => map_comp_sumHom z p s hs e he a x

/-- The map into a sum of summands. -/
def toSummands (a : A) : z a ⟶ ofSummands z p s hs e he where
  app := p a
  comm := map_comp_sumHom z p s hs e he a

/-- The map out of a sum of summands. -/
def fromSummands (a : A) : ofSummands z p s hs e he ⟶ z a where
  app := s a
  comm x := (sumHom_comp_map z p s hs e he a x).symm

end Cover

/-- The components of a sum of morphisms. -/
theorem app_sum {A : Type*} (t : Finset A) {z z' : D.CentralEnd} (f : A → (z ⟶ z')) (i : ι) :
    (∑ a ∈ t, f a).app i = ∑ a ∈ t, (f a).app i :=
  (LinearGrayCat.CentralEnd.eval i).map_sum f t

open Limits

/-- The central endomorphisms have finite biproducts if the endomorphisms of the units do. -/
theorem hasFiniteBiproducts (h : ∀ i, HasFiniteBiproducts (D.EndUnit i)) :
    HasFiniteBiproducts D.CentralEnd where
  out n :=
    { has_biproduct := fun z => by
        classical
        let y i : D.EndUnit i := ⨁ fun a => (z a).app i
        let p a i : (z a).app i ⟶ y i := biproduct.ι (fun a => (z a).app i) a
        let s a i : y i ⟶ (z a).app i := biproduct.π (fun a => (z a).app i) a
        let e a b : z a ⟶ z b := if h : a = b then eqToHom (congrArg z h) else 0
        have he a b i : (e a b).app i = p a i ≫ s b i := by
          by_cases h : a = b
          · subst h
            simp only [e, dif_pos]
            exact (biproduct.ι_π_self (fun a => (z a).app i) a).symm
          · simp only [e, dif_neg h]
            exact (biproduct.ι_π_ne (fun a => (z a).app i) h).symm
        have hs i : ∑ a, s a i ≫ p a i = 𝟙 (y i) := biproduct.total
        exact hasBiproduct_of_total
          { pt := ofSummands z p s hs e he
            ι := toSummands z p s hs e he
            π := fromSummands z p s hs e he
            ι_π := fun a b => (hom_ext fun i => (he a b i).symm :
              toSummands z p s hs e he a ≫ fromSummands z p s hs e he b = e a b).trans (by
                simp only [e]; congr) }
          (hom_ext fun i => (app_sum _ _ i).trans (hs i)) }

/-- Idempotents of central endomorphisms split if those of endomorphisms of the units do. -/
theorem isIdempotentComplete (h : ∀ i, IsIdempotentComplete (D.EndUnit i)) :
    IsIdempotentComplete D.CentralEnd where
  idempotents_split z q hq := by
    have hq' i : q.app i ≫ q.app i = q.app i :=
      congrArg (fun f : z ⟶ z => f.app i) hq
    choose y s p h₁ h₂ using fun i => (h i).idempotents_split _ (q.app i) (hq' i)
    let e : Unit → Unit → (z ⟶ z) := fun _ _ => q
    have hs i : ∑ a : Unit, s i ≫ p i = 𝟙 (y i) := by simp [h₁]
    have he (a b : Unit) i : (e a b).app i = p i ≫ s i := (h₂ i).symm
    exact ⟨ofSummands (fun _ => z) (fun _ => p) (fun _ => s) hs e he,
      fromSummands (fun _ => z) (fun _ => p) (fun _ => s) hs e he (),
      toSummands (fun _ => z) (fun _ => p) (fun _ => s) hs e he (), hom_ext h₁, hom_ext h₂⟩

end CentralEnd

end FurtherProofs.MultifusionClassification
