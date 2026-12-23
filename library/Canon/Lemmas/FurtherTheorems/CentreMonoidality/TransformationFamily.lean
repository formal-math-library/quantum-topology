/-
Families of tensors of components of bimodule transformations.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.TensorSlices
import Canon.TensorCat.FinBimodEnd

/-!
# Slices of families of components

For bimodule functors `F`, `F'` out of `M` and `G`, `G'` out of `N` we consider families of elements
of `Hom(F m, F' m) ⊗ Hom(G n, G' n)` that satisfy the equations of a tensor product of bimodule
transformations.

* `FurtherTheorems.CentreMonoidality.IsTransformationFamily`: the equations;
* `FurtherTheorems.CentreMonoidality.IsTransformationFamily.exists_sliceLeft`, `.exists_sliceRight`: a
  functional on one factor turns such a family into a bimodule transformation.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory TensorCat TensorProduct Module

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] {A₁ A₂ B₁ B₂ : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}

/-- The action of `a` on morphisms out of `F m`, preceded by the lineator of `F`. -/
def lineateLeft (F : M ⟶ M') (a : A₁.carrier) (m : M.carrier) (x : M'.carrier) :
    (F.toFunctor.obj m ⟶ x) →ₗ[k] (F.toFunctor.obj (a ⊙ₗ m) ⟶ a ⊙ₗ x) :=
  Linear.leftComp k _ (δₗ F.toFunctor a m) ∘ₗ
    (MonoidalLeftAction.actionLeft M'.carrier a).mapLinearMap k

/-- The action of `b` on morphisms out of `F m`, preceded by the lineator of `F`. -/
def lineateRight (F : M ⟶ M') (m : M.carrier) (b : B₁.carrier) (x : M'.carrier) :
    (F.toFunctor.obj m ⟶ x) →ₗ[k] (F.toFunctor.obj (m ⊙ᵣ b) ⟶ x ⊙ᵣ b) :=
  Linear.leftComp k _ (δᵣ F.toFunctor m b) ∘ₗ
    (MonoidalRightAction.actionRight M'.carrier b).mapLinearMap k

@[simp]
theorem lineateLeft_apply (F : M ⟶ M') (a : A₁.carrier) (m : M.carrier) (x : M'.carrier)
    (f : F.toFunctor.obj m ⟶ x) : lineateLeft F a m x f = δₗ F.toFunctor a m ≫ (a ⊴ₗ f) :=
  rfl

@[simp]
theorem lineateRight_apply (F : M ⟶ M') (m : M.carrier) (b : B₁.carrier) (x : M'.carrier)
    (f : F.toFunctor.obj m ⟶ x) : lineateRight F m b x f = δᵣ F.toFunctor m b ≫ (f ⊵ᵣ b) :=
  rfl

/-- A family of tensors of morphisms `F m ⟶ F' m` and `G n ⟶ G' n` satisfies the equations of a
tensor product of bimodule transformations: it is natural and commutes with the lineators. -/
structure IsTransformationFamily (F F' : M ⟶ M') (G G' : N ⟶ N')
    (t : ∀ m n, (F.toFunctor.obj m ⟶ F'.toFunctor.obj m) ⊗[k]
      (G.toFunctor.obj n ⟶ G'.toFunctor.obj n)) : Prop where
  /-- The family is natural. -/
  natural {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    TensorProduct.map (Linear.leftComp k _ (F.toFunctor.map f))
        (Linear.leftComp k _ (G.toFunctor.map g)) (t m' n') =
      TensorProduct.map (Linear.rightComp k _ (F'.toFunctor.map f))
        (Linear.rightComp k _ (G'.toFunctor.map g)) (t m n)
  /-- The family commutes with the lineators of the left actions. -/
  left (a₁ : A₁.carrier) (a₂ : A₂.carrier) (m : M.carrier) (n : N.carrier) :
    TensorProduct.map (lineateLeft F a₁ m _) (lineateLeft G a₂ n _) (t m n) =
      TensorProduct.map (Linear.rightComp k _ (δₗ F'.toFunctor a₁ m))
        (Linear.rightComp k _ (δₗ G'.toFunctor a₂ n)) (t (a₁ ⊙ₗ m) (a₂ ⊙ₗ n))
  /-- The family commutes with the lineators of the right actions. -/
  right (m : M.carrier) (n : N.carrier) (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    TensorProduct.map (lineateRight F m b₁ _) (lineateRight G n b₂ _) (t m n) =
      TensorProduct.map (Linear.rightComp k _ (δᵣ F'.toFunctor m b₁))
        (Linear.rightComp k _ (δᵣ G'.toFunctor n b₂)) (t (m ⊙ᵣ b₁) (n ⊙ᵣ b₂))

namespace IsTransformationFamily

variable {F F' : M ⟶ M'} {G G' : N ⟶ N'}
  {t : ∀ m n, (F.toFunctor.obj m ⟶ F'.toFunctor.obj m) ⊗[k]
    (G.toFunctor.obj n ⟶ G'.toFunctor.obj n)}

/-- The conditions are symmetric in the two factors. -/
theorem comm (ht : IsTransformationFamily F F' G G' t) :
    IsTransformationFamily G G' F F' fun n m => TensorProduct.comm k _ _ (t m n) where
  natural f g := by rw [TensorProduct.map_comm, TensorProduct.map_comm, ht.natural]
  left a₁ a₂ m n := by rw [TensorProduct.map_comm, TensorProduct.map_comm, ht.left]
  right m n b₁ b₂ := by rw [TensorProduct.map_comm, TensorProduct.map_comm, ht.right]

/-- A slice of the family at an isomorphic object. -/
theorem sliceLeft_of_iso (ht : IsTransformationFamily F F' G G' t) (m : M.carrier)
    {n n' : N.carrier} (i : n ≅ n') (f : Dual k (G.toFunctor.obj n' ⟶ G'.toFunctor.obj n')) :
    sliceLeft ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
      Linear.rightComp k _ (G'.toFunctor.map i.hom)) (t m n) = sliceLeft f (t m n') := by
  have h := congrArg (sliceLeft (f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)))
    (ht.natural (𝟙 m) i.hom)
  rw [sliceLeft_map, sliceLeft_map] at h
  have h₁ : (f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
      Linear.leftComp k _ (G.toFunctor.map i.hom) = f := by
    ext g
    simp [← Functor.map_comp_assoc]
  rw [h₁] at h
  simpa using h.symm

/-- A functional on the second factor gives a bimodule transformation of the first functors. -/
theorem exists_sliceLeft (ht : IsTransformationFamily F F' G G' t) (n : N.carrier)
    (f : Dual k (G.toFunctor.obj n ⟶ G'.toFunctor.obj n)) :
    ∃ α : F ⟶ F', ∀ m, α.1.app m = sliceLeft f (t m n) := by
  refine ⟨⟨{ app := fun m => sliceLeft f (t m n), naturality := fun m m' g => ?_ }, ?_, ?_⟩,
    fun _ => rfl⟩
  · have h := congrArg (sliceLeft f) (ht.natural g (𝟙 n))
    rw [sliceLeft_map, sliceLeft_map] at h
    have h₁ : f ∘ₗ Linear.leftComp k _ (G.toFunctor.map (𝟙 n)) = f := by ext g; simp
    have h₂ : f ∘ₗ Linear.rightComp k _ (G'.toFunctor.map (𝟙 n)) = f := by ext g; simp
    rw [h₁, h₂] at h
    exact h
  · intro a m
    change δₗ F.toFunctor a m ≫ (a ⊴ₗ sliceLeft f (t m n)) =
      sliceLeft f (t (a ⊙ₗ m) n) ≫ δₗ F'.toFunctor a m
    let i := MonoidalLeftAction.actionUnitIso (C := A₂.carrier) n
    let i' := MonoidalLeftAction.actionUnitIso (C := A₂.carrier) (G'.toFunctor.obj n)
    have h := congrArg (sliceLeft ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
      Linear.rightComp k _ i'.hom)) (ht.left a (𝟙_ _) m n)
    rw [sliceLeft_map, sliceLeft_map] at h
    have h₁ : ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
        Linear.rightComp k _ i'.hom) ∘ₗ lineateLeft G (𝟙_ _) n _ = f := by
      ext g
      simp [i, i', ← Functor.map_comp_assoc]
    have h₂ : ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
        Linear.rightComp k _ i'.hom) ∘ₗ Linear.rightComp k _ (δₗ G'.toFunctor (𝟙_ _) n) =
          (f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
            Linear.rightComp k _ (G'.toFunctor.map i.hom) := by
      ext g
      simp [i, i']
    rw [h₁, h₂, ht.sliceLeft_of_iso] at h
    exact h
  · intro m b
    change δᵣ F.toFunctor m b ≫ (sliceLeft f (t m n) ⊵ᵣ b) =
      sliceLeft f (t (m ⊙ᵣ b) n) ≫ δᵣ F'.toFunctor m b
    let i := MonoidalRightAction.actionUnitIso (C := B₂.carrier) n
    let i' := MonoidalRightAction.actionUnitIso (C := B₂.carrier) (G'.toFunctor.obj n)
    have h := congrArg (sliceLeft ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
      Linear.rightComp k _ i'.hom)) (ht.right m n b (𝟙_ _))
    rw [sliceLeft_map, sliceLeft_map] at h
    have h₁ : ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
        Linear.rightComp k _ i'.hom) ∘ₗ lineateRight G n (𝟙_ _) _ = f := by
      ext g
      simp [i, i', ← Functor.map_comp_assoc]
    have h₂ : ((f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
        Linear.rightComp k _ i'.hom) ∘ₗ Linear.rightComp k _ (δᵣ G'.toFunctor n (𝟙_ _)) =
          (f ∘ₗ Linear.leftComp k _ (G.toFunctor.map i.inv)) ∘ₗ
            Linear.rightComp k _ (G'.toFunctor.map i.hom) := by
      ext g
      simp [i, i']
    rw [h₁, h₂, ht.sliceLeft_of_iso] at h
    exact h

/-- A functional on the first factor gives a bimodule transformation of the second functors. -/
theorem exists_sliceRight (ht : IsTransformationFamily F F' G G' t) (m : M.carrier)
    (f : Dual k (F.toFunctor.obj m ⟶ F'.toFunctor.obj m)) :
    ∃ β : G ⟶ G', ∀ n, β.1.app n = sliceRight f (t m n) := by
  obtain ⟨β, hβ⟩ := ht.comm.exists_sliceLeft m f
  refine ⟨β, fun n => (hβ n).trans ?_⟩
  generalize t m n = s
  induction s with
  | zero => simp
  | tmul x y => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']

end IsTransformationFamily

end FurtherTheorems.CentreMonoidality
