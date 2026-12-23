/-
String nets on the annulus whose strand across the radius is simple.
-/
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.TensorCat.TubeCategory

/-!
# Nets on the annulus with a simple strand across the radius

Let a family `S` of simple objects split the linear monoidal category `C`.  Every net on the annulus
is then a sum of nets with strands `S j` across the radius, in exactly one way:

* `Published2.bijective_toModule_tubeMk`: the map from the direct sum over `j` of the spaces of
  morphisms `S j ⊗ V ⟶ W ⊗ S j` to the space of nets from `V` to `W` is a bijection.
-/

namespace Published2

open CategoryTheory MonoidalCategory DirectSum TensorCat

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {J : Type*} {S : J → C}

open scoped Classical in
/-- A net with the strand `X` across the radius, written with strands from the family: `f` is cut
along a decomposition `a` of the identity of `X`. -/
private noncomputable def cut (V W : C) {X : C} {n : ℕ} (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)) :
    (X ⊗ V ⟶ W ⊗ X) →ₗ[k] ⨁ j, (S j ⊗ V ⟶ W ⊗ S j) :=
  ∑ m, lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) (a m).1 ∘ₗ
    Linear.rightComp k _ (W ◁ (a m).2.1) ∘ₗ Linear.leftComp k _ ((a m).2.2 ▷ V)

open scoped Classical in
private theorem cut_apply (V W : C) {X : C} {n : ℕ} (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X))
    (f : X ⊗ V ⟶ W ⊗ X) :
    cut k V W a f = ∑ m, lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) (a m).1
      ((a m).2.2 ▷ V ≫ f ≫ W ◁ (a m).2.1) := by
  simp [cut]

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C] (h : IsSplittingFamily k S)

include h

open scoped Classical in
/-- A morphism between two members of a splitting family may be slid across the radius. -/
private theorem lof_slide {V W : C} {i j : J} (φ : S i ⟶ S j) (g : S j ⊗ V ⟶ W ⊗ S i) :
    lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) i (φ ▷ V ≫ g) =
      lof k J (fun j => (S j ⊗ V ⟶ W ⊗ S j)) j (g ≫ W ◁ φ) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨a, rfl⟩ := h.exists_smul_id_eq i φ
    congr 1
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  · obtain rfl := h.eq_zero_of_ne hij φ
    simp

/-- The result of cutting does not change when a morphism is slid across the radius. -/
private theorem cut_slide {V W X Y : C} {n n' : ℕ}
    {a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)} (ha : ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X)
    {b : Fin n' → Σ j, (Y ⟶ S j) × (S j ⟶ Y)} (hb : ∑ m, (b m).2.1 ≫ (b m).2.2 = 𝟙 Y)
    (φ : X ⟶ Y) (g : Y ⊗ V ⟶ W ⊗ X) :
    cut k V W a (φ ▷ V ≫ g) = cut k V W b (g ≫ W ◁ φ) := by
  classical
  rw [cut_apply, cut_apply]
  have h₁ (m) : (a m).2.2 ▷ V ≫ (φ ▷ V ≫ g) ≫ W ◁ (a m).2.1 =
      ∑ l, ((a m).2.2 ≫ φ ≫ (b l).2.1) ▷ V ≫ (b l).2.2 ▷ V ≫ g ≫ W ◁ (a m).2.1 := by
    calc _ = ((a m).2.2 ≫ φ ≫ 𝟙 Y) ▷ V ≫ g ≫ W ◁ (a m).2.1 := by simp
      _ = _ := by
        rw [← hb]
        simp [Preadditive.comp_sum, Preadditive.sum_comp, sum_whiskerRight]
  have h₂ (l) : (b l).2.2 ▷ V ≫ (g ≫ W ◁ φ) ≫ W ◁ (b l).2.1 =
      ∑ m, ((b l).2.2 ▷ V ≫ g ≫ W ◁ (a m).2.1) ≫ W ◁ ((a m).2.2 ≫ φ ≫ (b l).2.1) := by
    calc _ = (b l).2.2 ▷ V ≫ g ≫ W ◁ (𝟙 X ≫ φ ≫ (b l).2.1) := by simp
      _ = _ := by
        rw [← ha]
        simp [Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum]
  simp_rw [h₁, h₂, map_sum, lof_slide h]
  exact Finset.sum_comm

open scoped Classical in
/-- **Nets on the annulus with simple strands**: if the family `S` splits the category, then every
net on the annulus from `V` to `W` comes from exactly one element of the direct sum over `j` of the
spaces of morphisms `S j ⊗ V ⟶ W ⊗ S j`. -/
theorem bijective_toModule_tubeMk (V W : C) :
    Function.Bijective
      (toModule k J (Tube.Hom k V W) fun j => Tube.mk k (V := V) (W := W) (S j)) := by
  choose n a ha using h.exists_sum_comp_eq_id
  have hker : Tube.slide k V W ≤ (toModule k C _ fun X => cut k V W (a X)).ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨X, Y, φ, g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, toModule_lof,
      cut_slide h (ha X) (ha Y), sub_self]
  obtain ⟨R, hR⟩ : ∃ R : Tube.Hom k V W →ₗ[k] ⨁ j, (S j ⊗ V ⟶ W ⊗ S j),
      ∀ X f, R (Tube.mk k X f) = cut k V W (a X) f :=
    ⟨(Tube.slide k V W).liftQ _ hker, fun X f => by
      rw [Tube.mk, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, toModule_lof]⟩
  refine ⟨Function.LeftInverse.injective (g := R) fun x => ?_,
    Function.RightInverse.surjective (g := R) fun y => ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of j f =>
      rw [← lof_eq_of k, toModule_lof, hR, cut_apply]
      simp_rw [lof_slide h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← map_sum,
        ← Preadditive.comp_sum, ← whiskerLeft_sum]
      rw [ha, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction y using Tube.Hom.induction_on with
    | zero => simp
    | mk X f =>
      rw [hR, cut_apply, map_sum]
      simp_rw [toModule_lof, Tube.mk_slide, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← map_sum, ← Preadditive.comp_sum, ← whiskerLeft_sum]
      rw [ha, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Published2
