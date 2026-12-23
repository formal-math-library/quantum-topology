/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalProduct
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Triangulated.TriangleShift
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Maps to the values of a triangulated functor

Let `F` be a triangulated functor and `ε b : A ⟶ F (O b)` a family of maps. The sums of the
composites `ε b ≫ F (m b)` give a map from the direct sum of the groups `O b ⟶ M` to `A ⟶ F M`. The
objects `M` for which this map is bijective on all shifts are closed under extensions.

## Main definitions

* `CategoryTheory.Pretriangulated.sumMap`: the sums of composites.

## Main results

* `CategoryTheory.Pretriangulated.bijective_sumMap_shift_of_distTriang`
* `CategoryTheory.Pretriangulated.comp_map_eq_zero_of_sumMap`: maps that detect zero.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ s s'

open CategoryTheory Limits
open scoped DirectSum

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] (F : C ⥤ D) [F.Additive] {ι : Type s} [DecidableEq ι] {O : ι → C} {A : D}
  (ε : ∀ b, A ⟶ F.obj (O b))

/-- The sums of the composites of a family of maps `ε b : A ⟶ F (O b)` with the images of maps
`O b ⟶ M`. -/
def sumMap (M : C) : (⨁ b, (O b ⟶ M)) →ₗ[ℤ] (A ⟶ F.obj M) :=
  DirectSum.toModule ℤ ι _ fun b =>
    (AddMonoidHom.comp (Preadditive.leftComp (F.obj M) (ε b)) F.mapAddHom).toIntLinearMap

/-- The sum with one term. -/
theorem sumMap_lof {M : C} (b : ι) (m : O b ⟶ M) :
    sumMap F ε M (DirectSum.lof ℤ ι (fun b => O b ⟶ M) b m) = ε b ≫ F.map m :=
  DirectSum.toModule_lof _ _ _

/-- Composition of the members of a family with a map. -/
def sumComp {M N : C} (g : M ⟶ N) : (⨁ b, (O b ⟶ M)) →ₗ[ℤ] ⨁ b, (O b ⟶ N) :=
  DirectSum.lmap fun b => (Preadditive.rightComp (O b) g).toIntLinearMap

omit [DecidableEq ι] in
/-- The members of a composite family. -/
theorem sumComp_apply {M N : C} (g : M ⟶ N) (x : ⨁ b, (O b ⟶ M)) (b : ι) :
    sumComp g x b = x b ≫ g :=
  rfl

/-- The sums are natural. -/
theorem sumMap_sumComp {M N : C} (g : M ⟶ N) (x : ⨁ b, (O b ⟶ M)) :
    sumMap F ε N (sumComp g x) = sumMap F ε M x ≫ F.map g := by
  suffices h : sumMap F ε N ∘ₗ sumComp g =
      (Preadditive.rightComp A (F.map g)).toIntLinearMap ∘ₗ sumMap F ε M from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext ℤ fun b => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, sumComp, DirectSum.lmap_lof, sumMap_lof]
  exact (congrArg (ε b ≫ ·) (F.map_comp m g)).trans (Category.assoc _ _ _).symm

/-- Whether the sums give all maps only depends on the object up to isomorphism. -/
theorem bijective_sumMap_of_iso {M N : C} (e : M ≅ N) (h : Function.Bijective (sumMap F ε M)) :
    Function.Bijective (sumMap F ε N) := by
  have h₁ : ∀ {M N : C} (e : M ≅ N) (x : ⨁ b, (O b ⟶ M)), sumComp e.inv (sumComp e.hom x) = x :=
    fun e x => DFinsupp.ext fun b => by
      rw [sumComp_apply, sumComp_apply, Category.assoc, e.hom_inv_id, Category.comp_id]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · refine (Function.LeftInverse.injective (h₁ e.symm)) (h.1 ?_)
    change sumMap F ε M (sumComp e.inv x) = sumMap F ε M (sumComp e.inv y)
    rw [sumMap_sumComp, sumMap_sumComp, hxy]
  · obtain ⟨x, hx⟩ := h.2 (z ≫ F.map e.inv)
    refine ⟨sumComp e.hom x, ?_⟩
    rw [sumMap_sumComp, hx, Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.comp_id]

/-- The sums of composites give all maps to zero objects. -/
theorem bijective_sumMap_of_isZero {M : C} (hM : IsZero M) :
    Function.Bijective (sumMap F ε M) :=
  ⟨fun _ _ _ => DFinsupp.ext fun _ => hM.eq_of_tgt _ _, fun _ =>
    ⟨0, (F.map_isZero hM).eq_of_tgt _ _⟩⟩

variable {F ε} in
/-- **Sums of composites under a fully faithful functor**: if they give all maps to the values of
`F`, they do for the values of `F` followed by the functor. -/
theorem bijective_sumMap_of_fullyFaithful {E : Type u₃} [Category.{v₃} E] [Preadditive E]
    {F' : C ⥤ E} [F'.Additive] (G : D ⥤ E) [G.Additive] [G.Full] [G.Faithful] (c : F ⋙ G ≅ F')
    {A' : E} (i : A' ≅ G.obj A) {M : C} (h : Function.Bijective (sumMap F ε M)) :
    Function.Bijective (sumMap F' (fun b => i.hom ≫ G.map (ε b) ≫ c.hom.app (O b)) M) := by
  have h₁ : ⇑(sumMap F' (fun b => i.hom ≫ G.map (ε b) ≫ c.hom.app (O b)) M) =
      fun x => i.hom ≫ G.map (sumMap F ε M x) ≫ c.hom.app M := by
    funext x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | of b m =>
      rw [← DirectSum.lof_eq_of ℤ, sumMap_lof, sumMap_lof, G.map_comp]
      have := c.hom.naturality m
      simp only [Functor.comp_map] at this
      simp [this]
  rw [h₁]
  have h₂ : Function.Bijective fun f : A ⟶ F.obj M => G.map f :=
    (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.bijective
  have h₃ : Function.Bijective fun f : G.obj A ⟶ G.obj (F.obj M) => i.hom ≫ f ≫ c.hom.app M :=
    (Iso.homCongr i.symm (c.app M)).bijective
  exact h₃.comp (h₂.comp h)

variable {ε} in
/-- **A test for sums of composites**: let maps `g i` out of `M` detect that the composite with
`r : M ⟶ M'` vanishes. Then the maps `F (g i)` do so for `F r`, on sums of composites. -/
theorem comp_map_eq_zero_of_sumMap {M M' : C} (hM : Function.Surjective (sumMap F ε M))
    {r : M ⟶ M'} {κ : Type s'} {N : κ → C} (g : ∀ i, M ⟶ N i)
    (hN : ∀ i, Function.Injective (sumMap F ε (N i)))
    (h : ∀ (b : ι) (x : O b ⟶ M), (∀ i, x ≫ g i = 0) → x ≫ r = 0) {w : A ⟶ F.obj M}
    (hw : ∀ i, w ≫ F.map (g i) = 0) : w ≫ F.map r = 0 := by
  obtain ⟨x, rfl⟩ := hM w
  rw [← sumMap_sumComp, (?_ : sumComp r x = 0), map_zero]
  refine DFinsupp.ext fun b => h b (x b) fun i => ?_
  have := hw i
  rw [← sumMap_sumComp, ← map_zero (sumMap F ε (N i))] at this
  exact congrArg (fun y => y b) (hN i this)

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

omit [DecidableEq ι] in
/-- Families of maps to a distinguished triangle are exact in the middle. -/
theorem exact_sumComp {T : Triangle C} (hT : T ∈ distTriang C) :
    Function.Exact (sumComp (O := O) T.mor₁) (sumComp T.mor₂) :=
  ExtExternal.exact_lmap _ _ fun b x =>
    ⟨fun hx => (Triangle.coyoneda_exact₂ T hT x hx).imp fun _ h => h.symm, by
      rintro ⟨y, rfl⟩
      change (y ≫ T.mor₁) ≫ T.mor₂ = 0
      rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]⟩

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The five lemma for the sums of composites. -/
theorem bijective_sumMap_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : Function.Surjective (sumMap F ε (T.obj₃⟦(-1 : ℤ)⟧)))
    (h₁ : Function.Bijective (sumMap F ε T.obj₁)) (h₃ : Function.Bijective (sumMap F ε T.obj₃))
    (h₄ : Function.Injective (sumMap F ε (T.obj₁⟦(1 : ℤ)⟧))) :
    Function.Bijective (sumMap F ε T.obj₂) := by
  have hF : ∀ {T : Triangle C}, T ∈ distTriang C → Function.Exact
      (Preadditive.rightComp A (F.map T.mor₁)).toIntLinearMap
      (Preadditive.rightComp A (F.map T.mor₂)).toIntLinearMap := fun {T} hT x =>
    ⟨fun hx => (Triangle.coyoneda_exact₂ _ (F.map_distinguished T hT) x hx).imp fun _ h => h.symm,
      by
        rintro ⟨y, rfl⟩
        change (y ≫ F.map T.mor₁) ≫ F.map T.mor₂ = 0
        rw [Category.assoc, ← F.map_comp, comp_distTriang_mor_zero₁₂ _ hT, F.map_zero, comp_zero]⟩
  have hc : ∀ {M N : C} (g : M ⟶ N),
      (Preadditive.rightComp A (F.map g)).toIntLinearMap ∘ₗ sumMap F ε M =
        sumMap F ε N ∘ₗ sumComp g := fun g => LinearMap.ext fun x => (sumMap_sumComp F ε g x).symm
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (sumComp T.invRotate.mor₁) (sumComp T.mor₁) (sumComp T.mor₂) (sumComp T.mor₃) _ _ _ _
    (sumMap F ε (T.obj₃⟦(-1 : ℤ)⟧)) (sumMap F ε T.obj₁) (sumMap F ε T.obj₂) (sumMap F ε T.obj₃)
    (sumMap F ε (T.obj₁⟦(1 : ℤ)⟧)) (hc _) (hc _) (hc _) (hc _)
    (exact_sumComp (inv_rot_of_distTriang _ hT)) (exact_sumComp hT)
    (exact_sumComp (rot_of_distTriang _ hT)) (hF (inv_rot_of_distTriang _ hT)) (hF hT)
    (hF (rot_of_distTriang _ hT)) h₀ h₁ h₃ h₄

/-- **The objects on whose shifts the sums of composites give all maps** are closed under
extensions. -/
theorem bijective_sumMap_shift_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : ∀ n : ℤ, Function.Bijective (sumMap F ε (T.obj₁⟦n⟧)))
    (h₃ : ∀ n : ℤ, Function.Bijective (sumMap F ε (T.obj₃⟦n⟧))) (n : ℤ) :
    Function.Bijective (sumMap F ε (T.obj₂⟦n⟧)) := by
  refine bijective_sumMap_of_distTriang F ε (Triangle.shift_distinguished T hT n) ?_ (h₁ n) (h₃ n)
    ?_
  · exact (bijective_sumMap_of_iso F ε
      ((shiftFunctorAdd' C n (-1) (n - 1) (by omega)).app T.obj₃) (h₃ (n - 1))).2
  · exact (bijective_sumMap_of_iso F ε
      ((shiftFunctorAdd' C n 1 (n + 1) rfl).app T.obj₁) (h₁ (n + 1))).1

end CategoryTheory.Pretriangulated

end
