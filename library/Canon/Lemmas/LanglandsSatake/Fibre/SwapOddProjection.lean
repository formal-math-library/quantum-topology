/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamilyDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.LanglandsSatake.Fibre.ParityDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.SwapSigns
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback

/-!
# The projection to the odd degrees of the products of Satake modules

A member of an object of the Satake category has an endomorphism that fixes its classes of odd
degree and kills those of even degree.  On a product of two modules with such endomorphisms the
same holds of the products of classes.  The parity of the degree of a class and that of its
dimension shift determine one another on each component, and the Gysin map of a fundamental
family keeps the latter, so the direct image of the product has such an endomorphism as well.

## Main results

* `LanglandsSatake.exists_odd_endomorphism_satake`: on a member.
* `LanglandsSatake.exists_odd_endomorphism_kunneth`: on the direct image of a product.
* `LanglandsSatake.exists_odd_endomorphism_satake_kunneth`: on that of two members.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Abstract

universe w v u'

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] {O M : C} {n : ℕ}
  {x : Ext.{w} O M n}

/-- A class on one part of an orthogonal decomposition sees only its term of a sum over it. -/
theorem comp_mk₀_sum_comp {ι : Type*} [DecidableEq ι] {s : Finset ι} {P g : ι → (M ⟶ M)}
    (hs : ∑ m ∈ s, P m = 𝟙 M) {d : ι} (hd : P d ≫ P d = P d) (hP : ∀ m ≠ d, P d ≫ P m = 0)
    (hx : x.comp (Ext.mk₀ (P d)) (add_zero n) = x) :
    x.comp (Ext.mk₀ (∑ m ∈ s, P m ≫ g m)) (add_zero n) =
      x.comp (Ext.mk₀ (g d)) (add_zero n) := by
  have hf : P d ≫ ∑ m ∈ s, P m ≫ g m = P d ≫ g d := by
    have h : P d = if d ∈ s then P d else 0 := by
      conv_lhs => rw [← Category.comp_id (P d), ← hs, Preadditive.comp_sum,
        Finset.sum_congr rfl fun m _ => show P d ≫ P m = if m = d then P d else 0 by
          split_ifs with hm
          · rw [hm, hd]
          · exact hP m hm,
        Finset.sum_ite_eq']
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun m _ => show P d ≫ P m ≫ g m =
      if m = d then P d ≫ g d else 0 by
        split_ifs with hm
        · rw [hm, ← Category.assoc, hd]
        · rw [← Category.assoc, hP m hm, zero_comp], Finset.sum_ite_eq']
    split_ifs with hds
    · rfl
    · rw [h, if_neg hds, zero_comp]
  conv_lhs => rw [← hx, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hf,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hx]

/-- Subtracting from the identity exchanges fixing and killing. -/
theorem comp_mk₀_id_sub {g : M ⟶ M} {P : Prop} [Decidable P]
    (h : x.comp (Ext.mk₀ g) (add_zero n) = if P then x else 0) :
    x.comp (Ext.mk₀ (𝟙 M - g)) (add_zero n) = if P then 0 else x := by
  rw [sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, Ext.mk₀_neg, Ext.comp_neg, h]
  split_ifs <;> simp

/-- A class fixed by a commuting projection of a class with a parity has that parity. -/
theorem comp_mk₀_comp_mk₀_of_comm {P g : M ⟶ M} {Q : Prop} [Decidable Q] (hc : P ≫ g = g ≫ P)
    (h : x.comp (Ext.mk₀ g) (add_zero n) = if Q then x else 0) :
    (x.comp (Ext.mk₀ P) (add_zero n)).comp (Ext.mk₀ g) (add_zero n) =
      if Q then x.comp (Ext.mk₀ P) (add_zero n) else 0 := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hc, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, h]
  split_ifs <;> simp

/-- A class is the sum of its parts in a decomposition of the identity. -/
theorem eq_sum_comp_mk₀ {ι : Type*} {s : Finset ι} {P : ι → (M ⟶ M)}
    (hs : ∑ m ∈ s, P m = 𝟙 M) : x = ∑ m ∈ s, x.comp (Ext.mk₀ (P m)) (add_zero n) := by
  conv_lhs => rw [← Ext.comp_mk₀_id x, ← hs]
  exact map_sum ((Ext.bilinearComp _ M M n 0 n (add_zero n) x).comp
    (Ext.addEquiv₀ (X := M) (Y := M)).symm.toAddMonoidHom) _ s

universe w₂ v₂ u₂

/-- The image of a family that a map fixes or kills is fixed or killed by the image of the map. -/
theorem gradedPost_gradedComp_gradedMap_eq_ite {D : Type u₂} [Category.{v₂} D] [Abelian D]
    [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {A : D} (γ : ∀ c, Ext.{w₂} A (F.obj O) c)
    {w : ∀ n, Ext.{w} O M n} {f : M ⟶ M} {Q : Prop} [Decidable Q]
    (h : gradedPost w f = if Q then w else 0) :
    gradedPost (gradedComp γ (gradedMap F w)) (F.map f) =
      if Q then gradedComp γ (gradedMap F w) else 0 := by
  rw [← gradedComp_gradedPost, ← gradedMap_gradedPost, h]
  split_ifs
  · rfl
  · funext n
    simp [gradedComp_eq, compIn, gradedMap, Ext.mapExactFunctor_zero]

/-- A sum of classes that a map fixes or kills is fixed or killed. -/
theorem comp_mk₀_eq_ite_of_eq_sum {ι : Type*} {s : Finset ι} {y : ι → Ext.{w} O M n}
    {π : M ⟶ M} {Q : Prop} [Decidable Q] (hx : x = ∑ m ∈ s, y m)
    (h : ∀ m ∈ s, (y m).comp (Ext.mk₀ π) (add_zero n) = if Q then y m else 0) :
    x.comp (Ext.mk₀ π) (add_zero n) = if Q then x else 0 := by
  rw [hx, finset_sum_comp, Finset.sum_congr rfl h]
  split_ifs <;> simp

/-- A map fixes or kills a family when it does so in each degree. -/
theorem gradedPost_eq_ite_iff {w : ∀ n, Ext.{w} O M n} {f : M ⟶ M} {Q : Prop} [Decidable Q] :
    gradedPost w f = (if Q then w else 0) ↔
      ∀ n, (w n).comp (Ext.mk₀ f) (add_zero n) = if Q then w n else 0 := by
  rw [funext_iff]
  exact forall_congr' fun n => by rw [ite_apply]; rfl

/-- A map preceded by another fixes or kills what it fixes or kills. -/
theorem gradedPre_comp_mk₀_eq_ite {O' : C} (v : O' ⟶ O) {w : ∀ n, Ext.{w} O M n} {f : M ⟶ M}
    {Q : Prop} [Decidable Q] (h : (w n).comp (Ext.mk₀ f) (add_zero n) = if Q then w n else 0) :
    (gradedPre v w n).comp (Ext.mk₀ f) (add_zero n) = if Q then gradedPre v w n else 0 := by
  simp only [gradedPre, Ext.comp_assoc_of_third_deg_zero, h]
  split_ifs <;> simp

/-- What fixes and kills the images of pure tensors by parity does so to all classes. -/
theorem comp_mk₀_eq_ite_of_tmul {k : Type*} [Field k] [Linear k C] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (e : V₁ ⊗[k] V₂ ≃ₗ[k] ∀ n, Ext.{w} O M n) {π : M ⟶ M} {Q : ℕ → Prop} [DecidablePred Q]
    (h : ∀ a b p, (e (a ⊗ₜ b) p).comp (Ext.mk₀ π) (add_zero p) =
      if Q p then e (a ⊗ₜ b) p else 0) (p : ℕ) (z : Ext.{w} O M p) :
    z.comp (Ext.mk₀ π) (add_zero p) = if Q p then z else 0 := by
  suffices H : ∀ t p, (e t p).comp (Ext.mk₀ π) (add_zero p) = if Q p then e t p else 0 by
    simpa using H (e.symm (Pi.single p z)) p
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    intro p
    rw [map_add, Pi.add_apply, Ext.add_comp, ha, hb]
    split_ifs <;> simp
  | tmul a b => exact h a b

end Abstract

section Twist

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- The part of dimension `n - e` is that of dimension `d` when `d + e = n`. -/
theorem degreeLocus_eq_dimensionLocus {e : ℤ} {n d : ℕ} (h : (d : ℤ) + e = n) :
    degreeLocus X e n = dimensionLocus X d := by
  ext x
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
  change x ∈ degreeLocus X e n ↔ x ∈ dimensionLocus X d
  rw [mem_degreeLocus_iff hm]
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain rfl : m = d := by omega
    exact hm
  · rwa [dimensionLocus_unique hm h']

variable [CompactSpace X.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **An endomorphism twisted by the dimension.** On the classes of degree `n` that live on the
part of dimension `n - e` it exchanges the parity of `n` and that of `e`. -/
theorem exists_twisted_endomorphism (g : M ⟶ M) :
    ∃ f : M ⟶ M, ∀ (e : ℤ) (n : ℕ) (O : SheafOfModules.{u} (differentialOperatorSheaf X))
      (x : Ext O M n), x.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
        (isClosed_degreeLocus e n)).app M)) (add_zero n) = x →
      (x.comp (Ext.mk₀ g) (add_zero n) = (if Odd n then x else 0) →
        x.comp (Ext.mk₀ f) (add_zero n) = if Odd e then x else 0) ∧
      (x.comp (Ext.mk₀ g) (add_zero n) = (if Odd e then x else 0) →
        x.comp (Ext.mk₀ f) (add_zero n) = if Odd n then x else 0) := by
  classical
  obtain ⟨s, hs⟩ := exists_sum_clopenProjection_dimensionLocus M
  let P : ℕ → (M ⟶ M) := fun m =>
    (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)).app M
  let g' : ℕ → (M ⟶ M) := fun m => if Odd m then 𝟙 M - g else g
  refine ⟨∑ m ∈ s, P m ≫ g' m, fun e n O x hx => ?_⟩
  by_cases h : 0 ≤ (n : ℤ) - e
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h
    have hde : (d : ℤ) + e = n := by omega
    have hP : x.comp (Ext.mk₀ (P d)) (add_zero n) = x := by
      conv_rhs => rw [← hx, clopenProjection_congr (degreeLocus_eq_dimensionLocus hde)
        (isClosed_degreeLocus e n) (isClosed_dimensionLocus' X d)]
    have key : x.comp (Ext.mk₀ (∑ m ∈ s, P m ≫ g' m)) (add_zero n) =
        x.comp (Ext.mk₀ (g' d)) (add_zero n) := by
      refine comp_mk₀_sum_comp hs ?_ (fun m hm => ?_) hP
      · rw [← NatTrans.comp_app, clopenProjection_comp,
          clopenProjection_congr (inf_idem _) _ (isClosed_dimensionLocus' X d)]
      · have hbot : dimensionLocus X d ⊓ dimensionLocus X m = ⊥ := eq_bot_iff.2 fun y hy =>
          (hm (dimensionLocus_unique hy.2 hy.1)).elim
        rw [← NatTrans.comp_app, clopenProjection_comp,
          clopenProjection_congr hbot _ (by rw [Opens.coe_bot]; exact isClosed_empty),
          clopenProjection_bot]
        rfl
    have hnde : Odd n ↔ (Odd d ↔ ¬ Odd e) := by
      rw [← Int.odd_coe_nat n, ← hde, Int.odd_add, Int.odd_coe_nat, ← Int.not_odd_iff_even]
    rw [key]
    simp only [g']
    by_cases hdd : Odd d
    · rw [if_pos hdd]
      refine ⟨fun h => (comp_mk₀_id_sub h).trans ?_, fun h => (comp_mk₀_id_sub h).trans ?_⟩ <;>
        by_cases he : Odd e <;> simp [hnde, hdd, he]
    · rw [if_neg hdd]
      refine ⟨fun h => h.trans ?_, fun h => h.trans ?_⟩ <;>
        by_cases he : Odd e <;> simp [hnde, hdd, he]
  · have hbot : degreeLocus X e n = ⊥ := eq_bot_iff.2 fun y hy => by
      obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) y
      have := (mem_degreeLocus_iff hm).1 hy
      omega
    have h0 : x = 0 := by
      rw [← hx, clopenProjection_congr hbot _ (by rw [Opens.coe_bot]; exact isClosed_empty),
        clopenProjection_bot]
      exact (congrArg (fun z => x.comp z (add_zero n)) (Ext.mk₀_zero _ _)).trans
        (Ext.comp_zero _ _ _ _ _)
    subst h0
    simp

end Twist

section Gysin

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [CompactSpace X.left] [Smooth Y.hom] [CompactSpace Y.left]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} (γ : ∀ c, Ext A' (F.obj A) c)
  (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X m)).app A)) ∈ degreeClasses (-(m : ℤ)) A' (F.obj A))

include hγ in
/-- **The projection to the odd degrees of a direct image**: one that fixes the classes of odd
degree and kills those of even degree in families of `X` gives one for their Gysin images. -/
theorem exists_odd_endomorphism_gysin (g : M ⟶ M) :
    ∃ π : F.obj M ⟶ F.obj M, ∀ w : ∀ n, Ext A M n,
      (∀ n, (w n).comp (Ext.mk₀ g) (add_zero n) = if Odd n then w n else 0) →
      ∀ p, (gradedComp γ (gradedMap F w) p).comp (Ext.mk₀ π) (add_zero p) =
        if Odd p then gradedComp γ (gradedMap F w) p else 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_twisted_endomorphism g
  obtain ⟨π, hπ⟩ := exists_twisted_endomorphism (F.map f)
  refine ⟨π, fun w hw p => ?_⟩
  let z := gradedComp γ (gradedMap F w)
  have hz : ∀ e : ℤ, gradedPost (degreeProjection e A' (F.obj M) z) (F.map f) =
      if Odd e then degreeProjection e A' (F.obj M) z else 0 := fun e => by
    rw [degreeProjection_gradedComp_gradedMap F γ hγ w e]
    refine gradedPost_gradedComp_gradedMap_eq_ite F γ (gradedPost_eq_ite_iff.2 fun n => ?_)
    exact (hf e n A (degreeProjection e A M w n)
      (congrFun (mem_degreeClasses_iff.1 (degreeProjection_mem w)) n)).1
        (comp_mk₀_comp_mk₀_of_comm
          ((clopenProjection _ (isClosed_degreeLocus e n)).naturality g).symm (hw n))
  obtain ⟨s, hs⟩ := exists_sum_clopenProjection_dimensionLocus (F.obj M)
  refine comp_mk₀_eq_ite_of_eq_sum (s := s)
    (y := fun m => degreeProjection ((p : ℤ) - m) A' (F.obj M) z p)
    ((eq_sum_comp_mk₀ hs).trans (Finset.sum_congr rfl fun m _ => ?_)) fun m _ =>
      (hπ ((p : ℤ) - m) p A' _
        (congrFun (mem_degreeClasses_iff.1 (degreeProjection_mem z)) p)).2
        (gradedPost_eq_ite_iff.1 (hz _) p)
  rw [degreeProjection_apply, clopenProjection_congr
    (degreeLocus_eq_dimensionLocus (show (m : ℤ) + (p - m) = p by omega))
    (isClosed_degreeLocus _ p) (isClosed_dimensionLocus' Y m)]

end Gysin

section Products

universe t w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (E : C₁ ⥤ C₂ ⥤ D) [∀ X, (E.obj X).Additive] [∀ X, (E.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [∀ Y, (E.flip.obj Y).Additive] [∀ Y, (E.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (E.flip.obj Y)] [∀ Y, PreservesFiniteColimits (E.flip.obj Y)]

/-- Some endomorphism of a product fixes the products of classes in odd degrees and kills those in
even degrees. -/
theorem exists_odd_endomorphism_products {O₁ A : C₁} {O₂ B : C₂} {πA : A ⟶ A} {πB : B ⟶ B}
    (hπA : ∀ (p : ℕ) (a : Ext.{w} O₁ A p),
      a.comp (Ext.mk₀ πA) (add_zero p) = if Odd p then a else 0)
    (hπB : ∀ (q : ℕ) (b : Ext.{w} O₂ B q),
      b.comp (Ext.mk₀ πB) (add_zero q) = if Odd q then b else 0) :
    ∃ π : (E.obj A).obj B ⟶ (E.obj A).obj B,
      ∀ (a : ∀ n, Ext.{w} O₁ A n) (b : ∀ n, Ext.{w} O₂ B n) (n : ℕ),
        (productClasses k E O₁ A O₂ B a b n).comp (Ext.mk₀ π) (add_zero n) =
          if Odd n then productClasses k E O₁ A O₂ B a b n else 0 := by
  refine ⟨(E.map πA).app B ≫ (E.obj A).map (𝟙 B - πB) +
    (E.map (𝟙 A - πA)).app B ≫ (E.obj A).map πB, fun a b n => ?_⟩
  have hB' : ∀ q, (b q).comp (Ext.mk₀ (𝟙 B - πB)) (add_zero q) =
      if Odd q then 0 else b q := fun q => by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, Ext.mk₀_neg, Ext.comp_neg,
      hπB]
    split_ifs <;> simp
  have hA' : ∀ p, (a p).comp (Ext.mk₀ (𝟙 A - πA)) (add_zero p) =
      if Odd p then 0 else a p := fun p => by
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, Ext.mk₀_neg, Ext.comp_neg,
      hπA]
    split_ifs <;> simp
  have key : ∀ x : ℕ × ℕ, ∀ h : x.1 + x.2 = n,
      (ExtExternal.pairing (k := k) E h (a x.1) (b x.2)).comp
        (Ext.mk₀ ((E.map πA).app B ≫ (E.obj A).map (𝟙 B - πB) +
          (E.map (𝟙 A - πA)).app B ≫ (E.obj A).map πB)) (add_zero n) =
      if Odd n then ExtExternal.pairing (k := k) E h (a x.1) (b x.2) else 0 := fun x h => by
    rw [Ext.mk₀_add, Ext.comp_add, pairing_comp_mk₀_map, pairing_comp_mk₀_map, hπA, hπB, hA',
      hB']
    have hn : Odd n ↔ (Odd x.1 ↔ ¬ Odd x.2) := by
      rw [← h, Nat.odd_add, Nat.not_odd_iff_even]
    by_cases hp : Odd x.1 <;> by_cases hq : Odd x.2 <;> simp [hp, hq, hn]
  simp only [productClasses, LinearMap.mk₂_apply, gradedComp_eq, finset_sum_comp]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    simp only [compIn, dif_pos h]
    exact (key x h).trans (if_pos hn)
  · refine Finset.sum_eq_zero fun x hx => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    simp only [compIn, dif_pos h]
    exact (key x h).trans (if_neg hn)

end Products

section Kunneth

variable {k : Type u} [Field k] [CharZero k] {X Y W : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth W.hom] [Smooth (X ⨯ Y).hom]
  [CompactSpace (X ⨯ Y).left] [CompactSpace W.left]
  (σ : X ⨯ Y ⟶ W)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext (structureModule X) A n)
  (fB : HB →ₗ[k] ∀ n, Ext (structureModule Y) B n)
  (hπA : ∃ π : A ⟶ A, ∀ (p : ℕ) (a : Ext (structureModule X) A p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  (hπB : ∃ π : B ⟶ B, ∀ (q : ℕ) (b : Ext (structureModule Y) B q),
    b.comp (Ext.mk₀ π) (add_zero q) = if Odd q then b else 0)
  (v : structureModule (X ⨯ Y) ⟶
    ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y))
  {O : SheafOfModules.{u} (differentialOperatorSheaf W)}
  (G : ∀ c, Ext O ((pushforwardDModule σ).obj (structureModule (X ⨯ Y))) c)
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ).map (dimensionProjection (X ⨯ Y) m)) ∈
    degreeClasses (-(m : ℤ)) O ((pushforwardDModule σ).obj (structureModule (X ⨯ Y))))
  (κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext O
    ((pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B)) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ) (gradedPre v
    (productClasses.{u, u} k (externalProduct X Y) (structureModule X) A (structureModule Y) B
      (fA x) (fB y)))))

include hπA hπB hdeg hκ in
/-- **The projection to the odd degrees on the direct image of a product**, read by its Künneth
equivalence. -/
theorem exists_odd_endomorphism_kunneth :
    ∃ π : (pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B) ⟶
        (pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B),
      ∀ (p : ℕ) (z : Ext O ((pushforwardDModule σ).obj (((externalProduct X Y).obj A).obj B)) p),
        z.comp (Ext.mk₀ π) (add_zero p) = if Odd p then z else 0 := by
  classical
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  obtain ⟨πA, hπA⟩ := hπA
  obtain ⟨πB, hπB⟩ := hπB
  obtain ⟨g, hg⟩ := exists_odd_endomorphism_products (k := k) (externalProduct X Y) hπA hπB
  obtain ⟨π, hπ⟩ := exists_odd_endomorphism_gysin (pushforwardDModule σ) G
    (fun m => by simpa only [clopenProjection_app_structureModule] using hdeg m) g
  refine ⟨π, comp_mk₀_eq_ite_of_tmul κ fun x y p => ?_⟩
  rw [hκ]
  exact hπ _ (fun n => gradedPre_comp_mk₀_eq_ite v (hg (fA x) (fB y) n)) p

end Kunneth

section Satake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H)
  {B : HopfAlgebra.BorelTorus k H Λ}

include hG

/-- **The projection to the odd degrees of a member.** -/
theorem exists_odd_endomorphism_satake {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule B N M) :
    ∃ π : M ⟶ M, ∀ (p : ℕ) (a : Ext (structureModule (ρ.latticeAmbient N k)) M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0 := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨Y, i, q, hiq, hsum, hY⟩ := exists_parity_splitting_level B ρ hG hM
  have hSY : ∀ e, ρ.IsSatakeModule B N (Y e) := fun e =>
    have : IsSplitMono (i e) := IsSplitMono.mk' ⟨q e, hiq e⟩
    isSatakeModule_of_mono hM (i e) (isQuasicoherentDModule_of_retract ⟨i e, q e, hiq e⟩ hM.1.1.1)
  exact exists_odd_endomorphism_of_sum (ρ.latticeAmbient N k) Y i q
    ((Fin.sum_univ_two fun e : ZMod 2 => q e ≫ i e).trans hsum) id fun e d hd =>
      subsingleton_pointPushforward_of_isParityModule hG B ρ (hSY e) (hY e) hd

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {N a : ℕ} {A C : ρ.SatakeCategory B}
  (hA : ρ.IsSatakeModule B N (StableSystem.obj A.obj N))
  (hC : ρ.IsSatakeModule B a (StableSystem.obj C.obj a))
  {W : Over (Spec (CommRingCat.of k))} [Smooth W.hom] [CompactSpace W.left]
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ W)
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⟶
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
  (G : ∀ c, Ext (structureModule W)
    ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) c)
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule W) ((pushforwardDModule σ₀).obj
      (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
  (κ : (ρ.cohomology B γ).obj A ⊗[k] (ρ.cohomology B γ).obj C ≃ₗ[k]
    ∀ n, Ext (structureModule W) ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀) (gradedPre v
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))

include hA hC hdeg hκ in
/-- **The projection to the odd degrees on the direct image of the product of two members.** -/
theorem exists_odd_endomorphism_satake_kunneth :
    ∃ π : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)) ⟶
        (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)),
      ∀ (p : ℕ) (z : Ext (structureModule W) ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) p),
        z.comp (Ext.mk₀ π) (add_zero p) = if Odd p then z else 0 := by
  have : QuasiCompact (ρ.latticeAmbient N k).hom := (ambientVariety ρ N).property.2.2
  have : QuasiCompact (ρ.latticeAmbient a k).hom := (ambientVariety ρ a).property.2.2
  have := compactSpace_prod (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)
  exact exists_odd_endomorphism_kunneth σ₀ (cohomologyClasses ρ γ hγ A N)
    (cohomologyClasses ρ γ hγ C a) (exists_odd_endomorphism_satake hG ρ hA)
    (exists_odd_endomorphism_satake hG ρ hC) v G hdeg κ hκ

end Satake

end LanglandsSatake

end
