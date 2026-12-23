/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.LanglandsSatake.Fibre.ClassDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear

/-!
# Gysin families in their own degree

Images of classes after a family split along idempotent decompositions of the identity.
Let a family `γ` of classes into the image of `A` by an exact functor have degree `e` on a closed
and open part of `A`.  A family of degree `e` on that part which is `γ` followed by classes of `A`
is then `γ` followed by one map: classes of positive degree raise the degree.

## Main results

* `LanglandsSatake.gradedComp_gradedMap_eq_sum`
* `LanglandsSatake.exists_eq_gradedPost_map_of_mem_degreeClasses`
-/

noncomputable section

universe w w' w'' v v' v'' u u₁ u₂ u₃

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Abstract

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u₂} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt.{w'} D] in
/-- Composition commutes with integral multiples. -/
theorem comp_zsmul {A B E : C} {i j n : ℕ} (r : ℤ) (a : Ext A B i) (b : Ext B E j)
    (h : i + j = n) : a.comp (r • b) h = r • a.comp b h :=
  map_zsmul (AddMonoidHom.mk' (fun b : Ext B E j => a.comp b h) 
    fun b b' => Ext.comp_add a b b' h) r b

omit [HasExt.{w'} D] in
/-- A multiple of a map gives the multiple of its class. -/
theorem mk₀_zsmul {A B : C} (r : ℤ) (f : A ⟶ B) : Ext.mk₀ (r • f) = r • Ext.mk₀ f :=
  map_zsmul (AddMonoidHom.mk' (fun f : A ⟶ B => Ext.mk₀ f) fun f f' => Ext.mk₀_add f f') r f

/-- Images of classes after a family split along an idempotent decomposition of the identity. -/
theorem gradedComp_gradedMap_eq_sum {A B : C} {A' : D} {κ : Type*} {s : Finset κ}
    {p : κ → (A ⟶ A)} (hp : ∀ i, p i ≫ p i = p i) (hs : ∑ i ∈ s, p i = 𝟙 A)
    (x : ∀ n, Ext A' (F.obj A) n) (z : ∀ n, Ext A B n) :
    gradedComp x (gradedMap F z) =
      ∑ i ∈ s, gradedComp (gradedPost x (F.map (p i))) (gradedMap F (gradedPre (p i) z)) := by
  let mv := AddMonoidHom.mk' (fun g : A ⟶ A => gradedComp (gradedPost x (F.map g)) (gradedMap F z))
    fun g g' => by
      rw [← add_gradedComp]
      exact congrArg (gradedComp · _) (funext fun n => by
        simp [gradedPost, Functor.map_add, Ext.mk₀_add, Ext.comp_add])
  have e : gradedComp x (gradedMap F z) = mv (∑ i ∈ s, p i) := by
    simp [mv, hs, gradedPost_id]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mv, AddMonoidHom.mk'_apply, gradedMap_gradedPre, gradedPost_gradedComp,
    gradedPre_gradedPre, ← Functor.map_comp, hp]

/-- A class of degree `i` after the images of a family is the image of another family after a
class of that degree when it is so in every degree. -/
theorem gradedComp_gradedSingle_eq_of_forall {D' : Type*} [Category D'] [Abelian D']
    [HasExt.{w'} D'] (G : D' ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {A B : C} {A₁ B₁ : D'} {i : ℕ} (φ : Ext (F.obj B) (G.obj B₁) i)
    (b : Ext (F.obj A) (G.obj A₁) i) (z : ∀ m, Ext A B m) (z' : ∀ m, Ext A₁ B₁ m)
    (h : ∀ (m l : ℕ) (hl : m + i = l), ((z m).mapExactFunctor F).comp φ hl =
      b.comp ((z' m).mapExactFunctor G) (show i + m = l by omega)) :
    gradedComp (gradedMap F z) (gradedSingle φ) =
      gradedComp (gradedSingle b) (gradedMap G z') := by
  funext l
  rcases Nat.lt_or_ge l i with hl | hl
  · rw [gradedComp_gradedSingle_eq_zero _ _ hl, gradedSingle_gradedComp_eq_zero _ _ hl]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [gradedSingle_gradedComp]
  refine Eq.trans ?_ (h m (i + m) (add_comm m i))
  suffices ∀ (l : ℕ) (hl : m + i = l), gradedComp (gradedMap F z) (gradedSingle φ) l =
      ((z m).mapExactFunctor F).comp φ hl from this _ (add_comm m i)
  rintro _ rfl
  exact gradedComp_gradedSingle _ _ _

variable {E : Type u₃} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  (H : E ⥤ C) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Families agreeing after an image of maps agree on the images of classes preceded by them. -/
theorem gradedComp_gradedMap_gradedPre_eq {A A₁ B : E} {A' : D} {p : A ⟶ A₁}
    {a : A ⟶ A₁} {c x : ∀ n, Ext A' (F.obj (H.obj A)) n}
    (h : gradedPost c (F.map (H.map p)) = gradedPost x (F.map (H.map a))) (w : ∀ n, Ext A₁ B n) :
    gradedComp c (gradedMap F (gradedMap H (gradedPre p w))) =
      gradedComp x (gradedMap F (gradedMap H (gradedPre a w))) := by
  rw [gradedMap_gradedPre, gradedMap_gradedPre, gradedMap_gradedPre, gradedMap_gradedPre,
    ← gradedPost_gradedComp, ← gradedPost_gradedComp, h]

end Abstract

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {γ : ∀ c, Ext A' (F.obj A) c} {V : X.left.Opens} (hV : IsClosed (V : Set X.left)) {e : ℤ}

/-- A component of degree `e` followed by a class of positive degree has none. -/
theorem comp_mapExactFunctor_comp_degreeProjection_eq_zero {B B' : SheafOfModules.{u}
    (differentialOperatorSheaf Y)} {i j n : ℕ} {x : ∀ i, Ext A' B i}
    (hx : x ∈ degreeClasses e A' B) (z : Ext B B' j) (h : i + j = n) (hj : j ≠ 0) :
    ((x i).comp z h).comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf Y)
      (isClosed_degreeLocus e n)).app B')) (add_zero n) = 0 := by
  rw [← congrFun (mem_degreeClasses_iff.1 hx) i, degreeProjection_apply,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    ← mk₀_clopenProjection_comp (isClosed_degreeLocus e n) z, Ext.mk₀_comp_mk₀_assoc,
    ← NatTrans.comp_app, clopenProjection_comp]
  have hd : degreeLocus Y e i ⊓ degreeLocus Y e n = ⊥ := eq_bot_iff.2 fun y ⟨hy, hy'⟩ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := Y) y
    have := (mem_degreeLocus_iff hm).1 hy
    have := (mem_degreeLocus_iff hm).1 hy'
    omega
  rw [clopenProjection_congr hd _ (by rw [Opens.coe_bot]; exact isClosed_empty),
    clopenProjection_bot]
  exact (congrArg (fun t => (x i).comp ((Ext.mk₀ t).comp z (zero_add j)) h) rfl).trans
    (by simp)

/-- **A family of the degree of `γ` on a part is `γ` followed by a map** when it is `γ` followed by
classes: those of positive degree raise the degree. -/
theorem exists_eq_gradedPost_map_of_mem_degreeClasses
    (hγ : gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X) hV).app A)) ∈
      degreeClasses e A' (F.obj A))
    {x : ∀ n, Ext A' (F.obj M) n} (hx : x ∈ degreeClasses e A' (F.obj M))
    (hxV : gradedPost x (F.map ((clopenProjection (differentialOperatorSheaf X) hV).app M)) = x)
    {w : ∀ n, Ext A M n} (hw : gradedComp γ (gradedMap F w) = x) :
    ∃ a : A ⟶ M, (clopenProjection (differentialOperatorSheaf X) hV).app A ≫ a = a ∧
      x = gradedPost γ (F.map a) := by
  let p := clopenProjection (differentialOperatorSheaf X) hV
  let γ' := gradedPost γ (F.map (p.app A))
  have hw' : gradedComp γ' (gradedMap F w) = x := by
    rw [← hxV, ← hw, gradedPost_gradedComp, ← gradedComp_gradedPost]
    refine congrArg (gradedComp γ) (funext fun n => ?_)
    simp only [gradedPre, gradedPost, gradedMap, ← Ext.mapExactFunctor_mk₀,
      ← Ext.mapExactFunctor_comp]
    exact congrArg _ (mk₀_clopenProjection_comp hV (w n))
  obtain ⟨a, ha⟩ := (Ext.mk₀_bijective A M).2 (w 0)
  refine ⟨p.app A ≫ a, ?_, funext fun n => ?_⟩
  · rw [← Category.assoc, ← NatTrans.comp_app, clopenProjection_comp,
      clopenProjection_congr (inf_idem _) _ hV]
  rw [← congrFun (mem_degreeClasses_iff.1 hx) n, degreeProjection_apply, ← hw', gradedComp_eq,
    finset_sum_comp, Finset.sum_eq_single (n, 0)]
  · rw [compIn, dif_pos (add_zero n), gradedMap, ← ha, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      show F.map a ≫ (clopenProjection _ (isClosed_degreeLocus e n)).app (F.obj M) =
        (clopenProjection _ (isClosed_degreeLocus e n)).app (F.obj A) ≫ F.map a from
          (clopenProjection _ (isClosed_degreeLocus e n)).naturality (F.map a),
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
    change (degreeProjection e A' _ γ' n).comp _ _ = _
    refine (congrArg (fun t => Ext.comp t _ (add_zero n))
      (congrFun (mem_degreeClasses_iff.1 hγ) n)).trans ?_
    simp only [gradedPost, Functor.map_comp, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀]
    rfl
  · rintro ⟨i, j⟩ hp hne
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [compIn, dif_pos hij]
    exact comp_mapExactFunctor_comp_degreeProjection_eq_zero hγ _ hij
      fun hj => hne (Prod.ext (by dsimp only; omega) hj)
  · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n))).elim

end LanglandsSatake

end
