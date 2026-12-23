import Canon.Lemmas.LanglandsSatake.Fibre.ClassFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.PairingClasses

/-!
# A normalised step on raised classes out of a point

Let classes along `μ : P ⊗ Q ⟶ W` be normalised on the classes raised by `γ`: in every degree they
move, followed by `κ` on the first factor, a raised class to the product of a class `w` with the
class.  Then, out of a point, they move the family of the raised classes, followed by `κ`, to the
product of the family of `w` with the family.

## Main results

* `LanglandsSatake.ExternalSystem.gradedComp_actClasses_raised`
-/

noncomputable section

universe w v v' v₀ v₁ u u' u₀ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Single

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C}

/-- Two classes as families multiply to their composite. -/
theorem gradedSingle_gradedComp_gradedSingle {a b q : ℕ} (x : Ext.{w} A B a) (y : Ext.{w} B D b)
    (h : a + b = q) :
    gradedComp (gradedSingle x) (gradedSingle y) = gradedSingle (x.comp y h) := by
  funext m
  by_cases hm : a ≤ m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [gradedSingle_gradedComp]
    by_cases hj : b = j
    · subst hj h
      rw [gradedSingle_self, gradedSingle_self]
    · rw [gradedSingle, dif_neg hj, Ext.comp_zero, gradedSingle, dif_neg (by omega)]
  · rw [gradedSingle_gradedComp_eq_zero _ _ (by omega), gradedSingle, dif_neg (by omega)]

/-- A map as a family is its class in degree zero. -/
theorem gradedSingle_mk₀ (f : A ⟶ B) : gradedSingle (Ext.mk₀ f) = gradedOf f := by
  funext m
  rcases m with _ | m
  · exact gradedSingle_self _
  · rw [gradedSingle, dif_neg (by omega)]
    rfl

/-- A family concentrated in one degree is that class. -/
theorem eq_gradedSingle {x : ∀ m, Ext.{w} A B m} {n : ℕ} (h : ∀ m, m ≠ n → x m = 0) :
    x = gradedSingle (x n) := by
  funext m
  by_cases hm : n = m
  · subst hm
    rw [gradedSingle_self]
  · rw [gradedSingle, dif_neg hm, h m (Ne.symm hm)]

/-- A class before a family, in a given degree. -/
theorem gradedSingle_gradedComp_of_eq {q j m : ℕ} (x : Ext.{w} A B q) (y : ∀ i, Ext.{w} B D i)
    (h : q + j = m) : gradedComp (gradedSingle x) y m = x.comp (y j) h := by
  subst h
  exact gradedSingle_gradedComp x y j

/-- A family before a class, in a given degree. -/
theorem gradedComp_gradedSingle_of_eq {q j m : ℕ} (x : ∀ i, Ext.{w} A B i) (y : Ext.{w} B D q)
    (h : j + q = m) : gradedComp x (gradedSingle y) m = (x j).comp y h := by
  subst h
  exact gradedComp_gradedSingle x y j

end Single

namespace ExternalSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  {pt : V} (O : M pt) {P Q W : V} (μ : (E.tensor.obj P).obj Q ⟶ W) (tW : W ⟶ pt) (tP : P ⟶ pt)
  (tQ : Q ⟶ pt) {t : (E.tensor.obj P).obj Q ⟶ pt} (ht : μ ≫ tW = t)
  {A₀ : Type u₀} [Category.{v₀} A₀] [Abelian A₀] [HasExt.{w} A₀]
  {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [HasExt.{w} A₁]
  (H : A₀ ⥤ A₁) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (q₁ : A₁ ⥤ M W) [q₁.Additive] [PreservesFiniteLimits q₁] [PreservesFiniteColimits q₁]
  (q₀ : A₀ ⥤ M Q) [q₀.Additive] [PreservesFiniteLimits q₀] [PreservesFiniteColimits q₀]
  {O₀ M₀ : A₀} {O₁ M₁ : A₁} {e : ℕ} (γ : Ext.{w} O₁ (H.obj O₀) e) (i : H.obj M₀ ⟶ M₁)
  (eW : (Φ.pull tW).obj O ⟶ q₁.obj O₁) {OP : M P} (eP : (Φ.pull tP).obj O ⟶ OP)
  (eQ : (Φ.pull tQ).obj O ⟶ q₀.obj O₀)
  {W₀ W₁ : M W} (θ₁ : q₁.obj M₁ ⟶ W₀) (ν : W₀ ⟶ W₁) (ν' : q₁.obj (H.obj M₀) ⟶ W₁)
  {D₁ D' : M P} {L₀ : M Q} (θ₀ : q₀.obj M₀ ⟶ L₀) (θ₀' : L₀ ⟶ q₀.obj M₀)
  (ι : (Φ.pull t).obj O ⟶ ((E.ext P Q).obj ((Φ.pull tP).obj O)).obj ((Φ.pull tQ).obj O))
  (u : (Φ.pull μ).obj (q₁.obj O₁) ⟶ ((E.ext P Q).obj OP).obj (q₀.obj O₀))

/-- **A normalised step on raised classes**: moving the family of raised classes and following the
first factor by `κ` gives the product of the family of `w` with the family. -/
theorem gradedComp_actClasses_raised (hν : q₁.map i ≫ θ₁ ≫ ν = ν') (hθ : θ₀' ≫ θ₀ = 𝟙 L₀)
    (hu : (Φ.compMap μ tW t ht).app O ≫ (Φ.pull μ).map eW ≫ u = ι ≫ E.emap eP eQ)
    (ψ : ∀ m, Ext.{w} ((Φ.pull μ).obj W₁) (((E.ext P Q).obj D₁).obj L₀) m) {n δ D d' : ℕ}
    (hψ : ∀ m, m ≠ n → ψ m = 0) (hn : n + δ = D) (hd : e + D = d')
    (κ : Ext.{w} D₁ D' δ) (ω : Ext.{w} OP D' d')
    (hz : ∀ {l r q : ℕ} (z : Ext.{w} O₀ M₀ l) (hr : e + l = r) (hq : r + D = q),
      (((γ.comp (z.mapExactFunctor H) hr).mapExactFunctor q₁).mapExactFunctor (Φ.pull μ)).comp
        ((Ext.mk₀ ((Φ.pull μ).map ν')).comp ((ψ n).comp
          ((κ.mapExactFunctor ((E.ext P Q).flip.obj L₀)).comp
            (Ext.mk₀ (((E.ext P Q).obj D').map θ₀')) (add_zero δ)) hn) (zero_add D)) hq =
        (Ext.mk₀ u).comp ((ω.mapExactFunctor ((E.ext P Q).flip.obj (q₀.obj O₀))).comp
          ((z.mapExactFunctor q₀).mapExactFunctor ((E.ext P Q).obj D')) rfl)
          (show 0 + (d' + l) = q by omega))
    (Z : ∀ l, Ext.{w} O₀ M₀ l) :
    gradedComp (Φ.actClasses O μ tW t ht (gradedPre ((Φ.pull μ).map ν) ψ)
        (gradedPre eW (gradedPost (gradedMap q₁
          (gradedPost (gradedComp (gradedSingle γ) (gradedMap H Z)) i)) θ₁)))
      (E.extClasses (gradedSingle κ) (gradedOf (𝟙 L₀))) =
    E.pointBox ι (gradedPre eP (gradedSingle ω))
      (gradedPre eQ (gradedPost (gradedMap q₀ Z) θ₀)) := by
  let g := (γ.mapExactFunctor q₁).mapExactFunctor (Φ.pull μ)
  let Zm := gradedMap (Φ.pull μ) (gradedMap q₁ (gradedMap H Z))
  let X : Ext.{w} _ (((E.ext P Q).obj D').obj (q₀.obj M₀)) D :=
    (Ext.mk₀ ((Φ.pull μ).map ν')).comp ((ψ n).comp
      ((κ.mapExactFunctor ((E.ext P Q).flip.obj L₀)).comp
        (Ext.mk₀ (((E.ext P Q).obj D').map θ₀')) (add_zero δ)) hn) (zero_add D)
  let W' := ω.mapExactFunctor ((E.ext P Q).flip.obj (q₀.obj O₀))
  let Z' := gradedMap ((E.ext P Q).obj D') (gradedMap q₀ Z)
  -- the identity of families
  have key : gradedComp (gradedSingle g) (gradedComp Zm (gradedSingle X)) =
      gradedPre u (gradedComp (gradedSingle W') Z') := by
    funext m
    by_cases hm : d' ≤ m
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [gradedPre]
      rw [gradedSingle_gradedComp]
      refine Eq.trans ?_ (hz (Z l) rfl (show e + l + D = d' + l by omega))
      rw [gradedSingle_gradedComp_of_eq g _ (show e + (l + D) = d' + l by omega),
        gradedComp_gradedSingle_of_eq Zm X rfl, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
        Ext.comp_assoc _ _ _ rfl rfl (by omega)]
      rfl
    · simp only [gradedPre]
      rw [gradedSingle_gradedComp_eq_zero W' _ (show m < d' by omega), Ext.comp_zero]
      by_cases he : e ≤ m
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
        rw [gradedSingle_gradedComp,
          gradedComp_gradedSingle_eq_zero _ _ (show j < D by omega), Ext.comp_zero]
      · exact gradedSingle_gradedComp_eq_zero _ _ (by omega)
  have hK : E.extClasses (gradedSingle κ) (gradedOf (𝟙 L₀)) =
      gradedSingle (κ.mapExactFunctor ((E.ext P Q).flip.obj L₀)) := by
    rw [extClasses, gradedMap_gradedSingle, gradedMap_gradedOf, gradedComp_gradedOf,
      CategoryTheory.Functor.map_id]
    exact gradedPost_id _
  have hL : gradedPre ((Φ.pull μ).map ν')
      (gradedComp ψ (E.extClasses (gradedSingle κ) (gradedOf (𝟙 L₀)))) =
      gradedPost (gradedSingle X) (((E.ext P Q).obj D').map θ₀) := by
    conv_lhs => rw [eq_gradedSingle hψ]
    rw [hK, gradedSingle_gradedComp_gradedSingle _ _ hn, ← gradedComp_gradedOf,
      ← gradedSingle_mk₀, gradedSingle_gradedComp_gradedSingle _ _ (add_zero D),
      gradedPre_gradedSingle]
    refine congrArg gradedSingle ?_
    simp only [X, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, hθ]
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (fun z => (Ext.mk₀ ((Φ.pull μ).map ν')).comp ((ψ n).comp z hn) (zero_add D))
      (Ext.comp_mk₀_id _).symm
  change gradedComp (gradedComp (gradedPre ((Φ.compMap μ tW t ht).app O) (gradedMap (Φ.pull μ)
      (gradedPre eW (gradedPost (gradedMap q₁
        (gradedPost (gradedComp (gradedSingle γ) (gradedMap H Z)) i)) θ₁))))
      (gradedPre ((Φ.pull μ).map ν) ψ))
      (E.extClasses (gradedSingle κ) (gradedOf (𝟙 L₀))) =
    gradedPre ι (E.extClasses (gradedPre eP (gradedSingle ω))
      (gradedPre eQ (gradedPost (gradedMap q₀ Z) θ₀)))
  rw [E.extClasses_gradedPre, gradedPre_gradedPre, ← hu, ← Category.assoc,
    ← gradedPre_gradedPre, gradedMap_gradedPre, gradedPre_gradedPre, gradedComp_assoc,
    gradedPre_gradedComp, gradedMap_gradedPost, gradedMap_gradedPost, gradedMap_gradedPost,
    gradedPost_gradedPost, gradedPost_gradedComp, gradedPre_gradedComp,
    gradedPre_gradedPre, ← gradedPre_gradedComp, ← Functor.map_comp, ← Functor.map_comp,
    Category.assoc, hν, hL]
  simp only [gradedMap_gradedComp, gradedMap_gradedSingle]
  rw [gradedPre_gradedComp, gradedComp_assoc, gradedComp_gradedPost, gradedComp_gradedPost, key,
    ← gradedPre_gradedPost, extClasses, gradedMap_gradedSingle, gradedMap_gradedPost,
    gradedComp_gradedPost, gradedPre_gradedPost, gradedPre_gradedPost]

end ExternalSystem

end LanglandsSatake

end
