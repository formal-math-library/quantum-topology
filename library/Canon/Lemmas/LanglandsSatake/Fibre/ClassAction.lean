import Canon.Lemmas.LanglandsSatake.Convolution.GradedClasses

/-!
# Classes of families moved along maps with classes

For a system of exact inverse images the classes of a module `K` on a space `P` with a map `p` to a
base space carrying `O` are the families in `Ext^*(p^* O, K)`.  A map `μ : P ⟶ W` with a family of
classes `c : μ^* Z → K` moves the classes of `Z` to those of `K`, functorially for the composition
of graded classes.  A class `e : Z → Z₀` on `W` and one `e' : K → K₀` on `P` are a cut square for
`c` and `c₀ : μ^* Z₀ → K₀` when `μ^* e` followed by `c₀` is `c` followed by `e'`; moving classes
then commutes with the restrictions `x ↦ x · e`.

## Main definitions

* `LanglandsSatake.PullbackSystem.actClasses`: classes moved along a map with classes.
* `LanglandsSatake.PullbackSystem.IsCutSquare`: the compatibility with restrictions.
* `LanglandsSatake.gradedSingle`: a class as a family concentrated in its degree.

## Main results

* `LanglandsSatake.PullbackSystem.actClasses_actClasses`: functoriality.
* `LanglandsSatake.PullbackSystem.IsCutSquare.act`: moving classes commutes with restrictions.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Single

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {A B D : C} {q : ℕ}

/-- A class as a family concentrated in its degree. -/
def gradedSingle (e : Ext.{w} A B q) (n : ℕ) : Ext.{w} A B n :=
  if h : q = n then h ▸ e else 0

theorem gradedSingle_self (e : Ext.{w} A B q) : gradedSingle e q = e := by
  simp [gradedSingle]

/-- Following a family by a class raises each degree by that of the class. -/
theorem gradedComp_gradedSingle (x : ∀ i, Ext.{w} A B i) (e : Ext.{w} B D q) (m : ℕ) :
    gradedComp x (gradedSingle e) (m + q) = (x m).comp e rfl := by
  rw [gradedComp_eq, Finset.sum_eq_single (m, q)]
  · rw [compIn, dif_pos rfl, gradedSingle_self]
  · rintro ⟨i, j⟩ hp hne
    have hij : i + j = m + q := Finset.mem_antidiagonal.1 hp
    have hj : q ≠ j := fun h => hne (Prod.ext (by dsimp only; omega) h.symm)
    rw [compIn, dif_pos hij, gradedSingle, dif_neg hj, Ext.comp_zero]
  · exact fun h => (h (Finset.mem_antidiagonal.2 rfl)).elim

/-- Below the degree of a class there is nothing after it. -/
theorem gradedComp_gradedSingle_eq_zero (x : ∀ i, Ext.{w} A B i) (e : Ext.{w} B D q) {n : ℕ}
    (hn : n < q) : gradedComp x (gradedSingle e) n = 0 := by
  rw [gradedComp_eq]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
  rw [compIn, dif_pos hij, gradedSingle, dif_neg (by omega), Ext.comp_zero]

/-- Preceding a family by a class raises each degree by that of the class. -/
theorem gradedSingle_gradedComp (e : Ext.{w} A B q) (x : ∀ i, Ext.{w} B D i) (m : ℕ) :
    gradedComp (gradedSingle e) x (q + m) = e.comp (x m) rfl := by
  rw [gradedComp_eq, Finset.sum_eq_single (q, m)]
  · rw [compIn, dif_pos rfl, gradedSingle_self]
  · rintro ⟨i, j⟩ hp hne
    have hij : i + j = q + m := Finset.mem_antidiagonal.1 hp
    have hi : q ≠ i := fun h => hne (Prod.ext h.symm (by dsimp only; omega))
    rw [compIn, dif_pos hij, gradedSingle, dif_neg hi, Ext.zero_comp]
  · exact fun h => (h (Finset.mem_antidiagonal.2 rfl)).elim

/-- Below the degree of a class there is nothing before a family. -/
theorem gradedSingle_gradedComp_eq_zero (e : Ext.{w} A B q) (x : ∀ i, Ext.{w} B D i) {n : ℕ}
    (hn : n < q) : gradedComp (gradedSingle e) x n = 0 := by
  rw [gradedComp_eq]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
  rw [compIn, dif_pos hij, gradedSingle, dif_neg (by omega), Ext.zero_comp]

/-- An exact functor carries a class as a family to its image as a family. -/
theorem gradedMap_gradedSingle {C' : Type*} [Category C'] [Abelian C'] [HasExt.{w} C'] (F : C ⥤ C')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (e : Ext.{w} A B q) :
    gradedMap F (gradedSingle e) = gradedSingle (e.mapExactFunctor F) := by
  funext n
  by_cases h : q = n
  · subst h
    simp [gradedMap, gradedSingle_self]
  · simp [gradedMap, gradedSingle, h]

end Single

namespace PullbackSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  (Φ : PullbackSystem M) {pt : V} (O : M pt)

variable {P W Q : V} (μ : P ⟶ W) (p : W ⟶ pt) (q : P ⟶ pt) (h : μ ≫ p = q)
  {Z Z₀ Z₁ : M W} {K K₀ K₁ : M P}

/-- **Classes moved along a map with classes**: inverse image, then the product with `c`. -/
def actClasses (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n)
    (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z n) (n : ℕ) : Ext.{w} ((Φ.pull q).obj O) K n :=
  gradedComp (gradedPre ((Φ.compMap μ p q h).app O) (gradedMap (Φ.pull μ) x)) c n

variable {μ p q} in
/-- **Moving classes is functorial** for the composition of graded classes. -/
theorem actClasses_actClasses {ν : Q ⟶ P} {r : Q ⟶ pt} {h' : ν ≫ q = r} {μ' : Q ⟶ W}
    (e : ν ≫ μ = μ') (h'' : μ' ≫ p = r) {L : M Q} (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n)
    (d : ∀ n, Ext.{w} ((Φ.pull ν).obj K) L n) (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z n) :
    Φ.actClasses O ν q r h' d (Φ.actClasses O μ p q h c x) =
      Φ.actClasses O μ' p r h''
        (gradedComp (gradedPre ((Φ.compMap ν μ μ' e).app Z) (gradedMap (Φ.pull ν) c)) d) x := by
  subst h h' e
  funext n
  refine (congrFun (Classes.cls_assoc p μ ν x c d) n).trans ?_
  simp only [actClasses, gradedPre_gradedComp, gradedPre_gradedPre]
  rw [← Φ.compMap_congr (ν ≫ μ) p h'' rfl O]

omit [∀ P, EnoughInjectives (M P)] in
/-- Moving the classes of a module after a map is moving along the preceded class. -/
theorem actClasses_gradedPost {Z' : M W} (f : Z' ⟶ Z)
    (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n) (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z' n) :
    Φ.actClasses O μ p q h c (gradedPost x f) =
      Φ.actClasses O μ p q h (gradedPre ((Φ.pull μ).map f) c) x := by
  funext n
  simp only [actClasses]
  rw [gradedMap_gradedPost, ← gradedPre_gradedPost, gradedPost_gradedComp]

/-- `μ^* e` followed by `c₀` is `c` followed by `e'`. -/
def IsCutSquare (c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n)
    (c₀ : ∀ n, Ext.{w} ((Φ.pull μ).obj Z₀) K₀ n) (e : ∀ n, Ext.{w} Z Z₀ n)
    (e' : ∀ n, Ext.{w} K K₀ n) : Prop :=
  gradedComp (gradedMap (Φ.pull μ) e) c₀ = gradedComp c e'

variable {Φ μ} {c : ∀ n, Ext.{w} ((Φ.pull μ).obj Z) K n}
  {c₀ : ∀ n, Ext.{w} ((Φ.pull μ).obj Z₀) K₀ n} {e : ∀ n, Ext.{w} Z Z₀ n}
  {e' : ∀ n, Ext.{w} K K₀ n}

omit [∀ P, EnoughInjectives (M P)] in
/-- **Moving classes commutes with restriction.** -/
theorem IsCutSquare.act (hs : Φ.IsCutSquare μ c c₀ e e')
    (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) Z n) :
    Φ.actClasses O μ p q h c₀ (gradedComp x e) = gradedComp (Φ.actClasses O μ p q h c x) e' := by
  change gradedComp (gradedPre _ (gradedMap _ (gradedComp x e))) c₀ =
    gradedComp (gradedComp (gradedPre _ (gradedMap _ x)) c) e'
  rw [gradedMap_gradedComp, ← gradedPre_gradedComp, gradedComp_assoc, gradedComp_assoc]
  exact congrArg (gradedComp (gradedPre _ (gradedMap (Φ.pull μ) x))) hs

end PullbackSystem

end LanglandsSatake

end
