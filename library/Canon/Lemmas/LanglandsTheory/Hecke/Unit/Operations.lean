import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares

/-!
# Operations from two colours, the first with one label

Composites into a module alone are determined by which colours act and where the labels go.
This gives the identities between the operations on a colour with one label beside a colour with
`n + 1` labels that compute the Hecke functor of their convolution.

## Main definitions

* `LanglandsTheory.forgetHecke`, `LanglandsTheory.forgetLater`, `LanglandsTheory.forgetSecond`, `LanglandsTheory.forgetFirst`,
  `LanglandsTheory.forgetFirstAddLabel`: operations that forget colours.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace LanglandsTheory

/-- The colour beside the module without labels is forgotten. -/
def forgetHecke (n : ℕ) : heckeObject.{w} n ⟶ moduleObject 0 :=
  ofPoints (forgetColour n) id

/-- The colour beside a module with labels is forgotten. -/
def forgetLater (n m : ℕ) : laterObject.{w} n m ⟶ moduleObject (n + 1) :=
  ofPoints (forgetColour m) id

/-- The map of factorisation parts that keeps the first of two colours. -/
def keepFirst (n m : ℕ) : (pairObject.{w} n m).points ⟶ (heckeObject n).points where
  index := (Fin.cons (some (0 : Fin 1)) fun _ => none : Fin 2 → Option (Fin 1))
  label (a : Fin 2) _ h := by
    match a, h with
    | 0, _ => exact id
  reflects (a : Fin 2) _ h i i' _ := by
    match a, h with
    | 0, _ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), j, isHecke_pair n m 0, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total b j (a : Fin 2) (a' : Fin 2) ha ha' hne := by
    obtain ⟨-, h, -⟩ := ha
    obtain ⟨-, h', -⟩ := ha'
    match a, a', h, h', hne with
    | 0, 0, _, _, hne => exact absurd rfl hne

/-- The second colour is forgotten. -/
def forgetSecond (n m : ℕ) : pairObject.{w} n m ⟶ heckeObject n :=
  ofPoints (keepFirst n m) id

/-- The first colour is forgotten. -/
def forgetFirst (n m : ℕ) : pairObject.{w} n m ⟶ heckeObject m :=
  ofPoints (actFirstMap n m).points id

/-- The first colour is forgotten and its labels are added to the module. -/
def forgetFirstAddLabel (n m : ℕ) : pairObject.{w} n m ⟶ laterObject n m :=
  ofPoints (actFirstMap n m).points Fin.elim0

/-- Maps without scalars to a module alone, in which at most one colour acts, are determined by
the colours that act and the labels. -/
theorem hom_moduleObject_ext {X : HeckeActionOperad.{w}} {t : ℕ} (hX : X.scalars.card = 0)
    {f g : X ⟶ moduleObject t} (hact : ∀ a, f.act a = g.act a) (hlabel : f.label = g.label)
    (hone : ∀ a a', (f.act a).isSome → (f.act a').isSome → a = a') : f = g := by
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of
      (funext fun a => ?_) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => absurd i.2 (by omega)) hact hlabel fun a a' => ?_
  · exact (show ∀ o o' : Option (Fin 0), o = o' from fun o o' => by
      rcases o with _ | b <;> rcases o' with _ | b'
      · rfl
      · exact Fin.elim0 b'
      · exact Fin.elim0 b
      · exact Fin.elim0 b) _ _
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨ha, ha'⟩ := f.acting_of_before a a' h
      obtain rfl := hone a a' ha.1 ha'.1
      exact f.before_irrefl a h
    · obtain ⟨ha, ha'⟩ := g.acting_of_before a a' h
      obtain rfl := hone a a' (hact a ▸ ha.1) (hact a' ▸ ha'.1)
      exact g.before_irrefl a h

variable (n : ℕ)

theorem convolveMap_comp_forgetHecke :
    convolveMap.{w} 0 n ≫ forgetHecke (0 + n + 1) = forgetFirst 0 n ≫ forgetHecke n := by
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) rfl fun (a : Fin 2) a' h => ?_
  all_goals
    have hL : ∀ b : Fin 2, compAct (convolveMap.{w} 0 n) (forgetHecke _) b = none := fun b =>
      (compAct_of_index (convolveMap 0 n) (forgetHecke _) (a := b) (b := (0 : Fin 1)) rfl).trans rfl
  · refine (hL a).trans ?_
    match a with
    | 0 => exact (compAct_of_none (forgetFirst 0 n) (forgetHecke n) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      exact (compAct_of_index (forgetFirst 0 n) (forgetHecke n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
  · exact nomatch (congrArg Option.isSome (hL a)).symm.trans h

theorem forgetSecond_comp_heckeMap :
    forgetSecond.{w} 0 n ≫ heckeMap 0 = actFirstMap 0 n ≫ forgetLater 0 n := by
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) h h' => ?_
  · match a with
    | 0 =>
      refine (compAct_of_index (forgetSecond 0 n) (heckeMap 0) (a := (0 : Fin 2))
        (b := (0 : Fin 1)) rfl).trans ?_
      exact (compAct_of_none (actFirstMap 0 n) (forgetLater 0 n) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      refine (compAct_of_none (forgetSecond 0 n) (heckeMap 0) (a := (1 : Fin 2)) rfl).trans ?_
      exact (compAct_of_index (actFirstMap 0 n) (forgetLater 0 n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
  · have h₁ : compAct (forgetSecond.{w} 0 n) (heckeMap 0) (1 : Fin 2) = none :=
      (compAct_of_none (forgetSecond 0 n) (heckeMap 0) (a := (1 : Fin 2)) rfl).trans rfl
    match a, a' with
    | 0, 0 => rfl
    | 1, _ => exact nomatch (congrArg Option.isSome h₁).symm.trans h
    | 0, 1 => exact nomatch (congrArg Option.isSome h₁).symm.trans h'

theorem forgetSecond_comp_projectionMap :
    forgetSecond.{w} 0 n ≫ projectionMap 0 = forgetFirstAddLabel 0 n ≫ forgetLater 0 n := by
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) h => ?_
  all_goals
    have hL : ∀ b : Fin 2, compAct (forgetSecond.{w} 0 n) (projectionMap 0) b = none := fun b => by
      match b with
      | 0 =>
        exact (compAct_of_index (forgetSecond 0 n) (projectionMap 0) (a := (0 : Fin 2))
          (b := (0 : Fin 1)) rfl).trans rfl
      | 1 => exact (compAct_of_none (forgetSecond 0 n) (projectionMap 0) (a := (1 : Fin 2)) rfl).trans rfl
  · refine (hL a).trans ?_
    match a with
    | 0 =>
      exact (compAct_of_none (forgetFirstAddLabel 0 n) (forgetLater 0 n) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      exact (compAct_of_index (forgetFirstAddLabel 0 n) (forgetLater 0 n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
  · exact nomatch (congrArg Option.isSome (hL a)).symm.trans h

theorem forgetFirstAddLabel_comp_actSecondMap :
    forgetFirstAddLabel.{w} 0 n ≫ actSecondMap 0 n =
      forgetFirst 0 n ≫ heckeMap n ≫ moduleDiagonal (rightLabel 0 n) := by
  have h₀ : compAct (forgetFirstAddLabel.{w} 0 n) (actSecondMap 0 n) (0 : Fin 2) = none :=
    (compAct_of_none (forgetFirstAddLabel 0 n) (actSecondMap 0 n) (a := (0 : Fin 2)) rfl).trans rfl
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) h h' => ?_
  · match a with
    | 0 =>
      exact h₀.trans
        (compAct_of_none (forgetFirst 0 n) (heckeMap n ≫ moduleDiagonal (rightLabel 0 n)) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      refine (compAct_of_index (forgetFirstAddLabel 0 n) (actSecondMap 0 n) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).trans ?_
      refine Eq.trans ?_ (compAct_of_index (forgetFirst 0 n) (heckeMap n ≫ moduleDiagonal (rightLabel 0 n)) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
      change _ = (compAct (heckeMap n) (moduleDiagonal (rightLabel 0 n)) _).map _
      rw [compAct_of_none (heckeMap n) (moduleDiagonal _) (a := (0 : Fin 1)) rfl]
      rfl
  · match a, a' with
    | 1, 1 => rfl
    | 0, _ => exact nomatch (congrArg Option.isSome h₀).symm.trans h
    | 1, 0 => exact nomatch (congrArg Option.isSome h₀).symm.trans h'

theorem convolveMap_comp_projectionMap :
    convolveMap.{w} 0 n ≫ projectionMap (0 + n + 1) =
      forgetFirst 0 n ≫ projectionMap n ≫ moduleDiagonal (rightLabel 0 n) := by
  refine hom_moduleObject_ext rfl (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) h => ?_
  all_goals
    have hL : ∀ b : Fin 2,
        compAct (convolveMap.{w} 0 n) (projectionMap (0 + n + 1)) b = none := fun b =>
      (compAct_of_index (convolveMap 0 n) (projectionMap _) (a := b) (b := (0 : Fin 1))
        rfl).trans rfl
  · refine (hL a).trans ?_
    match a with
    | 0 => exact (compAct_of_none (forgetFirst 0 n) (projectionMap n ≫ moduleDiagonal (rightLabel 0 n)) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      refine Eq.trans ?_ (compAct_of_index (forgetFirst 0 n) (projectionMap n ≫ moduleDiagonal (rightLabel 0 n)) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
      change _ = (compAct (projectionMap n) (moduleDiagonal (rightLabel 0 n)) _).map _
      rw [compAct_of_none (projectionMap n) (moduleDiagonal _) (a := (0 : Fin 1)) rfl]
      rfl
  · exact nomatch (congrArg Option.isSome (hL a)).symm.trans h

end LanglandsTheory
