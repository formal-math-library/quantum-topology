import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.InfinityCat.CommutativeModules.HornSimplex
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# The algebra in its modules over a symmetric monoidal category

If the target is the nerve of a category, the algebra `A` in the modules over `A` sends every
map of pointed finite sets `g` to a coCartesian edge.  A horn of modules on such an edge gives
values at all arrows of semi-inert maps that miss a position; an arrow out of the end `b` of `g`
gets the value at a map from the start onto new points, followed by the arrow, and restricted
along the unit.  That this is functorial is the equality of the two maps that merge the new
points (compare Lurie, *Higher algebra*, Theorem 3.4.4.3).

## Main results

* `InfinityCat.isCoCartesianEdge_regularAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} (n + 2)} {D : Type u} [Category.{0} D]

/-- Some position other than `0` is none of three positions. -/
def Misses (i j k : Fin (n + 3)) : Prop :=
  ∃ t : Fin (n + 3), t ≠ 0 ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k

/-- Three positions other than `1` miss it. -/
theorem Misses.of_one {i j k : Fin (n + 3)} (hi : i ≠ 1) (hj : j ≠ 1) (hk : k ≠ 1) :
    Misses i j k :=
  ⟨1, by simp, hi.symm, hj.symm, hk.symm⟩

/-- Positions at most `1` miss the last. -/
theorem Misses.of_low {i j : Fin (n + 3)} (hi : i ≤ 1) (hj : j ≤ 1) : Misses i j j :=
  ⟨Fin.last (n + 2), Fin.last_pos.ne', (hi.trans_lt (Fin.one_lt_last)).ne',
    (hj.trans_lt (Fin.one_lt_last)).ne', (hj.trans_lt (Fin.one_lt_last)).ne'⟩

/-- The start and one more position miss one. -/
theorem Misses.of_zero {i j k : Fin (n + 3)} (hi : i = 0) (hj : j = 0 ∨ j = k) : Misses i j k := by
  subst hi
  rcases eq_or_ne k 1 with rfl | e
  · rcases hj with rfl | rfl
    · exact ⟨Fin.last (n + 2), Fin.last_pos.ne', Fin.last_pos.ne', Fin.last_pos.ne',
        Fin.one_lt_last.ne'⟩
    · exact .of_low (Fin.zero_le _) le_rfl
  · exact .of_one (by simp) (by rcases hj with rfl | rfl <;> simp [e]) e

/-- Values on the semi-inert maps over the chains that miss a position other than `0`, given by
the functor `F` at the targets where all positions are at most `1` and where all maps are
null. -/
structure HornData (σ : ComposableArrows FinPtd.{u} (n + 2)) (F : FinPtd.{u} ⥤ D) where
  /-- The value at a map. -/
  obj : SemiInertOver σ → D
  /-- The value at an arrow whose positions miss one. -/
  map {a b : SemiInertOver σ} (g : a ⟶ b) (h : Misses (lev a) (lev b) (lev b)) : obj a ⟶ obj b
  map_id (a : SemiInertOver σ) (h : Misses (lev a) (lev a) (lev a)) : map (𝟙 a) h = 𝟙 (obj a)
  map_comp {a b c : SemiInertOver σ} (g : a ⟶ b) (g' : b ⟶ c)
    (h : Misses (lev a) (lev b) (lev c)) (h₁ h₂ h₃) :
    map g h₁ ≫ map g' h₂ = map (g ≫ g') h₃
  obj_eq (a : SemiInertOver σ) (h : lev a ≤ 1 ∨ IsNull a) : obj a = F.obj a.obj.right
  map_eq {a b : SemiInertOver σ} (g : a ⟶ b) (h) (h' : lev a ≤ 1 ∧ lev b ≤ 1 ∨ IsNull a ∧ IsNull b)
    (ha hb) : map g h = eqToHom (obj_eq a ha) ≫ F.map g.hom.right ≫ eqToHom (obj_eq b hb).symm

namespace HornData

variable {F : FinPtd.{u} ⥤ D} (V : HornData σ F)

/-- Equal arrows have equal values. -/
theorem map_congr {a b : SemiInertOver σ} {g g' : a ⟶ b} (e : g = g') (h h') :
    V.map g h = V.map g' h' := by
  subst e
  rfl

/-- The points of the start added to a target. -/
abbrev padTarget (σ : ComposableArrows FinPtd.{u} (n + 2)) (k : FinPtd.{u}) : FinPtd.{u} :=
  FinPtd.of (k.card + (σ.obj 0).card)

/-- The semi-inert map out of the start onto new points of a larger target. -/
abbrev pad (σ : ComposableArrows FinPtd.{u} (n + 2)) (k : FinPtd.{u}) : SemiInertOver σ :=
  ⟨{ left := 0
     right := padTarget σ k
     hom := fun i => some (Fin.natAdd k.card i) },
    fun _ _ h _ => Fin.natAdd_injective _ _ (Option.some.inj h)⟩

/-- A target in the larger one. -/
def padIncl (σ : ComposableArrows FinPtd.{u} (n + 2)) (k : FinPtd.{u}) : k ⟶ padTarget σ k :=
  fun x => some (Fin.castAdd _ x)

/-- The map out of a larger target given on its two parts. -/
def padDesc {k l : FinPtd.{u}} (f : k ⟶ l) (p : σ.obj 0 ⟶ l) : padTarget σ k ⟶ l :=
  fun x => Fin.addCases (motive := fun _ => Option (Fin l.card)) f p x

/-- The map out of a larger target on the old points. -/
theorem padDesc_castAdd {k l : FinPtd.{u}} (f : k ⟶ l) (p : σ.obj 0 ⟶ l) (x : Fin k.card) :
    padDesc f p (Fin.castAdd _ x) = f x :=
  Fin.addCases_left (motive := fun _ => Option (Fin l.card)) x

/-- The map out of a larger target on the new points. -/
theorem padDesc_natAdd {k l : FinPtd.{u}} (f : k ⟶ l) (p : σ.obj 0 ⟶ l)
    (i : Fin (σ.obj 0).card) : padDesc f p (Fin.natAdd k.card i) = p i :=
  Fin.addCases_right (motive := fun _ => Option (Fin l.card)) i

/-- The map out of a larger target restricts to the target. -/
theorem padIncl_desc {k l : FinPtd.{u}} (f : k ⟶ l) (p : σ.obj 0 ⟶ l) :
    padIncl σ k ≫ padDesc f p = f :=
  funext fun x => Fin.addCases_left (motive := fun _ => Option (Fin l.card)) x

/-- The arrow to a map from the map onto the new points at the start. -/
def fromPad (a : SemiInertOver σ) : pad σ a.obj.right ⟶ a :=
  ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := padDesc (𝟙 _) (σ.map (homOfLE (Fin.zero_le (lev a))) ≫ a.obj.hom)
      w := funext fun i =>
        (Fin.addCases_right (motive := fun _ => Option (Fin a.obj.right.card)) i).symm }

/-- The extension at an arrow out of the position `1`. -/
def outOfOne {a b : SemiInertOver σ} (g : a ⟶ b) (ha : lev a = 1) : V.obj a ⟶ V.obj b :=
  eqToHom (V.obj_eq a (Or.inl ha.le)) ≫ F.map (padIncl σ a.obj.right) ≫
    eqToHom (V.obj_eq (pad σ a.obj.right) (Or.inl (Fin.zero_le _))).symm ≫
      V.map (fromPad a ≫ g) (.of_zero rfl (Or.inr rfl))

/-- Two values of `F` between identifications compose. -/
theorem slide {k p l : FinPtd.{u}} {X P Q R : D} (hX : X = F.obj k) (hP : P = F.obj p)
    (hQ : Q = F.obj l) (i : k ⟶ p) (f : p ⟶ l) (r : Q ⟶ R) :
    eqToHom hX ≫ F.map i ≫ eqToHom hP.symm ≫ (eqToHom hP ≫ F.map f ≫ eqToHom hQ.symm) ≫ r =
      eqToHom hX ≫ F.map (i ≫ f) ≫ eqToHom hQ.symm ≫ r := by
  subst hX hP hQ
  simp

/-- **Key identity.**  After an arrow from the start to the position `1` the extension is the
value at the composite. -/
theorem map_outOfOne {a b c : SemiInertOver σ} (g : a ⟶ b) (g' : b ⟶ c) (ha : lev a = 0)
    (hb : lev b = 1) (h₁ h₃) :
    V.map g h₁ ≫ V.outOfOne g' hb = V.map (g ≫ g') h₃ := by
  let e : pad σ a.obj.right ⟶ a := fromPad a
  let e₂ : pad σ a.obj.right ⟶ pad σ b.obj.right := ObjectProperty.homMk
    { left := 𝟙 _
      right := padDesc (g.hom.right ≫ padIncl σ _) (pad σ b.obj.right).obj.hom
      w := funext fun i => by
        refine Eq.trans ?_ (Fin.addCases_right
          (motive := fun _ => Option (Fin (pad σ b.obj.right).obj.right.card)) i).symm
        exact congrFun ((congrArg (· ≫ (pad σ b.obj.right).obj.hom) (σ.map_id 0)).trans
          (Category.id_comp _)) i }
  have hp : σ.map (homOfLE (Fin.zero_le (lev b))) ≫ b.obj.hom =
      (σ.map (homOfLE (Fin.zero_le (lev a))) ≫ a.obj.hom) ≫ g.hom.right := by
    rw [Category.assoc, show σ.map (homOfLE (Fin.zero_le (lev b))) =
        σ.map (homOfLE (Fin.zero_le (lev a))) ≫ σ.map g.hom.left from
          (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _), Category.assoc]
    exact congrArg (_ ≫ ·) g.hom.w
  have hsq : e ≫ g = e₂ ≫ fromPad b := by
    refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun x => ?_))
    induction x using Fin.addCases with
    | left x =>
      refine (congrArg (fun o => Option.bind o g.hom.right) (padDesc_castAdd _ _ x)).trans
        (Eq.trans ?_ (congrArg (fun o => Option.bind o (fromPad b).hom.right)
          (padDesc_castAdd (g.hom.right ≫ padIncl σ _) _ x)).symm)
      change g.hom.right x = ((g.hom.right x).bind fun y => some (Fin.castAdd _ y)).bind _
      rcases g.hom.right x with _ | y
      · rfl
      · exact (padDesc_castAdd _ _ y).symm
    | right i =>
      refine (congrArg (fun o => Option.bind o g.hom.right) (padDesc_natAdd _ _ i)).trans
        (Eq.trans ?_ (congrArg (fun o => Option.bind o (fromPad b).hom.right)
          (padDesc_natAdd (g.hom.right ≫ padIncl σ _) _ i)).symm)
      exact (congrFun hp i).symm.trans (padDesc_natAdd _ _ i).symm
  have hlow : ∀ {x : SemiInertOver σ}, lev x = 0 → lev x ≤ 1 ∨ IsNull x := fun h =>
    Or.inl (h.le.trans (Fin.zero_le _))
  have hz : Misses (lev (pad σ a.obj.right)) (lev c) (lev c) := .of_zero rfl (Or.inr rfl)
  have h₀ : Misses (lev (pad σ a.obj.right)) (lev a) (lev c) := .of_zero rfl (Or.inl ha)
  have h₀' : Misses (lev (pad σ a.obj.right)) (lev (pad σ b.obj.right)) (lev c) :=
    .of_zero rfl (Or.inl rfl)
  have he : V.map (e ≫ g ≫ g') hz = V.map e (.of_zero rfl (Or.inl ha)) ≫ V.map (g ≫ g') h₃ :=
    (V.map_comp e (g ≫ g') h₀ _ _ _).symm
  have he₂ : V.map (e₂ ≫ fromPad b ≫ g') hz =
      V.map e₂ (.of_zero rfl (Or.inl rfl)) ≫
        V.map (fromPad b ≫ g') (.of_zero rfl (Or.inr rfl)) :=
    (V.map_comp e₂ _ h₀' _ _ _).symm
  have key := (he.symm.trans (V.map_congr
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g') hsq).trans (Category.assoc _ _ _)))
    _ _)).trans he₂
  rw [V.map_eq e _ (Or.inl ⟨Fin.zero_le _, ha.le.trans (Fin.zero_le _)⟩) (Or.inl (Fin.zero_le _))
      (hlow ha),
    V.map_eq e₂ _ (Or.inl ⟨Fin.zero_le _, Fin.zero_le _⟩) (Or.inl (Fin.zero_le _))
      (Or.inl (Fin.zero_le _))] at key
  have hX := V.obj_eq a (hlow ha)
  have hP := V.obj_eq (pad σ a.obj.right) (Or.inl (Fin.zero_le _))
  have hB := V.obj_eq b (Or.inl hb.le)
  have hQ := V.obj_eq (pad σ b.obj.right) (Or.inl (Fin.zero_le _))
  have k₂ := ((slide hX hP hX (padIncl σ _) _ (V.map (g ≫ g') h₃)).symm.trans
    (congrArg (fun r => eqToHom hX ≫ F.map (padIncl σ _) ≫ eqToHom hP.symm ≫ r) key)).trans
    (slide hX hP hQ (padIncl σ _) _ _)
  have e₁ : padIncl σ a.obj.right ≫ e.hom.right = 𝟙 a.obj.right := padIncl_desc _ _
  have e₃ : padIncl σ a.obj.right ≫ e₂.hom.right = g.hom.right ≫ padIncl σ b.obj.right :=
    padIncl_desc _ _
  refine (congrArg (· ≫ V.outOfOne g' hb) (V.map_eq g h₁
    (Or.inl ⟨ha.le.trans (Fin.zero_le _), hb.le⟩) (hlow ha) (Or.inl hb.le))).trans ?_
  have k₃ : eqToHom hX ≫ F.map (g.hom.right ≫ padIncl σ b.obj.right) ≫ eqToHom hQ.symm ≫
      V.map (fromPad b ≫ g') (.of_zero rfl (Or.inr rfl)) = V.map (g ≫ g') h₃ :=
    ((congrArg (fun j => eqToHom hX ≫ F.map j ≫ eqToHom hQ.symm ≫ _) e₃).symm.trans
      k₂.symm).trans ((congrArg (fun j => eqToHom hX ≫ F.map j ≫ eqToHom hX.symm ≫ _) e₁).trans
        (by simp))
  refine Eq.trans ?_ k₃
  rw [outOfOne, F.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- An arrow that does not start at the position `1` misses one. -/
theorem misses_of_ne_one {a b : SemiInertOver σ} (g : a ⟶ b) (ha : lev a ≠ 1) :
    Misses (lev a) (lev b) (lev b) := by
  rcases eq_or_ne (lev b) 1 with e | e
  · refine .of_zero ?_ (Or.inr rfl)
    have h : lev a ≤ 1 := (leOfHom g.hom.left).trans_eq e
    have h' : (lev a : ℕ) ≤ 1 := h
    have ha' : (lev a : ℕ) ≠ 1 := fun e => ha (Fin.ext e)
    exact Fin.ext (by change (lev a : ℕ) = 0; omega)
  · exact .of_one ha e e

/-- The extension at an arrow. -/
def extMap {a b : SemiInertOver σ} (g : a ⟶ b) : V.obj a ⟶ V.obj b :=
  if ha : lev a = 1 then V.outOfOne g ha else V.map g (misses_of_ne_one g ha)

/-- The extension agrees with the values. -/
theorem extMap_of_misses {a b : SemiInertOver σ} (g : a ⟶ b) (h) :
    V.extMap g = V.map g h := by
  rw [extMap]
  split_ifs with ha
  · have h₀ : Misses (lev (pad σ a.obj.right)) (lev a) (lev b) := by
      obtain ⟨t, t₀, ta, tb, -⟩ := h
      exact ⟨t, t₀, t₀, ta, tb⟩
    rw [outOfOne, ← V.map_comp (fromPad a) g h₀ (.of_low (Fin.zero_le _) ha.le) h
        (.of_zero rfl (Or.inr rfl)), V.map_eq (fromPad a) _ (Or.inl ⟨Fin.zero_le _, ha.le⟩)
        (Or.inl (Fin.zero_le _)) (Or.inl ha.le), slide (hQ := V.obj_eq a (Or.inl ha.le))]
    exact (congrArg (fun j => _ ≫ F.map j ≫ _) (padIncl_desc _ _)).trans (by simp)
  · rfl

/-- The extension respects composition. -/
theorem extMap_comp {a b c : SemiInertOver σ} (g : a ⟶ b) (g' : b ⟶ c) :
    V.extMap (g ≫ g') = V.extMap g ≫ V.extMap g' := by
  have hab := leOfHom g.hom.left
  have hbc := leOfHom g'.hom.left
  have hlast : ∀ {x y : Fin (n + 3)}, x ≤ y → x ≠ 1 → y = 1 → x = 0 := fun {x y} h hx e =>
    Fin.ext (by
      subst e
      have h' : (x : ℕ) ≤ 1 := h
      have hx' : (x : ℕ) ≠ 1 := fun e => hx (Fin.ext e)
      change (x : ℕ) = 0
      omega)
  by_cases ha : lev a = 1
  · rw [extMap, dif_pos ha, extMap, dif_pos ha, outOfOne, outOfOne]
    simp only [Category.assoc]
    congr 3
    rw [extMap]
    split_ifs with hb
    · refine (Eq.trans ?_ (V.map_outOfOne (fromPad a ≫ g) g' rfl hb _
        (.of_zero rfl (Or.inr rfl))).symm)
      exact V.map_congr (Category.assoc _ _ _).symm _ _
    · refine Eq.trans ?_ (V.map_comp (fromPad a ≫ g) g' ?_ _ _
        (.of_zero rfl (Or.inr rfl))).symm
      · exact V.map_congr (Category.assoc _ _ _).symm _ _
      · exact .of_one (fun e => absurd (congrArg Fin.val e) (by simp)) hb fun hc => (ne_of_gt
          (lt_of_le_of_ne (ha.symm.le.trans hab) (Ne.symm hb))) (le_antisymm (hbc.trans hc.le)
            (ha.symm.le.trans hab))
  · rw [extMap, dif_neg ha, extMap, dif_neg ha, extMap]
    split_ifs with hb
    · exact (V.map_outOfOne g g' (hlast hab ha hb) hb _ _).symm
    · refine (V.map_comp g g' ?_ _ _ _).symm
      rcases eq_or_ne (lev c) 1 with hc | hc
      · have hb' := hlast hbc hb hc
        exact .of_zero (le_antisymm (hab.trans hb'.le) (Fin.zero_le _)) (Or.inl hb')
      · exact .of_one ha hb hc

/-- **The extension** of horn data to all semi-inert maps over the chain. -/
def extend : SemiInertOver σ ⥤ D where
  obj := V.obj
  map := V.extMap
  map_id a := by
    obtain ⟨t, ht₀, ht⟩ : ∃ t : Fin (n + 3), t ≠ 0 ∧ t ≠ lev a := by
      by_cases h : lev a = 1
      · exact ⟨Fin.last (n + 2), Fin.last_pos.ne', by rw [h]; exact Fin.one_lt_last.ne'⟩
      · exact ⟨1, by simp, Ne.symm h⟩
    exact (V.extMap_of_misses _ ⟨t, ht₀, ht, ht, ht⟩).trans (V.map_id a _)
  map_comp := V.extMap_comp

/-- At null maps and at maps at positions at most `1` the extension is given by `F`. -/
theorem extend_map_eq {a b : SemiInertOver σ} (g : a ⟶ b)
    (h : lev a ≤ 1 ∧ lev b ≤ 1 ∨ IsNull a ∧ IsNull b) (ha hb) :
    V.extMap g = eqToHom (V.obj_eq a ha) ≫ F.map g.hom.right ≫ eqToHom (V.obj_eq b hb).symm := by
  by_cases h1 : lev a = 1
  · rcases eq_or_ne (lev b) 1 with h2 | h2
    · rw [V.extMap_of_misses g (.of_low h1.le h2.le), V.map_eq g _ h ha hb]
    rcases h with h | ⟨na, nb⟩
    · exact absurd (le_antisymm h.2 (h1.symm.le.trans (leOfHom g.hom.left))) h2
    let a₀ : SemiInertOver σ :=
      ⟨{ left := 0, right := a.obj.right, hom := fun _ => none }, fun _ _ _ h => absurd rfl h⟩
    let w : pad σ a.obj.right ⟶ a₀ := ObjectProperty.homMk
      { left := 𝟙 _
        right := padDesc (𝟙 _) fun _ => none
        w := funext fun i => ((congrFun ((congrArg (· ≫ a₀.obj.hom) (σ.map_id 0)).trans
          (Category.id_comp _)) i).trans (padDesc_natAdd _ _ i).symm) }
    let v : a₀ ⟶ b := ObjectProperty.homMk
      { left := homOfLE (Fin.zero_le _)
        right := g.hom.right
        w := funext fun i => by
          change (σ.map _ i).bind b.obj.hom = none
          cases σ.map _ i with
          | none => rfl
          | some x => exact nb x }
    have n₀ : IsNull a₀ := fun _ => rfl
    have hp : σ.map (homOfLE (Fin.zero_le (lev a))) ≫ a.obj.hom = fun _ => none := funext fun i => by
      change (σ.map _ i).bind a.obj.hom = none
      cases σ.map _ i with
      | none => rfl
      | some x => exact na x
    have e : fromPad a ≫ g = w ≫ v := ObjectProperty.hom_ext _ (CommaMorphism.ext
      (Subsingleton.elim _ _) (congrArg (fun p => padDesc (𝟙 _) p ≫ g.hom.right) hp))
    rw [extMap, dif_pos h1, outOfOne, V.map_congr e _ (.of_zero rfl (Or.inr rfl)),
      ← V.map_comp w v (.of_zero rfl (Or.inl rfl)) (.of_zero rfl (Or.inl rfl))
        (.of_zero rfl (Or.inr rfl)) (.of_zero rfl (Or.inr rfl)),
      V.map_eq w _ (Or.inl ⟨Fin.zero_le _, Fin.zero_le _⟩) (Or.inl (Fin.zero_le _))
        (Or.inr n₀), slide (hQ := V.obj_eq a₀ (Or.inr n₀)), V.map_eq v _ (Or.inr ⟨n₀, nb⟩) (Or.inr n₀) hb]
    rw [show padIncl σ a.obj.right ≫ w.hom.right = 𝟙 _ from padIncl_desc (𝟙 a.obj.right) fun _ => none]
    simp [v]
  · rw [extMap, dif_neg h1]
    exact V.map_eq g _ h ha hb

/-- The extension lies over the targets if the values do. -/
theorem extend_comp {Q : D ⥤ FinPtd.{u}} (hF : F ⋙ Q = 𝟭 _)
    (hobj : ∀ a, Q.obj (V.obj a) = a.obj.right)
    (hmap : ∀ {a b : SemiInertOver σ} (g : a ⟶ b) (h),
      Q.map (V.map g h) = eqToHom (hobj a) ≫ g.hom.right ≫ eqToHom (hobj b).symm) :
    V.extend ⋙ Q = ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u}) := by
  refine CategoryTheory.Functor.ext hobj fun a b g => ?_
  change Q.map (V.extMap g) = _
  rw [extMap]
  split_ifs with ha
  · rw [outOfOne]
    simp only [Functor.map_comp, eqToHom_map]
    rw [show Q.map (F.map (padIncl σ a.obj.right)) = eqToHom (Functor.congr_obj hF _) ≫
      padIncl σ a.obj.right ≫ eqToHom (Functor.congr_obj hF _).symm from
        Functor.congr_hom hF (padIncl σ a.obj.right), hmap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom (hobj a) ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eqToHom (hobj b).symm) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g.hom.right) (padIncl_desc _ _)).trans (Category.id_comp _)))))
  · exact hmap g _

end HornData

end SemiInertOver

namespace SemiInertOver

open commutativeModules

variable {N : ℕ} (σ : ComposableArrows FinPtd.{u} (N + 2))

/-- The chains of semi-inert maps over the horn at the vertex `0`. -/
abbrev zeroHornPart : (nerve (SemiInertOver σ)).Subcomplex :=
  (Λ[N + 2, 0] : (Δ[N + 2] : SSet.{u}).Subcomplex).preimage (toSimplex σ)

/-- The map to the horn. -/
def toZeroHorn : (zeroHornPart σ : SSet.{u}) ⟶ (Λ[N + 2, 0] : SSet.{u}) :=
  Subcomplex.lift ((zeroHornPart σ).ι ≫ toSimplex σ) (by rintro m - ⟨z, rfl⟩; exact z.2)

variable {σ}

/-- A chain that misses a position other than `0` lies over the horn. -/
theorem mem_zeroHornPart {m : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertOver σ)).obj m)
    (t : Fin (N + 3)) (ht : t ≠ 0)
    (h : ∀ i, lev ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj i) ≠ t) :
    z ∈ (zeroHornPart σ).obj m :=
  (Set.ne_univ_iff_exists_notMem _).2 ⟨t, fun hh => hh.elim (fun ⟨i, hi⟩ => h i hi) ht⟩

/-- Every map misses a position other than `0`. -/
theorem exists_ne_lev (a : SemiInertOver σ) : ∃ t : Fin (N + 3), t ≠ 0 ∧ lev a ≠ t := by
  by_cases h : lev a = 1
  · exact ⟨Fin.last (N + 2), Fin.last_pos.ne', h ▸ Fin.one_lt_last.ne⟩
  · exact ⟨1, by simp, h⟩

/-- A vertex over the horn. -/
abbrev hornVertex (a : SemiInertOver σ) : (zeroHornPart σ : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm a, by
    obtain ⟨t, ht, hta⟩ := exists_ne_lev a
    exact mem_zeroHornPart _ t ht fun _ => hta⟩

/-- An edge over the horn. -/
def hornEdge {a b : SemiInertOver σ} (f : a ⟶ b) (h : Misses (lev a) (lev b) (lev b)) :
    Edge (hornVertex a) (hornVertex b) :=
  Edge.mk ⟨(nerve.edgeMk f).edge, by
    obtain ⟨t, ht, hta, htb, -⟩ := h
    refine mem_zeroHornPart _ t ht fun i => ?_
    fin_cases i
    · exact hta.symm
    · exact htb.symm⟩ (Subtype.ext (nerve.edgeMk f).src_eq) (Subtype.ext (nerve.edgeMk f).tgt_eq)

variable {D : Type u} [Category.{0} D] {q : nerve D ⟶ NFin.{u}}
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (σ₁ : (Λ[N + 2, 0] : SSet.{u}) ⟶ commutativeModules q)
  (hchain : σ₁ ≫ toFinPointed q = Λ[N + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ)

/-- The values of a horn of modules on the chains over it. -/
noncomputable def hornValues : (zeroHornPart σ : SSet.{u}) ⟶ nerve D :=
  valueMap q (toZeroHorn σ ≫ σ₁) ((zeroHornPart σ).ι ≫ nerveMap (toArrows σ))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) ((toZeroHorn σ).app m z) :).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toSimplex_comp_yonedaEquiv_symm σ) m)
          z.1 :))

variable (halg : σ₁ ≫ toAlgebras q = SSet.const A) {g : NFin.{u} _⦋1⦌}
  (hd : σ₁.app _ (hornInitialEdge N) = ((regularAlgebra q A).app _ g).1)

include halg hd in
/-- Over the initial edge and at null maps the values are those of the algebra at the targets. -/
theorem hornValues_eq {m : SimplexCategoryᵒᵖ} (z : (zeroHornPart σ : SSet.{u}).obj m)
    (h : (∀ t, lev ((z.1 : ComposableArrows (SemiInertOver σ) m.unop.len).obj t) ≤ 1) ∨
      ∀ t, IsNull ((z.1 : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) :
    (hornValues σ₁ hchain).app m z = (target σ ≫ algebraSection q A).app m z.1 := by
  rcases h with h | h
  · let α : m.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun t => ⟨(lev ((z.1 : ComposableArrows (SemiInertOver σ) m.unop.len).obj t) : ℕ),
        Nat.lt_succ_of_le (h t)⟩, fun t t' ht =>
          leOfHom ((z.1 : ComposableArrows (SemiInertOver σ) m.unop.len).map (homOfLE ht)).hom.left⟩
    have hs : (toZeroHorn σ).app m z =
        (Λ[N + 2, 0] : SSet.{u}).map α.op (hornInitialEdge N) := by
      refine Subtype.ext (stdSimplex.ext _ _ fun t => Fin.ext ?_)
      change _ = ((![(0 : Fin (N + 3)), 1] (α.toOrderHom t)) : ℕ)
      have key : ∀ y : Fin 2, (y : ℕ) = ((![(0 : Fin (N + 3)), 1] y) : ℕ) := by
        intro y; fin_cases y <;> rfl
      exact key (α.toOrderHom t)
    have hx : σ₁.app m ((toZeroHorn σ).app m z) =
        ((regularAlgebra q A).app m (NFin.{u}.map α.op g)).1 := by
      rw [hs]
      refine (NatTrans.naturality_apply σ₁ α.op _).trans ?_
      rw [hd]
      exact congrArg Subtype.val (NatTrans.naturality_apply (regularAlgebra q A) α.op g).symm
    have hb : (toFinPointed q).app m (σ₁.app m ((toZeroHorn σ).app m z)) =
        semiInertArrows.source.app m ((nerveMap (toArrows σ)).app m z.1) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) ((toZeroHorn σ).app m z) :).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toSimplex_comp_yonedaEquiv_symm σ) m)
          z.1 :)
    change value (σ₁.app m ((toZeroHorn σ).app m z)) ((nerveMap (toArrows σ)).app m z.1) hb = _
    rw [value_congr hx rfl hb]
    rfl
  · have hn : (nerveMap (toArrows σ)).app m z.1 ∈ semiInertArrows.null.obj m := h
    refine (value_of_mem_null (σ₁.app m ((toZeroHorn σ).app m z))
      ((nerveMap (toArrows σ)).app m z.1) hn _).trans ?_
    have ha : (toAlgebras q).app m (σ₁.app m ((toZeroHorn σ).app m z)) =
        (SSet.const A : (Λ[N + 2, 0] : SSet.{u}) ⟶ _).app m ((toZeroHorn σ).app m z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app halg m) ((toZeroHorn σ).app m z)
    rw [ha]
    rfl

include halg hd in
/-- The values of the edges are given by the functor of the algebra. -/
theorem hornValues_edge {a b : SemiInertOver σ} (f : a ⟶ b) (h)
    (h' : lev a ≤ 1 ∧ lev b ≤ 1 ∨ IsNull a ∧ IsNull b) :
    (hornValues σ₁ hchain).app _ (hornEdge f h).edge = ComposableArrows.mk₁
      ((functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A)).map f.hom.right) := by
  refine (hornValues_eq σ₁ hchain halg hd _ (h'.imp (fun h'' i => ?_) (fun h'' i => ?_))).trans ?_
  · fin_cases i
    exacts [h''.1, h''.2]
  · fin_cases i
    exacts [h''.1, h''.2]
  refine (congrArg ((algebraSection q A).app _) (nerveMap_app_mk₁ _ f)).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (nerveMap_functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A)).symm _) _).trans
      (nerveMap_app_mk₁ _ _)

include halg hd in
/-- The horn data of a horn of modules. -/
theorem exists_hornData :
    ∃ data : HornData σ (functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A)),
      ∀ {a b : SemiInertOver σ} (f : a ⟶ b) (h), (hornValues σ₁ hchain).app _ (hornEdge f h).edge =
        ComposableArrows.mk₁ (data.map f h) := by
  let V := hornValues σ₁ hchain
  have hm : ∀ {a b : SemiInertOver σ} (f : a ⟶ b) (h), V.app _ (hornEdge f h).edge =
      ComposableArrows.mk₁ (nerve.homEquiv ((hornEdge f h).map V)) := fun f h =>
    ((nerve.mk₁_homEquiv_apply ((hornEdge f h).map V)).trans (ComposableArrows.mk₁_hom _)).symm
  refine ⟨
    { obj := fun a => nerveEquiv (V.app _ (hornVertex a))
      map := fun f h => nerve.homEquiv ((hornEdge f h).map V)
      map_id := fun a h => by
        have e : hornEdge (𝟙 a) h = Edge.id (hornVertex a) :=
          Edge.ext (Subtype.ext (congrArg Edge.edge (nerve.edgeMk_id a)))
        rw [e, Edge.map_id]
        exact nerve.homEquiv_id _
      map_comp := fun {a b c} f f' h h₁ h₂ h₃ => by
        obtain ⟨t, ht, hta, htb, htc⟩ := h
        let cs' : Edge.CompStruct (hornEdge f h₁) (hornEdge f' h₂) (hornEdge (f ≫ f') h₃) :=
          Edge.CompStruct.mk ⟨ComposableArrows.mk₂ f f', mem_zeroHornPart _ t ht fun i => by
            fin_cases i
            exacts [hta.symm, htb.symm, htc.symm]⟩
            (Subtype.ext (nerve.δ₂_mk₂_eq f f')) (Subtype.ext (nerve.δ₀_mk₂_eq f f'))
            (Subtype.ext (nerve.δ₁_mk₂_eq f f'))
        exact nerve.homEquiv_comp (cs'.map V)
      obj_eq := fun a h => congrArg nerveEquiv ((hornValues_eq σ₁ hchain halg hd (hornVertex a)
        (h.imp (fun h' _ => h') (fun h' _ => h'))).trans (congrArg ((algebraSection q A).app _)
          (ComposableArrows.ext₀ rfl)))
      map_eq := fun {a b} f h h' ha hb =>
        ((mk₁_eq_mk₁_iff _ _).1 ((hm f h).symm.trans
          (hornValues_edge σ₁ hchain halg hd f h h'))).2.2 }, fun f h => hm f h⟩

include hchain halg in
/-- A module simplex with the values of a horn on the chains over it restricts to the horn. -/
theorem map_ofNerve_eq (G : nerve (SemiInertOver σ) ⟶ nerve D) (hinert : IsInertPreserving σ q G)
    (hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (algebraPart (SSet.const A)).app m z)
    (hG : (zeroHornPart σ).ι ≫ G = hornValues σ₁ hchain) {m : SimplexCategoryᵒᵖ}
    (t : (Λ[N + 2, 0] : SSet.{u}).obj m) :
    (commutativeModules q).map (stdSimplex.objEquiv t.1).op
      (CommutativeModuleSimplex.ofNerve (SSet.const A) G hinert hnull) = σ₁.app m t := by
  let Y : (commutativeModules q).obj (op ⦋N + 2⦌) :=
    CommutativeModuleSimplex.ofNerve (SSet.const A) G hinert hnull
  have e₁ : (stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)) = t.1 := stdSimplex.ext _ _ fun _ ↦ rfl
  refine eq_of_value_eq ?_ ?_ fun k α s hx hy ↦ ?_
  · exact (congrArg ((SSet.yonedaEquiv.symm σ : Δ[N + 2] ⟶ NFin.{u}).app m) e₁).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) t :).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) t :).symm
  · let β : op ⦋N + 2⦌ ⟶ k := (stdSimplex.objEquiv t.1).op ≫ α
    let t' := (Λ[N + 2, 0] : SSet.{u}).map α t
    have eY : (commutativeModules q).map α
        ((commutativeModules q).map (stdSimplex.objEquiv t.1).op Y) =
          (commutativeModules q).map β Y := (Functor.map_comp_apply _ _ _ _).symm
    obtain ⟨h₁, e⟩ := value_map_eq (CommutativeModuleSimplex.ofNerve (SSet.const A) G hinert hnull) β s (eY ▸ hx)
    have e₀ : (stdSimplex.map β.unop).app k (stdSimplex.objEquiv.symm (𝟙 k.unop)) = t'.1 :=
      stdSimplex.ext _ _ fun _ ↦ rfl
    let p : (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[N + 2] ⟶ NFin.{u})
        semiInertArrows.source : SSet.{u}).obj k := ⟨(_, s), h₁⟩
    let z := (ofDomain σ).app k p
    have ez : (toSimplex σ).app k z = t'.1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toSimplex σ) k)
        p).trans e₀
    have hz : z ∈ (zeroHornPart σ).obj k := (congrArg (· ∈ _) ez).mpr t'.2
    have ez' : (toZeroHorn σ).app k ⟨z, hz⟩ = t' := Subtype.ext ez
    have es₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toArrows σ) k) p
    have es : (nerveMap (toArrows σ)).app k z = s := by
      exact es₁
    have eV : G.app k z = (hornValues σ₁ hchain).app k ⟨z, hz⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hG k) ⟨z, hz⟩
    have eM : (CommutativeModuleSimplex.ofNerve (SSet.const A) G hinert hnull).map.app k p =
        G.app k z := rfl
    refine (value_congr eY rfl hx).trans ?_
    refine e.trans ?_
    refine eM.trans ?_
    refine eV.trans ?_
    have ex : σ₁.app k ((toZeroHorn σ).app k ⟨z, hz⟩) =
        (commutativeModules q).map α (σ₁.app _ t) :=
      (congrArg (σ₁.app k) ez').trans (NatTrans.naturality_apply σ₁ α t)
    exact value_congr ex es _

end SemiInertOver

open commutativeModules

/-- **In a nerve the algebra is coCartesian.**  If the target is the nerve of a category, the
algebra `A` in the modules over `A` sends every edge of pointed finite sets to a coCartesian
edge. -/
theorem isCoCartesianEdge_regularAlgebra {D : Type u} [Category.{0} D] (q : nerve D ⟶ NFin.{u})
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) (g : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) ((regularAlgebra q A).app _ g) := by
  intro N σ₀ τ hσ₀ hd
  let σ : ComposableArrows FinPtd.{u} (N + 2) := SSet.yonedaEquiv τ
  have hτ : SSet.yonedaEquiv.symm σ = τ := Equiv.symm_apply_apply _ τ
  let arr : nerve (SemiInertOver σ) ⟶ semiInertArrows.{u} := nerveMap (SemiInertOver.toArrows σ)
  let P := SemiInertOver.zeroHornPart σ
  let σ₁ : (Λ[N + 2, 0] : SSet.{u}) ⟶ commutativeModules q := σ₀ ≫ (commutativeModulesOver q A).ι
  have hchain : σ₁ ≫ toFinPointed q = Λ[N + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ := by
    rw [hτ, ← hσ₀]
    rfl
  have halg : σ₁ ≫ toAlgebras q = SSet.const A := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let toH := SemiInertOver.toZeroHorn σ
  let V := SemiInertOver.hornValues σ₁ hchain
  obtain ⟨data, hone⟩ := SemiInertOver.exists_hornData σ₁ hchain halg (congrArg Subtype.val hd)
  let F : FinPtd.{u} ⥤ D := functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A)
  let Q : D ⥤ FinPtd.{u} := functorOfNerveMap (D := FinPtd.{u}) q
  let Φ : nerve (SemiInertOver σ) ⟶ nerve D := SemiInertOver.target σ ≫ algebraSection q A
  let G : nerve (SemiInertOver σ) ⟶ nerve D := nerveMap data.extend
  have hG : P.ι ≫ G = V := hom_ext_of_app_one fun ⟨e, he⟩ => by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).1 he
    have h : SemiInertOver.Misses (SemiInertOver.lev a) (SemiInertOver.lev b)
        (SemiInertOver.lev b) :=
      ⟨t, fun h => ht (Or.inr h), fun h => ht (Or.inl ⟨0, h.symm⟩), fun h => ht (Or.inl ⟨1, h.symm⟩),
        fun h => ht (Or.inl ⟨1, h.symm⟩)⟩
    refine (nerveMap_app_mk₁ data.extend f).trans ?_
    exact (congrArg ComposableArrows.mk₁ (data.extMap_of_misses f h)).trans (hone f h).symm
  have hQ : nerveMap Q = q := nerveMap_functorOfNerveMap (D := FinPtd.{u}) q
  have hFQ : F ⋙ Q = 𝟭 _ := NerveCone.nerveMap_injective (by
    change nerveMap F ≫ nerveMap Q = _
    exact (congrArg₂ (· ≫ ·) (nerveMap_functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A))
      hQ).trans (isOperadMap_algebraSection q A).1)
  have hVq : ∀ {m : SimplexCategoryᵒᵖ} (z : (P : SSet.{u}).obj m),
      (nerveMap Q).app m (G.app m z.1) = (SemiInertOver.target σ).app m z.1 := fun {m} z => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hQ m) _).trans ?_
    refine (congrArg (q.app m) (ConcreteCategory.congr_hom (NatTrans.congr_app hG m) z)).trans ?_
    exact app_value _ _ _
  have hGq : G ≫ q = SemiInertOver.target σ := by
    have hobj : ∀ a, Q.obj (data.obj a) = a.obj.right := fun a =>
      congrArg nerveEquiv (hVq (SemiInertOver.hornVertex a))
    have hmap : ∀ {a b : SemiInertOver σ} (f : a ⟶ b) (h),
        Q.map (data.map f h) = eqToHom (hobj a) ≫ f.hom.right ≫ eqToHom (hobj b).symm := fun f h =>
      ((mk₁_eq_mk₁_iff _ _).1 (((nerveMap_app_mk₁ Q (data.map f h)).symm.trans
        (congrArg ((nerveMap Q).app _) ((congrArg ComposableArrows.mk₁
          (data.extMap_of_misses f h)).symm.trans (nerveMap_app_mk₁ data.extend f).symm))).trans
        ((hVq (SemiInertOver.hornEdge f h).edge).trans (nerveMap_app_mk₁ _ f)))).2.2
    have e := data.extend_comp hFQ hobj hmap
    change nerveMap data.extend ≫ q = _
    exact (congrArg (nerveMap data.extend ≫ ·) hQ).symm.trans (congrArg nerveMap e)
  have hGnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, SemiInertOver.IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (SemiInertOver.algebraPart (SSet.const A)).app m z := by
    let Nl := semiInertArrows.null.preimage arr
    have key : Nl.ι ≫ G = Nl.ι ≫ Φ := hom_ext_of_app_one fun ⟨e, he⟩ => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      refine (nerveMap_app_mk₁ data.extend f).trans ((congrArg ComposableArrows.mk₁
        (data.extend_map_eq f (Or.inr ⟨he 0, he 1⟩) (Or.inr (he 0)) (Or.inr (he 1)))).trans ?_)
      refine ((mk₁_eq_mk₁_iff _ (F.map f.hom.right)).2 ⟨data.obj_eq a (Or.inr (he 0)),
        data.obj_eq b (Or.inr (he 1)), rfl⟩).trans ?_
      refine ((nerveMap_app_mk₁ F f.hom.right).symm.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (nerveMap_functorOfNerveMap (J := FinPtd.{u}) (algebraSection q A)) _)
          _)).trans ?_
      exact congrArg ((algebraSection q A).app _)
        (nerveMap_app_mk₁ (ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u})) f).symm
    exact fun m z hz => ConcreteCategory.congr_hom (NatTrans.congr_app key m) ⟨z, hz⟩
  have hinert : SemiInertOver.IsInertPreserving σ q G := by
    refine ⟨hGq, fun a b f hlev hf => ?_⟩
    obtain ⟨t, ht, hta⟩ : ∃ t : Fin (N + 3), t ≠ 0 ∧ t ≠ SemiInertOver.lev a := by
      by_cases h : SemiInertOver.lev a = 1
      · exact ⟨Fin.last (N + 2), Fin.last_pos.ne', h ▸ Fin.one_lt_last.ne'⟩
      · exact ⟨1, by simp, Ne.symm h⟩
    let z := (SemiInertOver.hornEdge f ⟨t, ht, hta, hlev ▸ hta, hlev ▸ hta⟩).edge
    have e : G.app _ (nerve.edgeMk f).edge = V.app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hG _) z
    rw [e]
    have ex : (toH ≫ σ₁).app _ z = (commutativeModules q).σ 0 (σ₁.app _ (toH.app _ (SemiInertOver.hornVertex a))) := by
      refine (congrArg (σ₁.app _) (?_ : toH.app _ z = _)).trans
        (NatTrans.naturality_apply σ₁ _ (toH.app _ (SemiInertOver.hornVertex a)))
      refine Subtype.ext (stdSimplex.ext _ _ fun i => ?_)
      fin_cases i
      · rfl
      · exact hlev.symm
    change IsCoCartesianEdge q (value _ _ _)
    refine (congrArg (IsCoCartesianEdge q) (value_congr ex rfl _)).mpr
      (isCoCartesianEdge_value _ _ ?_ _)
    exact hf
  let Y : (commutativeModules q).obj (op ⦋N + 2⦌) :=
    CommutativeModuleSimplex.ofNerve (SSet.const A) G hinert hGnull
  have hY₁ : (toAlgebras q).app _ Y = SSet.yonedaEquiv (SSet.const A) := rfl
  refine ⟨Subcomplex.lift (SSet.yonedaEquiv.symm Y) (range_le_fibre _ _ _
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((toAlgebras q).app _) (Equiv.apply_symm_apply _ _)).trans hY₁)))), ?_, ?_⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
    exact SemiInertOver.map_ofNerve_eq σ₁ hchain halg G hinert hGnull hG t
  · rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg ((toFinPointed q).app _) (Equiv.apply_symm_apply _ Y)).trans ?_
    exact Equiv.apply_symm_apply (SSet.yonedaEquiv (X := NFin.{u}) (n := ⦋N + 2⦌)) σ

end InfinityCat
