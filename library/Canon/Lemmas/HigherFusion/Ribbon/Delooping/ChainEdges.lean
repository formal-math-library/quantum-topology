import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Chain
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Pi.Basic

/-!
# A chain is the sequence of its edges

A morphism of chains is determined by its values on the steps of the ordinal, every family of
values extends, and by the coherence theorem every sequence of objects is that of the steps of a
chain of bracketed products.  So the category of chains of length `n` is the `n`-th power of the
monoidal category, and a chain over a sum of two ordinals is a pair of chains.

## Main definitions

* `HigherFusion.Chain.edges M n`: the objects over the steps.

## Main results

* `HigherFusion.Chain.isEquivalence_edges`: it is an equivalence.
* `HigherFusion.Chain.isEquivalence_split`: chains over a sum are pairs of chains.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace HigherFusion.Chain

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- The objects over the steps. -/
def edges (n : SimplexCategory) : Chain M n ⥤ (Fin n.len → M) where
  obj X i := X.obj (Fin.castSucc_le_succ i)
  map f i := f.app (Fin.castSucc_le_succ i)

variable {M} {n : SimplexCategory} {X Y : Chain M n}

/-- Morphisms with the same values on the steps agree. -/
theorem app_eq_of_edges {f g : X ⟶ Y}
    (h : ∀ r, f.app (Fin.castSucc_le_succ r) = g.app (Fin.castSucc_le_succ r))
    {i j : Fin (n.len + 1)} (hij : i ≤ j) : f.app hij = g.app hij := by
  have hu : ∀ i, f.app (le_refl i) = g.app (le_refl i) := fun i =>
    (cancel_epi (X.unit i).hom).1 ((f.unit_app i).trans (g.unit_app i).symm)
  induction j using Fin.induction generalizing i with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    exact hu _
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hu _
    · have hi : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
      refine (cancel_epi (X.mul hi (Fin.castSucc_le_succ j)).hom).1 ?_
      rw [f.mul_app hi (Fin.castSucc_le_succ j), g.mul_app hi (Fin.castSucc_le_succ j), ih hi, h j]

section Lift

variable (f : ∀ r : Fin n.len, X.obj (Fin.castSucc_le_succ r) ⟶ Y.obj (Fin.castSucc_le_succ r))

/-- The value over an interval of the morphism with given values on the steps, by recursion on
the upper end. -/
def liftApp : ∀ (j i : Fin (n.len + 1)) (h : i ≤ j), X.obj h ⟶ Y.obj h :=
  Fin.induction
    (fun i h => by
      obtain rfl : i = 0 := le_antisymm h (Fin.zero_le i)
      exact (X.unit 0).inv ≫ (Y.unit 0).hom)
    fun j ih i h =>
      if h' : i ≤ j.castSucc then
        (X.mul h' (Fin.castSucc_le_succ j)).inv ≫ (ih i h' ⊗ₘ f j) ≫
          (Y.mul h' (Fin.castSucc_le_succ j)).hom
      else by
        obtain rfl : i = j.succ :=
          le_antisymm h (not_lt.1 fun hlt => h' (Fin.le_castSucc_iff.2 hlt))
        exact (X.unit _).inv ≫ (Y.unit _).hom

/-- It commutes with the units. -/
theorem unit_liftApp (i : Fin (n.len + 1)) :
    (X.unit i).hom ≫ liftApp f i i le_rfl = (Y.unit i).hom := by
  cases i using Fin.cases with
  | zero => exact (X.unit 0).hom_inv_id_assoc _
  | succ j =>
    rw [liftApp, Fin.induction_succ,
      dif_neg fun h => absurd h (not_le.2 (Fin.castSucc_lt_succ (i := j)))]
    exact (X.unit j.succ).hom_inv_id_assoc _

/-- It is multiplicative at a last step. -/
theorem mul_step_liftApp {j : Fin n.len} {i : Fin (n.len + 1)} (h : i ≤ j.castSucc) :
    (X.mul h (Fin.castSucc_le_succ j)).hom ≫
        liftApp f j.succ i (h.trans (Fin.castSucc_le_succ j)) =
      (liftApp f j.castSucc i h ⊗ₘ f j) ≫ (Y.mul h (Fin.castSucc_le_succ j)).hom := by
  conv_lhs => rw [liftApp, Fin.induction_succ, dif_pos h]
  exact (X.mul h (Fin.castSucc_le_succ j)).hom_inv_id_assoc _

/-- Its value on a step is the given one. -/
theorem liftApp_step (r : Fin n.len) :
    liftApp f r.succ r.castSucc (Fin.castSucc_le_succ r) = f r := by
  refine (cancel_epi (X.mul le_rfl (Fin.castSucc_le_succ r)).hom).1
    ((cancel_epi ((X.unit r.castSucc).hom ▷ X.obj (Fin.castSucc_le_succ r))).1 ?_)
  rw [mul_step_liftApp, reassoc_of% (X.left_unit (Fin.castSucc_le_succ r)),
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, unit_liftApp, Category.id_comp,
    MonoidalCategory.tensorHom_def', Category.assoc, Y.left_unit, leftUnitor_naturality]

/-- It is multiplicative at adjacent intervals. -/
theorem mul_liftApp {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) :
    (X.mul h h').hom ≫ liftApp f k i (h.trans h') =
      (liftApp f j i h ⊗ₘ liftApp f k j h') ≫ (Y.mul h h').hom := by
  have hlast : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j),
      (X.mul h le_rfl).hom ≫ liftApp f j i h =
        (liftApp f j i h ⊗ₘ liftApp f j j le_rfl) ≫ (Y.mul h le_rfl).hom := fun {i j} h => by
    refine (cancel_epi (X.obj h ◁ (X.unit j).hom)).1 ?_
    rw [reassoc_of% (X.right_unit h), ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, unit_liftApp, MonoidalCategory.tensorHom_def, Category.assoc,
      Y.right_unit, rightUnitor_naturality]
  induction k using Fin.induction generalizing i j with
  | zero =>
    obtain rfl : j = 0 := le_antisymm h' (Fin.zero_le j)
    exact hlast h
  | succ k ih =>
    rcases eq_or_lt_of_le h' with rfl | hlt
    · exact hlast h
    · have hj : j ≤ k.castSucc := Fin.le_castSucc_iff.2 hlt
      refine (cancel_epi (X.obj h ◁ (X.mul hj (Fin.castSucc_le_succ k)).hom)).1 ?_
      have hX := X.assoc h hj (Fin.castSucc_le_succ k)
      have hY := Y.assoc h hj (Fin.castSucc_le_succ k)
      rw [← Iso.inv_comp_eq] at hX hY
      rw [← reassoc_of% hX, mul_step_liftApp f (h.trans hj),
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        mul_step_liftApp f hj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ih h hj,
        Category.id_comp, ← Category.comp_id (liftApp f j i h), ← tensorHom_comp_tensorHom,
        Category.comp_id, id_tensorHom, Category.assoc, ← hY,
        associator_inv_naturality_assoc, ← Category.comp_id (f k),
        ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id, Category.assoc]

end Lift

/-- **Every family of values on the steps is that of exactly one morphism.** -/
theorem exists_hom_edges (f : (edges M n).obj X ⟶ (edges M n).obj Y) :
    ∃ g : X ⟶ Y, (edges M n).map g = f :=
  ⟨{ app := fun h => liftApp f _ _ h
     unit_app := unit_liftApp f
     mul_app := mul_liftApp f }, funext (liftApp_step f)⟩

/-! ### Products of the steps -/

section Words

variable (N : ℕ)

/-- The letter of a step. -/
def letter (k : ℕ) : FreeMonoidalCategory (Fin N) :=
  if h : k < N then .of ⟨k, h⟩ else .unit

/-- The bracketed product of `d` steps from `i`. -/
def word (i : ℕ) : ℕ → FreeMonoidalCategory (Fin N)
  | 0 => 𝟙_ _
  | d + 1 => word i d ⊗ letter N (i + d)

/-- Adjacent products compose. -/
theorem nonempty_word_append (i d : ℕ) :
    ∀ e, Nonempty (word N i d ⊗ word N (i + d) e ≅ word N i (d + e))
  | 0 => ⟨ρ_ _⟩
  | e + 1 => by
    obtain ⟨φ⟩ := nonempty_word_append i d e
    exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso φ _ ≪≫
      whiskerLeftIso _ (eqToIso (congrArg (letter N) (Nat.add_assoc i d e)))⟩

end Words

/-- Every sequence of objects is that of the steps of a chain. -/
theorem exists_obj_edges (x : Fin n.len → M) :
    ∃ X : Chain M n, Nonempty ((edges M n).obj X ≅ x) := by
  let P : FreeMonoidalCategory (Fin n.len) ⥤ M := FreeMonoidalCategory.project x
  let W : ∀ i j : Fin (n.len + 1), FreeMonoidalCategory (Fin n.len) :=
    fun i j => word n.len i.1 (j.1 - i.1)
  have hu : ∀ i, Nonempty (𝟙_ _ ≅ W i i) := fun i => by
    simp only [W, Nat.sub_self]
    exact ⟨Iso.refl _⟩
  have hm : ∀ {i j k : Fin (n.len + 1)}, i ≤ j → j ≤ k →
      Nonempty (W i j ⊗ W j k ≅ W i k) := fun {i j k} h h' => by
    have := nonempty_word_append n.len i.1 (j.1 - i.1) (k.1 - j.1)
    rwa [Nat.add_sub_cancel' (Fin.le_def.1 h),
      show j.1 - i.1 + (k.1 - j.1) = k.1 - i.1 by
        have := Fin.le_def.1 h; have := Fin.le_def.1 h'; omega] at this
  refine ⟨{
    obj := fun {i j} _ => P.obj (W i j)
    unit := fun i => Functor.Monoidal.εIso P ≪≫ P.mapIso (hu i).some
    mul := fun h h' => Functor.Monoidal.μIso P _ _ ≪≫ P.mapIso (hm h h').some
    assoc := fun {i j k l} h h' h'' => ?_
    left_unit := fun {i j} h => ?_
    right_unit := fun {i j} h => ?_ }, ⟨?_⟩⟩
  · have key : ((hm h h').some.hom ▷ W k l) ≫ (hm (h.trans h') h'').some.hom =
        (α_ (W i j) (W j k) (W k l)).hom ≫ (W i j ◁ (hm h' h'').some.hom) ≫
          (hm h (h'.trans h'')).some.hom := Subsingleton.elim _ _
    have := congrArg P.map key
    rw [P.map_comp, P.map_comp, P.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator] at this
    simp only [Category.assoc] at this
    refine (cancel_epi (Functor.OplaxMonoidal.δ P (W i j) (W j k) ▷ P.obj (W k l))).1 ?_
    refine (cancel_epi (Functor.OplaxMonoidal.δ P (W i j ⊗ W j k) (W k l))).1 ?_
    simpa using this
  · have key : ((hu i).some.hom ▷ W i j) ≫ (hm le_rfl h).some.hom = (λ_ (W i j)).hom :=
      Subsingleton.elim _ _
    have := congrArg P.map key
    rw [P.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor] at this
    simp only [Category.assoc] at this
    refine (cancel_epi (Functor.OplaxMonoidal.η P ▷ P.obj (W i j))).1 ?_
    refine (cancel_epi (Functor.OplaxMonoidal.δ P (𝟙_ _) (W i j))).1 ?_
    simpa using this
  · have key : (W i j ◁ (hu j).some.hom) ≫ (hm h le_rfl).some.hom = (ρ_ (W i j)).hom :=
      Subsingleton.elim _ _
    have := congrArg P.map key
    rw [P.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor] at this
    simp only [Category.assoc] at this
    refine (cancel_epi (P.obj (W i j) ◁ Functor.OplaxMonoidal.η P)).1 ?_
    refine (cancel_epi (Functor.OplaxMonoidal.δ P (W i j) (𝟙_ _))).1 ?_
    simpa using this
  · refine Pi.isoMk fun r => P.mapIso (Nonempty.some (α := W r.castSucc r.succ ≅ .of r) ?_)
    have e : W r.castSucc r.succ = 𝟙_ _ ⊗ FreeMonoidalCategory.of r := by
      simp [W, word, letter]
    exact ⟨eqToIso e ≪≫ λ_ _⟩

/-- **A chain is the sequence of its edges.** -/
theorem isEquivalence_edges : (edges M n).IsEquivalence where
  faithful := ⟨fun h => hom_ext fun hij => app_eq_of_edges (fun r => congrFun h r) hij⟩
  full := ⟨fun f => exists_hom_edges f⟩
  essSurj := ⟨fun x => exists_obj_edges x⟩

/-! ### Restriction and splitting -/

/-- Equal intervals carry isomorphic objects. -/
def objCongr (X : Chain M n) {i i' j j' : Fin (n.len + 1)} (ei : i = i') (ej : j = j')
    (h : i ≤ j) (h' : i' ≤ j') : X.obj h ≅ X.obj h' :=
  eqToIso (by subst ei ej; rfl)

/-- Morphisms commute with the identifications of equal intervals. -/
theorem app_objCongr (g : X ⟶ Y) {i i' j j' : Fin (n.len + 1)} (ei : i = i') (ej : j = j')
    (h : i ≤ j) (h' : i' ≤ j') :
    g.app h ≫ (objCongr Y ei ej h h').hom = (objCongr X ei ej h h').hom ≫ g.app h' := by
  subst ei ej
  simp [objCongr]

/-- Restriction along an operator that keeps steps restricts the edges. -/
def restrictEdges {m : SimplexCategory} (θ : m ⟶ n) (σ : Fin m.len → Fin n.len)
    (h₀ : ∀ r, θ.toOrderHom r.castSucc = (σ r).castSucc)
    (h₁ : ∀ r, θ.toOrderHom r.succ = (σ r).succ) :
    restrict θ ⋙ edges M m ≅ edges M n ⋙ Pi.comap (fun _ => M) σ :=
  NatIso.ofComponents (fun X => Pi.isoMk fun r => objCongr X (h₀ r) (h₁ r) _ _)
    fun g => funext fun r => app_objCongr g (h₀ r) (h₁ r) _ _

/-- A sequence over a sum is a pair of sequences. -/
theorem isEquivalence_comap_prod' (C : Type*) [Category C] (m l : ℕ) :
    ((Pi.comap (fun _ : Fin (m + l) => C) (Fin.castAdd l)).prod'
      (Pi.comap (fun _ : Fin (m + l) => C) (Fin.natAdd m))).IsEquivalence where
  faithful := ⟨fun h => funext fun i =>
    Fin.addCases (motive := fun i => _ = _) (fun a => congrFun (congrArg Prod.fst h) a)
      (fun b => congrFun (congrArg Prod.snd h) b) i⟩
  full := ⟨fun {x y} g => ⟨fun i =>
    Fin.addCases (motive := fun i => x i ⟶ y i) (fun a => g.1 a) (fun b => g.2 b) i,
      Prod.ext (funext fun a => by simp) (funext fun b => by simp)⟩⟩
  essSurj := ⟨fun y => ⟨fun i => Fin.addCases (motive := fun _ => C) y.1 y.2 i,
    ⟨Iso.prod (Pi.isoMk fun a => eqToIso (by simp)) (Pi.isoMk fun b => eqToIso (by simp))⟩⟩⟩

variable (M) in
/-- **Chains over a sum of ordinals are pairs of chains.** -/
theorem isEquivalence_split (m l : ℕ) :
    ((restrict (M := M) (SimplexCategory.subinterval (n := m + l) 0 m (by omega))).prod'
      (restrict (SimplexCategory.subinterval (n := m + l) m l le_rfl))).IsEquivalence := by
  let θL := SimplexCategory.subinterval (n := m + l) 0 m (by omega)
  let θR := SimplexCategory.subinterval (n := m + l) m l le_rfl
  let L := (edges M ⦋m⦌).prod (edges M ⦋l⦌)
  have := isEquivalence_edges (M := M) (n := ⦋m⦌)
  have := isEquivalence_edges (M := M) (n := ⦋l⦌)
  have := isEquivalence_edges (M := M) (n := ⦋m + l⦌)
  have := isEquivalence_comap_prod' M m l
  have : L.IsEquivalence :=
    inferInstanceAs (Functor.IsEquivalence
      ((edges M ⦋m⦌).asEquivalence.prod (edges M ⦋l⦌).asEquivalence).functor)
  let eL := restrictEdges (M := M) θL (Fin.castAdd l) (fun _ => rfl) fun _ => rfl
  let eR := restrictEdges (M := M) θR (Fin.natAdd m) (fun r => Fin.ext (Nat.add_comm r.1 m))
    fun r => Fin.ext ((Nat.add_comm (r.1 + 1) m).trans (Nat.add_assoc m r.1 1).symm)
  let e : (restrict (M := M) θL).prod' (restrict θR) ⋙ L ≅
      edges M ⦋m + l⦌ ⋙ (Pi.comap (fun _ : Fin (m + l) => M) (Fin.castAdd l)).prod'
        (Pi.comap (fun _ : Fin (m + l) => M) (Fin.natAdd m)) :=
    NatIso.ofComponents (fun X => Iso.prod (eL.app X) (eR.app X))
      fun g => Prod.ext (eL.hom.naturality g) (eR.hom.naturality g)
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right _ L

end HigherFusion.Chain

end
