/-
Deleting and inserting strands in the groups of classes of configurations.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Classes

/-!
# Restriction and insertion for classes of configurations

Keeping the strands picked out by an injection is a homomorphism of the groups of classes, and so
is straight insertion along an escape arc.  Their composite `retract i α` deletes the `i`-th
strand and puts a straight one in; it keeps the classes all of whose small sublinks are trivial.

## Main definitions and results

* `LinkHomotopy.restrictHom f`, `LinkHomotopy.insertHom hα`, `LinkHomotopy.retract hα`.
* `LinkHomotopy.restrictHom_retract_of_notMem`, `LinkHomotopy.restrictHom_retract_eq_one`.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres HomotopyClass IsEscapeArc)

noncomputable section

namespace LinkHomotopy

variable {n m : ℕ}

/-- Keeping the strands picked out by an injection. -/
def restrictHom {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) :
    ConfigClass p →* ConfigClass (f.trans p) where
  toFun := Quotient.map (fun c : Config (centres p) => (c.restrict f f.injective : Config _))
    fun _ _ h => h.restrict f f.injective
  map_one' := congrArg ConfigClass.mk (Config.ext fun _ _ => rfl)
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h c => ?_
    induction b using Quotient.inductionOn with | h d => ?_
    exact congrArg ConfigClass.mk (Config.ext fun _ _ => rfl)

/-- Restriction on the class of a configuration. -/
theorem restrictHom_mk {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) (c : Config (centres p)) :
    restrictHom f (ConfigClass.mk c) =
      ConfigClass.mk (p := f.trans p) (c.restrict f f.injective) :=
  rfl

/-- Restrictions compose. -/
theorem restrictHom_restrictHom {l : ℕ} {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n)
    (g : Fin l ↪ Fin m) (x : ConfigClass p) :
    restrictHom g (restrictHom f x) = restrictHom (g.trans f) x := by
  obtain ⟨c, rfl⟩ := x.exists_mk_eq
  rfl

/-- Restriction agrees with deleting strings. -/
theorem restrictHom_classEquiv {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) (x : HomotopyClass p) :
    restrictHom f (classEquiv p x) = classEquiv _ (HomotopyClass.sublinkHom f x) := by
  obtain ⟨γ, rfl⟩ := x.exists_mk_eq
  rfl

/-- The loop of a strand that is kept, after restriction. -/
theorem restrictHom_loopConfigClass {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) {k : Fin n}
    {k' : Fin m} (hk : f k' = k) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) (l' : Path (centres (f.trans p) k') (centres (f.trans p) k'))
    (hl' : ∀ t, l' t ∈ otherFree (f.trans p) k') (h : ∀ t, l' t = l t) :
    restrictHom f (loopConfigClass k l hl) = loopConfigClass k' l' hl' := by
  refine congrArg ConfigClass.mk (Config.ext fun j t => ?_)
  show (loopConfig k l hl).path (f j) t = (loopConfig k' l' hl').path j t
  rcases eq_or_ne j k' with rfl | hj
  · subst hk
    rw [loopConfig_path_self, loopConfig_path_self, h]
  · rw [loopConfig_path_of_ne _ _ hj, loopConfig_path_of_ne _ _ fun e => hj (f.injective (e.trans hk.symm))]
    rfl

/-- The loop of a strand that is deleted dies. -/
theorem restrictHom_loopConfigClass_eq_one {p : Fin n ↪ openDisc} (f : Fin m ↪ Fin n) {k : Fin n}
    (hk : k ∉ range f) (l : Path (centres p k) (centres p k)) (hl : ∀ t, l t ∈ otherFree p k) :
    restrictHom f (loopConfigClass k l hl) = 1 :=
  congrArg ConfigClass.mk (Config.ext fun j t =>
    loopConfig_path_of_ne l hl (fun e => hk ⟨j, e⟩) t)

/-- An injection that avoids `i` factors through the deletion of `i`. -/
theorem exists_trans_succAboveEmb {i : Fin (n + 1)} {f : Fin m ↪ Fin (n + 1)} (h : i ∉ range f) :
    ∃ g : Fin m ↪ Fin n, g.trans i.succAboveEmb = f := by
  have h' : ∀ j, f j ≠ i := fun j e => h ⟨j, e⟩
  choose g hg using fun j => Fin.exists_succAbove_eq (h' j)
  exact ⟨⟨g, fun a b e => f.injective (by rw [← hg, ← hg, e])⟩, Function.Embedding.ext hg⟩

variable {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}

/-- Straight insertion along an escape arc, as a homomorphism of classes of configurations. -/
def insertHom (hα : IsEscapeArc p i α) :
    ConfigClass (i.succAboveEmb.trans p) →* ConfigClass p :=
  ((classEquiv p).toMonoidHom.comp (Classical.choose (exists_insertionHom hα))).comp
    (classEquiv _).symm.toMonoidHom

/-- The value of the insertion homomorphism on a class of string links. -/
theorem insertHom_classEquiv (hα : IsEscapeArc p i α) {τ : HomotopyClass (i.succAboveEmb.trans p)}
    {u : HomotopyClass p} (h : HomotopyClass.IsStraightInsertion i α τ u) :
    insertHom hα (classEquiv _ τ) = classEquiv p u := by
  simp only [insertHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rw [((Classical.choose_spec (exists_insertionHom hα)).1 τ u).1 h]

/-- A configuration with a vertical `i`-th strand whose other strands stay off the wall over the
arc. -/
def IsInserted (c : Config (centres p)) (i : Fin (n + 1)) (α : C(I, ℂ)) : Prop :=
  (∀ t, (c.path i t).1 = centres p i) ∧
    ∀ j, j ≠ i → ∀ t, ‖(c.path j t).1‖ < 1 ∧ (c.path j t).1 ∉ range α

/-- Every insertion has an inserted representative. -/
theorem exists_isInserted (hα : IsEscapeArc p i α) (y : ConfigClass (i.succAboveEmb.trans p)) :
    ∃ c, IsInserted c i α ∧ ConfigClass.mk c = insertHom hα y := by
  obtain ⟨τ, rfl⟩ := (classEquiv _).surjective y
  obtain ⟨u, hu⟩ := exists_isStraightInsertion hα τ
  obtain ⟨-, γ, hs, hK, hγ, -⟩ := id hu
  refine ⟨Config.ofDisc γ, ⟨fun t => hs t, fun j hj t =>
    ⟨mem_ball_zero_iff.1 (γ.strand j t).2, fun ⟨s, hs'⟩ => hK j hj t s hs'.symm⟩⟩, ?_⟩
  rw [insertHom_classEquiv hα hu, ← hγ, classEquiv_mk]

/-- Inserting after deleting fixes the inserted configurations. -/
theorem insertHom_restrict (hα : IsEscapeArc p i α) {c : Config (centres p)}
    (hc : IsInserted c i α) :
    insertHom hα (restrictHom i.succAboveEmb (ConfigClass.mk c)) = ConfigClass.mk c := by
  obtain ⟨τ, hτ⟩ := (classEquiv _).surjective (restrictHom i.succAboveEmb (ConfigClass.mk c))
  obtain ⟨u, hu⟩ := exists_isStraightInsertion hα τ
  rw [← hτ, insertHom_classEquiv hα hu]
  exact classEquiv_insertion hα hc.1 hc.2 hu hτ

/-- Deleting is a left inverse of inserting. -/
theorem restrictHom_insertHom (hα : IsEscapeArc p i α)
    (y : ConfigClass (i.succAboveEmb.trans p)) :
    restrictHom i.succAboveEmb (insertHom hα y) = y := by
  obtain ⟨τ, rfl⟩ := (classEquiv _).surjective y
  obtain ⟨u, hu⟩ := exists_isStraightInsertion hα τ
  obtain ⟨-, γ, -, -, hγ, hτ⟩ := id hu
  rw [insertHom_classEquiv hα hu, restrictHom_classEquiv, ← hγ, HomotopyClass.sublinkHom_mk, hτ]

/-- Deleting the `i`-th strand and putting a straight one in. -/
def retract (hα : IsEscapeArc p i α) : ConfigClass p →* ConfigClass p :=
  (insertHom hα).comp (restrictHom i.succAboveEmb)

/-- The retraction does not change the other strands. -/
theorem restrictHom_succAboveEmb_retract (hα : IsEscapeArc p i α) (x : ConfigClass p) :
    restrictHom i.succAboveEmb (retract hα x) = restrictHom i.succAboveEmb x :=
  restrictHom_insertHom hα _

/-- The retraction does not change the sublinks without the `i`-th strand. -/
theorem restrictHom_retract_of_notMem (hα : IsEscapeArc p i α) {f : Fin m ↪ Fin (n + 1)}
    (hf : i ∉ range f) (x : ConfigClass p) :
    restrictHom f (retract hα x) = restrictHom f x := by
  obtain ⟨g, rfl⟩ := exists_trans_succAboveEmb hf
  rw [← restrictHom_restrictHom, ← restrictHom_restrictHom, restrictHom_succAboveEmb_retract]

/-- An escape arc stays one for a subfamily of the points. -/
theorem isEscapeArc_trans {l : ℕ} (hα : IsEscapeArc p i α) (f : Fin (l + 1) ↪ Fin (n + 1))
    {j : Fin (l + 1)} (hj : f j = i) : IsEscapeArc (f.trans p) j α := by
  subst hj
  exact ⟨hα.1, hα.2.1, hα.2.2.1, hα.2.2.2.1, fun k hk => hα.2.2.2.2 (f k) (f.injective.ne hk)⟩

/-- A sublink through the `i`-th strand of a retraction is trivial when the sublink without it
is. -/
theorem restrictHom_retract_eq_one {l : ℕ} (hα : IsEscapeArc p i α)
    {f : Fin (l + 1) ↪ Fin (n + 1)} {j : Fin (l + 1)} (hj : f j = i) {x : ConfigClass p}
    (hx : restrictHom (j.succAboveEmb.trans f) x = 1) : restrictHom f (retract hα x) = 1 := by
  subst hj
  obtain ⟨c, ⟨hci, hcK⟩, hc⟩ := exists_isInserted hα (restrictHom (f j).succAboveEmb x)
  have hnot : f j ∉ range (j.succAboveEmb.trans f) := fun ⟨k, hk⟩ =>
    Fin.succAbove_ne j k (f.injective hk)
  have hrest := (restrictHom_retract_of_notMem hα hnot x).trans hx
  rw [retract, MonoidHom.comp_apply, ← hc] at hrest ⊢
  have hβ := isEscapeArc_trans hα f (rfl : f j = f j)
  let d : Config (centres (f.trans p)) := c.restrict f f.injective
  have hd : IsInserted d j α := ⟨hci, fun k hk => hcK _ (f.injective.ne hk)⟩
  have he : restrictHom j.succAboveEmb (ConfigClass.mk d) = 1 :=
    (restrictHom_restrictHom f j.succAboveEmb (ConfigClass.mk c)).trans hrest
  show ConfigClass.mk d = 1
  rw [← insertHom_restrict hβ hd, he, map_one]

/-- The retraction fixes the loop of another strand that stays off the arc. -/
theorem retract_loopConfigClass (hα : IsEscapeArc p i α) {k : Fin (n + 1)} (hk : k ≠ i)
    (l : Path (centres p k) (centres p k)) (hl : ∀ t, l t ∈ otherFree p k)
    (hoff : ∀ t, ‖l t‖ < 1 ∧ l t ∉ range α) :
    retract hα (loopConfigClass k l hl) = loopConfigClass k l hl := by
  refine insertHom_restrict hα ⟨fun t => congrArg Prod.fst (loopConfig_path_of_ne _ _ hk.symm t),
    fun j hj t => ?_⟩
  rcases eq_or_ne j k with rfl | hjk
  · rw [loopConfig_path_self]; exact hoff t
  · rw [loopConfig_path_of_ne _ _ hjk]
    exact ⟨mem_ball_zero_iff.1 (p j).2, fun ⟨s, hs⟩ => hα.2.2.2.2 j hj s hs⟩

end LinkHomotopy

end
