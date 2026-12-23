/-
The maps of a third move never lower the degree at the crossing passed.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.FilterDirection
import Canon.Lemmas.FoamCategories.Reidemeister.GluedColours
import Canon.Lemmas.FoamCategories.Reidemeister.PassedCrossing
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedMove
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdPieces
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Resolution

/-!
# The direction of the maps of third moves

The maps of a third move are filtered by the degree at the crossing that the moving strand passes,
and this in one direction.  Pigments on the closed strands of the standard third move tell which: on
one side of the move the strands at the crossing passed have different pigments, on the other side
the same ones.

* `KhovanovStudies.LasagnaBraid.exists_rise`: some entry raises this degree.
* `KhovanovStudies.LasagnaBraid.exists_entries_of_isReidemeisterMap`: **a map of a third move is made
  of pieces that never lower it.**
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.RootValue
open FloerLinks.StagedLoops FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

variable {N : ℕ} {l l' : Bool}

/-- The closed strand, from the left, on which a point of a smoothed side lies, told by its first
coordinate. -/
def circleOf (a : ℤ) : Fin 3 :=
  if a = 19 ∨ 7 ≤ a ∧ a ≤ 9 then 2 else if a = 24 ∨ 3 ≤ a ∧ a ≤ 5 then 1 else 0

/-- The pigments of the closed strands at their points. -/
def circlePigment (w : Fin 3 → Fin N) (p : ℝ × ℝ) : Fin N :=
  w (circleOf ⌊p.1⌋)

/-- At lattice points. -/
theorem circlePigment_intPoint (w : Fin 3 → Fin N) (z : ℤ × ℤ) :
    circlePigment w (intPoint z) = w (circleOf z.1) := by
  rw [circlePigment, intPoint, Int.floor_intCast]

/-- The nodes at the crossings of a switched side. -/
theorem node_switchedSide (l : Bool) (ws : Fin 3 → Bool) (c : Fin (places l).length) (k : Fin 8) :
    (switchedSide (side l) 0 ws).node c k = intPoint (Lattice.innerNode ((places l).get c) k) := by
  have h := congrFun (node_switchAt (D := side l) (switchedPlaces (side l) 0 ws) c) k
  exact h.trans (Lattice.node_diagram (isPicture_side l) c k)

/-- **Any pigments of the three closed strands** fit the resolution without thick edges. -/
theorem fitsJoints_circlePigment (l : Bool) (ws : Fin 3 → Bool) (w : Fin 3 → Fin N) :
    FitsJoints (orientedState (switchedSide (side l) 0 ws)) (circlePigment w) := by
  have plain : ∀ (l : Bool) (e : Fin (Lattice.segments (places l) (others l)).length),
      (∀ x, Lattice.strandIndex (places l) (others l) x ≠ e) →
        circleOf (Lattice.seg (places l) (others l) e).2.1 =
          circleOf (Lattice.seg (places l) (others l) e).1.1 := by
    decide +kernel
  have cross : ∀ (l : Bool) (c : Fin (places l).length),
      circleOf (Lattice.innerNode ((places l).get c) 2).1 =
          circleOf (Lattice.innerNode ((places l).get c) 1).1 ∧
        circleOf (Lattice.innerNode ((places l).get c) 3).1 =
          circleOf (Lattice.innerNode ((places l).get c) 0).1 := by
    decide +kernel
  refine ⟨fun (e : Fin (Lattice.segments (places l) (others l)).length) he => ?_,
    fun c hc => absurd hc zero_ne_one, fun (c : Fin (places l).length) => .inl ?_⟩
  · have he' := (isPlain_switchAt (D := side l) _ e).1 he
    have h := plain l e fun x hx => by
      obtain ⟨c, b⟩ := x
      cases b
      exacts [(he' c).2 hx, (he' c).1 hx]
    exact (circlePigment_intPoint w _).trans
      ((congrArg w h).trans (circlePigment_intPoint w _).symm)
  · rw [node_switchedSide, node_switchedSide, node_switchedSide, node_switchedSide,
      circlePigment_intPoint, circlePigment_intPoint,
      circlePigment_intPoint, circlePigment_intPoint, (cross l c).1, (cross l c).2]
    exact ⟨rfl, rfl⟩

/-- The pigment `b` on the closed strand at the left, or at the right, and `a` on the others. -/
def oddPigments (l : Bool) (a b : Fin N) (i : Fin 3) : Fin N :=
  if i = (if l then 0 else 2) then b else a

/-- Such pigments differ at the crossing passed on one side of the move only. -/
theorem circlePigment_passed {l₀ : Bool} {ws : Fin 3 → Bool} {a b : Fin N} (hab : a ≠ b)
    {c : Fin (switchedSide (side l) 0 ws).numCrossings} (hc : (c : ℕ) = standingCrossing true l) :
    circlePigment (oddPigments l₀ a b) ((switchedSide (side l) 0 ws).node c 0) =
      circlePigment (oddPigments l₀ a b) ((switchedSide (side l) 0 ws).node c 2) ↔ l ≠ l₀ := by
  have key : ∀ (l l₀ : Bool) (c : Fin (places l).length), (c : ℕ) = standingCrossing true l →
      ((circleOf (Lattice.innerNode ((places l).get c) 0).1 = (if l₀ then 0 else 2) ↔
        circleOf (Lattice.innerNode ((places l).get c) 2).1 = (if l₀ then 0 else 2)) ↔
          l ≠ l₀) := by
    decide +kernel
  have pigment : ∀ k, circlePigment (oddPigments l₀ a b) ((switchedSide (side l) 0 ws).node c k) =
      oddPigments l₀ a b (circleOf (Lattice.innerNode ((places l).get c) k).1) := fun k =>
    (congrArg _ (node_switchedSide l ws c k)).trans (circlePigment_intPoint _ _)
  rw [pigment, pigment]
  refine Iff.trans ?_ (key l l₀ c hc)
  unfold oddPigments
  by_cases h₀ : circleOf (Lattice.innerNode ((places l).get c) 0).1 = (if l₀ then 0 else 2) <;>
    by_cases h₁ : circleOf (Lattice.innerNode ((places l).get c) 2).1 = (if l₀ then 0 else 2) <;>
    simp [h₀, h₁, hab, hab.symm]

/-- The sign of the crossing passed. -/
theorem isPositive_passed {u s : Bool}
    {c : Fin (switchedSide (side l) 0 (switchedSigns u s l)).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) :
    (switchedSide (side l) 0 (switchedSigns u s l)).IsPositive c ↔ s = false := by
  rw [(isSwitchedSide_switchedSide l _).isPositive_iff (i := standingCrossing true l)
    (hc.trans (Nat.zero_add _).symm)]
  have : ∀ u s l, switchedSigns u s l (standingCrossing true l) = s := by decide
  rw [this]

/-- **Some entry of a map of a third move raises the degree at the crossing passed.** -/
theorem exists_rise (hN : 2 ≤ N) {u s : Bool} (hll : l' ≠ l)
    {f : GradedChainMap N (switchedSide (side l) 0 (switchedSigns u s l))
      (switchedSide (side l') 0 (switchedSigns u s l')) 0} (hf : IsReidemeisterMap disc f)
    {c : Fin (switchedSide (side l) 0 (switchedSigns u s l)).numCrossings}
    {c' : Fin (switchedSide (side l') 0 (switchedSigns u s l')).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) (hc' : (c' : ℕ) = standingCrossing true l') :
    ∃ r r', (switchedSide (side l') 0 (switchedSigns u s l')).crossingSign c' * (r' c' : ℕ) <
      (switchedSide (side l) 0 (switchedSigns u s l)).crossingSign c * (r c : ℕ) ∧
        f.component r r' ≠ 0 := by
  have hab : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  refine exists_rise_of_joints hN hf (m := 0) (length_places l) (length_places l')
    ((isPositive_passed hc).trans (isPositive_passed hc').symm)
    (fitsJoints_circlePigment l _ (oddPigments (if s then l' else l) ⟨0, by omega⟩ ⟨1, by omega⟩))
    (fitsJoints_circlePigment l' _ _) (fun h => ?_) fun h => ?_
  · obtain rfl := (isPositive_passed hc).1 h
    exact ⟨(circlePigment_passed hab hc).not.2 (by simp), (circlePigment_passed hab hc').2 hll⟩
  · obtain rfl : s = true := by simpa using mt (isPositive_passed hc).2 h
    exact ⟨(circlePigment_passed hab hc).2 hll.symm, (circlePigment_passed hab hc').not.2 (by simp)⟩

/-- The sign of the crossing passed, as a number. -/
theorem crossingSign_passed {u s : Bool}
    {c : Fin (switchedSide (side l) 0 (switchedSigns u s l)).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) :
    (switchedSide (side l) 0 (switchedSigns u s l)).crossingSign c = if s then -1 else 1 := by
  have := isPositive_passed hc
  cases s <;> simp_all [DrawnDiagram.crossingSign]

/-- **So the pieces of a map of a third move never lower this degree.** -/
theorem eq_nil_of_isFall (hN : 2 ≤ N) {u s : Bool} (hll : l' ≠ l)
    {f : GradedChainMap N (switchedSide (side l) 0 (switchedSigns u s l))
      (switchedSide (side l') 0 (switchedSigns u s l')) 0} (hf : IsReidemeisterMap disc f)
    {t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hfl : IsLocalMapWith disc 0 t f)
    {c : Fin (switchedSide (side l) 0 (switchedSigns u s l)).numCrossings}
    {c' : Fin (switchedSide (side l') 0 (switchedSigns u s l')).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) (hc' : (c' : ℕ) = standingCrossing true l')
    (h : IsFilteredAt 0 c c' t) {x y : ℕ → ℕ}
    (hxy : IsFall s (x (standingCrossing true l)) (y (standingCrossing true l'))) :
    t x y = [] := by
  rcases h with h | h
  · refine h x y ?_
    rw [crossingSign_passed hc, crossingSign_passed hc', Nat.sub_zero, Nat.sub_zero, hc, hc']
    rcases hxy with ⟨rfl, q⟩ | ⟨rfl, q⟩ <;> simpa using q
  · have val : ∀ {D : DrawnDiagram} (r : D.State) (b : Fin D.numCrossings),
        innerState D 0 r ((b : ℕ) - 0) = r b := fun r b =>
      (dif_pos (by simp)).trans (congrArg (fun c => (r c : ℕ)) (Fin.ext (by simp)))
    obtain ⟨r, r', hlt, hne⟩ := exists_rise hN hll hf hc hc'
    exact absurd (component_eq_zero_of_nil hfl fun _ => h _ _ (by rwa [val, val])) hne

/-- The numbers of crossings of a move between switched sides. -/
theorem isThirdMove_of_isMoveMatrix {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m n : ℕ}
    (hD : D.numCrossings = m + 3) (hD' : D'.numCrossings = m + 3)
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (h : IsMoveMatrix D D' U n tf tg) :
    n = m ∧ ∃ c c', IsThirdMove D D' U m c c' ∧ HasThirdEntries m c c' tf tg := by
  rcases h with ⟨⟨h, h'⟩, -⟩ | ⟨⟨h', h⟩, -⟩ | ⟨⟨h, h', -⟩, -⟩ | ⟨⟨h', h, -⟩, -⟩ | ⟨c, c', h, he⟩
  on_goal 5 =>
    obtain rfl : n = m := by
      have := h.1.1
      omega
    exact ⟨rfl, c, c', h, he⟩
  all_goals
    have e := h.1
    have e' := h'.1
    omega

/-- **The pieces of a map of a third move** between switched sides: it is made of pieces that are
the identity without thick edges and never lower the degree at the crossing passed, and so is a map
back. -/
theorem exists_entries_of_isReidemeisterMap (hN : 2 ≤ N) {E E' : DrawnDiagram} {m : ℕ}
    {u s : Bool} (hll : l' ≠ l) (hs : SameInside (side l) E disc 0 m)
    (hs' : SameInside (side l') E' disc 0 m)
    {f : GradedChainMap N (switchedSide E m (switchedSigns u s l))
      (switchedSide E' m (switchedSigns u s l')) 0} (hf : IsReidemeisterMap disc f) :
    ∃ tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsLocalMapWith disc m tf f ∧
      IsTangleEquivalence (switchedSide E m (switchedSigns u s l))
        (switchedSide E' m (switchedSigns u s l')) disc m tf tg ∧
      IsIdentity (tf 0 0) ∧ IsIdentity (tg 0 0) ∧
      (∀ x y, IsFall s (x (standingCrossing true l)) (y (standingCrossing true l')) →
        tf x y = []) ∧
      ∀ x y, IsFall s (x (standingCrossing true l')) (y (standingCrossing true l)) →
        tg x y = [] := by
  obtain ⟨n, tf, tg, hA, hfl, ht, hm⟩ := hf
  have inner : ∀ {l : Bool} {F : DrawnDiagram} (w : Fin 3 → Bool), SameInside (side l) F disc 0 m →
      SameInside (switchedSide (side l) 0 w) (switchedSide F m w) disc 0 m := fun w h =>
    sameInside_switchAt h fun c c' _ he => by
      simp only [switchedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun i => and_congr_left fun _ => by omega
  obtain rfl : n = m :=
    (isThirdMove_of_isMoveMatrix (D := switchedSide E m (switchedSigns u s l))
      (D' := switchedSide E' m (switchedSigns u s l')) (numCrossings_side (E := E) hs)
      (numCrossings_side (E := E') hs') hm).1
  -- the move in the standard surroundings
  have hS := sameInside_symm (inner (switchedSigns u s l) hs)
  have hS' := sameInside_symm (inner (switchedSigns u s l') hs')
  have hAS : AgreeOutside (switchedSide (side l) 0 (switchedSigns u s l))
      (switchedSide (side l') 0 (switchedSigns u s l')) disc 0 := by
    cases l <;> cases l'
    exacts [absurd rfl hll, (agreeOutside_switched u s).symm, agreeOutside_switched u s,
      absurd rfl hll]
  have hm' := hm.of_sameInside hA.1.convex hA.2.2.1 hS hS' hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1
    hAS.2.2.2.2.2.1 hAS.2.2.2.2.2.2.1
  obtain ⟨-, c, c', hmove, hid, hid', hfil, hfil'⟩ :=
    isThirdMove_of_isMoveMatrix (m := 0) (length_places l) (length_places l') hm'
  obtain ⟨f₀, g₀, hf₀, hg₀, -⟩ := ht _ _ 0 hAS hS hS'
  have hR := isReidemeisterMap_of_isMoveMatrix hS hS' hA ht hm hAS hf₀
  have hR' := isReidemeisterMap_of_isMoveMatrix hS' hS hA.symm ht.symm hm.symm hAS.symm hg₀
  have place : ∀ {l : Bool} (b : Fin (switchedSide (side l) 0 (switchedSigns u s l)).numCrossings),
      FitsDisc (switchedSide (side l) 0 (switchedSigns u s l)) disc 0 →
      IsMoveShape (switchedSide (side l) 0 (switchedSigns u s l)) disc 0 3 3 →
      IsInternalCrossing (switchedSide (side l) 0 (switchedSigns u s l)) disc b →
        (b : ℕ) = standingCrossing true l := fun {l} b hfit hshape hb =>
    congrArg Fin.val (internalCrossing_unique hfit hshape (Nat.zero_le _) (Nat.zero_le _) hb
      (isInternalCrossing_switched (d := ⟨standingCrossing true l,
        (standingCrossing true l).isLt.trans_eq (length_places l).symm⟩) rfl))
  have hc := place c hAS.2.2.2.2.2.1 hmove.1 hmove.2.2.2.1
  have hc' := place c' hAS.2.2.2.2.2.2.1 hmove.2.1 hmove.2.2.2.2.1
  exact ⟨tf, tg, hfl, ht, hid, hid', fun x y h => eq_nil_of_isFall hN hll hR hf₀ hc hc' hfil h,
    fun x y h => eq_nil_of_isFall hN hll.symm hR' hg₀ hc' hc hfil' h⟩

end KhovanovStudies.LasagnaBraid
