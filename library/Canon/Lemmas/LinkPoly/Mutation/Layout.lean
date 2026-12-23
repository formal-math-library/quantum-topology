/-
Layered heights on the crossings on one side of a circle with four ends.
-/
import Canon.Lemmas.LinkPoly.Mutation.Disc
import Canon.Lemmas.Khovanov.Mutation.CutCircles
import Canon.Lemmas.LinkPoly.MarkingExists
import Canon.Lemmas.Diagram.Orientable

/-!
# Layouts of the strands in a disc

Cut at the circle, the strands of a diagram inside a disc with four ends are two arcs, each of
them joining two of the four points, and closed curves.  A layout gives heights to their passages:
the two arcs and the closed curves lie in layers of their own, along each arc the height is
monotone from its low end to its high one, and the closed curves have one local minimum each.  It
is stated by counting, as stackings are in `Canon.Lemmas.LinkPoly.KauffmanLevels`: a level cuts at
most one arc of the diagram in the layer of an arc of the disc and at most two in a layer of
closed curves.

## Main definitions

* `Diagram.PD.CutDisc.joinedSetoid`: the strands cut at the circle.
* `Diagram.PD.CutDisc.IsLayout`: the layouts.

## Main statements

* `Diagram.PD.CutDisc.exists_mate`: the arcs pair the four points.
* `Diagram.PD.CutDisc.exists_layout`: layouts with prescribed lower arc and low ends exist.
-/

/-- Where a numbering of a permuted finite set rises from a point to the next, no point of the
cycle lies strictly between the two, when the numbering falls only once around each cycle. -/
theorem Equiv.Perm.not_between_of_step {α : Type*} {σ : Equiv.Perm α} {t : α → ℕ}
    (ht : Function.Injective t)
    (hstep : ∀ i, t i < t (σ i) ∨ ∀ j, σ.SameCycle i j → t (σ i) ≤ t j ∧ t j ≤ t i) {i j : α}
    (hlt : t i < t (σ i)) (hc : σ.SameCycle i j) : t j ≤ t i ∨ t (σ i) ≤ t j := by
  induction hN : t (σ i) + t j using Nat.strong_induction_on generalizing i j with
  | _ N ih =>
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have hc' : σ.SameCycle i (σ.symm j) := Equiv.Perm.sameCycle_symm_apply_right.mpr hc
    have hfj : σ (σ.symm j) = j := σ.apply_symm_apply j
    rcases hstep (σ.symm j) with h | h
    · rw [hfj] at h
      rcases lt_trichotomy (t i) (t (σ.symm j)) with h1 | h1 | h1
      · rcases ih _ (by omega) hlt hc' rfl with h2 | h2 <;> omega
      · rw [ht h1, hfj] at hcon
        exact lt_irrefl _ hcon.2
      · have h2 := ih (t (σ (σ.symm j)) + t i) (by rw [hfj]; omega) (i := σ.symm j) (j := i)
          (by rw [hfj]; exact h) hc'.symm rfl
        rw [hfj] at h2
        omega
    · have h1 := (h i hc'.symm).1
      rw [hfj] at h1
      omega

namespace Diagram

namespace PD

namespace CutDisc

variable {D : PD} (Δ : CutDisc D)

/-- The arcs with those through the circle cut at their middle. -/
def cutEdge (d : D.Dart) : D.Dart :=
  if Δ.inside (D.edge d).1 = Δ.inside d.1 then D.edge d else d

/-- Cutting twice. -/
theorem cutEdge_involutive : Function.Involutive Δ.cutEdge := by
  intro d
  by_cases h : Δ.inside (D.edge d).1 = Δ.inside d.1
  · rw [cutEdge, cutEdge, if_pos h, if_pos (by rw [D.edge_edge]; exact h.symm), D.edge_edge]
  · rw [cutEdge, cutEdge, if_neg h, if_neg h]

/-- An inner end is cut. -/
theorem cutEdge_innerEnd (k : ZMod 4) : Δ.cutEdge (Δ.innerEnd k) = Δ.innerEnd k :=
  if_neg (by rw [Δ.edge_innerEnd, Δ.inside_outerEnd, Δ.inside_innerEnd]; decide)

/-- A cut dart inside is an inner end. -/
theorem exists_innerEnd_of_cutEdge_eq {d : D.Dart} (hd : Δ.inside d.1 = true)
    (h : Δ.cutEdge d = d) : ∃ k, d = Δ.innerEnd k := by
  obtain ⟨k, e | e⟩ := Δ.edge_crossing d fun hin => D.edge_ne d (by rwa [cutEdge, if_pos hin] at h)
  · exact ⟨k, e⟩
  · rw [e, Δ.inside_outerEnd] at hd
    exact absurd hd (by decide)

/-- The strands cut at the circle, as classes of darts. -/
def joinedSetoid : Setoid D.Dart :=
  StateCircles.circleSetoid Δ.cutEdge D.opp

/-- A cut strand stays on one side of the circle. -/
theorem inside_eq_of_joined {x y : D.Dart} (h : Δ.joinedSetoid x y) :
    Δ.inside x.1 = Δ.inside y.1 := by
  have hle : Δ.joinedSetoid ≤ Setoid.ker fun d => Δ.inside d.1 := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show Δ.inside x.1 = Δ.inside (Δ.cutEdge x).1
      rw [cutEdge]
      split_ifs with hh
      · exact hh.symm
      · rfl
    · rfl
  exact hle h

/-- **The arcs pair the four points**, and one end of every arc is entered, the other left. -/
theorem exists_mate (o : D.Orientation) : ∃ m : ZMod 4 → ZMod 4,
    (∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k)) ∧
      ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k := by
  have part : ∀ k, ∃ j, o.out (Δ.innerEnd j) = (!o.out (Δ.innerEnd k)) ∧
      Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ∧
      ∀ i, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd i) → i = k ∨ i = j := by
    intro k
    obtain ⟨y, hy, hyc, hky, huniq⟩ := Δ.cutEdge_involutive.exists_fixed_partner
      D.opp_opp (fun d => D.opp_ne d) (χ := o.out) o.out_opp
      (fun d hd => by
        rw [cutEdge] at hd ⊢
        split_ifs at hd ⊢ with hh
        · exact o.out_edge d
        · exact absurd rfl hd)
      (Δ.cutEdge_innerEnd k)
    have hin : Δ.inside y.1 = true :=
      (Δ.inside_eq_of_joined hky).symm.trans (Δ.inside_innerEnd k)
    obtain ⟨j, rfl⟩ := Δ.exists_innerEnd_of_cutEdge_eq hin hy
    exact ⟨j, hyc, hky, fun i hi => (huniq _ (Δ.cutEdge_innerEnd i) hi).imp
      (fun h => Δ.innerEnd_injective h) fun h => Δ.innerEnd_injective h⟩
  choose m hm hrel huniq using part
  refine ⟨m, hm, fun k j => ⟨huniq k j, ?_⟩⟩
  rintro (rfl | rfl)
  · exact Setoid.refl' _ _
  · exact hrel k

/-- **A layout** of the strands inside the disc, with the pairing `m` of the four points, the
lower arc from its low end `k₁` and the upper one from its low end `k₂`: heights of the passages
inside, the layers `1` and `2` of the two arcs and the layers `0` and `3` of the closed curves. -/
structure IsLayout (m : ZMod 4 → ZMod 4) (k₁ k₂ : ZMod 4) (h : D.Dart → ℕ)
    (zone : D.Dart → Fin 4) : Prop where
  /-- The two darts of a passage have one height and one layer. -/
  opp : ∀ d, h (D.opp d) = h d ∧ zone (D.opp d) = zone d
  /-- Different passages inside have different heights. -/
  injective : ∀ d d', Δ.inside d.1 = true → Δ.inside d'.1 = true → h d = h d' →
    d' = d ∨ d' = D.opp d
  /-- The heights follow the layers. -/
  lt_of_zone_lt : ∀ d d', Δ.inside d.1 = true → Δ.inside d'.1 = true → zone d < zone d' →
    h d < h d'
  /-- An arc inside stays in its layer. -/
  zone_edge : ∀ d, Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true →
    zone (D.edge d) = zone d
  /-- The layer of every end: `1` for the arc at `k₁`, and `2` for the other one. -/
  zone_innerEnd : ∀ k, zone (Δ.innerEnd k) = if k = k₁ ∨ k = m k₁ then 1 else 2
  /-- The passages of the lower arc lie between its ends. -/
  between₁ : ∀ d, Δ.inside d.1 = true → zone d = 1 →
    h (Δ.innerEnd k₁) ≤ h d ∧ h d ≤ h (Δ.innerEnd (m k₁))
  /-- The passages of the upper arc lie between its ends. -/
  between₂ : ∀ d, Δ.inside d.1 = true → zone d = 2 →
    h (Δ.innerEnd k₂) ≤ h d ∧ h d ≤ h (Δ.innerEnd (m k₂))
  /-- A level cuts at most one arc in the layer of an arc. -/
  arc_cut : ∀ z : Fin 4, z = 1 ∨ z = 2 → ∀ t, (Finset.univ.filter fun d : D.Dart =>
    Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧ zone d = z ∧
      h (D.edge d) < t ∧ t ≤ h d).card ≤ 1
  /-- A level cuts at most two arcs in a layer of closed curves. -/
  circle_cut : ∀ z : Fin 4, z = 0 ∨ z = 3 → ∀ t, (Finset.univ.filter fun d : D.Dart =>
    Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧ zone d = z ∧
      h (D.edge d) < t ∧ t ≤ h d).card ≤ 2

/-- The step along a cut strand: through the crossing and then along the cut arc.  At an end
it turns back, so the cycle of an arc runs along it in both directions. -/
def cutNext : Equiv.Perm D.Dart :=
  Δ.cutEdge_involutive.toPerm * D.oppPerm

/-- The step along a cut strand, applied to a dart. -/
theorem cutNext_apply (d : D.Dart) : Δ.cutNext d = Δ.cutEdge (D.opp d) :=
  rfl

/-- The step that undoes a step, read in the other direction. -/
theorem cutNext_opp_cutNext (d : D.Dart) : Δ.cutNext (D.opp (Δ.cutNext d)) = D.opp d := by
  rw [cutNext_apply, D.opp_opp, cutNext_apply, Δ.cutEdge_involutive]

/-- At an end the step turns back. -/
theorem cutNext_opp_innerEnd (k : ZMod 4) :
    Δ.cutNext (D.opp (Δ.innerEnd k)) = Δ.innerEnd k := by
  rw [cutNext_apply, D.opp_opp, Δ.cutEdge_innerEnd]

/-- The other direction of a cycle is a cycle. -/
theorem sameCycle_opp {x y : D.Dart} (h : Δ.cutNext.SameCycle x y) :
    Δ.cutNext.SameCycle (D.opp x) (D.opp y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
    rw [zpow_one, pow_succ', Equiv.Perm.mul_apply, Δ.cutNext_opp_cutNext]

/-- A step stays on the cut strand. -/
theorem joined_cutNext (x : D.Dart) : Δ.joinedSetoid x (Δ.cutNext x) :=
  Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- The two darts of a passage lie on one cut strand. -/
theorem joined_opp (x : D.Dart) : Δ.joinedSetoid (D.opp x) x :=
  Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl))

/-- A cycle stays on one cut strand. -/
theorem joined_of_sameCycle {x y : D.Dart} (h : Δ.cutNext.SameCycle x y) :
    Δ.joinedSetoid x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Setoid.trans' _ ih (Δ.joined_cutNext _)

/-- Two darts of one cut strand lie on one cycle, in one of the two directions. -/
theorem sameCycle_or_of_joined {x y : D.Dart} (h : Δ.joinedSetoid x y) :
    Δ.cutNext.SameCycle x y ∨ Δ.cutNext.SameCycle x (D.opp y) := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · refine Or.inr (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
      rw [zpow_one, cutNext_apply, D.opp_opp, Δ.cutEdge_involutive]
    · exact Or.inr (by rw [D.opp_opp])
  | refl u => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
  | symm u v _ ih =>
    rcases ih with h1 | h1
    · exact Or.inl h1.symm
    · have := Δ.sameCycle_opp h1
      rw [D.opp_opp] at this
      exact Or.inr this.symm
  | trans u v w _ _ ih₁ ih₂ =>
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)
    · exact Or.inr (h1.trans (Δ.sameCycle_opp h2))
    · have := Δ.sameCycle_opp h2
      rw [D.opp_opp] at this
      exact Or.inl (h1.trans this)

/-- The cycle of an arc holds every dart of the arc. -/
theorem sameCycle_innerEnd_of_joined {x : D.Dart} {k : ZMod 4}
    (h : Δ.joinedSetoid x (Δ.innerEnd k)) : Δ.cutNext.SameCycle x (Δ.innerEnd k) := by
  rcases Δ.sameCycle_or_of_joined h with h1 | h1
  · exact h1
  · exact h1.trans ⟨1, by rw [zpow_one, Δ.cutNext_opp_innerEnd]⟩

/-- On a closed curve inside, the two directions are different cycles. -/
theorem not_sameCycle_opp {x : D.Dart} (hx : Δ.inside x.1 = true)
    (h : ∀ k, ¬ Δ.joinedSetoid x (Δ.innerEnd k)) : ¬ Δ.cutNext.SameCycle x (D.opp x) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  intro hc
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  have key : ∀ n : ℕ, o.out ((Δ.cutNext ^ n) x) = o.out x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, cutNext_apply, cutEdge]
      split_ifs with hh
      · rw [o.out_edge, o.out_opp, Bool.not_not, ih]
      · exfalso
        have hJ : Δ.joinedSetoid x (D.opp ((Δ.cutNext ^ n) x)) := Setoid.trans' _
          (Δ.joined_of_sameCycle ⟨n, rfl⟩) (Setoid.symm' _ (Δ.joined_opp _))
        obtain ⟨k, hk⟩ := Δ.exists_innerEnd_of_cutEdge_eq
          ((Δ.inside_eq_of_joined hJ).symm.trans hx) (if_neg hh)
        exact h k (hk ▸ hJ)
  have := key n
  rw [hn, o.out_opp] at this
  simp at this

/-- **Along an arc**, with times least at the end `k` and falling only once around its cycle: the
steps rise except at `k`, and the darts of the way to the other end `l` are the earlier ones of
their passages. -/
theorem arc_times {t : D.Dart → ℕ} (ht : Function.Injective t)
    (hstep : ∀ i, t i < t (Δ.cutNext i) ∨
      ∀ j, Δ.cutNext.SameCycle i j → t (Δ.cutNext i) ≤ t j ∧ t j ≤ t i)
    {k l : ZMod 4} (hkl : l ≠ k) (hjl : Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd l))
    (honly : ∀ j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) → j = k ∨ j = l)
    (hlow : ∀ z, Δ.joinedSetoid z (Δ.innerEnd k) → t (Δ.innerEnd k) ≤ t z)
    {z : D.Dart} (hz : Δ.joinedSetoid z (Δ.innerEnd k)) :
    (z ≠ D.opp (Δ.innerEnd k) → t z < t (Δ.cutNext z)) ∧
      (t z < t (D.opp z) ↔ t z ≤ t (D.opp (Δ.innerEnd l))) ∧
      min (t z) (t (D.opp z)) ≤
        min (t (Δ.innerEnd l)) (t (D.opp (Δ.innerEnd l))) ∧
      (Δ.cutNext z ≠ D.opp z →
        (t z < t (D.opp z) ↔ t (Δ.cutNext z) < t (D.opp (Δ.cutNext z)))) := by
  set x₀ := Δ.innerEnd k with hx₀
  set y := Δ.innerEnd l with hy
  have hJ : ∀ {w}, Δ.joinedSetoid w x₀ → Δ.joinedSetoid (Δ.cutNext w) x₀ ∧
      Δ.joinedSetoid (D.opp w) x₀ := fun hw =>
    ⟨Setoid.trans' _ (Setoid.symm' _ (Δ.joined_cutNext _)) hw,
      Setoid.trans' _ (Δ.joined_opp _) hw⟩
  have rise : ∀ w, Δ.joinedSetoid w x₀ → w ≠ D.opp x₀ → t w < t (Δ.cutNext w) := by
    intro w hw hne
    refine (hstep w).resolve_right fun hall => hne ?_
    have h1 := (hall x₀ (Δ.sameCycle_innerEnd_of_joined hw)).1
    have e : Δ.cutNext w = x₀ := ht (le_antisymm h1 (hlow _ (hJ hw).1))
    exact Δ.cutNext.injective (e.trans (Δ.cutNext_opp_innerEnd k).symm)
  have hne : y ≠ x₀ := fun e => hkl (Δ.innerEnd_injective e)
  have hyrise : t (D.opp y) < t y := by
    have := rise (D.opp y) (hJ (Setoid.symm' _ hjl)).2 fun e => hne (D.oppPerm.injective e)
    rwa [Δ.cutNext_opp_innerEnd] at this
  -- a step that does not turn keeps the earlier darts earlier
  have pres : ∀ w, Δ.joinedSetoid w x₀ → w ≠ D.opp x₀ → Δ.cutNext w ≠ D.opp w →
      (t w < t (D.opp w) ↔ t (Δ.cutNext w) < t (D.opp (Δ.cutNext w))) := by
    intro w hw h0 hturn
    have r1 := rise w hw h0
    have hw' := (hJ (hJ hw).1).2
    have r2 := rise (D.opp (Δ.cutNext w)) hw' fun e => h0 (Δ.cutNext.injective
      ((D.oppPerm.injective e).trans (Δ.cutNext_opp_innerEnd k).symm))
    rw [Δ.cutNext_opp_cutNext] at r2
    have hc := (Δ.sameCycle_innerEnd_of_joined hw).trans
      (Δ.sameCycle_innerEnd_of_joined hw').symm
    refine ⟨fun hf => ?_, fun hf => by omega⟩
    have g1 := Equiv.Perm.not_between_of_step ht hstep r1 hc
    have g2 := Equiv.Perm.not_between_of_step ht hstep (i := D.opp (Δ.cutNext w)) (j := w)
      (by rw [Δ.cutNext_opp_cutNext]; exact r2) hc.symm
    rw [Δ.cutNext_opp_cutNext] at g2
    have hd : t w ≠ t (D.opp (Δ.cutNext w)) := fun e => by
      have e' := congrArg D.opp (ht e)
      rw [D.opp_opp] at e'
      exact hturn e'.symm
    have hd' : t (Δ.cutNext w) ≠ t (D.opp (Δ.cutNext w)) := fun e => D.opp_ne _ (ht e).symm
    omega
  have hturn : ∀ w, Δ.joinedSetoid w x₀ → w ≠ D.opp x₀ → w ≠ D.opp y →
      Δ.cutNext w ≠ D.opp w := by
    intro w hw h0 h1 e
    have hin : Δ.inside (D.opp w).1 = true :=
      (Δ.inside_eq_of_joined (hJ hw).2).trans (Δ.inside_innerEnd k)
    obtain ⟨j, hj⟩ := Δ.exists_innerEnd_of_cutEdge_eq hin (by rw [← cutNext_apply, e])
    rcases honly j (hj ▸ Setoid.symm' _ (hJ hw).2) with rfl | rfl
    · exact h0 (by rw [hx₀, ← hj, D.opp_opp])
    · exact h1 (by rw [hy, ← hj, D.opp_opp])
  have first : ∀ w, Δ.joinedSetoid w x₀ → (t w < t (D.opp w) ↔ t w ≤ t (D.opp y)) := by
    intro w hw
    obtain ⟨n, rfl⟩ := (Δ.sameCycle_innerEnd_of_joined hw).symm.exists_nat_pow_eq
    clear hw
    have hT : t x₀ ≤ t (D.opp y) := hlow _ (hJ (Setoid.symm' _ hjl)).2
    have h00 : t x₀ < t (D.opp x₀) :=
      lt_of_le_of_ne (hlow _ (Δ.joined_opp _)) fun e => D.opp_ne x₀ (ht e).symm
    induction n with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      exact iff_of_true h00 hT
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      generalize hwdef : (Δ.cutNext ^ n) x₀ = w at ih ⊢
      have hw : Δ.joinedSetoid w x₀ :=
        Setoid.symm' _ (Δ.joined_of_sameCycle ⟨n, by rw [zpow_natCast, hwdef]⟩)
      by_cases h0 : w = D.opp x₀
      · rw [h0, Δ.cutNext_opp_innerEnd]
        exact iff_of_true h00 hT
      by_cases h1 : w = D.opp y
      · rw [h1, show Δ.cutNext (D.opp y) = y from Δ.cutNext_opp_innerEnd l]
        refine iff_of_false ?_ ?_ <;> omega
      refine (pres w hw h0 (hturn w hw h0 h1)).symm.trans (ih.trans ?_)
      have r1 := rise w hw h0
      have hT' := Equiv.Perm.not_between_of_step ht hstep r1
        ((Δ.sameCycle_innerEnd_of_joined hw).trans
          (Δ.sameCycle_innerEnd_of_joined (hJ (Setoid.symm' _ hjl)).2).symm)
      have : t w ≠ t (D.opp y) := fun e => h1 (ht e)
      omega
  refine ⟨rise z hz, first z hz, ?_, fun hh => ?_⟩
  · have h1 := first z hz
    have h2 := first (D.opp z) (hJ hz).2
    rw [D.opp_opp] at h2
    have : t z ≠ t (D.opp z) := fun e => D.opp_ne z (ht e).symm
    omega
  · refine pres z hz (fun e => ?_) hh
    rw [e, D.opp_opp, Δ.cutNext_opp_innerEnd] at hh
    exact hh rfl

/-- **Layouts exist**, with either arc below and with either end of each arc low. -/
theorem exists_layout {m : ZMod 4 → ZMod 4} (hm : ∀ k, m k ≠ k)
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    {k₁ k₂ : ZMod 4} (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) :
    ∃ h zone, Δ.IsLayout m k₁ k₂ h zone := by
  classical
  have hnot12 : ¬ Δ.joinedSetoid (Δ.innerEnd k₁) (Δ.innerEnd k₂) := fun hh => by
    rcases (hj k₁ k₂).1 hh with e | e
    · exact h21 e
    · exact h2m e
  have hk : ∀ k, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd k₁) ∨
      Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd k₂) := by
    have key : ∀ a b c d : ZMod 4, a ≠ b → c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
        ∀ k, (k = a ∨ k = b) ∨ k = c ∨ k = d := by decide
    intro k
    rcases key _ _ _ _ (hm k₁).symm (hm k₂).symm h21 h2m
        (fun e => hnot12 (Setoid.symm' _ ((hj k₂ k₁).2 (Or.inr e.symm))))
        (fun e => hnot12 (Setoid.trans' _ ((hj k₁ (m k₁)).2 (Or.inr rfl))
          (Setoid.symm' _ ((hj k₂ (m k₁)).2 (Or.inr e.symm))))) k with h | h
    · exact Or.inl (Setoid.symm' _ ((hj k₁ k).2 h))
    · exact Or.inr (Setoid.symm' _ ((hj k₂ k).2 h))
  -- times on the cycles, least at the low ends
  let base : D.Dart → D.Dart := fun x =>
    if Δ.joinedSetoid x (Δ.innerEnd k₁) then Δ.innerEnd k₁
    else if Δ.joinedSetoid x (Δ.innerEnd k₂) then Δ.innerEnd k₂
    else (Quotient.mk (Equiv.Perm.SameCycle.setoid Δ.cutNext) x).out
  have hb : ∀ x, Δ.cutNext.SameCycle x (base x) := fun x => by
    show Δ.cutNext.SameCycle x (if _ then _ else _)
    split_ifs with h1 h2
    · exact Δ.sameCycle_innerEnd_of_joined h1
    · exact Δ.sameCycle_innerEnd_of_joined h2
    · exact Equiv.Perm.SameCycle.symm
        (Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid Δ.cutNext) x)))
  have htr : ∀ {x y}, Δ.joinedSetoid x y → ∀ z, Δ.joinedSetoid x z ↔ Δ.joinedSetoid y z :=
    fun hxy z => ⟨Setoid.trans' _ (Setoid.symm' _ hxy), Setoid.trans' _ hxy⟩
  have hbc : ∀ x y, Δ.cutNext.SameCycle x y → base x = base y := by
    intro x y hxy
    have e := htr (Δ.joined_of_sameCycle hxy)
    simp only [base, e, Quotient.sound (s := Equiv.Perm.SameCycle.setoid Δ.cutNext) hxy]
  obtain ⟨t, htinj, hstep, hsep, hbase, -⟩ := LinkPoly.Descent.exists_cycle_times_of_base
    Δ.cutNext base hb hbc (fun x => (Fintype.equivFin D.Dart x : ℕ))
    (Fin.val_injective.comp (Equiv.injective _))
  -- the two arcs
  have harc : ∀ k, (k = k₁ ∨ k = k₂) → ∀ z, Δ.joinedSetoid z (Δ.innerEnd k) →
      (t (Δ.innerEnd k) ≤ t z) ∧ _ := fun k hk' =>
    have hlow : ∀ z, Δ.joinedSetoid z (Δ.innerEnd k) → t (Δ.innerEnd k) ≤ t z := fun z hz => by
      refine le_of_eq_of_le (congrArg t ?_) (hbase z)
      show _ = if _ then _ else _
      rcases hk' with rfl | rfl
      · rw [if_pos hz]
      · rw [if_neg fun h1 => hnot12 (Setoid.trans' _ (Setoid.symm' _ h1) hz), if_pos hz]
    fun z hz => ⟨hlow z hz, Δ.arc_times htinj hstep (hm k) ((hj k (m k)).2 (Or.inr rfl))
      (fun j => (hj k j).1) hlow hz⟩
  let layer : D.Dart → Fin 4 := fun d =>
    if Δ.joinedSetoid d (Δ.innerEnd k₁) then 1
    else if Δ.joinedSetoid d (Δ.innerEnd k₂) then 2 else 3
  have hlayer : ∀ {x y}, Δ.joinedSetoid x y → layer x = layer y := fun hxy => by
    simp only [layer, htr hxy]
  have hlayer₁ : ∀ d, layer d = 1 → Δ.joinedSetoid d (Δ.innerEnd k₁) := fun d hd => by
    by_contra hh
    simp only [layer, if_neg hh] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  have hlayer₂ : ∀ d, layer d = 2 → Δ.joinedSetoid d (Δ.innerEnd k₂) := fun d hd => by
    by_contra hh
    simp only [layer, if_neg hh] at hd
    split_ifs at hd <;> exact absurd hd (by decide)
  -- the step of an arc inside keeps the earlier darts earlier
  have hfirst : ∀ d, Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true →
      Δ.cutNext (D.opp (D.edge d)) = d ∧
        (t (D.opp (D.edge d)) < t (D.edge d) ↔ t d < t (D.opp d)) := by
    intro d hd hd'
    have es : Δ.cutNext (D.opp (D.edge d)) = d := by
      rw [cutNext_apply, D.opp_opp, cutEdge, if_pos (by rw [D.edge_edge, hd, hd']), D.edge_edge]
    refine ⟨es, ?_⟩
    have hne : Δ.cutNext (D.opp (D.edge d)) ≠ D.opp (D.opp (D.edge d)) := by
      rw [es, D.opp_opp]
      exact (D.edge_ne d).symm
    have hin : Δ.inside (D.opp (D.edge d)).1 = true := hd'
    have key : t (D.opp (D.edge d)) < t (D.opp (D.opp (D.edge d))) ↔
        t (Δ.cutNext (D.opp (D.edge d))) < t (D.opp (Δ.cutNext (D.opp (D.edge d)))) := by
      by_cases h1 : Δ.joinedSetoid (D.opp (D.edge d)) (Δ.innerEnd k₁)
      · exact (harc k₁ (Or.inl rfl) _ h1).2.2.2.2 hne
      by_cases h2 : Δ.joinedSetoid (D.opp (D.edge d)) (Δ.innerEnd k₂)
      · exact (harc k₂ (Or.inr rfl) _ h2).2.2.2.2 hne
      have hnsc := Δ.not_sameCycle_opp hin fun k hh => (hk k).elim
        (fun e => h1 (Setoid.trans' _ hh e)) fun e => h2 (Setoid.trans' _ hh e)
      have c1 : Δ.cutNext.SameCycle (D.opp (D.edge d)) (Δ.cutNext (D.opp (D.edge d))) :=
        Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      have c2 := Δ.sameCycle_opp c1
      refine ⟨fun hf => hsep _ _ hnsc hf _ _ c1 c2, fun hf => ?_⟩
      exact hsep _ _ (fun e => hnsc (c1.trans (e.trans c2.symm))) hf _ _ c1.symm c2.symm
    rwa [D.opp_opp, es] at key
  let B : ℕ := (Finset.univ.sup t) + 1
  have hB : ∀ x, t x < B := fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
  let h : D.Dart → ℕ := fun d => (layer d : ℕ) * B + min (t d) (t (D.opp d))
  have hh_lt : ∀ d, h d < (layer d : ℕ) * B + B := fun d =>
    Nat.add_lt_add_left (lt_of_le_of_lt (min_le_left _ _) (hB d)) _
  have hzlt : ∀ d d', layer d < layer d' → h d < h d' := by
    intro d d' hlt
    have h1 := hh_lt d
    have : ((layer d : ℕ) + 1) * B ≤ (layer d' : ℕ) * B := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    have : (layer d' : ℕ) * B ≤ h d' := Nat.le_add_right _ _
    omega
  have hmin : ∀ d d', layer d = layer d' → (h d ≤ h d' ↔
      min (t d) (t (D.opp d)) ≤ min (t d') (t (D.opp d'))) := fun d d' e => by
    simp only [h, e, Nat.add_le_add_iff_left]
  -- two arcs cut at one level in one layer
  have hcut : ∀ z T (d d' : D.Dart), Δ.inside d.1 = true → Δ.inside (D.edge d).1 = true →
      Δ.inside d'.1 = true → Δ.inside (D.edge d').1 = true → layer d = z → layer d' = z →
      h (D.edge d) < T → T ≤ h d → h (D.edge d') < T → T ≤ h d' →
      (z = 1 ∨ z = 2 → d = d') ∧ ((t d < t (D.opp d) ↔ t d' < t (D.opp d')) → d = d') := by
    intro z T d d' hd hde hd' hde' hz hz' h1 h2 h3 h4
    have le := hlayer (x := d) (y := D.edge d) (Relation.EqvGen.rel _ _ (Or.inl
      (show D.edge d = Δ.cutEdge d from (if_pos (by rw [hd, hde])).symm)))
    have le' := hlayer (x := d') (y := D.edge d') (Relation.EqvGen.rel _ _ (Or.inl
      (show D.edge d' = Δ.cutEdge d' from (if_pos (by rw [hd', hde'])).symm)))
    simp only [h, ← le, ← le', hz, hz'] at h1 h2 h3 h4
    obtain ⟨es, ef⟩ := hfirst d hd hde
    obtain ⟨es', ef'⟩ := hfirst d' hd' hde'
    obtain ⟨rs, rf⟩ := hfirst (D.edge d) hde (by rw [D.edge_edge]; exact hd)
    obtain ⟨rs', rf'⟩ := hfirst (D.edge d') hde' (by rw [D.edge_edge]; exact hd')
    rw [D.edge_edge] at rs rf rs' rf'
    have one : (t d < t (D.opp d) ↔ t d' < t (D.opp d')) → d = d' := by
      intro hiff
      by_cases hf : t d < t (D.opp d)
      · -- both rise
        have hi := ef.2 hf
        have hi' := ef'.2 (hiff.1 hf)
        rw [← es] at h2 hf ⊢
        rw [← es'] at h4 ⊢
        refine congrArg Δ.cutNext ?_
        generalize hu : D.opp (D.edge d) = i at *
        generalize hu' : D.opp (D.edge d') = i' at *
        have hlt : t i < t (Δ.cutNext i) := by omega
        have hlt' : t i' < t (Δ.cutNext i') := by omega
        by_cases hsc : Δ.cutNext.SameCycle i i'
        · have g := Equiv.Perm.not_between_of_step htinj hstep hlt hsc
          have g' := Equiv.Perm.not_between_of_step htinj hstep hlt' hsc.symm
          exact htinj (by omega)
        · exfalso
          have s1 : ∀ j, Δ.cutNext.SameCycle j (Δ.cutNext j) := fun j =>
            Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
          rcases lt_trichotomy (t i) (t i') with g | g | g
          · have := hsep i i' hsc g _ i' (s1 i) (Equiv.Perm.SameCycle.refl _ _)
            omega
          · exact hsc (by rw [htinj g])
          · have := hsep i' i (fun e => hsc e.symm) g _ i (s1 i') (Equiv.Perm.SameCycle.refl _ _)
            omega
      · -- both fall
        have hf' : ¬ t d' < t (D.opp d') := fun e => hf (hiff.2 e)
        have n1 : t d ≠ t (D.opp d) := fun e => D.opp_ne d (htinj e).symm
        have n2 : t d' ≠ t (D.opp d') := fun e => D.opp_ne d' (htinj e).symm
        have hi := rf.1 (by omega)
        have hi' := rf'.1 (by omega)
        have g1 := (hstep (D.opp d)).resolve_left (by rw [rs]; omega)
        have g2 := (hstep (D.opp d')).resolve_left (by rw [rs']; omega)
        rw [rs] at g1
        rw [rs'] at g2
        refine D.oppPerm.injective (show D.opp d = D.opp d' from ?_)
        by_cases hsc : Δ.cutNext.SameCycle (D.opp d) (D.opp d')
        · exact htinj (le_antisymm (g2 _ hsc.symm).2 (g1 _ hsc).2)
        · exfalso
          have s1 : Δ.cutNext.SameCycle (D.opp d) (D.edge d) := ⟨1, by rw [zpow_one, rs]⟩
          have s2 : Δ.cutNext.SameCycle (D.opp d') (D.edge d') := ⟨1, by rw [zpow_one, rs']⟩
          rcases lt_trichotomy (t (D.opp d)) (t (D.opp d')) with g | g | g
          · have := hsep _ _ hsc g _ _ (Equiv.Perm.SameCycle.refl _ _) s2
            omega
          · exact hsc (by rw [htinj g])
          · have := hsep _ _ (fun e => hsc e.symm) g _ _ (Equiv.Perm.SameCycle.refl _ _) s1
            omega
    refine ⟨fun hz12 => one ?_, one⟩
    -- on an arc both rise
    have up : ∀ x, Δ.inside x.1 = true → Δ.inside (D.edge x).1 = true → layer x = z →
        (t (D.opp x) < t x → min (t (D.edge x)) (t (D.opp (D.edge x))) <
          min (t x) (t (D.opp x)) → False) := by
      intro x hx hxe hxz hf hlt
      obtain ⟨xs, xf⟩ := hfirst (D.edge x) hxe (by rw [D.edge_edge]; exact hx)
      rw [D.edge_edge] at xs xf
      have hr : t (D.opp x) < t (Δ.cutNext (D.opp x)) := by
        have hJ : ∃ k, (k = k₁ ∨ k = k₂) ∧ Δ.joinedSetoid (D.opp x) (Δ.innerEnd k) := by
          rcases hz12 with e | e
          · exact ⟨k₁, Or.inl rfl, Setoid.trans' _ (Δ.joined_opp x) (hlayer₁ x (hxz.trans e))⟩
          · exact ⟨k₂, Or.inr rfl, Setoid.trans' _ (Δ.joined_opp x) (hlayer₂ x (hxz.trans e))⟩
        obtain ⟨k, hk', hJ⟩ := hJ
        refine (harc k hk' _ hJ).2.1 fun e => D.edge_ne x ?_
        rw [← xs, e, Δ.cutNext_opp_innerEnd]
        exact (D.oppPerm.injective e).symm
      rw [xs] at hr
      have := xf.1 hf
      omega
    have n1 : t d ≠ t (D.opp d) := fun e => D.opp_ne d (htinj e).symm
    have n2 : t d' ≠ t (D.opp d') := fun e => D.opp_ne d' (htinj e).symm
    have u1 : t d < t (D.opp d) := by
      by_contra hf
      exact up d hd hde hz (by omega) (by omega)
    have u2 : t d' < t (D.opp d') := by
      by_contra hf
      exact up d' hd' hde' hz' (by omega) (by omega)
    exact iff_of_true u1 u2
  have hext : ∀ k, (k = k₁ ∨ k = k₂) → ∀ d, Δ.joinedSetoid d (Δ.innerEnd k) →
      h (Δ.innerEnd k) ≤ h d ∧ h d ≤ h (Δ.innerEnd (m k)) := by
    intro k hk' d hJ
    have hJo := Setoid.trans' _ (Δ.joined_opp d) hJ
    have hJm : Δ.joinedSetoid (Δ.innerEnd (m k)) (Δ.innerEnd k) :=
      Setoid.symm' _ ((hj k (m k)).2 (Or.inr rfl))
    rw [hmin _ _ (hlayer hJ).symm, hmin _ _ ((hlayer hJ).trans (hlayer hJm).symm)]
    exact ⟨le_min (le_trans (min_le_left _ _) (harc k hk' d hJ).1)
      (le_trans (min_le_left _ _) (harc k hk' _ hJo).1), (harc k hk' d hJ).2.2.2.1⟩
  refine ⟨h, layer, fun d => ⟨?_, hlayer (Δ.joined_opp d)⟩, fun d d' _ _ e => ?_,
    fun d d' _ _ hlt => hzlt d d' hlt,
    fun d hd hd' => (hlayer (Relation.EqvGen.rel _ _ (Or.inl (show D.edge d = Δ.cutEdge d from
      (if_pos (by rw [hd, hd'])).symm)))).symm, fun k => ?_,
    fun d _ hz => hext k₁ (Or.inl rfl) d (hlayer₁ d hz),
    fun d _ hz => hext k₂ (Or.inr rfl) d (hlayer₂ d hz), fun z hz T => ?_, fun z hz T => ?_⟩
  · simp only [h, hlayer (Δ.joined_opp d), D.opp_opp, min_comm]
  · have hl : layer d = layer d' := by
      rcases lt_trichotomy (layer d) (layer d') with h1 | h1 | h1
      · exact absurd e (hzlt d d' h1).ne
      · exact h1
      · exact absurd e (hzlt d' d h1).ne'
    simp only [h, hl, Nat.add_left_cancel_iff] at e
    rcases min_choice (t d) (t (D.opp d)) with a | a <;>
      rcases min_choice (t d') (t (D.opp d')) with b | b <;> rw [a, b] at e
    · exact Or.inl (htinj e).symm
    · exact Or.inr (by rw [htinj e, D.opp_opp])
    · exact Or.inr (htinj e).symm
    · exact Or.inl (D.oppPerm.injective (htinj e)).symm
  · by_cases hk1 : k = k₁ ∨ k = m k₁
    · rw [if_pos hk1]
      exact if_pos (Setoid.symm' _ ((hj k₁ k).2 hk1))
    · rw [if_neg hk1]
      have h1 : ¬ Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd k₁) := fun hh =>
        hk1 ((hj k₁ k).1 (Setoid.symm' _ hh))
      exact (if_neg h1).trans (if_pos ((hk k).resolve_left h1))
  · refine Finset.card_le_one.2 fun d hd d' hd' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact (hcut z T d d' hd.1 hd.2.1 hd'.1 hd'.2.1 hd.2.2.1 hd'.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      hd'.2.2.2.1 hd'.2.2.2.2).1 hz
  · refine le_of_le_of_eq (Finset.card_le_card_of_injOn (fun d => decide (t d < t (D.opp d)))
      (fun _ _ => Finset.mem_univ _) ?_) (Finset.card_univ.trans Fintype.card_bool)
    intro d hd d' hd' e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hd hd'
    exact (hcut z T d d' hd.1 hd.2.1 hd'.1 hd'.2.1 hd.2.2.1 hd'.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      hd'.2.2.2.1 hd'.2.2.2.2).2 (decide_eq_decide.1 e)

end CutDisc

end PD

end Diagram
