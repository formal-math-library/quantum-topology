/-
The designed grid of a braid word with blocks and twisted weights.
-/
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Dowlin.DesignedWeights
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.FloerLinks.Detection.TwistedCube.FamilyMap
import Canon.Lemmas.FloerLinks.Detection.TwistedWeights

/-!
# The twisted designed grid as a grid with blocks

Let the row `R` of the designed grid of a braid word be outside the blocks and the column `c` be
no column of a block.  The twist of the weights by `t` in the cells of `R` then changes no line
through a block, so the weights outside the blocks make a grid with blocks,
`FloerLinks.Detection.twistedBlockGrid`, whose family has the twisted weights of the marks as
values at the crossings and the potential of these weights as total square.  A change of rings
carries it to the twist by the image of `t`; at `t = 1` it is the untwisted grid.

## Main declarations

* `FloerLinks.Detection.twistedBlockGrid`.
* `FloerLinks.Detection.value_twistedBlockGrid`: the value at the crossings.
* `FloerLinks.Detection.totalOmega_twistedBlockGrid`: the total square.
* `FloerLinks.Detection.mapGrid_twistedBlockGrid`,
  `FloerLinks.Detection.twistedBlockGrid_one`: changes of rings.
-/

open Finset Function Dowlin Grid Grid.BraidGrid

namespace FloerLinks.Detection

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {k B : Type*} [CommRing k] [CommRing B]
  (φ : MvPolynomial (Fin (size w)) k →+* B) (t : B) (R c : Fin (size w))

/-- The twisted weights outside the blocks, one on the cells of the blocks. -/
noncomputable def twistedOutsideWeight (p : Fin (size w) × Fin (size w)) : B :=
  if p.2 = R then twistWeight (diagram w fun _ => false) φ t R c p
  else φ (outsideWeight w k p)

variable (hR : ∀ j, R ∉ pointRows (blockPoint w j)) (hc : ∀ j, c ∉ pointCols (blockPoint w j))

include hR in
/-- The column of the `X` of the row of the twist does not depend on the choices at the blocks. -/
theorem symm_X_of_notMem (r r' : Fin w.length → Bool) :
    (diagram w r).X.symm R = (diagram w r').X.symm R := by
  obtain ⟨a, ha⟩ : ∃ a, a = (diagram w r).X.symm R := ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := (colIdx w).surjective a
  have h := diagram_X_eq_of_notMem w r r' (c := x) (i := R) (fun j _ => hR j)
    (by rw [ha, Equiv.apply_symm_apply])
  rw [← ha, Equiv.eq_symm_apply]
  exact h.symm

include hR in
/-- The column of the `X` of the row of the twist is outside the blocks. -/
theorem symm_X_notMem_pointCols (r : Fin w.length → Bool) (j : Fin w.length) :
    (diagram w r).X.symm R ∉ pointCols (blockPoint w j) := fun h => by
  obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 h
  have := diagram_X_exit_mem w r j e
  rw [← he, Equiv.apply_symm_apply] at this
  exact hR j this

include hR in
/-- The twisted weights of the marks do not depend on the choices in the row of the twist. -/
theorem twistWeight_eq_of_row (r r' : Fin w.length → Bool) {p : Fin (size w) × Fin (size w)}
    (hp : p.2 = R) :
    twistWeight (diagram w r) φ t R c p = twistWeight (diagram w r') φ t R c p := by
  obtain ⟨a, i⟩ := p
  obtain rfl : i = R := hp
  have hX := symm_X_of_notMem w i hR r r'
  have hw : (diagram w r).markWeight k (a, i) = (diagram w r').markWeight k (a, i) := by
    have hno : ¬∃ j, a ∈ pointCols (blockPoint w j) ∧ i ∈ pointRows (blockPoint w j) :=
      fun ⟨j, _, h⟩ => hR j h
    exact (outsideWeight_of_notMem w k r (p := (a, i)) hno).symm.trans
      (outsideWeight_of_notMem w k r' (p := (a, i)) hno)
  simp only [twistWeight, Function.update_apply, Prod.mk.injEq, and_true, hX,
    show (diagram w r).O = (diagram w r').O from rfl, Function.comp_apply, hw]

variable (hm : 0 < m)

/-- **The twisted designed grid with blocks.** -/
noncomputable def twistedBlockGrid : BlockGrid B (size w) w.length where
  point := blockPoint w
  weight := twistedOutsideWeight w φ t R c
  two_le := (blockGrid w k hm).two_le
  rows_disjoint _ _ h := disjoint_pointRows_blockPoint w h
  cols_disjoint _ _ h := disjoint_pointCols_blockPoint w h
  weight_block j := by
    funext p
    unfold offBlock
    split_ifs with hp
    · have hmem : p.1 ∈ pointCols (blockPoint w j) ∧ p.2 ∈ pointRows (blockPoint w j) := by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp [pointCols, pointRows]
      rw [twistedOutsideWeight, if_neg fun e : p.2 = R => hR j (e ▸ hmem.2),
        outsideWeight_of_mem w k hmem.1 hmem.2, map_one]
    · rfl

include hR hc in
/-- Away from the row of the twist and the two columns it changes, the weights are untwisted. -/
theorem prod_twistedOutsideWeight (j : Fin w.length) :
    (∀ i ∈ pointRows (blockPoint w j),
      ∏ a, twistedOutsideWeight w φ t R c (a, i) = φ (∏ a, outsideWeight w k (a, i))) ∧
    ∀ a ∈ pointCols (blockPoint w j),
      ∏ i, twistedOutsideWeight w φ t R c (a, i) = φ (∏ i, outsideWeight w k (a, i)) := by
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · rw [map_prod]
    exact prod_congr rfl fun a _ => if_neg fun e : i = R => hR j (e ▸ hi)
  · rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [twistedOutsideWeight]
    split_ifs with e
    · obtain rfl : i = R := e
      have hno : ¬∃ j', a ∈ pointCols (blockPoint w j') ∧ i ∈ pointRows (blockPoint w j') :=
        fun ⟨j', _, h⟩ => hR j' h
      rw [outsideWeight_of_notMem w k (fun _ => false) (p := (a, i)) hno, twistWeight,
        update_of_ne (fun e' => hc j (by rwa [show a = c from congrArg Prod.fst e'] at ha)),
        update_of_ne (fun e' => symm_X_notMem_pointCols w i hR _ j (by
          rwa [show a = _ from congrArg Prod.fst e'] at ha))]
      rfl
    · rfl

include hc in
/-- The twist changes no line through a block. -/
theorem lines_twistedBlockGrid (j : Fin w.length) :
    (twistedBlockGrid w φ t R c hR hm).upperRow j = φ ((blockGrid w k hm).upperRow j) ∧
      (twistedBlockGrid w φ t R c hR hm).lowerRow j = φ ((blockGrid w k hm).lowerRow j) ∧
      (twistedBlockGrid w φ t R c hR hm).leftCol j = φ ((blockGrid w k hm).leftCol j) ∧
      (twistedBlockGrid w φ t R c hR hm).rightCol j = φ ((blockGrid w k hm).rightCol j) := by
  obtain ⟨h₁, h₂⟩ := prod_twistedOutsideWeight w φ t R c hR hc j
  exact ⟨h₁ (blockPoint w j).2 (by simp [pointRows]),
    h₁ (predCircle (blockPoint w j).2) (by simp [pointRows]),
    h₂ (predCircle (blockPoint w j).1) (by simp [pointCols]),
    h₂ (blockPoint w j).1 (by simp [pointCols])⟩

include hc in
/-- The twist changes no slope. -/
theorem slope_twistedBlockGrid (j : Fin w.length) (b : Bool) :
    (twistedBlockGrid w φ t R c hR hm).slope j b = φ ((blockGrid w k hm).slope j b) := by
  obtain ⟨hU, hL, hW, hE⟩ := lines_twistedBlockGrid w φ t R c hR hc hm j
  cases b <;> simp [BlockGrid.slope, hU, hL, hW, hE]

variable [Invertible (2 : B)] [Invertible (2 : MvPolynomial (Fin (size w)) k)]

include hc in
/-- **The values of the twisted family are the twisted weights of the marks.** -/
theorem weightAt_twistedBlockGrid (r : Fin w.length → Bool) :
    (twistedBlockGrid w φ t R c hR hm).weightAt (RingHom.id _)
        (twistedBlockGrid w φ t R c hR hm).mid (fun j => sgn w j ^^ r j)
        (fun j => ⅟2 * (twistedBlockGrid w φ t R c hR hm).slope j (!(sgn w j ^^ r j))) =
      twistWeight (diagram w r) φ t R c := by
  have hmid : (twistedBlockGrid w φ t R c hR hm).mid = φ ∘ (blockGrid w k hm).mid :=
    funext fun j => by
      obtain ⟨hU, hL, hW, hE⟩ := lines_twistedBlockGrid w φ t R c hR hc hm j
      simp [BlockGrid.mid, hU, hL, hW, hE, map_invOf_two φ]
  have hslope : (fun j => ⅟2 * (twistedBlockGrid w φ t R c hR hm).slope j (!(sgn w j ^^ r j))) =
      φ ∘ fun j => ⅟2 * (blockGrid w k hm).slope j (!(sgn w j ^^ r j)) := funext fun j => by
    simp [slope_twistedBlockGrid w φ t R c hR hc hm, map_invOf_two φ]
  have h₀ := congrArg (fun W => φ ∘ W) (weightAt_blockGrid w k hm r)
  rw [BlockGrid.map_weightAt, RingHom.comp_id] at h₀
  funext p
  by_cases hp : p.2 = R
  · have hone : ∀ j, cornerWeight (blockPoint w j) (BlockGrid.choiceValues (sgn w j ^^ r j)
        ((RingHom.id B) ((twistedBlockGrid w φ t R c hR hm).mid j))
        (⅟2 * (twistedBlockGrid w φ t R c hR hm).slope j (!(sgn w j ^^ r j)))) p = 1 := fun j => by
      have hd : p.2 ∉ pointRows (blockPoint w j) := hp ▸ hR j
      simp only [pointRows, mem_insert, mem_singleton, not_or] at hd
      simp [cornerWeight, Prod.ext_iff, hd.1, hd.2]
    rw [BlockGrid.weightAt, Pi.mul_apply, Finset.prod_apply,
      show (twistedBlockGrid w φ t R c hR hm).point = blockPoint w from rfl,
      Finset.prod_eq_one fun j _ => hone j, mul_one]
    show (RingHom.id B) (twistedOutsideWeight w φ t R c p) = _
    rw [RingHom.id_apply, twistedOutsideWeight, if_pos hp]
    exact twistWeight_eq_of_row w φ t R c hR _ r hp
  · rw [twistWeight_of_row_ne _ φ t R c hp]
    show _ = (φ ∘ (diagram w r).markWeight k) p
    rw [← h₀, hmid, hslope]
    simp only [BlockGrid.weightAt, Pi.mul_apply, Function.comp_apply, RingHom.id_apply,
      Finset.prod_apply]
    congr 1
    exact if_neg hp

variable (S : SignAssignment (size w))

include hc in
/-- **The value at the crossings** is the weighted complex of the twisted weights of the marks. -/
theorem value_twistedBlockGrid :
    ((twistedBlockGrid w φ t R c hR hm).family S).value ⅟2 (sgn w) =
      weightedMatrix S (twistWeight (diagram w (crossings w)) φ t R c) := by
  rw [← weightAt_twistedBlockGrid w φ t R c hR hc hm (crossings w), Family.value,
    BlockGrid.map_family_mat]
  simp only [crossings, Bool.xor_false]
  congr 2
  · exact RingHom.ext fun a => MvPolynomial.eval_C a
  · funext j
    exact MvPolynomial.eval_X _

include hc in
/-- **The total square** is the potential of the twisted weights: `(t ^ 2 - 1) U ^ 2`, `U` the
variable of the `O` of the row, less `t - 1` times the weight of the column. -/
theorem totalOmega_twistedBlockGrid (hO : c ≠ (diagram w (crossings w)).O.symm R)
    (hX : c ≠ (diagram w (crossings w)).X.symm R) :
    ((twistedBlockGrid w φ t R c hR hm).family S).totalOmega ⅟2 =
      (t * t - 1) * φ (MvPolynomial.X ((diagram w (crossings w)).O.symm R)) ^ 2 -
        (t - 1) * φ (MvPolynomial.X c * (MvPolynomial.X c +
          MvPolynomial.X ((diagram w (crossings w)).O.symm ((diagram w (crossings w)).X c)))) := by
  rw [BlockGrid.totalOmega_family _ S fun j => sgn w j ^^ crossings w j,
    weightAt_twistedBlockGrid w φ t R c hR hc hm, potential_twistWeight _ _ _ _ _ hO hX]

omit [Invertible (2 : B)] [Invertible (2 : MvPolynomial (Fin (size w)) k)] in
/-- **A change of rings carries the twist to the twist by the image.** -/
theorem mapGrid_twistedBlockGrid {B' : Type*} [CommRing B'] (ψ : B →+* B') :
    mapGrid ψ (twistedBlockGrid w φ t R c hR hm) =
      twistedBlockGrid w (ψ.comp φ) (ψ t) R c hR hm := by
  simp only [mapGrid, twistedBlockGrid, BlockGrid.mk.injEq, true_and]
  funext p
  simp only [twistedOutsideWeight, Function.comp_apply, apply_ite ψ, twistWeight,
    Function.update_apply, RingHom.comp_apply, map_add, map_mul]

omit [Invertible (2 : B)] [Invertible (2 : MvPolynomial (Fin (size w)) k)] in
/-- **The twist by one is the image of the untwisted grid.** -/
theorem twistedBlockGrid_one (hO : c ≠ (diagram w (crossings w)).O.symm R)
    (hX : c ≠ (diagram w (crossings w)).X.symm R) :
    twistedBlockGrid w φ 1 R c hR hm = mapGrid φ (blockGrid w k hm) := by
  simp only [mapGrid, twistedBlockGrid, blockGrid, BlockGrid.mk.injEq, true_and]
  funext p
  unfold twistedOutsideWeight
  split_ifs with hp
  · obtain ⟨a, i⟩ := p
    obtain rfl : i = R := hp
    rw [twistWeight_one _ φ i c hO hX, Function.comp_apply, Function.comp_apply,
      outsideWeight_of_notMem w k (crossings w) (p := (a, i)) fun ⟨j, _, h⟩ => hR j h]
  · rfl

end FloerLinks.Detection
