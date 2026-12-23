/-
From the Khovanov homology of a code to the cube of circles of its points.
-/
import Canon.Lemmas.Khovanov.CableBound.CubeRank
import Canon.Lemmas.Khovanov.CableBound.ModTwo
import Canon.Lemmas.Khovanov.ColourCycle.Points

/-!
# The cube of circles of a code with points

Points of a code without loops, one end of every arc and every other dart at every crossing, give
a cube of circles by a permutation: the arcs are the points and the circles of the states are
those of the code.  So the rational Khovanov homology of the code is at most as large, in every
bidegree, as the rank of this cube modulo two in the symmetric bidegree.

## Main definitions and results

* `KhovanovB.PermCube.ofPoints`: the cube, with `step_ofPoints`.
* `KhovanovB.PermCube.finrank_homology_le_rank_ofPoints`: the bound.
-/

namespace KhovanovB

namespace PermCube

open Function Equiv Diagram CubeCommutes ReidemeisterII CubeFace Module

variable {D : PD} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem mark_ofPoints_injective (Q : ColourCycle.Points D α) :
    Injective fun m : Fin D.numCrossings × Bool => bif m.2 then Q.b m.1 else Q.a m.1 := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ h
  have hc : c = c' := by
    have h1 := congrArg (fun x => (Q.ι x).1) h
    cases b <;> cases b' <;> simpa [Q.a_fst, Q.b_fst] using h1
  subst hc
  cases b <;> cases b' <;> simp_all [Q.a_ne_b c, (Q.a_ne_b c).symm]

/-- The cube of circles of the points of a code. -/
def ofPoints (Q : ColourCycle.Points D α) : PermCube D.numCrossings where
  Pt := α
  flow := Q.perm fun _ => false
  mark m := bif m.2 then Q.b m.1 else Q.a m.1
  mark_injective := mark_ofPoints_injective Q

/-- The successor of a point in a state. -/
theorem step_ofPoints (Q : ColourCycle.Points D α) (s : D.State) :
    (ofPoints Q).step s = Q.perm s := by
  induction hk : (Finset.univ.filter fun c => s c = true).card generalizing s with
  | zero =>
    obtain rfl : s = fun _ => false := by
      funext c
      have := Finset.card_eq_zero.1 hk
      simpa using Finset.filter_eq_empty_iff.1 this (Finset.mem_univ c)
    exact (ofPoints Q).step_zero
  | succ k ih =>
    obtain ⟨c, hc⟩ : ∃ c, s c = true := by
      obtain ⟨c, hc⟩ := Finset.card_pos.1
        (by omega : 0 < (Finset.univ.filter fun c => s c = true).card)
      exact ⟨c, (Finset.mem_filter.1 hc).2⟩
    have hupd : s = update (update s c false) c true := by
      rw [update_idem, ← hc, update_eq_self]
    have hcard : (Finset.univ.filter fun d => update s c false d = true).card = k := by
      have h : (Finset.univ.filter fun d => update s c false d = true) =
          (Finset.univ.filter fun d => s d = true).erase c := by
        ext d
        rcases eq_or_ne d c with rfl | hd
        · simp
        · simp [hd]
      rw [h, Finset.card_erase_of_mem (by simp [hc]), hk]
      omega
    rw [hupd, (ofPoints Q).step_update_true (update_self ..), Q.perm_update (update_self ..),
      ih _ hcard]
    rfl

/-- The circles of the code and of the cube match along the points. -/
theorem matches_ofPoints (Q : ColourCycle.Points D α) (hl : D.loops = 0) (s : D.State) :
    KhovanovR3.Matches (fun x : α => D.edgeOf (Q.ι x)) id (D.circleOf s) ((ofPoints Q).circ s) := by
  refine ⟨fun z => ?_, fun x => ⟨x, rfl⟩, fun x y => ?_⟩
  · obtain ⟨x, hx⟩ := ColourCycle.circle_surjective Q hl s (D.circleOf s z)
    exact ⟨x, hx.symm⟩
  · refine (ColourCycle.sameCycle_iff Q s x y).trans ?_
    rw [← step_ofPoints]
    exact (ofPoints Q).circ_eq_iff.symm

/-- The incidence numbers of a code modulo two form an incidence function all of whose signs are
`1`. -/
theorem isCubeIncidence_code (D : PD) :
    IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) mul₂ comul₂
      (fun _ _ => 1) (fun x y => (PlanarCube.incidence D x y : ZMod 2)) := by
  have h := CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
  refine ⟨fun x y hxy => h.support x y fun h0 => hxy ?_, fun x y c hc hy hag => ?_,
    fun x y c hc hy hag hpq => ?_, fun x y c hc hy hag hpq => ?_⟩
  · simp [PlanarCube.incidence, h0]
  · simp [PlanarCube.incidence, h.of_not_agree x y c hc hy hag]
  · simp [PlanarCube.incidence, h.split x y c hc hy hag hpq, edgeSign_cast, comul₂]
  · simp [PlanarCube.incidence, h.merge x y c hc hy hag hpq, edgeSign_cast, mul₂]

/-- The generators of the code and of the cube correspond. -/
theorem exists_genEquiv_ofPoints (Q : ColourCycle.Points D α) (hl : D.loops = 0) :
    ∃ e : EnhancedState D ≃ (ofPoints Q).Gen, ∀ x, (e x).1 = x.state ∧
      KhovanovR3.GenMatches (fun x : α => D.edgeOf (Q.ι x)) id D.circleOf (ofPoints Q).circ
        (EnhancedState.equivSigma D x) (e x) := by
  classical
  set C := ofPoints Q
  have key : ∀ x : ReidemeisterII.Gen D.Circle, ∃ x' : C.Gen, x'.1 = x.1 ∧
      KhovanovR3.GenMatches (fun x : α => D.edgeOf (Q.ι x)) id D.circleOf C.circ x x' :=
    fun x => KhovanovR3.Matches.exists_gen C.circ_surjective x (matches_ofPoints Q hl x.1)
  choose f hf1 hf2 using key
  have hbij : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun x' => ?_⟩
    · have hs : x.1 = y.1 := (hf1 x).symm.trans ((congrArg Sigma.fst hxy).trans (hf1 y))
      exact KhovanovR3.GenMatches.unique_right (fun s => D.circleOf_surjective s)
        (hf2 x).symm (hxy ▸ (hf2 y).symm) hs
    · obtain ⟨x, hx1, hx2⟩ := KhovanovR3.Matches.exists_gen (fun s => D.circleOf_surjective s) x'
        (t := x'.1) (matches_ofPoints Q hl x'.1).symm
      refine ⟨x, KhovanovR3.GenMatches.unique_right C.circ_surjective (hf2 x) hx2.symm ?_⟩
      rw [hf1, hx1]
  exact ⟨(EnhancedState.equivSigma D).trans (Equiv.ofBijective f hbij),
    fun x => ⟨hf1 _, hf2 _⟩⟩

/-- **The bound.**  In the bidegree `(i, j)` the rational Khovanov homology of a code without
loops and with points is at most the rank of its cube modulo two in the bidegree
`(2 i - w, 2 j - 3 w)`, `w` being the writhe. -/
theorem finrank_homology_le_rank_ofPoints (Q : ColourCycle.Points D α) (hl : D.loops = 0)
    (o : D.Orientation) (i j : ℤ) :
    finrank ℚ (homology ℚ D o i j) ≤
      (ofPoints Q).rank (2 * i - D.writhe o) (2 * j - 3 * D.writhe o) := by
  classical
  set C := ofPoints Q
  have hsign : ∀ c, D.sign o c = 1 ∨ D.sign o c = -1 := fun c => by
    unfold PD.sign
    split <;> simp
  have hn : ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings ∧
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        (Finset.univ.filter fun c => D.sign o c = -1).card = D.writhe o := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    constructor
    · rw [Finset.sum_congr rfl fun c _ => show _ = (1 : ℤ) by
        rcases hsign c with h | h <;> simp [h]]
      simp
    · exact Finset.sum_congr rfl fun c _ => by rcases hsign c with h | h <;> simp [h]
  refine (finrank_bracketHomology_rat_le D _ _).trans (le_of_eq ?_)
  obtain ⟨e, he⟩ := exists_genEquiv_ofPoints Q hl
  have hdeg : ∀ x, C.deg (e x) =
      (2 * x.height - D.numCrossings, 2 * x.qDegree - D.numCrossings) := fun x => by
    have hh : height (e x).1 = x.height := by rw [(he x).1]; rfl
    have hw := KhovanovR3.GenMatches.sum_label (fun s => D.circleOf_surjective s)
      C.circ_surjective (he x).2 weight
    refine Prod.ext ?_ ?_
    · simp only [deg, hh]
    · simp only [deg, hh]
      rw [show (∑ a, weight ((e x).2 a)) = _ from hw, EnhancedState.qDegree]
      congr 2
      congr 1
      show ∑ c : D.Circle x.state, weight (x.label c) = _
      unfold weight
      rw [Finset.sum_ite]
      simp
      ring
  symm
  rw [rank, MatrixRank.rank_eq_of_equiv C.mat C.deg
    ((Matrix.of (incidence D)).map fun z => (z : ZMod 2))
    (fun x => (2 * x.height - D.numCrossings, 2 * x.qDegree - D.numCrossings)) e (fun x y => ?_)
    0 0 (fun x => by rw [hdeg]; simp)]
  · obtain ⟨h1, h2⟩ := hn
    congr 1 <;> linarith
  · show ((incidence D x y : ℤ) : ZMod 2) = C.mat (e x) (e y)
    rw [incidence_eq_planarCube D.isPlanar]
    have hI := isCubeIncidence_code D
    by_cases hxy : ∃ c, x.state c = false ∧ y.state = update x.state c true
    · obtain ⟨c, hc, hy⟩ := hxy
      have hc' : (e x).1 c = false := by rw [(he x).1]; exact hc
      have hy' : (e y).1 = update (e x).1 c true := by rw [(he x).1, (he y).1]; exact hy
      exact (KhovanovR3.inc_eq_of_genMatches hI C.isCubeIncidence mul₂_comm comul₂_comm
        (x := EnhancedState.equivSigma D x) (y := EnhancedState.equivSigma D y) hc hy hc' hy'
        (CubeCommutes.mergeOrSplit_of_forall _ _ _
          (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs) _ _ c hc rfl)
        (C.mergeOrSplit hc') (he x).2 (he y).2 rfl).symm
    · rw [of_not_not fun h0 => hxy (hI.support (EnhancedState.equivSigma D x)
        (EnhancedState.equivSigma D y) h0)]
      symm
      refine of_not_not fun h0 => hxy ?_
      obtain ⟨c, hc, hy⟩ := C.isCubeIncidence.support (e x) (e y) h0
      rw [(he x).1] at hc hy
      rw [(he y).1] at hy
      exact ⟨c, hc, hy⟩

end PermCube

end KhovanovB
