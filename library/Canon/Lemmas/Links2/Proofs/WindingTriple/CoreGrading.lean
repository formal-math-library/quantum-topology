/-
The level of the generators in a winding frame is their relative Alexander grading.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection
import Canon.Published2.LinkFloer.Grading

/-!
# The level of a winding frame is the relative Alexander grading

The lower circles and the cores of a winding frame, with its two basepoints, are an official
Heegaard diagram of a knot.  The proofs read the Alexander grading of its generators off lifts of a
map to the circle along the cores.  For all such lifts the function they get is, up to a constant on
each set of generators joined by classes of discs, the official relative Alexander grading.

## Main definition

* `Published2.Links.WindingTriple.knotDiagram`: the diagram of the knot of a frame.

## Main result

* `Published2.Links.WindingTriple.isRelativeGrading_iff_coreGrading`: the link for
  `FloerAnalysis.Surgery.WindingFrame.coreGrading`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Published2.LinkFloer (LinkDiagram)
open scoped Manifold Real

noncomputable section

namespace Published2.Links.WindingTriple

section Turns

variable {S : Type*} [TopologicalSpace S]

/-- The turns of two lifts of one map along the same circle differ by a constant. -/
theorem exists_turns_eq_add {f : C(S, Circle)} {c : Circle → S} {H H' : ℝ → ℝ}
    (h : IsCircleLift f c H) (h' : IsCircleLift f c H') :
    ∃ k : ℤ, ∀ s, turns H s = turns H' s + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((h.2 0).trans (h'.2 0).symm)
  refine ⟨k, fun s => ?_⟩
  have hs : H s = H' s + k * (2 * π) := by linarith [h.sub_eq_sub h' 0 s]
  rw [turns, hs, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_add_intCast, turns]

variable [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}

/-- Other lifts along the cores change the level by a constant. -/
theorem exists_coreGrading_eq_add {Hb Hb' : Fin d → ℝ → ℝ}
    (h : ∀ j, IsCircleLift F.map (F.core j) (Hb j))
    (h' : ∀ j, IsCircleLift F.map (F.core j) (Hb' j)) :
    ∃ k : ℤ, ∀ v, F.coreGrading Hb v = F.coreGrading Hb' v + k := by
  choose k hk using fun j => exists_turns_eq_add (h j) (h' j)
  refine ⟨-∑ j, k j, fun v => ?_⟩
  simp only [WindingFrame.coreGrading, F.baseTurns_eq_sum, hk, Finset.sum_add_distrib, neg_add]

end Turns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d)

/-- The official Heegaard diagram of the knot of a frame: the lower circles, the cores and the two
basepoints. -/
def knotDiagram : LinkDiagram where
  toPointedDiagram := (F.tripleW 0 0).pair 0 2 (by decide)
  z _ := F.zPoint
  basepoint_injective := by
    have hne : F.wPoint ≠ F.zPoint := fun h => by
      have := ((F.isBand F.μ).injective (F.s₀, -(1 / 4)) (F.s₀, 1 / 4) (by norm_num) (by norm_num)
        h).1
      norm_num at this
    rintro (i | i) (j | j) h
    · rw [Subsingleton.elim (α := Fin 1) i j]
    · exact absurd h hne
    · exact absurd h.symm hne
    · rw [Subsingleton.elim (α := Fin 1) i j]
  lower_component_z := ((F.tripleZ 0 0).pair 0 2 (by decide)).lower_component
  upper_component_z := ((F.tripleZ 0 0).pair 0 2 (by decide)).upper_component

/-- The knot of a frame has one component. -/
theorem component_eq (κ κ' : (knotDiagram F).Component) : κ = κ' := by
  have hz : ∀ i j : Fin 1, (knotDiagram F).componentOfW i = (knotDiagram F).componentOfZ j :=
    fun i j => Quot.sound ⟨i, j, rfl, rfl, Or.inl <|
      F.lower_isPreconnected.subset_connectedComponentIn (F.notMem_lower (by norm_num)) subset_rfl
        (F.notMem_lower (by norm_num))⟩
  have key : ∀ p, Quot.mk _ p = (knotDiagram F).componentOfZ (0 : Fin 1) := by
    rintro (i | j)
    · exact hz i 0
    · exact (hz 0 j).symm.trans (hz 0 0)
  induction κ using Quot.ind
  induction κ' using Quot.ind
  exact (key _).trans (key _).symm

variable {F} {Hb : Fin d → ℝ → ℝ}

/-- For all lifts along the cores the level has the differences of the Alexander grading. -/
theorem sub_eq_coreGrading_sub (hb : ∀ j, IsCircleLift F.map (F.core j) (Hb j))
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x y} {m n : ℤ}
    (hm : IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ m)
    (hn : IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.zPoint φ n) :
    n - m = F.coreGrading Hb x - F.coreGrading Hb y := by
  obtain ⟨Hb₀, H₀, hW⟩ := F.isWindingData
  obtain ⟨L, hL⟩ := WindingFrame.exists_bandLifts hW
  have hL' : F.IsBandLifts (fun j s => L j (s, 0)) L :=
    ⟨hL.continuous, hL.exp_eq, hL.add_two_pi, fun j i u hu t ht => by
      rw [hL.apply_crossing j i u hu t ht, turns_eq (H := fun s => L j (s, 0))
        (hL.apply_crossing j i u hu 0 (by simp))]⟩
  obtain ⟨c, hc⟩ := exists_coreGrading_eq_add hb hL.isLift
  have hlev : ∀ {v}, v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) →
      F.coreGrading Hb v = F.coreGrading Hb₀ v + c := fun {v} hv => by
    have h := (WindingFrame.coreSum_eq hL' hv).symm.trans (WindingFrame.coreSum_eq hL hv)
    have h' := Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' h)
    rw [hc]
    omega
  have h := WindingFrame.level_coreGrading (a := 0) (b := 0) hW ⟨x, hx⟩ ⟨y, hy⟩ φ m n hm hn
  rw [hlev hx, hlev hy, h]
  ring

/-- **The level is the relative Alexander grading.**  Take any lifts `Hb` along the cores.  Then two
functions are an official relative Maslov grading and relative Alexander grading of the diagram of
the knot exactly when the first has the differences of a Maslov grading and, for generators joined
by a class of discs, the second has the differences of the level. -/
theorem isRelativeGrading_iff_coreGrading (hb : ∀ j, IsCircleLift F.map (F.core j) (Hb j))
    {M : (knotDiagram F).Generator → ℤ}
    {A : (knotDiagram F).Generator → (knotDiagram F).Component → ℚ} :
    (knotDiagram F).IsRelativeGrading M A ↔
      (∀ x y m, (knotDiagram F).HasDegreeDifference x y m → M x - M y = m) ∧
      ∀ x y : (knotDiagram F).Generator,
        Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 y.1) →
        ∀ κ, A x κ - A y κ = F.coreGrading Hb x.1 - F.coreGrading Hb y.1 := by
  classical
  have hsum : ∀ (f : Fin 1 → (knotDiagram F).Component) (n : Fin 1 → ℤ) (κ),
      ∑ i with f i = κ, n i = n 0 := fun f n κ => by
    rw [Finset.filter_true_of_mem fun _ _ => component_eq F _ _, Fin.sum_univ_one]
  have key : ∀ (x y : (knotDiagram F).Generator)
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 y.1)
      (nw nz : Fin 1 → ℤ),
      (∀ i, IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ (nw i)) →
      (∀ i, IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.zPoint φ (nz i)) →
      ∀ κ, (knotDiagram F).alexanderDifference nw nz κ =
        F.coreGrading Hb x.1 - F.coreGrading Hb y.1 := fun x y φ nw nz hw hz κ =>
    (congrArg₂ (· - ·) (hsum _ nz κ) (hsum _ nw κ)).trans
      (sub_eq_coreGrading_sub hb x.2 y.2 (hw 0) (hz 0))
  refine ⟨fun H => ⟨H.maslov_sub, fun x y ⟨φ⟩ κ => ?_⟩,
    fun H => ⟨H.1, fun x y φ nw nz hw hz κ => ?_⟩⟩
  · have hoff : ∀ {t : ℝ}, |t| < 1 → t ≠ 0 →
        (∀ i, F.band F.μ (F.s₀, t) ∉ range (F.lower i)) ∧
          ∀ i, F.band F.μ (F.s₀, t) ∉ range (F.core i) := fun ht h0 =>
      ⟨fun i hi => F.notMem_lower ht (mem_iUnion.2 ⟨i, hi⟩),
        fun i hi => F.notMem_core ht h0 (mem_iUnion.2 ⟨i, hi⟩)⟩
    obtain ⟨hwl, hwc⟩ := hoff (t := -(1 / 4)) (by norm_num) (by norm_num)
    obtain ⟨hzl, hzc⟩ := hoff (t := 1 / 4) (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hwl hwc φ
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hzl hzc φ
    rw [H.alexander_sub x y φ (fun _ => m) (fun _ => n) (fun _ => hm) (fun _ => hn) κ]
    exact_mod_cast key x y φ _ _ (fun _ => hm) (fun _ => hn) κ
  · rw [H.2 x y ⟨φ⟩ κ]
    exact_mod_cast (key x y φ nw nz hw hz κ).symm

end Published2.Links.WindingTriple
