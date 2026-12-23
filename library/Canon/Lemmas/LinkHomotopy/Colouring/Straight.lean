/-
Colourings of straight configurations by the reduced free group.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Kernel
import Canon.Lemmas.LinkHomotopy.Colouring.PathValue
import Canon.Lemmas.LinkHomotopy.Colouring.Planar

/-!
# Colourings of straight configurations

Vertical lines over distinct points have a colouring by the reduced free group that gives the
meridian of each line the conjugacy class of its generator.  A flat connection on their complement
is determined on loops by its values on segments far below and on one vertical segment at the
base point.

## Main results

* `LinkHomotopy.exists_reducedColouring_vertical`: the colouring.
* `LinkHomotopy.pathValue_eq_of_eq_below`: connections that agree below agree on loops.
-/

open Set Filter Metric
open scoped unitInterval Topology

noncomputable section

namespace LinkHomotopy

variable {ι : Type*}

/-- The colouring of vertical lines by the reduced free group, for a list of the indices by
increasing abscissa. -/
theorem exists_reducedColouring_vertical {p : ι → ℂ} {l : List ι}
    (hl : l.Pairwise fun i j => (p i).re ≤ (p j).re) :
    ∃ C : Colouring (fun i => FreeGroup.reducedNormal i) (verticalLines p), ∀ T x y,
      C.val T x y = QuotientGroup.mk' _
        (planeValue p l (fun i => ReducedFreeGroup.mk ι (FreeGroup.of i)) x.1 y.1) :=
  exists_colouring_vertical hl fun i => FreeGroup.mk_of_mem_reducedNormal i

/-- A colouring evaluated in the group is the lift of its smallest connection. -/
theorem Colouring.value_eq_of_val_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] {A : ι → Subgroup G} {X : ι → Set E} (C : Colouring A X) {x y : E}
    {g : G} (h : C.val ∅ x y = QuotientGroup.mk' _ g) : C.value x y = g := by
  rw [Colouring.value, h]
  rfl

variable {G : Type*} [Group G] {U : Set (ℂ × ℝ)}

/-- Translation down by `M`. -/
def lowerBy (M : ℝ) (z : ℂ × ℝ) : ℂ × ℝ :=
  (z.1, z.2 - M)

/-- In a set invariant under vertical translation, two flat connections that agree on the segments
below a level and on a segment from the base point to below it agree on loops at that point. -/
theorem pathValue_eq_of_eq_below {c c' : ℂ × ℝ → ℂ × ℝ → G} (hc : IsFlatOn U c)
    (hc' : IsFlatOn U c') (hU : IsOpen U)
    (hvert : ∀ z : ℂ × ℝ, z ∈ U → ∀ t : ℝ, (z.1, t) ∈ U) {L : ℝ}
    (hbelow : ∀ x y, segment ℝ x y ⊆ U → x.2 ≤ L → y.2 ≤ L → c x y = c' x y) {b : ℂ × ℝ}
    (hb : ∀ M, L ≤ b.2 → b.2 - M ≤ L → c b (lowerBy M b) = c' b (lowerBy M b)) (hbL : L ≤ b.2)
    (γ : Path b b) (hγ : ∀ t, γ t ∈ U) : pathValue c b b γ = pathValue c' b b γ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_range (continuous_snd.comp γ.continuous)).bddAbove
  set M : ℝ := M₀ - L with hMdef
  have hlow : ∀ t, (lowerBy M (γ t)).2 ≤ L := fun t => by
    have : (γ t).2 ≤ M₀ := hM₀ ⟨t, rfl⟩
    simp only [lowerBy, hMdef]
    linarith
  have hbM : b.2 - M ≤ L := by simpa [lowerBy] using hlow 0
  -- the projections of short pieces lie in balls whose cylinders lie in the set
  let P : Set ℂ := {z | (z, (0 : ℝ)) ∈ U}
  have hP : IsOpen P := hU.preimage (by fun_prop)
  have hcyl : ∀ w : ℂ × ℝ, w.1 ∈ P → w ∈ U := fun w hw => hvert _ hw w.2
  obtain ⟨δ, hδ, hfine⟩ := IsFlatOn.exists_fine hP
    ((continuous_fst.comp γ.continuous).comp (continuous_snd (X := I)))
    (fun z => hvert _ (hγ z.2) 0)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((hc.eventually_eq_pathValue hU γ hγ).and
    (hc'.eventually_eq_pathValue hU γ hγ))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
  obtain ⟨N, hN, hN', hN0⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N ∧ 0 < N :=
    ⟨N₁ + N₂ + 1, by omega, by omega, by omega⟩
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hstep : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN0']
    have := (div_lt_iff₀ hδ).1 hN₂
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast hN'
    nlinarith
  set f := inscribed γ N
  set f' := fun k => lowerBy M (f k)
  have hpiece : ∀ k < N, ∃ W, Convex ℝ W ∧ W ⊆ U ∧ f k ∈ W ∧ f (k + 1) ∈ W ∧ f' k ∈ W ∧
      f' (k + 1) ∈ W := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have m1 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0').2 (by linarith)⟩
    have m2 : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0').2 (by push_cast; linarith)⟩
    obtain ⟨W, hW, hWP, hmem⟩ := hfine (⟨_, m1⟩, ⟨_, m1⟩)
    have h₁ : (f k).1 ∈ W := by
      simp only [f, inscribed]
      rw [Path.extend_apply γ m1]
      exact hmem (⟨_, m1⟩, ⟨_, m1⟩) (by simp [hδ])
    have h₂ : (f (k + 1)).1 ∈ W := by
      simp only [f, inscribed]
      rw [Path.extend_apply γ m2]
      refine hmem (⟨_, m1⟩, ⟨_, m2⟩) ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring,
        abs_of_pos (by positivity)]
      exact hstep
    exact ⟨Prod.fst ⁻¹' W, hW.linear_preimage (LinearMap.fst ℝ ℂ ℝ),
      fun w hw => hcyl w (hWP hw), h₁, h₂, h₁, h₂⟩
  have hf0 : f 0 = b := by simp [f, inscribed]
  have hfN : f N = b := by simp [f, inscribed, div_self hN0'.ne']
  have hbU : b ∈ U := γ.source ▸ hγ 0
  have hb'U : lowerBy M b ∈ U := hvert _ hbU _
  have hstep' : ∀ k < N, segment ℝ (f' k) (f' (k + 1)) ⊆ U := fun k hk => by
    obtain ⟨W, hW, hWU, -, -, h₁, h₂⟩ := hpiece k hk
    exact (hW.segment_subset h₁ h₂).trans hWU
  have hf'L : ∀ k, (f' k).2 ≤ L := fun k => by
    obtain ⟨t, ht⟩ := inscribed_mem_range γ N k
    simp only [f', f, ← ht]
    exact hlow t
  have hchain : ∀ m ≤ N, chainValue c f' m = chainValue c' f' m := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [chainValue, chainValue, ih (Nat.le_of_succ_le hm),
        hbelow _ _ (hstep' m hm) (hf'L m) (hf'L (m + 1))]
  have e := hc.chainValue_ladder f f' N hpiece (hf0 ▸ hbU) (by simpa [f', hf0] using hb'U)
  have e' := hc'.chainValue_ladder f f' N hpiece (hf0 ▸ hbU) (by simpa [f', hf0] using hb'U)
  simp only [f', hf0, hfN] at e e'
  rw [← (hN₁ N hN).1, ← (hN₁ N hN).2]
  have := hchain N le_rfl
  simp only [f'] at this
  rw [this, hb M hbL hbM, ← e'] at e
  exact mul_right_cancel e

end LinkHomotopy

end
