/-
A braid consists of the graphs of paths in the disc.
-/
import Canon.Khovanov.TangleHomology
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Canon.Lemmas.Knot.TangleClosure.Interval
import Canon.Lemmas.Knot.TangleClosure.FromIsotopy
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Braids as graphs of paths

A braid is the graph of `n` smooth paths in the disc over the height.

## Main definitions and results

* `Knot.BalancedTangle.ofPaths`: the tangle of the graphs of `n` paths in the open disc.
* `Knot.BalancedTangle.IsBraid.exists_paths`: a braid is such a tangle.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

namespace BalancedTangle

variable {n c : ℕ}

/-- The tangle formed by the graphs over `[0, 1]` of `n` smooth paths in the open disc that are
at every time at different points. -/
def ofPaths (Z : Fin n → ℝ → ℂ) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (hball : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Z i t ∈ ball (0 : ℂ) 1)
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, Z i t = Z j t → i = j) : BalancedTangle n 0 where
  arc i t := (Z i t, t)
  circle j := j.elim0
  arc_contDiff i := (hZ i).prodMk contDiff_id
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t _ := by
    rw [((((hZ i).differentiable (by simp)) t).hasDerivAt.prodMk (hasDerivAt_id' t)).deriv]
    simp
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' _ h := by
    obtain rfl : t = t' := congrArg Prod.snd h
    exact ⟨hinj i i' t ht (congrArg Prod.fst h), rfl⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openCylinder i t ht := ⟨hball i t (Ioo_subset_Icc_self ht), ht⟩
  circle_mem_openCylinder j := j.elim0
  arc_zero_mem i := ⟨hball i 0 (left_mem_Icc.2 zero_le_one), Or.inl rfl⟩
  arc_one_mem i := ⟨hball i 1 (right_mem_Icc.2 zero_le_one), Or.inr rfl⟩
  arc_zero_transverse i := by
    rw [((((hZ i).differentiable (by simp)) 0).hasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))).deriv]
    exact one_ne_zero
  arc_one_transverse i := by
    rw [((((hZ i).differentiable (by simp)) 1).hasDerivAt.prodMk (hasDerivAt_id' (1 : ℝ))).deriv]
    exact one_ne_zero
  balanced := by
    have h : {p : Fin n × Bool | ((fun i t => (Z i t, t)) p.1 (bif p.2 then 1 else 0)).2 = 0} =
        (fun i => (i, false)) '' univ := by
      ext ⟨i, b⟩
      cases b <;> simp
    rw [h, ncard_image_of_injective _ fun a b hab => congrArg Prod.fst hab, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The points of the tangle of `n` paths. -/
theorem carrier_ofPaths {Z : Fin n → ℝ → ℂ} {hZ hball hinj} :
    (ofPaths Z hZ hball hinj).carrier = ⋃ i, (fun t => (Z i t, t)) '' Icc (0 : ℝ) 1 :=
  carrier_eq_iUnion _

/-- Every tangle is isotopic to itself relative to the boundary. -/
theorem IsotopicRelBoundary.refl (T : BalancedTangle n c) : T.IsotopicRelBoundary T :=
  ⟨Prod.fst, contDiff_fst.contDiffOn, fun _ _ => ⟨contDiff_id.contDiffOn, mapsTo_id _, id,
    contDiff_id.contDiffOn, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    fun _ _ _ _ => rfl, by simp⟩

/-- A point of an arc lies over the open disc. -/
theorem norm_arc_lt (T : BalancedTangle n c) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(T.arc i t).1‖ < 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact mem_ball_zero_iff.1 (T.arc_zero_mem i).1
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact mem_ball_zero_iff.1 (T.arc_one_mem i).1
  exact mem_ball_zero_iff.1 (T.arc_mem_openCylinder i t ⟨h0, h1⟩).1

/-- An arc of a braid is a graph over the height: it has a parametrisation from the bottom to the
top and the height has a smooth inverse along it, defined a little beyond the two ends. -/
theorem IsBraid.exists_height_inverse {B : BalancedTangle n 0} (hB : B.IsBraid) (i : Fin n) :
    ∃ (g : ℝ → ℂ × ℝ) (ψ : ℝ → ℝ) (lo hi : ℝ), lo < 0 ∧ 1 < hi ∧ ContDiff ℝ ∞ g ∧
      ContDiffOn ℝ ∞ ψ (Icc lo hi) ∧ g '' Icc (0 : ℝ) 1 = B.arc i '' Icc (0 : ℝ) 1 ∧
      MapsTo ψ (Icc (0 : ℝ) 1) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (g (ψ t)).2 = t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (g s).2 ∈ Icc (0 : ℝ) 1 ∧ ψ (g s).2 = s := by
  have hd : ∀ t, HasDerivAt (fun t => (B.arc i t).2) (deriv (B.arc i) t).2 t := fun t =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((B.arc_contDiff i).differentiable (by simp) t).hasDerivAt
  have hne : (B.arc i 0).2 ≠ (B.arc i 1).2 := fun he => by
    obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun t _ => (hd t).continuousAt.continuousWithinAt) he fun t _ => hd t
    exact hB.2.1 i t (Ioo_subset_Icc_self ht) ht0
  -- the affine change of parameter that makes the arc run upwards
  obtain ⟨φ, d, hd0, hφd, hφim, hφmaps, hφ0, hφ1⟩ : ∃ (φ : ℝ → ℝ) (d : ℝ), d ≠ 0 ∧
      (∀ t, HasDerivAt φ d t) ∧ φ '' Icc (0 : ℝ) 1 = Icc 0 1 ∧
      MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) ∧ (B.arc i (φ 0)).2 = 0 ∧ (B.arc i (φ 1)).2 = 1 := by
    rcases (B.arc_zero_mem i).2 with e0 | e0 <;> rcases (B.arc_one_mem i).2 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne
    · exact ⟨id, 1, one_ne_zero, hasDerivAt_id, image_id _, mapsTo_id _, e0, e1⟩
    · exact ⟨fun t => 1 - t, -1, by norm_num, fun t => (hasDerivAt_id' t).const_sub 1, by simp,
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using e1,
        by simpa using e0⟩
    · exact absurd (e0.trans e1.symm) hne
  have hφs : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hφd t).differentiableAt, by
      rw [show deriv φ = fun _ => d from funext fun t => (hφd t).deriv]; exact contDiff_const⟩
  set g : ℝ → ℂ × ℝ := fun t => B.arc i (φ t) with hg
  set h : ℝ → ℝ := fun t => (g t).2 with hh
  have hgs : ContDiff ℝ ∞ g := (B.arc_contDiff i).comp hφs
  have hhs : ContDiff ℝ ∞ h := contDiff_snd.comp hgs
  have hder : ∀ t, HasDerivAt h (d * (deriv (B.arc i) (φ t)).2) t := fun t => by
    have := (hd (φ t)).comp t (hφd t)
    rwa [mul_comm] at this
  have hposI : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv h t := fun t ht => by
    rw [← (hhs.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    refine derivWithin_pos_of_ne_zero (hhs.differentiable (by simp)).differentiableOn hφ0 hφ1
      (fun s hs => ?_) ht
    rw [(hder s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    exact mul_ne_zero hd0 (hB.2.1 i _ (hφmaps hs))
  have hopen : IsOpen {t | 0 < deriv h t} :=
    isOpen_lt continuous_const (hhs.continuous_deriv (by simp))
  obtain ⟨ε, hε, hεsub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hposI
  have hpos : ∀ x ∈ Icc (-ε / 2) (1 + ε / 2), 0 < deriv h x := fun x hx => hεsub <| by
    refine mem_thickening_iff.2 ⟨max 0 (min 1 x),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total x 0 with h1 | h1 <;> rcases le_total x 1 with h2 | h2 <;>
      constructor <;> simp [h1, h2] <;> linarith [hx.1, hx.2]
  have hab : -ε / 2 < 1 + ε / 2 := by linarith
  have hpos' : ∀ x ∈ Icc (-ε / 2) (1 + ε / 2),
      0 < derivWithin h (Icc (-ε / 2) (1 + ε / 2)) x := fun x hx => by
    rw [(hhs.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc hab x hx)]
    exact hpos x hx
  obtain ⟨ψ, hψ, hψm, hhψ, hψh, -, -⟩ :=
    exists_inverse_of_derivWithin_pos hab hhs.contDiffOn hpos'
  have hmono := strictMonoOn_of_derivWithin_pos_Icc
    (hhs.differentiable (by simp)).differentiableOn hpos'
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-ε / 2) (1 + ε / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hh0 : h 0 = 0 := hφ0
  have hh1 : h 1 = 1 := hφ1
  have hlo : h (-ε / 2) < 0 := (hmono (left_mem_Icc.2 hab.le)
    (hsub (left_mem_Icc.2 zero_le_one)) (by linarith)).trans_eq hh0
  have hhi : 1 < h (1 + ε / 2) := hh1.symm.trans_lt (hmono (hsub (right_mem_Icc.2 zero_le_one))
    (right_mem_Icc.2 hab.le) (by linarith))
  have hh01 : ∀ s ∈ Icc (0 : ℝ) 1, h s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hh0.symm.trans_le (hmono.monotoneOn (hsub (left_mem_Icc.2 zero_le_one)) (hsub hs) hs.1),
      (hmono.monotoneOn (hsub hs) (hsub (right_mem_Icc.2 zero_le_one)) hs.2).trans_eq hh1⟩
  refine ⟨g, ψ, _, _, hlo, hhi, hgs, hψ, by rw [hg, ← image_image (g := B.arc i), hφim],
    fun t ht => ?_, fun t ht => hhψ t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun s hs => ⟨hh01 s hs, hψh s (hsub hs)⟩⟩
  obtain ⟨s, hs, hst⟩ :=
    intermediate_value_Icc zero_le_one hhs.continuous.continuousOn (by rwa [hh0, hh1] :
      t ∈ Icc (h 0) (h 1))
  rwa [← hst, hψh s (hsub hs)]

/-- **A braid consists of the graphs of paths**, smooth on an interval around `[0, 1]`. -/
theorem IsBraid.exists_paths {B : BalancedTangle n 0} (hB : B.IsBraid) :
    ∃ (Z : Fin n → ℝ → ℂ) (lo hi : Fin n → ℝ), (∀ i, lo i < 0 ∧ 1 < hi i) ∧
      (∀ i, ContDiffOn ℝ ∞ (Z i) (Icc (lo i) (hi i))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Z i t ∈ ball (0 : ℂ) 1) ∧
      (∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, Z i t = Z j t → i = j) ∧
      B.carrier = ⋃ i, (fun t => (Z i t, t)) '' Icc (0 : ℝ) 1 := by
  choose g ψ lo hi hlo hhi hg hψ him hψm hgψ hψg using fun i => hB.exists_height_inverse i
  have hon : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, B.arc i s = g i (ψ i t) :=
    fun i t ht => (him i).subset (mem_image_of_mem _ (hψm i ht))
  refine ⟨fun i t => (g i (ψ i t)).1, lo, hi, fun i => ⟨hlo i, hhi i⟩,
    fun i => contDiff_fst.comp_contDiffOn ((hg i).comp_contDiffOn (hψ i)), fun i t ht => ?_,
    fun i j t ht h => ?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := hon i t ht
    show (g i (ψ i t)).1 ∈ ball (0 : ℂ) 1
    rw [← e]
    exact mem_ball_zero_iff.2 (B.norm_arc_lt i hs)
  · obtain ⟨s, hs, e⟩ := hon i t ht
    obtain ⟨r, hr, e'⟩ := hon j t ht
    exact (B.arc_injective i j s hs r hr (e.trans ((Prod.ext h (by rw [hgψ i t ht, hgψ j t ht])
      : g i (ψ i t) = g j (ψ j t)).trans e'.symm))).1
  · rw [B.carrier_eq_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← him i]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨h2, h3⟩ := hψg i s hs
      exact ⟨(g i s).2, h2, by simp only [h3]⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨ψ i t, hψm i ht, Prod.ext rfl (hgψ i t ht)⟩

end BalancedTangle

end Knot
