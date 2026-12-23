/-
A cell with a holomorphic parametrisation.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FurtherProofs.BorderedCells.Witnesses.ConformalChart
import Canon.Models.FloerAnalysis.JordanDisc

/-!
# Holomorphic cells

The closed disc of a cell has a conformal parametrisation by the closed unit disc.  It differs
from that of the cell by a homeomorphism of the circle, which keeps or reverses the cyclic order.
In the first case it gives a cell between the same generators; in the second the corners come in
the opposite order, so it gives a cell with the two generators exchanged.

## Main definitions

* `FurtherProofs.BorderedCells.IsHolomorphic`: cells with a biholomorphic parametrisation.

## Main results

* `FurtherProofs.BorderedCells.exists_isHolomorphic`: every cell has one, up to the exchange.
-/

open Set Metric HeegaardFloer BorderedFloer
open scoped Real Manifold

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- The parametrisation is biholomorphic on the open disc. -/
def IsHolomorphic (C : Cell H x y ρs n) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) C.param (ball 0 1) ∧
    ∃ F : H.Surface → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (C.param '' ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, F (C.param z) = z

/-- A turn does not move a point of the circle. -/
theorem circlePoint_add_two_pi (t : ℝ) : circlePoint (t + 2 * π) = circlePoint t := by
  unfold circlePoint
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The closed disc does not cover the surface. -/
theorem closedDisc_ne_univ (C : Cell H x y ρs n) : C.param '' closedBall 0 1 ≠ univ := by
  intro he
  set p := H.endChart.symm (((1 / 2 : ℝ) : ℂ))
  have hp : p ∈ H.baseRay := mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  have hoff : p ∉ H.alphaSet ∪ H.betaSet := by
    rintro (h | h)
    · exact (DomainFiniteness.baseRay_subset H hp).2 h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj (DomainFiniteness.baseRay_subset H hp).1
  rcases C.mem_edges_or_mem_disc (he ▸ mem_univ p) with h | h | h
  · have h1 := (C.eq_one_iff hoff).2 h
    rw [C.baseRay p hp] at h1
    exact zero_ne_one h1
  · exact hoff (.inl (C.alphaEdges_spec.2 h))
  · exact hoff (.inr (C.betaEdges_spec.2 h))

/-- **The disc is conformal to the closed unit disc.**  There is a biholomorphic parametrisation
of the disc, whose angle along the circle is monotone or antitone in that of the cell. -/
theorem exists_param (C : Cell H x y ρs n) :
    ∃ (G : ℂ → H.Surface) (ψ : ℝ → ℝ), ContinuousOn G (closedBall 0 1) ∧
      InjOn G (closedBall 0 1) ∧ G '' ball 0 1 = C.param '' ball 0 1 ∧
      G '' closedBall 0 1 = C.param '' closedBall 0 1 ∧
      (MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (ball 0 1) ∧
        ∃ F : H.Surface → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (G '' ball 0 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, F (G z) = z) ∧
      (∀ t ∈ Icc (C.corner 0) (C.corner (2 * C.sides)),
        G (circlePoint (ψ t)) = C.param (circlePoint t)) ∧
      (∀ s ∈ uIcc (ψ (C.corner 0)) (ψ (C.corner (2 * C.sides))),
        ∃ t ∈ Icc (C.corner 0) (C.corner (2 * C.sides)), ψ t = s) ∧
      ((StrictMonoOn ψ (Icc (C.corner 0) (C.corner (2 * C.sides))) ∧
          ψ (C.corner (2 * C.sides)) = ψ (C.corner 0) + 2 * π) ∨
        (StrictAntiOn ψ (Icc (C.corner 0) (C.corner (2 * C.sides))) ∧
          ψ (C.corner 0) = ψ (C.corner (2 * C.sides)) + 2 * π)) := by
  obtain ⟨D, hK, hB, hS⟩ :=
    exists_discChart C.continuousOn C.injOn C.isOpen_image (closedDisc_ne_univ C)
  set I := Function.invFunOn D.param (closedBall (0 : ℂ) 1)
  have hI : ContinuousOn I (C.param '' closedBall 0 1) := hK.image_eq ▸
    FloerAnalysis.continuousOn_invFunOn (isCompact_closedBall 0 1)
      D.continuous_param.continuousOn hK.injOn
  have hIspec : ∀ z ∈ closedBall (0 : ℂ) 1, I (C.param z) ∈ closedBall (0 : ℂ) 1 ∧
      D.param (I (C.param z)) = C.param z := fun z hz =>
    have h := hK.surjOn (mem_image_of_mem C.param hz)
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  set h : ℂ → ℂ := fun z => I (C.param z)
  have hm : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz => by
    obtain ⟨hmem, heq⟩ := hIspec z (sphere_subset_closedBall hz)
    obtain ⟨w, hw, hwz⟩ := hS.surjOn (mem_image_of_mem C.param hz)
    show I (C.param z) ∈ sphere (0 : ℂ) 1
    rwa [hK.injOn hmem (sphere_subset_closedBall hw) (heq.trans hwz.symm)]
  have hi : InjOn h (sphere 0 1) := fun z hz w hw e => by
    refine C.injOn (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) ?_
    rw [← (hIspec z (sphere_subset_closedBall hz)).2, ← (hIspec w (sphere_subset_closedBall hw)).2]
    exact congrArg D.param e
  have hc : ContinuousOn h (sphere 0 1) := hI.comp (C.continuousOn.mono sphere_subset_closedBall)
    fun z hz => mem_image_of_mem _ (sphere_subset_closedBall hz)
  obtain ⟨ψ, hψ, hcase⟩ := FloerAnalysis.NICE.exists_circle_angles hc hm hi (C.corner 0)
  rw [← C.corner_last] at hψ hcase
  have hG : ∀ t ∈ Icc (C.corner 0) (C.corner (2 * C.sides)),
      D.param (circlePoint (ψ t)) = C.param (circlePoint t) := fun t ht =>
    (congrArg D.param (hψ t ht)).trans (hIspec _ (circlePoint_mem t)).2
  refine ⟨D.param, ψ, D.continuous_param.continuousOn, hK.injOn, hB.image_eq, hK.image_eq,
    ⟨D.mdifferentiableOn_param, D.coord, D.mdifferentiableOn_coord,
      fun z hz => D.coord_param z (ball_subset_closedBall hz)⟩, hG, fun s hs => ?_, hcase⟩
  have h0 : C.corner 0 ∈ Icc (C.corner 0) (C.corner (2 * C.sides)) :=
    left_mem_Icc.2 (C.corner_mono (Nat.zero_le _) le_rfl)
  have h1 : C.corner (2 * C.sides) ∈ Icc (C.corner 0) (C.corner (2 * C.sides)) :=
    right_mem_Icc.2 (C.corner_mono (Nat.zero_le _) le_rfl)
  by_cases hs0 : s = ψ (C.corner 0)
  · exact ⟨_, h0, hs0.symm⟩
  by_cases hs1 : s = ψ (C.corner (2 * C.sides))
  · exact ⟨_, h1, hs1.symm⟩
  obtain ⟨z, hz, hzs⟩ := hS.mapsTo (show circlePoint s ∈ sphere (0 : ℂ) 1 by
    simp [norm_circlePoint])
  obtain ⟨t, ht, rfl⟩ := exists_circlePoint_eq (mem_sphere_zero_iff_norm.1 hz) (C.corner 0)
  rw [← C.corner_last] at ht
  have ht' := Ico_subset_Icc_self ht
  refine ⟨t, ht', ?_⟩
  have e : circlePoint (ψ t) = circlePoint s :=
    hK.injOn (circlePoint_mem _) (circlePoint_mem _) ((hG t ht').trans hzs)
  have hint : ψ t ∈ uIcc (ψ (C.corner 0)) (ψ (C.corner (2 * C.sides))) := by
    rcases hcase with ⟨hm', -⟩ | ⟨hm', -⟩
    · exact Icc_subset_uIcc ⟨hm'.monotoneOn h0 ht' ht.1, hm'.monotoneOn ht' h1 ht.2.le⟩
    · exact Icc_subset_uIcc' ⟨hm'.antitoneOn ht' h1 ht.2.le, hm'.antitoneOn h0 ht' ht.1⟩
  have hlt : |ψ t - s| < 2 * π := by
    rcases hcase with ⟨-, hend⟩ | ⟨-, hend⟩
    · rw [hend, uIcc_of_le (by linarith [Real.pi_pos])] at hs hint
      rw [hend] at hs1
      have := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have := lt_of_le_of_ne hs.2 hs1
      exact abs_sub_lt_iff.2 ⟨by linarith [hint.2], by linarith [hint.1]⟩
    · rw [hend, uIcc_of_ge (by linarith [Real.pi_pos])] at hs hint
      rw [hend] at hs0
      have := lt_of_le_of_ne hs.1 (Ne.symm hs1)
      have := lt_of_le_of_ne hs.2 hs0
      exact abs_sub_lt_iff.2 ⟨by linarith [hint.2], by linarith [hint.1]⟩
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hj' : ψ t = s + j * (2 * π) := by simpa using congrArg Complex.im hj
  rw [hj', add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_abs] at hlt
  obtain rfl : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simpa using hj'

/-- **Every cell has a holomorphic one**: on the same disc, between the same generators or
between the exchanged ones. -/
theorem exists_isHolomorphic (C : Cell H x y ρs n) :
    (∃ C' : Cell H x y ρs n, IsHolomorphic C') ∨ ∃ C' : Cell H y x ρs n, IsHolomorphic C' := by
  obtain ⟨G, ψ, hGc, hGi, hGB, hGK, hGhol, hG, hsurj, hcase⟩ := exists_param C
  have hc : ∀ {i}, i ≤ 2 * C.sides → C.corner i ∈ Icc (C.corner 0) (C.corner (2 * C.sides)) :=
    fun {i} hi => ⟨C.corner_mono (Nat.zero_le i) hi, C.corner_mono hi le_rfl⟩
  have hsp := C.sides_pos
  rcases hcase with ⟨hmono, hlast⟩ | ⟨hanti, hlast⟩
  · -- the same order
    left
    have hbetween : ∀ {i}, i < 2 * C.sides → ∀ s ∈ Icc (ψ (C.corner i)) (ψ (C.corner (i + 1))),
        ∃ t ∈ Icc (C.corner i) (C.corner (i + 1)),
          G (circlePoint s) = C.param (circlePoint t) := fun {i} hi s hs => by
      obtain ⟨t, ht, rfl⟩ := hsurj s (Icc_subset_uIcc
        ⟨(hmono.monotoneOn (hc (Nat.zero_le _)) (hc hi.le) (hc hi.le).1).trans hs.1,
          hs.2.trans (hmono.monotoneOn (hc hi) (hc le_rfl) (hc hi).2)⟩)
      exact ⟨t, ⟨(hmono.le_iff_le (hc hi.le) ht).1 hs.1, (hmono.le_iff_le ht (hc hi)).1 hs.2⟩,
        hG t ht⟩
    let C' : Cell H x y ρs n :=
      { sides := C.sides
        sides_eq := C.sides_eq
        param := G
        continuousOn := hGc
        injOn := hGi
        isOpen_image := hGB ▸ C.isOpen_image
        domain_eq := hGB ▸ C.domain_eq
        corner := fun i => ψ (C.corner i)
        corner_lt := fun i hi => hmono (hc hi.le) (hc hi) (C.corner_lt i hi)
        corner_last := hlast
        bot_eq := (image_congr fun i hi => hG _ (hc (by rw [mem_Iio] at hi; omega))).trans C.bot_eq
        top_eq := (image_congr fun i hi => hG _ (hc (by rw [mem_Iio] at hi; omega))).trans C.top_eq
        alpha_arc := fun i hi s hs => by
          obtain ⟨t, ht, e⟩ := hbetween (show 2 * i < 2 * C.sides by omega) s hs
          exact e ▸ C.alpha_arc i hi t ht
        beta_arc := fun i hi s hs => by
          obtain ⟨t, ht, e⟩ := hbetween (show 2 * i + 1 < 2 * C.sides by omega) s hs
          exact e ▸ C.beta_arc i hi t ht
        convex := C.convex
        common := hGK ▸ C.common
        baseRay := C.baseRay
        east := by
          rcases C.east with ⟨h1, h2⟩ | ⟨c, h1, h2, h3, ⟨t, ht, he⟩, hr⟩
          · exact .inl ⟨h1, hGK ▸ h2⟩
          · refine .inr ⟨c, h1, h2, h3, ⟨ψ t, ⟨hmono (hc (Nat.zero_le _)) ?_ ht.1,
              hmono ?_ (hc (by omega)) ht.2⟩, (hG t ?_).trans he⟩, hGB ▸ hr⟩
            all_goals exact ⟨ht.1.le, ht.2.le.trans (hc (by omega)).2⟩
        index_eq := C.index_eq }
    exact ⟨C', hGhol⟩
  · -- the opposite order
    right
    set m := C.sides with hm
    let c' : ℕ → ℝ := fun j =>
      if j < 2 * m then ψ (C.corner (2 * m - 1 - j)) else ψ (C.corner (2 * m - 1)) + 2 * π
    have hc' : ∀ {j}, j < 2 * m → c' j = ψ (C.corner (2 * m - 1 - j)) := fun hj => if_pos hj
    have hlastc : ∀ {j}, 2 * m ≤ j → c' j = ψ (C.corner (2 * m - 1)) + 2 * π :=
      fun hj => if_neg (by omega)
    have hbetween : ∀ {i}, i < 2 * m → ∀ s ∈ Icc (ψ (C.corner (i + 1))) (ψ (C.corner i)),
        ∃ t ∈ Icc (C.corner i) (C.corner (i + 1)),
          G (circlePoint s) = C.param (circlePoint t) := fun {i} hi s hs => by
      obtain ⟨t, ht, rfl⟩ := hsurj s (Icc_subset_uIcc'
        ⟨(hanti.antitoneOn (hc hi) (hc le_rfl) (hc hi).2).trans hs.1,
          hs.2.trans (hanti.antitoneOn (hc (Nat.zero_le _)) (hc hi.le) (hc hi.le).1)⟩)
      exact ⟨t, ⟨(hanti.le_iff_ge ht (hc hi.le)).1 hs.2, (hanti.le_iff_ge (hc hi) ht).1 hs.1⟩,
        hG t ht⟩
    let C' : Cell H y x ρs n :=
      { sides := m
        sides_eq := C.sides_eq
        param := G
        continuousOn := hGc
        injOn := hGi
        isOpen_image := hGB ▸ C.isOpen_image
        domain_eq := hGB ▸ C.domain_eq
        corner := c'
        corner_lt := fun j hj => by
          rw [hc' hj]
          rcases (show j + 1 < 2 * m ∨ j + 1 = 2 * m by omega) with h | h
          · rw [hc' h]
            exact hanti (hc (by omega)) (hc (by omega))
              (show C.corner (2 * m - 1 - (j + 1)) < C.corner (2 * m - 1 - j) by
                have := C.corner_lt (2 * m - 1 - (j + 1)) (by omega)
                rwa [show 2 * m - 1 - (j + 1) + 1 = 2 * m - 1 - j by omega] at this)
          · rw [hlastc h.ge, show 2 * m - 1 - j = 0 by omega, hlast]
            have hl : C.corner (2 * m - 1) < C.corner (2 * m) := by
              have := C.corner_lt (2 * m - 1) (by omega)
              rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
            have := hanti (hc (by omega)) (hc le_rfl) hl
            linarith
        corner_last := by
          rw [hlastc le_rfl, hc' (show 0 < 2 * m by omega), Nat.sub_zero]
        bot_eq := by
          rw [← C.top_eq]
          ext a
          simp only [mem_image, mem_Iio]
          constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨m - 1 - i, by omega, ?_⟩ <;>
            rw [hc' (by omega), hG _ (hc (by omega))]
          · rw [show 2 * m - 1 - 2 * i = 2 * (m - 1 - i) + 1 by omega]
          · rw [show 2 * m - 1 - 2 * (m - 1 - i) = 2 * i + 1 by omega]
        top_eq := by
          rw [← C.bot_eq]
          ext a
          simp only [mem_image, mem_Iio]
          constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨m - 1 - i, by omega, ?_⟩ <;>
            rw [hc' (by omega), hG _ (hc (by omega))]
          · rw [show 2 * m - 1 - (2 * i + 1) = 2 * (m - 1 - i) by omega]
          · rw [show 2 * m - 1 - (2 * (m - 1 - i) + 1) = 2 * i by omega]
        alpha_arc := fun i hi s hs => by
          rw [hc' (by omega), hc' (by omega)] at hs
          obtain ⟨t, ht, e⟩ := hbetween (i := 2 * (m - 1 - i)) (by omega) s (by
            rwa [show 2 * (m - 1 - i) + 1 = 2 * m - 1 - 2 * i by omega,
              show 2 * (m - 1 - i) = 2 * m - 1 - (2 * i + 1) by omega])
          exact e ▸ C.alpha_arc _ (by omega) t ht
        beta_arc := fun i hi s hs => by
          rw [hc' (by omega)] at hs
          rcases (show i + 1 < m ∨ i + 1 = m by omega) with h | h
          · rw [hc' (by omega)] at hs
            obtain ⟨t, ht, e⟩ := hbetween (i := 2 * (m - 2 - i) + 1) (by omega) s (by
              rwa [show 2 * (m - 2 - i) + 1 + 1 = 2 * m - 1 - (2 * i + 1) by omega,
                show 2 * (m - 2 - i) + 1 = 2 * m - 1 - (2 * i + 2) by omega])
            exact e ▸ C.beta_arc (m - 2 - i) (by omega) t (by
              rwa [show 2 * (m - 2 - i) + 2 = 2 * (m - 2 - i) + 1 + 1 by ring])
          · rw [hlastc (by omega), show 2 * m - 1 - (2 * i + 1) = 0 by omega, hlast] at hs
            obtain ⟨t, ht, e⟩ := hbetween (i := 2 * m - 1) (by omega) (s - 2 * π) (by
              rw [show 2 * m - 1 + 1 = 2 * m by omega]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
            rw [← circlePoint_add_two_pi (s - 2 * π), sub_add_cancel] at e
            exact e ▸ C.beta_arc (m - 1) (by omega) t (by
              rwa [show 2 * (m - 1) + 1 = 2 * m - 1 by omega,
                show 2 * (m - 1) + 2 = 2 * m - 1 + 1 by omega])
        convex := fun a ha => C.convex a (Or.symm ha)
        common := fun a ha => hGK ▸ C.common a (And.symm ha)
        baseRay := C.baseRay
        east := by
          rcases C.east with ⟨h1, h2⟩ | ⟨c, h1, h2, h3, ⟨t, ht, he⟩, hr⟩
          · exact .inl ⟨h1, hGK ▸ h2⟩
          · refine .inr ⟨c, h1, h2, h3,
          ⟨ψ t, ?_, (hG t ⟨ht.1.le, ht.2.le.trans (hc (by omega)).2⟩).trans he⟩,
              hGB ▸ hr⟩
            rw [hc' (by omega), hc' (by omega), show 2 * m - 1 - 0 = 1 by omega,
              show 2 * m - 1 - 1 = 0 by omega]
            exact ⟨hanti ⟨ht.1.le, ht.2.le.trans (hc (by omega)).2⟩ (hc (by omega)) ht.2,
              hanti (hc (Nat.zero_le _)) ⟨ht.1.le, ht.2.le.trans (hc (by omega)).2⟩ ht.1⟩
        index_eq := by
          have h := C.index_eq
          simp only [AnalyticBorderedDiagram.embeddedIndex] at h ⊢
          linarith }
    exact ⟨C', hGhol⟩

end FurtherProofs.BorderedCells
