/-
The braid of the loop with the tails of a cap.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.HalfTails
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.LoopClass
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Slide

/-!
# The loop under a cap as a full turn

In the cable with a further pair, let the innermost old strand against the component run along
the loop round the feet of the cap, with the two tails at half speed.  The tails retract, and the
loop alone has the map of the full turn of the two innermost strands.  Without the loop the class
is trivial.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.loopStrands`: the old strands during the loop.
* `FurtherProofs.LasagnaBraid.Opposite.classMap_loopStrands`: the map of this braid.
* `FurtherProofs.LasagnaBraid.Opposite.classMap_restStrands`: the map of the resting one.
-/

open scoped ContDiff Topology
open Metric Set Function
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- The strands of the cable while the loop runs, over the radii from `1/2` to `1`. -/
def loopStrands (hn : 0 < k.2 l) (X ν δ₀ : ℝ) : Strand k → ℝ → ℂ :=
  fun c ρ => slidePaths hn X ν δ₀ 0 c (ρ / 2)

/-- At stage zero the pressed loop is the loop. -/
theorem pressedLoop_zero (X ν δ₀ u : ℝ) : pressedLoop X ν δ₀ 0 u =
    loopPlace X (11 / 20) (fun x => δ₀ * bottomArc ν x) (5 * δ₀) u :=
  Complex.ext rfl (by simp [pressedLoop])

/-- At stage zero the sliding loop is the loop run over a band of radii. -/
theorem slideLoop_zero (X ν δ₀ ρ : ℝ) :
    slideLoop X ν δ₀ 0 ρ = pressedLoop X ν δ₀ 0 (20 * (ρ - 1 / 3)) := by
  have h : ∀ c : ℝ, 0 ≤ c → Real.smoothTransition (4 * 0 - c) = 0 := fun c hc =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h0 : Real.smoothTransition (4 * (0 : ℝ)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  rw [pressedLoop_zero, slideLoop, h 3 (by norm_num), stageBand, stageLift, h 1 zero_le_one, h0]
  unfold stageBottom
  rw [h 2 (by norm_num)]
  simp [loopPlace]

/-- The loop reads only the time cut down to the unit interval. -/
theorem pressedLoop_projIcc (X ν δ₀ u : ℝ) :
    pressedLoop X ν δ₀ 0 (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = pressedLoop X ν δ₀ 0 u := by
  simp only [pressedLoop_zero]
  have hQ : (fun x => δ₀ * bottomArc ν x) (-(1 / 2)) = 0 := by simp [bottomArc]
  rcases le_or_gt u 0 with h | h
  · rw [projIcc_of_le_left _ h, loopPlace_of_le hQ _ (.inl h), loopPlace_of_le hQ _ (.inl le_rfl)]
  rcases le_or_gt 1 u with h' | h'
  · rw [projIcc_of_right_le _ h', loopPlace_of_le hQ _ (.inr h'),
      loopPlace_of_le hQ _ (.inr le_rfl)]
  · rw [projIcc_of_mem _ ⟨h.le, h'.le⟩]

variable {hp : 0 < k.1 l} {hn : 0 < k.2 l} {β X ν δ₀ δ : ℝ}

/-- The innermost strand against the component stays it under a further pair. -/
theorem old_innerNeg (h' : 0 < (addPair k l).2 l) :
    Strand.old l (innerNeg hn) = (innerNeg h' : Strand (addPair k l)) := rfl

variable (hfit : LoopFit hp β X ν δ₀ δ)
include hfit

/-- The loop round the feet of the cap fits in the cable with the further pair. -/
theorem footSizes_addPair (hn : 0 < k.2 l) : FootSizes (addPair k l) l X ν δ₀ := by
  obtain ⟨hX, hX'⟩ := hfit.left_mem
  obtain ⟨hν, hν'⟩ := hfit.root_mem
  obtain ⟨h1, -⟩ := copyRadius_mem_Ico (k.1 l)
  have h2 := copyRadius_mem_Ico (k.2 l)
  have h23 : (2 / 3 : ℝ) ≤ copyRadius (k.2 l) := by
    have hj : (1 : ℝ) ≤ k.2 l := by exact_mod_cast hn
    rw [copyRadius, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨⟨hX, by linarith⟩, ⟨by linarith [h2.2], hν'⟩, hfit.scale_mem, fun c hc => ?_⟩
  rcases Strand.old_or_born c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Strand.point_old]
    have hal : a.1 = l := by simpa using hc
    rcases eq_or_ne a (innerPos hp) with rfl | hne
    · rw [point_innerPos, Complex.ofReal_re]
      constructor <;> intro h <;> linarith
    rcases hfit.others a hal hne with g | ⟨g, g'⟩ <;> constructor <;> intro h <;> linarith
  · cases b <;>
      simp only [Strand.born, Strand.point, Sum.elim_inl, Sum.elim_inr, Complex.neg_re,
        Complex.ofReal_re] <;>
      constructor <;> intro h <;> linarith

/-- The loop in the larger cable gives the paths of the old strands. -/
theorem loopStrands_eq (hn : 0 < k.2 l) (hp' : 0 < (addPair k l).1 l)
    (hn' : 0 < (addPair k l).2 l) (c : Strand k) (ρ : ℝ) :
    loopStrands hn X ν δ₀ c ρ =
      (pressedConf hp' hn' (footSizes_addPair hfit hn) 0 (20 * (ρ / 2 - 1 / 3))).1
        (Strand.old l c) := by
  show _ = update Strand.point (innerNeg hn') _ (Strand.old l c)
  rcases eq_or_ne c (innerNeg hn) with rfl | h
  · rw [loopStrands, slidePaths, update_self, old_innerNeg hn', update_self, slideLoop_zero]
    rfl
  · rw [loopStrands, slidePaths, update_of_ne h, update_of_ne fun e =>
      h (Strand.old_injective (e.trans (old_innerNeg hn').symm)), Strand.point_old]
    rfl

/-- The old strands during the loop make a braid. -/
theorem isBraidPath_loopStrands (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hn : 0 < k.2 l)
    (hp' : 0 < (addPair k l).1 l) (hn' : 0 < (addPair k l).2 l) :
    IsBraidPath (1 : CablePerm k) (loopStrands hn X ν δ₀) := by
  have hcap := isCapStrands_slidePaths (hn := hn) hfit hβ 0
  refine isBraidPath_of_mem (fun c => (hcap.contDiff c).comp (contDiff_id.div_const 2))
    (fun c => ?_) fun ρ _ => ?_
  · rw [CablePerm.onStrands_one]
    refine ⟨by rw [loopStrands, show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, hcap.source], ?_⟩
    rcases eq_or_ne c (innerNeg hn) with rfl | h
    · rw [loopStrands, slidePaths, update_self, slideLoop_eq_of_outside X ν δ₀ (.inr (by
        rw [stageBand, Real.smoothTransition.zero_of_nonpos (by norm_num)]
        norm_num)), point_innerNeg]
      push_cast; ring
    · rw [loopStrands, slidePaths, update_of_ne h]; rfl
  · simp only [loopStrands_eq hfit hn hp' hn']
    obtain ⟨h1, h2⟩ := (pressedConf hp' hn' (footSizes_addPair hfit hn) 0
      (20 * (ρ / 2 - 1 / 3))).2
    exact ⟨fun c => h1 _, fun c c' hcc e =>
      Strand.old_injective (h2 _ _ (by simpa using hcc) e)⟩

/-- The loop keeps off the tails. -/
theorem isOffTails_loopStrands (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hn : 0 < k.2 l) :
    IsOffTails (innerPos hp) δ (loopStrands hn X ν δ₀) := by
  intro a ha ρ _ θ hθ
  have hπ := Real.pi_gt_three
  obtain ⟨hδ, hδβ⟩ := hfit.tail_mem
  have hθ' : θ ∈ Icc (0 : ℝ) Real.pi := by
    rcases hθ with h | h <;> constructor <;> linarith [h.1, h.2, hβ.2]
  rcases eq_or_ne a (innerNeg hn) with rfl | h
  · rw [loopStrands, slidePaths, update_self, ← strandPlace_of_mem (innerPos hp)
      ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩]
    rcases hθ with g | g
    · obtain ⟨g1, g2, g3⟩ := hfit.cap θ ⟨by linarith [g.1], g.2⟩
      exact slideLoop_ne_of_low hfit (by norm_num) g1 g2 (.inl (g3 g.1)) _
    · intro e
      have := hfit.return_re θ ⟨by linarith [g.1, hβ.2], by linarith [g.2]⟩
      rw [← e] at this
      linarith [re_slideLoop_le hfit 0 (ρ / 2)]
  · rw [loopStrands, slidePaths, update_of_ne h]
    exact fun e => point_notMem_arc a ha (strandPoint_image (innerPos hp) ▸ ⟨θ, hθ', e.symm⟩)

omit hfit

/-- Resting strands make a braid. -/
theorem isBraidPath_restStrands : IsBraidPath (1 : CablePerm k) (Shape.constPath k) :=
  isBraidPath_of_mem (fun _ => contDiff_const)
    (fun b => ⟨rfl, by rw [CablePerm.onStrands_one]; rfl⟩)
    fun _ _ => ⟨fun b => norm_point_lt_one b, fun _ _ hi e => Strand.point_injective hi e⟩

/-- Resting strands keep off the tails. -/
theorem isOffTails_restStrands (P : Strand k) {δ : ℝ} (hδ : δ ≤ 1) :
    IsOffTails P δ (Shape.constPath k) := by
  intro a ha ρ _ θ hθ e
  have hπ := Real.pi_gt_three
  refine point_notMem_arc a ha (strandPoint_image P ▸ ⟨θ, ?_, e.symm⟩)
  rcases hθ with h | h <;> constructor <;> linarith [h.1, h.2]

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- Resting strands with half tails act as the identity. -/
theorem classMap_restStrands (P : Strand k) {δ : ℝ} (hδ : 0 < δ) (hδβ : δ ≤ β / 4)
    (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hoff : IsOffTails P δ (Shape.constPath k)) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (isBraidPath_halfTails P hδ hβ hδβ
      isBraidPath_restStrands hoff (τ := 1) ⟨zero_le_one, le_rfl⟩).toPath) d =
      LinearMap.id := by
  rw [mk_halfTails P hδ hβ hδβ isBraidPath_restStrands hoff]
  refine (congrArg (fun q => A.classMap T (Path.Homotopic.Quotient.mk q) d)
    (Path.ext (funext fun u => Subtype.ext (funext fun b => ?_)))).trans
    (Theory.classMap_refl (A := A) (T := T) (k := addPair k P.1) d)
  show halfTails P β δ 0 (Shape.constPath k) b _ =
    ((1 : CablePerm (addPair k P.1)).onStrands b).point
  rw [CablePerm.onStrands_one, halfTails, extendPaths_eq_addRestingPair P _
    (fun r => tailAt_zero P δ _ _ _) (fun r => tailAt_zero P δ _ _ _)]
  exact congrFun addRestingPair_point b

include hfit in
/-- **The loop with half tails acts as the full turn** of the two innermost strands. -/
theorem classMap_loopStrands (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hn : 0 < k.2 l)
    (hp' : 0 < (addPair k l).1 l) (hn' : 0 < (addPair k l).2 l)
    (hneg : ∀ i : Fin ((addPair k l).2 l + (addPair k l).1 l - 1),
      (i : ℕ) + 1 < (addPair k l).2 l → ∀ d,
        A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    {i : Fin ((addPair k l).2 l + (addPair k l).1 l - 1)} (hi : (i : ℕ) + 1 = (addPair k l).2 l)
    (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (isBraidPath_halfTails (innerPos hp)
      hfit.tail_mem.1 hβ hfit.tail_mem.2 (isBraidPath_loopStrands hfit hβ hn hp' hn')
      (isOffTails_loopStrands hfit hβ hn) (τ := 1) ⟨zero_le_one, le_rfl⟩).toPath) d =
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d := by
  set hs := footSizes_addPair hfit hn
  rw [← classMap_loop_eq_neighbourTwist hp' hn' hs hneg hi (pressedPath hp' hn' hs 0)
    (fun u => congrArg (update Strand.point (innerNeg hn')) (pressedLoop_zero X ν δ₀ u)) d,
    mk_halfTails (innerPos hp) hfit.tail_mem.1 hβ hfit.tail_mem.2
      (isBraidPath_loopStrands hfit hβ hn hp' hn') (isOffTails_loopStrands hfit hβ hn)]
  let g : unitInterval → unitInterval := fun t => projIcc (0 : ℝ) 1 zero_le_one (5 * t - 5 / 3)
  have hg : Continuous g := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have g0 : g 0 = 0 := projIcc_of_le_left _ (by norm_num)
  have g1 : g 1 = 1 := projIcc_of_right_le _ (by norm_num)
  refine congrArg (fun q => A.classMap T q d) ((congrArg Path.Homotopic.Quotient.mk ?_).trans
    (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ g hg g0 g1⟩).symm)
  refine Path.ext (funext fun t => Subtype.ext (funext fun b => ?_))
  show halfTails (innerPos hp) β δ 0 (loopStrands hn X ν δ₀) b (((1 : ℝ) + t) / 2) =
    (pressedConf hp' hn' hs 0 (g t : ℝ)).1 b
  rw [halfTails, extendPaths_eq_addRestingPair (innerPos hp) _
    (fun r => tailAt_zero _ δ _ _ _) (fun r => tailAt_zero _ δ _ _ _)]
  have e : (pressedConf hp' hn' hs 0 (g t : ℝ)) =
      pressedConf hp' hn' hs 0 (20 * (((1 : ℝ) + t) / 2 / 2 - 1 / 3)) := by
    refine Subtype.ext (congrArg (update Strand.point (innerNeg hn')) ?_)
    show pressedLoop X ν δ₀ 0 _ = pressedLoop X ν δ₀ 0 _
    rw [show 20 * (((1 : ℝ) + t) / 2 / 2 - 1 / 3) = 5 * t - 5 / 3 by ring, pressedLoop_projIcc]
  rw [e]
  rcases Strand.old_or_born b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [addRestingPair_old, loopStrands_eq hfit hn hp' hn']
  · rw [addRestingPair_born]
    exact (update_of_ne (fun e => Strand.old_ne_born (innerNeg hn) c
      ((old_innerNeg hn').trans e.symm)) ..).symm

end FurtherProofs.LasagnaBraid.Opposite

end
