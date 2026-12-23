/-
Half twists of two neighbouring strands of one direction.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CableBraid.Slide.TwistClass

/-!
# Half twists of neighbours of one direction

The first half of the full twist of two neighbours of one direction is a braid of the exchange of
the two.  Its diagram is the shell of a cobordism from the mirror image of the cable to itself, and
the map of the full twist is the square of its map.

## Main definitions

* `Lasagna.CableBraid.Winding.halfTwistPath`: the paths.

## Main results

* `Lasagna.CableBraid.Winding.isBraidPath_halfTwistPath`: they are braid paths.
* `Lasagna.CableBraid.Winding.IsModelTube.exists_isShellOf_halfTwist`: their diagrams are shells.
* `Lasagna.CableBraid.Winding.classMap_twistPath_self`: the square.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.CableBraid

universe v w

variable {m n : ℕ} {W : Winding m}

namespace Exchange

/-- The exchange back of the same sign is the exchange with the labels of the pair exchanged. -/
theorem offset_step_back (X : Exchange W n) (t τ : ℝ) (a : Fin n) :
    ((X.back X.lift).step t).offset a τ = (X.step t).offset (Equiv.swap X.fst X.snd a) τ := by
  rcases eq_or_ne a X.fst with rfl | h1
  · rw [Equiv.swap_apply_left, State.offset_snd]
    exact (State.offset_snd (X := X.back X.lift) ((X.back X.lift).step t) τ).trans rfl
  rcases eq_or_ne a X.snd with rfl | h2
  · rw [Equiv.swap_apply_right, State.offset_fst]
    exact (State.offset_fst (X := X.back X.lift) ((X.back X.lift).step t) τ).trans rfl
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, State.offset_of_ne _ h1 h2,
    State.offset_of_ne (X := X.back X.lift) _ h2 h1]
  show ((X.level (Equiv.swap X.fst X.snd a) : ℝ) : ℂ) = _
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end Exchange

namespace Winding

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {η σ γ ε : ℝ}

variable (W) in
/-- **The paths of a half twist in the disc**: the first half of those of the full twist. -/
def halfTwistPath (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {b₁ b₂ : Strand k} (hb : Neighbours b₁ b₂) (l : ℤˣ) (b : Strand k) (r : ℝ) : ℂ :=
  W.twistPath hε hpos hb l l b ((2 * r + 1) / 4)

variable {hε : 0 < ε} {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ} {b₁ b₂ : Strand k}
  {hb : Neighbours b₁ b₂} {l : ℤˣ} {τ : CablePerm k}

theorem twistPath_of_le {r : ℝ} (h : r ≤ 3 / 4) (b : Strand k) :
    W.twistPath hε hpos hb l l b r = tubeCoord ε
      (((W.cableExchange hε hpos hb l).step (2 * (2 * r - 1))).offset
        (Fintype.equivFin _ b) 0) := by
  rw [twistPath, Exchange.twistOffset, pathJoin_of_le (by linarith)]

/-- In the middle of a twist the two strands have changed places. -/
theorem twistPath_half (b : Strand k) :
    W.twistPath hε hpos hb l l b (3 / 4) = (Equiv.swap b₁ b₂ b).point := by
  rw [twistPath, show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num, Exchange.twistOffset_half]
  show tubeCoord ε (((W.cableExchange hε hpos hb l).level (Equiv.swap (Fintype.equivFin _ b₁)
    (Fintype.equivFin _ b₂) (Fintype.equivFin _ b)) : ℝ) : ℂ) = _
  rw [(Fintype.equivFin (Strand k)).injective.swap_apply]
  exact tubeCoord_level_cableExchange _

/-- **The paths of a half twist make a braid of the exchange.** -/
theorem isBraidPath_halfTwistPath (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1)
    (hτ : τ.onStrands = Equiv.swap b₁ b₂) :
    IsBraidPath τ (W.halfTwistPath hε hpos hb l) := by
  have h := isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos) (hb := hb) (l := l) (l' := l)
    hsmall
  refine ⟨fun b => (h.1 b).comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const 4), fun b => ⟨?_, ?_⟩,
    fun b r hr => h.2.2.1 b _ ⟨by linarith [hr.1], by linarith [hr.2]⟩,
    fun b c r hr => h.2.2.2 b c _ ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  · rw [halfTwistPath, show ((2 : ℝ) * (1 / 2) + 1) / 4 = 1 / 2 by norm_num]
    exact (h.2.1 b).1
  · rw [halfTwistPath, show ((2 : ℝ) * 1 + 1) / 4 = 3 / 4 by norm_num, twistPath_half, hτ]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The map of the full twist is the square of that of the half twist.** -/
theorem classMap_twistPath_self {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
    {T : Knot.Tube L} (hτ2 : τ * τ = 1) (hτ : τ.onStrands = Equiv.swap b₁ b₂)
    (hfull : IsBraidPath (1 : CablePerm k) (W.twistPath hε hpos hb l l))
    (hhalf : IsBraidPath τ (W.halfTwistPath hε hpos hb l)) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk hfull.toPath) d =
      (A.classMap T (Path.Homotopic.Quotient.mk hhalf.toPath) d).comp
        (A.classMap T (Path.Homotopic.Quotient.mk hhalf.toPath) d) := by
  rw [← Theory.classMap_trans]
  have gen : ∀ (υ : CablePerm k) (hυ : υ = 1)
      (q : Path.Homotopic.Quotient (1 : CablePerm k).conf υ.conf),
      A.classMap T q d =
        A.classMap T (q.cast rfl (congrArg CablePerm.conf hυ).symm) d := by
    rintro υ rfl q
    induction q using Path.Homotopic.Quotient.ind with
    | mk g => rfl
  rw [gen _ hτ2]
  congr 1
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext
    (funext fun b => ?_)))
  simp only [Path.cast_coe, Path.trans_apply]
  split_ifs with hu
  · show W.twistPath hε hpos hb l l b ((1 + (u : ℝ)) / 2) =
      W.twistPath hε hpos hb l l b ((2 * ((1 + 2 * (u : ℝ)) / 2) + 1) / 4)
    congr 1
    ring
  · show W.twistPath hε hpos hb l l b ((1 + (u : ℝ)) / 2) = W.twistPath hε hpos hb l l
      (τ.onStrands b) ((2 * ((1 + (2 * (u : ℝ) - 1)) / 2) + 1) / 4)
    have hu' : (1 : ℝ) / 2 < u := not_le.1 hu
    rw [twistPath, Exchange.twistOffset, pathJoin_of_lt (by linarith),
      twistPath_of_le (by linarith [u.2.2]) (τ.onStrands b), hτ,
      ← (Fintype.equivFin (Strand k)).injective.swap_apply]
    show tubeCoord ε ((((W.cableExchange hε hpos hb l).back
      (W.cableExchange hε hpos hb l).lift).step _).offset _ 0) = _
    rw [Exchange.offset_step_back]
    show tubeCoord ε (((W.cableExchange hε hpos hb l).step _).offset
      (Equiv.swap (Fintype.equivFin _ b₁) (Fintype.equivFin _ b₂) _) 0) = _
    congr 4
    ring

/-- **The diagram of a half twist is the shell** of a cobordism from the mirror image of the cable
to itself. -/
theorem IsModelTube.exists_isShellOf_halfTwist {T : Knot.Tube L} (hT : W.IsModelTube ε T)
    (hW : W.IsWindows η σ γ)
    (hsmall : ∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
      |ε * Real.arctan b.point.re| < σ / 2)
    (hτ : τ.onStrands = Equiv.swap b₁ b₂)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsBraidDiagram T (W.halfTwistPath hε hpos hb l) E) {n₀ : ℕ}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    (e : Fin (Fintype.card (Strand k)) ≃ Fin n₀)
    (hM : ∀ a θ, Knot.mirrorMap ((W.cableParallels k hpos).winding.curve a θ) = M (e a) θ) :
    ∃ S : Knot.LinkCobordism M M, E.IsShellOf S := by
  set X := W.cableExchange hε hpos hb l
  let P := fun t => (X.step t).parallels
  have hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2 := fun a => hsmall _
  have hemb : ∀ t, (P t).winding.IsEmbedded := fun t =>
    Parallels.isEmbedded (Exchange.State.isClose _ hX) hW fun a b υ hc hne =>
      Exchange.State.offset_ne _ hc hne
  let Φ := fun t => (P t).mirrorLink (hemb t)
  have hΦ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 a p.2 :=
    Parallels.contDiff_mirror_curve P (fun _ => rfl) (fun _ => rfl) fun a =>
      Exchange.State.contDiff_offset_family X.step X.contDiff_step.1 X.contDiff_step.2 a
  let π := Equiv.swap (Fintype.equivFin (Strand k) b₁) (Fintype.equivFin (Strand k) b₂)
  have hπ : ∀ a, (Fintype.equivFin (Strand k)).symm (π a) =
      τ.onStrands ((Fintype.equivFin (Strand k)).symm a) := fun a => by
    obtain ⟨b, rfl⟩ := (Fintype.equivFin (Strand k)).surjective a
    simp only [π, (Fintype.equivFin (Strand k)).injective.swap_apply, Equiv.symm_apply_apply, hτ]
  have h1 : ∀ a θ, (P 1).winding.curve a θ = (W.cableParallels k hpos).winding.curve (π a) θ := by
    intro a θ
    rw [curve_cableParallels, hπ]
    have hs : (P 1).sign a =
        (τ.onStrands ((Fintype.equivFin (Strand k)).symm a)).direction := by
      refine Eq.trans (W.sign_cableParallels k hpos a) ?_
      rcases (Fintype.equivFin (Strand k)).symm a with ⟨i, x | x⟩ <;> rfl
    have hc : (P 1).comp a = (τ.onStrands ((Fintype.equivFin (Strand k)).symm a)).1 := rfl
    rw [← hs]
    refine (P 1).curve_eq_tubePoint hc ?_
    rw [← hπ]
    exact (Exchange.State.offset_of_turn_eq_one (X.step 1) (fun _ => rfl)
      (fun _ => flatTurn_of_ge (by norm_num)) a _).trans (level_cableExchange hε hpos hb l _)
  have h0 : ∀ a θ, Φ 0 a θ = M (e a) θ := fun a θ => by
    rw [← hM, Parallels.mirrorLink_apply,
      Parallels.curve_congr (P := P 0) (Q := W.cableParallels k hpos) rfl rfl
        (funext fun a => funext fun υ => (Exchange.State.offset_of_turn_eq_neg_one (X.step 0)
          (fun _ => rfl) (fun _ => flatTurn_of_le (by norm_num)) a υ).trans
            (level_cableExchange hε hpos hb l a))]
  let S := Knot.LinkCobordism.ofFamilyBetween Φ hΦ (ε := 1 / 3) (by norm_num)
    (fun t ht => by simp only [Φ, P, Exchange.step_eq_zero ht.le])
    (fun t ht => by simp only [Φ, P, Exchange.step_eq_one (show 2 / 3 ≤ t by linarith)]) e
    (π.trans e) h0 fun a θ => by
      rw [Parallels.mirrorLink_apply, h1, hM, Equiv.trans_apply]
  refine ⟨S, hT.isShellOf_of_isBraidDiagram hE (Fintype.equivFin _).symm P ?_ S fun t _ x =>
    (Knot.LinkCobordism.mem_ofFamilyBetween_iff ..).trans
      (Parallels.mem_carrier_mirrorLink_iff _ (hemb t))⟩
  intro t ht a
  refine ⟨rfl, W.sign_cableParallels k hpos a, fun υ => ?_⟩
  rw [halfTwistPath, tubeOffset_twistPath, Exchange.twistOffset,
    pathJoin_of_le (by linarith [ht.2]), Equiv.apply_symm_apply]
  show (X.step t).offset a υ = (X.step _).offset a 0
  rw [show 2 * (2 * ((2 * ((1 + t) / 2) + 1) / 4) - 1) = t by ring]
  rfl

end Winding

end Lasagna.CableBraid

end
