/-
The links of a sweep and of the opposite sweep as twins.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.EventOrders
import Canon.Lemmas.Lasagna.CableBraid.Slide.Homotopy
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# A sweep and the opposite sweep are twins

The links of a sweep and of the opposite sweep have one shadow.  Their orders of height differ
exactly at the two crossings of the pair, at the moving and at the fixed end of the turn: two
other parallels over each other are in the windows of a crossing of the winding, where the small
offsets do not change the order.

## Main definitions

* `FurtherProofs.LasagnaBraid.pairEnd`: the parameters of the two crossings of the pair.

## Main results

* `FurtherProofs.LasagnaBraid.isEmbedded_winding`: the links of a sweep exist.
* `FurtherProofs.LasagnaBraid.isTwinAt_winding`: between the events the links are twins.
* `FurtherProofs.LasagnaBraid.height_lt_opposite`: outside the pair's life they are ordered
  alike.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Lasagna.CableBraid
open Diagram (vertProj SameParam)
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d u : ℝ}

/-- The states of a sweep are embedded. -/
theorem isEmbedded_winding (h : S.IsFine η σ γ d) (u : ℝ) : (S.winding u).IsEmbedded :=
  Parallels.isEmbedded (h.isSmall u).toIsClose h.windows fun _ _ _ hc hne =>
    Exchange.State.offset_ne (S.state u) hc hne

/-- The parameters on the first parallel of the pair of its crossing at the moving end and of that
at the fixed end. -/
def pairEnd (S : X.Sweep) (e : Fin 2) (u : ℝ) : ℝ :=
  ((X.dir X.fst : ℤ) : ℝ) * ![S.profile.movingEnd u, S.profile.fixedEnd u] e

/-- The ends depend continuously on the time. -/
theorem continuous_pairEnd (S : X.Sweep) (e : Fin 2) : Continuous (pairEnd S e) := by
  refine continuous_const.mul ?_
  have ha := Real.continuous_arccos.comp S.profile.contDiff_level.continuous
  fin_cases e
  · exact S.profile.contDiff_middle.continuous.add ha
  · exact S.profile.contDiff_middle.continuous.sub ha

/-- A point with the plane projection of another is at the same parameter or lies over it. -/
theorem sameParam_or_meets {V : Winding n} {i j : Fin n} {s t : ℝ}
    (h : planeProj (V.curve i s) = planeProj (V.curve j t)) :
    SameParam i j s t ∨ V.Meets i j s t := by
  have hv : vertProj (V.curve i s) = vertProj (V.curve j t) := by
    ext k
    fin_cases k
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  obtain ⟨hr, hf⟩ := Winding.vertProj_curve_eq_iff.1 hv
  exact (em (SameParam i j s t)).imp_right fun hne => ⟨hf, hr, hne⟩

/-- Points over each other have one plane projection. -/
theorem planeProj_eq_of_meets {V : Winding n} {i j : Fin n} {s t : ℝ} (h : V.Meets i j s t) :
    planeProj (V.curve i s) = planeProj (V.curve j t) := by
  have hv := h.vertProj_eq
  exact Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv)

/-- The third coordinate of a winding curve is the height. -/
theorem curve_two (V : Winding n) (i : Fin n) (s : ℝ) : V.curve i s 2 = V.height i s := by
  simp [Winding.curve, Braid.ClosedBraid.cyl]

/-- The two sweeps have one shadow. -/
theorem planeProj_curve_opposite (S : X.Sweep) (u : ℝ) (i : Fin n) (s : ℝ) :
    planeProj ((S.opposite.winding u).curve i s) = planeProj ((S.winding u).curve i s) := by
  simp [planeProj, Winding.curve, Braid.ClosedBraid.cyl, S.radius_opposite u, S.turns_opposite u]

/-- A crossing of the pair lies over the first parallel. -/
theorem planeProj_eq_of_pair {τ x : ℝ} (h0 : S.profile.turn u x = 0) {a : Fin n}
    (ha : a = X.fst ∨ a = X.snd) {k : ℤ} (hτ : τ = x + k * (2 * Real.pi)) :
    planeProj ((S.winding u).curve a ((S.state u).parallels.sign a * τ)) =
      planeProj ((S.winding u).curve X.fst ((X.dir X.fst : ℤ) * x : ℝ)) := by
  rw [hτ, mul_add, Parallels.sign_mul_turns,
    (Winding.periodic_curve (W := S.winding u) a).int_mul]
  rcases ha with rfl | rfl
  · rfl
  · exact (planeProj_eq_of_meets (Exchange.Sweep.meets_pair h0)).symm

/-- Parallels over each other are at one pass as the pair at a zero, the two sweeps then ordering
them oppositely, or the sweeps order them alike. -/
theorem order_cases (h : S.IsFine η σ γ d) {i j : Fin n} {s t : ℝ}
    (hij : (S.winding u).Meets i j s t)
    (hlt : (S.winding u).height i s < (S.winding u).height j t) :
    (∃ x, S.profile.turn u x = 0 ∧
        planeProj ((S.winding u).curve i s) =
          planeProj ((S.winding u).curve X.fst ((X.dir X.fst : ℤ) * x : ℝ)) ∧
        (S.opposite.winding u).height j t < (S.opposite.winding u).height i s) ∨
      (¬ (S.state u).parallels.SamePass i j ((S.state u).parallels.sign i * s)
          ((S.state u).parallels.sign j * t) ∧
        (S.opposite.winding u).height i s < (S.opposite.winding u).height j t) := by
  set P := (S.state u).parallels
  have ho := (P.meets_iff i j s t).1 hij
  have es : P.sign i * (P.sign i * s) = s := P.sign_mul_sign_mul i s
  have et : P.sign j * (P.sign j * t) = t := P.sign_mul_sign_mul j t
  by_cases hs : P.SamePass i j (P.sign i * s) (P.sign j * t)
  · obtain ⟨h0, hp, k, hk⟩ := Exchange.Sweep.pair_of_samePass ho hs
    have hi : i = X.fst ∨ i = X.snd := hp.imp And.left And.left
    have hproj := planeProj_eq_of_pair (S := S) h0 hi (τ := P.sign i * s) (k := 0) (by simp)
    rw [es] at hproj
    refine Or.inl ⟨_, h0, hproj, ?_⟩
    have hpt : ∀ V : Winding n, V.height j t = V.height j (P.sign j * (P.sign i * s)) :=
      fun V => by rw [hk, mul_add, P.sign_mul_turns, et, (V.periodic_height j).int_mul]
    have hps : ∀ V : Winding n, V.height i s = V.height i (P.sign i * (P.sign i * s)) :=
      fun V => by rw [es]
    rw [hpt, hps] at hlt ⊢
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Exchange.Sweep.height_pair_order (S := S) h0 with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩ <;>
      first | exact c₂ | exact absurd c₁ hlt.not_gt
  · have hn := (ho.samePass_or_nearMeet (h.isSmall u).toIsClose h.windows).resolve_left hs
    refine Or.inr ⟨hs, ?_⟩
    rw [← es, ← et] at hlt ⊢
    rcases h.height_sign_mul_order (u := u) hn with ⟨-, c⟩ | ⟨c, -⟩
    exacts [c, absurd hlt c.not_gt]

/-- Where the turn has no zero the sweeps order all parallels alike. -/
theorem height_lt_opposite (h : S.IsFine η σ γ d) (hu : 1 < |S.profile.level u|) {i j : Fin n}
    {s t : ℝ} (hij : planeProj ((S.winding u).curve i s) = planeProj ((S.winding u).curve j t))
    (hlt : (S.winding u).height i s < (S.winding u).height j t) :
    (S.opposite.winding u).height i s < (S.opposite.winding u).height j t := by
  rcases sameParam_or_meets hij with ⟨rfl, k, hk⟩ | hm
  · rw [show s = t + k * (2 * Real.pi) by linarith,
      ((S.winding u).periodic_height i).int_mul] at hlt
    exact absurd hlt (lt_irrefl _)
  rcases order_cases h hm hlt with ⟨x, h0, -, -⟩ | ⟨-, h'⟩
  exacts [absurd (S.profile.exists_end_of_turn_eq_zero h0).1 hu.not_ge, h']

/-- **Between the events the sweep and the opposite sweep are twins** with the crossings of the
pair marked. -/
theorem isTwinAt_winding (h : S.IsFine η σ γ d) (h' : S.opposite.IsFine η σ γ d)
    (hu : |S.profile.level u| < 1) (hp : ∀ k υ, ¬ S.IsPassage η u k υ) :
    IsTwinAt ((S.winding u).link (isEmbedded_winding h u))
      ((S.opposite.winding u).link (isEmbedded_winding h' u))
      fun e => (X.fst, pairEnd S e u) := by
  set V := S.winding u
  set P := (S.state u).parallels
  have hgen := Exchange.Sweep.isGeneric h hu.ne hp
  have hends := S.profile.turn_ends_eq_zero hu.le
  have h0 : ∀ e, S.profile.turn u (![S.profile.movingEnd u, S.profile.fixedEnd u] e) = 0 :=
    Fin.forall_fin_two.2 ⟨hends.2, hends.1⟩
  -- a point over a crossing of the pair is on one of its two strands
  have strand : ∀ e i s, planeProj (V.curve i s) = planeProj (V.curve X.fst (pairEnd S e u)) →
      SameParam i X.fst s (pairEnd S e u) ∨
        SameParam i X.snd s (P.sign X.snd * ![S.profile.movingEnd u, S.profile.fixedEnd u] e) :=
    fun e i s hi => (sameParam_or_meets hi).imp_right fun hm =>
      hgen.2 _ _ _ _ _ _ hm (Exchange.Sweep.meets_pair (h0 e))
  have hcurve : ∀ {a b : Fin n} {x y : ℝ}, SameParam a b x y → V.curve a x = V.curve b y := by
    rintro a b x y ⟨rfl, k, hk⟩
    rw [show x = y + k * (2 * Real.pi) by linarith]
    exact (Winding.periodic_curve a).int_mul k y
  refine ⟨fun i s => planeProj_curve_opposite S u i s, fun e => ⟨mem_iUnion.2 ⟨_, _, rfl⟩,
    V.curve X.snd (P.sign X.snd * ![S.profile.movingEnd u, S.profile.fixedEnd u] e),
    mem_iUnion.2 ⟨X.snd, _, rfl⟩, ?_, ?_⟩, fun he => ?_, fun i s j t hproj hlt => ?_⟩
  · intro he
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) he
    simp only [Winding.link_apply, curve_two] at this
    exact isEmbedded_winding h u _ _ _ _ (Exchange.Sweep.meets_pair (h0 e)) this.symm
  · exact (planeProj_eq_of_meets (Exchange.Sweep.meets_pair (h0 e))).symm
  · simp only [Winding.link_apply] at he
    rcases strand 1 _ _ he with hsp | ⟨e', -⟩
    swap
    · exact X.fst_ne_snd e'
    obtain ⟨-, k, hk'⟩ := (P.sameParam_sign_iff X.fst X.fst (S.profile.movingEnd u)
      (S.profile.fixedEnd u)).1 hsp
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    have ha : Real.arccos (S.profile.level u) = (k : ℝ) * Real.pi := by
      simp only [Profile.movingEnd, Profile.fixedEnd] at hk'
      linarith
    have := congrArg (fun x => Real.cos x ^ 2) ha
    simp only [Real.cos_arccos h1.le h2.le, Real.cos_int_mul_pi] at this
    rw [← zpow_natCast ((-1 : ℝ) ^ _) 2, ← zpow_mul, mul_comm, zpow_mul] at this
    norm_num at this
    rcases this with e | e <;> linarith
  simp only [Winding.link_apply, curve_two] at hlt hproj ⊢
  rcases sameParam_or_meets hproj with hsp | hm
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (hcurve hsp)
    simp only [curve_two] at this
    exact absurd hlt (by rw [this]; exact lt_irrefl _)
  rcases order_cases h hm hlt with ⟨x, hx, hix, hrev⟩ | ⟨hns, hkeep⟩
  · refine iff_of_true hrev ?_
    obtain ⟨-, k, hk | hk⟩ := S.profile.exists_end_of_turn_eq_zero hx
    · exact ⟨1, hix.trans (planeProj_eq_of_pair (h0 1) (.inl rfl) hk)⟩
    · exact ⟨0, hix.trans (planeProj_eq_of_pair (h0 0) (.inl rfl) hk)⟩
  refine iff_of_false hkeep.not_gt fun ⟨e, he⟩ => hns ?_
  have side : ∀ a r, planeProj (V.curve a r) = planeProj (V.curve X.fst (pairEnd S e u)) →
      X.comp a = X.comp X.fst ∧ ∃ l : ℤ,
        P.sign a * r = ![S.profile.movingEnd u, S.profile.fixedEnd u] e + l * (2 * Real.pi) := by
    intro a r har
    rcases strand e a r har with q | q <;> obtain ⟨rfl, l, hl⟩ := id q <;>
      rw [← P.sign_mul_sign_mul _ r] at q <;>
      obtain ⟨-, l, hl⟩ := (P.sameParam_sign_iff _ _ _ _).1 q
    exacts [⟨rfl, l, by linarith⟩, ⟨X.comp_snd, l, by linarith⟩]
  obtain ⟨ha, l₁, hl₁⟩ := side i s he
  obtain ⟨hb, l₂, hl₂⟩ := side j t (hproj.symm.trans he)
  exact ⟨ha.trans hb.symm, l₁ - l₂, by rw [hl₁, hl₂]; push_cast; ring⟩

end FurtherProofs.LasagnaBraid

end
