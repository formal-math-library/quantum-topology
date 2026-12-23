/-
The twist of classes of curves is a relative twisting number.
-/
import Canon.Lemmas.Links2.Proofs.AnnularTwist.Lines

/-!
# Twists of classes of curves

For three classes of simple closed curves on a closed surface, the second and third meeting the
first, the proofs choose lifts of curves of these classes and a direction, and take the twist of the
lifts.  So their number is an official relative twisting number, and other lifts in minimal position
give the same number up to a constant and a sign.

## Main results

* `Published2.Links.AnnularTwist.exists_twist_eq_relativeTwist`: the twist is a relative twisting
  number of lifts.
* `Published2.Links.AnnularTwist.natAbs_relativeTwist_bounds`: the comparison for all lifts.
-/

open Set Function Filter Surface Topology NormalSurfaces.Conjugacy
open NormalSurfaces.Conjugacy.MarkedSurface Published2.AnnularTwist
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Published2.Links.AnnularTwist

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}
  {L X Y : Line p}

/-! ### Lines run backwards -/

/-- A line run backwards. -/
def reverse (L : Line p) : Line p where
  curve := L.curve.reparam _ Canon.SimpleClosedCurve.isParameterChange_neg
  lift := ⟨fun t => L.lift (-t), by fun_prop⟩
  elt := L.elt⁻¹
  proj t := L.proj (-t)
  add_one t := by
    show L.lift (-(t + 1)) = L.elt⁻¹ • L.lift (-t)
    rw [eq_inv_smul_iff, ← L.add_one]
    congr 1
    ring

/-- It has the same points. -/
theorem range_reverse (L : Line p) : (reverse L).range = L.range :=
  (Equiv.neg ℝ).surjective.range_comp L.lift

/-- Its curve is the same up to direction. -/
theorem isHomotopicTo_reverse (L : Line p) : (reverse L).curve.IsHomotopicTo L.curve :=
  ⟨-1, .inr rfl, by
    simpa using! LoopHomotopic.refl (reverse L).curve.contMDiff_toFun.continuous
      (reverse L).curve.periodic⟩

/-- Minimal position does not depend on directions. -/
theorem inPosition_reverse (h : InPosition L X) : InPosition (reverse L) X := by
  have hr : (reverse L).curve.range = L.curve.range :=
    L.curve.range_reparam Canon.SimpleClosedCurve.isParameterChange_neg
  refine ⟨fun s t hst => ?_, fun ψ hψ => hr ▸ h.minimal ψ hψ, fun ψ hψ => ?_,
    (isHomotopicTo_reverse L).not_null h.not_null, h.not_null'⟩
  · show Submodule.span ℝ {(L.curve.reparam _
      Canon.SimpleClosedCurve.isParameterChange_neg).velocity s, _} = ⊤
    rw [L.curve.velocity_reparam_neg, ← neg_one_smul ℝ (L.curve.velocity (-s)),
      Canon.SimpleClosedCurve.span_smul_pair (neg_ne_zero.2 one_ne_zero)]
    exact h.transverse (-s) t hst
  · have hψ' : LoopHomotopic L.curve.toFun fun t => ψ (-1 * t) := by
      simpa [reverse, Canon.SimpleClosedCurve.reparam] using hψ.comp_mul (ε := -1) (.inr rfl)
    have hper : ∀ t, ψ (t + 1) = ψ t := fun t => by
      obtain ⟨H, -, -, h1, hp⟩ := hψ
      rw [← h1, ← h1, hp]
    rw [hr]
    refine (h.minimal' _ hψ').trans ?_
    refine encard_le_encard_of_injOn (f := fun t => if t = 0 then 0 else 1 - t) ?_ ?_
    · rintro t ⟨ht, htX⟩
      rcases eq_or_ne t 0 with rfl | h0
      · simpa using! htX
      · have h1 : ψ (1 - t) = ψ (-1 * t) := by
          rw [← hper (-1 * t)]
          congr 1
          ring
        simp only [if_neg h0]
        refine ⟨⟨by linarith [ht.2], by linarith [ht.1.lt_of_ne' h0]⟩, ?_⟩
        rw [mem_preimage, h1]
        exact htX
    · rintro s ⟨hs, -⟩ t ⟨ht, -⟩ hst
      simp only at hst
      split_ifs at hst with h1 h2 h2
      · rw [h1, h2]
      · linarith [ht.2]
      · linarith [hs.2]
      · linarith

/-- Exchanging the ends of the second line changes the sign of the relative twisting number. -/
theorem relativeTwist_reverse (T : E ≃ₜ E) (α : C(ℝ, E)) (Y : Line p) :
    relativeTwist T α (reverse Y).lift = -relativeTwist T α Y.lift := by
  have htop : ∀ P : E → Prop, (∀ᶠ t in atTop, P ((reverse Y).lift t)) ↔
      ∀ᶠ t in atBot, P (Y.lift t) := fun P =>
    ⟨fun h => (tendsto_neg_atBot_atTop.eventually h).mono fun t ht => by
      simpa [reverse] using ht, fun h => tendsto_neg_atTop_atBot.eventually h⟩
  have hbot : ∀ P : E → Prop, (∀ᶠ t in atBot, P ((reverse Y).lift t)) ↔
      ∀ᶠ t in atTop, P (Y.lift t) := fun P =>
    ⟨fun h => (tendsto_neg_atTop_atBot.eventually h).mono fun t ht => by
      simpa [reverse] using ht, fun h => tendsto_neg_atBot_atTop.eventually h⟩
  rw [relativeTwist, relativeTwist, neg_sub]
  congr 3 <;> ext k
  · exact (and_congr (hbot fun z => (T ^ k) z ∉ forwardSide T α)
      (htop fun z => (T ^ k) z ∈ forwardSide T α)).trans and_comm
  · exact (and_congr (hbot fun z => (T ^ k) z ∈ forwardSide T α)
      (htop fun z => (T ^ k) z ∉ forwardSide T α)).trans and_comm

/-! ### Classes of curves -/

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
  (hps : Surjective p) {c x y : M.Curve}

/-- **The twist of classes of curves is a relative twisting number.**  Let the classes `x` and `y`
meet the class `c`.  Then there are lifts of simple closed curves of these classes, with the lifts
of `x` and `y` crossing that of `c`, whose official relative twisting number is the twist of `y`
against `x` along `c`. -/
theorem exists_twist_eq_relativeTwist (hcx : M.inter c x ≠ 0) (hcy : M.inter c y ≠ 0) :
    ∃ L X Y : Line p, M.Carries L.curve c.1 ∧ M.Carries X.curve x.1 ∧ M.Carries Y.curve y.1 ∧
      Crosses L.range X.elt ∧ Crosses L.range Y.elt ∧
      twist p hp hps c x y = relativeTwist (L.elt : E ≃ₜ E) X.lift Y.lift := by
  obtain ⟨X₀, Y₀, g₀, hr₀⟩ := exists_isReading hp hps hcx hcy
  obtain ⟨X, Y, g, ⟨hX, hY, hXc, hYc, hg, -⟩, he⟩ := Classical.epsilon_spec
    (p := fun d => ∃ X Y g, IsReading hp hps c x y X Y g ∧
      d = lineTwist (frame p hp hps c).1.elt X.range g) ⟨_, X₀, Y₀, g₀, hr₀, rfl⟩
  obtain ⟨hL, -⟩ := frame_spec hp hps hcx
  rw [twist, he]
  set L := (frame p hp hps c).1
  obtain ⟨ι, e, r, W, hd, -, hW⟩ := exists_lines_in_family hp hps ![L, X, Y] (fun i => by
    fin_cases i
    exacts [hL.not_null, hX.not_null, hY.not_null])
  obtain ⟨hLe, hLh, hLd, hLs⟩ := hW 0
  obtain ⟨hXe, hXh, hXd, hXs⟩ := hW 1
  obtain ⟨hYe, hYh, hYd, hYs⟩ := hW 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  obtain ⟨-, hLX, hmX⟩ := hd.across hp hps hLe hXe (.inl rfl) (hXc.congr hLs hXd)
  obtain ⟨-, hLY, hmY⟩ := hd.across hp hps hLe hYe (.inl rfl) (hYc.congr hLs hYd)
  have hXY : IsGeneral (W 1) (W 2) := by
    by_cases hr : r 1 = r 2
    · exact .inl (hXe.trans (hr ▸ hYe.symm))
    · exact .inr ⟨hd.inPosition hXe hYe hr, hXe ▸ hYe ▸ hd.distinct _ _ hr⟩
  -- the line over the class `c`, run in the right direction
  obtain ⟨L', hL', hL'e, hL'r, hL'X, hL'Y⟩ : ∃ L' : Line p, M.Carries L'.curve c.1 ∧
      L'.elt = L.elt ∧ L'.range = (W 0).range ∧ InPosition L' (W 1) ∧ InPosition L' (W 2) := by
    rcases hLd with h | h
    · exact ⟨W 0, hL.of_isHomotopicTo hLh, h, rfl, hLX, hLY⟩
    · exact ⟨reverse (W 0), (hL.of_isHomotopicTo hLh).of_isHomotopicTo (isHomotopicTo_reverse _),
        inv_eq_iff_eq_inv.2 h, range_reverse _, inPosition_reverse hLX, inPosition_reverse hLY⟩
  have key := relativeTwist_eq_lineTwist hp hps hL'X hL'Y hXY (hL'r ▸ hmX) (hL'r ▸ hmY)
  rw [hL'e, lineTwist_congr hXs] at key
  have hcX : Crosses L'.range (W 1).elt := hL'r ▸ hXc.congr hLs hXd
  have hcY : Crosses L'.range (W 2).elt := hL'r ▸ hYc.congr hLs hYd
  have hYW := hY.of_isHomotopicTo hYh
  rcases dir_congr hYd hg with h | h
  · exact ⟨L', W 1, W 2, hL', hX.of_isHomotopicTo hXh, hYW, hcX, hcY, by rw [hL'e, key, h]⟩
  · refine ⟨L', W 1, reverse (W 2), hL', hX.of_isHomotopicTo hXh,
      hYW.of_isHomotopicTo (isHomotopicTo_reverse _), hcX, hcY.inv, ?_⟩
    rw [relativeTwist_reverse, hL'e, key, h, lineTwist_inv]

/-- **The twist does not depend on the lifts**, up to a constant: for lifts of simple closed curves
of the classes in minimal position, with those of `x` and `y` crossing that of `c`, the absolute
value of the official relative twisting number differs from that of the twist by at most `9`. -/
theorem natAbs_relativeTwist_bounds (hcx : M.inter c x ≠ 0) (hL : M.Carries L.curve c.1)
    (hX : M.Carries X.curve x.1) (hY : M.Carries Y.curve y.1) (hLX : InPosition L X)
    (hLY : InPosition L Y) (hXY : IsGeneral X Y) (hXL : (L.range ∩ X.range).Nonempty)
    (hYL : (L.range ∩ Y.range).Nonempty) :
    (relativeTwist (L.elt : E ≃ₜ E) X.lift Y.lift).natAbs ≤ (twist p hp hps c x y).natAbs + 9 ∧
      (twist p hp hps c x y).natAbs ≤
        (relativeTwist (L.elt : E ≃ₜ E) X.lift Y.lift).natAbs + 9 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  rw [relativeTwist_eq_lineTwist hp hps hLX hLY hXY hXL hYL]
  exact natAbs_lineTwist_bounds hp hps hcx hL hX hY ((hLX.crosses_iff o hp hps).2 hXL)
    ((hLY.crosses_iff o hp hps).2 hYL) (.inl rfl)

end Published2.Links.AnnularTwist
