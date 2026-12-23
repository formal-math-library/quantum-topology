/-
Two exchanges one after the other.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Homotopy

/-!
# Two exchanges in succession

After an exchange the second parallel of the pair is on the left; the exchange back is an exchange
of the pair in the other order.  Two paths of states, each still near its ends, follow each other
in one movement of parallels.  Movements made of two pairs of paths with equal ends sweep out
isotopic cobordisms.

## Main definitions

* `Lasagna.CableBraid.Exchange.back`: the exchange back, of a given sign.
* `Lasagna.CableBraid.pathJoin`: one path after another.

## Main results

* `Lasagna.CableBraid.Exchange.offset_back`: the two exchanges fit.
* `Lasagna.CableBraid.contDiff_pathJoin`: joined paths are smooth.
* `Lasagna.CableBraid.Exchange.isotopicB_of_pathJoin`: the isotopy.
-/

open scoped Manifold ContDiff
open Diagram Set Knot

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ} {W : Winding m} {n n₀ n₁ : ℕ} {η σ γ : ℝ}

/-- The first path up to the time `1/2`, then the second. -/
def pathJoin {β : Type*} (f g : ℝ → β) (t : ℝ) : β := if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

theorem pathJoin_of_le {β : Type*} {f g : ℝ → β} {t : ℝ} (h : t ≤ 1 / 2) :
    pathJoin f g t = f (2 * t) := if_pos h

theorem pathJoin_of_lt {β : Type*} {f g : ℝ → β} {t : ℝ} (h : 1 / 2 < t) :
    pathJoin f g t = g (2 * t - 1) := if_neg (not_le.2 h)

/-- Two smooth families of paths that rest near the junction join to a smooth family. -/
theorem contDiff_pathJoin {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : A → ℝ → F}
    (hf : ContDiff ℝ ∞ fun p : A × ℝ => f p.1 p.2) (hg : ContDiff ℝ ∞ fun p : A × ℝ => g p.1 p.2)
    {ε : ℝ} (hε : 0 < ε) (hjoin : ∀ a, ∀ s, 1 - ε < s → ∀ t, t < ε → f a s = g a t) :
    ContDiff ℝ ∞ fun p : A × ℝ => pathJoin (f p.1) (g p.1) p.2 := by
  have hf' : ContDiff ℝ ∞ fun p : A × ℝ => f p.1 (2 * p.2) :=
    hf.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hg' : ContDiff ℝ ∞ fun p : A × ℝ => g p.1 (2 * p.2 - 1) :=
    hg.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 < 1 / 2 + ε / 4
  · refine hf'.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Iio.mem_nhds
      (show p.2 < 1 / 2 + ε / 2 by linarith))] with q (hq : q.2 < _)
    by_cases hh : q.2 ≤ 1 / 2
    · exact pathJoin_of_le hh
    · rw [pathJoin_of_lt (not_le.1 hh)]
      exact (hjoin q.1 _ (by linarith) _ (by linarith)).symm
  · refine hg'.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioi.mem_nhds
      (show (1 : ℝ) / 2 < p.2 by linarith))] with q hq
    exact pathJoin_of_lt hq

namespace Exchange

/-- The exchange back, of the sign `l`: the pair in the other order, each in the other's place. -/
def back (X : Exchange W n) (l : ℤˣ) : Exchange W n where
  comp := X.comp
  dir := X.dir
  level a := X.level (Equiv.swap X.fst X.snd a)
  fst := X.snd
  snd := X.fst
  centre := X.centre
  half := X.half
  lift := l
  fst_ne_snd := X.fst_ne_snd.symm
  comp_snd := X.comp_snd.symm
  half_pos := X.half_pos
  level_fst := by rw [Equiv.swap_apply_right, X.level_fst]
  level_snd := by rw [Equiv.swap_apply_left, X.level_snd]
  level_injective a b hc h := by
    have hcs : ∀ x, X.comp (Equiv.swap X.fst X.snd x) = X.comp x := fun x => by
      rcases eq_or_ne x X.fst with rfl | h1
      · rw [Equiv.swap_apply_left, X.comp_snd]
      rcases eq_or_ne x X.snd with rfl | h2
      · rw [Equiv.swap_apply_right, X.comp_snd]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact (Equiv.swap X.fst X.snd).injective
      (X.level_injective _ _ (by rw [hcs, hcs, hc]) h)
  outside a hc h1 h2 := by
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
    exact X.outside a (hc.trans X.comp_snd) h2 h1
  radius_pos a τ := by
    rcases eq_or_ne a X.fst with rfl | h1
    · rw [Equiv.swap_apply_left, ← X.comp_snd]
      exact X.radius_pos X.snd τ
    rcases eq_or_ne a X.snd with rfl | h2
    · rw [Equiv.swap_apply_right, X.comp_snd]
      exact X.radius_pos X.fst τ
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact X.radius_pos a τ

/-- At the levels the offsets are real. -/
theorem State.offset_of_turn_eq_neg_one {X : Exchange W n} (Y : X.State)
    (hw : ∀ τ, Y.width τ = X.half) (ht : ∀ τ, Y.turn τ = -1) (a : Fin n) (τ : ℝ) :
    Y.offset a τ = (X.level a : ℂ) := by
  have hp : X.turnPoint (-1) = ((-1 : ℝ) : ℂ) := Complex.ext (by simp [turnPoint]) (by simp [turnPoint])
  rcases eq_or_ne a X.fst with rfl | h1
  · rw [Y.offset_fst, hw, ht, hp, X.level_fst]
    simp [sub_eq_add_neg]
  rcases eq_or_ne a X.snd with rfl | h2
  · rw [Y.offset_snd, hw, ht, hp, X.level_snd]
    simp
  exact Y.offset_of_ne h1 h2 τ

/-- After the exchange the offsets are those of the exchanged levels. -/
theorem State.offset_of_turn_eq_one {X : Exchange W n} (Y : X.State)
    (hw : ∀ τ, Y.width τ = X.half) (ht : ∀ τ, Y.turn τ = 1) (a : Fin n) (τ : ℝ) :
    Y.offset a τ = (X.level (Equiv.swap X.fst X.snd a) : ℂ) := by
  have hp : X.turnPoint 1 = ((1 : ℝ) : ℂ) := Complex.ext (by simp [turnPoint]) (by simp [turnPoint])
  rcases eq_or_ne a X.fst with rfl | h1
  · rw [Y.offset_fst, hw, ht, hp, Equiv.swap_apply_left, X.level_snd]
    simp
  rcases eq_or_ne a X.snd with rfl | h2
  · rw [Y.offset_snd, hw, ht, hp, Equiv.swap_apply_right, X.level_fst]
    simp [sub_eq_add_neg]
  rw [Y.offset_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **The exchange back starts where the exchange ends.** -/
theorem offset_back {X : Exchange W n} {l : ℤˣ} {Y : X.State} {Y' : (X.back l).State}
    (hw : ∀ τ, Y.width τ = X.half) (ht : ∀ τ, Y.turn τ = 1) (hw' : ∀ τ, Y'.width τ = X.half)
    (ht' : ∀ τ, Y'.turn τ = -1) : Y.offset = Y'.offset := by
  funext a τ
  rw [Y.offset_of_turn_eq_one hw ht, Y'.offset_of_turn_eq_neg_one hw' ht']
  rfl

/-- **Two paths in succession**: replacing each by a path of states with the same ends gives an
isotopic cobordism. -/
theorem isotopicB_of_pathJoin (hW : W.IsWindows η σ γ) {X X' : Exchange W n}
    (hcomp : X'.comp = X.comp) (hdir : X'.dir = X.dir)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2)
    (hX' : ∀ a, |X'.level a| < γ / 2 ∧ |X'.level a| < σ / 2)
    (Y Z : ℝ → X.State) (Y' Z' : ℝ → X'.State)
    (hw : ∀ V ∈ ({Y, Z} : Set (ℝ → X.State)),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => (V p.1).width p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (V p.1).turn p.2)
    (hw' : ∀ V ∈ ({Y', Z'} : Set (ℝ → X'.State)),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => (V p.1).width p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (V p.1).turn p.2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h0 : ∀ t < ε, Y t = Y 0 ∧ Z t = Y 0 ∧ Y' t = Y' 0 ∧ Z' t = Y' 0)
    (h1 : ∀ t > 1 - ε, Y t = Y 1 ∧ Z t = Y 1 ∧ Y' t = Y' 1 ∧ Z' t = Y' 1)
    (hjoin : (Y 1).offset = (Y' 0).offset)
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁)
    (hL₀ : ∀ a θ, mirrorMap ((Y 0).parallels.winding.curve a θ) = L₀ (e₀ a) θ)
    (hL₁ : ∀ a θ, mirrorMap ((Y' 1).parallels.winding.curve a θ) = L₁ (e₁ a) θ)
    (S S' : LinkCobordism L₀ L₁)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ a θ, mirrorMap ((pathJoin (fun u => (Y u).parallels)
      (fun u => (Y' u).parallels) t).winding.curve a θ) = x)
    (hS' : ∀ x t, (x, t) ∈ S'.carrier ↔ ∃ a θ, mirrorMap ((pathJoin (fun u => (Z u).parallels)
      (fun u => (Z' u).parallels) t).winding.curve a θ) = x) :
    S.IsotopicB S' := by
  obtain ⟨hmw, hmt⟩ := State.contDiff_mix (hw Y (.inl rfl)).1 (hw Y (.inl rfl)).2
    (hw Z (.inr rfl)).1 (hw Z (.inr rfl)).2
  obtain ⟨hmw', hmt'⟩ := State.contDiff_mix (hw' Y' (.inl rfl)).1 (hw' Y' (.inl rfl)).2
    (hw' Z' (.inr rfl)).1 (hw' Z' (.inr rfl)).2
  let F : ℝ → ℝ → X.State := fun r u => State.mix r (Y u) (Z u)
  let G : ℝ → ℝ → X'.State := fun r u => State.mix r (Y' u) (Z' u)
  let P : ℝ × ℝ → Parallels W n := fun p =>
    pathJoin (fun u => (F p.1 u).parallels) (fun u => (G p.1 u).parallels) p.2
  have hlo : ∀ r t, t < ε → (F r t).offset = (Y 0).offset ∧ (G r t).offset = (Y' 0).offset := by
    intro r t ht
    obtain ⟨a, b, c, d⟩ := h0 t ht
    simp only [F, G, a, b, c, d]
    exact ⟨State.offset_mix_self r rfl rfl, State.offset_mix_self r rfl rfl⟩
  have hhi : ∀ r t, 1 - ε < t → (F r t).offset = (Y 1).offset ∧ (G r t).offset = (Y' 1).offset := by
    intro r t ht
    obtain ⟨a, b, c, d⟩ := h1 t ht
    simp only [F, G, a, b, c, d]
    exact ⟨State.offset_mix_self r rfl rfl, State.offset_mix_self r rfl rfl⟩
  have hoff : ∀ p a τ, (P p).offset a τ =
      pathJoin (fun u => (F p.1 u).offset a τ) (fun u => (G p.1 u).offset a τ) p.2 := by
    intro p a τ
    simp only [P, pathJoin]
    split_ifs <;> rfl
  have hd : ∀ p, (P p).comp = X.comp ∧ (P p).dir = X.dir := fun p => by
    simp only [P, pathJoin]
    split_ifs
    exacts [⟨rfl, rfl⟩, ⟨hcomp, hdir⟩]
  have hsmooth : ∀ a, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (P p.1).offset a p.2 := by
    intro a
    have hF : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (F q.1.1 q.2).offset a q.1.2 :=
      (State.contDiff_offset_family (fun z : ℝ × ℝ => F z.1 z.2) hmw hmt a).comp
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_fst))
    have hG : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (G q.1.1 q.2).offset a q.1.2 :=
      (State.contDiff_offset_family (fun z : ℝ × ℝ => G z.1 z.2) hmw' hmt' a).comp
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_fst))
    have h := (contDiff_pathJoin (f := fun z : ℝ × ℝ => fun u => (F z.1 u).offset a z.2)
      (g := fun z : ℝ × ℝ => fun u => (G z.1 u).offset a z.2) hF hG hε fun z s hs t ht => by
        rw [(hhi _ s hs).1, (hlo _ t ht).2, hjoin]).comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst) :
        ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.2), p.1.2))
    simp only [hoff]
    exact h
  have hlt : ∀ r t, t < ε / 2 → (P (r, t)).offset = (Y 0).offset := fun r t ht => by
    funext a τ
    rw [hoff, pathJoin_of_le (show t ≤ 1 / 2 from ht.le.trans
        (div_le_div_of_nonneg_right hε' zero_le_two)), (hlo r (2 * t) (by linarith)).1]
  have hgt : ∀ r t, 1 - ε / 2 < t → (P (r, t)).offset = (Y' 1).offset := fun r t ht => by
    funext a τ
    rw [hoff, pathJoin_of_lt (show 1 / 2 < t by linarith), (hhi r (2 * t - 1) (by linarith)).2]
  have hcurve : ∀ r t (Q : Parallels W n), Q.comp = X.comp → Q.dir = X.dir →
      (P (r, t)).offset = Q.offset → (P (r, t)).winding.curve = Q.winding.curve :=
    fun r t Q hc hd' h => Parallels.curve_congr ((hd _).1.trans hc.symm) ((hd _).2.trans hd'.symm) h
  have hε2 : 0 < ε / 2 := div_pos hε zero_lt_two
  refine Parallels.isotopicB_of_homotopy hW P (fun p => (hd p).1) (fun p => (hd p).2) hsmooth
    ?_ ?_ hε2 (fun r t ht => (hlt r t ht).trans (hlt 0 0 hε2).symm)
    (fun r t ht => (hgt r t ht).trans (hgt 0 1 (sub_lt_self _ (div_pos hε zero_lt_two))).symm) e₀ e₁
        ?_ ?_ S S' ?_ ?_
  · intro p
    simp only [P, pathJoin]
    split_ifs
    exacts [State.isClose _ hX, State.isClose _ hX']
  · intro p a b τ hc hne
    rw [hoff, hoff]
    simp only [pathJoin]
    split_ifs
    exacts [State.offset_ne _ hc hne, State.offset_ne _ (by rw [hcomp]; exact hc) hne]
  · intro a θ
    rw [hcurve 0 0 (Y 0).parallels rfl rfl (hlt 0 0 hε2), hL₀]
  · intro a θ
    rw [hcurve 0 1 (Y' 1).parallels hcomp hdir (hgt 0 1 (sub_lt_self _ (div_pos hε zero_lt_two))),
        hL₁]
  · intro x t
    have h : (P (0, t)).winding.curve = (pathJoin (fun u => (Y u).parallels)
        (fun u => (Y' u).parallels) t).winding.curve := by
      simp only [P, pathJoin]
      split_ifs
      exacts [Parallels.curve_congr rfl rfl (State.offset_mix_zero _ _),
        Parallels.curve_congr rfl rfl (State.offset_mix_zero _ _)]
    rw [h, hS]
  · intro x t
    have h : (P (1, t)).winding.curve = (pathJoin (fun u => (Z u).parallels)
        (fun u => (Z' u).parallels) t).winding.curve := by
      simp only [P, pathJoin]
      split_ifs
      exacts [Parallels.curve_congr rfl rfl (State.offset_mix_one _ _),
        Parallels.curve_congr rfl rfl (State.offset_mix_one _ _)]
    rw [h, hS']

end Exchange

end Lasagna.CableBraid

end
