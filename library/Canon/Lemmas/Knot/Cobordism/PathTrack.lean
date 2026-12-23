/-
The surfaces swept out by isotopies of links, up to isotopy of link cobordisms.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.MovingCurveExtension

/-!
# Tracks of isotopies

An isotopy from a link `L₀` of `ℝ³` to a link `L₁`, that is a smooth path of links that stands
still near its two ends, sweeps out a link cobordism, its track.  The track of two isotopies one
after the other is the stack of their tracks, the track of an isotopy run backwards is the track
turned upside down, and isotopies that are homotopic relative to the ends have isotopic tracks.
So tracks send the isotopy classes of isotopies to classes of link cobordisms, compatibly with
the composition, and a track is invertible.

## Main definitions

* `Knot.IsIsotopyPath L₀ L₁ Φ`: the path of links `Φ` is an isotopy from `L₀` to `L₁`.
* `Knot.IsotopyPath.comp`, `Knot.IsotopyPath.back`: one path after the other, and a path run
  backwards.
* `Knot.LinkCobordism.track`: the cobordism swept out by an isotopy.

## Main results

* `Knot.LinkCobordism.isotopic_track_of_homotopic`: homotopic isotopies have isotopic tracks.
* `Knot.LinkCobordism.stack_track`: tracks are compatible with the composition.
* `Knot.LinkCobordism.isotopic_cylinder_track_stack_back`: a track followed by the track of the
  backwards path is isotopic to the product cobordism.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {n : ℕ} {L₀ L₁ L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The family `Φ t` of links is an isotopy from `L₀` to `L₁` parametrized by the time: it is
smooth in the time and the parameter of the circles together, it is `L₀` before some positive
time and `L₁` after some time less than `1`. -/
def IsIsotopyPath (L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧
    ∃ ε > 0, (∀ t < ε, Φ t = L₀) ∧ ∀ t > 1 - ε, Φ t = L₁

namespace IsotopyPath

/-- The path `Φ` at double speed followed by the path `Ψ` at double speed. -/
def comp (Φ Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  if t ≤ 1 / 2 then Φ (2 * t) else Ψ (2 * t - 1)

/-- The path `Φ` run backwards. -/
def back (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Φ (1 - t)

/-- A path run backwards twice is the path. -/
theorem back_back (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    back (back Φ) = Φ :=
  funext fun t => congrArg Φ (sub_sub_cancel 1 t)

end IsotopyPath

open IsotopyPath

/-- A link that does not move is an isotopy from itself to itself. -/
theorem isIsotopyPath_const (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsIsotopyPath L L fun _ => L :=
  ⟨fun i => (L.contDiff i).comp contDiff_snd, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An isotopy run backwards is an isotopy from its end to its beginning. -/
theorem IsIsotopyPath.back
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) : IsIsotopyPath L₁ L₀ (IsotopyPath.back Φ) := by
  obtain ⟨hs, ε, hε, h0, h1⟩ := h
  exact ⟨fun i => (hs i).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd), ε, hε,
    fun t ht => h1 _ (by linarith), fun t ht => h0 _ (by linarith)⟩

/-- Two isotopies one after the other are an isotopy. -/
theorem IsIsotopyPath.comp
    {Φ Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) (h' : IsIsotopyPath L₁ L₂ Ψ) :
    IsIsotopyPath L₀ L₂ (IsotopyPath.comp Φ Ψ) := by
  obtain ⟨hΦ, ε, hε, hΦ0, hΦ1⟩ := h
  obtain ⟨hΨ, ε', hε', hΨ0, hΨ1⟩ := h'
  refine ⟨fun i => ?_, min (min (ε / 2) (ε' / 2)) (1 / 2), by positivity, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    rcases lt_trichotomy p.1 (1 / 2) with hp | hp | hp
    · refine ContDiffAt.congr_of_eventuallyEq
        ((hΦ i).comp (((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).prodMk
          contDiff_snd)).contDiffAt ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hp] with q hq
      show IsotopyPath.comp Φ Ψ q.1 i q.2 = Φ (2 * q.1) i q.2
      rw [IsotopyPath.comp, if_pos hq.le]
    · have hnhds : ∀ᶠ q : ℝ × ℝ in 𝓝 p, IsotopyPath.comp Φ Ψ q.1 i q.2 = L₁ i q.2 := by
        have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 1 - ε < 2 * q.1 :=
          (continuousAt_const.eventually_lt (by fun_prop) (by rw [hp]; linarith))
        have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 2 * q.1 - 1 < ε' :=
          ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 2 * q.1 - 1) p).eventually_lt
            continuousAt_const (by rw [hp]; linarith))
        filter_upwards [h1, h2] with q hq hq'
        rw [IsotopyPath.comp]
        split_ifs
        · rw [hΦ1 _ hq]
        · rw [hΨ0 _ hq']
      exact ContDiffAt.congr_of_eventuallyEq
        ((L₁.contDiff i).comp contDiff_snd).contDiffAt hnhds
    · refine ContDiffAt.congr_of_eventuallyEq
        ((hΨ i).comp ((((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).sub
          (contDiff_const (c := (1 : ℝ)))).prodMk
          contDiff_snd)).contDiffAt ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hp] with q hq
      show IsotopyPath.comp Φ Ψ q.1 i q.2 = Ψ (2 * q.1 - 1) i q.2
      rw [IsotopyPath.comp, if_neg (not_le.2 hq)]
  · have := min_le_left (min (ε / 2) (ε' / 2)) (1 / 2)
    have := min_le_left (ε / 2) (ε' / 2)
    have := min_le_right (min (ε / 2) (ε' / 2)) (1 / 2)
    rw [IsotopyPath.comp, if_pos (by linarith), hΦ0 _ (by linarith)]
  · have := min_le_left (min (ε / 2) (ε' / 2)) (1 / 2)
    have := min_le_right (ε / 2) (ε' / 2)
    have := min_le_right (min (ε / 2) (ε' / 2)) (1 / 2)
    rw [IsotopyPath.comp, if_neg (by linarith), hΨ1 _ (by linarith)]

/-- Two links joined by a smooth isotopy are joined by an isotopy that stands still near its two
ends. -/
theorem Link.IsotopicB.exists_isIsotopyPath (h : L₀.IsotopicB L₁) :
    ∃ Φ, IsIsotopyPath L₀ L₁ Φ := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨fun t => F (Real.smoothTransition (3 * t - 1)), fun i => ?_, 1 / 3, by norm_num,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact (Link.contMDiff_prod_iff_contDiff.1 (hF i)).comp
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).prodMk contDiff_snd)
  · show F (Real.smoothTransition (3 * t - 1)) = L₀
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), h0]
  · show F (Real.smoothTransition (3 * t - 1)) = L₁
    rw [Real.smoothTransition.one_of_one_le (by linarith), h1]

/-- A smooth change of the time that does not disturb an isotopy standing still before `ε` and
after `1 - ε`: it is `0` up to the time `0`, `1` from the time `1` on, and it moves no time out
of the range where the isotopy stands still. -/
theorem exists_timeStop {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ ε / 3, θ t = 0) ∧ (∀ t, 1 - ε / 3 ≤ t → θ t = 1) ∧
      ∀ {α : Type} (f : ℝ → α) (a b : α), (∀ t < ε, f t = a) → (∀ t > 1 - ε, f t = b) →
        ∀ t, f (θ t) = f t := by
  set A : ℝ → ℝ := fun t => Real.smoothTransition (t / (2 * ε / 3) - 1 / 2) with hA
  set B : ℝ → ℝ := fun t => Real.smoothTransition ((t - (1 - ε)) / (2 * ε / 3)) with hB
  have hAle : ∀ t, 0 ≤ A t ∧ A t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hBle : ∀ t, 0 ≤ B t ∧ B t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hA0 : ∀ t ≤ ε / 3, A t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_iff₀ (by positivity)]
    linarith)
  have hA1 : ∀ t, ε ≤ t → A t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith)
  have hB0 : ∀ t ≤ 1 - ε, B t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hB1 : ∀ t, 1 - ε / 3 ≤ t → B t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]
    linarith)
  refine ⟨fun t => A t * t * (1 - B t) + B t, ?_, fun t ht => ?_, fun t ht => ?_,
    fun f a b ha hb t => ?_⟩
  · exact (((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))).add
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · simp [hA0 t ht, hB0 t (by linarith)]
  · simp [hB1 t ht]
  · show f (A t * t * (1 - B t) + B t) = f t
    obtain ⟨a0, a1⟩ := hAle t
    obtain ⟨b0, b1⟩ := hBle t
    rcases lt_or_ge t ε with h | h
    · rw [hB0 t (by linarith), sub_zero, mul_one, add_zero, ha t h]
      refine ha _ ?_
      rcases le_total t 0 with h0 | h0
      · rw [hA0 t (by linarith), zero_mul]
        exact hε
      · calc A t * t ≤ 1 * t := by gcongr
          _ = t := one_mul t
          _ < ε := h
    · rw [hA1 t h, one_mul]
      rcases le_or_gt t (1 - ε) with h' | h'
      · rw [hB0 t h', sub_zero, mul_one, add_zero]
      · rw [hb t h']
        refine hb _ ?_
        have key : min t 1 ≤ t * (1 - B t) + B t := by
          rcases le_total t 1 with h1 | h1
          · rw [min_eq_left h1]
            nlinarith
          · rw [min_eq_right h1]
            nlinarith
        have : 1 - ε < min t 1 := lt_min h' (by linarith)
        linarith

namespace LinkCobordism

/-- The track of an isotopy: the link cobordism whose level at every time `t` is the link `Φ t`,
oriented so that the pair (velocity of `Φ t`, upward vector) is positive. -/
def track (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : IsIsotopyPath L₀ L₁ Φ) : LinkCobordism L₀ L₁ where
  carrier := {p | p.1 ∈ (Φ p.2).carrier}
  coframe p := collarCoframe ((Φ p.2).velocityAt p.1)
  exists_chart' := by
    intro p hp
    obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
    exact ⟨_, _, isPositiveChart_traceMap Φ h.1 i s₀, (s₀, p.2),
      ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, Prod.ext hs₀ rfl⟩
  isCompact' := by
    obtain ⟨ε, hε, h0, h1⟩ := h.2
    exact (ofFamily Φ h.1 hε (fun t ht => by rw [h0 t ht, h0 0 hε])
      (fun t ht => by rw [h1 t ht, h1 1 (by linarith)])).isCompact'
  bottom' := by
    obtain ⟨ε, hε, h0, -⟩ := h.2
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (Φ t).carrier ↔ x ∈ L₀.carrier
      rw [h0 t ht]
    · show collarCoframe ((Φ t).velocityAt (L₀ i s)) = collarCoframe (deriv (L₀ i) s)
      rw [h0 t ht, Link.velocityAt_apply]
  top' := by
    obtain ⟨ε, hε, -, h1⟩ := h.2
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (Φ t).carrier ↔ x ∈ L₁.carrier
      rw [h1 t ht]
    · show collarCoframe ((Φ t).velocityAt (L₁ i s)) = collarCoframe (deriv (L₁ i) s)
      rw [h1 t ht, Link.velocityAt_apply]

/-- The track of a link that does not move is its product cobordism. -/
theorem track_const (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : IsIsotopyPath L L fun _ => L) : track (fun _ => L) h = cylinder L :=
  ext_carrier_coframe rfl rfl

/-- The track of a path run backwards is the track of the path seen backwards in time. -/
theorem track_back {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) : track (back Φ) h.back = (track Φ h).reverse := by
  refine ext_carrier_coframe rfl ?_
  funext p
  exact (rescaleCoframe_collarCoframe (by norm_num) _).symm

/-- The stack of the tracks of two isotopies is the track of one followed by the other. -/
theorem stack_track {Φ Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) (h' : IsIsotopyPath L₁ L₂ Ψ) :
    (track Φ h).stack (track Ψ h') = track (IsotopyPath.comp Φ Ψ) (h.comp h') := by
  refine ext_carrier_coframe ?_ ?_
  · ext ⟨x, t⟩
    show (t ≤ 1 / 2 ∧ x ∈ (Φ (2 * t)).carrier ∨ 1 / 2 ≤ t ∧ x ∈ (Ψ (2 * t - 1)).carrier) ↔
      x ∈ (IsotopyPath.comp Φ Ψ t).carrier
    unfold IsotopyPath.comp
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [if_pos ht.le]
      simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
    · obtain ⟨-, ε, hε, -, hΦ1⟩ := h
      obtain ⟨-, ε', hε', hΨ0, -⟩ := h'
      have e1 : Φ (2 * t) = L₁ := hΦ1 _ (by rw [ht]; linarith)
      have e2 : Ψ (2 * t - 1) = L₁ := hΨ0 _ (by rw [ht]; linarith)
      rw [if_pos ht.le]
      simp only [ht.le, ht.ge, true_and, e1, e2, or_self]
    · rw [if_neg (not_le.2 ht)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]
  · funext p
    show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (collarCoframe ((Φ (2 * p.2)).velocityAt p.1))
        else rescaleCoframe 2 (collarCoframe ((Ψ (2 * p.2 - 1)).velocityAt p.1))) =
      collarCoframe ((IsotopyPath.comp Φ Ψ p.2).velocityAt p.1)
    rw [rescaleCoframe_collarCoframe (by norm_num), rescaleCoframe_collarCoframe (by norm_num),
      IsotopyPath.comp]
    split_ifs <;> rfl

/-- **Homotopic isotopies have isotopic tracks.**  If a family `H r` of paths of links, smooth in
all its parameters, does not depend on `r` at the times before `ε > 0` and after `1 - ε`, then
the tracks of any two of its members that are isotopies from `L₀` to `L₁` are isotopic relative
to the boundary. -/
theorem isotopic_track_of_homotopic
    {H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2)
    {ε : ℝ} (hε : 0 < ε) (hend : ∀ r r' t, t < ε ∨ 1 - ε < t → H r t = H r' t) (a b : ℝ)
    (ha : IsIsotopyPath L₀ L₁ (H a)) (hb : IsIsotopyPath L₀ L₁ (H b)) :
    (track (H a) ha).IsotopicB (track (H b) hb) := by
  obtain ⟨ψ, hψ, hψ0, hψt, hψfix, hψ1⟩ := exists_diffeomorph_family_timePreserving
    (F := fun r t i s => H r t i s) hH (fun r t i => (H r t).periodic i)
    (fun r t i s => (H r t).deriv_ne_zero i s) (fun r t _ _ _ _ h => (H r t).injective h) hε
    (fun r r' t ht => by rw [hend r r' t ht]) a b
  have him : ψ 1 '' (track (H a) ha).carrier = (track (H b) hb).carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hy, hyx⟩
      have hy' : y ∈ (H a u).carrier := hy
      obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hy'
      rw [hψ1 u i s, Prod.mk.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      exact Set.mem_iUnion.2 ⟨i, s, rfl⟩
    · intro hx
      obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hx
      refine ⟨(H a t i s, t), Set.mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
      rw [hψ1]
      exact Prod.ext hs rfl
  refine ⟨ψ, hψ, hψ0, hψfix, him, fun V φ hφ => ?_⟩
  have hψc : ContDiff ℝ ∞ (ψ 1) := (ψ 1).contMDiff.contDiff
  have key := hφ.comp_homeomorph (ψ 1).toHomeomorph hψc (c' := (track (H b) hb).coframe)
    fun q hq => by
      obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 (hφ.mapsTo hq)
      set ξ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
        fun w => (H a w.2 i w.1, w.2) with hξdef
      have hξ := isPositiveChart_traceMap (H a) ha.1 i s
      have hξ' := isPositiveChart_traceMap (H b) hb.1 i s
      have hr : (s, (φ q).2) ∈ Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ (Set.univ : Set ℝ) :=
        ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩
      have hqr : φ q = ξ (s, (φ q).2) := Prod.ext hs.symm rfl
      obtain ⟨A, B, C, D, hdet, e10, e01⟩ := hφ.exists_fderiv_eq hξ hq hr hqr
      have hcomp : (fun w : ℝ × ℝ => ψ 1 (ξ w)) =
          fun w => (H b w.2 i w.1, w.2) := funext fun w => hψ1 w.2 i w.1
      have hξd : DifferentiableAt ℝ ξ (s, (φ q).2) := hξ.differentiableAt hr
      have hD : (fderiv ℝ (ψ 1) (φ q)).comp (fderiv ℝ ξ (s, (φ q).2)) =
          fderiv ℝ (fun w : ℝ × ℝ => (H b w.2 i w.1, w.2)) (s, (φ q).2) := by
        rw [← hcomp]
        have hd : DifferentiableAt ℝ (ψ 1) (ξ (s, (φ q).2)) :=
          (hψc.differentiable (by simp)).differentiableAt
        rw [fderiv_fun_comp _ hd hξd, ← hqr]
      have hpt : ψ 1 (φ q) = (H b (φ q).2 i s, (φ q).2) := by
        conv_lhs => rw [hqr]
        exact hψ1 _ i s
      have hpos := hξ'.wedge_pos hr
      rw [← hD] at hpos
      show 0 < wedge ((track (H b) hb).coframe (ψ 1 (φ q)))
        (fderiv ℝ (ψ 1) (φ q) (fderiv ℝ φ q (1, 0)))
        (fderiv ℝ (ψ 1) (φ q) (fderiv ℝ φ q (0, 1)))
      rw [hpt, e10, e01]
      change 0 < wedge ((track (H b) hb).coframe (H b (φ q).2 i s, (φ q).2))
        (fderiv ℝ (ψ 1) (φ q) (fderiv ℝ ξ (s, (φ q).2) (1, 0)))
        (fderiv ℝ (ψ 1) (φ q) (fderiv ℝ ξ (s, (φ q).2) (0, 1))) at hpos
      simp only [wedge, map_add, map_smul, smul_eq_mul] at hpos ⊢
      refine lt_of_lt_of_eq (mul_pos hdet hpos) ?_
      ring
  have hset : (ψ 1).toHomeomorph '' (track (H a) ha).carrier = (track (H b) hb).carrier := him
  rw [hset] at key
  exact key

/-- The track of an isotopy followed by the track of the backwards path is isotopic to the
product cobordism: the path there and back shrinks to the path that stands still. -/
theorem isotopic_cylinder_track_stack_back
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) :
    (cylinder L₀).IsotopicB ((track Φ h).stack (track (back Φ) h.back)) := by
  obtain ⟨hs, ε', hε', h0', h1'⟩ := h
  obtain ⟨ε, hε, hε2, hle⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ ε' :=
    ⟨min ε' (1 / 2), lt_min hε' (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have h0 : ∀ t < ε, Φ t = L₀ := fun t ht => h0' t (by linarith)
  have h1 : ∀ t > 1 - ε, Φ t = L₁ := fun t ht => h1' t (by linarith)
  obtain ⟨θ, hθ, hθ0, hθ1, hθf⟩ := exists_timeStop hε hε2
  set H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun r t => Φ (r * (θ (2 * t) * θ (2 - 2 * t))) with hHdef
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2 := fun i =>
    (hs i).comp ((((contDiff_fst.comp contDiff_fst)).mul
      ((hθ.comp (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).mul
        (hθ.comp (contDiff_const.sub
          (contDiff_const.mul (contDiff_snd.comp contDiff_fst)))))).prodMk contDiff_snd)
  have hend : ∀ r r' t, t < ε / 6 ∨ 1 - ε / 6 < t → H r t = H r' t := by
    rintro r r' t (ht | ht)
    · simp [H, hθ0 (2 * t) (by linarith)]
    · simp [H, hθ0 (2 - 2 * t) (by linarith)]
  have e0 : H 0 = fun _ => L₀ := by
    funext t
    simp [H, h0 0 hε]
  have e1 : H 1 = IsotopyPath.comp Φ (back Φ) := by
    funext t
    simp only [H, one_mul, IsotopyPath.comp, back]
    have hf := fun u => hθf (fun v => Φ v) L₀ L₁ h0 h1 u
    by_cases ht : t ≤ 1 / 2
    · rw [if_pos ht, hθ1 (2 - 2 * t) (by linarith), mul_one, hf]
    · rw [if_neg ht, hθ1 (2 * t) (by linarith), one_mul, hf]
      congr 1
      ring
  have hp0 : IsIsotopyPath L₀ L₀ (H 0) := e0 ▸ isIsotopyPath_const L₀
  have hh : IsIsotopyPath L₀ L₁ Φ := ⟨hs, ε, hε, h0, h1⟩
  have hp1 : IsIsotopyPath L₀ L₀ (H 1) := e1 ▸ hh.comp hh.back
  have key := isotopic_track_of_homotopic hsm (by positivity : 0 < ε / 6) hend 0 1 hp0 hp1
  have c0 : track (H 0) hp0 = cylinder L₀ := by
    refine ext_carrier_coframe ?_ ?_
    · show {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (H 0 p.2).carrier} = _
      rw [e0]
      rfl
    · show (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => collarCoframe ((H 0 p.2).velocityAt p.1)) = _
      rw [e0]
      rfl
  have c1 : track (H 1) hp1 = (track Φ hh).stack (track (back Φ) hh.back) := by
    rw [stack_track]
    refine ext_carrier_coframe ?_ ?_
    · show {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (H 1 p.2).carrier} = _
      rw [e1]
      rfl
    · show (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => collarCoframe ((H 1 p.2).velocityAt p.1)) = _
      rw [e1]
      rfl
  rwa [c0, c1] at key

end LinkCobordism

end Knot
