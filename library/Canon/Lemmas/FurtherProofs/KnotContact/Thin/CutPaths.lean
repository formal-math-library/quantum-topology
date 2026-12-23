/-
Framed paths with coordinates along a thin knot that is cut at one place.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibrePaths

/-!
# Framed paths along a cut knot

Whole turns of the first coordinate bring the ends of a chord to the cut knot, and whole turns of
the second one give the angle of the covector any value that it has up to whole turns.  So there are
framed paths whose framed chords have coordinates along the cut knot.

## Main result

* `KnotContact.Thin.IsSliced.eventually_exists_framedPath`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- The angle of a slice on the other side of the axis. -/
private theorem exists_val_opposite (hm : 0 < m) (s : ZMod (2 * m)) (c : ℝ) :
    ∃ q : ℤ, (2 * (opposite s).val + c) * (Real.pi / (2 * m)) -
      ((2 * s.val + c) * (Real.pi / (2 * m)) + Real.pi) = q * (2 * Real.pi) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 : (opposite s).val = (s.val + m) % (2 * m) := by
    rw [opposite, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : ((2 * m * ((s.val + m) / (2 * m)) + (opposite s).val : ℕ) : ℝ) = (s.val + m : ℕ) :=
    congrArg _ (h1 ▸ Nat.div_add_mod (s.val + m) (2 * m))
  generalize (s.val + m) / (2 * m) = d at h2
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  push_cast at h2
  refine ⟨-d, ?_⟩
  rw [← sub_eq_iff_eq_add'.2 h2.symm]
  field_simp
  push_cast
  ring

/-- The ends of a short chord lie at one angle, those of a long one at opposite angles. -/
theorem SlicedChord.finishAt_angle (hm : 0 < m) (σ : ZMod (2 * m) → Equiv.Perm (Fin n))
    (x : SlicedChord n m) : (¬ x.IsLong → (x.finishAt σ).2 = (x.startAt σ).2) ∧
      (x.IsLong → ∃ q : ℤ, (x.finishAt σ).2 - ((x.startAt σ).2 + Real.pi) = q * (2 * Real.pi)) := by
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · exact ⟨fun _ => rfl, False.elim⟩
  · exact ⟨fun _ => rfl, False.elim⟩
  · exact ⟨fun h => absurd trivial h, fun _ => exists_val_opposite hm s 1⟩
  · exact ⟨fun h => absurd trivial h, fun _ => exists_val_opposite hm s 2⟩

variable {K : SpaceKnot} {N : ℝ → Space} {Θ : (Fin 3 → ℝ) → ℝ}

/-- A continuous angle of the covectors does not depend on the third coordinate. -/
theorem angle_eq_of_continuous (hN : IsSeifertNormal K N) (hΘ : Continuous Θ)
    (h : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K N (v 0) (v 1)).2) (a b s : ℝ) :
    Θ ![a, b, s] = Θ ![a, b, 0] := by
  obtain ⟨φ, h1, -⟩ := exists_periods (n := n) hN
    (Θ := fun v => Θ ![v 0, v 1, v 2 * (s / (2 * Real.pi))])
    (hΘ.comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop))
    fun v => h ![v 0, v 1, v 2 * (s / (2 * Real.pi))]
  have h2 := h1 ![a, b, 0] ![0, 0, 1]
  have h3 : 2 * Real.pi * (s / (2 * Real.pi)) = s := mul_div_cancel₀ s Real.two_pi_pos.ne'
  simpa [turns, h3, ← Prod.zero_eq_mk] using h2

/-- Whole turns bring a point of the torus to the cut knot and give its covector a given angle. -/
private theorem exists_torusPoint_eq (hN : IsSeifertNormal K N) (hn : 0 < n) {e : ℤ}
    (h : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) {θ₀ t : ℝ} {a : ℝ × ℝ}
    (h0 : Real.sin (2 * m * θ₀) ≠ 0) (ha : Real.sin (2 * m * (n * a.1)) = 0)
    (ht : ∃ q : ℤ, Θ ![a.1, a.2, 0] - t = q * (2 * Real.pi)) :
    ∃ b : ℝ × ℝ, torusPoint K N b.1 b.2 = torusPoint K N a.1 a.2 ∧
      n * b.1 ∈ Ioo θ₀ (θ₀ + 2 * Real.pi * n) ∧ Θ ![b.1, b.2, 0] = t := by
  obtain ⟨q, hq⟩ := ht
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨k, ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (mul_pos Real.two_pi_pos hn')
    (n * a.1) θ₀
  rw [zsmul_eq_mul] at h1 h2
  refine ⟨(a.1 + 2 * Real.pi * k, a.2 + 2 * Real.pi * (e * k + q : ℤ)),
    hN.torusPoint_eq_iff.2 ⟨-k, -(e * k + q), by push_cast; ring, by push_cast; ring⟩,
    ⟨by linarith, lt_of_le_of_ne (by linarith) fun h3 => h0 ?_⟩, ?_⟩
  · refine sin_eq_zero_of_sub_eq (b := n * a.1) (k := n * (k - 1)) ?_ ha
    push_cast
    linarith
  · have h3 := h ![a.1, a.2, 0] ![k, e * k + q, 0]
    have h4 : ![a.1, a.2, 0] + turns ![k, e * k + q, 0] =
        ![a.1 + 2 * Real.pi * k, a.2 + 2 * Real.pi * (e * k + q : ℤ), 0] := by
      ext j
      fin_cases j <;> simp [turns]
    rw [h4] at h3
    refine h3.trans ?_
    simp only [Matrix.cons_val]
    push_cast
    linarith

variable {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **Framed paths along a cut knot** exist if it is cut between two slices. -/
theorem IsSliced.eventually_exists_framedPath (hm : 0 < m) (h : IsSliced m ρ r z) {θ₀ : ℝ}
    (h0 : Real.sin (2 * m * θ₀) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) (N : SlicedChord n m → ReebChord K),
      IsNaming r z ε σ N →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ) (e : ℤ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      (∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) →
      ∀ (κ : ℤ) (γ : ℝ × ℝ → ℝ), S.IsFibreAngle κ γ →
      ∃ path : ∀ c : ReebChord K, FramedPath K S.normal c,
        IsCutFraming θ₀ Θ γ fun x => (path (N x)).framedChord S := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_ends hm (δ := 1 / 4) (by norm_num),
    h.eventually_sin_eq_zero hm] with ε hε hends hsin K p i₀ hK σ N hN S Θ e hΘ hΘ' hturn κ γ hγ
  have hthird := angle_eq_of_continuous S.isSeifertNormal hΘ hΘ'
  have hpi (q : ℤ) (hq : Real.pi = q * (2 * Real.pi)) : False := by
    have h1 : (1 : ℝ) = 2 * q := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h2 : (1 : ℤ) = 2 * q := by exact_mod_cast h1
    omega
  have key (c : ReebChord K) : ∃ path : FramedPath K S.normal c, ∀ x, N x = c →
      (n * path.finishCoord.1 ∈ Ioo θ₀ (θ₀ + 2 * Real.pi * n) ∧
        n * path.startCoord.1 ∈ Ioo θ₀ (θ₀ + 2 * Real.pi * n)) ∧
      (path.framedChord S).turn γ = 0 ∧ ∃ t t', Θ (path.framedChord S).left = t ∧
        Θ (path.framedChord S).right = t' ∧ (¬ x.IsLong → |t| ≤ Real.pi ∧ t' = t) ∧
        (x.IsLong → |t| < 1 / 2 ∧ |t' - Real.pi| < 1 / 2) := by
    obtain ⟨x, rfl⟩ := hN.bijective.2 c
    obtain ⟨a, ha⟩ := exists_torusPoint S.isSeifertNormal (N x).start_mem
    obtain ⟨b, hb⟩ := exists_torusPoint S.isSeifertNormal (N x).finish_mem
    have ha' := congrArg Prod.fst ha
    have hb' := congrArg Prod.fst hb
    -- the angles of the covectors, up to whole turns
    obtain ⟨t, t', ht, ht', hshort, hlong⟩ : ∃ t t' : ℝ,
        (∃ q : ℤ, Θ ![b.1, b.2, 0] - t = q * (2 * Real.pi)) ∧
        (∃ q : ℤ, Θ ![a.1, a.2, 0] - t' = q * (2 * Real.pi)) ∧
        (¬ x.IsLong → |t| ≤ Real.pi ∧ t' = t) ∧
        (x.IsLong → |t| < 1 / 2 ∧ |t' - Real.pi| < 1 / 2) := by
      obtain ⟨path, rfl, rfl, -⟩ := hγ.exists_framedPath ha hb
      obtain ⟨k, ⟨q, hq⟩, hk⟩ := hends K p i₀ hK S Θ hΘ' (.ofReebChord (N x)) (path.framedChord S)
        (isOver_framedChord path)
      obtain ⟨-, q₁, hq₁⟩ := eq_of_point_eq h.toIsConfLoop hε
        ((hK _).symm.trans (ha'.trans (hN.start x)))
      obtain ⟨-, q₂, hq₂⟩ := eq_of_point_eq h.toIsConfLoop hε
        ((hK _).symm.trans (hb'.trans (hN.finish x)))
      obtain ⟨hx, hx'⟩ := x.finishAt_angle hm σ
      have hr : Θ (path.framedChord S).right = Θ ![path.startCoord.1, path.startCoord.2, 0] := rfl
      have hl : Θ (path.framedChord S).left = Θ ![path.finishCoord.1, path.finishCoord.2, 0] :=
        hthird _ _ _
      rw [hr, hl] at hk
      change n * path.startCoord.1 - _ = _ at hq
      obtain ⟨-, ⟨q₃, hq₃⟩, q₄, hq₄⟩ | ⟨-, ⟨q₃, hq₃⟩, ψ, hψ, hq₄, hq₅⟩ := hk <;>
        change n * path.finishCoord.1 - _ = _ at hq₃
      · have hs : ¬ x.IsLong := fun hs => by
          obtain ⟨q₅, hq₅⟩ := hx' hs
          exact hpi (q₃ - q - q₂ + q₁ - q₅) (by push_cast; linarith)
        obtain ⟨k', ⟨h1, h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos
          (Θ ![path.finishCoord.1, path.finishCoord.2, 0]) (-Real.pi)
        rw [zsmul_eq_mul] at h1 h2
        exact ⟨_, _, ⟨-k', by push_cast; ring⟩, ⟨-q₄ - k', by push_cast; linarith⟩,
          fun _ => ⟨abs_le.2 ⟨h1.le, by linarith⟩, rfl⟩, fun h => absurd h hs⟩
      · have hs : x.IsLong := by
          by_contra hs
          have hq₆ := hx hs
          exact hpi (q₂ - q₁ - q₃ + q) (by push_cast; linarith)
        exact ⟨ψ, Real.pi - ψ, hq₄, hq₅, fun h => absurd hs h, fun _ => ⟨by linarith, by
          rw [sub_sub_cancel_left, abs_neg]
          linarith⟩⟩
    obtain ⟨b', hb1, hb2, hb3⟩ := exists_torusPoint_eq S.isSeifertNormal i₀.pos hturn h0
      (hsin K i₀ hK (N x) b.1 (.inr hb')) ht
    obtain ⟨a', ha1, ha2, ha3⟩ := exists_torusPoint_eq S.isSeifertNormal i₀.pos hturn h0
      (hsin K i₀ hK (N x) a.1 (.inl ha')) ht'
    obtain ⟨path, rfl, rfl, hturn⟩ := hγ.exists_framedPath (ha1.trans ha) (hb1.trans hb)
    refine ⟨path, fun y hy => ?_⟩
    obtain rfl := hN.bijective.1 hy
    exact ⟨⟨hb2, ha2⟩, hturn, t, t', (hthird _ _ _).trans hb3, ha3, hshort, hlong⟩
  choose path hp using key
  refine ⟨path, fun x => (hp _ x rfl).1.1, fun x => (hp _ x rfl).1.2, fun x hx => ?_,
    fun x hx => ?_, fun x => (hp _ x rfl).2.1⟩
  · obtain ⟨-, -, t, t', rfl, rfl, h1, -⟩ := hp _ x rfl
    exact h1 hx
  · obtain ⟨-, -, t, t', rfl, rfl, -, h1⟩ := hp _ x rfl
    exact h1 hx

end KnotContact.Thin

end
