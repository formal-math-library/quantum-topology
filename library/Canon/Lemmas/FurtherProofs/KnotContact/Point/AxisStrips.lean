/-
The strips over the short chords of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SteepPaths

/-!
# Strips of thin knots that are moved along the axis

A thin knot round the origin is one of a family without the origin, moved along the axis.  On the
way the strips over short chords keep their numbers, up to signs.  So if these are units for the
knots of the family, then also for this one.

## Main definition

* `KnotContact.Thin.KnotFamily.HasUnitStrips`: the strips of a knot of the family have unit numbers.

## Main result

* `KnotContact.Thin.AxisKnot.eventually_isUnit_wordTotal`
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

variable {n m M q : ℕ}

/-- Wavy strands may be moved along the axis by a function that is at rest at the slices. -/
theorem IsWavy.add_height {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (h : IsWavy m ρ r z)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (h0 : ∀ θ, Real.sin (2 * m * θ) = 0 → deriv g θ = 0) : IsWavy m ρ r fun i θ => z i θ + g θ where
  contDiff_r := h.contDiff_r
  contDiff_z i := (h.contDiff_z i).add hg
  pos := h.pos
  inj θ i j hr hz := h.inj θ i j hr (add_right_cancel hz)
  shift_r := h.shift_r
  shift_z i θ := by rw [h.shift_z, hp]
  deriv_r := h.deriv_r
  deriv_z i θ hθ := by
    rw [deriv_fun_add ((h.contDiff_z i).differentiable (by simp) θ) (hg.differentiable (by simp) θ),
      h.deriv_z i θ hθ, h0 θ hθ, add_zero]
  distance i j hij := by simpa only [add_sub_add_right_eq_sub] using h.distance i j hij
  width := h.width

/-- Strips over short chords when the strands move along the axis before they get waves. -/
private theorem eventually_associated (hm : 0 < m) {ρ : Equiv.Perm (Fin n)}
    (hρ : ∀ i j, ρ.SameCycle i j) {r z : Fin n → ℝ → ℝ} {b : ℝ}
    (h : IsWavy m ρ r (ripple m b 0 z)) (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (i₀ : Fin n) (K K' : SpaceKnot), (∀ a, K 0 a = point r (ripple m b 0 z) ε i₀ (n * a)) →
      (∀ a, K' 0 a = point r (ripple m b 0 fun i θ => z i θ + c) ε i₀ (n * a)) →
      ∀ (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) (N : SlicedChord n m → ReebChord K)
        (N' : SlicedChord n m → ReebChord K'), IsNaming r (ripple m b 0 z) ε σ N →
      IsNaming r (ripple m b 0 fun i θ => z i θ + c) ε σ N' →
      ∀ (R : ℝ) (J J' : ℕ → Phase → Phase →L[ℝ] Phase), StructureTendsto R J modelStructure →
      StructureTendsto R J' modelStructure →
      ∀ (d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K))
        (d' : ℕ → ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      (∀ j, IsFramedDifferential K (J j) (d j)) → (∀ j, IsFramedDifferential K' (J' j) (d' j)) →
      ∀ x y, ¬ x.IsLong → ∀ᶠ j in atTop,
        Associated (wordCoeff [N y] (d j (N x))) (wordCoeff [N' y] (d' j (N' x))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  let g (θ : ℝ) : ℝ := c * (1 + b / m * Real.cos (2 * m * θ))
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hg' (θ : ℝ) : deriv g θ = -(2 * c * b * Real.sin (2 * m * θ)) := by
    have h1 : HasDerivAt g (c * (b / m * (-Real.sin (2 * m * θ) * (2 * m)))) θ := by
      simpa using ((((hasDerivAt_id θ).const_mul (2 * m : ℝ)).cos.const_mul (b / m)).const_add
        1).const_mul c
    rw [h1.deriv]
    field_simp
  have h1 (t : ℝ) := h.add_height (g := fun θ => t * g θ) (contDiff_const.mul hg)
    (fun θ => by simp only [g, add_two_pi, cos_two_mul_add_pi]) fun θ hθ => by
      rw [deriv_const_mul _ (hg.differentiable (by simp) θ), hg', hθ, mul_zero, neg_zero, mul_zero]
  have h2 : (ripple m b 0 fun i θ => z i θ + c) = fun i θ => ripple m b 0 z i θ + 1 * g θ := by
    funext i θ
    simp only [ripple, g]
    ring
  have h3 : ripple m b 0 z = fun i θ => ripple m b 0 z i θ + 0 * g θ := by simp
  filter_upwards [eventually_associated_wordCoeff_of_isWavy hm hρ (r := fun i x => r i x.2)
    (z := fun i x => ripple m b 0 z i x.2 + x.1 * g x.2)
    (fun i => (h.contDiff_r i).comp contDiff_snd) (fun i => ((h.contDiff_z i).comp
      contDiff_snd).add (contDiff_fst.mul (hg.comp contDiff_snd))) fun t _ => h1 t]
    with ε hε i₀ K K' hK hK' σ N N' hN hN'
  rw [h2] at hK' hN'
  rw [h3] at hK hN
  exact hε i₀ K K' hK hK' σ N N' hN hN'

/-- The strips over short chords have unit numbers for some structures near the model. -/
def KnotFamily.HasUnitStrips (T : KnotFamily n M q) (β : Blocks n) : Prop :=
  ∃ (J : ℕ → Phase → Phase →L[ℝ] Phase)
    (d : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β))),
    StructureTendsto 3 J modelStructure ∧ (∀ j, IsFramedDifferential (T.knot β) (J j) (d j)) ∧
      ∀ j s p v, IsUnit (wordTotal [T.name β (β.short q s (p, v))] (d j (T.name β (.b s p))))

/-- **The strips over short chords have unit numbers** for a thin knot that is moved along the axis,
if this holds before. -/
theorem AxisKnot.eventually_isUnit_wordTotal (hm : 0 < M * q) (δ b c : ℝ) {β : Blocks n}
    (hβ : β.IsClosed M) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      ∀ T : KnotFamily n M q, T.IsThin δ b ε → T.HasUnitStrips β →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsStandardRegular A.knot (J j)) → ∀ᶠ j in atTop, ∀ d,
        IsFramedDifferential A.knot (J j) d → ∀ s p v,
          IsUnit (wordTotal [A.name (β.short q s (p, v))] (d (A.name (.b s p)))) := by
  obtain rfl := hβ.length_eq
  by_cases hw : IsWavy (β.length * q) (β.slot β.length)
    (ripple (β.length * q) b (b ^ 2) (β.radius δ)) (ripple (β.length * q) b 0 (β.height δ))
  swap
  · exact .of_forall fun ε A _ T hT => absurd (hT.isSliced β hβ).toIsWavy hw
  filter_upwards [eventually_associated hm hβ.sameCycle hw c] with ε hε A hA T hT ⟨J', d', hJ', hd',
    hunit⟩ J hJ hJr
  have : NeZero (2 * (β.length * q)) := ⟨by omega⟩
  have h1 (j) : ∃ d, IsFramedDifferential A.knot (J j) d ∧
      ((∀ s p v, IsUnit (wordTotal [A.name (β.short q s (p, v))] (d (A.name (.b s p))))) →
        ∀ d, IsFramedDifferential A.knot (J j) d → ∀ s p v,
          IsUnit (wordTotal [A.name (β.short q s (p, v))] (d (A.name (.b s p))))) := by
    obtain ⟨d, hd⟩ := (hJr j).exists_isFramedDifferential
    by_contra! h
    obtain ⟨-, d', hd', s, p, v, hv⟩ := h d hd
    exact hv ((h d' hd').1 s p v)
  choose d hd hd2 using h1
  have h2 : ∀ᶠ j in atTop, ∀ s p v, Associated
      (wordCoeff [T.name β (β.short q s (p, v))] (d' j (T.name β (.b s p))))
      (wordCoeff [A.name (β.short q s (p, v))] (d j (A.name (.b s p)))) :=
    eventually_all.2 fun s => eventually_all.2 fun p => eventually_all.2 fun v =>
      hε _ _ _ (hT.knot_eq β hβ) hA.knot_eq _ _ _ (hT.isNaming β hβ) hA.isNaming 3 J' J hJ' hJ d' d
        hd' hd _ _ id
  filter_upwards [h2] with j h2
  exact hd2 j fun s p v => ((h2 s p v).map total).isUnit (hunit j s p v)

end KnotContact.Thin

end
