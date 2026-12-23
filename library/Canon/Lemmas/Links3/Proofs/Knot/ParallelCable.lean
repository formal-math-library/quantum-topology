import Canon.Lemmas.Skein.BandGerm
import Canon.Skein.Cable
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# Disconnected cablings of framed knots and parallel cables

A disconnected `q`-fold cabling of a framed knot `K` (`FramedTangle.IsDisconnectedKnotCabling`) is a
link of `q` parallels of `K` in the direction of the framing.  The official cable `Skein.cable`
replaces a band by `q` thinner parallel bands inside it.  When the band of `K` is taken wide enough
to contain the parallels, the official cable is made of the bands about the parallels.
-/

noncomputable section

open scoped ContDiff Manifold
open Real Set

namespace Published3.Links.ParallelCable

/-- Euclidean three-space. -/
abbrev EucSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- The skeleton of a knot: a single circle. -/
abbrev oneCircle : TangleSkeleton := TangleSkeleton.linesCircles 0 1

variable {X : TangleSkeleton}

/-- The framing of a component of a framed tangle, scaled to length one. -/
def unitFrame (L : FramedTangle X) (i : Fin X.circles) (θ : ℝ) : EucSpace :=
  ‖L.circFrame i (Circle.exp θ)‖⁻¹ • L.circFrame i (Circle.exp θ)

/-- The band along a component of a framed tangle that reaches, in the direction of the framing,
from the distance `c - r` to the distance `c + r`. -/
def sideBand (L : FramedTangle X) (i : Fin X.circles) (c r : ℝ) (p : ℝ × ℝ) : EucSpace :=
  L.circ i (Circle.exp (2 * π * p.1)) + (c + r * p.2) • unitFrame L i (2 * π * p.1)

/-- The band along a framed knot that contains `q` parallels at the distances `0, ε, …, (q - 1) ε`,
with a margin of `ε / 4` on both sides. -/
def wideBand (K : FramedTangle oneCircle) (q : ℕ) (ε : ℝ) : Fin 1 → ℝ × ℝ → EucSpace := fun _ =>
  sideBand K ⟨0, Nat.one_pos⟩ (ε * (q - 1) / 2) (ε * (2 * q - 1) / 4)

/-- For small distances of the parallels the band along the knot is an embedded annulus. -/
theorem exists_isBandFamily_wideBand (K : FramedTangle oneCircle) (q : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Skein.IsBandFamily (𝓡 3) (wideBand K q ε) := by
  set z : Fin (TangleSkeleton.linesCircles 0 1).circles := ⟨0, Nat.one_pos⟩ with hz
  let c : Fin 1 → ℝ → EucSpace := fun _ θ => K.circ z (Circle.exp θ)
  let v : Fin 1 → ℝ → EucSpace := fun _ θ => unitFrame K z θ
  have hne : ∀ θ, K.circFrame z (Circle.exp θ) ≠ 0 := fun θ => by simpa using K.circFrame_ne z θ 0
  have hv : ∀ i, ContDiff ℝ ∞ (v i) := fun _ =>
    (((K.circFrame_contDiff z).norm ℝ hne).inv fun θ => norm_ne_zero_iff.2 (hne θ)).smul
      (K.circFrame_contDiff z)
  have hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t] := fun i t => by
    refine (LinearIndependent.pair_iff' (K.circ_deriv_ne_zero z t)).2 fun a ha => ?_
    refine K.circFrame_ne z t (‖K.circFrame z (Circle.exp t)‖ * a) ?_
    rw [mul_smul]
    exact ((inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne t))).1 ha.symm)
  obtain ⟨ε₁, hε₁, hb⟩ := Skein.exists_pos_forall_exists_framedLink_curveBand (c := c) (v := v)
    (fun _ => K.circ_contDiff z) hv (fun _ θ => congrArg (K.circ z) (Circle.periodic_exp θ))
    (fun _ θ => by simp only [v, unitFrame, Circle.periodic_exp θ])
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      have := K.injective (a₁ := .inl (z, Circle.exp s)) (a₂ := .inl (z, Circle.exp t)) h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj (Sum.inl.inj this)).2
      exact ⟨m, by rw [hm]; ring⟩⟩) hind
  refine ⟨ε₁ / (q + 1), by positivity, fun ε hε hle => ?_⟩
  have h := Skein.bandConditions_comp_widthAffine (W := {t : ℝ | |t| ≤ 1})
    (W' := {t : ℝ | |t| ≤ 1}) (hb ε₁ hε₁ le_rfl).1 (id : Fin 1 → Fin 1)
    (fun _ => ε * (q - 1) / 2 / ε₁) (fun _ => ε * (2 * q - 1) / 4 / ε₁) ?_ ?_
    (fun _ _ h _ _ _ _ _ => h)
  · have e : wideBand K q ε = fun j p => Skein.curveBand c v ε₁ (id j)
        (Skein.widthAffine (ε * (q - 1) / 2 / ε₁) (ε * (2 * q - 1) / 4 / ε₁) p) := by
      funext j p
      refine congrArg (fun a => c j (2 * π * p.1) + a • v j (2 * π * p.1)) ?_
      simp only [Skein.widthAffine]
      field_simp
    rw [e]
    exact h
  · intro _
    have : (2 * q - 1 : ℝ) ≠ 0 := fun h0 => by
      have : (2 * q : ℝ) = 1 := by linarith
      have : 2 * q = 1 := by exact_mod_cast this
      omega
    positivity
  · intro _ t ht
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have hεq : ε * (q + 1) ≤ ε₁ := (le_div_iff₀ (by positivity)).1 hle
    obtain ⟨h1, h2⟩ := abs_le.1 (show |t| ≤ 1 from ht)
    rw [Set.mem_ofPred_eq, div_mul_eq_mul_div, ← add_div, abs_div, abs_of_pos hε₁, div_le_one hε₁]
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) hεq <;> nlinarith [mul_nonneg hε.le hq]

/-- **Parallel cables.** Let `L` be a disconnected `q`-fold cabling of the framed knot `K`.  Its
components are the parallels of `K` at the distances `0, ε, …, (q - 1) ε` for some `ε > 0`, and the
official `q`-fold cable of the band of `K` that contains them is the framed link made of the bands
of half-width `ε / 4` about the components of `L`. -/
theorem isDisconnectedKnotCabling_agreement (K : FramedTangle oneCircle) (q : ℕ)
    (L : FramedTangle (TangleSkeleton.withCircles oneCircle q))
    (h : K.IsDisconnectedKnotCabling q L) :
    ∃ ε > 0, (∃ e : Fin q ≃ Fin q, ∀ i θ, L.circ i (Circle.exp θ) =
        K.circ ⟨0, Nat.one_pos⟩ (Circle.exp θ) +
          (((e i : ℕ) : ℝ) * ε) • unitFrame K ⟨0, Nat.one_pos⟩ θ) ∧
      Skein.cable (𝓡 3) (wideBand K q ε) (fun _ => q) =
        Skein.FramedLink.ofSet (𝓡 3) (Skein.bandSet fun i => sideBand L i 0 (ε / 4)) := by
  obtain ⟨-, -, -, -, -, -, ε, hε, -, -, e, he⟩ := h
  have hempty : IsEmpty {i : Fin (TangleSkeleton.linesCircles 0 1).circles //
      i ≠ ⟨0, Nat.one_pos⟩} := ⟨fun i => i.2 (Subsingleton.elim (α := Fin 1) _ _)⟩
  let e' : Fin q ≃ Fin q := e.trans (Equiv.emptySum _ _)
  have hframe : ∀ i, L.circFrame i = K.circFrame ⟨0, Nat.one_pos⟩ ∧ ∀ θ, L.circ i (Circle.exp θ) =
      K.circ ⟨0, Nat.one_pos⟩ (Circle.exp θ) +
        (((e' i : ℕ) : ℝ) * ε) • unitFrame K ⟨0, Nat.one_pos⟩ θ := fun i => by
    have hk : e i = .inr (e' i) := ((Equiv.emptySum _ _).symm_apply_apply (e i)).symm
    obtain ⟨h1, h2⟩ := (he i).2 _ hk
    refine ⟨h1, fun θ => ?_⟩
    rw [h2, unitFrame, smul_smul, div_eq_mul_inv]
  refine ⟨ε, hε, ⟨e', fun i => (hframe i).2⟩, ?_⟩
  have hu : ∀ i θ, unitFrame L i θ = unitFrame K ⟨0, Nat.one_pos⟩ θ := fun i θ => by
    rw [unitFrame, (hframe i).1, unitFrame]
  have hpos : ∀ j < q, (0 : ℝ) < 2 * q - 1 := fun j hj => by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    linarith
  have key : ∀ (i : Fin q) (s t t' : ℝ),
      (2 * (q : ℝ) - 1) * (t - (-1 + (4 * ((e' i : ℕ) : ℝ) + 1) / (2 * (q : ℝ) - 1))) = t' →
      sideBand L i 0 (ε / 4) (s, t') = wideBand K q ε 0 (s, t) := fun i s t t' h => by
    have hq := (hpos _ (e' i).2).ne'
    refine (congrArg₂ (fun x y : EucSpace => x + (0 + ε / 4 * t') • y) ((hframe i).2 (2 * π * s))
      (hu i (2 * π * s))).trans ?_
    refine (add_assoc _ _ _).trans (congrArg (K.circ _ _ + ·) ?_)
    rw [← add_smul]
    refine congrArg (· • unitFrame K _ _) ?_
    subst h
    field_simp
    ring
  refine congrArg (Skein.FramedLink.ofSet (𝓡 3)) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨i, s, t, ⟨j, hj, ht⟩, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    refine ⟨e'.symm ⟨j, hj⟩, s, _, ?_, key _ s t _ rfl⟩
    rw [abs_mul, abs_of_pos (hpos j hj), e'.apply_symm_apply]
    exact (le_div_iff₀' (hpos j hj)).1 ht
  · rintro ⟨i, s, t, ht, rfl⟩
    have hq := hpos _ (e' i).2
    refine ⟨0, s, -1 + (4 * ((e' i : ℕ) : ℝ) + 1) / (2 * (q : ℝ) - 1) + t / (2 * (q : ℝ) - 1),
      ⟨e' i, (e' i).2, ?_⟩, (key i s _ t ?_).symm⟩
    · rw [add_sub_cancel_left, abs_div, abs_of_pos hq]
      exact div_le_div_of_nonneg_right ht hq.le
    · rw [add_sub_cancel_left, mul_div_cancel₀ _ hq.ne']

end Published3.Links.ParallelCable
