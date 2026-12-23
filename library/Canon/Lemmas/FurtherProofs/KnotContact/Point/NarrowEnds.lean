/-
Discs of the quadric over a thin knot with a chord to the axis at infinity and another at a
puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NarrowMixed
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Reversed
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes

/-!
# Narrow slices bound nothing, to the axis

A disc of the quadric over a thin knot that joins a chord to a point of the axis, which begins at a
narrow slice, to another such chord is the cylinder.  Read backwards and turned about, it is a disc
whose top is a chord from the axis to this slice.

## Main result

* `KnotContact.Thin.IsTame.eventually_eq_mixed_end`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- **Narrow slices bound nothing, to the axis.**  A disc of the quadric that goes from a chord to
the axis at a narrow slice, at its last puncture, to another one, at infinity, is the cylinder. -/
theorem IsTame.eventually_eq_mixed_end (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → ∀ (_ : LinkCoordinates K 0) (l : ℕ) (x : Fin (l + 1) → ℝ)
        (u : ℂ → Phase) (c : LinkChord K 0) (e : Fin (l + 1) → LinkChord K 0)
        (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder true) (fun i => (e i).cylinder (b i)) →
      c.IsFromKnot → (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) →
      (e (Fin.last l)).IsFromKnot → b (Fin.last l) = true →
      (∀ s, K 0 s = (e (Fin.last l)).start.1 → Real.cos (2 * m * (n * s)) < 0) →
      l = 0 ∧ ∀ i, e i = c := by
  filter_upwards [eventually_eq_mixed_top (n := n) hm C hk hk₀ h1] with ε hε ρ r z h hr hr' K i₀ hK
    hnd S l x u c e b hu hc hpure hlast hb hcos
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates S.isSeifertNormal 0
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have hv := hu.reverse
  rw [reverseStructure_quadricStructure] at hv
  have hw := hv.turn_cylinder (isCylindrical_quadricStructure (hk.comp (contDiff_id.norm_sq ℝ))
    fun q => hk₀ _).apply_apply
  set d : Fin (l + 1) → LinkChord K 0 :=
    Fin.snoc (α := fun _ => LinkChord K 0) (fun i => (e i.succ.rev).reverse) c.reverse
  simp only [Fin.rev_zero, hb, Bool.not_true] at hw
  have hd : (fun i => (d i).cylinder (Fin.snoc (α := fun _ => Bool) (fun i : Fin l => b i.succ.rev)
      false i)) = fun i => (d i).cylinder false := by
    refine funext fun i => congrArg _ ?_
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa [Fin.rev_succ] using (hpure i.rev).2
  rw [hd] at hw
  obtain ⟨A, hA⟩ := (hw.isFramedDisc (hF _).2.1 fun i => (hF (d i)).2.1).exists_hasClasses
    hw.strictMono
  have h2 := hcoord.torusPoint_eq _ true hlast.reverse.2
  rw [← (hF _).2.2.2 hlast.reverse.2] at h2
  obtain ⟨rfl, h3⟩ := hε h hr hr' K i₀ hK hnd S l _ _ _ d hw hlast.reverse (fun i => by
    simpa [d, Fin.rev_succ] using (hpure i.rev).1.reverse) (by simpa [d] using hc.reverse) _ _ A
    (hF _).2.1 (fun i => (hF (d i)).2.1) hA
    (hcos _ (congrArg Prod.fst (h2.trans (e (Fin.last l)).finish_reverse)))
  refine ⟨rfl, fun i => ?_⟩
  obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [← c.reverse_reverse, show c.reverse = _ from h3 0, LinkChord.reverse_reverse]

end KnotContact.Thin
