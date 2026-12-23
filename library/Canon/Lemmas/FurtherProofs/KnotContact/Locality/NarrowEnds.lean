/-
Discs with a chord between the centre and a thin knot at a narrow slice on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Reversed

/-!
# Discs below chords between the origin and narrow slices

A disc of the quadric below a chord between the origin and a thin knot at a narrow slice is the
cylinder, in both directions of the chord.

## Main result

* `KnotContact.Thin.IsTame.eventually_eq_of_narrow`
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- **Narrow slices bound nothing but the cylinder**, in both directions. -/
theorem IsTame.eventually_eq_of_narrow (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K → HasMorseLinkChords K 0 →
      ∀ {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K 0} {e : Fin k → LinkChord K 0},
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false) → ∀ (i : Fin n) (θ : ℝ),
      c.IsToKnot ∧ point r z ε i θ = c.finish.1 ∨ c.IsFromKnot ∧ point r z ε i θ = c.start.1 →
      Real.cos (2 * m * θ) < 0 → (k = 1 ∧ ∀ i, e i = c) ∧ ∀ y : ℝ, (∀ j, y ≠ x j) → (u y).1 = 0 ∨
        (u y).1 ∈ strandsOver r z ε (Icc (θ - Real.pi / (2 * m)) (θ + Real.pi / (2 * m))) := by
  filter_upwards [self_mem_nhdsWithin,
    IsSteep.eventually_mixed_boundary_mem (n := n) hm C hk hk₀ h1,
    IsTame.eventually_eq_mixed_top (n := n) hm C hk hk₀ h1,
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε => 2 * ε * C) (𝓝[>] 0) (𝓝 0)).eventually_lt_const one_pos]
    with ε (hε : 0 < ε) hbd htop hεC ρ r z h hwave hsteep hcrit K hK hnd
  obtain ⟨i₀, hi₀⟩ := id hK
  obtain ⟨S, Θ, F, -, -, hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hi₀
  have hlong (x : LinkChord K 0) (hx : ¬ x.IsPure) : x.length ∈ Ico 1 2 := by
    obtain ⟨h2, h3⟩ := length_of_not_isPure (D := C) h.toIsConfLoop hε hK hx
    exact ⟨h2, by linarith [h3 h.abs_le]⟩
  have hto {x : LinkChord K 0} (hx : x.IsToKnot) : ¬ x.IsPure := fun h2 => by
    obtain ⟨t, ht, -⟩ := h2.1
    exact S.ne t (ht.trans hx.1.1)
  have key {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K 0} {e : Fin k → LinkChord K 0}
      (hu : IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false)) (i : Fin n) (θ : ℝ) (hc : c.IsToKnot)
      (hθ : point r z ε i θ = c.finish.1) (hcos : Real.cos (2 * m * θ) < 0) :
      (k = 1 ∧ ∀ i, e i = c) ∧ ∀ y : ℝ, (∀ j, y ≠ x j) → (u y).1 = 0 ∨
        (u y).1 ∈ strandsOver r z ε (Icc (θ - Real.pi / (2 * m)) (θ + Real.pi / (2 * m))) := by
    obtain ⟨A, hA⟩ := (hu.isFramedDisc (hF c) fun i => hF (e i)).exists_hasClasses hu.strictMono
    obtain ⟨l', rfl, hlast, -⟩ := exists_last_of_isToKnot hF
      (LinkCoordinates.isNegativeClass_iff.2 ⟨x, u, hu, hA⟩) hc
    have hpure := isPure_of_sum_length_le_of_not_isPure hlong
      (hu.sum_length_le_of_link hnd hk hk₀) (hto hc) (hto hlast)
    have h2 := (slice_of_point_eq (m := m) h.toIsConfLoop hε
      ((hi₀ _).symm.trans (((hF c).apply_left hc.2).trans hθ.symm))).2
    obtain ⟨rfl, he⟩ := htop h hwave hsteep K i₀ hi₀ hnd S l' x u c e hu hc (fun i => (hpure i).1)
      hlast (F c) (fun i => F (e i)) A (hF c) (fun i => hF (e i)) hA (h2.trans_lt hcos)
    exact ⟨⟨rfl, he⟩,
      hbd h.toIsSteep hcrit K hK _ x u c e hu hc (fun i => (hpure i).1) hlast i θ hθ⟩
  intro k x u c e hu i θ hc hcos
  obtain ⟨hc, hθ⟩ | ⟨hc, hθ⟩ := hc
  · exact key hu i θ hc hθ hcos
  · have hu' : IsDisc (conormalCone K ∪ fibreCone 0)
        (reverseStructure (quadricStructure fun q => k₀ (‖q‖ ^ 2))) (fun i => -x i.rev)
        (fun z => reverseCovector (u (-conj z))) (c.reverse.cylinder false)
        (fun i => (e i.rev).reverse.cylinder false) := hu.reverse
    rw [reverseStructure_quadricStructure] at hu'
    obtain ⟨⟨h2, h3⟩, h4⟩ := key hu' i θ hc.reverse (by rw [c.finish_reverse]; exact hθ) hcos
    refine ⟨⟨h2, fun i => ?_⟩, fun y hy => ?_⟩
    · have h5 := congrArg LinkChord.reverse (h3 i.rev)
      rwa [Fin.rev_rev, LinkChord.reverse_reverse, LinkChord.reverse_reverse] at h5
    · have h5 := h4 (-y) fun j hj => hy _ (neg_injective hj)
      simpa [reverseCovector_apply] using h5

end KnotContact.Thin
