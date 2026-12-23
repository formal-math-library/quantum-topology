/-
Lemmas only: the twisted frame of a triple of one two-handle, with a quadruple of small width.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedDiscs
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.FrameWidth
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.CoarseAdmissible
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameDeterminants
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PageGenus
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.TwistedFrame

/-!
# The twisted frame of a triple of one two-handle

An admissible triple of one two-handle has a twisted frame whose quadruple is admissible, for some
width.  With the bound on the modulus of a homogeneous image in such a quadruple, this is all that
the example against the printed claim on two open books takes from the frame.

## Main results

* `FurtherProofs.OpenBook.exists_isTwistedFrame`: the statement above.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsBand)
open FurtherProofs.ContactClass

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A radius of a band crosses the core once. -/
theorem ncard_radius_inter_core {G : ℝ × ℝ → S} {γ : Circle → S} {s₀ : ℝ} (hG : IsBand G)
    (hγ : IsBandRadius G γ s₀) : (range γ ∩ range (graphCircle G 0)).ncard = 1 := by
  refine ncard_eq_one.2 ⟨G (s₀, 0), Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨⟨_, hγ.apply_exp 0 (by simp)⟩, Circle.exp s₀, graphCircle_zero_exp hG s₀⟩)⟩
  rintro _ ⟨⟨u, rfl⟩, v, hv⟩
  obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq hG v
  rw [hs] at hv
  obtain ⟨θ, hθ, rfl⟩ := hγ.eq_exp u (s, 0) (by simp) hv.symm
  rw [hγ.apply_exp θ hθ] at hv ⊢
  obtain ⟨h, -⟩ := hG.injective (s, 0) (s₀, θ) (by simp) hθ hv
  exact congrArg (fun t => G (s₀, t)) h.symm

variable [Nonempty S]

/-- **The twisted frame of a triple of one two-handle**, with a width for which its quadruple is
admissible.  If the middle family of this quadruple makes a diagram of a homology sphere with the
lower circles, the modulus of a homogeneous image under the map to this family divides the factor of
the jump in the index of loops. -/
theorem exists_isTwistedFrame [Fact (1 ≤ (3 : ℝ≥0∞))] {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    (h : IsTwoHandleTriple a c b z 1)
    (hH : ∀ k i, (range (c k) ∩ range (b i)).ncard = 1 → IsHandleTriple a b c z i)
    (hadm : ∀ P, IsTriplyPeriodicDomain a b c z P →
      (∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, 0 ≤ P p) →
      ∀ p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, P p = 0)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0) :
    ∃ (t : ℕ) (F : TriangleFrame S t) (i k : Fin d) (G : ℝ × ℝ → S) (γ : Circle → S) (s₀ δ : ℝ)
      (χ : ℝ → ℝ), t + 1 = d ∧ IsTwistedFrame b c F i k G γ s₀ δ χ ∧ F.base = z ∧
      range (range ∘ F.lower) = range (range ∘ a) ∧
      range (range ∘ F.meridianSystem) = range (range ∘ b) ∧
      (range (c k) ∩ range (b i)).ncard = 1 ∧
      ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S) (ε : ℝ)
        (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K circ lo hi ch q hε hε')
        (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
        (F.quadruple hs hS hc).IsAdmissible ∧
        (IsUnit (Matrix.of fun i j =>
          algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)).det →
        ∀ (T : Set (Gen a b)) (w : ℤ) (n : ℕ), (∀ x ∈ T, HasLoopIndex a b z i w x.1) →
          IsClassClosed ((F.quadruple hs hS hc).pair 0 1 (by decide)) {y | ∃ x ∈ T, HEq x.1 y.1} →
          HasHomogeneousTriple (F.quadruple hs hS hc) (0 : Fin 1) 0 1 2 n
            {y | ∃ x ∈ T, HEq x.1 y.1} →
          HasNonzeroProduct (F.quadruple hs hS hc) 0 1 3 {y | ∃ x ∈ T, HEq x.1 y.1} →
          (n : ℤ) ∣ w) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := by
    obtain ⟨-, -, L, hL, -⟩ := h
    obtain ⟨k, -⟩ := Finset.card_eq_one.1 hL
    exact ⟨d - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
  have hS := h.1.1
  have := hS.compactSpace
  obtain ⟨F, i, k, e, G, γ, s₀, δ, χ, hFa, hFz, he, hm, hG, hpos, hcore, hγ, hrad, -, hχ, hχ0, hχ1,
    hlong⟩ := exists_twistedFrame h
  have h1 : (range (c k) ∩ range (b i)).ncard = 1 := by
    rw [← hγ, ← hcore]
    exact ncard_radius_inter_core hG hrad
  have hik := hH k i h1
  obtain ⟨ρ, hρ, hr⟩ := exists_perm_meridianSystem e he hm
  have hmer : range (range ∘ F.meridianSystem) = range (range ∘ b) :=
    (congrArg range (funext hr)).trans (ρ.surjective.range_comp (range ∘ b))
  have hset : circleSet F.meridianSystem = circleSet b :=
    (iUnion_congr hr).trans (ρ.surjective.iUnion_comp fun k => range (b k))
  obtain ⟨Q, K, circ, lo, hi, ch, q, ε₀, hε₀, hwidth⟩ := exists_width F hS
    (hik.coarse_eq_zero hadm hP hne hFa hFz hρ hr)
  subst hFa hFz
  obtain ⟨h16, hrad2, hs, hc, hQ⟩ := hwidth (min (ε₀ / 2) 1) (by positivity) (min_le_right _ _)
    ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  refine ⟨t, F, i, k, G, γ, s₀, δ, χ, rfl, ⟨fun j => ⟨e j, (e j).2, he j⟩, hm, hG, hpos, hcore, hγ,
    hrad, hχ, hχ0, hχ1, hlong⟩, rfl, rfl, hmer, h1, Q, K, circ, lo, hi, ch, q, _, _, _, hs, hS, hc,
    hQ, fun hdet T w n hw hG hn hN => ?_⟩
  refine dvd_of_hasHomogeneousTriple e he hm hs hS hc h16 hrad2 h.1.2.2.2.1.1 hP hne
    (fun l h0 h1 => isUnit_det_families hs hS hc (hset.symm ▸ hP) (hset.symm ▸ hne) hdet h0 h1) hQ
    hG (fun x hx => ?_) hn hN
  obtain ⟨y, hy, hxy⟩ := hx
  exact eq_of_heq hxy ▸ hw y hy

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
