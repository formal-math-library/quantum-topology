/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Assembly
import Canon.Lemmas.FurtherTheory.SeamSystem
import Canon.Lemmas.FurtherTheory.TwistFormula
import Canon.Lemmas.Teichmuller.Penner.PantsPartners
import Canon.Lemmas.Teichmuller.Penner.WPLeftRight
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces
import Canon.Lemmas.Teichmuller.Penner.WPTwistPieces

/-!
# Twist coordinates and Penner's formula of a pants system

For every pants system of a punctured surface there are twist coordinates, because the half seams
of a seam system have a twist in every metric.  The pieces, partners and seam feet are put into
`Teichmuller.FurtherTheory.exists_forget_formula`: in each of these coordinates `∑ dℓ ∧ dτ`, with
the twists as lengths, is Penner's form.

## Main statements

* `Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants`.
-/

open Topology

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E κ : Type*} [Fintype F] [Fintype E] [Fintype κ]

/-- **Twist coordinates and Penner's formula** for a pants system. -/
theorem FurtherTheory.exists_twistFunction_and_formula_of_pants
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    (c : κ → C(Circle, S)) (hc : IsPantsSystem c) :
    let lam : DecoratedSpace ι → E → ℝ := fun x e =>
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (T.edgeSet e)))
    (∀ e, DecoratedSpace.IsRealAnalytic fun x => lam x e) ∧
    (∀ y : E → ℝ, (∀ e, 0 < y e) → ∃ x, lam x = y) ∧
    (∃ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) ∧
    ∀ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      (∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) →
      ∃ X : (E → ℝ) → FiniteAreaSpace S, (∀ x, X (lam x) = x.forget) ∧
        ∀ (x : DecoratedSpace ι),
          (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (lam x) ∧
            DifferentiableAt ℝ (fun u => twistLength (c i) (τ i) (X u)) (lam x)) ∧
          ∀ v w : E → ℝ,
            weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lam x) v w =
              -2 * ∑ f, ∑ k : Fin 3,
              (v (T.side f k) / lam x (T.side f k) *
                  (w (T.side f (k + 1)) / lam x (T.side f (k + 1))) -
                w (T.side f k) / lam x (T.side f k) *
                  (v (T.side f (k + 1)) / lam x (T.side f (k + 1)))) := by
  intro lam
  obtain ⟨-, -, han, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  refine ⟨fun e => FurtherTheory.isRealAnalytic_sqrt_two_mul_exp (han e), fun y hy => ?_, ?_⟩
  · refine ⟨Ψ.symm fun e => ⟨y e / Real.sqrt 2, div_pos (hy e) (by positivity)⟩,
      funext fun e => ?_⟩
    have h := hΨ (Ψ.symm fun e => ⟨y e / Real.sqrt 2, div_pos (hy e) (by positivity)⟩) e
    rw [Ψ.apply_symm_apply] at h
    simp only [lam]
    rw [Real.sqrt_mul zero_le_two, ← Real.exp_half, ← h, mul_div_cancel₀]
    positivity
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, U, m, T₀, π, ε, hlift', hπ, hL, hedge, hε⟩ :=
    Penner.exists_lift_with_faces T
  obtain ⟨B⟩ := FareySet.Developing.nonempty_baseFace (T := U)
  have hin : ∀ u v, U.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
    obtain ⟨i, hi⟩ := U.isEdge_iff_exists.1 h
    exact U.isInnerEdge_of_isOfType hS.isOfType i u v hi
  obtain ⟨ρ, hdet, hsm, hsgn⟩ := Penner.exists_holonomy B hin
  obtain ⟨γ, hlift, hyp, hlen, hun⟩ := Penner.exists_curve_elements hS hπ hL hc hdet hsgn
  choose l hl' hγ using hlift
  obtain ⟨A₀, A₁, hA⟩ := Penner.exists_piece_generators (hdet := hdet) hsgn hS hπ hL hc hl' hγ
  obtain ⟨h, hpart, hrefl⟩ := Penner.exists_piece_partners hdet hsgn hS hπ hL hc hl' hA
  obtain ⟨b, -, -, -⟩ := U.exists_three
  choose Rl Rr hPl hPr hlRl hlRr hside hpair using fun i =>
    Penner.exists_left_right_pieces hS hc hdet hsgn hl' hγ hyp hπ hL hsm hun i b
  have hend : ∀ i R, Penner.IsPiece p c R → Set.range (l i) ⊆ frontier R →
      (fun e => h R (γ i) • e) '' R = R ∧ (∀ y, (ρ (γ i) y * ρ (h R (γ i)) y -
        ρ (h R (γ i)) y * ρ (γ i) y).det < 0) := fun i R hR hf => by
    obtain ⟨h1, h2, -⟩ := hpart R (γ i) hR (Or.inl ⟨i, 1, by simpa using hf, by simp⟩)
    exact ⟨h1, h2⟩
  have hkeep : ∀ i R, Penner.IsPiece p c R → Set.range (l i) ⊆ frontier R →
      ∃ e ∈ R, h R (γ i) • e ∈ R := fun i R hR hf => by
    obtain ⟨e, he⟩ := hR.nonempty
    exact ⟨e, he, (hend i R hR hf).1.subset ⟨e, he, rfl⟩⟩
  have hmoves : ∀ i R, Penner.IsPiece p c R → Set.range (l i) ⊆ frontier R →
      h R (γ i) • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠
        ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) := fun i R hR hf =>
    Penner.smul_coset_ne hdet (fun y a b => Penner.holonomy_mul hsgn a b y)
      ((hend i R hR hf).2 0)
  obtain ⟨Φ₀, x₀, hx₀, -⟩ := exists_isVectorModel_pennerVec (j := ι) hS U hπ hL B
    (lam := fun i => Real.exp ((0 : E → ℝ) i)) fun i => Real.exp_pos _
  obtain ⟨Δ₀, hΔ₀, hmem₀⟩ :=
    exists_isUniformization_developed U Φ₀ hx₀.map_smul hx₀.exists_matrix
  have htwo : ∀ i R, R ∈ ({Rl i, Rr i} : Set (Set X)) →
      Penner.IsPiece p c R ∧ Set.range (l i) ⊆ frontier R := by
    rintro i R (rfl | rfl)
    exacts [⟨hPl i, hlRl i⟩, ⟨hPr i, hlRr i⟩]
  obtain ⟨A, hseam, hseam1⟩ := _root_.FurtherTheory.exists_seamSystem hS hc
  choose aR aL haR haL haux using fun i =>
    FurtherTheory.exists_halfSeams (hdet := hdet) hS hc hl' hγ hseam (hseam1 i) hsgn hπ hL ε hε
      (hPl i) (hPr i) (hlRl i) (hlRr i) (hside i)
  choose τ hτ using fun i =>
    FurtherTheory.exists_isOrientedTwistFunction hS hc hseam (haR i) (haL i)
      fun x => haux i ⟨x, fun _ => ⟨1, one_pos⟩⟩
  refine ⟨⟨aR, aL, τ, hτ⟩, ?_⟩
  refine FurtherTheory.exists_forget_formula hS hπ hL hedge hlift' Ψ hΨ hdet hsm hsgn
    (hl := fun i => h (Rl i) (γ i)) (hr := fun i => h (Rr i) (γ i)) (b := b) hyp hlen hun
    ?_ ?_ (fun i => ?_) (fun i => ?_) ?_
    (fun z hz => hrefl z fun i R R' hR hR' hf hf' => ?_)
  · rintro i a (rfl | rfl)
    exacts [hmoves i _ (hPl i) (hlRl i), hmoves i _ (hPr i) (hlRr i)]
  · rintro i i' a ha k hk hk'
    obtain ⟨R, hRmem, rfl⟩ : ∃ R ∈ ({Rl i', Rr i'} : Set (Set X)), h R (γ i') = a := by
      rcases ha with rfl | rfl
      exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
    obtain ⟨hR, hf⟩ := htwo i' R hRmem
    exact Penner.vecSide_iff_of_piece hS hc hdet hsgn hl' hγ hyp hx₀ hΔ₀ hmem₀ hR hf
      (hkeep i' R hR hf) b hk hk'
  · exact (hpair i _ 0 (hmoves i _ (hPl i) (hlRl i))).1 (hkeep i _ (hPl i) (hlRl i))
  · exact (hpair i _ 0 (hmoves i _ (hPr i) (hlRr i))).2 (hkeep i _ (hPr i) (hlRr i))
  · exact fun i y x hxe => Penner.mem_twistValues_iff_of_partners hA hS hc hl' hγ hpart hsgn hπ
      hL ε hε hyp i b (hPl i) (hPr i) (hlRl i) (hlRr i) (hside i) hxe
  have hfeet : ∀ R R', R ∈ ({Rl i, Rr i} : Set (Set X)) → R' ∈ ({Rl i, Rr i} : Set (Set X)) →
      Penner.footCoord U B ρ (γ i) b (h R (γ i)) z =
        Penner.footCoord U B ρ (γ i) b (h R' (γ i)) z := by
    have e := sub_eq_zero.1 (hz i)
    rintro R R' (rfl | rfl) (rfl | rfl) <;> first | rfl | exact e | exact e.symm
  have hmem : ∀ {R}, Penner.IsPiece p c R → Set.range (l i) ⊆ frontier R →
      R ∈ ({Rl i, Rr i} : Set (Set X)) := by
    intro R hR hf
    have hne : Rl i ≠ Rr i := fun e => by
      have h1 := (hpair i _ 0 (hmoves i _ (hPl i) (hlRl i))).1 (hkeep i _ (hPl i) (hlRl i))
      have h2 := (hpair i _ 0 (hmoves i _ (hPr i) (hlRr i))).2 (hkeep i _ (hPr i) (hlRr i))
      rw [e] at h1
      exact h2.1 h1.1
    let m₀ : C(ℝ, UpperHalfPlane) := ⟨fun s => Φ₀ (l i s), Φ₀.continuous.comp (l i).continuous⟩
    have hm₀ : ∀ s, (p ∘ Φ₀.symm) (m₀ s) = turns (c i) s := fun s => by simp [m₀, turns, hl']
    have hfr : ∀ {Q : Set X}, Set.range (l i) ⊆ frontier Q →
        Set.range m₀ ⊆ frontier (Φ₀ '' Q) := by
      intro Q hQ
      rw [← Φ₀.image_frontier]
      rintro _ ⟨s, rfl⟩
      exact Set.mem_image_of_mem _ (hQ ⟨s, rfl⟩)
    have : T2Space S := hS.isOfType.t2Space
    let Q : Fin 3 → Set X := ![Rl i, Rr i, R]
    have hQ : ∀ k, Penner.IsPiece p c (Q k) ∧ Set.range (l i) ⊆ frontier (Q k) := by
      intro k
      fin_cases k
      exacts [⟨hPl i, hlRl i⟩, ⟨hPr i, hlRr i⟩, ⟨hR, hf⟩]
    have hI := fun k => (hQ k).1.image_model Φ₀
    rcases eq_or_eq_or_eq_of_boundary_lift hΔ₀ hc (R := fun k => Φ₀ '' Q k)
      (fun k => (hI k).isOpen) (fun k => (hI k).isPreconnected) (fun k => (hI k).nonempty)
      (fun k => (hI k).free) (fun k => (hI k).frontier_over) hm₀ (fun k => hfr (hQ k).2) with
      e | e | e
    · exact absurd (Φ₀.injective.image_injective e) hne
    · exact Or.inl (Φ₀.injective.image_injective e).symm
    · exact Or.inr (Φ₀.injective.image_injective e).symm
  exact Penner.reflMat_eq_or_eq_neg_of_footCoord_eq hdet hsgn (hyp i) ((hend i R hR hf).2 z)
    ((hend i R' hR' hf').2 z) (hfeet R R' (hmem hR hf) (hmem hR' hf'))

end Teichmuller
