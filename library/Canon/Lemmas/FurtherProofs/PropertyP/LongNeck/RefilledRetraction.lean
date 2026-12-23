/-
Retractions to a half which has been put in the place of another one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfRetraction
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill

/-!
# Retractions of refilled pieces

A piece is retracted to a half in it.  If another half with the same neck is put in its place, then
the new piece is retracted to the new half, and off the halves nothing changes.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRetraction.exists_of_neck_eq`: the new retraction.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c c' : N → ℍ[ℝ]} {P W : Piece (Fin 2 → ℤˣ) pairTwist} {μ : W → P} {a b r : ℝ}

section

variable {R : TwistedHalf f A c} {R' : TwistedHalf f' A' c'} {τ : R.toPiece → P}
  {τ' : R'.toPiece → W} {ρ : P → R.toPiece}

/-- **A half in the place of another one** is a retract, too: off the halves, the two retractions
have the same coordinates on the neck. -/
theorem IsRetraction.exists_of_neck_eq (h : R.IsRetraction τ a b ρ) (hr : 0 < r) (hra : r < a)
    (hab : a < b) (hτ : Piece.IsPart τ') (hc : IsClosed (τ' '' {x | R'.neckTime x ≤ r}))
    (hμ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ μ (τ' '' {x | R'.neckTime x ≤ r})ᶜ)
    (hi : InjOn μ (τ' '' {x | R'.neckTime x ≤ r})ᶜ)
    (hg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∉ τ' '' {x | R'.neckTime x ≤ r}, μ (g • x) = g • μ x)
    (hm : MapsTo μ (τ' '' {x | R'.neckTime x ≤ r})ᶜ (τ '' {x | R.neckTime x ≤ r})ᶜ)
    (hn : ∀ t y, r < t → μ (τ' (R'.neck (t, y))) = τ (R.neck (t, y))) :
    ∃ ρ' : W → R'.toPiece, R'.IsRetraction τ' a b ρ' ∧ ∀ x ∉ τ' '' {x | R'.neckTime x ≤ r},
      ∃ t y, r < t ∧ ρ (μ x) = R.neck (t, y) ∧ ρ' x = R'.neck (t, y) := by
  classical
  have hR := R.isProductEnd
  have hR' := R'.isProductEnd
  have : Nonempty R'.toPiece := ⟨R'.neck (1, Classical.arbitrary N)⟩
  obtain ⟨q, hq, hqτ⟩ := (Piece.isPartOn_univ.2 hτ).exists_inverse
  set C := τ' '' {x | R'.neckTime x ≤ r}
  have hC (x : R'.toPiece) : τ' x ∈ C ↔ R'.neckTime x ≤ r := hτ.injective.mem_set_image
  have hCg (g : Fin 2 → ℤˣ) {x : W} (hx : x ∈ C) : g • x ∈ C := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨g • z, (R'.isNeckTimeFunction.smul g z).trans_le hz, hτ.map_smul g z⟩
  have hlt {x : W} (hx : x ∉ C) : r < R.neckTime (ρ (μ x)) := by
    by_cases h1 : μ x ∈ τ '' {x | R.neckTime x ≤ a}
    · obtain ⟨z, hz, hzx⟩ := h1
      rw [← hzx, h.apply_eq z hz]
      exact not_le.1 fun h2 => hm hx ⟨z, h2, hzx⟩
    · exact hra.trans (h.lt_neckTime _ h1)
  let F (x : W) : R'.toPiece := R'.neck (R.neck.symm (ρ (μ x)))
  let ρ' (x : W) : R'.toPiece := if x ∈ C then q x else F x
  have hF {x : W} (hx : x ∉ C) : ρ' x = F x := if_neg hx
  have hex {x : W} (hx : x ∉ C) : ∃ y, ρ (μ x) = R.neck (R.neckTime (ρ (μ x)), y) ∧
      ρ' x = R'.neck (R.neckTime (ρ (μ x)), y) := by
    have h1 : 0 < R.neckTime (ρ (μ x)) := hr.trans (hlt hx)
    rw [hF hx, ← hR.fst_symm h1]
    exact ⟨_, (R.neck.right_inv (hR.target_eq.superset h1)).symm, rfl⟩
  have hρ' (x : R'.toPiece) (hx : R'.neckTime x ≤ a) : ρ' (τ' x) = x := by
    by_cases h1 : R'.neckTime x ≤ r
    · exact (if_pos ((hC x).2 h1)).trans (hqτ x trivial)
    · have h2 : 0 < R'.neckTime x := hr.trans (not_le.1 h1)
      have h3 : R'.neck (R'.neck.symm x) = x := R'.neck.right_inv (hR'.target_eq.superset h2)
      have h4 : 0 < (R'.neck.symm x).1 := h2.trans_eq (hR'.fst_symm h2).symm
      have h5 : μ (τ' x) = τ (R.neck (R'.neck.symm x)) := by
        rw [← hn _ _ ((not_le.1 h1).trans_eq (hR'.fst_symm h2).symm), Prod.mk.eta, h3]
      have h6 : R.neckTime (R.neck (R'.neck.symm x)) ≤ a := by
        rwa [hR.height _ h4, hR'.fst_symm h2]
      refine (hF ((hC x).not.2 h1)).trans ?_
      simp only [F]
      rw [h5, h.apply_eq _ h6, R.neck.left_inv (hR.mem_source h4), h3]
  refine ⟨ρ', ⟨fun x => ?_, fun g x => ?_, hρ', fun x hx => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · obtain ⟨z, hz, rfl⟩ := hx
      refine (hq.contMDiffAt ⟨z, trivial, rfl⟩).congr_of_eventuallyEq (eventually_of_mem
        ((hτ.isOpenEmbedding.isOpenMap _ (isOpen_lt R'.isNeckTimeFunction.contMDiff.continuous
          continuous_const)).mem_nhds ⟨z, hz.trans_lt hra, rfl⟩) ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact (hρ' w (le_of_lt hw)).trans (hqτ w trivial).symm
    · have h1 : 0 < R.neckTime (ρ (μ x)) := hr.trans (hlt hx)
      have h2 : Cᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem h2 fun y => hF)
      exact (hR'.contMDiffAt (h1.trans_eq (hR.fst_symm h1).symm)).comp x
        ((hR.contMDiffOn_symm.contMDiffAt (R.neck.open_target.mem_nhds
          (hR.target_eq.superset h1))).comp x ((h.contMDiff _).comp x ((hμ x hx).contMDiffAt h2)))
  · by_cases hx : x ∈ C
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [← hτ.map_smul, hρ' z (hz.trans hra.le),
        hρ' _ ((R'.isNeckTimeFunction.smul g z).trans_le (hz.trans hra.le))]
    · have h1 : 0 < R.neckTime (ρ (μ x)) := hr.trans (hlt hx)
      have h2 : g • x ∉ C := fun h2 => hx (by simpa using hCg g⁻¹ h2)
      rw [hF hx, hF h2]
      simp only [F]
      rw [hg g x hx, h.map_smul, (hR.symm_smul g h1).1,
        hR'.smul _ _ _ (h1.trans_eq (hR.fst_symm h1).symm)]
  · have h1 : x ∉ C := fun h1 => hx (image_mono (fun x hx => le_trans hx hra.le) h1)
    obtain ⟨y, -, hy⟩ := hex h1
    rw [hy, hR'.height (_, y) (hr.trans (hlt h1))]
    refine h.lt_neckTime _ fun ⟨z, hz, hzx⟩ => hx ?_
    have h2 : r < R.neckTime z := not_le.1 fun h2 => hm h1 ⟨z, h2, hzx⟩
    have h3 : r < (R.neck.symm z).1 := h2.trans_eq (hR.fst_symm (hr.trans h2)).symm
    have h4 : R'.neckTime (R'.neck (R.neck.symm z)) = R.neckTime z :=
      (hR'.height _ (hr.trans h3)).trans (hR.fst_symm (hr.trans h2))
    refine ⟨_, h4.trans_le hz, hi ((hC _).not.2 (h4.symm ▸ h2.not_ge : ¬R'.neckTime _ ≤ r)) h1 ?_⟩
    rw [← Prod.mk.eta (p := R.neck.symm z), hn _ _ h3, Prod.mk.eta,
      R.neck.right_inv (hR.target_eq.superset (hr.trans h2)), hzx]
  · by_cases hx : x ∈ C
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hρ' z (hz.trans hra.le)]
      exact hz.trans_lt (hra.trans hab)
    · obtain ⟨y, -, hy⟩ := hex hx
      rw [hy, hR'.height (_, y) (hr.trans (hlt hx))]
      exact h.neckTime_lt _
  · obtain ⟨y, hy⟩ := hex hx
    exact ⟨_, y, hlt hx, hy⟩

end

end FurtherProofs.PropertyP.TwistedHalf
