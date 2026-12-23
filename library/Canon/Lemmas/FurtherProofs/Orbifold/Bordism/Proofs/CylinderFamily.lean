/-
The numbers of the cylinder over several slices.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Indices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Halves

/-!
# Cylinders over several slices

A closed three-orbifold consists of several slices.  The cylinder over it is cut at time zero into
two parts which are again this cylinder.  So its numbers are zero if the limits at both ends are the
same.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsPart.eq_zero_of_hasIndices`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open Join (exists_isClock)
open MetricBundle (AgreesAlong)
open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {Y : Type} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {ι : Type} {N : ι → 𝒮}
  {y : ∀ i, (datum (N i)).Slice → Y} {m : ∀ i, (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : ℝ}
  {X : Bordism N N} {a : OpenPartialHomeomorph X.Space (ℝ × Y)}
  {V : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The time of the cylinder is changed. -/
private theorem isPart_time (h : X.IsPart F.cylinder univ (fun i p => (p.1 - b, y i p.2))
      (fun i p => (p.1 + b, y i p.2)) (fun i p => m i p.2) (fun i p => m i p.2) a V) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ s, 0 < deriv φ s) :
    ∃ a', X.IsPart F.cylinder {q | q.1 ∈ range φ} (fun i p => (φ (p.1 - b), y i p.2))
      (fun i p => (φ (p.1 + b), y i p.2)) (fun i p => m i p.2) (fun i p => m i p.2) a' V := by
  obtain ⟨σ, hσ, rfl, hσt, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hφ hφ'
  have h1 : F.cylinder.AgreesAlong F.cylinder.toMetricBundle (σ.prod (.refl Y)) :=
    (AgreesAlong.refl F.toMetricBundle).prod hφ.contDiffOn hσ' fun s _ => hφ' s
  refine ⟨_, (h.trans h1.isPositive (S := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) h1.isCovered
    fun q _ => ⟨hσ.ge trivial, trivial⟩).congr ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) fun _ _ => rfl⟩
  ext q
  constructor
  · rintro ⟨p, -, rfl⟩
    exact ⟨p.1, rfl⟩
  · rintro ⟨s, hs⟩
    exact ⟨(s, q.2), trivial, Prod.ext hs rfl⟩

/-- **The numbers of the cylinder over several slices** are zero if both limits are the same. -/
theorem Bordism.IsPart.eq_zero_of_hasIndices [T2Space Y] [CompactSpace Y] [Nonempty Y] [Finite ι]
    [∀ i, Nonempty (datum (N i)).Slice]
    (h : X.IsPart F.cylinder univ (fun i p => (p.1 - b, y i p.2)) (fun i p => (p.1 + b, y i p.2))
      (fun i p => m i p.2) (fun i p => m i p.2) a V) (hb : 0 ≤ b)
    (hY : HasIndexStep (indexStep 𝒮) (𝓡 3) Y) (hy : IsDivision N F y m)
    (hN : ∀ i, (datum (N i)).term.IsRegular) {c} (hc : X.HasIndices c)
    (x : ∀ i, (datum (N i)).CriticalClass) : c x x = 0 := by
  let n : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y) := .ofSet (Ioo (-1) 1 ×ˢ univ)
    (isOpen_Ioo.prod isOpen_univ)
  have hn : F.cylinder.AgreesAlong F.cylinder.toMetricBundle n :=
    (AgreesAlong.refl F.cylinder.toMetricBundle).of_eqOn (subset_univ _) fun _ _ => rfl
  obtain ⟨X', L, R, e, e', a', a₁, a₂, U, h1, h2, h3, h4⟩ :=
    (isTimed_refl F (b + 1)).exists_middleCut (by linarith) hY.prod hy hy (c := n) rfl
      (Set.ext fun q => by simp [n, abs_lt]) hn fun _ _ => rfl
  -- the whole cylinder
  obtain ⟨φ, -, hφ, hφ₀, hφ₁, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := -b - 1)
    (b := b + 1) (α₀ := 1) (β₀ := -1) (α₁ := 1) (β₁ := 1) (by linarith) one_pos one_pos
    (by linarith)
  obtain ⟨b₀, h5⟩ := isPart_time h φ.contDiff hφ
  obtain ⟨S, h6⟩ := h5.isIsomorphism
    ((h2.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι).symm).congr (by simp)
      (fun i p hp => Prod.ext (show p.1 - (b + 1) = φ (p.1 - b) by
        rw [hφ₀ _ (by linarith)]
        ring) rfl) (fun i p hp => Prod.ext (show p.1 + (b + 1) = φ (p.1 + b) by
        rw [hφ₁ _ (by linarith)]
        ring) rfl) (fun _ _ => rfl) fun _ _ => rfl)
  -- the first part
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := exists_isClock (r := b + 1) (by linarith)
  obtain ⟨b₁, h7⟩ := isPart_time h hτ.contDiff hτ.deriv_pos
  obtain ⟨S₁, h8⟩ := h7.isIsomorphism
    ((h3.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty ι).symm).congr
      (by rw [hτ.range_eq]; rfl) (fun i p hp => Prod.ext (show p.1 - (b + 1) = τ (p.1 - b) by
        rw [hτ₀ _ (by linarith)]
        ring) rfl) (fun i p hp => Prod.ext (show -(1 + p.1)⁻¹ = τ (p.1 + b) by
        rw [hτ₁ _ (by linarith)]
        ring_nf) rfl) (fun _ _ => rfl) fun _ _ => rfl)
  -- the second part
  obtain ⟨b₂, h9⟩ := isPart_time h hτ.neg.1 hτ.neg.2.1
  obtain ⟨S₂, h10⟩ := h9.isIsomorphism
    ((h4.reindex (Equiv.emptySum Empty ι).symm (Equiv.sumEmpty ι Empty).symm).congr
      (by rw [hτ.neg.2.2]; rfl) (fun i p hp => Prod.ext (show (1 - p.1)⁻¹ = -τ (-(p.1 - b)) by
        rw [hτ₁ _ (by linarith)]
        ring_nf) rfl) (fun i p hp => Prod.ext (show p.1 + (b + 1) = -τ (-(p.1 + b)) by
        rw [hτ₀ _ (by linarith)]
        ring) rfl) (fun _ _ => rfl) fun _ _ => rfl)
  have hX := (h6.hasIndices hN hN hc).of_reindex
  have hL := (h8.hasIndices hN hN hc).of_reindex
  have hR := (h10.hasIndices hN hN hc).of_reindex
  have : Nonempty L.Space := ⟨a₁.symm (0, Classical.arbitrary Y)⟩
  have : Nonempty R.Space := ⟨a₂.symm (0, Classical.arbitrary Y)⟩
  have h11 : c x x = c x x + c x x := h1.eq_add_of_hasIndices hN (fun k => k.elim)
    (fun k => k.elim) hN hN hX hL hR x x (fun k => k.elim) (fun k => k.elim) x
  exact left_eq_add.1 h11

end FurtherProofs.Orbifold
