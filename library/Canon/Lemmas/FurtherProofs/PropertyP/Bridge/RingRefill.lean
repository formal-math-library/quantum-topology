/-
Refilled coverings of the ring change nothing near its boundary.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LowRefill
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RefilledRing

/-!
# The height of a refilled ring

## Main definitions

* `FurtherProofs.PropertyP.IsRingRefill τ R' F`: the half `R'` gives the ring with the holes `F`.

## Main results

* `FurtherProofs.PropertyP.IsRingMap.isRingRefill`: the half which belongs to a ring map.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {F G : RingHole} {m : ℕ} {w : W → ℍ[ℝ]} {O : Opens W}
  {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {μ : W → G.piece m} {l : F.piece m → W}
  {R R' : TwistedHalf f A c} {τ : R.toPiece → G.piece m} {τ' : R'.toPiece → W}

theorem RingHole.continuous_ringHeight_base : Continuous fun x => ringHeight (F.base m x) :=
  contDiffOn_ringHeight.continuousOn.comp_continuous contMDiff_base.continuous
    fun x => (base_mem x).1.1

/-- The covering of the ring with the holes `F` is that with the holes `G` and the half `R'` in the
place of the half `R`.  Above the height `4` nothing is changed. -/
def IsRingRefill (τ : R.toPiece → G.piece m) (R' : TwistedHalf f A c) (F : RingHole) : Prop :=
  ∃ (W : Piece (Fin 2 → ℤˣ) pairTwist) (w : W → ℍ[ℝ]) (τ' : R'.toPiece → W) (μ : W → G.piece m)
    (l : F.piece m → W), TwistedHalf.IsLowRefill (fun x => ringHeight (G.base m x))
      (fun x => ringHeight (F.base m x)) w τ τ' μ l ∧
        ∀ x, 4 < ringHeight (F.base m x) → G.base m (μ (l x)) = F.base m x

/-- **The half which belongs to a ring map.** -/
theorem IsRingMap.isRingRefill (h : IsRingMap (G.base m) (F.base m) w O hO μ l)
    (hw : Piece.IsField w) (hR : TwistedHalf.IsRefill (fun _ => unitI) w τ τ' μ)
    (hτ : ∀ x, ringHeight (G.base m (τ x)) ≤ 4) (hτ' : range τ' = {x | x ∈ O → μ x ∈ range τ})
    (hO' : ∀ t y, 0 < t → τ' (R'.neck (t, y)) ∈ O)
    (hFG : ∀ q, 4 < ringHeight q → (F q = 0 ↔ G q = 0)) : IsRingRefill τ R' F := by
  have hcO : (τ' '' R'.core)ᶜ ⊆ O := fun x hx => by
    by_contra hxO
    obtain ⟨z, rfl⟩ := hτ'.superset fun h => (hxO h).elim
    have h1 : 1 / 4 < R'.neckTime z := not_le.1 fun h => hx ⟨z, h, rfl⟩
    have h2 : 0 < R'.neckTime z := by linarith
    obtain ⟨y, hy⟩ := R'.isProductEnd.isNeckEnd.exists_eq z h2
    exact hxO (hy ▸ hO' _ y h2)
  refine ⟨W, w, τ', μ, l, { hR with
    isField := hw
    le_four := hτ
    continuous_old := RingHole.continuous_ringHeight_base
    continuous_new := RingHole.continuous_ringHeight_base
    smul_old := fun g x => congrArg ringHeight (RingHole.base_smul g x)
    smul_new := fun g x => congrArg ringHeight (RingHole.base_smul g x)
    isPart := h.isPart
    exists_turn_old := ?_
    exists_turn_new := h.exists_turn_new
    notMem := ?_
    height_eq := fun {x} hx => congrArg ringHeight (h.apply_eq x hx)
    exists_eq := fun {z} hz => ?_ }, h.apply_eq⟩
  · obtain ⟨T, hT, hTw, hT4⟩ := h.exists_turn_old
    obtain ⟨S, hS, hSr, hST⟩ := Piece.IsEmbedding.exists_comp (Y := G.piece m)
      (Piece.isEmbedding_codRestrict (Piece.isEmbedding_val ⟨(τ' '' R'.core)ᶜ, hR.isPartOn.isOpen⟩
        fun g _ => hR.isPartOn.smul_mem g) O hO fun y => hcO y.2) T
    refine ⟨S, hST h.isPartOn.isPart_restrict.contMDiff hT, fun x => ?_, fun x hx => ?_⟩
    · exact (hTw ⟨x, hcO x.2⟩).trans (congrArg (fun u => star u * w x * u) (hS x).symm)
    · exact hSr x (hT4 ⟨x, hcO x.2⟩ hx)
  · rintro x hx ⟨z, -, hz⟩
    obtain ⟨y, hy⟩ := hτ'.subset ⟨z, hz⟩ (h.mem x hx)
    rw [← h.apply_eq x hx, ← hy] at hx
    exact hx.not_ge (hτ y)
  · obtain ⟨x, hx⟩ := (RingHole.range_base (m := m)).superset (show G.base m z ∈ F.part from
      ⟨(RingHole.base_mem z).1, (hFG _ hz).not.2 (RingHole.base_mem z).2⟩)
    have h2 : 4 < ringHeight (F.base m x) := hx ▸ hz
    obtain ⟨g, hg⟩ := RingHole.base_eq_iff.1 ((h.apply_eq x h2).trans hx)
    exact ⟨g • x, h2.trans_eq (congrArg ringHeight (RingHole.base_smul g x)).symm, by
      rw [h.isPart.map_smul, h.isPartOn.map_smul g (h.mem x h2), hg]⟩

end FurtherProofs.PropertyP
