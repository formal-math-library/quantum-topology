/-
Rotations of the halves in the covering of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CirclePart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Filling

/-!
# Rotations of the halves in the ring

The line acts on the halves in the covering of the ring, on their mirror images and on the halves
with other fillings.  On the neck all these actions are the same.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isCircleHalf`: halves which are invariant parts.
* `FurtherProofs.PropertyP.TwistedHalf.IsRingNeck.exists_isCircleHalf`: halves in the ring.
* `FurtherProofs.PropertyP.TwistedHalf.IsCircleHalf.exists_mirror`: mirror images.
* `FurtherProofs.PropertyP.TwistedHalf.IsFilling.exists_isCircleHalf`: other fillings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]} {R : TwistedHalf f A c}
  {P W : Piece (Fin 2 → ℤˣ) pairTwist} {g : Fin 2 → ℤˣ} {Θ : ℝ → R.toPiece → R.toPiece}
  {ζ : R.toPiece → ℂ} {ρ : ℝ → N → N} {η : N → ℂ} {ℓ : ℝ}

/-- **The action on a half** which is an invariant part of a piece. -/
theorem exists_isCircleHalf [Nonempty R.toPiece] {Ψ : ℝ → W → W} {ψ : W → ℂ}
    (hW : IsCircleAction (𝓡 4) g Ψ ψ) {τ : R.toPiece → W} (hτ : Piece.IsPart τ)
    (hr : ∀ s, MapsTo (Ψ s) (range τ) (range τ))
    (hn : ∀ s t y, 0 < t → Ψ s (τ (R.neck (t, y))) = τ (R.neck (t, ρ s y)))
    (hη : ∀ t y, 0 < t → ψ (τ (R.neck (t, y))) = η y)
    (he : ∀ k, ∃ (Φ : TorusEnd W.frame (Fin 2 → ℤˣ)) (a : ℝ), 0 ≤ a ∧ Φ.IsCircleEnd Ψ ψ ℓ ∧
      (R.ends k).length = Φ.length ∧
      ∀ t y, 0 < t → τ ((R.ends k).toFun (t, y)) = Φ.toFun (t + a, y)) :
    ∃ Θ ζ, R.IsCircleHalf g Θ ζ ρ η ℓ ∧ IsCircleHom Θ ζ Ψ ψ τ univ := by
  obtain ⟨Θ, ζ, h1, h2⟩ := hW.exists_part hτ hr
  refine ⟨Θ, ζ, ⟨h1, fun s t y ht => hτ.injective ?_, fun t y ht => ?_, fun k => ?_⟩, h2⟩
  · rw [h2.apply_eq s trivial, hn s t y ht]
  · rw [← h2.angle_eq trivial, hη t y ht]
  · obtain ⟨Φ, a, ha, ⟨i, b, hb, h3, h4⟩, hl, h5⟩ := he k
    refine ⟨i, b, by rwa [hl], fun s t y ht => hτ.injective ?_, fun t t' y y' ht ht' hy => ?_⟩
    · rw [h2.apply_eq s trivial, h5 t y ht, h5 t _ ht, h3 s _ y (by linarith)]
    · rw [← h2.angle_eq trivial, ← h2.angle_eq trivial, h5 t y ht, h5 t' y' ht',
        h4 (t + a) (t' + a) y y' (by linarith) (by linarith) hy]

/-- A map which respects the coordinates of the neck up to the group respects them. -/
theorem exists_forall_neck_eq [T1Space N] {θ : R.toPiece → R.toPiece} (hθ : Continuous θ) {y y' : N}
    (h : ∀ t, 0 < t → ∃ a : Fin 2 → ℤˣ, θ (R.neck (t, y)) = a • R.neck (t, y')) :
    ∃ z, ∀ t, 0 < t → θ (R.neck (t, y)) = R.neck (t, z) := by
  have hs {t : ℝ} (ht : 0 < t) (y) : R.neck.symm (R.neck (t, y)) = (t, y) :=
    R.neck.left_inv (R.isProductEnd.source_eq ▸ ⟨ht, trivial⟩)
  have h0 {t : ℝ} (ht : 0 < t) : ∃ a : Fin 2 → ℤˣ, θ (R.neck (t, y)) = R.neck (t, a • y') :=
    (h t ht).imp fun a ha => ha.trans (R.isProductEnd.smul a t y' ht).symm
  have h1 : ContinuousOn (fun t => (R.neck.symm (θ (R.neck (t, y)))).2) (Ioi 0) := by
    refine continuous_snd.comp_continuousOn (R.neck.symm.continuousOn.comp
      (hθ.comp_continuousOn (R.neck.continuousOn.comp (Continuous.prodMk_left y).continuousOn
        fun t ht => R.isProductEnd.source_eq ▸ ⟨ht, trivial⟩)) fun t ht => ?_)
    obtain ⟨a, ha⟩ := h0 ht
    show θ (R.neck (t, y)) ∈ R.neck.target
    rw [ha]
    exact R.neck.map_source (R.isProductEnd.source_eq ▸ ⟨ht, trivial⟩)
  have h2 : MapsTo (fun t => (R.neck.symm (θ (R.neck (t, y)))).2) (Ioi 0)
      (range fun a : Fin 2 → ℤˣ => a • y') := fun t ht => by
    obtain ⟨a, ha⟩ := h0 ht
    exact ⟨a, by simp only [ha, hs ht]⟩
  refine ⟨(R.neck.symm (θ (R.neck (1, y)))).2, fun t ht => ?_⟩
  rw [isPreconnected_Ioi.constant_of_mapsTo (finite_range _).isDiscrete h1 h2
    (mem_Ioi.2 (one_pos (α := ℝ))) ht]
  obtain ⟨a, ha⟩ := h0 ht
  rw [ha, hs ht]

/-- **The rotations of the halves in the ring.** -/
theorem IsRingNeck.exists_isCircleHalf [T1Space N] [Nonempty R.toPiece] {m : ℕ}
    {τ : R.toPiece → smoothRing.piece m} (h : R.IsRingNeck τ) (hR : R.card = 0)
    (hτ : Piece.IsPart τ) {D : Set (ℂ × ℂ)} (hD : ∀ (u : Circle), ∀ q ∈ D, (u * q.1, q.2) ∈ D)
    (hr : range τ = smoothRing.base m ⁻¹' D) {Ξ : ℝ → smoothRing.piece m → smoothRing.piece m}
    (hΞ : ∀ s, smoothRing.IsRotation m s (Ξ s)) {ξ : smoothRing.piece m → ℂ}
    (hΞξ : IsCircleAction (𝓡 4) g Ξ ξ)
    (hξ : ∀ x, ξ x = (smoothRing.base m x).1 / ‖(smoothRing.base m x).1‖) (ℓ : ℝ) :
    ∃ Θ ζ ρ η, R.IsCircleHalf g Θ ζ ρ η ℓ ∧ IsCircleHom Θ ζ Ξ ξ τ univ := by
  have hu (s : ℝ) : ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) =
      Complex.exp (2 * Real.pi * s * Complex.I) := by
    rw [Circle.coe_exp]
    push_cast
    rfl
  obtain ⟨Θ, ζ, h1, h2⟩ := hΞξ.exists_part hτ fun s x hx => by
    rw [hr] at hx ⊢
    show smoothRing.base m (Ξ s x) ∈ D
    rw [(hΞ s x).1, ← hu]
    exact hD _ _ hx
  have h3 (s : ℝ) (y : N) : ∃ z, ∀ t, 0 < t → Θ s (R.neck (t, y)) = R.neck (t, z) := by
    obtain ⟨y', hy'⟩ := h.exists_rotation (Circle.exp (2 * Real.pi * s)) y
    refine exists_forall_neck_eq (h1.contMDiff_apply s).continuous (y' := y') fun t ht => ?_
    obtain ⟨a, ha⟩ := RingHole.base_eq_iff.1 ((hy' t ht).trans (hu s ▸ (hΞ s _).1.symm))
    exact ⟨a, hτ.injective (by rw [h2.apply_eq s trivial, hτ.map_smul, ha])⟩
  choose ρ hρ using h3
  choose η hη using h.exists_angle
  refine ⟨Θ, ζ, ρ, fun y => η y, ⟨h1, fun s t y ht => hρ s y t ht, fun t y ht => ?_,
    fun k => Fin.elim0 (hR ▸ k)⟩, h2⟩
  rw [← h2.angle_eq trivial, hξ, div_eq_iff fun h4 => ?_, mul_comm]
  · exact hη y t ht
  · exact (RingHole.base_mem (τ (R.neck (t, y)))).1.1 (by simpa using h4)

/-- **The rotations of mirror images**, which have the same neck. -/
theorem IsCircleHalf.exists_mirror {L : TwistedHalf f' A' c'} [Nonempty L.toPiece]
    (h : R.IsCircleHalf g Θ ζ ρ η ℓ) {Ξ : ℝ → P → P} {ξ : P → ℂ} (hP : IsCircleAction (𝓡 4) g Ξ ξ)
    {τ : R.toPiece → P} (hτ : IsCircleHom Θ ζ Ξ ξ τ univ) (hL : L.card = 0) {σ : L.toPiece → P}
    (hσ : Piece.IsPart σ) (hr : range σ = range τ) {κ : P → P} (hκ : IsCircleHom Ξ ξ Ξ ξ κ univ)
    (hn : ∀ p, σ (L.neck p) = κ (τ (R.neck p))) :
    ∃ Θ' ζ', L.IsCircleHalf g Θ' ζ' ρ η ℓ ∧ IsCircleHom Θ' ζ' Ξ ξ σ univ := by
  refine exists_isCircleHalf hP hσ (fun s => ?_) (fun s t y ht => ?_) (fun t y ht => ?_)
    fun k => Fin.elim0 (hL ▸ k)
  · rw [hr]
    rintro _ ⟨x, rfl⟩
    exact ⟨Θ s x, hτ.apply_eq s trivial⟩
  · rw [hn, ← hκ.apply_eq s trivial, ← hτ.apply_eq s trivial, h.apply_neck s t y ht, hn]
  · rw [hn, hκ.angle_eq trivial, hτ.angle_eq trivial, h.angle_neck t y ht]

/-- **The rotations of the halves with another filling.** -/
theorem IsFilling.exists_isCircleHalf {R' : TwistedHalf f A c} [Nonempty R'.toPiece] {s : P → ℍ[ℝ]}
    {w : W → ℍ[ℝ]} {O : Set W} {μ : W → P} {t : W → ℝ} {Φ : TorusEnd W.frame (Fin 2 → ℤˣ)}
    {τ : R.toPiece → P} {τ' : R'.toPiece → W} (h : IsFilling s w O μ t Φ τ τ') (hμ : InjOn μ O)
    (hR : R.IsCircleHalf g Θ ζ ρ η ℓ) {Ξ : ℝ → P → P} {ξ : P → ℂ}
    (hτ : IsCircleHom Θ ζ Ξ ξ τ univ) {Ψ : ℝ → W → W} {ψ : W → ℂ}
    (hW : IsCircleAction (𝓡 4) g Ψ ψ) (hΨ : IsCircleHom Ψ ψ Ξ ξ μ O) (hΦ : Φ.IsCircleEnd Ψ ψ ℓ) :
    ∃ Θ' ζ', R'.IsCircleHalf g Θ' ζ' ρ η ℓ ∧ IsCircleHom Θ' ζ' Ψ ψ τ' univ := by
  obtain ⟨a, ha, -, he⟩ := h.exists_time
  refine TwistedHalf.exists_isCircleHalf hW h.isPart_new (fun s x hx => ?_) (fun s t y ht => ?_)
    (fun t y ht => ?_) fun k => ⟨Φ, a + 2, by linarith, hΦ, he k⟩
  · rw [h.range_eq] at hx ⊢
    intro hsx
    have h1 := hΨ.mem (-s) hsx
    rw [hW.neg_apply] at h1
    obtain ⟨z, hz⟩ := hx h1
    exact ⟨Θ s z, by rw [hτ.apply_eq s trivial, hz, hΨ.apply_eq s h1]⟩
  · refine hμ (hΨ.mem s (h.neck_mem y ht)) (h.neck_mem _ ht) ?_
    rw [hΨ.apply_eq s (h.neck_mem y ht), h.map_neck y ht, ← hτ.apply_eq s trivial,
      hR.apply_neck s t y ht, h.map_neck _ ht]
  · rw [← hΨ.angle_eq (h.neck_mem y ht), h.map_neck y ht, hτ.angle_eq trivial, hR.angle_neck t y ht]

end TwistedHalf

/-- The region in the ring is invariant under the rotations. -/
theorem IsStrandMap.mul_mem_region {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) {a : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (u : Circle) {q : ℂ × ℂ} (hq : q ∈ h.region a hs) :
    (u * q.1, q.2) ∈ h.region a hs := by
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨(u * p.1, p.2), hp, Prod.ext (by simp [strandPoint, pointOver, mul_left_comm]) rfl⟩

end FurtherProofs.PropertyP
