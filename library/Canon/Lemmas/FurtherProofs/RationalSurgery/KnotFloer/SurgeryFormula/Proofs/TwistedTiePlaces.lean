/-
The places of the components of the generators of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedWindows

/-!
# Places of components

A component of a generator of the lower circles and one of the three upper families is at a level
of a band, below the height `7 / 8`, or on the meridian's curve at a place between the windows.
Two tuples on the lower circles whose angles lie in the same windows of a far picture have their
components at the same places.  A tuple of one family that is one of another with it has the
common points componentwise.

## Main definitions

* `KnotFloer.SurgeryFormula.IsAtPlace`: a point at a level or a place.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isAtPlace_crossingParam`: crossings.
* `KnotFloer.SurgeryFormula.IsFarPicture.places_eq`: same windows, same places.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {η : ℝ} {P : Type*} {X : P → ℝ → ℝ}

/-- *A point at a place* of the band `j`: over an angle below the height `7 / 8`, or, for the
meridian, at a place between the windows. -/
def IsAtPlace (T : Knot.Tube K) (ι : S → Y) (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ)
    (σ : ℝ × ℝ → ℝ) (η : ℝ) (X : P → ℝ → ℝ) (j : Fin (t + 1)) (y : S) : Circle ⊕ P → Prop
  | .inl w => ∃ s θ, Circle.exp s = w ∧ |θ| ≤ 7 / 8 ∧ y = F.band j (s, θ)
  | .inr p => j = F.μ ∧ ∃ u, |u| ≤ η / 2 ∧
      ι y = torusPoint T (X p u) (gapAngle a₀ δ₀ σ (F.s₀ + u) (X p u))

variable {T : Knot.Tube K}

/-- A point of a core is at its angle. -/
theorem isAtPlace_core (j : Fin (t + 1)) (w : Circle) :
    IsAtPlace T ι F a₀ δ₀ σ η X j (F.core j w) (.inl w) := by
  obtain ⟨s, hs, hp⟩ := F.exists_core_eq j w
  exact ⟨s, 0, hs.symm, by norm_num, hp⟩

/-- So is one of a wave or of a translate. -/
theorem isAtPlace_wave {φ : ℝ} {γ δ : Circle → S} {j : Fin (t + 1)} (hj : j ≠ F.μ) (w : Circle) :
    IsAtPlace T ι F a₀ δ₀ σ η X j (shiftedFamily F φ γ j w) (.inl w) ∧
      IsAtPlace T ι F a₀ δ₀ σ η X j (fractionalFamily F δ j w) (.inl w) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  exact ⟨⟨s, shiftHeight φ s, rfl, ((shiftHeight_spec φ).2.2 s).trans (by norm_num),
      shiftedFamily_exp φ γ hj s⟩,
    ⟨s, translateHeight s, rfl, (translateHeight_spec.2.2 s).trans (by norm_num),
      fractionalFamily_exp δ hj s⟩⟩

/-- **A crossing is at its place.** -/
theorem IsFractionalSystem.isAtPlace_crossingParam {φT : Fin t → E3 → Y} {q : ℕ} {N : ℤ}
    {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) {c : P → Fin (t + 1)}
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η c X) (hb : ∀ r : Fin q, |b - F.s₀ + ε * (r : ℕ)| ≤ η / 2)
    (z : Crossing F L q P) :
    IsAtPlace T ι F a₀ δ₀ σ η X F.μ (γ (crossingParam F a₀ δ₀ q N ε b L X z))
      (crossingPlace z) := by
  rcases z with ⟨⟨w, j, θ⟩, hθ, -, hl⟩ | ⟨p, r⟩
  · refine ⟨coreLevel F.s₀ w, θ, exp_coreLevel F.s₀ w, hθ.le.trans (by norm_num), ?_⟩
    rw [crossingParam, D.apply_strandParam _ hθ.le]
    simp only at hl ⊢
    rw [hl]
  · exact ⟨rfl, _, hb r, D.apply_gapParam r (hX.mem _ _ (hb r))⟩

namespace IsTwistedSystem

variable [RiemannSurface S] {φT : Fin t → E3 → Y} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c φ : ℝ}
  {γ δ : Circle → S} (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) [NeZero m]

include D

omit [RiemannSurface S] in
/-- The matched crossing is at the same place. -/
theorem crossingPlace_twistCrossing_inl
    (z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P) :
    crossingPlace (D.twistCrossing (.inl z)) = crossingPlace z := by
  rcases z with z | z <;> rfl

omit [RiemannSurface S] in
/-- A crossing of the descent is at its point of the meridian. -/
theorem crossingPlace_twistCrossing_inr (z : (CoreCrossing F × Fin q) × ZMod m) :
    crossingPlace (D.twistCrossing (P := P) (.inr z)) = .inl z.1.1.1 := rfl

end IsTwistedSystem

variable {φT : Fin t → E3 → Y} {e : ℕ} {cs : Fin e → Circle → S} {Q K' C : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {qf : S → ZMod 4 → S} {zs : Finset S} {p₀ : S} {R : Set ℝ} {c : P → Fin (t + 1)}

/-- **Tuples in the same windows are at the same places.** -/
theorem IsFarPicture.places_eq (Pf : IsFarPicture F cs Q K' C circ lo hi ch qf zs p₀ R)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η c X) (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (G : IsFarGap T φT ι F σ (K' ∪ C) R η) (hι : Topology.IsEmbedding ι)
    {A B : Fin (t + 1) → S} {πA πB : Fin (t + 1) → Circle ⊕ P} {sA sB : Fin (t + 1) → ℝ}
    (hA : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (sA k))) =
      SymmetricProductSpace.mk A)
    (hB : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (sB k))) =
      SymmetricProductSpace.mk B)
    (hpA : ∀ j, IsAtPlace T ι F a₀ δ₀ σ η X j (A j) (πA j))
    (hpB : ∀ j, IsAtPlace T ι F a₀ δ₀ σ η X j (B j) (πB j))
    (hwin : SameWindows (circleSet F.lower ∩ circleSet cs) circ lo hi sA sB) : πA = πB := by
  obtain ⟨eA, heA⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hA
  obtain ⟨eB, heB⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hB
  funext j
  obtain ⟨j', hj'⟩ := eB.surjective (eA j)
  have hAj : A j = F.lower (eA j) (Circle.exp (sA (eA j))) := congrFun heA j
  have hBj : B j' = F.lower (eA j) (Circle.exp (sB (eA j))) := by
    rw [← hj']
    exact congrFun heB j'
  have h1 := hpA j
  have h2 := hpB j'
  rw [hAj] at h1
  rw [hBj] at h2
  have hw : ∀ r ∈ circleSet F.lower ∩ circleSet cs, circ r = eA j →
      HS.windowCount (lo r) (hi r) (sA (eA j)) = HS.windowCount (lo r) (hi r) (sB (eA j)) :=
    fun r hr hc => by rw [← hc]; exact hwin r hr
  rcases hπA : πA j with w | p <;> rcases hπB : πB j' with w' | p' <;>
    rw [hπA] at h1 <;> rw [hπB] at h2
  · obtain ⟨s, θ, rfl, hθ, hy⟩ := h1
    obtain ⟨s', θ', rfl, hθ', hy'⟩ := h2
    obtain ⟨rfl, k, hk⟩ := Pf.level_of_sameWindows hθ hθ' hy hy' hw
    rw [hπB]
    exact congrArg Sum.inl (Circle.exp_eq_exp.2 ⟨k, by linarith⟩)
  · obtain ⟨s, θ, rfl, hθ, hy⟩ := h1
    obtain ⟨-, u, hu, hy'⟩ := h2
    exact (Pf.level_place_of_sameWindows hX W G hι hθ hu hy hy' hw).elim
  · obtain ⟨-, u, hu, hy⟩ := h1
    obtain ⟨s', θ', rfl, hθ', hy'⟩ := h2
    exact (Pf.level_place_of_sameWindows hX W G hι hθ' hu hy' hy fun r hr hc =>
      (hw r hr hc).symm).elim
  · obtain ⟨rfl, u, hu, hy⟩ := h1
    obtain ⟨rfl, u', hu', hy'⟩ := h2
    obtain rfl := Pf.place_of_sameWindows hX W G hι hu hu' hy hy' hw
    rw [hπB]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
