/-
Data without insertions on a tube with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledTube

/-!
# Data on a tube with a hole

On a tube without an odd torus a term of the connections on the slices, which is switched off near
the torus, is a perturbation from which the solutions on unions with the half are counted.  Off the
torus it is the same term as on the whole tube.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTerm S A τ j a i P`: the term on the rest.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_hasSides`: both sides of the half.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isCountData`: the data.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M] [Nonempty N]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {K : Set M} {ε : ℝ} {H : TwistedHalf g B b}
  {i : H.toPiece → R.toPiece}

/-- The perturbation `P` on a tube with a hole is the term `S` of the connections on the slices,
which is switched off in a short interval of times: it is the restriction of the same term on the
whole tube. -/
structure IsHoledTerm [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] [MeasurableSpace H.toPiece] [BorelSpace H.toPiece]
    {hf : IsLocalFrameOn J E' ∞ f univ} (S : SliceTerm hf pairTwist)
    (A : M → Matrix (Fin 4) (Fin 4) ℝ) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × M) R.toPiece) (a : ℝ) (i : H.toPiece → R.toPiece)
    (P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist) : Prop where
  exists_isProductTerm : ∃ Q : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist,
    Q.IsProductTerm S A j (gapCut a) ∧
    (∀ D X, IsConnection (𝓡 4) pairTwist D → IsConnection (𝓡 4) pairTwist X →
      (∀ k x, a / 2 ≤ |τ (i x)| → X k (i x) = D k x) → ∀ k x, P.toFun D k x = Q.toFun X k (i x)) ∧
    ∀ D d X u, IsConnection (𝓡 4) pairTwist D → IsConnection (𝓡 4) pairTwist X →
      IsConnection (𝓡 4) pairTwist d → IsConnection (𝓡 4) pairTwist u →
      (∀ k x, a / 2 ≤ |τ (i x)| → X k (i x) = D k x ∧ u k (i x) = d k x) →
        ∀ k x, P.deriv D d k x = Q.deriv X u k (i x)

namespace IsHoledTube

variable (h : IsHoledTube f A c φ τ j K ε H i)
include h

/-- **Both sides** of the half are those of the tube. -/
theorem exists_hasSides [Nonempty M] (hε : ε ≤ 4) :
    ∃ n, H.HasSides f A φ (fun x => τ (i x)) n ε 4 ∧ ∀ p : ℝ × M, ε < |p.1| → i (n p) = j p := by
  obtain ⟨n, hn, hn'⟩ := h.exists_isProductPart
  obtain ⟨m, χ, ψ, -, -, hH, hK⟩ := h.exists_isHoled
  have h0 := h.isTube.isProductPart
  refine ⟨n, ⟨hn, h0.contMDiff_time.comp h.isPart.contMDiff, fun k x => ?_, h.isTube.exists_eq,
    fun k t y ht => h.isPart.injective ?_, fun x y hxy => ?_, fun x hx => ?_⟩, hn'⟩
  · rw [h.isPart.map_smul, h0.time_smul_line]
  · rw [hH.apply_neck _ _ ht, later_neck, h.isTube.neck_eq k _ y (by positivity),
      hn' _ (lt_abs_units_mul _ (by linarith)), Units.val_neg, Int.cast_neg, NNReal.coe_zero]
    congr 3
    ring
  · rw [hH.neckTime_eq, hH.neckTime_eq]
    refine congrArg (fun t => lateTime (t - _)) ?_
    rw [h.isTube.neckTime_eq, h.isTube.neckTime_eq, hxy]
  · obtain ⟨p, rfl⟩ := hH.mem_range_end x hx
    rw [hH.apply_end]
    exact (hK _).1

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold J M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hg : IsLocalFrameOn J E' ∞ g univ}
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] {S : SliceTerm hf pairTwist}
  {S' : SliceTerm hg pairTwist} {ht : IsTwist f pairTwist} {V : Set M} {V' : Set N} {a : ℝ}
  {ϑ : Type}

/-- **Data without insertions on a tube with a hole.** -/
theorem exists_isCountData (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hS : S.IsLoopSum ht V) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hV' : ∀ s y, φ s y ∈ V' ↔ y ∈ V)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
      S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
        (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
    (hε : 0 < ε) (ha : 8 * ε ≤ a) (ha1 : a ≤ 1) :
    ∃ P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist, IsHoledTerm S A τ j a i P ∧
      P.IsLocalOver (fun x => τ (i x)) ∧ ∀ (d : ℝ≥0) (C : Insertions H.toPiece.frame (Fin 2 → ℤˣ)
        (Fin ([] : List (Place H.toPiece)).length) ϑ ℂ), (H.later d).IsCountData S' V' [] P C := by
  have h0 := h.isTube.isProductPart
  have := h.isTube.locallyConnectedSpace
  obtain ⟨n, hn, hn'⟩ := h.exists_hasSides (by linarith)
  obtain ⟨P, hP, hPs⟩ := hn.isProductPart.exists_isSideTerm hn.contMDiff_time hn.time_smul
    H.toPiece.isLocalFrameOn H.toPiece.isTwist hS hε ha ha1
  have ha0 : 0 < a := by linarith
  have hM : ∀ (g : Fin 2 → ℤˣ) (y : M), g • y ∈ connectedComponent y := fun g y => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨Q, hQ, -⟩ := h.isTube.exists_isCountData (ϑ := ϑ) hB hS hV hVG hV' hM hSS' hSd ha0 ha1
  -- the terms agree
  have key : ∀ (x : H.toPiece) {p q : Fin 3 → ℍ[ℝ]} {F G : Fin 3 → M → ℍ[ℝ]},
      (|τ (i x)| ≤ ε → ∀ k, p k = 0) → (∀ y, ε < |τ (i x)| → n (τ (i x), y) = x → ∀ l,
        ∑ k, selfDualTurn (A y) l k • p k = gapCut a (τ (i x)) • F l y) →
      (∀ y, j (τ (i x), y) = i x → ∀ l,
        ∑ k, selfDualTurn (A y) l k • q k = gapCut a (τ (i x)) • G l y) →
      (a / 2 ≤ |τ (i x)| → F = G) → ∀ k, p k = q k := fun x {p q F G} h1 h2 h3 h4 k => by
    obtain ⟨y, hy⟩ := h0.exists_eq (mem_univ (τ (i x)))
    refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (h0.turn_mem y)
      (w := fun k => p k - q k) fun l => ?_) k)
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [h3 y hy l]
    rcases le_or_gt |τ (i x)| ε with h5 | h5
    · simp only [h1 h5, smul_zero, Finset.sum_const_zero,
        gapCut_eq_zero ha0 (h5.trans (by linarith)), zero_smul, sub_zero]
    rw [h2 y h5 (h.isPart.injective ((hn' (_, y) h5).trans hy)) l]
    rcases le_or_gt (a / 2) |τ (i x)| with h6 | h6
    · rw [h4 h6, sub_self]
    · rw [gapCut_eq_zero ha0 h6.le, zero_smul, zero_smul, sub_self]
  have hsl : ∀ {D : Fin 4 → H.toPiece → ℍ[ℝ]} {X : Fin 4 → R.toPiece → ℍ[ℝ]},
      (∀ k x, a / 2 ≤ |τ (i x)| → X k (i x) = D k x) → ∀ {t}, a / 2 ≤ |t| →
        sliceForm A n D t = sliceForm A j X t := fun {D X} hX {t} ht => funext₂ fun l y => by
    have h1 : ε < |t| := by linarith
    have h2 : ∀ k, D k (n (t, y)) = X k (j (t, y)) := fun k => by
      rw [← hn' _ h1]
      refine (hX k _ ?_).symm
      rwa [hn' _ h1, h0.height _ (mem_univ _)]
    simp only [sliceForm, productForm, h2]
  refine ⟨P, ⟨Q, hQ, fun D X hD hX hDX k x => ?_, fun D d X u hD hX hd hu hDX k x => ?_⟩,
    hP.isLocalOver, fun d C => (hn.later d).isCountData hB hS hV hVG hV' hM hSS' hSd hε.le
      (by linarith) (by linarith [d.2]) hP hPs ?_ C⟩
  · refine key x (p := fun k => P.toFun D k x) (q := fun k => Q.toFun X k (i x))
      (fun h1 k => P.eq_zero k fun hx => hPs.subset hx (.inl (by linarith))) (fun y hy hyx l => ?_)
      (fun y hy l => ?_) (fun h1 => congrArg S.toFun (hsl hDX h1)) k
    · have h2 := hP.toFun_eq l y hD hy
      rwa [hyx] at h2
    · have h2 := hQ.toFun_eq (τ (i x)) l y hX
      rwa [hy] at h2
  · refine key x (p := fun k => P.deriv D d k x) (q := fun k => Q.deriv X u k (i x)) (fun h1 k =>
      Perturbation.deriv_eq_zero_of_majorant hD hd (hP.majorant_eq_zero _ _ h1) k)
        (fun y hy hyx l => ?_) (fun y hy l => ?_)
          (fun h1 => congrArg₂ S.deriv (hsl (fun k x hx => (hDX k x hx).1) h1)
            (hsl (fun k x hx => (hDX k x hx).2) h1)) k
    · have h2 := hP.deriv_eq l y hD hd hy
      rwa [hyx] at h2
    · have h2 := hQ.deriv_eq (τ (i x)) l y hX hu
      rwa [hy] at h2
  · intro x
    have := h.isTube.preconnectedSpace
    have := h.preconnectedSpace
    have h1 := h0.isPreconnected_inter (half_pos ha0) (V := V) (i x)
    rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ] at h1 ⊢
    convert h.isPreconnected_preimage h1 fun x hx _ => .inl (by linarith) using 1
    ext x
    refine or_congr_right' fun hx => ?_
    have h2 : ε < |τ (i x)| := by linarith
    conv_rhs => rw [← hn.isProductPart.apply_symm_side h2, hn' _ h2, h0.symm_apply_line]

end IsHoledTube

end FurtherProofs.PropertyP.TwistedHalf
