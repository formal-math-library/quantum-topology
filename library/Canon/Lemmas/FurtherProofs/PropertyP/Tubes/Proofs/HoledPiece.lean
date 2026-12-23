/-
Tubes with a hole as parts of nets of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetLabels
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PlainHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledColumn
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledConstant
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledLimits
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledRegular

/-!
# Tubes with a hole in nets

An odd torus is removed from a tube between two halves of a net.  On the rest there are solutions of
the smallest index which do not extend to the torus.  Those with trivial ends are the constant paths
of the critical points, one for each of them.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isRegular`
* `FurtherProofs.PropertyP.NetPiece.exists_isHoledTube`: tubes with a hole as pieces of nets.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N M κ ϑ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MulAction (Fin 2 → ℤˣ) M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fintype κ]
  [Fintype ϑ] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {ht : IsTwist f.toFun pairTwist} {V : Set M}

namespace TwistedHalf.IsHoledTube

variable {o' : Manifold.Orientation (𝓡 3) N} {g : OrientedFrame o'}
  {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]} {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b}
  {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {K : Set M}

variable {T : NeckTerm f.isFrame κ} {δ : ℝ}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

/-- **General position** on a tube with a hole: the solutions of the smallest index are flat. -/
private theorem exists_isRegularData (h : R.IsTube f.toFun A c φ τ j)
    (ht' : IsTwist g.toFun pairTwist) (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hT : T.term.IsFlatSystem T.point T.level) (hTr : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV0 : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hKV : K ⊆ V)
    (Q : TwistedHalf (fun i y => -g.toFun i y) (fun y => -B y) b) {V' : Set N}
    (hV' : ∀ s y, φ s y ∈ V' ↔ y ∈ V) {S' : SliceTerm g.isFrame pairTwist}
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      T.term.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
      T.term.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
        (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y) {X : (ℤˣ → κ) → Fin 3 → N → ℍ[ℝ]}
    (hX : ∀ k (s : ℤˣ) i y, X k i (φ s y) = -((s : ℤ) : ℝ) • T.point (k s) i y)
    {l : (ℤˣ → κ) → ℝ} (hl : ∀ k, l k = T.level (k (-1)) - T.level (k 1)) :
    ∃ ε₀ > 0, ∀ {ε : ℝ} {H : TwistedHalf g.toFun B b} {i : H.toPiece → R.toPiece}
      [MeasurableSpace H.toPiece] [BorelSpace H.toPiece], 0 < ε → ε ≤ ε₀ →
      IsHoledTube f.toFun A c φ τ j K ε H i →
    ∃ (a : ℝ) (P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist), 0 < a ∧ 8 * ε ≤ a ∧ a ≤ 1 ∧
      IsHoledTerm T.term A τ j a i P ∧
      (∀ (r : ℝ≥0) (C : Insertions H.toPiece.frame (Fin 2 → ℤˣ)
        (Fin ([] : List (Place H.toPiece)).length) ϑ ℂ),
        (H.later r).IsRegularData S' V' X l 0 [] P C) ∧
      ∀ D k, IsSolution H.toPiece.isLocalFrameOn P D →
        IsAsymptotic pairTwist g.isFrame B H.neck D (X k) →
        2 * charge H.toPiece.isLocalFrameOn D + l k = 0 →
          ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0 := by
  obtain ⟨a₁, ha₁, h1⟩ := exists_forall_isSolution h hB hφ hT hTr.isLoopSum hV hVG hKV hSS' ht'
  obtain ⟨a₂, ha₂, h2⟩ := exists_forall_isRegularInsertion h hB hφ hT hTr.isLoopSum hV hV0 hVG hKV
    hSS' hSd hδ hK₀ hTr.level_eq Q
  obtain ⟨a, ha, haa₁, haa₂, ha1⟩ : ∃ a > 0, a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ 1 :=
    ⟨min a₁ (min a₂ 1), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨a / 8, by positivity, fun {ε H i} _ _ hε0 hε hH => ?_⟩
  replace hε : 8 * ε ≤ a := by linarith
  obtain ⟨P, hP, -, h3⟩ := hH.exists_isCountData (ϑ := ϑ) hB hTr.isLoopSum hV hVG hV' hSS' hSd hε0
    hε ha1
  have h4 : ∀ D k, IsSolution H.toPiece.isLocalFrameOn P D →
      IsAsymptotic pairTwist g.isFrame B H.neck D (X k) →
        1 ≤ 2 * charge H.toPiece.isLocalFrameOn D + l k ∨
          2 * charge H.toPiece.isLocalFrameOn D + l k = 0 ∧ T.level (k 1) = T.level (k (-1)) ∧
            ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0 := fun D k hD hDk => by
    rw [hl]
    rcases h1 a ha haa₁ hH hε P 0 hP (h3 0 default).isEndTerm D (X k) k hD hDk (hX k) with
      h5 | ⟨h5, h6, h7⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by rw [h5, h6]; ring, h5, h7⟩
  have h5 : ∀ D k, IsSolution H.toPiece.isLocalFrameOn P D →
      IsAsymptotic pairTwist g.isFrame B H.neck D (X k) →
        2 * charge H.toPiece.isLocalFrameOn D + l k = 0 → T.level (k 1) = T.level (k (-1)) ∧
          ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0 := fun D k hD hDk h5 =>
    (h4 D k hD hDk).elim (fun h6 => by linarith) fun h6 => h6.2
  have : IsEmpty (Fin ([] : List (Place H.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨a, P, ha, hε, ha1, hP, fun r C => ⟨h3 r C, ⟨(h3 r C).isAdmissible, isEmptyElim,
    fun y => ?_, fun {k D K y} hD hD' hDk _ => ?_⟩, fun {k b z} hb hz => ?_⟩, fun D k hD hDk h6 =>
      (h5 D k hD hDk h6).2⟩
  · rw [eq_empty_of_isEmpty {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ C.region i}, ncard_empty]
    exact Nat.card_pos
  · rw [Finset.eq_empty_of_isEmpty K, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    exact (h4 D k hD ((isAsymptotic_later (L := H) hD.isConnection r).1 hDk)).elim
      (zero_le_one.trans ·) fun h6 => h6.1.ge
  · obtain ⟨hD, hD', hDk, rfl, -⟩ := hz
    have hDk' := (isAsymptotic_later (L := H) hD.isConnection r).1 hDk
    obtain ⟨h6, h7⟩ := h5 _ k hD hDk' (by simpa using hb)
    exact h2 a ha haa₂ hH hε P hP C r V' (h3 r C) z.1 (X k) k hD hD' hDk' (hX k) h6 h7 z.2

variable [Nonempty κ]

/-- **Tubes with a hole**: the solutions with trivial ends are the constant paths of the critical
points. -/
theorem exists_isRegular (h : R.IsTube f.toFun A c φ τ j) (ht' : IsTwist g.toFun pairTwist)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hT : T.term.IsFlatSystem T.point T.level) (hTr : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV' : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hKV : K ⊆ V)
    (Q : TwistedHalf (fun i y => -g.toFun i y) (fun y => -B y) b) (r : ℝ≥0) :
    ∃ ε₀ > 0, ∀ {ε : ℝ} {H : TwistedHalf g.toFun B b} {i : H.toPiece → R.toPiece}
      [MeasurableSpace H.toPiece] [BorelSpace H.toPiece], 0 < ε → ε ≤ ε₀ →
      IsHoledTube f.toFun A c φ τ j K ε H i →
    ∃ (P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist)
      (C : Insertions H.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place H.toPiece)).length) ϑ ℂ)
      (Z : Type) (_ : Fintype Z) (k : Z → ℤˣ → κ)
      (z : Z → (Fin 4 → H.toPiece → ℍ[ℝ]) × (Fin ([] : List (Place H.toPiece)).length → H.toPiece))
      (ξ : Z → Fin 4 → H.toPiece → ℍ[ℝ]) (w : Z → N → ℍ[ℝ]) (e : κ → Z),
      (H.netPiece g.isFrame φ P C k z ξ w).IsRegular r (fun s => -s) (fun _ => T) V
        (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - H.degree δ) ∧ (∀ c, k (e c) = fun _ => c) ∧
      ∀ s, HasTrivialEnds H.toPiece.frame pairTwist H.time (z s).1 ↔ s ∈ range e := by
  classical
  have hneg (s : ℤˣ) : -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := by rw [Units.val_neg, Int.cast_neg]
  have hφV (s y) : φ s y ∈ ⋃ s, φ s '' V ↔ y ∈ V := by
    refine ⟨fun hy => ?_, fun hy => mem_iUnion.2 ⟨s, y, hy, rfl⟩⟩
    obtain ⟨s', y', hy, hy'⟩ := mem_iUnion.1 hy
    obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.1 (h.bijective_slices.1 (a₁ := ⟨s', y'⟩) (a₂ := ⟨s, y⟩) hy')
    exact eq_of_heq h1 ▸ hy
  obtain ⟨S, X, hS, hX, h1, h2, h3⟩ := NeckTerm.exists_copies (σ := fun s => -s) (ht₁ := ht')
    (T := fun _ => T) (fun s => by simpa only [hneg] using hφ s) h.bijective_slices fun _ => hTr
  have hSS := h1
  have hSd := h2
  have hXx := h3
  simp only [← hneg] at hSS hSd hXx
  obtain ⟨ε₀, hε₀, H'⟩ := exists_isRegularData (ϑ := ϑ) h ht' hB hφ hT hTr hK₀ hδ hV hV' hVG hKV Q
    hφV hSS hSd hXx (l := fun k => ∑ s, (((-s : ℤˣ) : ℤ) : ℝ) * T.level (k s)) fun k => by
      rw [UnitsInt.univ, Finset.sum_pair (by decide)]
      push_cast
      ring
  refine ⟨ε₀, hε₀, fun {ε H i} _ _ hε0 hε hH => ?_⟩
  obtain ⟨a, P, ha, haε, ha1, hP, hreg, hflat⟩ := H' hε0 hε hH
  -- the solutions of the smallest index
  have := hH.isTube.preconnectedSpace
  have := hH.preconnectedSpace
  have : IsEmpty (Fin ([] : List (Place H.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨Z, _, k, z, ξ, w, hZ⟩ := (hreg r default).exists_isSolutionFamily hX ht' fun U hU =>
    exists_one_lt_endTime_later (L := H) (fun y => ⟨Classical.arbitrary N, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial⟩) r hU
  have hz : ∀ s, ∃ b : ℝ, 2 * b + ∑ t : ℤˣ, (((-t : ℤˣ) : ℤ) : ℝ) * T.level (k s t) - 0 =
      2 * (Fintype.card (Fin ([] : List (Place H.toPiece)).length) : ℝ) ∧
      z s ∈ insertionsToward H.toPiece.isLocalFrameOn P g.isFrame B (H.later r).neck default
        (X (k s)) b := fun s => by
    obtain ⟨b, hb⟩ : ∃ b : ℝ, 2 * b + ∑ t : ℤˣ, (((-t : ℤˣ) : ℤ) : ℝ) * T.level (k s t) - 0 =
        2 * (Fintype.card (Fin ([] : List (Place H.toPiece)).length) : ℝ) :=
      ⟨-(∑ t : ℤˣ, (((-t : ℤˣ) : ℤ) : ℝ) * T.level (k s t)) / 2, by simp; ring⟩
    exact ⟨b, hb, (hZ.isSolutionSystem (k s) b hb).1 _ (Finset.mem_image_of_mem _ (by simp))⟩
  have hsol : ∀ s, IsConnection (𝓡 4) pairTwist (z s).1 ∧
      IsAsymptotic pairTwist g.isFrame B H.neck (z s).1 (X (k s)) ∧
        ∀ i k x, curvature H.toPiece.isLocalFrameOn (z s).1 i k x = 0 := fun s => by
    obtain ⟨b, hb, hD, -, hDk, rfl, -⟩ := hz s
    have hDk' := (isAsymptotic_later (L := H) hD.isConnection r).1 hDk
    exact ⟨hD.isConnection, hDk', hflat _ _ hD hDk' (by simpa using hb)⟩
  have hcongr : ∀ {s s'}, k s = k s' → IsGaugeEquivalent H.toPiece.frame pairTwist (z s).1
      (z s').1 → s = s' := fun {s s'} hs hss => by
    obtain ⟨b, hb, hs'⟩ := hz s
    obtain ⟨y, -, hy⟩ := (hZ.isSolutionSystem (k s) b hb).2 (z s) hs'
    exact hZ.injective hs ((hy (z s) ⟨Finset.mem_image_of_mem _ (by simp), .refl _, rfl⟩).trans
      (hy (z s') ⟨Finset.mem_image_of_mem _ (by simp [hs]), hss, Subsingleton.elim _ _⟩).symm)
  -- the constant paths
  have hE : ∀ c : κ, ∃ s, k s = (fun _ => c) ∧
      HasTrivialEnds H.toPiece.frame pairTwist H.time (z s).1 := fun c => by
    obtain ⟨D, hD, hDb, hDk, hDc, hDe⟩ :=
      hH.exists_isSolution (hg := g.isFrame) hB ht ha haε hP hT c (hXx fun _ => c)
    obtain ⟨y, ⟨hy, hy', -⟩, -⟩ := (hZ.isSolutionSystem (fun _ => c) 0 (by
      rw [UnitsInt.univ, Finset.sum_pair (by decide)]
      simp)).2 (D, isEmptyElim) ⟨hD, hDb, (isAsymptotic_later hD.isConnection r).2 hDk, hDc,
        isEmptyElim, Subsingleton.elim _ _⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨s, by simpa using hs, (hasTrivialEnds_congr hy' H.contMDiff_time.continuous).2 hDe⟩
  choose e he he' using hE
  have hu : ∑ s, SliceTerm.signFlow ht K₀ δ (-s) - H.degree δ = 0 := by
    rw [hH.degree_eq (by linarith) Q (ht := ht') (SliceTerm.injective_sliceOperator_copies
      (fun s => by simpa only [hneg] using hφ s) h.bijective_slices hδ),
      h.degree_eq hB hφ hT hTr.isLoopSum hV hVG hSS hSd hV' hδ hK₀ ht', sub_self]
  refine ⟨P, default, Z, _, k, z, ξ, w, e, ⟨S, X, ⟨h1, h2, h3⟩, ⟨ht', hS⟩, hX, hu ▸ hZ⟩, he,
    fun s => ⟨fun hs => ?_, ?_⟩⟩
  · have h4 := hsol (e (k s 1))
    obtain ⟨h5, h6⟩ := hH.isGaugeEquivalent_of_hasTrivialEnds ht hφ hT (hsol s).1 h4.1 (hsol s).2.2
      h4.2.2 hs (he' _) (hsol s).2.1 h4.2.1 (hXx _) (hXx _)
    have h7 : k s = k (e (k s 1)) := funext fun t => by
      rw [he]
      rcases Int.units_eq_one_or t with rfl | rfl
      exacts [rfl, h5.symm]
    exact ⟨_, (hcongr h7 (h6 (congrFun h7 1))).symm⟩
  · rintro ⟨c, rfl⟩
    exact he' c

end TwistedHalf.IsHoledTube

variable [Nonempty κ] {T : NeckTerm f.isFrame κ} {δ : ℝ}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

/-- **Tubes with a hole as pieces of nets**: the solutions with trivial ends are the constant paths
of the critical points. -/
theorem NetPiece.exists_isHoledTube (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (hT : T.term.IsFlatSystem T.point T.level) (hTr : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (C : TorusColumn (𝓡 3) M (Fin 2 → ℤˣ)) (hC : ∀ x, C.coord x ∈ V)
    (hCc : ∀ x r, c (C.coord (x + Pi.single 1 r)) = c (C.coord x)) (r : ℝ≥0) :
    ∃ (q : NetPiece ϑ M ℤˣ κ) (z : κ → q.solutions),
      q.HasEnds f.toFun (fun s => -s) (fun _ => A) (fun _ => c) ∧ q.half.toPiece.IsConnected ∧
      0 < q.half.card ∧ q.places = [] ∧ q.IsRegular r (fun s => -s) (fun _ => T) V
        (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - q.half.degree δ) ∧
      (∀ k, q.point (z k) = fun _ => k) ∧
        ∀ v, HasTrivialEnds q.half.toPiece.frame pairTwist q.half.time (q.value v).1 ↔
          v ∈ range z := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hb : Bijective fun z : ℤˣ × M => Sheets.mk z.1 z.2 :=
    ⟨fun _ _ hz => Prod.ext (congrArg Sheets.index hz) (congrArg Sheets.proj hz),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
  have hφ := isFrameEmbedding_sheetsMk (f := f.toFun) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    fun s : ℤˣ => -s
  have ht₁ : IsTwist (sheetsFrame (fun s : ℤˣ => -s) f.toFun) pairTwist := isTwist_sheetsFrame ht
  obtain ⟨o₁, g, hg⟩ := exists_orientedFrame
    (isLocalFrameOn_sheetsFrame (ε := fun s : ℤˣ => -s) f.isFrame)
  rw [← hg] at hφ ht₁
  have hφ' : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (Sheets.mk s) := fun s => by
    simpa only [hneg] using hφ s
  obtain ⟨R, τ, j, h⟩ := TwistedHalf.exists_isTube (g := g.toFun)
    (B := sheetsTurn (fun s : ℤˣ => -s) A) (b := fun y => c (Sheets.proj y)) (by simp) f.isFrame ht
    hA hA' hAg hc hc' hcg hφ' hb (fun s y => by rw [hneg]; rfl) fun s y => rfl
  obtain ⟨Q, -⟩ := TwistedHalf.exists_isTube (g := fun i y => -g.toFun i y)
    (B := fun y => -sheetsTurn (fun s : ℤˣ => -s) A y) (b := fun y => c (Sheets.proj y)) (by simp)
    f.isFrame ht hA hA' hAg hc hc' hcg (φ := fun s => Sheets.mk (-s))
    (fun s => by simpa using (hφ (-s)).neg)
    (hb.comp ((Equiv.neg ℤˣ).prodCongr (Equiv.refl M)).bijective)
    (fun s y => (congrArg (fun t : ℤˣ => -(((t : ℤ) : ℝ) • A y)) (neg_neg s)).trans
      (neg_smul _ _).symm) fun s y => rfl
  let _ : MeasurableSpace R.toPiece := borel _
  have : BorelSpace R.toPiece := ⟨rfl⟩
  let _ : MeasurableSpace (Sheets ℤˣ M) := borel _
  have : BorelSpace (Sheets ℤˣ M) := ⟨rfl⟩
  have : Nonempty (Sheets ℤˣ M) := ⟨Sheets.mk 1 (Classical.arbitrary M)⟩
  obtain ⟨ε₀, hε₀, H⟩ := TwistedHalf.IsHoledTube.exists_isRegular (ϑ := ϑ) h ht₁
    (fun s y => by rw [hneg]; rfl) hφ' hT hTr hK₀ hδ hV ⟨_, hC 0⟩ hVG
    (K := C.coord '' {x | |x 0| ≤ 2}) (image_subset_iff.2 fun x _ => hC x) Q r
  have hε : 0 < min ε₀ 2 := lt_min hε₀ two_pos
  obtain ⟨L, k, hL⟩ := h.exists_isHoledTube C one_ne_zero hCc hε (min_le_right _ _)
  let _ : MeasurableSpace L.toPiece := borel _
  have : BorelSpace L.toPiece := ⟨rfl⟩
  obtain ⟨P, C', Z, _, p, z, ξ, w, e, h1, h2, h3⟩ := H hε (min_le_left _ _)
    { hL with
      isClosed := C.isClosed_image 2
      smul_mem := fun g y => C.smul_mem_image g
      exists_isHoled := by
        obtain ⟨m, χ, ψ, hχ, hχc, hH, hχC⟩ := hL.exists_isHoled
        refine ⟨m, χ, ψ, hχ, hχc, hH, fun x => ⟨(hχC x).1, ?_⟩⟩
        obtain ⟨y, hy, hyx⟩ := (hχC x).2
        exact ⟨y, (show |y 0| ≤ _ from hy).trans (min_le_right _ _), hyx⟩ }
  have := hL.isTube.preconnectedSpace
  have := hL.preconnectedSpace
  exact ⟨L.netPiece g.isFrame Sheets.mk P C' p z ξ w, e, ⟨hφ, hb, fun s y => rfl, fun s y => rfl⟩,
    fun U hU _ hU' => hU.eq_univ hU', hL.card_eq.symm ▸ one_pos, rfl, h1, h2, h3⟩

end FurtherProofs.PropertyP
