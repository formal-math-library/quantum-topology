/-
Flat solutions on a tube with a hole are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.LinearizedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatRegular
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CountHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledBound
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledConstant
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.HoledSolutions

/-!
# Regular solutions on a tube with a hole

An odd torus is removed from a tube, and the perturbation is a term of the connections on the
slices, up to a short gap.  Then the flat solutions are regular: the kernel of the linearised
equation consists of closed and coclosed forms, which vanish, and the index is zero.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_forall_isRegularInsertion`
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoledTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {o' : Manifold.Orientation (𝓡 3) N}
  {g : OrientedFrame o'} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {K : Set M}
  {κ : Type*} [Finite κ] {S : SliceTerm f.isFrame pairTwist} {x : κ → Form M} {m : κ → ℝ}

variable [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] {ht : IsTwist f.toFun pairTwist}
  {S' : SliceTerm g.isFrame pairTwist} {V : Set M} {δ : ℝ}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  (h : R.IsTube f.toFun A c φ τ j) (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
  (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
  (hS : S.IsFlatSystem x m) (hSl : S.IsLoopSum ht V) (hV : IsOpen V) (hV0 : V.Nonempty)
  (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hKV : K ⊆ V)
  (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
    S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
  (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
    S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
      (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
  (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
    f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
  (hK₀ : K₀ ∈ symmOps _) (hm : ∀ k, m k = S.level ht K₀ (hS.isCritical k).1)
  (Q : TwistedHalf (fun i y => -g.toFun i y) (fun y => -B y) b)

section

variable {ε : ℝ} {H : TwistedHalf g.toFun B b} {i : H.toPiece → R.toPiece}
  [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] (hH : IsHoledTube f.toFun A c φ τ j K ε H i)
  {P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist} {ϑ : Type}
  {C : Insertions H.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place H.toPiece)).length) ϑ ℂ}
  {r : ℝ≥0} {V' : Set N} (hC : (H.later r).IsCountData S' V' [] P C)
  {D : Fin 4 → H.toPiece → ℍ[ℝ]} {Y : Fin 3 → N → ℍ[ℝ]} {k : ℤˣ → κ}
  (hD : IsSolution H.toPiece.isLocalFrameOn P D) (hDb : ∃ K, ∀ i x, ‖D i x‖ ≤ K)
  (hDY : IsAsymptotic pairTwist g.isFrame B H.neck D Y)
  (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y)
  (hF : ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0)
  {T : TwistedJets (twistForm pairTwist) imaginaryForms H.toPiece.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume H.toPiece.frame)}
  (hT : IsLinearization H.toPiece.isLocalFrameOn P D T)

include h hB hφ hSl hV hV0 hVG hSS' hSd hδ hK₀ hm Q hH hC hD hDb hDY hY hF hT in
/-- The index of the linearised equation at a flat solution. -/
private theorem isFredholm_index (hε : ε ≤ 2) (hk : m (k 1) = m (k (-1))) :
    ContinuousLinearMap.IsFredholm T ∧ T.toLinearMap.index = 0 := by
  have ht' := isTwist_of_isFrameEmbedding hφ h.exists_eq ht
  obtain ⟨P', π, hP'⟩ := hS.isHolonomyGradient.exists_gradient_eq
  obtain ⟨X, hX, hXx⟩ := h.exists_isQuietSystem hφ hS hSl hSS' hV0
  obtain rfl : Y = X k := funext₂ fun i z => by
    obtain ⟨s, y, rfl⟩ := h.exists_eq z
    rw [hY, hXx]
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hφ' : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s) := fun s => by
    simpa only [hneg] using hφ s
  have hδ' := SliceTerm.injective_sliceOperator_copies (ht₁ := ht') hφ' h.bijective_slices hδ
  obtain ⟨r₁, h1⟩ := hC.exists_hasDomain
  obtain ⟨r₂, U, n, -, h2⟩ := hC.exists_isSlicedBy
  obtain ⟨h3, h4⟩ := SliceTerm.sum_level_copies (T := fun _ => S) (ε := fun s => -s) (S₁ := S')
    (ht₁ := ht') hφ' h.bijective_slices (fun D b s i y => by rw [hSd]; simp only [hneg])
    (fun s i y => (hXx k s i y).trans (by rw [hneg])) (hX.isCritical k).1
    (hx := fun s => (hS.isCritical (k s)).1) (fun s => SliceTerm.injective_of_isRegular (P := P')
      (π := π) ht (hS.isCritical (k s)).1 (fun b hb => SliceTerm.gradientDeriv_eq hP'
        (hS.isCritical (k s)).1 hb) (hS.isRegular (k s))) hδ hK₀
  obtain ⟨h5, h6⟩ := (H.later r).index_eq_degree_add hδ' hX hC.isEndTerm (r := max r₁ r₂)
    (fun u v huv => h1 u v fun y hy => huv (le_trans (α := ℝ) hy (le_max_left _ _)))
    (fun y hy => (h2.le_of_mem y hy).trans (le_max_right _ _)) hD hDb
    ((isAsymptotic_later hD.isConnection r).2 hDY) h3 hT
  have : Nonempty κ := ⟨k 1⟩
  have h7 : charge H.toPiece.isLocalFrameOn D = 0 := by simp [charge, chargeDensity, hF]
  have h8 : ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * S.level ht K₀ (hS.isCritical (k s)).1 = 0 := by
    rw [UnitsInt.univ, Finset.sum_pair (by decide), ← hm, ← hm, hk]
    simp
  have h9 : ((H.later r).degree δ : ℝ) = ∑ s, SliceTerm.signFlow ht K₀ δ (-s) := by
    rw [H.degree_later hδ' r, hH.degree_eq (ht := ht') hε Q hδ']
    exact h.degree_eq hB hφ hS hSl hV hVG hSS' hSd hV0 hδ hK₀ ht'
  have h10 : ∀ {i a b c s e : ℝ}, i = a + 2 * b + c → a = s → b = 0 → e = c + s → e = 0 → i = 0 :=
    fun h1 h2 h3 h4 h5 => by linarith
  exact ⟨h5, Int.cast_eq_zero.1 (h10 h6 h9 h7 h4 h8)⟩

include h hφ hS hSl hV hV0 hVG hKV hSS' hH hC hD hDb hDY hY hF hT in
/-- The kernel of the linearised equation at a flat solution. -/
private theorem injective_linearization {D' : Fin 4 → H.toPiece → ℍ[ℝ]} {Y' : Fin 3 → N → ℍ[ℝ]}
    (hD' : IsSolution H.toPiece.isLocalFrameOn P D') (hDb' : ∃ K, ∀ i x, ‖D' i x‖ ≤ K)
    (hDY' : IsAsymptotic pairTwist g.isFrame B H.neck D' Y')
    (hY' : ∀ (s : ℤˣ) i y, Y' i (φ s y) = -((s : ℤ) : ℝ) • x (k 1) i y)
    (hF' : ∀ i j x, curvature H.toPiece.isLocalFrameOn D' i j x = 0)
    (hDe' : HasTrivialEnds H.toPiece.frame pairTwist H.time D') {a C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hCB : ∀ A w, S.IsCritical A → IsConnection (𝓡 3) pairTwist w →
      l2Inner f (S.deriv A w) (S.deriv A w) ≤ C₀ * ∫ y, ∑ i,
        ‖covExtDeriv f.isFrame A w (i + 1) (i + 2) y + S.deriv A w i y‖ ^ 2 ∂frameVolume f.toFun)
    (haC : 32 * a * (2 * C₀ + 3 * ((4 * S.majorant.bound) ^ 2 + 1)) ≤ 1) (ha : 0 < a)
    (hε : 8 * ε ≤ a) (ha1 : a ≤ 1) (hP : IsHoledTerm S A τ j a i P) : Injective T := by
  have ht' := isTwist_of_isFrameEmbedding hφ h.exists_eq ht
  have he := H.toPiece.isLocalFrameOn
  have htH := H.toPiece.isTwist
  have := hH.preconnectedSpace
  obtain ⟨N₀, hN₀⟩ := H.exists_structureFunction_le
  obtain ⟨X, hX, -⟩ := h.exists_isQuietSystem hφ hS hSl hSS' hV0
  have hmem : ∀ {D : Fin 4 → H.toPiece → ℍ[ℝ]}, IsConnection (𝓡 4) pairTwist D →
      (∃ K, ∀ i x, ‖D i x‖ ≤ K) →
        MemLp (deformationPotential he D) ∞ (frameVolume H.toPiece.frame) := fun hD hD' =>
    hD'.elim fun K hK => memLp_top_deformationPotential (fun i => (hD i).1.continuous) hN₀ hK
  obtain ⟨C₂, hgap⟩ := (hC.isQuietHalf ht' hX fun U hU => exists_one_lt_endTime_later (L := H)
    (fun y => ⟨Classical.arbitrary N, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial⟩) r hU).exists_hasGap hD'
  obtain ⟨u, hu⟩ := hH.exists_isDoubleGauge hφ ht hD.isConnection hF hDY
    (fun s => (hS.isCritical (k s)).1) hY f.isFrame hD'.isConnection hF' hDY'
      (fun _ => (hS.isCritical (k 1)).1) hY' (s := 1) rfl
  refine (injective_iff_map_eq_zero T).2 fun J hJ => hu.eq_zero_of_deformationOperator htH
    (hA := hD.isConnection) (hB := hD'.isConnection) (hm := hmem hD.isConnection hDb)
      (hm' := hmem hD'.isConnection hDb') hDb hDb' (fun J hJ => ?_)
        (hT.deformationOperator_eq_zero_of_le htH H.isExhaustion (C := 24 * (1 + 2 * C₀))
          (by positivity) (fun w hw hwc => hH.integral_deriv_le hSl hV hVG hKV ha hε ha1 hP hC₀ hCB
            haC hD.isConnection hF (fun l x => ?_) hw hwc) hJ)
  · obtain ⟨v, hv, hv1, hv2⟩ := exists_isSmoothJet_of_flat H.isExhaustion hF' hN₀ htH hDb' hJ
    obtain rfl : v = 0 := hH.eq_zero_of_closed_of_coclosed hφ ht hD'.isConnection hF' hDY'
      (fun _ => (hS.isCritical (k 1)).1) hY' f.isFrame hDe' (s := 1)
        (hS.isGaugeEquivalent_conj (k 1)) hDb' hgap hv hv1 hv2
    exact hv.jet_eq (.zero _ _ he)
  · have h1 := hD.selfDualCurvature_add l x
    rwa [selfDualCurvature, selfDual, hF, hF, add_zero, zero_add] at h1

end

include h hB hφ hSl hV hV0 hVG hKV hSS' hSd hδ hK₀ hm Q in
/-- **Flat solutions on a tube with a hole are regular.** -/
theorem exists_forall_isRegularInsertion :
    ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ {ε : ℝ} {H : TwistedHalf g.toFun B b}
      {i : H.toPiece → R.toPiece} [MeasurableSpace H.toPiece] [BorelSpace H.toPiece],
      IsHoledTube f.toFun A c φ τ j K ε H i → 8 * ε ≤ a →
      ∀ P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist, IsHoledTerm S A τ j a i P →
      ∀ {ϑ : Type} [Fintype ϑ] (C : Insertions H.toPiece.frame (Fin 2 → ℤˣ)
        (Fin ([] : List (Place H.toPiece)).length) ϑ ℂ) (r : ℝ≥0) (V' : Set N),
        (H.later r).IsCountData S' V' [] P C →
      ∀ D (Y : Fin 3 → N → ℍ[ℝ]) (k : ℤˣ → κ), IsSolution H.toPiece.isLocalFrameOn P D →
        (∃ K, ∀ i x, ‖D i x‖ ≤ K) → IsAsymptotic pairTwist g.isFrame B H.neck D Y →
        (∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y) → m (k 1) = m (k (-1)) →
        (∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0) →
        ∀ y, IsRegularInsertion H.toPiece.isLocalFrameOn P C D y := by
  have ht' := isTwist_of_isFrameEmbedding hφ h.exists_eq ht
  obtain ⟨C₀, hC₀, hCB⟩ := SliceTerm.exists_l2Inner_deriv_le_of_finite ht hS.isHolonomyGradient
    (fun k => (hS.isCritical k).1) hS.isRegular hS.curvature_eq_zero hS.toFun_eq_zero
  obtain ⟨X, hX, hXx⟩ := h.exists_isQuietSystem hφ hS hSl hSS' hV0
  obtain ⟨a₁, ha₁, h1⟩ := exists_forall_isSolution h hB hφ hS hSl hV hVG hKV hSS' ht'
  set L := 2 * C₀ + 3 * ((4 * S.majorant.bound) ^ 2 + 1)
  have hL : 0 < L := by positivity
  refine ⟨min a₁ (min 1 (1 / (32 * L))), by positivity, fun a ha haa {ε H i} _ _ hH hε P hP ϑ _ C r
    V' hC D Y k hD hDb hDY hY hk hF y => ?_⟩
  have ha1 : a ≤ 1 := (haa.trans (min_le_right _ _)).trans (min_le_left _ _)
  have haL : 32 * a * L ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1
      ((haa.trans (min_le_right _ _)).trans (min_le_right _ _))
    linarith
  obtain ⟨D', hD', hDb', hDY', hDc', hDe'⟩ := hH.exists_isSolution (hg := g.isFrame) hB ht ha hε hP
    hS (k 1) (hXx fun _ => k 1)
  have hF' := ((h1 a ha (haa.trans (min_le_left _ _)) hH hε P r hP hC.isEndTerm D' _ (fun _ => k 1)
    hD' hDY' (hXx _)).resolve_left (by rw [hDc']; norm_num)).2.2
  have he := H.toPiece.isLocalFrameOn
  have htH := H.toPiece.isTwist
  obtain ⟨N₀, hN₀⟩ := H.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := H.exists_isSobolevPiece_univ
  have hT := isLinearization_sliceDeriv (P := P) htH hD.isConnection
    (hDb.elim fun K hK => memLp_top_deformationPotential (he := he)
      (fun i => (hD.isConnection i).1.continuous) hN₀ hK)
    (H.isExhaustion.isEmbedded he hC₁ pairTwist) (denseRange_smoothJet htH
      htH.isIsometricAction_twistForm.isTwistedProjection H.isExhaustion)
  obtain ⟨h2, h3⟩ := isFredholm_index h hB hφ hS hSl hV hV0 hVG hSS' hSd hδ hK₀ hm Q hH hC hD hDb
    hDY hY hF hT (by linarith) hk
  have h4 := injective_linearization h hφ hS hSl hV hV0 hVG hKV hSS' hH hC hD hDb hDY hY hF hT hD'
    hDb' hDY' (hXx _) hF' hDe' hC₀ (fun A w hA hw => hCB A w hA.1 hw
      (hS.exists_gaugeTransform_eq A hA)) haL ha hε ha1 hP
  have : IsEmpty (Fin ([] : List (Place H.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  have := h2.finite_coker
  rw [LinearMap.index_of_injective h4, neg_eq_zero, Nat.cast_eq_zero,
    Module.finrank_eq_zero_iff_of_free] at h3
  exact hT.isRegularInsertion ⟨h4, LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 h3)⟩ C y

end FurtherProofs.PropertyP.TwistedHalf.IsHoledTube
