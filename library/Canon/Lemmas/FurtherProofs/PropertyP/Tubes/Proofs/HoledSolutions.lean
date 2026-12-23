/-
Solutions on a tube with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EndCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledData
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.ProductOffHole
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeLevel

/-!
# Solutions on a tube with a hole

On a tube without an odd torus let the perturbation be a term of the connections on the slices,
which is switched off near the torus.  If all critical points of the term are flat and regular, then
the solutions of the smallest index are flat.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_charge_eq`: the charge.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_forall_isSolution`: solutions.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoledTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {o' : Manifold.Orientation (𝓡 3) N}
  {g : OrientedFrame o'} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {V K : Set M} {ε a : ℝ}
  {H : TwistedHalf g.toFun B b} {i : H.toPiece → R.toPiece} {D : Fin 4 → H.toPiece → ℍ[ℝ]}
  (h : IsHoledTube f.toFun A c φ τ j K ε H i)
include h

/-- The limits on the neck are those of the connection on the tube. -/
private theorem isAsymptotic_of_eq (hD : IsConnection (𝓡 4) pairTwist D)
    {X : Fin 4 → R.toPiece → ℍ[ℝ]} (hX : IsConnection (𝓡 4) pairTwist X)
    (hXD : ∀ x, 2 ≤ |τ (i x)| → (∀ k, X k (i x) = D k x) ∧ energyDensity
      R.toPiece.isLocalFrameOn X (i x) = energyDensity H.toPiece.isLocalFrameOn D x)
    {Y : Fin 3 → N → ℍ[ℝ]} (hDY : IsAsymptotic pairTwist g.isFrame B H.neck D Y) :
    IsAsymptotic pairTwist g.isFrame B R.neck X Y := by
  obtain ⟨m, χ, ψ, -, -, hH, hK⟩ := h.exists_isHoled
  refine (isAsymptotic_later hX 0).1 fun δ hδ => ?_
  obtain ⟨T, hT, hY⟩ := hDY δ hδ
  refine ⟨T, hT, fun t ht => ?_⟩
  have ht0 := hT.trans_le ht
  have h1 : ∀ y, 2 ≤ |τ (i (H.neck (t, y)))| := fun z => by
    obtain ⟨s, y, rfl⟩ := h.isTube.exists_eq z
    rw [hH.apply_neck _ _ ht0, later_neck, h.isTube.neck_eq s _ y (by positivity),
      h.isTube.isProductPart.height _ (mem_univ _), abs_mul, abs_neg, ← Int.cast_abs,
      Int.isUnit_iff_abs_eq.1 s.isUnit, Int.cast_one, one_mul]
    exact le_trans (by simp; linarith) (le_abs_self _)
  have hn := hY t ht
  refine ⟨?_, fun y => ?_⟩
  · have h2 : ∀ i y, productForm B (R.later 0).neck X i (t, y) = productForm B H.neck D i (t, y) :=
      fun l y => Finset.sum_congr rfl fun k _ => by
        rw [← hH.apply_neck t y ht0, (hXD _ (h1 y)).1]
    simpa only [h2] using hn.exists_gauge
  · have h2 := hn.energyDensity_le y
    rw [H.isProductEnd.energyDensity_productForm g.isFrame H.toPiece.isLocalFrameOn ht0 fun k =>
      (hD k).1.mdifferentiable (by simp) _] at h2
    rw [(R.later 0).isProductEnd.energyDensity_productForm g.isFrame R.toPiece.isLocalFrameOn ht0
      fun k => (hX k).1.mdifferentiable (by simp) _, ← hH.apply_neck t y ht0]
    rwa [(hXD _ (h1 y)).2]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] [MeasurableSpace H.toPiece] [BorelSpace H.toPiece]
  {S : SliceTerm f.isFrame pairTwist} {P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist}

/-- The term vanishes near the torus. -/
theorem toFun_eq_zero (hP : IsHoledTerm S A τ j a i P) (hε : ε < a / 2) (ha : 0 < a)
    (hD : IsConnection (𝓡 4) pairTwist D) {x : H.toPiece} (hx : |τ (i x)| ≤ a / 2) (k : Fin 3) :
    P.toFun D k x = 0 := by
  obtain ⟨Q, hQ, hPQ, -⟩ := hP.exists_isProductTerm
  obtain ⟨X, hX, hXD⟩ := h.exists_isConnection isOpen_univ (fun _ _ _ => trivial) (subset_univ K)
    hε hD
  obtain ⟨y, hy⟩ := h.isTube.isProductPart.exists_eq (mem_univ (τ (i x)))
  rw [hPQ D X hD hX fun k x hx => (hXD x (.inl hx)).self_of_nhds k]
  refine congrFun (eq_zero_of_sum_selfDualTurn (h.isTube.isProductPart.turn_mem y)
    (w := fun k => Q.toFun X k (i x)) fun l => ?_) k
  have h1 := hQ.toFun_eq (τ (i x)) l y hX
  rwa [hy, gapCut_eq_zero ha hx, zero_smul] at h1

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [T2Space M]
  [ConnectedSpace M] {κ : Type*} [Finite κ] {S' : SliceTerm g.isFrame pairTwist} {x : κ → Form M}
  {m : κ → ℝ} {ht : IsTwist f.toFun pairTwist}

/-- **The charge** is the difference of the values of the Chern-Simons function at both ends, up to
even numbers. -/
theorem exists_charge_eq (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3)
      (Fin 2 → ℤˣ) (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hS : S.IsFlatSystem x m) (hSl : S.IsLoopSum ht V) (hKV : K ⊆ V)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (ht' : IsTwist g.toFun pairTwist) (hP : IsHoledTerm S A τ j a i P) (hε : ε < a / 2) (ha : 0 < a)
    {d : ℝ≥0} (hPe : P.IsEndTerm S' (H.later d).neckTime B (H.later d).neck fun _ => 1)
    (hD : IsSolution H.toPiece.isLocalFrameOn P D) {Y : Fin 3 → N → ℍ[ℝ]} {k : ℤˣ → κ}
    (hDY : IsAsymptotic pairTwist g.isFrame B H.neck D Y)
    (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y) :
    ∃ n : ℤ, charge H.toPiece.isLocalFrameOn D =
      chernSimons f (x (k (-1))) - chernSimons f (x (k 1)) + 2 * n := by
  obtain ⟨m, χ, ψ, -, -, hH, hK⟩ := h.exists_isHoled
  obtain ⟨C, hC⟩ := h.exists_column
  have hw : j (0, C.coord 0) ∉ range i := (hC _).2 ⟨rfl, 0, rfl, rfl⟩
  rw [hH.range_eq, notMem_compl_iff] at hw
  obtain ⟨w, -, -⟩ := hw
  obtain ⟨X, hX, hXx⟩ := h.isTube.exists_isQuietSystem hφ hS hSl hSS' ⟨_, hKV (hK w).2⟩
  obtain rfl : Y = X k := funext₂ fun i z => by
    obtain ⟨s, y, rfl⟩ := h.isTube.exists_eq z
    rw [hY, hXx]
  have hb : Function.Bijective fun p : ℤˣ × M => φ p.1 p.2 :=
    h.isTube.bijective_slices.comp (Equiv.sigmaEquivProd ℤˣ M).symm.bijective
  rw [← chernSimons_eq_sub hφ hb (hX.isCritical k).1 (hXx k)]
  refine (H.later d).exists_charge_eq_chernSimons_add_two_mul ht' hD.isConnection hD.integrable
    ⟨1, fun y hy l => ?_⟩ (hX.isCritical k).1 (starCurvature_eq_zero_of_ends hφ hb
      (hX.isCritical k).1 (hXx k) fun s => funext₂ fun i y => hS.curvature_eq_zero (k s) _ _ y)
        (hX.exists_hasExpLimit (H.later d).isProductEnd H.toPiece.isTwist ht'
          (H.later d).continuous_neckTime hPe hD.isConnection hD.integrable (c := 0)
            (fun y _ i => hD.selfDualCurvature_add i y)
              ((isAsymptotic_later hD.isConnection d).2 hDY) 0)
  obtain ⟨p, rfl⟩ := hH.mem_range_end y (one_pos.trans_le hy)
  have h1 := hD.selfDualCurvature_add l (ψ p)
  rwa [h.toFun_eq_zero hP hε ha hD.isConnection (by
    rw [hH.apply_end]
    exact (hK _).1.trans hε.le), add_zero] at h1

omit h in
/-- **Solutions on a tube with a hole.**  Their index is positive, or they are flat and have the
same level at both ends. -/
theorem exists_forall_isSolution (h : R.IsTube f.toFun A c φ τ j)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hS : S.IsFlatSystem x m) (hSl : S.IsLoopSum ht V) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hKV : K ⊆ V)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (ht' : IsTwist g.toFun pairTwist) :
    ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ {ε : ℝ} {H : TwistedHalf g.toFun B b}
      {i : H.toPiece → R.toPiece} [MeasurableSpace H.toPiece] [BorelSpace H.toPiece],
      IsHoledTube f.toFun A c φ τ j K ε H i → 8 * ε ≤ a →
      ∀ (P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist) (d : ℝ≥0),
        IsHoledTerm S A τ j a i P →
        P.IsEndTerm S' (H.later d).neckTime B (H.later d).neck (fun _ => 1) →
        ∀ D (Y : Fin 3 → N → ℍ[ℝ]) (k : ℤˣ → κ), IsSolution H.toPiece.isLocalFrameOn P D →
        IsAsymptotic pairTwist g.isFrame B H.neck D Y →
        (∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x (k s) i y) →
        1 ≤ 2 * charge H.toPiece.isLocalFrameOn D + m (k (-1)) - m (k 1) ∨
          m (k 1) = m (k (-1)) ∧ charge H.toPiece.isLocalFrameOn D = 0 ∧
            ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0 := by
  obtain ⟨P', π, hP'⟩ := hS.isHolonomyGradient.exists_gradient_eq
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  obtain ⟨a₀, ha₀, key⟩ := (SliceTerm.isRegularSystem hP' hS.isCritical hS.isRegular
    hS.exists_gaugeTransform_eq).exists_forall_of_hole hP' (hS.isQuietSystem ht) ht hβ
      (fun k l => chernSimons f (x l) - chernSimons f (x k)) two_pos
  refine ⟨min a₀ 1, lt_min ha₀ one_pos, fun a ha ha1 {ε H i} _ _ hH hε P d hP hPe D Y k hD hDY
    hY => ?_⟩
  have h0 := h.isProductPart
  have he := R.toPiece.isLocalFrameOn
  have hεa : ε < a / 2 := by linarith
  have ha2 := ha1.trans (min_le_right _ _)
  obtain ⟨n, hn⟩ := hH.exists_charge_eq hφ hS hSl hKV hSS' ht' hP hεa ha hPe hD hDY hY
  -- the hole
  obtain ⟨W, hW, hKW, hWV, hWG⟩ : ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ closure W ⊆ V ∧
      ∀ (k : Fin 2 → ℤˣ), ∀ y ∈ W, k • y ∈ W := by
    obtain ⟨U, hU, hKU, hUV⟩ := normal_exists_closure_subset hH.isClosed hV hKV
    refine ⟨⋂ k : Fin 2 → ℤˣ, (k • ·) ⁻¹' U, isOpen_iInter_of_finite fun k =>
      hU.preimage (ht.contMDiff_smul k).continuous, fun y hy => mem_iInter.2 fun k =>
        hKU (hH.smul_mem k y hy), (closure_mono fun y hy => ?_).trans hUV, fun k y hy =>
          mem_iInter.2 fun l => ?_⟩
    · simpa using mem_iInter.1 hy 1
    · simpa [mul_smul] using mem_iInter.1 hy (l * k)
  set O : Set (ℝ × M) := {p | |p.1| < a / 2 ∧ p.2 ∈ W} with hO
  have hOo : IsOpen O :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (hW.preimage continuous_snd)
  have hSO : S.IsHole O := hSl.isHole hV hVG hWV hWG hOo.measurableSet fun p hp =>
    ⟨by linarith [hp.1], hp.2⟩
  obtain ⟨X, hX, hXD⟩ := hH.exists_isConnection hW hWG hKW hεa hD.isConnection
  obtain ⟨e, rfl, hes, het, hei, -⟩ := hH.exists_identification
  have hj : ∀ x, (j.symm (e x)).1 = τ (e x) := fun x => h0.symm_fst (mem_univ _)
  have hXD' : ∀ x, j.symm (e x) ∉ O → ∀ᶠ y in 𝓝 x, ∀ k, X k (e y) = D k y := fun x hx => by
    refine hXD x ?_
    rwa [hO, mem_ofPred_eq, not_and_or, not_lt, hj] at hx
  have hHO : IsProductOffHole H.toPiece.frame R.toPiece.frame j O e := by
    refine ⟨hei, hH.isPart.contMDiff.continuous, hOo, fun {x} hx => ?_, fun {p} hp => ?_⟩
    · rw [hO, mem_ofPred_eq, not_and_or, not_lt, hj] at hx
      exact hes.superset (hx.imp hεa.trans_le fun h1 h2 => h1 (hKW h2))
    · rw [hO, mem_ofPred_eq, not_and_or, not_lt] at hp
      refine het.superset ?_
      rw [mem_ofPred_eq, h0.height _ (mem_univ _), h0.symm_apply_line]
      exact hp.imp hεa.trans_le fun h1 h2 => h1 (hKW h2)
  obtain ⟨Q, hQ, hPQ, -⟩ := hP.exists_isProductTerm
  have hD0 : ∀ x, j.symm (e x) ∈ O → ∀ l,
      selfDualCurvature H.toPiece.isLocalFrameOn D l x = 0 := fun x hx l => by
    have h1 := hD.selfDualCurvature_add l x
    rwa [hH.toFun_eq_zero hP hεa ha hD.isConnection (hj x ▸ hx.1.le), add_zero] at h1
  -- the charge of the hole
  have hOm : MeasurableSet {x | j.symm (e x) ∈ O} := (hOo.preimage
    (h0.continuous_symm_line.comp hH.isPart.contMDiff.continuous)).measurableSet
  have hr0 : 0 ≤ ∫ x in {x | j.symm (e x) ∈ O}, chargeDensity H.toPiece.isLocalFrameOn D x
      ∂frameVolume H.toPiece.frame := setIntegral_nonneg hOm fun x hx => by
    have h1 := energyDensity_nonneg H.toPiece.isLocalFrameOn D x
    rw [energyDensity_eq, Finset.sum_eq_zero fun l _ => by rw [hD0 x hx l, norm_zero, zero_pow
      two_ne_zero], zero_add] at h1
    linarith
  have hlim := hHO.tendsto_integral_chargeDensity he hX hXD' (hf := f.isFrame) h0
    hD.integrable_chargeDensity
  have hsum := integral_add_compl hOm hD.integrable_chargeDensity
  have hc : ∫ x, chargeDensity H.toPiece.isLocalFrameOn D x ∂frameVolume H.toPiece.frame =
      2 * Real.pi ^ 2 * (chernSimons f (x (k (-1))) - chernSimons f (x (k 1)) + 2 * n) := by
    rw [← hn, charge, mul_inv_cancel_left₀ (by positivity)]
  rw [hc, ← eq_sub_iff_add_eq'] at hsum
  -- the ends
  have hends : ∀ s : ℤˣ, ∀ δ > 0, ∀ᶠ t in atTop, IsNearSlice pairTwist f.isFrame
      (productForm A j X) (x (k s)) (-((s : ℤ) : ℝ) * t) δ := fun s δ hδ => by
    obtain ⟨T, hT, hY'⟩ := hH.isAsymptotic_of_eq hD.isConnection hX (fun x hx => by
      have h1 : j.symm (e x) ∉ O := fun h1 => by linarith [hj x ▸ h1.1]
      exact ⟨(hXD' x h1).self_of_nhds, Finset.sum_congr rfl fun l _ => by
        rw [hHO.curvature_eq he hX hXD' h1, hHO.curvature_eq he hX hXD' h1]⟩) hDY δ hδ
    filter_upwards [eventually_ge_atTop (T + 2)] with t ht
    have h1 := h.isNearSlice hB s (hφ s) hX (hY s) (by linarith) (hY' (t - 2) (by linarith))
      (hf := f.isFrame)
    rwa [sub_add_cancel] at h1
  rcases key (gapCut a) O (productForm A j X) (k 1) (k (-1)) _ n
    ((isGap_gapCut ha).mono (ha1.trans (min_le_left _ _))) hSO
    (h0.isConnectionOver he R.toPiece.isTwist ht hX)
    (fun p hp l => hHO.curvature_add_eq_zero he hX hXD' h0 hQ (fun x _ l => by
      rw [← hPQ D X hD.isConnection hX fun k x hx => (hXD x (.inl hx)).self_of_nhds k]
      exact hD.selfDualCurvature_add l x) hp l)
    (by simpa using hends 1) (by simpa using hends (-1)) hr0 (by rwa [← hsum])
    with h1 | ⟨h1, h2, -, h3⟩
  · refine .inl ?_
    have h2 := hS.one_le (k 1) (k (-1)) n
    rw [IsKleinFour.card_four, show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at h2
    exact hn ▸ h2 h1
  · have h4 := hHO.energyDensity_eq_zero he hX hXD' (hf := f.isFrame) h0 hD.isConnection
      hD.integrable hD0 h2 h3
    have h5 : ∀ i j x, curvature H.toPiece.isLocalFrameOn D i j x = 0 := fun i j x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
        ((sq_norm_curvature_le _ D i j x).trans_eq (congrFun h4 x)) (sq_nonneg _)))
    have h6 : charge H.toPiece.isLocalFrameOn D = 0 := by simp [charge, chargeDensity, h5]
    refine .inr ⟨hS.level_eq _ _ ?_, h6, h5⟩
    rw [← hn, h6, mul_zero] at h1
    exact (sub_eq_zero.1 h1).symm

end FurtherProofs.PropertyP.TwistedHalf.IsHoledTube
