/-
The linearised equation at a flat connection on a tube with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ClosedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapBound
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledData

/-!
# The linearised equation on a tube with a hole

An odd torus is removed from a tube, and the perturbation is a term of the connections on the
slices, up to a short gap.  At a flat connection the linearised equation bounds the derivative of
the perturbation.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.setIntegral_eq`: integrals off the hole.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.integral_deriv_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A closed invariant set in an open one has a neighbourhood in between. -/
private theorem exists_isOpen_invariant {G M : Type*} [Group G] [Finite G] [TopologicalSpace M]
    [NormalSpace M] [MulAction G M] (hG : ∀ g : G, Continuous fun y : M => g • y) {K V : Set M}
    (hK : IsClosed K) (hKG : ∀ (g : G), ∀ y ∈ K, g • y ∈ K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ W, IsOpen W ∧ (∀ (g : G), ∀ y ∈ W, g • y ∈ W) ∧ K ⊆ W ∧ closure W ⊆ V := by
  obtain ⟨U, hU, hKU, hUV⟩ := normal_exists_closure_subset hK hV hKV
  refine ⟨⋂ g : G, (fun y => g • y) ⁻¹' U, isOpen_iInter_of_finite fun g => hU.preimage (hG g),
    fun g y hy => mem_iInter.2 fun k => ?_, fun y hy => mem_iInter.2 fun g => hKU (hKG g y hy),
    (closure_mono fun y hy => ?_).trans hUV⟩
  · rw [mem_preimage, ← mul_smul]
    exact mem_iInter.1 hy (k * g)
  · simpa using mem_iInter.1 hy 1

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {S : Set ℝ}
  {A a : Fin 4 → M → ℍ[ℝ]} {p : ℝ × N}

/-- **The covariant exterior derivative in the frame of the cylinder.** -/
theorem IsProductPart.covExtDeriv_productForm (h : IsProductPart G f e S τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hp : p.1 ∈ S)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) (j p)) (i k : Fin 4) :
    covExtDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j A) (productForm R j a) i k p =
      rotated (R p.2) (fun k l => covExtDeriv he A a k l (j p)) i k := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => a i (j p)) p := fun i =>
    (ha i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  rw [h.productForm_eq_formIn hf, h.productForm_eq_formIn hf, covExtDeriv_formIn h1,
    h.frameMatrix_eq_turn hf]
  simp only [covExtDeriv, extDeriv, h.frameDeriv_comp hp (ha _), h.structureFunction_eq hf he hp]

/-- The curvature in the frame of the cylinder. -/
theorem IsProductPart.curvature_productForm (h : IsProductPart G f e S τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hp : p.1 ∈ S)
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) (j p)) (i k : Fin 4) :
    curvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) i k p =
      rotated (R p.2) (fun k l => curvature he A k l (j p)) i k := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => A i (j p)) p := fun i =>
    (hA i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  rw [h.productForm_eq_formIn hf, curvature_formIn h1, h.frameMatrix_eq_turn hf]
  simp only [h.curvature_comp hf he hp hA]

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {i : OpenPartialHomeomorph L M}
  {B b : Fin 4 → L → ℍ[ℝ]}

/-- The covariant exterior derivatives of forms which are identified agree. -/
theorem covExtDeriv_eq_of_identification (hi : IsFrameIdentification e' e i)
    (he' : IsLocalFrameOn I E ∞ e' univ) (he : IsLocalFrameOn I E ∞ e univ) {x : L}
    (hx : x ∈ i.source) (ha : ∀ l, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a l) (i x))
    (h : ∀ᶠ y in nhds x, ∀ l, A l (i y) = B l y ∧ a l (i y) = b l y) (m n : Fin 4) :
    covExtDeriv he' B b m n x = covExtDeriv he A a m n (i x) := by
  have h1 : ∀ n l, frameDeriv e' n (b l) x = frameDeriv e n (a l) (i x) := fun n l => by
    rw [← hi.frameDeriv_comp hx n (ha l)]
    have h2 : b l =ᶠ[nhds x] a l ∘ i := h.mono fun y hy => (hy l).2.symm
    unfold frameDeriv
    rw [h2.mfderiv_eq]
    rfl
  have h2 := h.self_of_nhds
  simp only [covExtDeriv, extDeriv, h1, fun l => (h2 l).1, fun l => (h2 l).2,
    hi.structureFunction_eq (he := he) (he' := he') hx]

/-- The derivative of a perturbation in the direction of a square integrable form. -/
theorem Perturbation.memLp_deriv [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (P : Perturbation (I := I) e q) {A a : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (ha : IsConnection I q a) (h : ∀ i, MemLp (a i) 2 (frameVolume e)) (k : Fin 3) :
    MemLp (P.deriv A a k) 2 (frameVolume e) := by
  have hm : ∀ i, Measurable fun x => ‖a i x‖ₑ := fun i => (ha i).1.continuous.enorm.measurable
  have h1 : eLpNorm (P.deriv A a k) 2 (frameVolume e) ≤
      eLpNorm (P.majorant.toFun (formSize a)) 2 (frameVolume e) := eLpNorm_mono_enorm fun x =>
    (Finset.single_le_sum (f := fun i => ‖P.deriv A a i x‖ₑ) (fun _ _ => bot_le)
      (Finset.mem_univ k)).trans (P.formSize_deriv_le x hA ha)
  have h2 : (fun x => ∑ i, ‖a i x‖ₑ) = ∑ i, fun x => ‖a i x‖ₑ := funext fun x => by
    rw [Finset.sum_apply]
  refine ⟨(P.contMDiff_deriv k hA ha).continuous.aestronglyMeasurable, h1.trans_lt
    ((P.majorant.eLpNorm_le (Finset.measurable_fun_sum _ fun i _ => hm i) one_le_two).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))⟩
  rw [h2]
  refine (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable) one_le_two).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => ?_)
  rw [eLpNorm_enorm]
  exact (h i).2

end

namespace TwistedHalf.IsHoledTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {K : Set M} {ε : ℝ} {H : TwistedHalf g B b} {i : H.toPiece → R.toPiece}
  [MeasurableSpace H.toPiece] [BorelSpace H.toPiece]

omit [T2Space M] in
/-- **Integrals off the hole.** -/
theorem setIntegral_eq (h : IsHoledTube f.toFun A c φ τ j K ε H i) {U : Set R.toPiece}
    (hU : MeasurableSet U) (hU' : ∀ x ∈ U, ε < |τ x| ∨ (j.symm x).2 ∉ K) {F : R.toPiece → ℝ}
    (hF : Continuous F) : ∫ x in i ⁻¹' U, F (i x) ∂frameVolume H.toPiece.frame =
      ∫ p in j ⁻¹' U, F (j p) ∂volume.prod (frameVolume f.toFun) := by
  have h0 := h.isTube.isProductPart
  obtain ⟨a, ha, has, hat, hai, -⟩ := h.exists_identification
  have hi : Measurable i := h.isPart.contMDiff.continuous.measurable
  have hj : Measurable j := h0.continuous_line.measurable
  have h1 : ((frameVolume H.toPiece.frame).restrict (i ⁻¹' U)).map i =
      (frameVolume R.toPiece.frame).restrict U := by
    have h2 := congrArg (Measure.restrict · U) hai.map_restrict
    rw [ha, Measure.restrict_map hi hU, Measure.restrict_restrict_of_subset, 
      Measure.restrict_restrict_of_subset] at h2
    · exact h2
    · exact fun x hx => hat.superset (hU' x hx)
    · exact fun x hx => has.superset (hU' _ hx)
  have h2 : ((volume.prod (frameVolume f.toFun)).restrict (j ⁻¹' U)).map j =
      (frameVolume R.toPiece.frame).restrict U := by
    have h3 := h0.map_restrict f.isFrame R.toPiece.isLocalFrameOn
    rw [univ_prod_univ, Measure.restrict_univ, show {x | τ x ∈ univ} = univ from
      eq_univ_of_forall fun x => mem_univ _, Measure.restrict_univ] at h3
    rw [← Measure.restrict_map hj hU, h3]
  rw [← integral_map hi.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hj.aemeasurable hF.aestronglyMeasurable, h1, h2]

/-- **The linearised equation bounds the derivative of the perturbation** at a flat connection. -/
theorem integral_deriv_le (h : IsHoledTube f.toFun A c φ τ j K ε H i)
    {S : SliceTerm f.isFrame pairTwist} {ht : IsTwist f.toFun pairTwist} {V : Set M}
    (hS : S.IsLoopSum ht V) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hKV : K ⊆ V) {a : ℝ} (ha0 : 0 < a) (ha : 8 * ε ≤ a) (ha1 : a ≤ 1)
    {P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist} (hP : IsHoledTerm S A τ j a i P)
    {C : ℝ} (hC : 0 ≤ C)
    (hCB : ∀ A w, S.IsCritical A → IsConnection (𝓡 3) pairTwist w →
      l2Inner f (S.deriv A w) (S.deriv A w) ≤ C * ∫ y, ∑ i,
        ‖covExtDeriv f.isFrame A w (i + 1) (i + 2) y + S.deriv A w i y‖ ^ 2 ∂frameVolume f.toFun)
    (haC : 32 * a * (2 * C + 3 * ((4 * S.majorant.bound) ^ 2 + 1)) ≤ 1)
    {D w : Fin 4 → H.toPiece → ℍ[ℝ]} (hD : IsConnection (𝓡 4) pairTwist D)
    (hDF : ∀ k l x, curvature H.toPiece.isLocalFrameOn D k l x = 0)
    (hDP : ∀ k x, P.toFun D k x = 0) (hw : IsConnection (𝓡 4) pairTwist w)
    (hwc : ∀ i, HasCompactSupport (w i)) :
    ∫ x, ∑ k, ‖P.deriv D w k x‖ ^ 2 ∂frameVolume H.toPiece.frame ≤
      24 * (1 + 2 * C) * ∫ x, ∑ k, ‖selfDual (fun k l =>
        covExtDeriv H.toPiece.isLocalFrameOn D w k l x) k + P.deriv D w k x‖ ^ 2
          ∂frameVolume H.toPiece.frame := by
  have h0 := h.isTube.isProductPart
  have heR := R.toPiece.isLocalFrameOn
  have heH := H.toPiece.isLocalFrameOn
  obtain ⟨W, hW, hWG, hKW, hWV⟩ := exists_isOpen_invariant
    (fun g => (ht.contMDiff_smul g).continuous) h.isClosed h.smul_mem hV hKV
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := id hP.exists_isProductTerm
  have hε : ε < a / 2 := by linarith
  obtain ⟨X, hX, hXD⟩ := h.exists_isConnection hW hWG hKW hε hD
  obtain ⟨u, hu, huw⟩ := h.exists_isConnection hW hWG hKW hε hw
  obtain ⟨α, hα, hαs, hαt, hαi, -⟩ := h.exists_identification
  have hτ := h0.contMDiff_time.continuous
  have hjc := continuous_snd.comp h0.continuous_symm_line
  have hi := h.isPart.contMDiff.continuous
  -- the points off the hole
  set U : Set R.toPiece := {x | a / 2 ≤ |τ x| ∨ (j.symm x).2 ∉ W}
  have hUc : IsClosed U :=
    (isClosed_le continuous_const hτ.abs).union (hW.isClosed_compl.preimage hjc)
  have hU' : ∀ x ∈ U, ε < |τ x| ∨ (j.symm x).2 ∉ K := fun x hx =>
    hx.imp hε.trans_le fun h1 h2 => h1 (hKW h2)
  have hUi : ∀ x ∈ U, ∃ z ∈ α.source, i z = x := fun x hx =>
    ⟨α.symm x, α.map_target (hαt.superset (hU' x hx)), by
      rw [← hα, α.right_inv (hαt.superset (hU' x hx))]⟩
  set O : Set (ℝ × M) := (j ⁻¹' U)ᶜ
  have hτj : ∀ p : ℝ × M, τ (j p) = p.1 := fun p => h0.height p (mem_univ _)
  have hO : ∀ p ∈ O, |p.1| < a / 2 ∧ p.2 ∈ W := fun p hp => by
    have h1 : ¬(a / 2 ≤ |τ (j p)| ∨ (j.symm (j p)).2 ∉ W) := hp
    rw [not_or, not_le, not_not, hτj, h0.symm_apply_line] at h1
    exact h1
  have hOh : S.IsHole O := hS.isHole hV hVG hWV hWG
    (hUc.measurableSet.preimage h0.continuous_line.measurable).compl fun p hp =>
      ⟨by linarith [(hO p hp).1], (hO p hp).2⟩
  -- the connection on the cylinder
  have hXd : ∀ x k, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (X k) x := fun x k =>
    (hX k).1.mdifferentiableAt (by simp)
  have hud : ∀ x k, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (u k) x := fun x k =>
    (hu k).1.mdifferentiableAt (by simp)
  have hXF : ∀ x ∈ U, ∀ k l, curvature heR X k l x = 0 := fun x hx k l => by
    obtain ⟨z, hz, rfl⟩ := hUi x hx
    obtain ⟨Y, hY, hYo, hzY⟩ := eventually_nhds_iff.1 ((hXD z hx).and (α.open_source.mem_nhds hz))
    have h1 := curvature_eq_of_identification (he := heR) (he' := heH) hαi hYo
      (fun y hy => (hY y hy).2) (fun l => (hX l).1) (fun y hy l => hα ▸ (hY y hy).1 l) hzY k l
    rw [hDF, hα] at h1
    exact h1.symm
  have hBF : ∀ p ∉ O, ∀ k l, curvature (isLocalFrameOn_cylinderFrame f.isFrame)
      (productForm A j X) k l p = 0 := fun p hp k l => by
    rw [h0.curvature_productForm f.isFrame heR (mem_univ _) (hXd _)]
    simp [rotated, hXF _ (not_not.1 hp)]
  have htR := R.toPiece.isTwist
  set Y := productForm A j X
  set v := productForm A j u
  have hYc : IsConnectionOver (𝓡 3) pairTwist univ Y := h0.isConnectionOver heR htR ht hX
  have hvc : IsConnectionOver (𝓡 3) pairTwist univ v := h0.isConnectionOver heR htR ht hu
  have hfar : ∀ t, a ≤ |t| → ∀ y, (t, y) ∉ O := fun t ht y hy => by linarith [(hO _ hy).1]
  have hXa : ∀ k x, a / 2 ≤ |τ (i x)| → X k (i x) = D k x := fun k x hx =>
    (hXD x (.inl hx)).self_of_nhds k
  have hua : ∀ k x, a / 2 ≤ |τ (i x)| → u k (i x) = w k x := fun k x hx =>
    (huw x (.inl hx)).self_of_nhds k
  have hS0 : ∀ t, a ≤ |t| → S.toFun (timeSlice Y t) = 0 := fun t hta => funext₂ fun l y => by
    have h1 := hQ.toFun_eq t l y hX
    obtain ⟨z, -, hz⟩ := hUi (j (t, y)) (not_not.1 (hfar t hta y))
    rw [← hz, (isGap_gapCut ha0).eq_one hta, one_smul] at h1
    simp only [← hQ0 D X hD hX hXa, hDP, smul_zero, Finset.sum_const_zero] at h1
    exact h1.symm
  have hcr : ∀ t, a ≤ |t| → S.IsCritical (timeSlice Y t) := fun t hta =>
    ⟨hYc.isConnection_slice (mem_univ t), fun l y => by
      have h1 := hBF _ (hfar t hta y) (l + 1).succ (l + 2).succ
      rw [curvature_cylinderFrame_succ_succ _ fun i p => hYc.contMDiffAt i p (mem_univ _)] at h1
      rw [hS0 t hta, Pi.zero_apply, Pi.zero_apply, add_zero]
      exact h1⟩
  obtain ⟨r, hr⟩ : ∃ r, ∀ k x, r < |τ (i x)| → w k x = 0 := by
    obtain ⟨r, hr⟩ := (isCompact_iUnion hwc).bddAbove_image (f := fun x => |τ (i x)|)
      (hτ.comp hi).abs.continuousOn
    exact ⟨r, fun k x hx => image_eq_zero_of_notMem_tsupport fun h =>
      hx.not_ge (hr ⟨x, mem_iUnion.2 ⟨k, h⟩, rfl⟩)⟩
  have hvr : ∀ p : ℝ × M, max r a < |p.1| → ∀ k, v k p = 0 := fun p hp k => by
    have h1 := max_lt_iff.1 hp
    obtain ⟨z, -, hz⟩ := hUi (j p) (not_not.1 (hfar p.1 h1.2.le p.2))
    have h2 : |τ (i z)| = |p.1| := by rw [hz, hτj]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← hz, hua l z (by linarith), hr l z (h2.symm ▸ h1.1), smul_zero]
  have hgap := SliceTerm.gap_le hOh hYc (fun p hp l => hBF p hp _ _) ht hvc (a := a) (r := max r a)
    (hS0 a (le_abs_self a)) hcr (fun p hp => by linarith [(hO p hp).1]) hvr hC hCB
    (isGap_gapCut ha0) (by
      unfold gapCut
      have := contDiff_startCut.continuous
      fun_prop) ha0.le ha1 haC (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  -- the integrals on the cylinder and off it
  set F : Fin 4 → Fin 4 → R.toPiece → ℍ[ℝ] := covExtDeriv heR X u
  set Φ : Fin 4 → Fin 4 → H.toPiece → ℍ[ℝ] := covExtDeriv heH D w
  set κ : Fin 3 → R.toPiece → ℍ[ℝ] := Q.deriv X u
  have hF : ∀ k l x, F k l x = -F l k x := fun k l x => covExtDeriv_swap heR X u k l x
  have hFv : ∀ k l p, covExtDeriv (isLocalFrameOn_cylinderFrame f.isFrame) Y v k l p =
      rotated (A p.2) (fun k l => F k l (j p)) k l := fun k l p =>
    h0.covExtDeriv_productForm f.isFrame heR (mem_univ _) (hud _) k l
  have hκ : ∀ l p, gapCut a p.1 • S.deriv (timeSlice Y p.1) (timeSlice v p.1) l p.2 =
      ∑ m, selfDualTurn (A p.2) l m • κ m (j p) := fun l p => (hQ.deriv_eq p.1 l p.2 hX hu).symm
  have hδ : ∀ l p, rotated (A p.2) (fun k l => F k l (j p)) 0 l.succ +
      rotated (A p.2) (fun k l => F k l (j p)) (l + 1).succ (l + 2).succ +
        ∑ m, selfDualTurn (A p.2) l m • κ m (j p) = ∑ m, selfDualTurn (A p.2) l m •
          (selfDual (fun k l => F k l (j p)) m + κ m (j p)) := fun l p => by
    have h1 := selfDual_rotated_eq (h0.turn_mem p.2) (fun k l => hF k l (j p)) l
    rw [selfDual] at h1
    simp only [smul_add, Finset.sum_add_distrib, ← h1]
  have hFc : ∀ k l, Continuous (F k l) := fun k l =>
    (contMDiff_covExtDeriv heR (fun i => (hX i).1) (fun i => (hu i).1) k l).continuous
  have hκc : ∀ k, Continuous (κ k) := fun k => (Q.contMDiff_deriv k hX hu).continuous
  have hsc : ∀ k, Continuous fun x => selfDual (fun k l => F k l x) k := fun k =>
    (hFc _ _).add (hFc _ _)
  simp only [hκ, hFv, hδ, sum_norm_selfDualTurn_sq (h0.turn_mem _),
    sum_inner_rotated (h0.turn_mem _) fun k l => hF k l _] at hgap
  rw [show Oᶜ = j ⁻¹' U from compl_compl _,
    ← h.setIntegral_eq (F := fun x => ∑ m, ‖κ m x‖ ^ 2) hUc.measurableSet hU'
      (continuous_finsetSum _ fun m _ => (hκc m).norm.pow 2),
    ← h.setIntegral_eq (F := fun x => ∑ m, ‖selfDual (fun k l => F k l x) m + κ m x‖ ^ 2)
      hUc.measurableSet hU' (continuous_finsetSum _ fun m _ => ((hsc m).add (hκc m)).norm.pow 2),
    ← h.setIntegral_eq (F := fun x => ∑ l : Fin 3, ⟪F 0 l.succ x, F (l + 1).succ (l + 2).succ x⟫)
      hUc.measurableSet hU' (continuous_finsetSum _ fun m _ => (hFc _ _).inner (hFc _ _))] at hgap
  have hV : MeasurableSet (i ⁻¹' U) := (hUc.preimage hi).measurableSet
  have hκP : ∀ k x, κ k (i x) = P.deriv D w k x := fun k x =>
    (hQ1 D w X u hD hX hw hu (fun k x hx => ⟨hXa k x hx, hua k x hx⟩) k x).symm
  have hFΦ : ∀ x ∈ i ⁻¹' U, ∀ k l, F k l (i x) = Φ k l x := fun x hx k l => by
    have h1 := covExtDeriv_eq_of_identification (he := heR) (he' := heH) hαi
      (hαs.superset (hU' _ hx)) (hud _) (((hXD x hx).and (huw x hx)).mono fun y hy l =>
        (⟨hα ▸ hy.1 l, hα ▸ hy.2 l⟩ : X l (α y) = D l y ∧ u l (α y) = w l y)) k l
    rw [hα] at h1
    exact h1.symm
  have := isLocallyFiniteMeasure_frameVolume heH
  have hwK := isCompact_iUnion hwc
  have hΦ2 : ∀ k l, MemLp (Φ k l) 2 (frameVolume H.toPiece.frame) := fun k l =>
    (contMDiff_covExtDeriv heH (fun i => (hD i).1) (fun i => (hw i).1) k l).continuous
      |>.memLp_of_hasCompactSupport (HasCompactSupport.intro hwK fun x hx =>
        covExtDeriv_eq_zero_of_notMem heH D hwK.isClosed (fun k y hy =>
          image_eq_zero_of_notMem_tsupport fun h => hy (mem_iUnion.2 ⟨k, h⟩)) hx k l)
  have hw2 : ∀ i, MemLp (w i) 2 (frameVolume H.toPiece.frame) := fun i =>
    (hw i).1.continuous.memLp_of_hasCompactSupport (hwc i)
  have hd2 : ∀ k, MemLp (fun x => selfDual (fun k l => Φ k l x) k + P.deriv D w k x) 2
      (frameVolume H.toPiece.frame) := fun k =>
    ((hΦ2 _ _).add (hΦ2 _ _)).add (P.memLp_deriv hD hw hw2 k)
  have hd := integrable_finsetSum Finset.univ fun k _ =>
    (memLp_two_iff_integrable_sq_norm (hd2 k).1).1 (hd2 k)
  have hc : Integrable (fun x => ∑ l : Fin 3, ⟪Φ 0 l.succ x, Φ (l + 1).succ (l + 2).succ x⟫)
      (frameVolume H.toPiece.frame) :=
    integrable_finsetSum _ fun l _ => ((hΦ2 0 l.succ).norm.integrable_mul (hΦ2 _ _).norm).mono'
      ((hΦ2 _ _).aestronglyMeasurable.inner (hΦ2 _ _).aestronglyMeasurable)
        (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have hc0 := integral_inner_covExtDeriv_eq_zero (he := heH) H.isExhaustion (fun i => (hD i).1)
    (fun i => (hD i).2.1) hDF (fun i => (hw i).1) (fun i => (hw i).2.1) hw2 hΦ2
  rw [← integral_add_compl hV hc] at hc0
  rw [← integral_add_compl hV hd]
  have hκ0 : ∀ x ∉ i ⁻¹' U, ∀ k, P.deriv D w k x = 0 := fun x hx k => by
    obtain ⟨y, hy⟩ := h0.exists_eq (mem_univ (τ (i x)))
    have h1 := eq_zero_of_sum_selfDualTurn (h0.turn_mem y) (w := fun m => κ m (i x)) fun l => by
      have h2 := hQ.deriv_eq (τ (i x)) l y hX hu
      rw [gapCut_eq_zero ha0 (not_le.1 fun h => hx (.inl h)).le, zero_smul, hy] at h2
      exact h2
    rw [← hκP]
    exact congrFun h1 k
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => Finset.sum_eq_zero fun k _ => by
    rw [hκ0 x hx, norm_zero, zero_pow two_ne_zero]]
  have h1 : 2 * ∫ x in (i ⁻¹' U)ᶜ, ∑ l : Fin 3, ⟪Φ 0 l.succ x, Φ (l + 1).succ (l + 2).succ x⟫
      ∂frameVolume H.toPiece.frame ≤ ∫ x in (i ⁻¹' U)ᶜ,
        ∑ k, ‖selfDual (fun k l => Φ k l x) k + P.deriv D w k x‖ ^ 2
          ∂frameVolume H.toPiece.frame := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hc.const_mul 2).integrableOn hd.integrableOn hV.compl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hκ0 x hx, add_zero, selfDual, norm_add_sq_real]
    nlinarith [sq_nonneg ‖Φ 0 k.succ x‖, sq_nonneg ‖Φ (k + 1).succ (k + 2).succ x‖]
  have h2 : 0 ≤ ∫ x in (i ⁻¹' U)ᶜ, ∑ k, ‖selfDual (fun k l => Φ k l x) k + P.deriv D w k x‖ ^ 2
      ∂frameVolume H.toPiece.frame := integral_nonneg fun x => by positivity
  have h3 : ∀ g : (Fin 4 → Fin 4 → ℍ[ℝ]) → H.toPiece → ℝ,
      ∫ x in i ⁻¹' U, g (fun k l => F k l (i x)) x ∂frameVolume H.toPiece.frame =
        ∫ x in i ⁻¹' U, g (fun k l => Φ k l x) x ∂frameVolume H.toPiece.frame := fun g =>
    setIntegral_congr_fun hV fun x hx => congrArg (g · x) (funext₂ (hFΦ x hx))
  simp only [hκP] at hgap
  rw [h3 fun T x => ∑ m, ‖selfDual T m + P.deriv D w m x‖ ^ 2,
    h3 fun T _ => ∑ l : Fin 3, ⟪T 0 l.succ, T (l + 1).succ (l + 2).succ⟫] at hgap
  refine hgap.trans ?_
  rw [show 24 * (1 + 2 * C) = 4 * (1 + 2 * C) * 6 by ring, mul_assoc _ 6]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end TwistedHalf.IsHoledTube

end FurtherProofs.PropertyP
