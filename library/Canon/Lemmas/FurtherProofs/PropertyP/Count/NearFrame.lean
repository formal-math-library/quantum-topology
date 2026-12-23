/-
The number of solutions for the frames of a path.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.IsometryLaw
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.IndexFormula
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.LocalCount
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.NearPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# The number of solutions for the frames of a path

Data with which the solutions are counted are data for every frame which is the same near the
insertions and the perturbation.  If the frames depend smoothly on a parameter and only change away
from the surfaces, the number of solutions is locally constant.

## Main results

* `FurtherProofs.PropertyP.IsCountData.reframe`: data for another frame.
* `FurtherProofs.PropertyP.IsFramePath.eventually_number_reframe_eq`: the number of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {f : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
  {hf : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ f univ} {ht : IsTwist f pairTwist}
  {r : ℝ} {hr : 0 ≤ r} {h : ∀ x, r < X.time x → ∀ i, X.frame i x = f i x} {K L : Set X}

/-- The same place for another frame. -/
def Place.reframe (p : Place X.toPiece) : Place (X.reframe hf ht hr h).toPiece :=
  { p with }

/-- **Data for another frame.** -/
theorem IsCountData.reframe {l : List (Place X.toPiece)} {κ : Type} [Fintype κ]
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}
    (hC : IsCountData X l P C A₀) (hK : IsCompact K) (hK' : ∀ x ∉ K, ∀ i, X.frame i x = f i x)
    (hdet : ∀ x, 0 < (frameMatrix X.isLocalFrameOn f x).det)
    {P' : Perturbation (I := 𝓡 4) f pairTwist} (hP : IsSameTerm X.isLocalFrameOn P P')
    (hsupp : P'.support = P.support) (hdom : P'.HasCompactDomain) {s : ℝ}
    {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time s} (hS : P.IsSlicedBy S)
    (hSK : ∀ k, ∀ x ∈ S.neck k, x ∉ K) (hgen : IsInGeneralPosition hf P'
      (C.push (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) X.isLocalFrameOn hf)) :
    IsCountData (X.reframe hf ht hr h) (l.map Place.reframe) P'
      ((C.push (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) X.isLocalFrameOn hf).reindex
        (finCongr (List.length_map _))) (formIn (M := X) X.isLocalFrameOn f A₀) := by
  have hφ := isFrameDiffeo_refl f (Fin 2 → ℤˣ)
  have hO : ∀ x ∉ K, frameMatrix X.isLocalFrameOn f x ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => by
    rw [frameMatrix_eq (R := 1) _ fun i => by simp [Matrix.one_apply, hK' x hx]]
    exact one_mem _
  have hτ : ∀ (s : ℝ) (x : X), max s 0 < lateTime (X.time x - r) → s < X.time x := fun s x hx => by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hx
    rw [lateTime_of_ge (lateTime_pos_iff.1 h2).le] at h1
    linarith
  obtain ⟨W, hW, hCW⟩ := hC.exists_isFreePart
  obtain ⟨T, hT⟩ := hW.exists_subset
  obtain ⟨D, hD, hi⟩ := hC.exists_index_eq
  obtain ⟨D', hD', hi'⟩ := IsFrameDiffeo.exists_index_pushForm_eq (X := X)
    (Y := X.reframe hf ht hr h) hφ hf ht hK hO hC.isTrivialFarOut hdet hD
  exact
  { hasCompactDomain := hdom
    exists_isSlicedBy := ⟨_, hP.exists_isSlicedBy hsupp hf X.isTwist ht
      (fun k x hx => hK' x (hSK k x hx)) (hτ s) hS⟩
    isAdmissible := (hC.isAdmissible.push hφ X.isLocalFrameOn hf
      (hsupp.trans (image_id _).symm)).reindex _
    isAt := hC.isAt.push (Y := (X.reframe hf ht hr h).toPiece) hφ hf _ fun i => by
      rw [show (l.map Place.reframe).get i = (l.get (finCongr (List.length_map _) i)).reframe from
        List.getElem_map _]
      exact ⟨(image_id _).symm, fun _ _ => rfl⟩
    exists_isFreePart := ⟨W, { hW with
      disjoint := hsupp ▸ hW.disjoint
      exists_subset := ⟨max T 0, fun x hx => hT (hτ T x hx)⟩ }, fun i => hCW _⟩
    isInGeneralPosition := hgen.reindex _
    isTrivialFarOut := hC.isTrivialFarOut.push (Y := X.reframe hf ht hr h) hφ hf ht hK hO
    exists_index_eq := ⟨D', hD', by rw [hi', hi, List.length_map]⟩ }

variable {p : ℝ → Fin 4 → (x : X) → TangentSpace (𝓡 4) x}

/-- The frames of a path are compared with one of them. -/
private theorem IsFramePath.of_eq {e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
    {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ} (hp : IsFramePath he p K)
    (hK : IsCompact K) {t₀ : ℝ} (h0 : p t₀ = e) :
    (∀ᶠ t in 𝓝 t₀, IsFrameNear he (p t) K (1 / 8)) ∧
      (∀ t x, 0 < (frameMatrix he (p t) x).det) ∧
      ∀ {A : Fin 4 → X → ℍ[ℝ]} {D : TwistedJets (twistForm pairTwist) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e)} {τ : X → ℝ},
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → Integrable (energyDensity he A) (frameVolume e) →
      (∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) →
      IsLinearization he (0 : Perturbation (I := 𝓡 4) e pairTwist) A D →
        (∃ K, ∀ i x, ‖formIn he (p t₀) A i x‖ ≤ K) ∧
        Integrable (energyDensity (hp.isLocalFrameOn t₀) (formIn he (p t₀) A))
          (frameVolume (p t₀)) ∧
        (∃ R, ∀ x, R ≤ τ x → ∀ i,
          selfDualCurvature (hp.isLocalFrameOn t₀) (formIn he (p t₀) A) i x = 0) ∧
        ∃ D', IsLinearization (hp.isLocalFrameOn t₀)
          (0 : Perturbation (I := 𝓡 4) (p t₀) pairTwist) (formIn he (p t₀) A) D' ∧
            D'.toLinearMap.index = D.toLinearMap.index := by
  subst h0
  refine ⟨hp.eventually_isFrameNear hK t₀ (by norm_num), hp.det_frameMatrix_pos t₀,
    fun {A D τ} h1 h2 h3 hD => ?_⟩
  rw [formIn_self]
  exact ⟨h1, h2, h3, D, hD, rfl⟩

/-- **Insertions in general position in another frame.** -/
theorem isInGeneralPosition_inFrame {e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
    {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ} (ht : IsTwist e pairTwist)
    (ht' : IsTwist f pairTwist) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Perturbation (I := 𝓡 4) e pairTwist} {P' : Perturbation (I := 𝓡 4) f pairTwist}
    {C : Insertions e (Fin 2 → ℤˣ) ι κ ℂ} (hPP' : IsSameTerm he P P') (hP' : P'.HasCompactDomain)
    (hsupp : P'.support = P.support)
    (h1 : ∀ A D (x : ι → X) (J : Finset ι), IsSolutionInFrame he hf P P' A D →
      (∀ i ∈ J, x i ∈ C.domain i ∧ C.value pairTwist A x i = 0) →
        2 * (J.card : ℤ) ≤ D.toLinearMap.index)
    (h2 : ∀ A D (x : ι → X), IsSolutionInFrame he hf P P' A D →
      D.toLinearMap.index = 2 * (Fintype.card ι : ℤ) → (∀ i, x i ∈ C.domain i) →
        C.value pairTwist A x = 0 → IsRegularInsertion hf P'
          (C.push (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) he hf) (formIn he f A) x) :
    IsInGeneralPosition hf P' (C.push (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) he hf) := by
  have hsol : ∀ {B D}, IsSolution hf P' B → (∃ K, ∀ i x, ‖B i x‖ ≤ K) → IsLinearization hf P' B D →
      IsSolutionInFrame he hf P P' (formIn hf e B) D := fun {B D} hB hb hD => by
    have h3 := formIn_formIn he hf B
    exact ⟨hPP', hP', hsupp, hB.isConnection.formIn ht' ht hf he, by rwa [h3], by rwa [h3],
      by rwa [h3]⟩
  have hval : ∀ (B : Fin 4 → X → ℍ[ℝ]) x,
      (C.push (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) he hf).value pairTwist B x =
        C.value pairTwist (formIn hf e B) x := fun B x => by
    have h3 := C.value_push (q := pairTwist) (isFrameDiffeo_refl f (Fin 2 → ℤˣ)) he hf
      (formIn hf e B) x
    have h4 : pushForm he f (Diffeomorph.refl (𝓡 4) X ∞) (formIn hf e B) = B :=
      formIn_formIn he hf B
    rw [h4] at h3
    exact h3
  exact
  { two_mul_card_le := fun {B x J D} hB hb hD hJ => h1 _ D x J (hsol hB hb hD) fun i hi =>
      ⟨(hJ i hi).1, hval B x ▸ (hJ i hi).2⟩
    isRegularInsertion := fun {B x D} hB hb hD hx hx' hi => by
      have h3 := h2 _ D x (hsol hB hb hD) hi hx (hval B x ▸ hx')
      rwa [formIn_formIn he hf B] at h3 }

/-- **The number of solutions for the frames of a path** which only changes the frame away from the
surfaces is locally constant. -/
theorem IsFramePath.eventually_number_reframe_eq (hp : IsFramePath X.isLocalFrameOn p K)
    (hpt : ∀ t, IsTwist (p t) pairTwist) (hX : X.IsConnected) (hr : 0 ≤ r)
    (h : ∀ t x, r < X.time x → ∀ i, X.frame i x = p t i x) (hK : IsCompact K)
    (hKL : K ⊆ interior L) (hL : IsCompact L) (hGL : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ L, g • x ∈ L)
    (hLc : IsPreconnected Lᶜ) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlL : ∀ q ∈ l, Disjoint q.zeros L) (hind : X.HasIndex (2 * l.length)) {t₀ : ℝ}
    (h0 : p t₀ = X.frame) :
    ∀ᶠ t in 𝓝 t₀, number (X.reframe (hp.isLocalFrameOn t) (hpt t) hr (h t)) (l.map Place.reframe) =
      number X l := by
  obtain ⟨hnear, hdet, hlin⟩ := hp.of_eq hK h0
  obtain ⟨A₀, hA₀, hind⟩ := hind
  have : Nonempty (Fin X.card) := ⟨⟨0, hX.1⟩⟩
  have := hX.preconnectedSpace
  obtain ⟨T, hT⟩ := (hK.image X.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨κ, _, P, C, hC, hPL, hCL, ⟨r', a, b, hr', ha, hTr, hS⟩, hrun⟩ :=
    exists_isCountData_off hX hl hL hGL hLc (fun i => hlL _ (l.get_mem i)) hA₀ hind T
  have hPR : P.support ⊆ {x | X.time x ≤ max r' (b + 1)} := hS.le_of_mem
  have hPK : Disjoint K (closure P.support) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, hyP⟩ := mem_closure_iff.1 hx' _ isOpen_interior (hKL hx)
    exact disjoint_left.1 hPL hyP (interior_subset hy)
  have hKC : Disjoint (⋃ i, C.region i) K := disjoint_iUnion_left.2 fun i =>
    (hCL i).mono_right (hKL.trans interior_subset)
  have hCG : ∀ x, {i | ∃ g : Fin 2 → ℤˣ, g • x ∈ C.region i}.ncard < Nat.card (Fin 2 → ℤˣ) :=
    fun x => (hC.isAt.ncard_le x).trans_lt (by simp)
  obtain ⟨c, hc⟩ := hp.exists_index_eq hK X.isEndSystem X.isTwist hasNoInvariants_pairTwist hpt h0
  have hc' : ∀ (t : ℝ) P' A D, IsSolutionInFrame X.isLocalFrameOn (hp.isLocalFrameOn t) P P' A D →
      (D.toLinearMap.index : ℝ) = c + 2 * charge X.isLocalFrameOn A := fun t P' A D hA =>
    (hc t hA.hasCompactDomain hA.isConnection hA.exists_norm_le hA.isSolution.integrable
      ⟨max r' (b + 1) + 1, fun x hx i => by
        have h1 := hA.isSolution.selfDualCurvature_add i x
        rwa [P'.eq_zero i fun h => (lt_add_one _).not_ge
          (hx.trans (hPR (hA.support_eq ▸ h))), add_zero] at h1⟩ hA.isLinearization).2
  have hι : c + 2 * charge X.isLocalFrameOn A₀ = 2 * Fintype.card (Fin l.length) := by
    obtain ⟨D, hD, hDi⟩ := hind
    obtain ⟨R, hR⟩ := hA₀.exists_energyDensity_eq_zero
    obtain ⟨h1, h2, h3, D', hD', hi⟩ := hlin (τ := X.time) hA₀.exists_norm_le
      hA₀.integrable_energyDensity ⟨R + 1, fun x hx i => by
        have h1 := norm_selfDualCurvature_le X.isLocalFrameOn A₀ i x
        rw [hR x (by linarith), Real.sqrt_zero, mul_zero] at h1
        exact norm_le_zero_iff.1 h1⟩ hD
    rw [← (hc t₀ Perturbation.hasCompactDomain_zero hA₀.isConnection h1 h2 h3 hD').2, hi, hDi,
      Fintype.card_fin]
    push_cast
    rfl
  have hfin : Finite (Quotient (insertionSetoid X.isLocalFrameOn P C A₀)) := by
    obtain ⟨c₀, hc₀⟩ := X.exists_index_solution_eq hX.1
    exact hC.finite_quotient hX fun A D hA hb hD => (hc₀ hC.hasCompactDomain hPR hA hb hD).2
  obtain ⟨b', hb'⟩ := exists_forall_isSameTerm P X.isTwist X.isLocalFrameOn
  filter_upwards [hnear,
    hp.eventually_two_mul_card_le hK X.isEndSystem X.isTwist hasNoInvariants_pairTwist
      hC.hasCompactDomain hPR hPK hC.isAdmissible hC.isAt.isCompact_zeros hCG h0 hc'
      hC.isInGeneralPosition,
    hp.eventually_isRegularInsertion hK X.isEndSystem X.isTwist hpt hasNoInvariants_pairTwist
      X.isComplexField hC.hasCompactDomain hPR hPK hC.isAdmissible hKC hrun hC.isAt.isCompact_zeros
      hCG h0 hc' hC.isInGeneralPosition b',
    hp.eventually_insertionCount_eq hK X.isEndSystem X.isTwist hpt hasNoInvariants_pairTwist
      X.isComplexField hC.hasCompactDomain hPR hPK hC.isAdmissible hKC hrun hC.isAt.isCompact_zeros
      hCG h0 hc' hC.isInGeneralPosition hA₀.isConnection hA₀.exists_norm_le
      hA₀.integrable_energyDensity hι b'] with t hn hgen hreg hcount
  obtain ⟨P', hPP', hsupp, hdom, hPb⟩ := hb' (hp.isLocalFrameOn t) (hpt t) hK le_rfl hn
  have hφ := isFrameDiffeo_refl (p t) (Fin 2 → ℤˣ)
  have hf := hp.isLocalFrameOn t
  have hdata := hC.reframe (hf := hf) (ht := hpt t) (hr := hr) (h := h t) hK
    (fun x hx i => (hn.eq_of_notMem i hx).symm) (hdet t) hPP' hsupp (hdom hC.hasCompactDomain) hS
    (by
      rintro (k | k) x hx hxK
      · exact k.elim
      · obtain ⟨y, hy, rfl⟩ := hx
        have h1 := hT ⟨_, hxK, rfl⟩
        rw [X.isEndSystem.apply_coord k (hr'.trans_lt hy.1)] at h1
        exact (hTr.trans_lt hy.1).not_ge h1)
    (isInGeneralPosition_inFrame X.isTwist (hpt t) hPP' (hdom hC.hasCompactDomain) hsupp (hgen P')
      fun A D x hA => hreg P' A D x hA hPb)
  rw [← hC.insertionCount_eq hX hl]
  exact (hdata.number_eq (hC.isAdmissible.push hφ X.isLocalFrameOn hf
    (hsupp.trans (image_id _).symm)) hX (List.pairwise_map.2 hl)).trans
      (hcount (X.reframe hf (hpt t) hr (h t)).isComplexField hPP' (hdom hC.hasCompactDomain) hsupp
        hPb)

end FurtherProofs.PropertyP
