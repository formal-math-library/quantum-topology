/-
Slicings on another framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.EndTime
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms

/-!
# Slicings on another framed manifold

A diffeomorphism of framed four-manifolds with torus ends which is an isometry far out carries the
late parts of the ends to necks, with the time of the first manifold.  So it carries perturbations
along the slices of these parts to perturbations along slices.

## Main results

* `FurtherProofs.PropertyP.IsFrameDiffeo.isSliced`: perturbations along slices.
* `FurtherProofs.PropertyP.IsFrameDiffeo.exists_isSlicedBy`: slicings.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {φ : M ≃ₘ^∞⟮I, I⟯ N}

/-- The image of a neck system. -/
theorem IsFrameDiffeo.isNeckSystem (h : IsFrameDiffeo G e' f φ) {he : IsLocalFrameOn I E ∞ e univ}
    {hf : IsLocalFrameOn I E ∞ f univ} {κ : Type*} {Ω : Set M} {t : κ → M → ℝ} {A : κ → Set M}
    {T : κ → Set ℝ} (hS : IsNeckSystem G he Ω t A T)
    (hA : ∀ k, IsNeck hf (fun y => t k (φ.symm y)) (φ '' A k) (T k)) :
    IsNeckSystem G hf (φ '' Ω) (fun k y => t k (φ.symm y)) (fun k => φ '' A k) T where
  isOpen := φ.toHomeomorph.isOpenMap _ hS.isOpen
  isNeck := hA
  mem_or_exists_mem y := by
    rw [← φ.apply_symm_apply y]
    exact (hS.mem_or_exists_mem (φ.symm y)).imp (mem_image_of_mem φ) fun ⟨k, hk⟩ =>
      ⟨k, mem_image_of_mem φ hk⟩
  eq_of_mem k l := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h1⟩
    exact hS.eq_of_mem k l x hx (φ.injective h1 ▸ hx')
  smul_mem g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hS.smul_mem g x hx, h.map_smul g x⟩
  smul_mem_neck k g := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hS.smul_mem_neck k g x hx, h.map_smul g x⟩
  exists_inter_eq k := by
    obtain ⟨O, hO, h1⟩ := hS.exists_inter_eq k
    refine ⟨O, hO, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, x', hx', h2⟩
      refine ⟨mem_image_of_mem φ hx, ?_⟩
      show t k (φ.symm (φ x)) ∈ O
      rw [φ.symm_apply_apply]
      exact (h1.subset ⟨hx, φ.injective h2 ▸ hx'⟩).2
    · rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
      replace h2 : t k (φ.symm (φ x)) ∈ O := h2
      rw [φ.symm_apply_apply] at h2
      exact ⟨mem_image_of_mem φ hx, mem_image_of_mem φ (h1.superset ⟨hx, h2⟩).2⟩
  isPreconnected k O hO hOc hOT := by
    let ψ : MulAction.orbitRel.Quotient G M → MulAction.orbitRel.Quotient G N :=
      Quotient.map φ (by
        rintro _ y ⟨g, rfl⟩
        exact ⟨g, (h.map_smul g y).symm⟩)
    have h1 := (hS.isPreconnected k O hO hOc hOT).image ψ
      (φ.continuous.quotient_map' _).continuousOn
    refine (congrArg IsPreconnected (Subset.antisymm ?_ ?_)).mp h1
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨φ x, ⟨mem_image_of_mem φ hx.1, ?_⟩, rfl⟩
      show t k (φ.symm (φ x)) ∈ O
      rw [φ.symm_apply_apply]
      exact hx.2
    · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, h2⟩, rfl⟩
      replace h2 : t k (φ.symm (φ x)) ∈ O := h2
      rw [φ.symm_apply_apply] at h2
      exact ⟨_, ⟨x, ⟨hx, h2⟩, rfl⟩, rfl⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- **Perturbations along slices** are carried to perturbations along slices. -/
theorem IsFrameDiffeo.isSliced (h : IsFrameDiffeo G e' f φ) {he : IsLocalFrameOn I E ∞ e univ}
    (he' : IsLocalFrameOn I E ∞ e' univ) (ht : IsTwist e q) (ht' : IsTwist e' q)
    {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
    {R : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hP' : ∀ {A a : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsConnection I q a → ∀ i x,
      P'.deriv (pushForm he e' φ A) (pushForm he e' φ a) i (φ x) = ∑ k, R x i k • P.deriv A a k x)
    {κ : Type*} {Ω : Set M} {t : κ → M → ℝ} {Z : κ → Set M} (hP : P.IsSliced Ω t Z) :
    P'.IsSliced (φ '' Ω) (fun k y => t k (φ.symm y)) fun k => φ '' Z k where
  deriv_eq_zero {A a} hA ha h0 := by
    obtain ⟨A, hA₁, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' hA
    obtain ⟨a, ha₁, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' ha
    have h1 : P.deriv A a = 0 := hP.deriv_eq_zero hA₁ ha₁ fun i x hx => by
      have h2 : formIn he' e (fun i x => pushForm he e' φ a i (φ x)) = a := by
        simp only [pushForm_apply]
        exact formIn_formIn he' he a
      rw [← h2, formIn]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h0 j (φ x) fun ⟨x', hx', h3⟩ => hx (φ.injective h3 ▸ hx'), smul_zero]
    funext i y
    rw [← φ.apply_symm_apply y, hP' hA₁ ha₁, h1]
    simp
  deriv_smul {A a ψ} hA ha hψ := by
    obtain ⟨A, hA₁, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' hA
    obtain ⟨a, ha₁, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' ha
    have h1 : IsSliceFunction I G t Z fun x => ψ (φ x) :=
      { contMDiff := hψ.contMDiff.comp φ.contMDiff
        smul := fun g x => (congrArg ψ (h.map_smul g x)).trans (hψ.smul g _)
        eq_of_mem := fun l x y hx hy hxy => hψ.eq_of_mem l _ _ (mem_image_of_mem φ hx)
          (mem_image_of_mem φ hy) (by
            show t l (φ.symm (φ x)) = t l (φ.symm (φ y))
            rwa [φ.symm_apply_apply, φ.symm_apply_apply]) }
    have h2 : (fun i y => ψ y • pushForm he e' φ a i y) =
        pushForm he e' φ fun i x => ψ (φ x) • a i x := funext₂ fun i y => by
      simp only [pushForm, formIn, φ.apply_symm_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    funext i y
    rw [h2, ← φ.apply_symm_apply y, hP' hA₁ (ha₁.fun_smul h1.contMDiff h1.smul), hP' hA₁ ha₁,
      hP.deriv_smul hA₁ ha₁ h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable [BoundarylessManifold I M] [BoundarylessManifold I N]

/-- **Slicings on another framed manifold.** -/
theorem IsFrameDiffeo.exists_isSlicedBy (h : IsFrameDiffeo G e' f φ)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist e' q) {κ κ' : Type}
    {τ : M → ℝ} {Φ : κ → TorusEnd e G} (hτ : IsEndSystem τ Φ) {τ' : N → ℝ}
    {Φ' : κ' → TorusEnd f G} (hτ' : IsEndSystem τ' Φ') {K : Set M} (hK : IsCompact K)
    (hO : ∀ x ∉ K, frameMatrix he e' x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ T, ∀ {r a b : ℝ} (hr : 0 ≤ r) (ha : r < a), T ≤ r → ∃ (r' : ℝ) (S' : Slicing G hf τ' r'),
      ∀ {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
        {R : M → Matrix (Fin 3) (Fin 3) ℝ}, P'.support = φ '' P.support →
        (∀ {A a : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsConnection I q a → ∀ i x,
          P'.deriv (pushForm he e' φ A) (pushForm he e' φ a) i (φ x) =
            ∑ k, R x i k • P.deriv A a k x) →
        P.IsSlicedBy ((default : Slicing G he τ r).withEnds hτ.toIsTorusTime hr ha b) →
          P'.IsSlicedBy S' := by
  -- far out the times differ by constants
  obtain ⟨T₁, hT₁⟩ := hτ.exists_mfderiv_comp_eq hτ' hf φ hK fun x hx => by
    have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 (hO x hx)
    have h2 : frameMatrix he' e x = (frameMatrix he e' x)ᵀ := by
      rw [← mul_one (frameMatrix he' e x), ← (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 h1.1,
        ← mul_assoc, frameMatrix_mul_symm he' he, one_mul]
    refine ⟨frameMatrix he' e x, h2 ▸ Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨Unitary.star_mem h1.1, (Matrix.det_transpose _).trans h1.2⟩, fun i => ?_⟩
    conv_lhs => rw [← sum_frameMatrix_smul he' e i x]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ =>
      ((mfderiv I I φ x).map_smul _ _).trans (congrArg (_ • ·) (h.mfderiv_eq x j)))
  have hc : Continuous τ := hτ.contMDiff.continuous
  have hc' : Continuous fun x => τ' (φ x) := hτ'.contMDiff.continuous.comp φ.continuous
  obtain ⟨T₂, hT₂⟩ := ((hτ'.isCompact_le 0).image φ.symm.continuous).bddAbove_image hc.continuousOn
  have hpos (x : M) (hx : max T₁ T₂ < τ x) : 0 < τ' (φ x) := lt_of_not_ge fun h1 =>
    ((le_max_right _ _).trans_lt hx).not_ge
      (hT₂ (mem_image_of_mem τ ⟨φ x, h1, φ.symm_apply_apply x⟩))
  have hder (x : M) (hx : max T₁ T₂ < τ x) (i : Fin 4) :
      frameDeriv f i (fun y => τ (φ.symm y)) (φ x) = frameDeriv f i τ' (φ x) := by
    have h1 := h.isFrameIdentification.frameDeriv_comp (mem_univ x) i (f := fun y => τ (φ.symm y))
      ((hτ.contMDiff.comp φ.symm.contMDiff).mdifferentiableAt (by simp))
    have h2 := h.isFrameIdentification.frameDeriv_comp (mem_univ x) i
      (hτ'.contMDiff.mdifferentiableAt (by simp))
    have h3 : (fun y => τ (φ.symm y)) ∘ φ = τ := funext fun x => congrArg τ (φ.symm_apply_apply x)
    refine h1.symm.trans (Eq.trans ?_ h2)
    refine (congrArg (frameDeriv e' i · x) h3).trans ?_
    rw [frameDeriv_eq_sum_frameMatrix_smul he]
    refine Eq.trans ?_ (frameDeriv_eq_sum_frameMatrix_smul he e' i _ x).symm
    exact Finset.sum_congr rfl fun j _ =>
      congrArg _ (hT₁ x ((le_max_left _ _).trans_lt hx) j).symm
  refine ⟨max T₁ T₂, fun {r a b} hr ha hTr => ?_⟩
  set S := (default : Slicing G he τ r).withEnds hτ.toIsTorusTime hr ha b
  obtain ⟨r', hr'⟩ := (hτ.isCompact_le (max r (b + 1))).bddAbove_image hc'.continuousOn
  have hSr (y : N) (hy : r' < τ' y) : max r (b + 1) < τ (φ.symm y) := by
    refine lt_of_not_ge fun h1 => hy.not_ge ?_
    have h2 := hr' (mem_image_of_mem (fun x => τ' (φ x)) (x := φ.symm y) h1)
    rwa [φ.apply_symm_apply] at h2
  have hneck (l : S.index) :
      IsNeck hf (fun y => S.time l (φ.symm y)) (φ '' S.neck l) (S.times l) := by
    have hM := S.isNeckSystem.isNeck l
    obtain ⟨ht0, hl⟩ : S.time l = τ ∧ ∀ x ∈ S.neck l, max T₁ T₂ < τ x := by
      rcases l with l | k
      · exact l.elim
      · refine ⟨rfl, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hτ.apply_coord k (hr.trans_lt hy.1)]
        exact hTr.trans_lt hy.1
    have hN (x : M) (hx : x ∈ S.neck l) : ∃ k, φ x ∈ (Φ' k).coord '' slab (Ioi 0) := by
      obtain ⟨k, y, hy, h1⟩ := hτ'.exists_coord_eq (hpos x (hl x hx))
      exact ⟨k, y, (hpos x (hl x hx)).trans_eq hy.symm, h1⟩
    rw [ht0] at hM ⊢
    exact
      { isOpen := φ.toHomeomorph.isOpenMap _ hM.isOpen
        contMDiffOn := (hτ.contMDiff.comp φ.symm.contMDiff).contMDiffOn
        sum_sq := by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨k, hk⟩ := hN x hx
          simp only [hder x (hl x hx)]
          exact (hτ'.isNeck hf k isOpen_Ioi ordConnected_Ioi subset_rfl).sum_sq _ hk
        frameDeriv_frameDeriv := by
          rintro _ i j ⟨x, hx, rfl⟩
          obtain ⟨k, hk⟩ := hN x hx
          have h1 : frameDeriv f j (fun y => τ (φ.symm y)) =ᶠ[𝓝 (φ x)] frameDeriv f j τ' := by
            filter_upwards [(φ.toHomeomorph.isOpenMap _ hM.isOpen).mem_nhds
              (mem_image_of_mem φ hx)]
            rintro _ ⟨x', hx', rfl⟩
            exact hder x' (hl x' hx') j
          rw [frameDeriv_eq_of_eventuallyEq h1]
          simp only [hder x (hl x hx)]
          exact (hτ'.isNeck hf k isOpen_Ioi ordConnected_Ioi subset_rfl).frameDeriv_frameDeriv
            _ i j hk
        isOpen_times := hM.isOpen_times
        ordConnected := hM.ordConnected
        mapsTo := by
          rintro _ ⟨x, hx, rfl⟩
          show τ (φ.symm (φ x)) ∈ S.times l
          rw [φ.symm_apply_apply]
          exact hM.mapsTo hx
        isCompact_inter := fun K' hK' hKT => by
          refine (congrArg IsCompact (Subset.antisymm ?_ ?_)).mp
            ((hM.isCompact_inter K' hK' hKT).image φ.continuous)
          · rintro _ ⟨x, hx, rfl⟩
            refine ⟨mem_image_of_mem φ hx.1, ?_⟩
            show τ (φ.symm (φ x)) ∈ K'
            rw [φ.symm_apply_apply]
            exact hx.2
          · rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
            replace h2 : τ (φ.symm (φ x)) ∈ K' := h2
            rw [φ.symm_apply_apply] at h2
            exact mem_image_of_mem φ ⟨hx, h2⟩ }
  let S' : Slicing G hf τ' r' :=
    { index := S.index
      free := φ '' S.free
      time := fun l y => S.time l (φ.symm y)
      neck := fun l => φ '' S.neck l
      times := S.times
      isNeckSystem := h.isNeckSystem S.isNeckSystem hneck
      time_smul := fun l g => by
        rintro _ ⟨x, hx, rfl⟩
        rw [h.symm_smul, φ.symm_apply_apply]
        exact S.time_smul l g x hx
      mem_free := fun y hy => ⟨φ.symm y, S.mem_free _ (hSr y hy), φ.apply_symm_apply y⟩
      notMem_neck := fun l y hy => by
        rintro ⟨x, hx, rfl⟩
        have h1 := hSr _ hy
        rw [φ.symm_apply_apply] at h1
        exact S.notMem_neck l x h1 hx }
  refine ⟨r', S', fun {P P' R} hsupp hP' hP => ⟨h.isSliced he' ht ht' hP' hP.1, fun y hy => ?_⟩⟩
  rw [hsupp] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hr' (mem_image_of_mem (fun x => τ' (φ x)) (hP.2 x hx))

end FurtherProofs.PropertyP
