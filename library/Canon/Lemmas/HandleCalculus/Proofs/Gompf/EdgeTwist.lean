/-
The twist along an edge changes the Arf invariants of the triangles at this edge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EdgeLink
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SheetParity
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SheetType
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Twist

/-!
# The twist along an edge

Let a map to a closed four-manifold be standard over the edges of a triangulation, and regular over
the triangles.  It is followed by a map of the target that moves the points near a sphere about one
edge.  This adds a handle to the surface over each triangle at this edge.  Neither of its two tubes
is good, so the Arf invariants of these triangles change.

## Main results

* `HandleCalculus.Gompf.hasArf_twistMap_comp`: the new Arf invariant.
* `HandleCalculus.Gompf.exists_twist`: the twist along an edge.
-/

open Set Function Filter Topology
open Complex (orthonormalBasisOneI)
open EulerVect (mem_simplex_iff_carrier_subset)
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {κ : ℂ × OnePoint ℂ → N.carrier} {D : Set N.carrier} {a : ZMod 2}

/-! ### The map near a point -/

/-- Off a compact part of the product of a disc and a sphere nothing changes. -/
theorem eventuallyEq_twistMap_comp (hκ : IsOpenEmbedding κ) {f : M.carrier → N.carrier}
    (hf : Continuous f) {p : M.carrier} (hp : f p ∉ κ '' sheetCore) :
    twistMap κ ∘ f =ᶠ[𝓝 p] f := by
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((isCompact_sheetCore.image hκ.continuous).isClosed.isOpen_compl.mem_nhds hp)] with q hq
  exact twistMap_eq_self hκ.injective hq

/-- Off the product of a disc and a sphere the map stays standard. -/
theorem IsStandardAt.twist {f : M.carrier → N.carrier} {q : N.carrier} (h : IsStandardAt f q)
    (hκ : IsOpenEmbedding κ) (hf : Continuous f) (hq : q ∉ range κ) :
    IsStandardAt (twistMap κ ∘ f) q := by
  refine h.congr (fun p hp => eventuallyEq_twistMap_comp hκ hf fun h => hq ?_) fun p hp => ?_
  · exact hp ▸ image_subset_range _ _ h
  · have h1 : f p ∉ range κ := fun h1 => hq (hp ▸ (twistMap_mem_range_iff hκ.injective).2 h1)
    exact (twistMap_of_notMem_range h1).symm.trans hp

/-- A tube is moved in its normal directions. -/
theorem IsCellTube.shift {k l : ℕ} {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    (c : EuclideanSpace ℝ (Fin l)) : IsCellTube N fun p : CellModel k l => φ (p.1, c + p.2) := by
  let Φ : EuclideanSpace ℝ (Fin l) ≃ₘ^∞⟮𝓡 l, 𝓡 l⟯ EuclideanSpace ℝ (Fin l) :=
    { toEquiv := Equiv.addLeft c
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have h1 : IsPositive (Manifold.Orientation.euclidean l) (Manifold.Orientation.euclidean l)
      fun x => c + x := ⟨Φ.isLocalDiffeomorph, Manifold.Orientation.euclidean_preserves_add_left c⟩
  have h2 := (show IsPositive _ N.orientation φ from ⟨hφ.isLocalDiffeomorph, hφ.preserves⟩).comp
    (h1.id_prodMap (o := Manifold.Orientation.euclidean k))
  exact ⟨h2.1, hφ.injective.comp (injective_id.prodMap (add_right_injective c)), h2.2⟩

/-! ### The handle over a triangle -/

section Handle

variable {f : C(M.carrier, N.carrier)} {y : ℂ}

/-- The new points over a triangle are regular. -/
theorem isRegularOver_twistMap_comp (hκ : IsOpenEmbedding κ)
    (hκt : IsCellTube N fun p : CellModel 2 2 =>
      κ (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2))
    (hf : IsStandardOver f (range κ)) (hy : ‖y‖ < 1 / 8) (hD : ∀ x z, κ (x, z) ∈ D ↔ z = y)
    {p : M.carrier} (hp : f p ∈ range κ) (hpD : twistMap κ (f p) ∈ D) :
    IsRegularOver (twistMap κ ∘ f) D p := by
  set φ : CellModel 2 2 → N.carrier := fun p =>
    κ (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2) with hφ
  obtain ⟨⟨x, z⟩, hxz⟩ := id hp
  rw [← hxz, twistMap_apply hκ.injective, hD] at hpD
  obtain ⟨w, rfl : z = w, hw, hs⟩ := sheetMap_eq_coe_iff.1 hpD
  have hφp : φ (planes (x, w)) = f p := by
    rw [← hxz]
    simp [hφ, planes]
  let c : M.carrier → CellModel 2 2 := fun q => invFun φ (f q)
  have hφi : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ (invFun φ) (f p) :=
    hφp ▸ hκt.isLocalDiffeomorphAt_invFun _
  have hc : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ c p :=
    (hf.isLocalDiffeomorphAt hp).comp _ _ hφi
  have hcp : c p = planes (x, w) := by
    show invFun φ (f p) = _
    rw [← hφp, leftInverse_invFun hκt.injective]
  let S : CellModel 2 2 → EuclideanSpace ℝ (Fin 2) := fun r =>
    orthonormalBasisOneI.repr (sheet (planes.symm r))
  have hF : twistMap κ ∘ f =ᶠ[𝓝 p] fun q => φ ((c q).1, S (c q)) := by
    have h1 : planes.symm (c p) ∈ sheetDomain := by
      rw [hcp, planes.symm_apply_apply]
      exact hw
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
        (hκt.isOpen_range.mem_nhds ⟨_, hφp⟩),
      (planes.symm.continuous.continuousAt.comp hc.contMDiffAt.continuousAt).preimage_mem_nhds
        (isOpen_sheetDomain.mem_nhds h1)] with q hq hq'
    have h2 : f q = κ ((planes.symm (c q)).1, (planes.symm (c q)).2) := (invFun_eq hq).symm
    show twistMap κ (f q) = _
    rw [h2, twistMap_apply hκ.injective, sheetMap_coe_of_mem (p := planes.symm (c q)) hq']
    simp only [hφ, S, LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- the function of the sheet is regular
  have hS : ∀ᶠ r in 𝓝 (c p), ContDiffAt ℝ ∞ S r := by
    have h1 : planes.symm (c p) ∈ sheetDomain := by
      rw [hcp, planes.symm_apply_apply]
      exact hw
    filter_upwards [planes.symm.continuous.continuousAt.preimage_mem_nhds
      (isOpen_sheetDomain.mem_nhds h1)] with r hr
    exact orthonormalBasisOneI.repr.contDiff.contDiffAt.comp r
      ((contDiffAt_sheet hr).comp r planes.symm.contDiff.contDiffAt)
  have hψ := hκt.shift (orthonormalBasisOneI.repr y)
  refine ⟨_, hψ, fun r => ?_, ?_, ?_, ?_⟩
  · simp only [hφ, hD, OnePoint.coe_eq_coe, map_add, LinearIsometryEquiv.symm_apply_apply,
      add_eq_left, LinearIsometryEquiv.map_eq_zero_iff]
  · refine ⟨(orthonormalBasisOneI.repr x, 0), ?_⟩
    show _ = twistMap κ (f p)
    rw [← hxz, twistMap_apply hκ.injective, hpD]
    simp only [hφ, add_zero, LinearIsometryEquiv.symm_apply_apply]
  · have h1 : ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ c q := by
      obtain ⟨Φ, hΦ, hcΦ⟩ := id hc
      exact (Φ.open_source.eventually_mem hΦ).mono fun q hq => ⟨Φ, hq, hcΦ⟩
    filter_upwards [hF.eventuallyEq_nhds, h1, hc.contMDiffAt.continuousAt.eventually hS]
      with q h2 h3 h4
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
    have h5 : ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
        (fun r : CellModel 2 2 => (r.1, S r)) (c q) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiffAt_fst.prodMk h4).contMDiffAt
    exact (hκt.isLocalDiffeomorph _).contMDiffAt.comp q (h5.comp q h3.contMDiffAt)
  · have h1 : (fun q =>
        (invFun (fun r : CellModel 2 2 => φ (r.1, orthonormalBasisOneI.repr y + r.2))
          ((twistMap κ ∘ f) q)).2) =ᶠ[𝓝 p] (fun r => S r - orthonormalBasisOneI.repr y) ∘ c := by
      filter_upwards [hF] with q hq
      have h2 := leftInverse_invFun hψ.injective ((c q).1, S (c q) - orthonormalBasisOneI.repr y)
      rw [hq]
      simp only [add_sub_cancel] at h2
      exact congrArg Prod.snd h2
    have h3 : DifferentiableAt ℝ S (c p) := hS.self_of_nhds.differentiableAt (by simp)
    have h4 : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡 2)
        (fun r => S r - orthonormalBasisOneI.repr y) (c p) (fderiv ℝ S (c p)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (h3.hasFDerivAt.sub_const _).hasMFDerivAt
    have h5 : Surjective (fderiv ℝ S (c p)) := by
      have h6 : planes.symm (c p) = (x, w) := by rw [hcp, planes.symm_apply_apply]
      have h7 : HasFDerivAt S
          ((orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] _).comp
            ((fderiv ℝ sheet (x, w)).comp (planes.symm : CellModel 2 2 →L[ℝ] ℂ × ℂ))) (c p) :=
        orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp _
          (HasFDerivAt.comp (g := sheet) (c p) (h6 ▸ ((contDiffAt_sheet hw).differentiableAt
            (by simp)).hasFDerivAt) planes.symm.hasFDerivAt)
      rw [h7.fderiv]
      exact orthonormalBasisOneI.repr.surjective.comp ((surjective_fderiv_sheet hw
        (hs ▸ hy.trans (by norm_num))).comp planes.symm.surjective)
    rw [h1.mfderiv_eq, (h4.comp p (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact h5.comp (hc.mfderivToContinuousLinearEquiv (by simp)).surjective

/-- **The new handle** over a triangle. -/
theorem isHandle_comp_sheetHandle (hκ : IsOpenEmbedding κ)
    (hκt : IsCellTube N fun p : CellModel 2 2 =>
      κ (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2))
    (hD : ∀ x z, κ (x, z) ∈ D ↔ z = y) {j : ℂ × ℂ → M.carrier}
    (hj : IsCellTube M fun p : CellModel 2 2 =>
      j (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2))
    (hfj : ∀ p, f (j p) = κ (p.1, p.2)) : IsHandle (twistMap κ ∘ f) D (j ∘ sheetHandle y) := by
  have hjs : j ∘ sheetHandle y = (fun p : CellModel 2 2 =>
      j (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2)) ∘
        (planes ∘ sheetHandle y) :=
    funext fun q => congrArg j (planes.symm_apply_apply (sheetHandle y q)).symm
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p _ q _ h => ?_, _,
    hκt.shift (orthonormalBasisOneI.repr y), fun r => ?_, fun p hp => ?_⟩
  · rw [hjs]
    exact (isLocalDiffeomorphAt_sheetHandle y hp 0).1.comp _ _ (hj.isLocalDiffeomorph _)
  · rw [hjs]
    exact (hj.preserves _).comp (isLocalDiffeomorphAt_sheetHandle y hp 0).2
      ((hj.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_sheetHandle y hp 0).1.mdifferentiableAt (by simp))
  · rw [hjs] at h
    exact (Prod.ext_iff.1 (injective_sheetHandle y (planes.injective (hj.injective h)))).1
  · simp only [hD, OnePoint.coe_eq_coe, map_add, LinearIsometryEquiv.symm_apply_apply,
      add_eq_left, LinearIsometryEquiv.map_eq_zero_iff]
  · filter_upwards [eventually_sheet_sheetHandle y hp 0] with q ⟨h1, h2⟩
    refine ⟨orthonormalBasisOneI.repr (sheetHandle y q).1, ?_⟩
    show twistMap κ (f (j _)) = _
    rw [hfj, twistMap_apply hκ.injective, sheetMap_coe_of_mem h1, h2]
    simp only [map_add, LinearIsometryEquiv.symm_apply_apply]

/-- **The twist changes the Arf invariant.** -/
theorem hasArf_twistMap_comp (hκ : IsOpenEmbedding κ)
    (hκt : IsCellTube N fun p : CellModel 2 2 =>
      κ (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2))
    (hf : IsStandardOver f (range κ)) (hy : ‖y‖ < 1 / 8) (hD : ∀ x z, κ (x, z) ∈ D ↔ z = y)
    (hr : ∀ p, f p ∈ D → IsStandardAt f (f p) ∨ IsRegularOver f D p) {g : ℕ}
    {e : Fin g → HandleModel → M.carrier} (hg : Surface.IsOfType ↥(f ⁻¹' D) g 1 0)
    (he : ∀ i, IsHandle f D (e i))
    (hd : Pairwise fun i j => Disjoint ((fun p => e i (p, 0)) '' wedge)
      ((fun p => e j (p, 0)) '' wedge))
    (hκe : ∀ i, ∀ p ∈ wedge, f (e i (p, 0)) ∉ range κ) :
    HasArf (twistMap κ ∘ f) D
      ((∑ i, tubeParity (firstTube (e i)) * tubeParity (secondTube (e i))) + 1) := by
  have : Nonempty M.carrier := (hf (κ (0, .infty)) (mem_range_self _)).nonempty
  obtain ⟨k, hk1, hk2, hk3⟩ := hf.exists_inverse hκ.isOpen_range
  let j : ℂ × ℂ → M.carrier := fun p => k (κ (p.1, p.2))
  have hfj : ∀ p, f (j p) = κ (p.1, p.2) := fun p => hk1 _ (mem_range_self _)
  have hj : IsCellTube M fun p : CellModel 2 2 =>
      j (orthonormalBasisOneI.repr.symm p.1, orthonormalBasisOneI.repr.symm p.2) := by
    have h1 := fun p : CellModel 2 2 => hk3 (κ (orthonormalBasisOneI.repr.symm p.1,
      orthonormalBasisOneI.repr.symm p.2)) (mem_range_self _)
    refine ⟨fun p => (hκt.isLocalDiffeomorph p).comp _ _ (h1 p).1, fun p q h => hκt.injective ?_,
      fun p => Manifold.Orientation.PreservesAt.comp (g := k) (h1 p).2 (hκt.preserves p)
        ((h1 p).1.mdifferentiableAt (by simp))
        ((hκt.isLocalDiffeomorph p).mdifferentiableAt (by simp))⟩
    exact (hfj _).symm.trans ((congrArg f h).trans (hfj _))
  have hfκ : ∀ {p}, f p ∉ range κ → twistMap κ ∘ f =ᶠ[𝓝 p] f := fun {p} hp =>
    eventuallyEq_twistMap_comp hκ f.continuous fun h => hp (image_subset_range _ _ h)
  refine ⟨fun p hp => ?_, g + 1, Fin.cons (j ∘ sheetHandle y) e, ?_, ?_, ?_, ?_⟩
  · by_cases hpκ : f p ∈ range κ
    · exact .inr (isRegularOver_twistMap_comp hκ hκt hf hy hD hpκ hp)
    · have h1 : (twistMap κ ∘ f) p = f p := twistMap_of_notMem_range hpκ
      rw [h1] at hp ⊢
      exact (hr p hp).imp (fun h => h.twist hκ f.continuous hpκ) fun h => h.congr (hfκ hpκ)
  · have hji : IsOpenEmbedding j := by
      have h1 := (hj.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
        hj.injective).comp planes.toHomeomorph.isOpenEmbedding
      convert h1 using 1
      exact funext fun q => congrArg j (planes.symm_apply_apply q).symm
    have h1 : (twistMap κ ∘ f) ⁻¹' D =
        f ⁻¹' D \ range j ∪ j '' {p | p ∈ sheetDomain ∧ sheet p = y} := by
      ext p
      refine ⟨fun hp => ?_, ?_⟩
      · by_cases hpκ : f p ∈ range κ
        · obtain ⟨⟨x, z⟩, hxz⟩ := id hpκ
          have hp' : twistMap κ (f p) ∈ D := hp
          rw [← hxz, twistMap_apply hκ.injective, hD] at hp'
          obtain ⟨w, rfl, hw, hs⟩ := sheetMap_eq_coe_iff.1 hp'
          exact .inr ⟨(x, w), ⟨hw, hs⟩, (congrArg k hxz).trans (hk2 p hpκ)⟩
        · refine .inl ⟨?_, fun ⟨q, hq⟩ => hpκ (hq ▸ hfj q ▸ mem_range_self _)⟩
          show f p ∈ D
          rwa [← twistMap_of_notMem_range hpκ]
      · rintro (⟨hp, hpj⟩ | ⟨q, ⟨hq, hs⟩, rfl⟩)
        · have hpκ : f p ∉ range κ := fun hpκ => by
            obtain ⟨⟨x, z⟩, hxz⟩ := id hpκ
            obtain rfl := (hD x z).1 (hxz ▸ hp)
            exact hpj ⟨(x, y), (congrArg k hxz).trans (hk2 p hpκ)⟩
          show twistMap κ (f p) ∈ D
          rwa [twistMap_of_notMem_range hpκ]
        · show twistMap κ (f (j q)) ∈ D
          rw [hfj, twistMap_apply hκ.injective, sheetMap_coe_of_mem hq, hD, hs]
    rw [h1]
    refine isOfType_sheet hji hg hy fun p => ?_
    show f (j p) ∈ D ↔ _
    rw [hfj, hD, OnePoint.coe_eq_coe]
  · exact Fin.cases (isHandle_comp_sheetHandle hκ hκt hD hj hfj) fun i =>
      (he i).congr fun p hp => hfκ (hκe i p hp)
  · have h1 : ∀ i, Disjoint ((fun p => (j ∘ sheetHandle y) (p, 0)) '' wedge)
        ((fun p => e i (p, 0)) '' wedge) := fun i => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, -, rfl⟩ ⟨q, hq, h⟩
      refine hκe i q hq ?_
      rw [show e i (q, 0) = j _ from h, hfj]
      exact mem_range_self _
    intro i i'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i' <;> intro hii'
    · exact (hii' rfl).elim
    · exact h1 i'
    · exact (h1 i).symm
    · exact hd fun h => hii' (congrArg Fin.succ h)
  · rw [Fin.sum_univ_succ, Fin.cons_zero, (tubeParity_sheetHandle hj y).1,
      (tubeParity_sheetHandle hj y).2, mul_one, add_comm]
    simp only [Fin.cons_succ]

end Handle

/-- **The twist along an edge** changes the Arf invariants of the triangles at this edge. -/
theorem exists_twist {T : TriangulationB N.carrier} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    {f : C(M.carrier, N.carrier)} (hf : IsStandardOver f (skeleton T 2)) {o : T.Simplex 2 → ZMod 2}
    (ho : ∀ s : T.Simplex 2, HasArf f (T.simplex s.1) (o s)) (t : T.Simplex 1) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ IsStandardOver g (skeleton T 2) ∧
      ∀ s : T.Simplex 2, HasArf g (T.simplex s.1) (o s + if t.1 ⊆ s.1 then 1 else 0) := by
  choose n e hn he hd hoe using fun s => (ho s).exists_isHandle
  -- the part of the target where the map is standard, without the circles of the handles
  let K : Set N.carrier := ⋃ s, ⋃ i, (fun p => f (e s i (p, 0))) '' wedge
  have hK : IsClosed K := isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun i =>
    (isCompact_wedge.image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt
      (f.continuous.continuousAt.comp (f := fun p => e s i (p, 0))
        (((he s i).isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.comp (f := fun p => (p, 0))
          (by fun_prop)))).isClosed
  obtain ⟨κ, hκ, hκO⟩ := exists_isLinkChart hT t
    ((isOpen_setOf_isStandardAt f.continuous).inter hK.isOpen_compl) (by
      have h1 := carrier_simplexDisc (s := t) 0
      refine ⟨_, mem_simplex_iff_carrier_subset.2 h1.le, hf _ ((congrArg _ h1).trans t.2.2).le,
        fun h => ?_⟩
      obtain ⟨s, h⟩ := mem_iUnion.1 h
      obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 h
      have h2 := congrArg Finset.card (((he s i).carrier_eq hp).symm.trans
        ((congrArg (EulerVect.carrier T) h).trans h1))
      rw [s.2.2, t.2.2] at h2
      omega)
  have hκi := hκ.isOpenEmbedding
  obtain ⟨φ, hφ, hκφ⟩ := hκ.exists_isCellTube
  let g : C(N.carrier, N.carrier) := ⟨twistMap κ, continuous_twistMap hκi⟩
  have hg : (ContinuousMap.id N.carrier).Homotopic g :=
    hφ.homotopic_id (isCompact_sheetCore.image hκi.continuous).isClosed
      ((image_subset_range _ _).trans hκφ) (fun q hq => twistMap_eq_self hκi.injective hq)
      fun q hq => by
        by_cases h : q ∈ range κ
        · exact hκφ ((twistMap_mem_range_iff hκi.injective).2 h)
        · exact mem_of_eq_of_mem (twistMap_of_notMem_range h) hq
  refine ⟨g.comp f, hg.comp (.refl f), fun q hq => (hf q hq).twist hκi f.continuous
    (disjoint_left.1 hκ.disjoint_skeleton hq), fun s => ?_⟩
  split_ifs with hts
  · obtain ⟨y, hy, hD⟩ := hκ.exists_forall_mem_iff s hts
    rw [hoe s]
    exact hasArf_twistMap_comp hκi hκ.isCellTube (fun q hq => (hκO hq).1) hy hD
      (ho s).isRegularOver (hn s) (he s) (hd s) fun i p hp h =>
        (hκO h).2 (mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨i, p, hp, rfl⟩⟩)
  · have h1 : ∀ {q}, q ∈ T.simplex s.1 → q ∉ range κ := fun {q} hq =>
      disjoint_left.1 (hκ.disjoint_simplex s hts) hq
    rw [add_zero]
    refine (ho s).congr (fun p hp => eventuallyEq_twistMap_comp hκi f.continuous fun h =>
      h1 hp (image_subset_range _ _ h)) fun p hp => ?_
    have h2 : f p ∉ range κ := fun h2 => h1 hp ((twistMap_mem_range_iff hκi.injective).2 h2)
    exact (twistMap_of_notMem_range h2).subst (motive := (· ∈ T.simplex s.1)) hp

end HandleCalculus.Gompf
