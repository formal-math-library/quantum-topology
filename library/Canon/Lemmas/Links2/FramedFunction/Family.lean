import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Operations
import Canon.Lemmas.Links2.FramedFunction.Coordinates
import Canon.Lemmas.Links2.FramedFunction.Parametrization

/-!
# Families of framed functions

The conditions on a family of typical framed functions may be read in any local parametrisation.
Such families may be restricted to open parts of a family of manifolds and pulled back along maps of
the parameters.
-/

open Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

section Germ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : V} {f g : V → ℝ}

/-- The identity of an open subset of a vector space. -/
def idOn {S : Set V} (hS : IsOpen S) : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ where
  toPartialEquiv := PartialEquiv.ofSet S
  open_source := hS
  open_target := hS
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

variable [FiniteDimensional ℝ V]

/-- The frames of a non-degenerate critical point depend only on the function nearby. -/
theorem IsFramedMorsePoint.congr {k : ℕ} {v : Fin k → V} (hv : IsFramedMorsePoint 𝓘(ℝ, V) f p v)
    (h : f =ᶠ[𝓝 p] g) (hf : ContDiffAt ℝ ∞ f p) : IsFramedMorsePoint 𝓘(ℝ, V) g p v := by
  obtain ⟨S, hSf, hS, hp⟩ := mem_nhds_iff.1 h
  refine (isFramedMorsePoint_coord_iff (φ := idOn hS) hp (fun x hx => (hSf hx).symm) hf v).2 ?_
  rwa [show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (idOn hS) p = _ from mfderiv_id]

/-- The frames of a birth–death singularity depend only on the function nearby. -/
theorem IsFramedBirthDeathPoint.congr {k : ℕ} {v : Fin (k + 1) → V}
    (hv : IsFramedBirthDeathPoint 𝓘(ℝ, V) f p v) (h : f =ᶠ[𝓝 p] g) (hf : ContDiffAt ℝ ∞ f p) :
    IsFramedBirthDeathPoint 𝓘(ℝ, V) g p v := by
  obtain ⟨S, hSf, hS, hp⟩ := mem_nhds_iff.1 h
  refine (isFramedBirthDeathPoint_coord_iff (φ := idOn hS) hp (fun x hx => (hSf hx).symm) hf v).2 ?_
  rwa [show mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (idOn hS) p = _ from mfderiv_id]

end Germ

variable {r n d l m : ℕ} {k k' : ℤ} {M : Set (Total r d l)} {f f' : Total r d l → ℝ}
  {v v' : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} {x : Total r d l}
  {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}

/-- In a parametrisation a function depends only on its values on the family. -/
theorem IsParametrization.inMember_eventuallyEq (hc : IsParametrization M x c)
    (h : Set.EqOn f f' M) : inMember f x c =ᶠ[𝓝 0] inMember f' x c :=
  hc.eventually_mem.mono fun _ hy => h hy

/-- A smooth function is smooth in every parametrisation. -/
theorem IsParametrization.contDiffAt_inMember (hc : IsParametrization M x c)
    (hf : ∃ g : Ambient r d l → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝[M] x, f y = g y.toAmbient) :
    ContDiffAt ℝ ∞ (inMember f x c) 0 := by
  obtain ⟨g, hg, hgf⟩ := hf
  have h1 : ContDiffAt ℝ ∞ (fun y => g ((c y).1, (c y).2, x.2.2.1)) 0 := by
    have := hc.contDiffAt.self_of_nhds
    fun_prop
  exact h1.congr_of_eventuallyEq (hc.tendsto hgf)

/-- The functions of a family are smooth in every parametrisation. -/
theorem IsTypicalFamily.contDiffAt (h : IsTypicalFamily n k M f v) (hc : IsParametrization M x c) :
    ContDiffAt ℝ ∞ (inMember f x c) 0 :=
  hc.contDiffAt_inMember (h.exists_contDiff x hc.mem)

/-- The conditions at a point hold in every parametrisation. -/
theorem IsTypicalFamily.isTypicalPoint_of (h : IsTypicalFamily n k M f v)
    (hc : IsParametrization M x c) : IsTypicalPoint k M f v x c := by
  obtain ⟨c', hc', j, u', hu', h0, hj⟩ := h.isTypicalPoint x hc.mem
  obtain ⟨φ, hφs, hφ0, hφ⟩ := hc'.exists_change h.submersion hc
  have hφd := φ.isLocalDiffeomorphAt _ _ _ hφs
  have hφ1 : DifferentiableAt ℝ φ 0 := (hφd.mdifferentiableAt (by simp)).differentiableAt
  have hφb : Function.Surjective (fderiv ℝ φ 0) := by
    rw [← mfderiv_eq_fderiv]
    exact (hφd.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g' : EuclideanSpace ℝ (Fin n) → F}
      (hg : DifferentiableAt ℝ g' 0) (hφ : ∀ y ∈ φ.source, g' (φ y) = g y) :
      fderiv ℝ g 0 = (fderiv ℝ g' 0).comp (fderiv ℝ φ 0) := by
    have h2 : HasFDerivAt g' (fderiv ℝ g' 0) (φ 0) := by
      rw [hφ0]
      exact hg.hasFDerivAt
    exact ((h2.comp 0 hφ1.hasFDerivAt).congr_of_eventuallyEq (eventually_of_mem
      (φ.open_source.mem_nhds hφs) fun y hy => (hφ y hy).symm)).fderiv
  have hdc := hd (hc'.contDiffAt.self_of_nhds.differentiableAt (by simp)) hφ
  have hfs : ∀ y ∈ φ.source, inMember f x c y = inMember f x c' (φ y) := fun y hy => by
    simp only [inMember, hφ y hy]
  have hf : ContDiffAt ℝ ∞ (inMember f x c') (φ 0) := by
    rw [hφ0]
    exact h.contDiffAt hc'
  choose u hu using fun i => hφb (u' i)
  refine ⟨j, u, fun i => by rw [hdc, ContinuousLinearMap.comp_apply, hu, hu'], h0, ?_⟩
  obtain ⟨hj, hj0⟩ | ⟨hj, hjk⟩ | ⟨w', hj, hjk, hw⟩ := hj
  · refine .inl ⟨fun h1 => hj ?_, hj0⟩
    rw [hd ((h.contDiffAt hc').differentiableAt (by simp)) fun y hy => (hfs y hy).symm] at h1
    ext u
    obtain ⟨u, rfl⟩ := hφb u
    exact DFunLike.congr_fun h1 u
  · refine .inr (.inl ⟨(isFramedMorsePoint_coord_iff hφs hfs hf u).2 ?_, hjk⟩)
    let P (q : EuclideanSpace ℝ (Fin n)) : Prop := IsFramedMorsePoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c') q fun i => fderiv ℝ φ 0 (u i)
    rw [mfderiv_eq_fderiv]
    exact (congrArg P hφ0).mpr (by simpa only [P, hu] using hj)
  · obtain ⟨w, rfl⟩ := hφb w'
    refine .inr (.inr ⟨w, (isFramedBirthDeathPoint_coord_iff hφs hfs hf _).2 ?_, hjk, ?_⟩)
    · let P (q : EuclideanSpace ℝ (Fin n)) : Prop := IsFramedBirthDeathPoint
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c') q fun i : Fin (j + 1) =>
          fderiv ℝ φ 0 ((Fin.snoc u w : Fin (j + 1) → EuclideanSpace ℝ (Fin n)) i)
      have h1 : (fun i : Fin (j + 1) => fderiv ℝ φ 0 ((Fin.snoc u w :
          Fin (j + 1) → EuclideanSpace ℝ (Fin n)) i)) = Fin.snoc u' (fderiv ℝ φ 0 w) :=
        funext fun i => Fin.lastCases (by simp) (fun i => by simp [hu]) i
      rw [mfderiv_eq_fderiv]
      exact (congrArg P hφ0).mpr (by simpa only [P, h1] using hj)
    · rwa [hdc, ContinuousLinearMap.comp_apply]

/-- The functions of a family are continuous. -/
theorem IsTypicalFamily.continuousOn_function (h : IsTypicalFamily n k M f v) :
    ContinuousOn f M := fun x hx => by
  obtain ⟨g, hg, hgf⟩ := h.exists_contDiff x hx
  exact (hg.continuous.comp Total.isInducing_toAmbient.continuous).continuousWithinAt
    |>.congr_of_eventuallyEq hgf (hgf.self_of_nhdsWithin hx)

/-- Where the function is not critical there are no vectors. -/
theorem IsTypicalFamily.eq_zero (h : IsTypicalFamily n k M f v) (hc : IsParametrization M x c)
    (h0 : fderiv ℝ (inMember f x c) 0 ≠ 0) : v x = 0 := by
  obtain ⟨j, u, -, hv, ⟨-, rfl⟩ | ⟨hj, -⟩ | ⟨w, hj, -⟩⟩ := h.isTypicalPoint_of hc
  · exact funext fun i => hv i i.zero_le
  · exact absurd (Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 hj.1).1.2 h0
  · exact absurd (Manifold.isCriticalPoint_iff_fderiv.1 hj.1.exists_ker_eq_span.1).2 h0

/-- A family of typical framed functions restricts to the open parts of the family of manifolds. -/
theorem IsTypicalFamily.restrict (h : IsTypicalFamily n k M f v) {W : Set (Total r d l)}
    (hW : IsOpen W) (hf : Set.EqOn f f' (M ∩ W)) (hv : Set.EqOn v v' (M ∩ W)) :
    IsTypicalFamily n k (M ∩ W) f' v' where
  submersion x hx := by
    obtain ⟨W', hW', rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hW
    rw [Set.image_inter_preimage]
    exact (h.submersion x hx.1).inter_open hW' hx.2
  exists_contDiff x hx := by
    obtain ⟨g, hg, hgf⟩ := h.exists_contDiff x hx.1
    refine ⟨g, hg, ?_⟩
    filter_upwards [nhdsWithin_mono x Set.inter_subset_left hgf, self_mem_nhdsWithin] with y hy hyW
    exact (hf hyW).symm.trans hy
  isTypicalPoint x hx := by
    obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h.isTypicalPoint x hx.1
    have hcW := hc.inter (hW.mem_nhds hx.2)
    have hg := hcW.inMember_eventuallyEq hf
    refine ⟨c, hcW, j, u, fun i => by rw [← hv hx, hu], fun i hi => by rw [← hv hx, h0 i hi], ?_⟩
    obtain ⟨hj, hj0⟩ | ⟨hj, hjk⟩ | ⟨w, hj, hjk, hw⟩ := hj
    · exact .inl ⟨by rwa [← hg.fderiv_eq], hj0⟩
    · exact .inr (.inl ⟨hj.congr hg (h.contDiffAt hc), hjk⟩)
    · refine .inr (.inr ⟨w, hj.congr hg (h.contDiffAt hc), hjk, ?_⟩)
      refine (hw.mono_left (nhdsWithin_mono x fun y hy => ?_)).congr' ?_
      · exact ⟨hy.1.1, fun h => hy.2 (by rw [← hv hy.1, h])⟩
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hv hy.1]
  continuousOn i := by
    refine ((h.continuousOn i).mono fun y hy => ?_).congr fun y hy => ?_
    · exact ⟨hy.1.1, fun h => hy.2 (by rw [← hv hy.1, h])⟩
    · exact congrFun (hv hy.1).symm i

/-- Only the values on the family of manifolds matter. -/
theorem IsTypicalFamily.congr (h : IsTypicalFamily n k M f v) (hf : Set.EqOn f f' M)
    (hv : Set.EqOn v v' M) : IsTypicalFamily n k M f' v' := by
  have h1 := h.restrict isOpen_univ (fun x hx => hf hx.1) fun x hx => hv hx.1
  rwa [Set.inter_univ] at h1

/-- A family of typical framed functions may be pulled back along a map of the parameters. -/
theorem IsTypicalFamily.preimage (h : IsTypicalFamily n k M f v) (φ : Fin (m + 1) → Fin (l + 1)) :
    IsTypicalFamily n k (Total.map φ ⁻¹' M) (f ∘ Total.map φ) (v ∘ Total.map φ) where
  submersion := CobordismLurie.submersion_preimage_map h.submersion φ
  exists_contDiff x hx := by
    obtain ⟨g, hg, hgf⟩ := h.exists_contDiff _ hx
    refine ⟨g ∘ Ambient.map r d φ, hg.comp (Ambient.map r d φ).contDiff, ?_⟩
    exact (Total.continuous_map φ).continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy) hgf
  isTypicalPoint x hx := by
    obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h.isTypicalPoint _ hx
    refine ⟨c, hc, j, u, hu, h0, hj.imp_right (Or.imp_right ?_)⟩
    rintro ⟨w, hj, hjk, hw⟩
    exact ⟨w, hj, hjk, hw.comp ((Total.continuous_map φ).continuousWithinAt.tendsto_nhdsWithin
      fun _ hy => hy)⟩
  continuousOn i :=
    (h.continuousOn i).comp (Total.continuous_map φ).continuousOn fun _ hy => hy

/-- Typical framed functions are typical for larger bounds. -/
theorem IsTypicalFamily.mono (h : IsTypicalFamily n k M f v) (hk : k ≤ k') :
    IsTypicalFamily n k' M f v where
  submersion := h.submersion
  exists_contDiff := h.exists_contDiff
  isTypicalPoint x hx := by
    obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h.isTypicalPoint x hx
    exact ⟨c, hc, j, u, hu, h0, hj.imp_right (Or.imp (And.imp_right hk.trans')
      fun ⟨w, hj, hjk, hw⟩ => ⟨w, hj, hjk.trans_le hk, hw⟩)⟩
  continuousOn := h.continuousOn

end Published2.FramedFunction
