/-
The genus and the parameters of a stabilised trisection.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.HandleCalculus.AdaptedBall.Sum
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Topology.OpenUnionPathConnected
import Canon.Lemmas.Trisection.SphereTrisection
import Mathlib.Analysis.Convex.Contractible

/-!
# The genus and the parameters of a stabilised trisection

A piece, or the common face of two pieces, of a connected sum at a point of the surface is the
union of the two summands less the centres of the balls, and the two parts meet in a contractible
set, a convex cone less its vertex.  So by van Kampen its fundamental group is the free product of
those of the summands, and the ranks of these free groups add.

## Main results

* `HandleCalculus.IsTrisection.nonempty_mulEquiv_piece`: the fundamental group of the piece `c`
  is free of rank `k c`.
* `HandleCalculus.IsTrisection.nonempty_mulEquiv_face`: that of a common face is free of rank `g`.
* `HandleCalculus.IsTrisection.nonempty_homeomorph_surface`: the triple intersection is the
  standard closed surface of genus `g`.
* `HandleCalculus.IsStabilisation.exists_mulEquiv_freeGroup`: the pieces and faces of a stabilised
  trisection are path connected with free groups of rank `k + Pi.single i 1` and `g + 1`.
* `HandleCalculus.IsStabilisation.genus_parameters_eq`: a stabilisation raises the genus and one
  parameter by one.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

section Groups

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphic path-connected spaces have isomorphic fundamental groups at any base points. -/
theorem nonempty_mulEquiv_congr [PathConnectedSpace Y] (e : X ≃ₜ Y) (x : X) (y : Y) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) :=
  ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y)⟩

/-- A free product with a trivial group is the other factor. -/
theorem nonempty_mulEquiv_coprod_of_subsingleton (G H : Type*) [Monoid G] [Monoid H]
    [Subsingleton H] : Nonempty (Monoid.Coprod G H ≃* G) :=
  ⟨MonoidHom.toMulEquiv Monoid.Coprod.fst Monoid.Coprod.inl
    (Monoid.Coprod.hom_ext rfl (MonoidHom.ext fun x => by
      rw [Subsingleton.elim x 1, map_one, map_one]))
    Monoid.Coprod.fst_comp_inl⟩

/-- The free product of free groups of ranks `k` and `l` is free of rank `k + l`. -/
theorem nonempty_mulEquiv_coprod_freeGroup (k l : ℕ) :
    Nonempty (Monoid.Coprod (FreeGroup (Fin k)) (FreeGroup (Fin l)) ≃*
      FreeGroup (Fin (k + l))) := by
  refine ⟨MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (FreeGroup.map (Fin.castAdd l)) (FreeGroup.map (Fin.natAdd k)))
    (FreeGroup.lift (Fin.addCases (fun a => Monoid.Coprod.inl (FreeGroup.of a))
      fun b => Monoid.Coprod.inr (FreeGroup.of b))) ?_ ?_⟩
  · refine Monoid.Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a => ?_)
      (FreeGroup.ext_hom _ _ fun b => ?_) <;> simp
  · refine FreeGroup.ext_hom _ _ fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

/-- If two open sets cover a path-connected space and their common part is contractible, the
fundamental group is the free product of those of the two sets. -/
theorem nonempty_mulEquiv_union [PathConnectedSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hW : ContractibleSpace ↥(U ∩ V))
    (x : X) (u : U) (v : V) :
    Nonempty (FundamentalGroup X x ≃*
      Monoid.Coprod (FundamentalGroup U u) (FundamentalGroup V v)) := by
  have hWc : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨w, hwU, hwV⟩ := hWc.nonempty
  have hUc := isPathConnected_left_of_union hU hV hUV hWc
  have hVc := isPathConnected_left_of_union hV hU (by rw [union_comm, hUV])
    (by rwa [inter_comm])
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have := isPathConnected_iff_pathConnectedSpace.1 hVc
  obtain ⟨e, -, -⟩ := FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union hU hV hUV hUc hVc
    hWc hwU hwV inferInstance
  obtain ⟨ex⟩ := nonempty_mulEquiv_congr (Homeomorph.refl X) x w
  obtain ⟨eu⟩ := nonempty_mulEquiv_congr (Homeomorph.refl U) ⟨w, hwU⟩ u
  obtain ⟨ev⟩ := nonempty_mulEquiv_congr (Homeomorph.refl V) ⟨w, hwV⟩ v
  exact ⟨(ex.trans e.symm).trans (eu.coprodCongr ev)⟩

end Groups

section Cone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : Set E} {e : E}

/-- A convex cone less its vertex is contractible if it holds a point but not its opposite. -/
theorem contractibleSpace_cone_diff_zero (hK : Convex ℝ K)
    (hcone : ∀ t : ℝ, 0 < t → ∀ x ∈ K, t • x ∈ K) (he : e ∈ K) (hne : -e ∉ K) :
    ContractibleSpace ↥(K \ {0}) := by
  have he0 : e ≠ 0 := fun h => hne (by simpa [h] using he)
  refine StarConvex.contractibleSpace (x := e) ?_ ⟨e, he, he0⟩
  intro y hy a b ha hb hab
  refine ⟨hK he hy.1 ha hb hab, fun h0 => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    exact hy.2 (by simpa using h0)
  · rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      subst hab
      exact he0 (by simpa using h0)
    · refine hne ?_
      have h : -e = (b / a) • y := by
        rw [mem_singleton_iff] at h0
        rw [eq_comm, ← add_eq_zero_iff_eq_neg]
        have := congrArg (fun z => (1 / a : ℝ) • z) h0
        simpa [smul_add, smul_smul, ha'.ne', div_eq_inv_mul, add_comm] using this
      exact h ▸ hcone _ (div_pos hb' ha') y hy.1

end Cone

section Subsets

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The trace of a set on another is their intersection. -/
theorem nonempty_homeomorph_preimage_val (A B : Set X) :
    Nonempty ((Subtype.val ⁻¹' B : Set A) ≃ₜ (A ∩ B : Set X)) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (Subtype.image_preimage_coe A B))⟩

/-- A map that embeds a set carries each of its parts homeomorphically onto its image. -/
theorem nonempty_homeomorph_image_of_subset {f : X → Y} {s t : Set X}
    (hf : IsEmbedding (s.domRestrict f)) (hts : t ⊆ s) : Nonempty (t ≃ₜ f '' t) := by
  have h : IsEmbedding fun x : t => f x := hf.comp (IsEmbedding.inclusion hts)
  exact ⟨h.toHomeomorph.trans (Homeomorph.setCongr (by ext; simp))⟩

variable [T1Space X] {φ : EuclideanSpace ℝ (Fin 4) → X} {A : Set X}
  {K : Set (EuclideanSpace ℝ (Fin 4))}

/-- Taking away the vertex of a conical chart of a set does not change its fundamental group. -/
theorem nonempty_mulEquiv_punctured (hφ : IsOpenEmbedding φ)
    (hA : φ ⁻¹' A = K) (hK : Convex ℝ K) (hK0 : ContractibleSpace ↥(K \ {0}))
    (hz : (0 : EuclideanSpace ℝ (Fin 4)) ∈ K) (hpc : IsPathConnected A) :
    IsPathConnected (A \ {φ 0}) ∧ ∀ (a : A) (a' : ↥(A \ {φ 0})),
      Nonempty (FundamentalGroup A a ≃* FundamentalGroup ↥(A \ {φ 0}) a') := by
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  let U : Set A := Subtype.val ⁻¹' {φ 0}ᶜ
  let V : Set A := Subtype.val ⁻¹' range φ
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_subtype_val
  have hV : IsOpen V := hφ.isOpen_range.preimage continuous_subtype_val
  have hUV : U ∪ V = univ := eq_univ_of_forall fun p =>
    (em ((p : X) = φ 0)).symm.imp id fun h => ⟨0, h.symm⟩
  have eU : A ∩ {φ 0}ᶜ = A \ {φ 0} := rfl
  have eV : A ∩ range φ = φ '' K := by rw [← hA, image_preimage_eq_inter_range]
  have eW : A ∩ ({φ 0}ᶜ ∩ range φ) = φ '' (K \ {0}) := by
    rw [image_sdiff hφ.injective, image_singleton, ← eV]
    ext
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff]
    tauto
  obtain ⟨aU⟩ := nonempty_homeomorph_preimage_val A {φ 0}ᶜ
  obtain ⟨aV⟩ := nonempty_homeomorph_preimage_val A (range φ)
  obtain ⟨aW⟩ := nonempty_homeomorph_preimage_val A ({φ 0}ᶜ ∩ range φ)
  let cK := (aV.trans (Homeomorph.setCongr eV)).trans (hφ.isEmbedding.homeomorphImage K).symm
  let cW := (aW.trans (Homeomorph.setCongr eW)).trans
    (hφ.isEmbedding.homeomorphImage (K \ {0})).symm
  have hWc : ContractibleSpace ↥(U ∩ V) := cW.toHomotopyEquiv.contractibleSpace
  have : ContractibleSpace K := hK.contractibleSpace ⟨0, hz⟩
  have : ContractibleSpace V := cK.toHomotopyEquiv.contractibleSpace
  have hUpc := isPathConnected_left_of_union hU hV hUV
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
  have hpath : IsPathConnected (A \ {φ 0}) := by
    have h := hUpc.image continuous_subtype_val
    rwa [Subtype.image_preimage_coe] at h
  refine ⟨hpath, fun a a' => ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hpath
  let cU := aU.trans (Homeomorph.setCongr eU)
  obtain ⟨e⟩ := nonempty_mulEquiv_union hU hV hUV hWc a (cU.symm a') (cK.symm ⟨0, hz⟩)
  obtain ⟨e'⟩ := nonempty_mulEquiv_coprod_of_subsingleton (FundamentalGroup U (cU.symm a'))
    (FundamentalGroup V (cK.symm ⟨0, hz⟩))
  obtain ⟨e''⟩ := nonempty_mulEquiv_congr cU (cU.symm a') a'
  exact ⟨(e.trans e').trans e''⟩

end Subsets

section Blocks

open Trisection Trisection.SphereTrisection

/-- The sector blocks are convex. -/
theorem convex_sectorBlock (c : Fin 3) : Convex ℝ (sectorBlock c) := by
  intro x hx y hy a b ha hb _
  simp only [sectorBlock, mem_ofPred_eq, mem_sector_iff] at hx hy ⊢
  have e : ∀ d, side d !₂[(a • x + b • y) 2, (a • x + b • y) 3] =
      a * side d !₂[x 2, x 3] + b * side d !₂[y 2, y 3] := fun d => by
    simp [side]; ring
  rw [e, e]
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- A sector block less the origin is contractible. -/
theorem contractibleSpace_sectorBlock_diff_zero (c : Fin 3) :
    ContractibleSpace ↥(sectorBlock c \ {0}) := by
  have hpi := Real.pi_pos
  let θ := startAngle c + π / 3
  refine contractibleSpace_cone_diff_zero (e := !₂[0, 0, Real.cos θ, Real.sin θ])
    (convex_sectorBlock c) (fun t ht x hx => (smul_mem_sectorBlock_iff ht).2 hx) ?_ ?_
  · have e : (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) = polar 1 θ := by
      simp [polar]
    simp only [sectorBlock, mem_ofPred_eq, mem_sector_iff, Matrix.cons_val]
    rw [e, side_polar, side_succ_polar]
    simp only [θ, add_sub_cancel_left, one_mul]
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le,
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).le⟩
  · intro h
    simp only [sectorBlock, mem_ofPred_eq, mem_sector_iff] at h
    have e : side c !₂[(-!₂[0, 0, Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 4)) 2,
        (-!₂[0, 0, Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 4)) 3] =
          -side c (polar 1 θ) := by
      simp [side, polar]; ring
    rw [e, side_polar] at h
    simp only [θ, add_sub_cancel_left, one_mul] at h
    linarith [h.1, Real.sin_pos_of_pos_of_lt_pi (x := π / 3) (by linarith) (by linarith)]

/-- The common face of two neighbouring sector blocks less the origin is contractible. -/
theorem contractibleSpace_blockFace_diff_zero (c : Fin 3) :
    ContractibleSpace ↥((sectorBlock (c + 2) ∩ sectorBlock c) \ {0}) := by
  have hpi := Real.pi_pos
  refine contractibleSpace_cone_diff_zero
    (e := !₂[0, 0, Real.cos (startAngle c), Real.sin (startAngle c)])
    ((convex_sectorBlock _).inter (convex_sectorBlock c))
    (fun t ht x hx => ⟨(smul_mem_sectorBlock_iff ht).2 hx.1, (smul_mem_sectorBlock_iff ht).2 hx.2⟩)
    ?_ ?_
  · have e : (!₂[Real.cos (startAngle c), Real.sin (startAngle c)] : EuclideanSpace ℝ (Fin 2)) =
        polar 1 (startAngle c) := by
      simp [polar]
    simp only [sectorBlock, mem_inter_iff, mem_ofPred_eq, Matrix.cons_val]
    rw [e]
    exact (mem_ray_iff c _).2 ⟨1, zero_le_one, rfl⟩
  · rintro ⟨-, h⟩
    simp only [sectorBlock, mem_ofPred_eq, mem_sector_iff] at h
    have e : side (c + 1)
        !₂[(-!₂[0, 0, Real.cos (startAngle c), Real.sin (startAngle c)] :
            EuclideanSpace ℝ (Fin 4)) 2,
          (-!₂[0, 0, Real.cos (startAngle c), Real.sin (startAngle c)] :
            EuclideanSpace ℝ (Fin 4)) 3] = -side (c + 1) (polar 1 (startAngle c + 0)) := by
      simp [side, polar]; ring
    rw [e, side_succ_polar] at h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := 0 - 2 * π / 3) (by linarith) (by linarith)
    linarith [h.2]

end Blocks

namespace IsSumData

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N] {o : Manifold.Orientation (𝓡 4) M}
  {oN : Manifold.Orientation (𝓡 4) N} {T T' : Fin 3 → Set M} {T₀ : Fin 3 → Set N}
  {φ : EuclideanSpace ℝ (Fin 4) → M} {ψ : EuclideanSpace ℝ (Fin 4) → N} {j : M → M}
  {j₀ : N → M}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A local diffeomorphism that is injective off a point embeds the complement openly. -/
theorem isOpenEmbedding_domRestrict_compl {P : Type*} [TopologicalSpace P] [T1Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] {f : P → M} {p : P}
    (hf : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f {p}ᶜ) (hi : InjOn f {p}ᶜ) :
    IsOpenEmbedding (({p}ᶜ : Set P).domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun x =>
      (hf x).contMDiffAt.continuousAt.comp continuousAt_subtype_val)
    hi.injective (isOpenMap_iff_nhds_le.2 fun x => ?_)
  obtain ⟨Φ, hxs, heq⟩ := hf x
  have hval : Filter.map ((↑) : ({p}ᶜ : Set P) → P) (𝓝 x) = 𝓝 (x : P) :=
    map_nhds_subtype_coe_eq_nhds x.2 (isOpen_compl_singleton.mem_nhds x.2)
  rw [show ({p}ᶜ : Set P).domRestrict f = f ∘ Subtype.val from rfl, ← Filter.map_map, hval,
    comp_apply, Filter.map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxs)), heq hxs]
  exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hxs).ge

/-- **Sums along conical charts.**  If a set of the sum is made of two sets of the summands less
the centres, conical in the charts, it is path connected and its fundamental group is their free
product. -/
theorem nonempty_mulEquiv_sum
    (h : IsSumData o oN T T₀ T' φ ψ j j₀) {A A' : Set M} {B : Set N}
    {K : Set (EuclideanSpace ℝ (Fin 4))} (hA : φ ⁻¹' A = K) (hB : ψ ⁻¹' B = K)
    (hA' : A' = j '' (A \ {φ 0}) ∪ j₀ '' (B \ {ψ 0})) (hK : Convex ℝ K)
    (hcone : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → (inv₄ v ∈ K ↔ v ∈ K))
    (hK0 : ContractibleSpace ↥(K \ {0})) (hz : (0 : EuclideanSpace ℝ (Fin 4)) ∈ K)
    (hAc : IsPathConnected A) (hBc : IsPathConnected B) :
    IsPathConnected A' ∧ ∀ (a : A) (b : B) (a' : A'), Nonempty (FundamentalGroup A' a' ≃*
      Monoid.Coprod (FundamentalGroup A a) (FundamentalGroup B b)) := by
  obtain ⟨hAp, hcA⟩ := nonempty_mulEquiv_punctured h.left.1 hA hK hK0 hz hAc
  obtain ⟨hBp, hcB⟩ := nonempty_mulEquiv_punctured h.right.1 hB hK hK0 hz hBc
  have hj := isOpenEmbedding_domRestrict_compl h.smooth h.injOn
  have hj₀ := isOpenEmbedding_domRestrict_compl h.smooth₀ h.injOn₀
  let U : Set A' := Subtype.val ⁻¹' (j '' {φ 0}ᶜ)
  let V : Set A' := Subtype.val ⁻¹' (j₀ '' {ψ 0}ᶜ)
  have hU : IsOpen U :=
    (range_domRestrict j _ ▸ hj.isOpen_range).preimage continuous_subtype_val
  have hV : IsOpen V :=
    (range_domRestrict j₀ _ ▸ hj₀.isOpen_range).preimage continuous_subtype_val
  have hUV : U ∪ V = univ := eq_univ_of_forall fun p => h.cover.symm.subset (mem_univ (p : M))
  have hback : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → (φ v ∈ A ↔ ψ (inv₄ v) ∈ B) := fun v hv => by
    rw [← mem_preimage, hA, ← mem_preimage, hB, hcone v hv]
  have eU : A' ∩ j '' {φ 0}ᶜ = j '' (A \ {φ 0}) := by
    refine Subset.antisymm ?_ (subset_inter (hA' ▸ subset_union_left)
      (image_mono fun x hx => hx.2))
    rintro _ ⟨hm, x, hx, rfl⟩
    rw [hA'] at hm
    rcases hm with hm | ⟨y, hy, e⟩
    · exact hm
    · obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq hx hy.2 e.symm
      exact mem_image_of_mem j ⟨(hback v hv).2 hy.1, hx⟩
  have eV : A' ∩ j₀ '' {ψ 0}ᶜ = j₀ '' (B \ {ψ 0}) := by
    refine Subset.antisymm ?_ (subset_inter (hA' ▸ subset_union_right)
      (image_mono fun x hx => hx.2))
    rintro _ ⟨hm, y, hy, rfl⟩
    rw [hA'] at hm
    rcases hm with ⟨x, hx, e⟩ | hm
    · obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq hx.2 hy e
      exact mem_image_of_mem j₀ ⟨(hback v hv).1 hx.1, hy⟩
    · exact hm
  have hsub : φ '' (K \ {0}) ⊆ A \ {φ 0} := by
    rw [← hA, image_sdiff h.left.1.injective, image_singleton]
    exact sdiff_subset_sdiff_left (image_preimage_subset φ A)
  have eW : A' ∩ (j '' {φ 0}ᶜ ∩ j₀ '' {ψ 0}ᶜ) = j '' (φ '' (K \ {0})) := by
    rw [h.overlap]
    refine Subset.antisymm ?_ (subset_inter (hA' ▸ (image_mono hsub).trans subset_union_left)
      (image_mono (image_mono fun v hv => hv.2)))
    rintro _ ⟨hm, _, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : φ v ≠ φ 0 := fun e => hv (h.left.1.injective e)
    obtain ⟨x, hx, e⟩ := eU.subset ⟨hm, mem_image_of_mem j hv'⟩
    rw [h.injOn hx.2 hv' e] at hx
    exact ⟨φ v, ⟨v, ⟨hA.subset hx.1, hv⟩, rfl⟩, rfl⟩
  have hA'c : IsPathConnected A' := by
    obtain ⟨v, hv⟩ := (isPathConnected_iff_pathConnectedSpace.2
      (inferInstance : PathConnectedSpace ↥(K \ {0}))).nonempty
    have hvV := eW.symm.subset (mem_image_of_mem j (mem_image_of_mem φ hv))
    rw [hA']
    refine (hAp.image' (h.smooth.contMDiffOn.continuousOn.mono fun x hx => hx.2)).union
      (hBp.image' (h.smooth₀.contMDiffOn.continuousOn.mono fun x hx => hx.2))
      ⟨j (φ v), eU.subset ⟨hvV.1, hvV.2.1⟩, eV.subset ⟨hvV.1, hvV.2.2⟩⟩
  refine ⟨hA'c, fun a b a' => ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hA'c
  obtain ⟨aU⟩ := nonempty_homeomorph_preimage_val A' (j '' {φ 0}ᶜ)
  obtain ⟨aV⟩ := nonempty_homeomorph_preimage_val A' (j₀ '' {ψ 0}ᶜ)
  obtain ⟨aW⟩ := nonempty_homeomorph_preimage_val A' (j '' {φ 0}ᶜ ∩ j₀ '' {ψ 0}ᶜ)
  obtain ⟨bU⟩ := nonempty_homeomorph_image_of_subset hj.isEmbedding
    (t := A \ {φ 0}) fun x hx => hx.2
  obtain ⟨bV⟩ := nonempty_homeomorph_image_of_subset hj₀.isEmbedding
    (t := B \ {ψ 0}) fun x hx => hx.2
  obtain ⟨bW⟩ := nonempty_homeomorph_image_of_subset hj.isEmbedding (t := φ '' (K \ {0}))
    fun x hx => (hsub hx).2
  let cU := (aU.trans (Homeomorph.setCongr eU)).trans bU.symm
  let cV := (aV.trans (Homeomorph.setCongr eV)).trans bV.symm
  let cW := ((aW.trans (Homeomorph.setCongr eW)).trans bW.symm).trans
    (h.left.1.isEmbedding.homeomorphImage (K \ {0})).symm
  have hWc : ContractibleSpace ↥(U ∩ V) := cW.toHomotopyEquiv.contractibleSpace
  obtain ⟨x, hx⟩ := hAp.nonempty
  obtain ⟨y, hy⟩ := hBp.nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 hAp
  have := isPathConnected_iff_pathConnectedSpace.1 hBp
  obtain ⟨e⟩ := nonempty_mulEquiv_union hU hV hUV hWc a' (cU.symm ⟨x, hx⟩) (cV.symm ⟨y, hy⟩)
  obtain ⟨eA⟩ := hcA a ⟨x, hx⟩
  obtain ⟨eB⟩ := hcB b ⟨y, hy⟩
  obtain ⟨eU'⟩ := nonempty_mulEquiv_congr cU (cU.symm ⟨x, hx⟩) ⟨x, hx⟩
  obtain ⟨eV'⟩ := nonempty_mulEquiv_congr cV (cV.symm ⟨y, hy⟩) ⟨y, hy⟩
  exact ⟨e.trans ((eU'.trans eA.symm).coprodCongr (eV'.trans eB.symm))⟩

omit [T2Space M] [T2Space N] in
/-- A face of the sum is made of the faces of the summands less the centres. -/
theorem inter_eq (h : IsSumData o oN T T₀ T' φ ψ j j₀) (c d : Fin 3) :
    T' c ∩ T' d = j '' ((T c ∩ T d) \ {φ 0}) ∪ j₀ '' ((T₀ c ∩ T₀ d) \ {ψ 0}) := by
  ext p
  rcases h.cover.symm.subset (mem_univ p) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · simp only [mem_inter_iff, h.apply_mem_iff hx]
    refine ⟨fun hp => Or.inl ⟨x, ⟨hp, hx⟩, rfl⟩, ?_⟩
    rintro (⟨x', ⟨hp, hx'⟩, e⟩ | ⟨y, ⟨hp, hy⟩, e⟩)
    · rwa [← h.injOn hx' hx e]
    · rw [mem_inter_iff, ← h.apply₀_mem_iff hy c, ← h.apply₀_mem_iff hy d, e,
        h.apply_mem_iff hx, h.apply_mem_iff hx] at hp
      exact hp
  · simp only [mem_inter_iff, h.apply₀_mem_iff hy]
    refine ⟨fun hp => Or.inr ⟨y, ⟨hp, hy⟩, rfl⟩, ?_⟩
    rintro (⟨x, ⟨hp, hx⟩, e⟩ | ⟨y', ⟨hp, hy'⟩, e⟩)
    · rw [mem_inter_iff, ← h.apply_mem_iff hx c, ← h.apply_mem_iff hx d, e,
        h.apply₀_mem_iff hy, h.apply₀_mem_iff hy] at hp
      exact hp
    · rwa [← h.injOn₀ hy' hy e]

end IsSumData

namespace IsTrisection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ}
  {T : Fin 3 → Set M}

/-- The piece `c` is homeomorphic to the model with `k c` handles. -/
theorem nonempty_homeomorph_piece (h : IsTrisection g k T) (c : Fin 3) :
    Nonempty (Trisection.model (k c) ≃ₜ T c) := by
  obtain ⟨f, hf, hi, he, -, -⟩ := h.piece c
  have : CompactSpace (Trisection.model (k c)) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model _)
  exact ⟨((hf.domRestrict.isClosedEmbedding hi.injective).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (by rw [range_domRestrict, he]))⟩

/-- The common face of two neighbouring pieces is homeomorphic to the handlebody of genus `g`. -/
theorem nonempty_homeomorph_face (h : IsTrisection g k T) (c : Fin 3) :
    Nonempty (Manifold3.smoothHandlebody g ≃ₜ ↥(T (c + 2) ∩ T c)) := by
  obtain ⟨f, U, -, hU, hf, -, hi, he, -⟩ := h.inter c
  have : CompactSpace (Manifold3.smoothHandlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_smoothHandlebody g)
  exact ⟨(((hf.continuousOn.mono hU).domRestrict.isClosedEmbedding
    hi.injective).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (by rw [range_domRestrict, he]))⟩

/-- The triple intersection is homeomorphic to the standard closed surface of genus `g`. -/
theorem nonempty_homeomorph_surface (h : IsTrisection g k T) :
    Nonempty (Surface.StandardModel.carrier g ≃ₜ ↥(⋂ c, T c)) := by
  obtain ⟨f, U, -, hU, hf, -, hi, -, hfr⟩ := h.inter 0
  rw [← Manifold3.frontier_smoothHandlebody]
  have hsub := (Manifold3.isClosed_smoothHandlebody g).frontier_subset
  have : CompactSpace ↥(frontier (Manifold3.smoothHandlebody g)) := isCompact_iff_compactSpace.1
    ((Manifold3.isCompact_smoothHandlebody g).of_isClosed_subset isClosed_frontier hsub)
  exact ⟨((((hf.continuousOn.mono hU).mono hsub).domRestrict.isClosedEmbedding
    (hi.mono hsub).injective).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (by rw [range_domRestrict, hfr]))⟩

/-- The piece `c` is path connected. -/
theorem isPathConnected_piece (h : IsTrisection g k T) (c : Fin 3) : IsPathConnected (T c) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_piece c
  have := isPathConnected_iff_pathConnectedSpace.1 (Model.isPathConnected_model (k c))
  exact isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)

/-- The common face of two neighbouring pieces is path connected. -/
theorem isPathConnected_face (h : IsTrisection g k T) (c : Fin 3) :
    IsPathConnected (T (c + 2) ∩ T c) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_face c
  have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_smoothHandlebody g)
  exact isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous)

/-- The fundamental group of the piece `c` is free of rank `k c`. -/
theorem nonempty_mulEquiv_piece (h : IsTrisection g k T) (c : Fin 3) (x : T c) :
    Nonempty (FundamentalGroup (T c) x ≃* FreeGroup (Fin (k c))) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_piece c
  obtain ⟨u⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup (k c) (e.symm x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv x).trans u⟩

/-- The fundamental group of the common face of two neighbouring pieces is free of rank `g`. -/
theorem nonempty_mulEquiv_face (h : IsTrisection g k T) (c : Fin 3) (x : ↥(T (c + 2) ∩ T c)) :
    Nonempty (FundamentalGroup ↥(T (c + 2) ∩ T c) x ≃* FreeGroup (Fin g)) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_face c
  let E := e.symm.toHomotopyEquiv.trans (OneHandlebody.homotopyEquiv g).symm
  obtain ⟨u⟩ := OneHandlebody.nonempty_mulEquiv_freeGroup g (E x)
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv E x).trans u⟩

end IsTrisection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {g g' : ℕ} {k k' : Fin 3 → ℕ} {T T' : Fin 3 → Set M}

/-- **The groups of a stabilised trisection.**  For some `i` the pieces and common faces of a
stabilisation are path connected, with fundamental groups free of ranks `k + Pi.single i 1` and
`g + 1`. -/
theorem IsStabilisation.exists_mulEquiv_freeGroup (h : IsStabilisation o T T')
    (hT : IsTrisection g k T) :
    ∃ i, ∀ c : Fin 3, IsPathConnected (T' c) ∧ IsPathConnected (T' (c + 2) ∩ T' c) ∧
      (∀ x : T' c, Nonempty (FundamentalGroup (T' c) x ≃*
        FreeGroup (Fin (k c + (Pi.single i 1 : Fin 3 → ℕ) c)))) ∧
      ∀ x : ↥(T' (c + 2) ∩ T' c), Nonempty (FundamentalGroup ↥(T' (c + 2) ∩ T' c) x ≃*
        FreeGroup (Fin (g + 1))) := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h₀, hd⟩ := isStabilisation_iff.1 h
  refine ⟨i, fun c => ?_⟩
  obtain ⟨hp, ep⟩ := hd.nonempty_mulEquiv_sum (K := sectorBlock c) (hd.left.2.2 c) (hd.right.2.2 c)
    (hd.pieces c) (convex_sectorBlock c) (fun v hv => inv₄_mem_sectorBlock_iff hv)
    (contractibleSpace_sectorBlock_diff_zero c) (zero_mem_sectorBlock c)
    (hT.isPathConnected_piece c) (h₀.isPathConnected_piece c)
  obtain ⟨hf, ef⟩ := hd.nonempty_mulEquiv_sum (K := sectorBlock (c + 2) ∩ sectorBlock c)
    (by rw [preimage_inter, hd.left.2.2, hd.left.2.2])
    (by rw [preimage_inter, hd.right.2.2, hd.right.2.2]) (hd.inter_eq _ _)
    ((convex_sectorBlock _).inter (convex_sectorBlock _))
    (fun v hv => and_congr (inv₄_mem_sectorBlock_iff hv) (inv₄_mem_sectorBlock_iff hv))
    (contractibleSpace_blockFace_diff_zero c) ⟨zero_mem_sectorBlock _, zero_mem_sectorBlock _⟩
    (hT.isPathConnected_face c) (h₀.isPathConnected_face c)
  refine ⟨hp, hf, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := (hT.isPathConnected_piece c).nonempty
    obtain ⟨b, hb⟩ := (h₀.isPathConnected_piece c).nonempty
    obtain ⟨e⟩ := ep ⟨a, ha⟩ ⟨b, hb⟩ x
    obtain ⟨u⟩ := hT.nonempty_mulEquiv_piece c ⟨a, ha⟩
    obtain ⟨v⟩ := h₀.nonempty_mulEquiv_piece c ⟨b, hb⟩
    obtain ⟨w⟩ := nonempty_mulEquiv_coprod_freeGroup (k c) ((Pi.single i 1 : Fin 3 → ℕ) c)
    exact ⟨(e.trans (u.coprodCongr v)).trans w⟩
  · obtain ⟨a, ha⟩ := (hT.isPathConnected_face c).nonempty
    obtain ⟨b, hb⟩ := (h₀.isPathConnected_face c).nonempty
    obtain ⟨e⟩ := ef ⟨a, ha⟩ ⟨b, hb⟩ x
    obtain ⟨u⟩ := hT.nonempty_mulEquiv_face c ⟨a, ha⟩
    obtain ⟨v⟩ := h₀.nonempty_mulEquiv_face c ⟨b, hb⟩
    obtain ⟨w⟩ := nonempty_mulEquiv_coprod_freeGroup g 1
    exact ⟨(e.trans (u.coprodCongr v)).trans w⟩

/-- **A stabilisation raises the genus and one parameter by one.** -/
theorem IsStabilisation.genus_parameters_eq (h : IsStabilisation o T T')
    (hT : IsTrisection g k T) (hT' : IsTrisection g' k' T') :
    g' = g + 1 ∧ ∃ i, k' = k + Pi.single i 1 := by
  obtain ⟨i, hi⟩ := h.exists_mulEquiv_freeGroup hT
  refine ⟨?_, i, funext fun c => ?_⟩
  · obtain ⟨x, hx⟩ := (hi 0).2.1.nonempty
    obtain ⟨u⟩ := (hi 0).2.2.2 ⟨x, hx⟩
    obtain ⟨v⟩ := hT'.nonempty_mulEquiv_face 0 ⟨x, hx⟩
    exact OneHandlebody.rank_unique (v.symm.trans u)
  · obtain ⟨x, hx⟩ := (hi c).1.nonempty
    obtain ⟨u⟩ := (hi c).2.2.1 ⟨x, hx⟩
    obtain ⟨v⟩ := hT'.nonempty_mulEquiv_piece c ⟨x, hx⟩
    exact OneHandlebody.rank_unique (v.symm.trans u)

end HandleCalculus

end
