import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Linear charts of vector bundles of finite rank

For a vector bundle with finite-dimensional model fibre `F` over a complete field `𝕜`, the
classical description by linear charts `U × F ≃ₜ π⁻¹ U` agrees with Mathlib's one.

## Main results

* `exists_linearChart`: linear charts exist around every point.
* `continuous_transition`: two linear charts over the same set differ by a continuous map
  into the linear automorphisms of `F`, continuity being in the operator norm.
* `exists_core_of_linearCharts`: a map with linear structures on its fibres and linear charts
  around every point is, up to a fibrewise linear homeomorphism over the base, the bundle of a
  `VectorBundleCore`.
* `continuous_symm_of_continuous`: a continuous fibrewise linear bijection of vector bundles over
  the same base has continuous inverse.
* `exists_trivial_equiv_of_frame`: a bundle with a global frame is trivial.
-/

open Bundle Set Topology Function

namespace FurtherTheory.VectorBundleCharts

/-- If the base is Hausdorff, so is the total space. -/
theorem t2Space_totalSpace {B : Type*} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
    (E : B → Type*) [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [T2Space B] [T2Space F] : T2Space (TotalSpace F E) := by
  refine ⟨fun z w hzw => ?_⟩
  by_cases hb : z.proj = w.proj
  · set e := trivializationAt F E z.proj with he
    have hz : z ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt F E _)
    have hw : w ∈ e.source := e.mem_source.2 (hb ▸ mem_baseSet_trivializationAt F E _)
    have : T2Space e.source := e.sourceHomeomorphBaseSetProd.symm.t2Space
    exact separated_by_isOpenEmbedding
      (e.open_source.isOpenEmbedding_subtypeVal) (x := ⟨z, hz⟩) (y := ⟨w, hw⟩)
      (fun h => hzw (congrArg Subtype.val h))
  · exact separated_by_continuous (FiberBundle.continuous_proj F E) hb

section ClassicalCharts

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*}
  [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {T : Type*} [TopologicalSpace T] {p : T → B}

omit [TopologicalSpace B] [TopologicalSpace T] in
/-- Linear automorphisms `θ u` of the model fibre by which two homeomorphisms from a product
`U × F` differ depend continuously on the point, in the operator norm. -/
theorem continuous_transition {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (φ φ' : U × F ≃ₜ V) (θ : U → F ≃ₗ[𝕜] F) (h : ∀ u v, φ' (u, v) = φ (u, θ u v)) :
    Continuous fun u => LinearMap.toContinuousLinearMap (θ u).toLinearMap := by
  refine continuous_clm_apply.2 fun v => ?_
  have h' : (fun u => θ u v) = fun u => (φ.symm (φ' (u, v))).2 := by
    funext u
    rw [h, Homeomorph.symm_apply_apply]
  change Continuous fun u => θ u v
  rw [h']
  exact continuous_snd.comp (φ.symm.continuous.comp
    (φ'.continuous.comp (continuous_id.prodMk continuous_const)))

variable [∀ b, AddCommGroup {x : T // p x = b}] [∀ b, Module 𝕜 {x : T // p x = b}]

/-- A continuous map `p : T → B` with linear structures on its fibres and with linear charts
`U × F ≃ₜ p⁻¹ U` around every point is, up to a homeomorphism over `B` that is linear on every
fibre, the bundle of a vector bundle core. -/
theorem exists_core_of_linearCharts (hp : Continuous p)
    (hc : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ φ : ↥U × F ≃ₜ ↥(p ⁻¹' U),
      ∀ u : ↥U, ∃ f : F ≃ₗ[𝕜] {x : T // p x = u}, ∀ v, (φ (u, v) : T) = f v) :
    ∃ (Z : VectorBundleCore 𝕜 B F B) (H : TotalSpace F Z.Fiber ≃ₜ T),
      ∀ b, ∃ f : Z.Fiber b ≃ₗ[𝕜] {x : T // p x = b}, ∀ v, H ⟨b, v⟩ = f v := by
  classical
  choose U hU hm φ f hf using hc
  let cc : B → B → B → F →L[𝕜] F := fun i j x =>
    if h : x ∈ U i ∧ x ∈ U j then
      LinearMap.toContinuousLinearMap
        (((f i ⟨x, h.1⟩).trans (f j ⟨x, h.2⟩).symm).toLinearMap)
    else ContinuousLinearMap.id 𝕜 F
  have cc_apply : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) (v : F),
      cc i j x v = (f j ⟨x, hj⟩).symm (f i ⟨x, hi⟩ v) := fun i j x hi hj v => by
    simp only [cc, dif_pos (And.intro hi hj)]
    rfl
  have cc_chart : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) (v : F),
      (φ j (⟨x, hj⟩, cc i j x v) : T) = φ i (⟨x, hi⟩, v) := fun i j x hi hj v => by
    rw [hf, hf, cc_apply i j x hi hj]
    exact congrArg Subtype.val ((f j ⟨x, hj⟩).apply_symm_apply _)
  have cc_cont : ∀ i j, ContinuousOn (cc i j) (U i ∩ U j) := fun i j => by
    refine continuousOn_clm_apply.2 fun v => continuousOn_iff_continuous_domRestrict.2 ?_
    have hmem : ∀ x : ↥(U i ∩ U j), (φ i (⟨x, x.2.1⟩, v) : T) ∈ p ⁻¹' U j := fun x => by
      have h := (f i ⟨x, x.2.1⟩ v).2
      rw [mem_preimage, hf, h]
      exact x.2.2
    have hc : Continuous fun x : ↥(U i ∩ U j) =>
        ((φ j).symm ⟨(φ i (⟨x, x.2.1⟩, v) : T), hmem x⟩).2 := by fun_prop
    refine hc.congr fun x => ?_
    have h : (⟨(φ i (⟨x, x.2.1⟩, v) : T), hmem x⟩ : ↥(p ⁻¹' U j)) =
        φ j (⟨x, x.2.2⟩, cc i j x v) :=
      Subtype.ext (cc_chart i j x x.2.1 x.2.2 v).symm
    rw [h, Homeomorph.symm_apply_apply]
    rfl
  let Z : VectorBundleCore 𝕜 B F B :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := id
      mem_baseSet_at := hm
      coordChange := cc
      coordChange_self := fun i x hx v => by rw [cc_apply i i x hx hx]; simp
      continuousOn_coordChange := cc_cont
      coordChange_comp := fun i j k x hx v => by
        rw [cc_apply i j x hx.1.1 hx.1.2, cc_apply j k x hx.1.2 hx.2,
          cc_apply i k x hx.1.1 hx.2, LinearEquiv.apply_symm_apply] }
  let g : ∀ b, Z.Fiber b ≃ₗ[𝕜] {x : T // p x = b} := fun b => f b ⟨b, hm b⟩
  let H₀ : TotalSpace F Z.Fiber ≃ T :=
    { toFun := fun z => (g z.proj z.2).1
      invFun := fun t => ⟨p t, (g (p t)).symm ⟨t, rfl⟩⟩
      left_inv := fun z => by
        obtain ⟨b, v⟩ := z
        have aux : ∀ (c : B) (h : p (g b v).1 = c), c = b →
            (⟨c, (g c).symm ⟨(g b v).1, h⟩⟩ : TotalSpace F Z.Fiber) = ⟨b, v⟩ := by
          rintro c h rfl
          exact congrArg (TotalSpace.mk c) ((g c).symm_apply_apply v)
        exact aux _ rfl (g b v).2
      right_inv := fun t => congrArg Subtype.val ((g (p t)).apply_symm_apply ⟨t, rfl⟩) }
  have hproj : ∀ z, p (H₀ z) = z.proj := fun z => (g z.proj z.2).2
  have hH : ∀ (i : B) (z : TotalSpace F Z.Fiber) (hz : z.proj ∈ U i),
      (φ i (⟨z.proj, hz⟩, (Z.localTriv i z).2) : T) = H₀ z := fun i z hz => by
    rw [VectorBundleCore.localTriv_apply]
    exact (cc_chart _ i z.proj (hm z.proj) hz z.2).trans (hf _ _ _)
  have hcont : Continuous H₀ := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      (((hU z₀.proj).preimage Z.continuous_proj).mem_nhds (hm z₀.proj))
    have hsnd : Continuous fun z : ↥(Z.proj ⁻¹' U z₀.proj) =>
        (Z.localTriv z₀.proj z.1).2 :=
      continuous_snd.comp ((Z.localTriv z₀.proj).continuousOn.comp_continuous
        continuous_subtype_val fun z => z.2)
    have h : Continuous fun z : ↥(Z.proj ⁻¹' U z₀.proj) =>
        (φ z₀.proj (⟨z.1.proj, z.2⟩, (Z.localTriv z₀.proj z.1).2) : T) :=
      continuous_subtype_val.comp ((φ z₀.proj).continuous.comp
        (((Z.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk hsnd))
    exact h.congr fun z => hH z₀.proj z.1 z.2
  have hcont' : Continuous H₀.symm := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      (((hU (p t₀)).preimage hp).mem_nhds (hm (p t₀)))
    have h : Continuous fun t : ↥(p ⁻¹' U (p t₀)) =>
        (Z.localTriv (p t₀)).toOpenPartialHomeomorph.symm
          ((((φ (p t₀)).symm t).1 : B), ((φ (p t₀)).symm t).2) := by
      refine (Z.localTriv (p t₀)).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        ?_ fun t => ?_
      · fun_prop
      · exact (Z.mem_localTriv_target _ _).2 ((φ (p t₀)).symm t).1.2
    refine h.congr fun t => H₀.injective ?_
    set a := (φ (p t₀)).symm t with ha
    set z := (Z.localTriv (p t₀)).toOpenPartialHomeomorph.symm ((a.1 : B), a.2) with hz
    have hzU : z.proj ∈ U (p t₀) := a.1.2
    have hsnd : (Z.localTriv (p t₀) z).2 = a.2 :=
      congrArg Prod.snd ((Z.localTriv (p t₀)).apply_symm_apply
        ((Z.mem_localTriv_target _ ((a.1 : B), a.2)).2 a.1.2))
    have h1 := hH (p t₀) z hzU
    rw [hsnd] at h1
    refine h1.symm.trans ?_
    rw [show ((⟨z.proj, hzU⟩ : ↥(U (p t₀))), a.2) = a from Prod.ext (Subtype.ext rfl) rfl, ha,
      Homeomorph.apply_symm_apply]
    exact (H₀.apply_symm_apply (t : T)).symm
  exact ⟨Z, ⟨H₀, hcont, hcont'⟩, fun b => ⟨g b, fun _ => rfl⟩⟩

omit [∀ b, AddCommGroup {x : T // p x = b}] [∀ b, Module 𝕜 {x : T // p x = b}] in
/-- Vector spaces `E b` identified with the fibres of a continuous map `p : T → B` that has linear
charts around every point form, up to a homeomorphism over `B` that is linear on every fibre, the
bundle of a vector bundle core. -/
theorem exists_core_of_family (hp : Continuous p) {E : B → Type*} [∀ b, AddCommGroup (E b)]
    [∀ b, Module 𝕜 (E b)] (ι : ∀ b, E b ≃ {x : T // p x = b})
    (hc : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ φ : ↥U × F ≃ₜ ↥(p ⁻¹' U),
      ∀ u : ↥U, ∃ f : F ≃ₗ[𝕜] E u, ∀ v, (φ (u, v) : T) = ι u (f v)) :
    ∃ (Z : VectorBundleCore 𝕜 B F B) (H : TotalSpace F Z.Fiber ≃ₜ T),
      ∀ b, ∃ f : Z.Fiber b ≃ₗ[𝕜] E b, ∀ v, H ⟨b, v⟩ = ι b (f v) := by
  let _ : ∀ b, AddCommGroup {x : T // p x = b} := fun b => (ι b).symm.addCommGroup
  let _ : ∀ b, Module 𝕜 {x : T // p x = b} := fun b => (ι b).symm.module 𝕜
  let L : ∀ b, {x : T // p x = b} ≃ₗ[𝕜] E b := fun b => (ι b).symm.linearEquiv 𝕜
  obtain ⟨Z, H, hH⟩ := exists_core_of_linearCharts (𝕜 := 𝕜) (F := F) hp fun b => by
    obtain ⟨U, hU, hm, φ, hφ⟩ := hc b
    refine ⟨U, hU, hm, φ, fun u => ?_⟩
    obtain ⟨f, hf⟩ := hφ u
    exact ⟨f.trans (L u).symm, hf⟩
  refine ⟨Z, H, fun b => ?_⟩
  obtain ⟨f, hf⟩ := hH b
  refine ⟨f.trans (L b), fun v => (hf v).trans (congrArg Subtype.val ?_)⟩
  exact ((ι b).apply_symm_apply (f v)).symm

end ClassicalCharts

section VectorBundles

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {B : Type*}
  [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- Around every point a vector bundle has a linear chart. -/
theorem exists_linearChart (b : B) : ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ φ : ↥U × F ≃ₜ ↥(TotalSpace.proj ⁻¹' U : Set (TotalSpace F E)),
      ∀ u : ↥U, ∃ f : F ≃ₗ[𝕜] E u, ∀ v, (φ (u, v) : TotalSpace F E) = ⟨u, f v⟩ := by
  let e := trivializationAt F E b
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt F E b,
    (e.preimageHomeomorph subset_rfl).symm,
    fun u => ⟨(e.linearEquivAt 𝕜 u u.2).symm, fun v => ?_⟩⟩
  rw [Trivialization.preimageHomeomorph_symm_apply, Trivialization.linearEquivAt_symm_apply]
  exact (e.mk_symm u.2 v).symm

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- Scalar multiplication is continuous on the total space. -/
theorem continuous_smul_totalSpace :
    Continuous fun q : 𝕜 × TotalSpace F E => TotalSpace.mk' F q.2.proj (q.1 • q.2.2) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  have hp : ContinuousAt (fun q : 𝕜 × TotalSpace F E => q.2.proj) q₀ :=
    ((FiberBundle.continuous_proj F E).comp continuous_snd).continuousAt
  refine ⟨hp, ?_⟩
  set e := trivializationAt F E q₀.2.proj with he
  have hq : q₀.2 ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt F E _)
  have hsnd : ContinuousAt (fun q : 𝕜 × TotalSpace F E => (e q.2).2) q₀ :=
    continuousAt_snd.comp ((e.continuousAt hq).comp continuousAt_snd)
  refine (continuousAt_fst.smul hsnd).congr ?_
  filter_upwards [hp (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E _))] with q hq'
  exact ((e.linear 𝕜 hq').map_smul q.1 q.2.2).symm

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- A finite linear combination of continuous sections with continuous coefficients is
continuous. -/
theorem continuous_sum_smul {X : Type*} [TopologicalSpace X] {g : X → B} (hg : Continuous g)
    {ι : Type*} [Fintype ι] {c : ι → X → 𝕜} (hc : ∀ i, Continuous (c i))
    {s : ι → (b : B) → E b} (hs : ∀ i, Continuous fun b => TotalSpace.mk' F b (s i b)) :
    Continuous fun x => TotalSpace.mk' F (g x) (∑ i, c i x • s i (g x)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hg.continuousAt, ?_⟩
  set e := trivializationAt F E (g x₀) with he
  have hsnd : ∀ i, ContinuousAt (fun x => (e ⟨g x, s i (g x)⟩).2) x₀ := fun i =>
    ((FiberBundle.continuousAt_section F (g x₀)).1 (hs i).continuousAt).comp hg.continuousAt
  have hsum : ContinuousAt (fun x => ∑ i, c i x • (e ⟨g x, s i (g x)⟩).2) x₀ :=
    tendsto_finsetSum Finset.univ fun i _ => (hc i).continuousAt.smul (hsnd i)
  refine hsum.congr ?_
  filter_upwards [hg.continuousAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E _))] with x hx
  exact (map_sum (e.linearEquivAt 𝕜 (g x) hx) _ _).trans
    (Finset.sum_congr rfl fun i _ => map_smul (e.linearEquivAt 𝕜 (g x) hx) _ _) |>.symm

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type*}
  [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']

/-- A continuous fibrewise linear bijection of vector bundles over the same base has continuous
inverse. -/
theorem continuous_symm_of_continuous (h : ∀ b, E b ≃ₗ[𝕜] E' b)
    (hh : Continuous fun z : TotalSpace F E => TotalSpace.mk' F' z.proj (h z.proj z.2)) :
    Continuous fun z : TotalSpace F' E' => TotalSpace.mk' F z.proj ((h z.proj).symm z.2) := by
  classical
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj F' E').continuousAt, ?_⟩
  set b₀ := z₀.proj
  set e := trivializationAt F E b₀ with he
  set e' := trivializationAt F' E' b₀ with he'
  have hb : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hb' : b₀ ∈ e'.baseSet := mem_baseSet_trivializationAt F' E' b₀
  have : FiniteDimensional 𝕜 F' :=
    ((e.linearEquivAt 𝕜 b₀ hb).symm.trans
      ((h b₀).trans (e'.linearEquivAt 𝕜 b₀ hb'))).finiteDimensional
  have : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  have : CompleteSpace F' := FiniteDimensional.complete 𝕜 F'
  set W := e.baseSet ∩ e'.baseSet with hWdef
  have hW : IsOpen W := e.open_baseSet.inter e'.open_baseSet
  let L : B → (F →L[𝕜] F') := fun y => if hy : y ∈ W then LinearMap.toContinuousLinearMap
    (((e.linearEquivAt 𝕜 y hy.1).symm.trans
      ((h y).trans (e'.linearEquivAt 𝕜 y hy.2))).toLinearMap) else 0
  have L_apply : ∀ y (hy : y ∈ W) v, L y v = (e' ⟨y, h y (e.symm y v)⟩).2 :=
    fun y hy v => by
    simp only [L, dif_pos hy]
    rfl
  have hL : ContinuousOn L W := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h1 : ContinuousOn (fun y => TotalSpace.mk' F y (e.symm y v)) W := by
      refine ((e.continuousOn_symm).comp (f := fun y => (y, v)) (by fun_prop)
        fun y hy => ⟨hy.1, trivial⟩).congr fun y _ => rfl
    have h2 : ContinuousOn (fun y => e' ⟨y, h y (e.symm y v)⟩) W :=
      e'.continuousOn.comp (hh.comp_continuousOn h1) fun y hy => e'.mem_source.2 hy.2
    exact (continuous_snd.comp_continuousOn h2).congr fun y hy => L_apply y hy v
  -- a linear identification of `F'` with `F` turns the family into units of `F →L[𝕜] F`
  let a : F ≃L[𝕜] F' := ((e.linearEquivAt 𝕜 b₀ hb).symm.trans
    ((h b₀).trans (e'.linearEquivAt 𝕜 b₀ hb'))).toContinuousLinearEquiv
  let M : B → (F →L[𝕜] F) := fun y => (a.symm : F' →L[𝕜] F).comp (L y)
  have hM : ContinuousAt M b₀ :=
    continuousAt_const.clm_comp (hL.continuousAt (hW.mem_nhds ⟨hb, hb'⟩))
  have hM₀ : M b₀ = 1 := ContinuousLinearMap.ext fun v => by
    change a.symm (L b₀ v) = v
    rw [L_apply b₀ ⟨hb, hb'⟩, ContinuousLinearEquiv.symm_apply_eq]
    rfl
  have hinv : ContinuousAt (fun y => Ring.inverse (M y)) b₀ :=
    ContinuousAt.comp (g := Ring.inverse) (by
      rw [hM₀, ← Units.val_one]
      exact NormedRing.inverse_continuousAt 1) hM
  have hsrc : z₀ ∈ e'.source := e'.mem_source.2 hb'
  have hfin : ContinuousAt (fun z : TotalSpace F' E' =>
      Ring.inverse (M z.proj) (a.symm (e' z).2)) z₀ :=
    (hinv.comp (f := TotalSpace.proj) (FiberBundle.continuous_proj F' E').continuousAt).clm_apply
      (a.symm.continuous.continuousAt.comp (continuousAt_snd.comp (e'.continuousAt hsrc)))
  refine hfin.congr ?_
  filter_upwards [(FiberBundle.continuous_proj F' E').continuousAt
    (hW.mem_nhds ⟨hb, hb'⟩)] with z hz
  obtain ⟨y, w⟩ := z
  let ℓ : F ≃L[𝕜] F := ((((e.linearEquivAt 𝕜 y hz.1).symm.trans
    ((h y).trans (e'.linearEquivAt 𝕜 y hz.2)))).toContinuousLinearEquiv).trans a.symm
  have hℓ : M y = (ℓ : F →L[𝕜] F) := ContinuousLinearMap.ext fun v => by
    change a.symm (L y v) = _
    rw [L_apply y hz]
    rfl
  change Ring.inverse (M y) (a.symm (e' ⟨y, w⟩).2) = (e ⟨y, (h y).symm w⟩).2
  rw [hℓ, show (ℓ : F →L[𝕜] F) = (ContinuousLinearEquiv.toUnit ℓ).val from rfl,
    Ring.inverse_unit]
  change ℓ.symm (a.symm (e' ⟨y, w⟩).2) = _
  rw [ContinuousLinearEquiv.symm_apply_eq]
  change _ = a.symm (e' ⟨y, h y (e.symm y (e ⟨y, (h y).symm w⟩).2)⟩).2
  rw [e.symm_apply_apply_mk hz.1, (h y).apply_symm_apply]

/-- A bundle with as many everywhere independent continuous sections as its rank is trivial. -/
theorem exists_trivial_equiv_of_frame {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = Module.finrank 𝕜 F) (s : ι → (b : B) → E b)
    (hs : ∀ i, Continuous fun b => TotalSpace.mk' F b (s i b))
    (hli : ∀ b, LinearIndependent 𝕜 fun i => s i b) (c : Module.Basis ι 𝕜 F) :
    ∃ h : ∀ b, F ≃ₗ[𝕜] E b,
      Continuous (fun z : TotalSpace F (Trivial B F) => TotalSpace.mk' F z.proj (h z.proj z.2)) ∧
      Continuous fun z : TotalSpace F E =>
        TotalSpace.mk' F (E := Trivial B F) z.proj ((h z.proj).symm z.2) := by
  have hfdim : ∀ b, FiniteDimensional 𝕜 (E b) := fun b =>
    ((trivializationAt F E b).linearEquivAt 𝕜 b
      (mem_baseSet_trivializationAt F E b)).symm.finiteDimensional
  have hfd : ∀ b, Module.finrank 𝕜 (E b) = Fintype.card ι := fun b =>
    ((trivializationAt F E b).linearEquivAt 𝕜 b
      (mem_baseSet_trivializationAt F E b)).finrank_eq.trans hι.symm
  let β : ∀ b, Module.Basis ι 𝕜 (E b) := fun b =>
    Module.Basis.mk (hli b) ((hli b).span_eq_top_of_card_eq_finrank' (hfd b).symm).ge
  let h : ∀ b, F ≃ₗ[𝕜] E b := fun b => c.equiv (β b) (Equiv.refl ι)
  have h_apply : ∀ b v, h b v = ∑ i, c.repr v i • s i b := fun b v => by
    conv_lhs => rw [← c.sum_repr v, map_sum]
    simp only [map_smul, h, β, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
  have hcont : Continuous fun z : TotalSpace F (Trivial B F) =>
      TotalSpace.mk' F z.proj (h z.proj z.2) := by
    have := continuous_sum_smul (𝕜 := 𝕜) (E := E) (F := F)
      (X := TotalSpace F (Trivial B F)) (g := TotalSpace.proj) (FiberBundle.continuous_proj F _)
      (c := fun i z => c.coord i z.2)
      (fun i => (c.coord i).continuous_of_finiteDimensional.comp
        (continuous_snd.comp (Trivial.homeomorphProd B F).continuous)) hs
    refine this.congr fun z => ?_
    rw [h_apply]
    rfl
  exact ⟨h, hcont, continuous_symm_of_continuous (E := Trivial B F) (E' := E) h hcont⟩

end VectorBundles

end FurtherTheory.VectorBundleCharts
