/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Canon.Lemmas.Gauge.FlatHolonomy.HorizontalSection
import Canon.Lemmas.FurtherNotions.FlatFamilies.Frames

/-!
# Flat connections with a nearby cocycle

Let `r` be a smooth map of a manifold to a compact part `K` of it, and let a flat connection have
horizontal sections over the preimages of the members of a finite cover of `K`, with transition
functions `g i j v₀` at the images.  When locally constant functions `g i j v` depend smoothly on
`v`, there is a smooth family of one-forms through the connection whose members are flat connections
with transition functions `g i j v` for the `v` near `v₀` where these are a cocycle.  On a compact
manifold `r` can be the identity.

## Main results

* `PrincipalBundle.exists_bundleMap`: bundle maps that move a section.
* `PrincipalBundle.IsHorizontalSection.form_eq`: a horizontal section determines a connection.
* `PrincipalBundle.exists_flatFamily`: the family.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family `f` of functions that are `1` off a closed subset of `U` gives a smooth family
of bundle maps that carry the section `s · f` over `U` to `s`. -/
theorem exists_bundleMap (hP : P.IsSmooth IM I I') {U L : Set M} (hU : IsOpen U) (hL : IsClosed L)
    (hLU : L ⊆ U) {s : M → P.E} (hs : ContMDiffOn IM I' ∞ s U) (hsec : ∀ y ∈ U, P.proj (s y) = y)
    {f : V × M → G} (hf : ContMDiff (𝓘(ℝ, V).prod IM) I ∞ f)
    (hf1 : ∀ v, ∀ y ∉ L, f (v, y) = 1) :
    ∃ Φ : V × P.E → P.E, ContMDiff (𝓘(ℝ, V).prod I') I' ∞ Φ ∧
      (∀ v (a : G) q, Φ (v, op a • q) = op a • Φ (v, q)) ∧
      (∀ v, ∀ y ∈ U, Φ (v, op (f (v, y)) • s y) = s y) ∧
      ∀ v, (∀ y, f (v, y) = 1) → ∀ q, Φ (v, q) = q := by
  obtain ⟨τ, hτs, hτ, hτg⟩ := hP.exists_localCoordinate hU hs hsec
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  have hfU : ∀ v, ∀ y ∉ U, f (v, y) = 1 := fun v y hy => hf1 v y fun h => hy (hLU h)
  refine ⟨fun z => op ((τ z.2)⁻¹ * (f (z.1, P.proj z.2))⁻¹ * τ z.2) • z.2, fun z => ?_,
    fun v a q => ?_, fun v y hy => ?_, fun v hv q => ?_⟩
  · by_cases hz : P.proj z.2 ∈ U
    · have hτz : ContMDiffAt (𝓘(ℝ, V).prod I') I ∞ (fun w : V × P.E => τ w.2) z :=
        (hτs.contMDiffAt ((hU.preimage hπ.continuous).mem_nhds hz)).comp z contMDiffAt_snd
      exact hP.contMDiff_smul.contMDiffAt.comp z (contMDiffAt_snd.prodMk ((hτz.inv.mul
        ((hf.comp (contMDiff_fst.prodMk (hπ.comp contMDiff_snd))) z).inv).mul hτz))
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hL.isOpen_compl.preimage (hπ.continuous.comp continuous_snd)).mem_nhds
        fun h => hz (hLU h)] with w hw
      rw [hf1 _ (P.proj w.2) hw, inv_one, mul_one, inv_mul_cancel, op_one, one_smul]
  · dsimp only
    rw [P.proj_smul, smul_smul, smul_smul, ← op_mul, ← op_mul]
    congr 2
    by_cases hq : P.proj q ∈ U
    · rw [hτg a q hq]
      group
    · rw [hfU v _ hq]
      group
  · have hp : P.proj (op (f (v, y)) • s y) = y := by rw [P.proj_smul, hsec y hy]
    have e : τ (op (f (v, y)) • s y) = f (v, y) := P.smul_left_injective (s y) (by
      have := hτ (op (f (v, y)) • s y) (by rw [hp]; exact hy)
      rwa [hp] at this)
    dsimp only
    rw [hp, e, smul_smul, ← op_mul]
    simp
  · dsimp only
    rw [hv, inv_one, mul_one, inv_mul_cancel, op_one, one_smul]

variable {Θ Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} {U W : Set M}
  {s t : M → P.E}

/-- A section that is near every point a translate of a horizontal one is horizontal. -/
theorem isHorizontalSection_of_locally (hΘ : P.IsConnection I I' hP Θ) (hW : IsOpen W)
    (h : ∀ y ∈ W, ∃ U s, y ∈ U ∧ IsHorizontalSection IM I' Θ U s ∧
      ∃ a : G, ∀ᶠ z in 𝓝 y, t z = op a • s z) : IsHorizontalSection IM I' Θ W t := by
  refine ⟨hW, fun y hy => ?_, fun y hy => ?_, fun y hy v => ?_⟩ <;>
    obtain ⟨U, s, hyU, hs, a, ha⟩ := h y hy <;> have hsa := hs.smul hΘ a
  · exact ((hsa.2.1.contMDiffAt (hs.1.mem_nhds hyU)).congr_of_eventuallyEq ha).contMDiffWithinAt
  · rw [ha.self_of_nhds]
    exact hsa.2.2.1 y hyU
  · rw [EventuallyEq.mfderiv_eq ha]
    exact (form_apply_congr Θ ha.self_of_nhds _).trans (hsa.2.2.2 y hyU v)

/-- Two connections with a common horizontal section agree over its domain. -/
theorem IsHorizontalSection.form_eq (hs : IsHorizontalSection IM I' Θ U s)
    (hs' : IsHorizontalSection IM I' Θ' U s) (hΘ : P.IsConnection I I' hP Θ)
    (hΘ' : P.IsConnection I I' hP Θ') {q : P.E} (hq : P.proj q ∈ U) : Θ q = Θ' q := by
  obtain ⟨κ, hκs, hκ⟩ := hs.exists_coordinate hP
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  have hn : P.proj ⁻¹' U ∈ 𝓝 q := (hs.1.preimage hπ.continuous).mem_nhds hq
  have key : ∀ {Ψ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G},
      IsHorizontalSection IM I' Ψ U s → P.IsConnection I I' hP Ψ → ∀ v : TangentSpace I' q,
        @id E (Ψ q v) = @id E (mfderiv I' I (fun m => (κ q)⁻¹ * κ m) q v) := fun h hΨ v => by
    have e := h.apply_mfderiv hΨ (J := I') (Φ := id) (f := P.proj)
      ((hκs.contMDiffAt hn).mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp)) hq
      (eventually_of_mem hn fun x hx => (hκ x hx).symm) v
    rwa [mfderiv_id] at e
  exact ContinuousLinearMap.ext fun v => (key hs hΘ v).trans (key hs' hΘ' v).symm

omit [LieGroup I ∞ G] in
/-- The pullbacks of a smooth one-form by a smooth family of maps are a smooth family. -/
theorem contMDiff_pullback_family
    (hΘ : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun w : TangentBundle I' P.E => @id E (Θ w.1 w.2))
    {Φ : V × P.E → P.E} (hΦ : ContMDiff (𝓘(ℝ, V).prod I') I' ∞ Φ) :
    ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞ fun z : V × TangentBundle I' P.E =>
      @id E (Θ (Φ (z.1, z.2.1)) (mfderiv I' I' (fun p => Φ (z.1, p)) z.2.1 z.2.2)) := by
  have h0 : ContMDiff (𝓘(ℝ, V).prod I'.tangent) (𝓘(ℝ, V).tangent.prod I'.tangent) ∞
      (fun w : V × TangentBundle I' P.E => ((⟨w.1, 0⟩ : TangentBundle 𝓘(ℝ, V) V), w.2)) :=
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, V) (M := V))).comp contMDiff_fst).prodMk
      contMDiff_snd
  refine (((hΘ.comp (hΦ.contMDiff_tangentMap le_rfl)).comp
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, V)) (M := V) (I' := I') (M' := P.E))).comp
      h0).congr fun w => ?_
  have e := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, V)) (I' := I') (I'' := I') (f := Φ)
    (p := (w.1, w.2.1)) (v := ((0 : V), (w.2.2 : E'))) (hΦ.mdifferentiableAt (by simp))
  refine (congrArg (fun a : E' => @id E (Θ (Φ (w.1, w.2.1)) a)) (e.trans ?_)).symm
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- A smooth family of flat connections through `Θ` for which the sections `s · f` are
horizontal. -/
theorem IsHorizontalSection.exists_family (hs : IsHorizontalSection IM I' Θ U s)
    (hΘ : Θ ∈ P.flatConnections I I' hP) {L : Set M} (hL : IsClosed L) (hLU : L ⊆ U)
    {f : V × M → G} (hf : ContMDiff (𝓘(ℝ, V).prod IM) I ∞ f) (hf1 : ∀ v, ∀ y ∉ L, f (v, y) = 1) :
    ∃ Ψ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
      ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle I' P.E => @id E (Ψ z.1 z.2.1 z.2.2)) ∧
      (∀ v, Ψ v ∈ P.flatConnections I I' hP) ∧ (∀ v, (∀ y, f (v, y) = 1) → Ψ v = Θ) ∧
      ∀ v, IsHorizontalSection IM I' (Ψ v) U fun y => op (f (v, y)) • s y := by
  obtain ⟨Φ, hΦ, hΦg, hΦs, hΦ1⟩ := exists_bundleMap hP hs.1 hL hLU hs.2.1 hs.2.2.1 hf hf1
  have hΦv : ∀ v, ContMDiff I' I' ∞ fun q => Φ (v, q) := fun v =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun v q => Θ (Φ (v, q)) ∘L mfderiv I' I' (fun p => Φ (v, p)) q,
    contMDiff_pullback_family hΘ.1.contMDiff hΦ,
    fun v => ⟨isConnection_comp_mfderiv hP (hΦv v) (hΦg v) hΘ.1, fun q a b =>
      (LieGroup.curvatureForm_comp_mfderiv (hΦv v)
        (fun x => LieGroup.differentiableWithinAt_formInChart hΘ.1.contMDiff x) q a b).trans
        (hΘ.2 _ _ _)⟩, fun v hv => funext fun q => ?_, fun v => ?_⟩
  · have hid : (fun p => Φ (v, p)) = id := funext fun p => hΦ1 v hv p
    ext w
    have e : mfderiv I' I' (fun p => Φ (v, p)) q w = w := by
      rw [hid, mfderiv_id]
      rfl
    exact (congrArg (fun a : E' => Θ (Φ (v, q)) a) e).trans
      (form_apply_congr Θ (congrFun hid q) _)
  · have hts : ContMDiffOn IM I' ∞ (fun y => op (f (v, y)) • s y) U :=
      hP.contMDiff_smul.comp_contMDiffOn
        (hs.2.1.prodMk (hf.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn)
    refine ⟨hs.1, hts, fun y hy => (P.proj_smul _ _).trans (hs.2.2.1 y hy), fun y hy u => ?_⟩
    have e := mfderiv_comp_apply_of_eq (g := fun p => Φ (v, p))
      (f := fun y => op (f (v, y)) • s y) y ((hΦv v).mdifferentiableAt (by simp))
      ((hts.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp)) rfl u
    have hev : ((fun p => Φ (v, p)) ∘ fun y => op (f (v, y)) • s y) =ᶠ[𝓝 y] s :=
      eventually_of_mem (hs.1.mem_nhds hy) (hΦs v)
    rw [hev.mfderiv_eq] at e
    exact ((congrArg (fun a : E' => Θ (Φ (v, op (f (v, y)) • s y)) a) e.symm).trans
      (form_apply_congr Θ hev.self_of_nhds _)).trans (hs.2.2.2 y hy u)

/-- A smooth one-form that is near every fibre a flat connection is one. -/
theorem mem_flatConnections_of_forall_nhds
    (hs : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun w : TangentBundle I' P.E => @id E (Θ w.1 w.2))
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∃ Ψ ∈ P.flatConnections I I' hP, ∀ q, P.proj q ∈ W → Θ q = Ψ q) :
    Θ ∈ P.flatConnections I I' hP := by
  refine ⟨⟨hs, fun a q w => ?_, fun q ξ => ?_⟩, fun q a b => ?_⟩ <;>
    obtain ⟨W, hW, Ψ, hΨ, hΘΨ⟩ := h (P.proj q) <;> have hq := hΘΨ q (mem_of_mem_nhds hW)
  · rw [hq, hΘΨ _ (by rw [P.proj_smul]; exact mem_of_mem_nhds hW)]
    exact hΨ.1.equivariant a q w
  · rw [hq]
    exact hΨ.1.vertical q ξ
  · have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
    rw [LieGroup.curvatureForm_congr_of_eventuallyEq (Θ' := Ψ)
      (eventually_of_mem (hπ.continuous.continuousAt hW) hΘΨ) a b]
    exact hΨ.2 q a b

omit [LieGroup I ∞ G] in
/-- The members of a smooth family of one-forms are smooth. -/
theorem contMDiff_slice {Ψ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΨ : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      (fun z : V × TangentBundle I' P.E => @id E (Ψ z.1 z.2.1 z.2.2))) (v : V) :
    ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun w : TangentBundle I' P.E => @id E (Ψ v w.1 w.2) :=
  hΨ.comp (contMDiff_const.prodMk contMDiff_id)

omit [LieGroup I ∞ G] in
/-- A sum of smooth families of one-forms with smooth coefficients is smooth. -/
theorem contMDiff_sum_smul (hP : P.IsSmooth IM I I') {ι : Type*} [Fintype ι] {ρ : ι → M → ℝ}
    (hρ : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (ρ i))
    {Ψ : ι → V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      (fun z : V × TangentBundle I' P.E => @id E (Ψ i z.1 z.2.1 z.2.2))) :
    ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞ (fun z : V × TangentBundle I' P.E =>
      @id E ((∑ i, ρ i (P.proj z.2.1) • Ψ i z.1 z.2.1) z.2.2)) := by
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  have h : ∀ i, ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, ℝ) ∞
      (fun z : V × TangentBundle I' P.E => ρ i (P.proj z.2.1)) := fun i =>
    (hρ i).comp (hπ.comp ((contMDiff_proj (TangentSpace I' (M := P.E))).comp contMDiff_snd))
  refine (contMDiff_finsetSum (t := Finset.univ) fun i _ => (h i).smul (hΨ i)).congr fun z => ?_
  exact sum_apply _ _ _

/-- **A family of connections with prescribed cocycles.**  See the module documentation. -/
theorem exists_flatFamily [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ EM]
    [FiniteDimensional ℝ E] [T2Space G] (hΘ : Θ ∈ P.flatConnections I I' hP) {r : M → M}
    (hr : ContMDiff IM IM ∞ r) {K : Set M} (hK : IsCompact K) (hrK : ∀ x, r x ∈ K) {ι : Type*}
    [Finite ι] {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x ∈ K, ∃ i, x ∈ U i)
    {s : ι → M → P.E} (hs : ∀ i, IsHorizontalSection IM I' Θ (r ⁻¹' U i) (s i))
    {g : ι → ι → V × M → G} {v₀ : V}
    (hg : ∀ i j, ContMDiffOn (𝓘(ℝ, V).prod IM) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)))
    (hgl : ∀ i j v, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, g i j (v, y) = g i j (v, x))
    (hg₀ : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j (v₀, x) * g j k (v₀, x) = g i k (v₀, x))
    (hgs : ∀ i j x, r x ∈ U i ∩ U j → s j x = op (g i j (v₀, r x)) • s i x) :
    ∃ γ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G, γ v₀ = Θ ∧
      ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle I' P.E => @id E (γ z.1 z.2.1 z.2.2)) ∧
      ∀ᶠ v in 𝓝 v₀,
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j (v, x) * g j k (v, x) = g i k (v, x)) →
          γ v ∈ P.flatConnections I I' hP ∧ ∃ (W : ι → Set M) (t : ι → M → P.E),
            (∀ x, ∃ i, x ∈ W i) ∧
              (∀ i, W i ⊆ r ⁻¹' U i ∧ IsHorizontalSection IM I' (γ v) (W i) (t i)) ∧
                ∀ i j, ∀ x ∈ W i ∩ W j, t j x = op (g i j (v, r x)) • t i x := by
  classical
  cases nonempty_fintype ι
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  obtain ⟨W', hWcov', hWo', hWcl⟩ := exists_subset_iUnion_closure_subset hK.isClosed hU
    (fun x _ => toFinite _) fun x hx => mem_iUnion.2 (hcov x hx)
  obtain ⟨f, hf, hf1, hfL, hfg⟩ := LieGroup.exists_frames (J := IM) hU
    (fun i => hK.inter_left (isClosed_closure (s := W' i)))
    (fun i => inter_subset_left.trans (hWcl i)) hg hg₀
  choose L hL hLU hfL using hfL
  let W : ι → Set M := fun i => r ⁻¹' W' i
  have hWo : ∀ i, IsOpen (W i) := fun i => (hWo' i).preimage hr.continuous
  have hcov' : ∀ x, ∃ i, x ∈ W i := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hWcov' (hrK x))
    exact ⟨i, hi⟩
  have hWU : ∀ i, W i ⊆ r ⁻¹' U i := fun i =>
    preimage_mono (subset_closure.trans (hWcl i))
  choose Ψ hΨs hΨ hΨ₀ ht using fun i => (hs i).exists_family hΘ
    ((hL i).isClosed.preimage hr.continuous) (preimage_mono (hLU i))
    (f := fun z : V × M => f i (z.1, r z.2)) ((hf i).comp (contMDiff_fst.prodMk
      (hr.comp contMDiff_snd))) fun v y hy => hfL i v (r y) hy
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM (isClosed_univ (X := M)) W hWo
    fun x _ => mem_iUnion.2 (hcov' x)
  have hρ1 : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hπ : ContMDiff I' IM ∞ P.proj := hP.contMDiff_proj
  let γ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G := fun v q =>
    ∑ i, ρ i (P.proj q) • Ψ i v q
  have hγs : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      (fun z : V × TangentBundle I' P.E => @id E (γ z.1 z.2.1 z.2.2)) :=
    contMDiff_sum_smul hP (fun i => (ρ i).contMDiff) hΨs
  refine ⟨γ, funext fun q => ?_, hγs, ?_⟩
  · show ∑ i, ρ i (P.proj q) • Ψ i v₀ q = Θ q
    rw [Finset.sum_congr rfl fun i _ => by rw [hΨ₀ i v₀ fun y => hf1 i (r y)],
      ← Finset.sum_smul, hρ1, one_smul]
  filter_upwards [hfg] with v hv hc
  let t : ι → M → P.E := fun i y => op (f i (v, r y)) • s i y
  have hrel : ∀ i j, ∀ x ∈ W i ∩ W j, t j x = op (g i j (v, r x)) • t i x := fun i j x hx => by
    show op (f j (v, r x)) • s j x = op (g i j (v, r x)) • op (f i (v, r x)) • s i x
    rw [hgs i j x ⟨hWU i hx.1, hWU j hx.2⟩, smul_smul, smul_smul, ← op_mul, ← op_mul,
      hv hc i j (r x) ⟨⟨subset_closure hx.1, hrK x⟩, subset_closure hx.2, hrK x⟩]
  have hΨij : ∀ i j q, P.proj q ∈ W i ∩ W j → Ψ i v q = Ψ j v q := fun i j q hq => by
    have ho : IsOpen (W i ∩ W j) := (hWo i).inter (hWo j)
    refine (isHorizontalSection_of_locally (hΨ i v).1 ho (t := t j) fun y hy =>
      ⟨r ⁻¹' U i, t i, hWU i hy.1, ht i v, g i j (v, r y), ?_⟩).form_eq
        ((ht j v).mono (inter_subset_right.trans (hWU j)) ho) (hΨ i v).1 (hΨ j v).1 hq
    filter_upwards [ho.mem_nhds hy, hr.continuous.continuousAt.eventually
      (hgl i j v (r y) ⟨hWU i hy.1, hWU j hy.2⟩)] with z hz hgz
    rw [hrel i j z hz, hgz]
  have hγ : ∀ i q, P.proj q ∈ W i → γ v q = Ψ i v q := fun i q hq => by
    have h : ∀ j, ρ j (P.proj q) • Ψ j v q = ρ j (P.proj q) • Ψ i v q := fun j => by
      by_cases hj : P.proj q ∈ W j
      · rw [hΨij i j q ⟨hq, hj⟩]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hj (hρ j h), zero_smul, zero_smul]
    show ∑ j, ρ j (P.proj q) • Ψ j v q = Ψ i v q
    rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_smul, hρ1, one_smul]
  refine ⟨mem_flatConnections_of_forall_nhds (contMDiff_slice hγs v) fun x => ?_, W, t, hcov',
    fun i => ⟨hWU i, ?_⟩, hrel⟩
  · obtain ⟨i, hi⟩ := hcov' x
    exact ⟨W i, (hWo i).mem_nhds hi, Ψ i v, hΨ i v, hγ i⟩
  · have h := (ht i v).mono (hWU i) (hWo i)
    refine ⟨h.1, h.2.1, h.2.2.1, fun y hy w => ?_⟩
    rw [hγ i _ (by rwa [h.2.2.1 y hy])]
    exact h.2.2.2 y hy w

end PrincipalBundle
