/-
Small changes of a path of almost complex structures on the zone of a stabilised symmetric product.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ChangeFamily
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ZonePath

/-!
# Small changes of a path on the zone

Let `N l` be a smooth family of fields of endomorphisms of the plane times the plane on the domain
of the chart of the zone, with `N 0 = 0`, that commute with `i` off a compact set of tuples of
distinct points.  The paths changed on the zone by `N l` tend to the given path when `l` tends to
`0`, and are nearly symmetric for all small `l`.

## Main results

* `FurtherTheory.FloerNaturality.tendsto_zonePath`: the paths tend to the given one.
* `FurtherTheory.FloerNaturality.eventually_isNearlySymmetricPathFor_zonePath`: they are nearly
  symmetric.
-/

open Topology Set Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [Nonempty S] [Nonempty S']
  {d : ℕ} [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']

omit [Nonempty S'] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] in
/-- The fields of a smooth small family act smoothly on the tangent bundle. -/
theorem contMDiffOn_zoneField_family
    {N : ℝ → SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)} {D : Set ℝ}
    {s : Set (SymmetricProductSpace S d × (ℂ × AngleTorus))}
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun p : ℝ × (SymmetricProductSpace S d × (ℂ × AngleTorus)) => N p.1 p.2) (D ×ˢ s))
    (hb : ∀ l ∈ D, ∀ q ∈ s, ‖N l q‖ ≤ 1 / 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) (zoneModel d).tangent ∞
      (fun w : ℝ × TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus)) =>
        (⟨w.2.1, zoneField (N w.1) w.2.1 w.2.2⟩ :
          TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus))))
      (D ×ˢ (Bundle.TotalSpace.proj ⁻¹' s)) := by
  set T := TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus))
  let e₁ := equivTangentBundleProd 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)
    ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) (ℂ × AngleTorus)
  let e₂ := equivTangentBundleProd 𝓘(ℝ, ℂ) ℂ 𝓘(ℝ, ℂ) AngleTorus
  have hE₁ : ContMDiff (𝓘(ℝ, ℝ).prod (zoneModel d).tangent)
      (𝓘(ℝ, Fin d → ℂ).tangent.prod ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)).tangent) ∞
      (fun w : ℝ × T => e₁ w.2) := contMDiff_equivTangentBundleProd.comp contMDiff_snd
  have hP : ContMDiff (𝓘(ℝ, ℝ).prod (zoneModel d).tangent)
      ((𝓘(ℝ, ℂ)).tangent.prod (𝓘(ℝ, ℂ)).tangent) ∞ (fun w : ℝ × T => e₂ (e₁ w.2).2) :=
    contMDiff_equivTangentBundleProd.comp (contMDiff_snd.comp hE₁)
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun w : ℝ × T => (((e₂ (e₁ w.2).2).1.2 : ℂ), ((e₂ (e₁ w.2).2).2.2 : ℂ))) :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp
      (contMDiff_fst.comp hP)).prodMk_space (contMDiff_torusFibre.comp (contMDiff_snd.comp hP))
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) (zoneModel d) ∞
      (fun w : ℝ × T => w.2.1) :=
    (Bundle.contMDiff_proj (TangentSpace (zoneModel d))).comp contMDiff_snd
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun w : ℝ × T => conjI (N w.1 w.2.1)) (D ×ˢ (Bundle.TotalSpace.proj ⁻¹' s)) := fun w hw =>
    ContMDiffAt.comp_contMDiffWithinAt w (g := conjI (E := ℂ × ℂ))
      (f := fun w : ℝ × T => N w.1 w.2.1)
      (contDiffAt_conjI (isUnit_one_add_of_norm_le (hb _ hw.1 _ hw.2))).contMDiffAt
      ((hN.comp (contMDiff_fst.prodMk hq).contMDiffOn fun _ h => h) w hw)
  have hu := hc.clm_apply hv.contMDiffOn
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun w : ℝ × T => (⟨(e₁ w.2).1.1, Scaling.mulI (Fin d → ℂ) (e₁ w.2).1.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) :=
    ComplexStructurePath.contMDiff_tangent_smul_I.comp (contMDiff_fst.comp hE₁)
  have hmk : ContMDiff ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : ℂ × ℂ => (⟨a.1, a.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) := fun a =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, contMDiffAt_snd.congr_of_eventuallyEq
      (Eventually.of_forall fun b => by simp)⟩
  have hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) 𝓘(ℝ, ℂ).tangent ∞
      (fun w : ℝ × T => (⟨w.2.1.2.1,
        ((conjI (N w.1 w.2.1)) (((e₂ (e₁ w.2).2).1.2 : ℂ), ((e₂ (e₁ w.2).2).2.2 : ℂ))).1⟩ :
          TangentBundle 𝓘(ℝ, ℂ) ℂ)) (D ×ˢ (Bundle.TotalSpace.proj ⁻¹' s)) :=
    hmk.comp_contMDiffOn
      ((contMDiff_fst.comp (contMDiff_snd.comp hq)).contMDiffOn.prodMk
        (contDiff_fst.contMDiff.comp_contMDiffOn hu))
  have hy : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d).tangent) 𝓘(ℝ, ℂ).tangent ∞
      (fun w : ℝ × T => (⟨w.2.1.2.2,
        ((conjI (N w.1 w.2.1)) (((e₂ (e₁ w.2).2).1.2 : ℂ), ((e₂ (e₁ w.2).2).2.2 : ℂ))).2⟩ :
          TangentBundle 𝓘(ℝ, ℂ) AngleTorus)) (D ×ˢ (Bundle.TotalSpace.proj ⁻¹' s)) :=
    contMDiff_torusVector.comp_contMDiffOn
      ((contMDiff_snd.comp (contMDiff_snd.comp hq)).contMDiffOn.prodMk
        (contDiff_snd.contMDiff.comp_contMDiffOn hu))
  exact (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hfst.contMDiffOn.prodMk
    (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hz.prodMk hy)))).congr fun w _ => rfl

omit [Nonempty S] [Nonempty S'] [RiemannSurface S] [RiemannSurface S'] in
/-- The image of a continuous field of tangent vectors under a biholomorphism is continuous. -/
theorem continuousOn_planeDeriv [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S']
    {F : OpenPartialHomeomorph S S'} (hF : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω F F.source) {Y : Type*}
    [TopologicalSpace Y] {b : Y → S} {v : Y → ℂ} {s : Set Y}
    (hv : ContinuousOn (fun y => (⟨b y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) s)
    (hs : MapsTo b s F.source) :
    ContinuousOn (fun y => (⟨F (b y), planeDeriv F (b y) (v y)⟩ : TangentBundle 𝓘(ℝ, ℂ) S')) s := by
  have hF' := contMDiffOn_real hF
  refine ((hF'.continuousOn_tangentMapWithin (by simp) F.open_source.uniqueMDiffOn).comp hv
    fun y hy => hs hy).congr fun y hy => ?_
  exact (tangentMapWithin_eq_tangentMap (p := (⟨b y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) S))
    (F.open_source.uniqueMDiffWithinAt (hs hy))
    ((hF'.mdifferentiableOn (by simp)).mdifferentiableAt (F.open_source.mem_nhds (hs hy)))).symm

omit [Nonempty S'] in
/-- The squared length of a continuous field of non-zero vectors on a compact set lies between two
positive numbers. -/
theorem exists_inner_mem_Icc
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p)
    {Y : Type*} [TopologicalSpace Y] {b : Y → S'} {v : Y → ℂ} {s : Set Y} (hs : IsCompact s)
    (hv : ContinuousOn (fun y => (⟨b y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) S')) s)
    (h0 : ∀ y ∈ s, v y ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ ∀ y ∈ s, g.inner (b y) (v y) (v y) ∈ Icc m M := by
  have hc : ContinuousOn (fun y => (g.inner (b y) (v y) (v y) : ℝ)) s := by
    rw [continuousOn_iff_continuous_domRestrict] at hv ⊢
    exact continuous_iff_continuousAt.2 fun y =>
      continuousAt_inner_surface g (hv.continuousAt (x := y)) hv.continuousAt
  obtain ⟨m, hm, hm'⟩ := hs.exists_forall_le' hc (a := 0) fun y hy => g.pos _ _ (h0 y hy)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hc
  exact ⟨m, M, hm, fun y hy => ⟨hm' y hy, (le_abs_self _).trans (hM y hy)⟩⟩

variable (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
  (hd : Disjoint f.target W) (φ : OpenPartialHomeomorph S ℂ) {U : Set S} (hU : IsOpen U)
  (hUφ : Disjoint (OpenPartialHomeomorph.ofSet U hU).target φ.source)
  (τ : OpenPartialHomeomorph AngleTorus S')
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  (hφ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ φ.source) (hφ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ.symm φ.target)
  (hτ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ τ.source) (hτ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ.symm τ.target)
  {J : ℝ → ∀ x : SymmetricProductSpace S' (d + 1 + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace S' (d + 1 + 1))}
  {K : Set (SymmetricProductSpace S d × (ℂ × AngleTorus))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  (hZV : MapsTo (zoneChart (d := d) f hW hd φ hU hUφ τ)
    (zoneChart (d := d) f hW hd φ hU hUφ τ).source V)
  (hK : IsCompact K) (hKZ : K ⊆ (zoneChart (d := d) f hW hd φ hU hUφ τ).source)
  {N : ℝ → SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)} {D : Set ℝ}
  (hD : IsOpen D) (h0 : (0 : ℝ) ∈ D)
  (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel d)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
    (fun p : ℝ × (SymmetricProductSpace S d × (ℂ × AngleTorus)) => N p.1 p.2)
    (D ×ˢ (zoneChart (d := d) f hW hd φ hU hUφ τ).source))
  (hN0 : ∀ q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source, N 0 q = 0)
  (hb : ∀ l ∈ D, ∀ q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source, ‖N l q‖ ≤ 1 / 2)
  (hcomm : ∀ l ∈ D, ∀ q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source, q ∉ K →
    Scaling.mulI (ℂ × ℂ) * N l q = N l q * Scaling.mulI (ℂ × ℂ))

include hf hf' hφ hφ' hτ hτ' hJ hZV hK hKZ hD h0 hN hN0 hb hcomm in
/-- **The paths changed on the zone tend to the given one** when the fields tend to zero. -/
theorem tendsto_zonePath :
    Tendsto (fun l => zonePath f hW hd φ hU hUφ τ J (N l)) (𝓝 0)
      (@nhds (EndomorphismPath 𝓘(ℝ, Fin (d + 1 + 1) → ℂ)
        (SymmetricProductSpace S' (d + 1 + 1))) _ J) := by
  have hZ := contMDiffOn_zoneChart (d := d) f hW hd φ hU hUφ τ hf hf' hφ' hτ
  have hZ' := contMDiffOn_zoneChart_symm (d := d) f hW hd φ hU hUφ τ hf hf' hφ hτ'
  refine tendsto_chartChange hZ hZ' (contMDiffOn_zoneField_family hN hb) hJ.1 hK hKZ
    (fun l hl s hs q hq hqK u => zoneDeriv_zoneField f hW hd φ hU hUφ τ hf hf' hφ' hτ hJ hZV
      (hb l hl) (hcomm l hl) hs hq hqK u) hD h0 fun s hs q hq u => ?_
  refine zoneDeriv_zoneField (N := N 0) (K := ∅) f hW hd φ hU hUφ τ hf hf' hφ' hτ hJ hZV
    (hb 0 h0) (fun q hq _ => ?_) hs hq (notMem_empty q) u
  rw [hN0 q hq, mul_zero, zero_mul]

variable (hnd : ∀ q ∈ K, (points q.1).Nodup)
  (hg : ∀ (p : S') (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

include hf hf' hφ hφ' hτ hτ' hJ hZV hK hKZ hD h0 hN hN0 hb hcomm hnd hg in
/-- **The paths changed on the zone are nearly symmetric** when the fields are small. -/
theorem eventually_isNearlySymmetricPathFor_zonePath :
    ∀ᶠ l in 𝓝 (0 : ℝ), IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (V \ zoneChart f hW hd φ hU hUφ τ '' K) g (zonePath f hW hd φ hU hUφ τ J (N l)) := by
  have hmem := fun q (hq : q ∈ K) => (mem_zoneChart_source f hW hd φ hU hUφ τ).1 (hKZ hq)
  -- the images of the unit vector of the coordinate and of that of the torus
  have h1 : ContinuousOn (fun q : SymmetricProductSpace S d × (ℂ × AngleTorus) =>
      (⟨q.2.1, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) K :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk continuous_const)).continuousOn
  have h2 : ContinuousOn (fun q : SymmetricProductSpace S d × (ℂ × AngleTorus) =>
      (⟨q.2.2, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus)) K :=
    (contMDiff_torusVector.continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk continuous_const)).continuousOn
  obtain ⟨m₁, M₁, hm₁, hM₁⟩ := exists_inner_mem_Icc g hK
    (continuousOn_planeDeriv hf (continuousOn_planeDeriv (F := φ.symm) hφ' h1
      fun q hq => (hmem q hq).2.1) fun q hq => (hmem q hq).2.2.1) fun q hq h =>
    one_ne_zero (α := ℂ) ((bijective_mfderiv φ.symm hφ' hφ (x := q.2.1) (hmem q hq).2.1).1
      (((bijective_mfderiv f hf hf' (hmem q hq).2.2.1).1 (h.trans (map_zero _).symm)).trans
        (map_zero _).symm))
  obtain ⟨m₂, M₂, hm₂, hM₂⟩ := exists_inner_mem_Icc g hK
    (continuousOn_planeDeriv hτ h2 fun q hq => (hmem q hq).2.2.2.1) fun q hq h =>
    one_ne_zero (α := ℂ)
      ((bijective_mfderiv τ hτ hτ' (hmem q hq).2.2.2.1).1 (h.trans (map_zero _).symm))
  have hsmall : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ q ∈ K, 8 * max M₁ M₂ * ‖N l q‖ < min m₁ m₂ := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : ContinuousAt (fun p : ℝ × (SymmetricProductSpace S d × (ℂ × AngleTorus)) =>
        8 * max M₁ M₂ * ‖N p.1 p.2‖) (0, q) :=
      continuousAt_const.mul (hN.continuousOn.continuousAt
        (prod_mem_nhds (hD.mem_nhds h0) ((zoneChart f hW hd φ hU hUφ τ).open_source.mem_nhds
          (hKZ hq)))).norm
    refine hc.eventually_lt_const ?_
    show 8 * max M₁ M₂ * ‖N 0 q‖ < _
    rw [hN0 q (hKZ hq), norm_zero, mul_zero]
    exact lt_min hm₁ hm₂
  filter_upwards [hsmall, hD.mem_nhds h0] with l hl hlD
  have hsub : ∀ {m M x : ℝ}, min m₁ m₂ ≤ m → M ≤ max M₁ M₂ → x ∈ Icc m M →
      x ∈ Icc (min m₁ m₂) (max M₁ M₂) := fun h h' hx => ⟨h.trans hx.1, hx.2.trans h'⟩
  exact isNearlySymmetricPathFor_zonePath f hW hd φ hU hUφ τ hf hf' hφ hφ' hτ hτ' hJ hZV
    (hb l hlD) (hcomm l hlD) hK hKZ hnd
    (hN.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun q hq => ⟨hlD, hq⟩) hg
    (lt_min hm₁ hm₂) fun q hq => ⟨hsub (min_le_left _ _) (le_max_left _ _) (hM₁ q hq),
      hsub (min_le_right _ _) (le_max_right _ _) (hM₂ q hq), hl q hq⟩

end FurtherTheory.FloerNaturality

end
