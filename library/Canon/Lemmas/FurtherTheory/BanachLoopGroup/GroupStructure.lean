/-
New Lie groups from a given one.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SigmaManifold
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Lie groups from Lie groups

A Lie group with the reversed product is a Lie group, and so is a subgroup that is a submanifold at
the unit.  If this subgroup is normal, the whole group is a Lie group in another way, in which the
subgroup is open: as the disjoint union of its cosets.

## Main results

* `FurtherTheory.LoopGroup.lieGroup_opposite`: the reversed product.
* `FurtherTheory.LoopGroup.exists_lieGroup_subgroup`: the subgroup.
* `FurtherTheory.LoopGroup.exists_lieGroup_isOpen`: the structure in which it is open.
-/

open Function Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LoopGroup

variable {V F H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Group H]

/-- A group isomorphism onto a Lie group carries the structure of a Lie group back, with the
induced topology. -/
theorem exists_lieGroup_induced {K : Type} [TopologicalSpace K] [ChartedSpace V K] [Group K]
    [LieGroup 𝓘(ℝ, V) ∞ K] (φ : H ≃* K) :
    ∃ (t : TopologicalSpace H) (_ : ChartedSpace V H),
      LieGroup 𝓘(ℝ, V) ∞ H ∧ t = TopologicalSpace.induced φ inferInstance := by
  let t : TopologicalSpace H := TopologicalSpace.induced φ inferInstance
  let h : H ≃ₜ K :=
    { toEquiv := φ.toEquiv
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2
        (continuous_id.congr fun u => (φ.apply_symm_apply u).symm) }
  let : ChartedSpace V H := h.chartedSpacePullback
  have hM : IsManifold 𝓘(ℝ, V) ∞ H := h.isManifold_pullback 𝓘(ℝ, V) ∞
  have hh : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (h : H → K) := h.contMDiff_pullback 𝓘(ℝ, V) ∞
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (h.symm : K → H) := h.contMDiff_pullback_symm 𝓘(ℝ, V) ∞
  refine ⟨t, inferInstance, { toIsManifold := hM, contMDiff_mul := ?_, contMDiff_inv := ?_ }, rfl⟩
  · exact (hs.comp ((hh.comp contMDiff_fst).mul (hh.comp contMDiff_snd))).congr fun p =>
      ((φ.symm_apply_eq).2 (map_mul φ p.1 p.2).symm).symm
  · exact (hs.comp hh.inv).congr fun p => ((φ.symm_apply_eq).2 (map_inv φ p).symm).symm

variable [TopologicalSpace H] [ChartedSpace V H] [LieGroup 𝓘(ℝ, V) ∞ H]

/-- A Lie group with the reversed product is a Lie group. -/
theorem lieGroup_opposite :
    @LieGroup ℝ _ V _ V _ _ 𝓘(ℝ, V) ∞ H MulOpposite.opEquiv.group _ _ := by
  have h0 : IsManifold 𝓘(ℝ, V) ∞ H := inferInstance
  have h1 : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : H × H => p.2 * p.1 :=
    contMDiff_snd.mul contMDiff_fst
  have h2 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ fun a : H => a⁻¹ := contMDiff_inv _ _
  let _ : Group H := MulOpposite.opEquiv.group
  exact { toIsManifold := h0, contMDiff_mul := h1, contMDiff_inv := h2 }

/-- A translate of a set with a slice at the unit has a slice. -/
def sliceTranslate {S T : Set H} (d : Manifold.SliceAt 𝓘(ℝ, V) F S 1) (p : H)
    (h : ∀ z, p⁻¹ * z ∈ S ↔ z ∈ T) : Manifold.SliceAt 𝓘(ℝ, V) F T p where
  U := (fun z => p⁻¹ * z) ⁻¹' d.U
  V := d.V
  proj z := d.proj (p⁻¹ * z)
  param v := p * d.param v
  isOpen_U := d.isOpen_U.preimage
    (contMDiff_mul_left (I := 𝓘(ℝ, V)) (n := ∞) (a := p⁻¹)).continuous
  isOpen_V := d.isOpen_V
  mem_U := by simpa using d.mem_U
  contMDiffOn_proj := d.contMDiffOn_proj.comp
    (contMDiff_mul_left (I := 𝓘(ℝ, V)) (n := ∞) (a := p⁻¹)).contMDiffOn fun _ hz => hz
  contMDiffOn_param := (contMDiff_mul_left (I := 𝓘(ℝ, V)) (n := ∞)
    (a := p)).comp_contMDiffOn d.contMDiffOn_param
  proj_param v hv := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := d.proj_param v hv
    exact ⟨⟨(h _).1 (by simpa using h1), by simpa using h2⟩, by simpa using h3⟩
  param_proj z hz := by
    obtain ⟨h1, h2⟩ := d.param_proj _ ⟨(h z).2 hz.1, hz.2⟩
    exact ⟨h1, by rw [h2, mul_inv_cancel_left]⟩

/-- **Subgroups that are submanifolds** at the unit are Lie groups. -/
theorem exists_lieGroup_subgroup (K : Subgroup H) (d : Manifold.SliceAt 𝓘(ℝ, V) F (K : Set H) 1) :
    ∃ _ : ChartedSpace F K, LieGroup 𝓘(ℝ, F) ∞ K := by
  let d' : ∀ p : (K : Set H), Manifold.SliceAt 𝓘(ℝ, V) F (K : Set H) p := fun p =>
    sliceTranslate d p fun z => K.mul_mem_cancel_left (K.inv_mem p.2)
  let _ : ChartedSpace F K := Manifold.sliceChartedSpace d'
  have hval : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (Subtype.val : K → H) := Manifold.contMDiff_slice_val d'
  exact ⟨inferInstance,
    { toIsManifold := Manifold.isManifold_slice d'
      contMDiff_mul := Manifold.contMDiff_slice_of_comp_val d' (f := fun p : K × K => p.1 * p.2)
        ((hval.comp contMDiff_fst).mul (hval.comp contMDiff_snd))
      contMDiff_inv := Manifold.contMDiff_slice_of_comp_val d' (f := fun p : K => p⁻¹) hval.inv }⟩

/-- **A finer structure**: a normal subgroup that is a submanifold at the unit is open in another
structure of a Lie group. -/
theorem exists_lieGroup_isOpen (K : Subgroup H) [K.Normal]
    (d : Manifold.SliceAt 𝓘(ℝ, V) F (K : Set H) 1) :
    ∃ (t : TopologicalSpace H) (C : @ChartedSpace F _ H t),
      @LieGroup ℝ _ F _ F _ _ 𝓘(ℝ, F) ∞ H _ t C ∧ IsOpen[t] (K : Set H) := by
  let M : H ⧸ K → Type := fun q => {h : H | (h : H ⧸ K) = q}
  let d' : ∀ q (p : M q), Manifold.SliceAt 𝓘(ℝ, V) F {h : H | (h : H ⧸ K) = q} p := fun q p =>
    sliceTranslate d p fun z => by
      rw [SetLike.mem_coe, ← QuotientGroup.eq, show ((p.1 : H) : H ⧸ K) = q from p.2]
      exact eq_comm
  let _ : ∀ q, ChartedSpace F (M q) := fun q => Manifold.sliceChartedSpace (d' q)
  have : ∀ q, IsManifold 𝓘(ℝ, F) ∞ (M q) := fun q => Manifold.isManifold_slice (d' q)
  obtain ⟨C, hM, hC⟩ := Manifold.exists_sigma M (fun _ => F) F
    fun _ _ => ContinuousLinearEquiv.refl ℝ F
  let e : (Σ q, M q) ≃ H := Equiv.sigmaFiberEquiv _
  let _ : Group (Σ q, M q) := e.group
  -- near a point the coset does not change
  have hfst : ∀ p : Σ q, M q, ∀ᶠ p' in 𝓝 p, p'.1 = p.1 := fun p => by
    filter_upwards [(isOpen_range_sigmaMk (i := p.1)).mem_nhds ⟨p.2, rfl⟩] with p' ⟨x, hx⟩
    rw [← hx]
  have hval : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (e : (Σ q, M q) → H) := fun p => by
    obtain ⟨g, hg, hgv⟩ := (hC p.1).2 p.2
    refine ((Manifold.contMDiff_slice_val (d' p.1) (g p)).comp p hg).congr_of_eventuallyEq ?_
    filter_upwards [hfst p] with p' hp'
    obtain ⟨q', x'⟩ := p'
    obtain rfl : q' = p.1 := hp'
    exact (congrArg Subtype.val (hgv x')).symm
  have hinto : ∀ {P L N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace L]
      {J : ModelWithCorners ℝ P L} [TopologicalSpace N] [ChartedSpace L N] {f : N → Σ q, M q}
      {x : N}, ContMDiffAt J 𝓘(ℝ, V) ∞ (fun y => e (f y)) x →
        (∀ᶠ y in 𝓝 x, (f y).1 = (f x).1) → ContMDiffAt J 𝓘(ℝ, F) ∞ f x := by
    intro P L N _ _ _ J _ _ f x hf hx
    classical
    let g : N → M (f x).1 := fun y => if h : (f y).1 = (f x).1 then ⟨e (f y), (f y).2.2.trans h⟩
      else (f x).2
    have hg : ∀ y, (f y).1 = (f x).1 → (g y : H) = e (f y) := fun y hy => by simp [g, hy]
    have hgs : ContMDiffAt J 𝓘(ℝ, F) ∞ g x := Manifold.contMDiffAt_slice_of_comp_val
      (d' (f x).1) (hf.congr_of_eventuallyEq (hx.mono hg))
    exact ((hC (f x).1).1.contMDiffAt.comp x hgs).congr_of_eventuallyEq
      (hx.mono fun y hy => e.injective (hg y hy).symm)
  have hmul : ∀ p p', e (p * p') = e p * e p' := fun _ _ => e.apply_symm_apply _
  have hinv : ∀ p, e p⁻¹ = (e p)⁻¹ := fun _ => e.apply_symm_apply _
  have hmk : ∀ p : Σ q, M q, (e p : H ⧸ K) = p.1 := fun p => p.2.2
  have hS : LieGroup 𝓘(ℝ, F) ∞ (Σ q, M q) :=
    { toIsManifold := hM
      contMDiff_mul := fun p => hinto
        ((((hval.comp contMDiff_fst).mul (hval.comp contMDiff_snd)).congr fun a => hmul _ _) p) (by
          filter_upwards [continuousAt_fst.eventually (hfst p.1),
            continuousAt_snd.eventually (hfst p.2)] with a h1 h2
          rw [← hmk, ← hmk, hmul, hmul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hmk, hmk, hmk,
            hmk, h1, h2])
      contMDiff_inv := fun p => hinto ((hval.inv.congr fun a => hinv _) p) (by
        filter_upwards [hfst p] with a h1
        rw [← hmk, ← hmk, hinv, hinv, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hmk, hmk, h1]) }
  let φ : H ≃* Σ q, M q := MulEquiv.symm { e with map_mul' := hmul }
  have ho : IsOpen (range (Sigma.mk (1 : H ⧸ K) : M 1 → Σ q, M q)) := isOpen_range_sigmaMk
  have hK : φ ⁻¹' range (Sigma.mk (1 : H ⧸ K)) = K := Set.ext fun h => by
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨x, hx⟩ => congrArg Sigma.fst hx.symm, fun hh => ⟨⟨h, hh⟩, e.injective rfl⟩⟩
  have hi : IsOpen[TopologicalSpace.induced φ inferInstance] (K : Set H) :=
    isOpen_induced_iff.2 ⟨_, ho, hK⟩
  obtain ⟨t, D, hD, ht⟩ := exists_lieGroup_induced (V := F) φ
  exact ⟨t, D, hD, ht ▸ hi⟩

end FurtherTheory.LoopGroup
