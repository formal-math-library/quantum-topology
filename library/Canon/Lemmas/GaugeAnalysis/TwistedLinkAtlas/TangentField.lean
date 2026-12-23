/-
A field without zeros on a three-manifold that is tangent to a link and to the levels near it.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Canon.Manifold.FrameCalculus
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Exists

/-!
# A field without zeros tangent to a link

In a global frame the field whose components are the cross product of the derivatives of the two
functions of a link is killed by both, and it has no zero on the link.  Its components there fill
only finitely many curves, so a constant vector lies on none of their lines, and interpolating to
this vector away from the link leaves no zero.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_tangentField`: the field.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel Module
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}

/-- A function that is a coordinate of a chart reads that coordinate of a vector. -/
theorem mfderiv_coord {φ : OpenPartialHomeomorph Y (Coord 3)} (hφ : IsPosChart o φ) {F : Y → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) {k : Fin 3} (hFk : ∀ y ∈ φ.source, φ y k = F y)
    {r : Coord 3} (hr : r ∈ φ.target) (v : Coord 3) :
    mfderiv (𝓡 3) 𝓘(ℝ) F (φ.symm r) (mfderiv (𝓡 3) (𝓡 3) φ.symm r v) = v k := by
  have h1 : F ∘ φ.symm =ᶠ[𝓝 r] ⇑(EuclideanSpace.proj (𝕜 := ℝ) k : Coord 3 →L[ℝ] ℝ) := by
    filter_upwards [φ.open_target.mem_nhds hr] with q hq
    rw [Function.comp_apply, ← hFk _ (φ.map_target hq), φ.right_inv hq]
    rfl
  have h2 := mfderiv_comp r (hF.mdifferentiableAt (by simp))
    ((hφ.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt (φ.open_target.mem_nhds hr))
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- The derivatives of the two functions along a frame have a cross product without zeros on the
link. -/
theorem cross_ne_zero_of_mem (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) {p : Y} (hp : p ∈ K) :
    (fun a => Manifold.frameDeriv e a f p) ⨯₃
      (fun a => Manifold.frameDeriv e a g p) ≠ 0 := by
  obtain ⟨i, x, hx, rfl⟩ := hcov p
  rcases i with b | b
  · have hr : WebAtlas.sq x ∈ b.φ.target := boxMap_mem (.inl b) hx
    set p : Y := b.φ.symm (WebAtlas.sq x) with hpdef
    let B := he.toBasisAt (mem_univ p)
    have hcomb : ∀ (F : Y → ℝ) (v : TangentSpace (𝓡 3) p),
        mfderiv (𝓡 3) 𝓘(ℝ) F p v =
          (⇑(B.repr v) ⬝ᵥ fun a => Manifold.frameDeriv e a F p : ℝ) := fun F v => by
      conv_lhs => rw [← B.sum_repr v, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, he.toBasisAt_coe]
      rfl
    let u : Fin 3 → TangentSpace (𝓡 3) p := fun k =>
      mfderiv (𝓡 3) (𝓡 3) b.φ.symm (WebAtlas.sq x) (EuclideanSpace.single k (1 : ℝ) : Coord 3)
    intro hzero
    have hd := cross_dot_cross (fun a => Manifold.frameDeriv e a f p)
      (fun a => Manifold.frameDeriv e a g p) ⇑(B.repr (u 1)) ⇑(B.repr (u 2))
    rw [show boxChart (.inl b) x = p from rfl] at hzero
    rw [hzero, zero_dotProduct, dotProduct_comm (fun a => Manifold.frameDeriv e a f p),
      dotProduct_comm (fun a => Manifold.frameDeriv e a g p),
      dotProduct_comm (fun a => Manifold.frameDeriv e a f p),
      dotProduct_comm (fun a => Manifold.frameDeriv e a g p), ← hcomb, ← hcomb,
      ← hcomb, ← hcomb] at hd
    simp only [u, p, mfderiv_coord b.isPos hf (fun y hy => (b.coord y hy).1) hr,
      mfderiv_coord b.isPos hg (fun y hy => (b.coord y hy).2) hr] at hd
    simp at hd
  · exact absurd hp (b.notMem x hx)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A constant vector lies on no line through the values on a link of a smooth map to space. -/
theorem exists_notMem_lines (hK : InstantonFloer.IsSmoothLink K) {w : Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) :
    ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∀ p ∈ K, ∀ t : ℝ, t • w p ≠ a := by
  obtain ⟨m, c, hc, -, hU⟩ := hK
  let F : Fin m → ℝ × ℝ → Fin 3 → ℝ := fun i q => q.1 • w (c i (Circle.exp q.2))
  have hF : ∀ i, ContDiff ℝ 1 (F i) := fun i => by
    have h : ContDiff ℝ ∞ fun s => w (c i (Circle.exp s)) :=
      contMDiff_iff_contDiff.1 (hw.comp ((hc i).contMDiff.comp contMDiff_circleExp))
    exact (contDiff_fst.smul (h.comp contDiff_snd)).of_le (by simp)
  have hdim : dimH ({(0 : Fin 3 → ℝ)} ∪ ⋃ i, range (F i)) ≤ (2 : ℕ) := by
    rw [dimH_union, dimH_iUnion, dimH_singleton]
    refine max_le bot_le (iSup_le fun i => (hF i).dimH_range_le.trans ?_)
    simp
  obtain ⟨a, ha⟩ := (dense_compl_of_dimH_lt_finrank
    (hdim.trans_lt (by simp only [finrank_fin_fun]; norm_num))).nonempty
  refine ⟨a, fun h => ha (Or.inl h), fun p hp t h => ?_⟩
  obtain ⟨i, z, rfl⟩ : ∃ i z, c i z = p := by simpa [← hU] using hp
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  exact ha (Or.inr (mem_iUnion.2 ⟨i, (t, s), h⟩))

/-- **A field tangent to a link.**  From a global frame a field without zeros whose derivatives of
the two functions vanish near the link. -/
theorem exists_tangentField [T2Space Y] [CompactSpace Y] (hK : InstantonFloer.IsSmoothLink K)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) :
    ∃ V : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, V y ≠ 0) ∧ ∀ p ∈ K, ∀ᶠ y in 𝓝 p,
        mfderiv (𝓡 3) 𝓘(ℝ) f y (V y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (V y) = 0 := by
  let A : Y → Fin 3 → ℝ := fun y a => Manifold.frameDeriv e a f y
  let B : Y → Fin 3 → ℝ := fun y a => Manifold.frameDeriv e a g y
  let w : Y → Fin 3 → ℝ := fun y => A y ⨯₃ B y
  have hA : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y a := fun a =>
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hf (he.contMDiffOn a))
  have hB : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => B y a := fun a =>
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hg (he.contMDiffOn a))
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w := by
    refine contMDiff_pi_space.2 fun k => ?_
    fin_cases k <;> simp only [w, cross_apply] <;>
      exact ((hA _).mul (hB _)).sub ((hA _).mul (hB _))
  obtain ⟨a, ha0, ha⟩ := exists_notMem_lines hK hw
  have hKc : IsClosed K := by
    obtain ⟨m, c, hc, -, hU⟩ := hK
    exact hU ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc i).isEmbedding.continuous).isClosed
  let O : Set Y := {y | w y ⨯₃ a ≠ 0}
  have hO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    have := hw.continuous
    simp only [cross_apply]
    fun_prop
  have hKO : K ⊆ O := fun p hp =>
    crossProduct_ne_zero_iff_linearIndependent.2
      ((LinearIndependent.pair_iff' (cross_ne_zero_of_mem hf hg hcov he hp)).2 (ha p hp))
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hKc (disjoint_compl_left_iff.2 hKO)
  let u : Y → Fin 3 → ℝ := fun y => ρ y • w y + (1 - ρ y) • a
  have hu : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => u y k := fun k =>
    (ρ.contMDiff.mul (contMDiff_pi_space.1 hw k)).add
      ((contMDiff_const.sub ρ.contMDiff).mul contMDiff_const)
  have hu0 : ∀ y, u y ≠ 0 := by
    intro y h
    by_cases hy : y ∈ O
    · refine hy ?_
      have h1 : u y ⨯₃ a = ρ y • (w y ⨯₃ a) := by simp [u, cross_self]
      rw [h, map_zero, LinearMap.zero_apply] at h1
      rcases smul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd (by simpa [u, h2] using h) ha0
      · exact h2
    · exact ha0 (by simpa [u, hρ0.self_of_nhdsSet y hy] using h)
  refine ⟨fun y => ∑ k, u y k • e k y, ?_, fun y h => ?_, fun p hp => ?_⟩
  · refine contMDiffOn_univ.1 ?_
    exact ContMDiffOn.sum_section fun k _ => (hu k).contMDiffOn.smul_section (he.contMDiffOn k)
  · exact hu0 y (funext (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h))
  · have hev : ∀ᶠ y in 𝓝 p, ρ y = 1 := hρ1.filter_mono (nhds_le_nhdsSet hp)
    filter_upwards [hev] with y hy
    have key : ∀ F : Y → ℝ, mfderiv (𝓡 3) 𝓘(ℝ) F y (∑ k, u y k • e k y) =
        (u y ⬝ᵥ fun k => Manifold.frameDeriv e k F y : ℝ) := fun F => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      rfl
    have huw : u y = w y := by simp [u, hy]
    exact ⟨(key f).trans (huw ▸ (dotProduct_comm _ _).trans (dot_self_cross (A y) (B y))),
      (key g).trans (huw ▸ (dotProduct_comm _ _).trans (dot_cross_self (A y) (B y)))⟩

end GaugeAnalysis.TwistedLinkAtlas

end
