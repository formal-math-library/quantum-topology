/-
The ends of a cobordism, read over the line times the three-sphere.
-/
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# The ends of a cobordism, read over `ℝ × S³`

The ends of the orbifold of a cobordism are cylinders over the orbifolds of two links.  On them the
frame of the cobordism is the product of the line with the frame of the link.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReadAt`: an end with its slice over the
  three-sphere.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.eq_productGram`: the frame over a cylinder.
* `FurtherProofs.Orbifold.IsCobordism.isReadAt`: the frame on an end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The components of a tangent vector of the three-sphere are determined by the vector. -/
private theorem eq_of_sum_smul_eq {x : ℍ[ℝ]} (hx : x ≠ 0) {u v : Fin 3 → ℝ}
    (h : ∑ a, u a • (x * imUnit a) = ∑ a, v a • (x * imUnit a)) : u = v := by
  simp only [← mul_smul_comm, ← Finset.mul_sum] at h
  obtain ⟨-, h0, h1, h2⟩ := sum_smul_imUnit_components u
  obtain ⟨-, e0, e1, e2⟩ := sum_smul_imUnit_components v
  rw [mul_left_cancel₀ hx h] at h0 h1 h2
  funext a
  fin_cases a
  exacts [h0.symm.trans e0, h1.symm.trans e1, h2.symm.trans e2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ} {W : F.Ends N ς}
  {k : κ} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {V' : Set ℍ[ℝ]}
  {G' R' : Gram} {A' : Form} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}

variable (W k V R r V' R' r' c) in
/-- Over the end `k` the complement and the frame over `ℝ × S³` are those of the slice, whose points
go to the three-sphere by `r'`, and the time on the end is moved by `c`. -/
structure QuaternionBundle.Ends.IsReadAt : Prop where
  map_eq (p : ℝ × (N k).Slice) : 0 < ς k * p.1 → r ((W.endAt k).map p) = (p.1 + c, r' p.2)
  slice_eq (t : ℝ) : 0 < ς k * t → V (t + c) = V'
  frame_eq (t : ℝ) {x : ℍ[ℝ]} : 0 < ς k * t → x ∈ V' → R (t + c) x = productGram (R' x)

/-- **The frame over a cylinder** is the product of the line with the frame of the slice. -/
theorem IsCobordism.eq_productGram {N₁ : SliceDatum (𝓡 3)} {ρ : N₁.Slice → ℍ[ℝ]}
    (h : IsCobordism V G A₀ R F r) (h' : IsSphere V' G' A' R' N₁.bundle ρ)
    {j : OpenPartialHomeomorph (ℝ × N₁.Slice) X}
    (hj : N₁.frame.cylinder.IsIdentification T j)
    (hr : ∀ p ∈ j.source, r (j p) = (p.1 + c, ρ p.2)) {t : ℝ} {y : N₁.Slice}
    (hp : (t, y) ∈ j.source) (hV : ρ y ∈ V (t + c)) (hy : ρ y ∈ V') :
    R (t + c) (ρ y) = productGram (R' (ρ y)) := by
  have h1 (μ : Fin 4) : T.frameDeriv μ r (j (t, y)) = (R (t + c) (ρ y) μ 0,
      ∑ a : Fin 3, R (t + c) (ρ y) μ a.succ • (ρ y * imUnit a)) := by
    have e1 := hr (t, y) hp
    have e2 := h.isReading.mfderiv_frame (y := lift (j (t, y))) μ (by
      rwa [Function.comp_apply, proj_lift, e1])
    rw [Function.comp_apply, proj_lift, e1] at e2
    exact e2
  have h2 : IsSmoothFunction I r := h.isReading.contMDiff
  have h3 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun p : ℝ × N₁.Slice => (p.1 + c, ρ p.2) :=
    (contMDiff_fst.add contMDiff_const).prodMk_space (h'.isReading.contMDiff.comp contMDiff_snd)
  have h4 : r ∘ j =ᶠ[𝓝 (t, y)] fun p => (p.1 + c, ρ p.2) := by
    filter_upwards [j.open_source.mem_nhds hp] with p hp using hr p hp
  have h5 (μ : Fin 4) := (hj.frameDeriv_comp hp μ
    (h2.isDiffFunctionAt _)).symm.trans (MetricFrame.frameDeriv_congr _ μ h4)
  have h6 := (h1 0).symm.trans ((h5 0).trans ((MetricFrame.frameDeriv_cylinder_zero _
    (h3.isDiffFunctionAt _)).trans
      (((hasDerivAt_id t).add_const c).prodMk (hasDerivAt_const t (ρ y))).deriv))
  have h8 : IsSmoothFunction (𝓡 3) fun x : N₁.Slice => (t + c, ρ x) :=
    contMDiff_const.prodMk_space h'.isReading.contMDiff
  have h7 (i : Fin 3) : (R (t + c) (ρ y) i.succ 0,
      ∑ a : Fin 3, R (t + c) (ρ y) i.succ a.succ • (ρ y * imUnit a)) =
        (0, ∑ a, R' (ρ y) i a • (ρ y * imUnit a)) := by
    refine (h1 i.succ).symm.trans ((h5 i.succ).trans
      ((MetricFrame.frameDeriv_cylinder_succ _ i (h3.isDiffFunctionAt _)).trans (Prod.ext ?_ ?_)))
    · exact (MetricFrame.frameDeriv_clm_apply _ i (.fst ℝ ℝ ℍ[ℝ])
        (h8.isDiffFunctionAt _)).symm.trans (MetricFrame.frameDeriv_fun_const _ i _ _)
    · refine (MetricFrame.frameDeriv_clm_apply _ i (.snd ℝ ℝ ℍ[ℝ])
        (h8.isDiffFunctionAt _)).symm.trans ?_
      have e2 := h'.isReading.mfderiv_frame (y := lift y) i (by
        rwa [Function.comp_apply, proj_lift])
      rw [Function.comp_apply, proj_lift] at e2
      exact e2
  have h9 : ρ y ≠ 0 := by
    have e2 := h'.isReading.norm_eq_one (lift y)
    rw [Function.comp_apply, proj_lift] at e2
    exact norm_ne_zero_iff.1 (e2.trans_ne one_ne_zero)
  ext μ ν
  refine Fin.cases (Fin.cases ?_ (fun a => ?_) ν) (fun i => Fin.cases ?_ (fun a => ?_) ν) μ
  · exact congrArg Prod.fst h6
  · exact h.isReading.apply_zero_succ a hV
  · exact congrArg Prod.fst (h7 i)
  · exact congrFun (eq_of_sum_smul_eq (u := fun a => R (t + c) (ρ y) i.succ a.succ)
      (v := R' (ρ y) i) h9 (congrArg Prod.snd (h7 i))) a

/-- **The frame on an end** is determined by the end. -/
theorem IsCobordism.isReadAt (h : IsCobordism V G A₀ R F r)
    (h' : IsSphere V' G' A' R' (N k).bundle r')
    (hr : ∀ p : ℝ × (N k).Slice, 0 < ς k * p.1 → r ((W.endAt k).map p) = (p.1 + c, r' p.2))
    (hV : ∀ t, 0 < ς k * t → V (t + c) = V') : W.IsReadAt k V R r V' R' r' c := by
  refine ⟨hr, hV, fun t x ht hx => ?_⟩
  obtain ⟨y, rfl⟩ := h'.subset_range hx
  exact h.eq_productGram h' (W.endAt k).isIdentification.toIsIdentification
    (fun p hp => hr p (((W.endAt k).mem_source_map p).1 hp)) (((W.endAt k).mem_source_map _).2 ht)
    (by rwa [hV t ht]) hx

end FurtherProofs.Orbifold
