/-
Paths in a smooth surface of Euclidean 3-space are homotopic to smooth paths.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Subpath

/-!
# Smoothing a path in a surface of `ℝ³`

Let `C` be a closed subset of `ℝ³` and `F` a subset that is a smooth surface without boundary
near each of its points off `C`.  A path of the subspace `F \ C` is homotopic, relative to its
end points, to a path that is the restriction to `[0, 1]` of a smooth map `ℝ → ℝ³`, constant on
`(-∞, 1/3]` and on `[2/3, ∞)`, and that stays as close to the given path as one wishes.

The proof is local: in a flattening chart of the surface a path in a small plaque is replaced by
the straight segment between its end points, run with a smooth parameter that stops near both
ends; the segment and the path are homotopic inside the plaque, which the chart carries onto a
convex set.  A Lebesgue number cuts the given path into pieces that lie in such plaques, and
pieces that are constant near their ends concatenate to a smooth map.

## Main definitions and results

* `Knot.HasSmoothRep γ S`: the path `γ` of `F \ C` is homotopic to a path inside `S` that is the
  restriction of a smooth map of the line, constant on `(-∞, 1/3]` and on `[2/3, ∞)`.
* `Knot.HasSmoothRep.trans`: concatenations of such paths are such paths.
* `Knot.exists_isOpen_forall_hasSmoothRep`: every point of `F \ C` has a neighbourhood in which
  all paths are such paths, with `S` a small ball around the point.
* `Knot.exists_smooth_path`: every path of `F \ C` is homotopic to a smooth path within any
  tolerance.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

/-- The thirds of the unit interval are in order. -/
private theorem third_lt_two_thirds : (1 / 3 : ℝ) < 2 / 3 := by
  norm_num

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- The path `γ` of the subspace `F \ C` of `ℝ³` has a smooth representative inside the set `S`:
it is homotopic, relative to its end points, to a path `γ'` all of whose points lie in `S` and
that is the restriction to `[0, 1]` of a smooth map `ℝ → ℝ³` which is constant on `(-∞, 1/3]`
and on `[2/3, ∞)`. -/
def HasSmoothRep {x y : ↥(F \ C)} (γ : Path x y) (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (γ' : Path x y) (f : ℝ → EuclideanSpace ℝ (Fin 3)), γ'.Homotopic γ ∧ ContDiff ℝ ∞ f ∧
    (∀ t : unitInterval, f t = (γ' t : EuclideanSpace ℝ (Fin 3))) ∧
    (∀ t : ℝ, t ≤ 1 / 3 → f t = x) ∧ (∀ t : ℝ, 2 / 3 ≤ t → f t = y) ∧
    ∀ t : unitInterval, (γ' t : EuclideanSpace ℝ (Fin 3)) ∈ S

/-- A smooth representative inside `S` is one inside every larger set. -/
theorem HasSmoothRep.mono {x y : ↥(F \ C)} {γ : Path x y}
    {S S' : Set (EuclideanSpace ℝ (Fin 3))} (h : HasSmoothRep γ S) (hS : S ⊆ S') :
    HasSmoothRep γ S' := by
  obtain ⟨γ', f, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨γ', f, h1, h2, h3, h4, h5, fun t => hS (h6 t)⟩

/-- A smooth representative of a path is one of every homotopic path. -/
theorem HasSmoothRep.of_homotopic {x y : ↥(F \ C)} {γ γ₀ : Path x y}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (h : HasSmoothRep γ S) (hγ : γ.Homotopic γ₀) :
    HasSmoothRep γ₀ S := by
  obtain ⟨γ', f, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨γ', f, h1.trans hγ, h2, h3, h4, h5, h6⟩

/-- A smooth representative of a path with its end points rewritten is one of the path. -/
theorem HasSmoothRep.of_cast {x y x' y' : ↥(F \ C)} {γ : Path x y} (hx : x' = x) (hy : y' = y)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (h : HasSmoothRep (γ.cast hx hy) S) :
    HasSmoothRep γ S := by
  subst hx hy
  exact h

/-- The concatenation of two paths with smooth representatives inside `S` has one: the two smooth
maps are constant near the common end point, so that they fit together to a smooth map, which is
then run with a parameter that stops near both ends. -/
theorem HasSmoothRep.trans {x y z : ↥(F \ C)} {γ₁ : Path x y} {γ₂ : Path y z}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (h₁ : HasSmoothRep γ₁ S) (h₂ : HasSmoothRep γ₂ S) :
    HasSmoothRep (γ₁.trans γ₂) S := by
  obtain ⟨γ₁', f₁, hh₁, hf₁, he₁, hx₁, hy₁, hS₁⟩ := h₁
  obtain ⟨γ₂', f₂, hh₂, hf₂, he₂, hx₂, hy₂, hS₂⟩ := h₂
  -- the concatenation of the two smooth maps
  let h : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    if t ≤ 1 / 2 then f₁ (2 * t) else f₂ (2 * t - 1)
  have hleft : ∀ t : ℝ, t < 2 / 3 → h t = f₁ (2 * t) := by
    intro t ht
    by_cases h12 : t ≤ 1 / 2
    · exact if_pos h12
    · have e : h t = f₂ (2 * t - 1) := if_neg h12
      rw [e, hx₂ _ (by linarith), hy₁ _ (by linarith [not_le.1 h12])]
  have hright : ∀ t : ℝ, 1 / 3 < t → h t = f₂ (2 * t - 1) := by
    intro t ht
    by_cases h12 : t ≤ 1 / 2
    · have e : h t = f₁ (2 * t) := if_pos h12
      rw [e, hy₁ _ (by linarith), hx₂ _ (by linarith)]
    · exact if_neg h12
  have hh : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t (1 / 2) with ht | ht
    · have hev : h =ᶠ[𝓝 t] fun s => f₁ (2 * s) := by
        filter_upwards [Iio_mem_nhds (show t < 2 / 3 by linarith)] with s hs using hleft s hs
      exact ((hf₁.comp (contDiff_const.mul contDiff_id)).contDiffAt).congr_of_eventuallyEq hev
    · have hev : h =ᶠ[𝓝 t] fun s => f₂ (2 * s - 1) := by
        filter_upwards [Ioi_mem_nhds (show 1 / 3 < t by linarith)] with s hs using hright s hs
      exact ((hf₂.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
  have hpath : ∀ s : unitInterval,
      h s = ((γ₁'.trans γ₂') s : EuclideanSpace ℝ (Fin 3)) := by
    intro s
    rw [Path.trans_apply]
    by_cases h12 : (s : ℝ) ≤ 1 / 2
    · rw [dif_pos h12]
      have e : h s = f₁ (2 * s) := if_pos h12
      rw [e]
      exact he₁ ⟨2 * s, _⟩
    · rw [dif_neg h12]
      have e : h s = f₂ (2 * s - 1) := if_neg h12
      rw [e]
      exact he₂ ⟨2 * s - 1, _⟩
  -- reparametrise so that the ends are constant on the prescribed intervals
  let θ : unitInterval → unitInterval := fun t =>
    ⟨smoothStep (1 / 3) (2 / 3) t, smoothStep_nonneg _ _ t, smoothStep_le_one _ _ t⟩
  have hθ : Continuous θ :=
    ((contDiff_smoothStep (1 / 3) (2 / 3)).continuous.comp continuous_subtype_val).subtype_mk _
  have hθ0 : θ 0 = 0 := Subtype.ext (smoothStep_of_le third_lt_two_thirds (by norm_num))
  have hθ1 : θ 1 = 1 := Subtype.ext (smoothStep_of_ge third_lt_two_thirds (by norm_num))
  refine ⟨(γ₁'.trans γ₂').reparam θ hθ hθ0 hθ1, h ∘ smoothStep (1 / 3) (2 / 3), ?_,
    hh.comp (contDiff_smoothStep (1 / 3) (2 / 3)), ?_, ?_, ?_, ?_⟩
  · exact (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ θ hθ hθ0 hθ1⟩).trans (hh₁.hcomp hh₂)
  · intro t
    exact hpath (θ t)
  · intro t ht
    show h (smoothStep (1 / 3) (2 / 3) t) = x
    rw [smoothStep_of_le third_lt_two_thirds ht, hleft 0 (by norm_num), mul_zero]
    exact hx₁ 0 (by norm_num)
  · intro t ht
    show h (smoothStep (1 / 3) (2 / 3) t) = z
    rw [smoothStep_of_ge third_lt_two_thirds ht, hright 1 (by norm_num)]
    exact hy₂ _ (by norm_num)
  · intro t
    show ((γ₁'.trans γ₂') (θ t) : EuclideanSpace ℝ (Fin 3)) ∈ S
    rw [Path.trans_apply]
    split_ifs
    · exact hS₁ _
    · exact hS₂ _


/-- Each point of a smooth surface without boundary in the complement of a closed set has a
neighbourhood in the surface in which every path has a smooth representative close to the
point. -/
theorem exists_isOpen_forall_hasSmoothRep (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (p : ↥(F \ C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set ↥(F \ C), IsOpen V ∧ p ∈ V ∧ ∀ {x y : ↥(F \ C)} (γ : Path x y),
      Set.range γ ⊆ V → HasSmoothRep γ (ball (p : EuclideanSpace ℝ (Fin 3)) ε) := by
  obtain ⟨φ, hφ, hps, himg⟩ := hint p p.2
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  -- a ball around the image of `p` whose points come from points off `C` and close to `p`
  have hWo : IsOpen (φ.target ∩ φ.symm ⁻¹' (Cᶜ ∩ ball (p : EuclideanSpace ℝ (Fin 3)) ε)) :=
    φ.isOpen_inter_preimage_symm (hC.isOpen_compl.inter isOpen_ball)
  have hpW : φ p ∈ φ.target ∩ φ.symm ⁻¹' (Cᶜ ∩ ball (p : EuclideanSpace ℝ (Fin 3)) ε) := by
    refine ⟨φ.map_source hps, ?_⟩
    show φ.symm (φ p) ∈ Cᶜ ∩ ball (p : EuclideanSpace ℝ (Fin 3)) ε
    rw [φ.left_inv hps]
    exact ⟨p.2.2, mem_ball_self hε⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWo _ hpW
  -- the convex model set
  let K : Set (EuclideanSpace ℝ (Fin 3)) := ball (φ p) δ ∩ {y | y 0 = 0}
  have hKconv : Convex ℝ K := by
    refine (convex_ball _ _).inter ?_
    intro u hu w hw s t _ _ _
    show (s • u + t • w) 0 = 0
    have hu0 : u 0 = 0 := hu
    have hw0 : w 0 = 0 := hw
    simp [hu0, hw0]
  have hKt : ∀ u ∈ K, u ∈ φ.target := fun u hu => (hball hu.1).1
  have hKmem : ∀ u ∈ K, φ.symm u ∈ F \ C := by
    intro u hu
    have h1 : u ∈ φ '' (φ.source ∩ F) := by
      rw [himg]
      exact ⟨hKt u hu, hu.2⟩
    obtain ⟨z, hz, rfl⟩ := h1
    have h2 : φ.symm (φ z) ∈ Cᶜ := (hball hu.1).2.1
    rw [φ.left_inv hz.1] at h2 ⊢
    exact ⟨hz.2, h2⟩
  have hKball : ∀ u ∈ K, φ.symm u ∈ ball (p : EuclideanSpace ℝ (Fin 3)) ε :=
    fun u hu => (hball hu.1).2.2
  refine ⟨Subtype.val ⁻¹' (φ.source ∩ φ ⁻¹' ball (φ p) δ), ?_, ?_, ?_⟩
  · exact (φ.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  · show (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧ φ p ∈ ball (φ p) δ
    exact ⟨hps, mem_ball_self hδ⟩
  intro x y γ hγ
  have hVK : ∀ q : ↥(F \ C), (q : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∩ φ ⁻¹' ball (φ p) δ →
      φ q ∈ K := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    exact (himg ▸ Set.mem_image_of_mem φ ⟨hq.1, q.2.1⟩ :
      φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}).2
  have hγV : ∀ t, (γ t : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∩ φ ⁻¹' ball (φ p) δ :=
    fun t => hγ (mem_range_self t)
  have hxV : (x : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∩ φ ⁻¹' ball (φ p) δ := by
    simpa using hγV 0
  have hyV : (y : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∩ φ ⁻¹' ball (φ p) δ := by
    simpa using hγV 1
  -- the straight segment of the chart, slowed down at its ends
  let ℓ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    φ x + smoothStep (1 / 3) (2 / 3) t • (φ y - φ x)
  have hℓK : ∀ t, ℓ t ∈ K := by
    intro t
    have h1 := hKconv (hVK x hxV) (hVK y hyV)
      (sub_nonneg.2 (smoothStep_le_one (1 / 3) (2 / 3) t)) (smoothStep_nonneg (1 / 3) (2 / 3) t)
      (by ring)
    have h2 : ℓ t = (1 - smoothStep (1 / 3) (2 / 3) t) • φ x +
        smoothStep (1 / 3) (2 / 3) t • φ y := by
      simp only [ℓ, sub_smul, smul_sub, one_smul]
      abel
    rw [h2]
    exact h1
  have hℓ : ContDiff ℝ ∞ ℓ :=
    contDiff_const.add ((contDiff_smoothStep (1 / 3) (2 / 3)).smul contDiff_const)
  have hf : ContDiff ℝ ∞ fun t => φ.symm (ℓ t) := by
    rw [contDiff_iff_contDiffAt]
    exact fun t => (hsymm.contDiffAt (φ.open_target.mem_nhds (hKt _ (hℓK t)))).comp t
      hℓ.contDiffAt
  have hℓ0 : ∀ t : ℝ, t ≤ 1 / 3 → ℓ t = φ x := by
    intro t ht
    simp only [ℓ, smoothStep_of_le third_lt_two_thirds ht, zero_smul, add_zero]
  have hℓ1 : ∀ t : ℝ, 2 / 3 ≤ t → ℓ t = φ y := by
    intro t ht
    simp only [ℓ, smoothStep_of_ge third_lt_two_thirds ht, one_smul, add_sub_cancel]
  let γ' : Path x y :=
    { toFun := fun t => ⟨φ.symm (ℓ t), hKmem _ (hℓK t)⟩
      continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by
        show φ.symm (ℓ ((0 : unitInterval) : ℝ)) = x
        rw [hℓ0 _ (by norm_num)]
        exact φ.left_inv hxV.1)
      target' := Subtype.ext (by
        show φ.symm (ℓ ((1 : unitInterval) : ℝ)) = y
        rw [hℓ1 _ (by norm_num)]
        exact φ.left_inv hyV.1) }
  have hB : Continuous fun t : unitInterval => φ (γ t : EuclideanSpace ℝ (Fin 3)) :=
    φ.continuousOn.comp_continuous (continuous_subtype_val.comp γ.continuous) fun t => (hγV t).1
  have hmix : ∀ st : unitInterval × unitInterval,
      (1 - (st.1 : ℝ)) • ℓ st.2 + (st.1 : ℝ) • φ (γ st.2 : EuclideanSpace ℝ (Fin 3)) ∈ K :=
    fun st => hKconv (hℓK _) (hVK _ (hγV _)) (sub_nonneg.2 st.1.2.2) st.1.2.1 (by ring)
  have hhom : γ'.Homotopic γ := by
    refine ⟨{ toFun := fun st => ⟨φ.symm ((1 - (st.1 : ℝ)) • ℓ st.2 +
                (st.1 : ℝ) • φ (γ st.2 : EuclideanSpace ℝ (Fin 3))), hKmem _ (hmix st)⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · refine Continuous.subtype_mk (φ.continuousOn_symm.comp_continuous ?_ fun st =>
        hKt _ (hmix st)) _
      have hℓc : Continuous fun st : unitInterval × unitInterval => ℓ st.2 :=
        hℓ.continuous.comp (continuous_subtype_val.comp continuous_snd)
      have hBc : Continuous fun st : unitInterval × unitInterval =>
          φ (γ st.2 : EuclideanSpace ℝ (Fin 3)) := hB.comp continuous_snd
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hℓc).add
        ((continuous_subtype_val.comp continuous_fst).smul hBc)
    · intro t
      apply Subtype.ext
      show φ.symm ((1 - ((0 : unitInterval) : ℝ)) • ℓ t +
        ((0 : unitInterval) : ℝ) • φ (γ t : EuclideanSpace ℝ (Fin 3))) = φ.symm (ℓ t)
      simp
    · intro t
      apply Subtype.ext
      show φ.symm ((1 - ((1 : unitInterval) : ℝ)) • ℓ t +
        ((1 : unitInterval) : ℝ) • φ (γ t : EuclideanSpace ℝ (Fin 3))) = γ t
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact φ.left_inv (hγV t).1
    · intro s t ht
      apply Subtype.ext
      show φ.symm ((1 - (s : ℝ)) • ℓ t + (s : ℝ) • φ (γ t : EuclideanSpace ℝ (Fin 3))) =
        φ.symm (ℓ t)
      have h3 : φ (γ t : EuclideanSpace ℝ (Fin 3)) = ℓ t := by
        rcases ht with rfl | rfl
        · rw [hℓ0 _ (by norm_num), γ.source]
        · rw [hℓ1 _ (by norm_num), γ.target]
      rw [h3, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨γ', fun t => φ.symm (ℓ t), hhom, hf, fun t => rfl, ?_, ?_, fun t => hKball _ (hℓK t)⟩
  · intro t ht
    show φ.symm (ℓ t) = x
    rw [hℓ0 t ht]
    exact φ.left_inv hxV.1
  · intro t ht
    show φ.symm (ℓ t) = y
    rw [hℓ1 t ht]
    exact φ.left_inv hyV.1

/-- A path in a smooth surface without boundary in the complement of a closed subset of `ℝ³` is
homotopic, relative to its end points and within any tolerance, to a path that is the
restriction of a smooth map of the line, constant near its two ends. -/
theorem exists_smooth_path (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    {a b : ↥(F \ C)} (γ : Path a b) {η : ℝ} (hη : 0 < η) :
    ∃ (γ' : Path a b) (f : ℝ → EuclideanSpace ℝ (Fin 3)), γ'.Homotopic γ ∧ ContDiff ℝ ∞ f ∧
      (∀ t : unitInterval, f t = (γ' t : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ t : ℝ, t ≤ 1 / 3 → f t = a) ∧ (∀ t : ℝ, 2 / 3 ≤ t → f t = b) ∧
      ∀ t : unitInterval, ∃ t' : unitInterval,
        dist (γ' t : EuclideanSpace ℝ (Fin 3)) (γ t' : EuclideanSpace ℝ (Fin 3)) < η := by
  suffices h : HasSmoothRep γ
      {z | ∃ t' : unitInterval, dist z (γ t' : EuclideanSpace ℝ (Fin 3)) < η} from h
  -- neighbourhoods in which paths have smooth representatives, and a Lebesgue number
  choose V hVo hVmem hV using fun s : unitInterval =>
    exists_isOpen_forall_hasSmoothRep hC hint (γ s) hη
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
    (c := fun s => γ ⁻¹' V s) isCompact_univ (fun s => (hVo s).preimage γ.continuous)
    (fun t _ => mem_iUnion.2 ⟨t, hVmem t⟩)
  -- short subpaths
  have hshort : ∀ t₀ t₁ : unitInterval, t₀ ≤ t₁ → (t₁ : ℝ) - t₀ < δ →
      HasSmoothRep (γ.subpath t₀ t₁)
        {z | ∃ t' : unitInterval, dist z (γ t' : EuclideanSpace ℝ (Fin 3)) < η} := by
    intro t₀ t₁ h01 hlt
    obtain ⟨i, hi⟩ := hleb t₁ (mem_univ _)
    refine (hV i (γ.subpath t₀ t₁) ?_).mono fun z hz => ⟨i, hz⟩
    rw [Path.range_subpath_of_le _ _ _ h01]
    rintro _ ⟨s, hs, rfl⟩
    refine hi ?_
    show dist s t₁ < δ
    have h1 : (t₀ : ℝ) ≤ s := hs.1
    have h2 : (s : ℝ) ≤ t₁ := hs.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- all initial subpaths, by induction on their length
  have hind : ∀ k : ℕ, ∀ t : unitInterval, (t : ℝ) ≤ (k + 1) * (δ / 2) →
      HasSmoothRep (γ.subpath 0 t)
        {z | ∃ t' : unitInterval, dist z (γ t' : EuclideanSpace ℝ (Fin 3)) < η} := by
    intro k
    induction k with
    | zero =>
      intro t ht
      refine hshort 0 t t.2.1 ?_
      simp only [Nat.cast_zero, zero_add, one_mul] at ht
      simp only [Set.Icc.coe_zero, sub_zero]
      linarith
    | succ k ih =>
      intro t ht
      by_cases hk : (t : ℝ) ≤ (k + 1) * (δ / 2)
      · exact ih t hk
      · have hk' : ((k : ℝ) + 1) * (δ / 2) < t := not_le.1 hk
        push_cast at ht
        have hkδ : (0 : ℝ) ≤ k * (δ / 2) := by positivity
        have ht0 : (0 : ℝ) ≤ t - δ / 2 := by linarith
        let t₀ : unitInterval := ⟨t - δ / 2, ht0, by linarith [t.2.2]⟩
        have h1 := ih t₀ (by show (t : ℝ) - δ / 2 ≤ _; linarith)
        have h2 := hshort t₀ t (by show (t : ℝ) - δ / 2 ≤ t; linarith)
          (by show (t : ℝ) - (t - δ / 2) < δ; linarith)
        exact (h1.trans h2).of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 t₀ t⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have h01 := hind k 1 (by
    have h3 : 2 / δ * (δ / 2) = 1 := by field_simp
    have h4 : (2 / δ) * (δ / 2) ≤ ((k : ℝ) + 1) * (δ / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simp only [Set.Icc.coe_one]
    linarith)
  rw [Path.subpath_zero_one] at h01
  exact h01.of_cast _ _

end Knot
