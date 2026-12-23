import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfExtension
import Canon.Lemmas.FurtherNotions.OverLink.Retraction

/-!
# The half of a submanifold on one side of a hyperplane

A submanifold crosses a hyperplane transversally.  Its half on one side of the hyperplane is a
retract of a neighbourhood, and has the tangent spaces of the submanifold, also on the hyperplane.

## Main results

* `FurtherNotions.isSubmanifold_inter_hyperplane`: the part on the hyperplane is a submanifold.
* `FurtherNotions.exists_retraction_half`: the retraction to the half.
* `FurtherNotions.mfderiv_eq_of_half`: the values on the half determine the differential on it.
* `FurtherNotions.mfderiv_mem_tangentSpace_of_half`: a map that carries the half to another submanifold
  carries all tangent vectors at the half to tangent vectors.
-/

open Filter Function HigherBord Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  {N : Set V} {L : V →L[ℝ] ℝ}

/-- The part of a submanifold on a hyperplane that it crosses transversally is a submanifold. -/
theorem isSubmanifold_inter_hyperplane (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0) :
    IsSubmanifold m (N ∩ {y | L y = 0}) := by
  rintro x ⟨hx, hx0⟩
  obtain ⟨c, F, hc, hF⟩ := hN x hx
  obtain ⟨v, hv, hv0⟩ := hL x hx hx0
  rw [tangentSpace_eq_ker hF hx] at hv
  have h := hF.inter_level L hv hv0
  rw [show L x = 0 from hx0] at h
  exact ⟨c + 1, _, by omega, h⟩

/-- The half of a submanifold that crosses a hyperplane transversally is a retract of a
neighbourhood. -/
theorem exists_retraction_half (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0) :
    ∃ (U : Set N) (R : N → N), IsOpen U ∧ {x : N | 0 ≤ L x} ⊆ U ∧ ContinuousOn R U ∧
      MapsTo R U {x | 0 ≤ L x} ∧ ∀ x : N, 0 ≤ L x → R x = x := by
  classical
  obtain ⟨W, r, hW, hSW, hr⟩ :=
    exists_retraction_of_isSubmanifold (isSubmanifold_inter_hyperplane hN hL)
  have hc : Continuous fun x : N => L x := L.continuous.comp continuous_subtype_val
  have hWo : IsOpen {x : N | (x : V) ∈ W} := hW.preimage continuous_subtype_val
  have hpo : IsOpen {x : N | 0 < L x} := isOpen_lt continuous_const hc
  let q (x : {x : N | (x : V) ∈ W}) : N := ⟨r ⟨x, x.2⟩, (r ⟨x, x.2⟩).2.1⟩
  have hq : Continuous q := (continuous_subtype_val.comp (r.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
  let R (x : N) : N := if 0 ≤ L x then x else if hx : (x : V) ∈ W then q ⟨x, hx⟩ else x
  have hR (x : N) (hx : 0 ≤ L x) : R x = x := if_pos hx
  refine ⟨{x | 0 < L x} ∪ {x | (x : V) ∈ W}, R, hpo.union hWo, fun x (hx : 0 ≤ L x) =>
    hx.lt_or_eq.imp id fun h => hSW ⟨x.2, h.symm⟩, ?_, ?_, hR⟩
  · refine ContinuousOn.union_of_isOpen (continuousOn_id.congr fun x hx => hR x (le_of_lt hx)) ?_
      hpo hWo
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.if_le hq continuous_const (hc.comp continuous_subtype_val)
      fun x hx => Subtype.ext (hr ⟨x, x.2⟩ ⟨x.1.2, hx.symm⟩).symm).congr fun x => ?_
    simp [R, show (x.1 : V) ∈ W from x.2]
  · intro x hx
    by_cases h0 : 0 ≤ L x
    · exact (hR x h0).symm ▸ h0
    · have hxW := hx.resolve_left fun h => h0 (le_of_lt h)
      have h : R x = q ⟨x, hxW⟩ := (if_neg h0).trans (dif_pos hxW)
      rw [h]
      exact (r ⟨x, hxW⟩).2.2.ge

variable [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) ∞ N]

/-- A map that vanishes on the half of a submanifold near a point has differential zero there. -/
theorem mfderiv_eq_zero_of_half (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0)
    (hι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : N → W}
    (hg : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, W) ∞ g) {x : N} (hx : 0 ≤ L x)
    (h : ∀ᶠ y : N in 𝓝 x, 0 ≤ L y → g y = 0) : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, W) g x = 0 := by
  -- there are points off the hyperplane as near as one likes
  have hfreq : ∃ᶠ y : N in 𝓝 x, 0 < L y := fun h => by
    have h0 : L x = 0 := hx.antisymm' (not_lt.1 h.self_of_nhds)
    obtain ⟨v, hv, hv0⟩ := hL x x.2 h0
    refine mfderiv_comp_ne_zero (L := -L) finrank_euclideanSpace_fin hN
      (hι.mdifferentiableAt (by simp)) (.of_forall fun y : N => y.2) (hιd x)
      ⟨v, hv, neg_ne_zero.2 hv0⟩ (IsLocalMin.mfderiv_eq_zero' ?_)
    filter_upwards [h] with y hy
    simpa [h0] using hy
  -- in a chart the derivative vanishes at these points, so at the given one
  set φ := extChartAt (𝓡 (m + 1)) x
  set G : EuclideanSpace ℝ (Fin (m + 1)) → W := g ∘ φ.symm
  have hG : ContDiffOn ℝ ∞ G φ.target :=
    (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  have hd : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, W) g x = fderiv ℝ G (φ x) := by
    rw [(hg.mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  rw [hd]
  have hcont : ContinuousAt (fderiv ℝ G) (φ x) :=
    (hG.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
      (hT.mem_nhds (mem_extChartAt_target x))
  by_contra hne
  obtain ⟨y, hy, hy0, hyh, hys⟩ := (hfreq.and_eventually
    (((continuousAt_extChartAt x).eventually (hcont.eventually_ne hne)).and
      (h.eventually_nhds.and
        (eventually_mem_set.2 (extChartAt_source_mem_nhds (I := 𝓡 (m + 1)) x))))).exists
  have h0 : ∀ᶠ z in 𝓝 y, g z = 0 := by
    filter_upwards [(isOpen_lt continuous_const (L.continuous.comp continuous_subtype_val)).mem_nhds
      hy, hyh] with z hz hzh
    exact hzh (le_of_lt hz)
  have h : G =ᶠ[𝓝 (φ y)] fun _ => 0 := by
    have := continuousAt_extChartAt_symm' (I := 𝓡 (m + 1)) hys
    rw [ContinuousAt, φ.left_inv hys] at this
    exact this.eventually h0
  exact hy0 (h.fderiv_eq.trans (fderiv_const_apply 0))

/-- Maps that agree on the half of a submanifold near a point have the same differential there. -/
theorem mfderiv_eq_of_half (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0)
    (hι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x))
    {f g : N → V} (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ f) (hg : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ g)
    {x : N} (hx : 0 ≤ L x) (h : ∀ᶠ y : N in 𝓝 x, 0 ≤ L y → f y = g y) :
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x = mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) g x := by
  have h0 := mfderiv_eq_zero_of_half hN hL hι hιd (hf.sub hg) hx
    (h.mono fun y hy hy0 => sub_eq_zero.2 (hy hy0))
  have h1 := mfderiv_sub (hf.mdifferentiableAt (x := x) (by simp)) (hg.mdifferentiableAt (by simp))
  exact sub_eq_zero.1 (h1.symm.trans h0)

/-- A map that carries the half of a submanifold to another submanifold carries its tangent vectors
to tangent vectors. -/
theorem mfderiv_mem_tangentSpace_of_half (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → ∃ v ∈ tangentSpace N y, L v ≠ 0)
    (hι : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : N → V))
    (hιd : ∀ x, Injective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : N → V) x))
    {f : N → V} (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, V) ∞ f) {d : ℕ} {N' : Set V}
    (hN' : IsSubmanifold d N') (hfN : ∀ x : N, 0 ≤ L x → f x ∈ N') {x : N} (hx : 0 ≤ L x)
    (v : TangentSpace (𝓡 (m + 1)) x) :
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) f x v ∈ tangentSpace N' (f x) := by
  obtain ⟨c, F, -, hF⟩ := hN' (f x) (hfN x hx)
  rw [tangentSpace_eq_ker hF (hfN x hx)]
  obtain ⟨hFs, -, O, hO, hxO, hFO⟩ := hF
  have h := mfderiv_eq_zero_of_half hN hL hι hιd (hFs.contMDiff.comp hf) hx (by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with z hzO hz
    exact (hFO.le ⟨hfN z hz, hzO⟩).1)
  rw [mfderiv_comp x (hFs.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

end FurtherNotions
