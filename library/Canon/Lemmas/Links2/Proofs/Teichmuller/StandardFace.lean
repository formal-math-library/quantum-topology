import Canon.Lemmas.QuantumTrace.Classical.FaceSide
import Canon.Models.InvarianceOfDomain.Final
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The sides of a triangle in normal position

A face of an ideal triangulation is developed in the hyperbolic plane by a parametrisation of an
ideal triangle that is only asked to be continuous and injective and to have the right limits at the
three corners. It maps every side to the geodesic between the two corners.

## Main statements

* `Published2.Links.Teichmuller.re_eq_zero_of_isStandardFace`: the side from `0` to `∞`.
-/

open UpperHalfPlane Topology Surface Set Filter Teichmuller

namespace Published2.Links.Teichmuller

variable {c : idealTriangle → ℍ} {k : Fin 3}

/-- A continuous parametrisation of the standard ideal triangle is a proper map. -/
theorem isProperMap_of_isStandardFace (hc : Continuous c) (h : IsStandardFace c k) :
    IsProperMap c := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hc, fun 𝒰 w hw => ?_⟩
  have hK : IsCompact (stdSimplex ℝ (Fin 3)) := isCompact_stdSimplex ℝ (Fin 3)
  obtain ⟨a, ha, hle⟩ := hK.ultrafilter_le_nhds (𝒰.map Subtype.val)
    (by
      rw [le_principal_iff, Ultrafilter.coe_map]
      exact mem_map.2 (univ_mem' fun y => y.2.1))
  have hle' : (𝒰 : Filter idealTriangle) ≤ comap Subtype.val (𝓝 a) := map_le_iff_le_comap.1 hle
  by_cases hv : a ∈ idealTriangle
  · have hy : (𝒰 : Filter idealTriangle) ≤ 𝓝 ⟨a, hv⟩ := by
      rwa [nhds_subtype_eq_comap]
    exact ⟨⟨a, hv⟩, tendsto_nhds_unique ((hc.tendsto _).mono_left hy) hw, hy⟩
  · obtain ⟨j, hj⟩ : ∃ j, a j = 1 := by
      by_contra! h
      exact hv ⟨ha, h⟩
    exfalso
    obtain rfl : a = Pi.single j 1 := by
      funext i
      obtain rfl | hij := eq_or_ne i j
      · rw [hj, Pi.single_eq_same]
      · have hs := Finset.add_sum_erase _ a (Finset.mem_univ j)
        rw [ha.2, hj, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha.1 i] at hs
        rw [hs i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩), Pi.single_eq_of_ne hij]
    obtain ⟨-, -, h0, h1, h2⟩ := h
    have hw' : Tendsto (fun y => (c y : ℂ)) 𝒰 (𝓝 w) := (continuous_coe.tendsto w).comp hw
    obtain rfl | rfl | rfl := (by decide : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2) j k
    · exact UpperHalfPlane.ne_zero w (tendsto_nhds_unique hw' (h0.mono_left hle'))
    · exact not_tendsto_nhds_of_tendsto_atTop (h1.mono_left hle') _
        ((continuous_im.tendsto w).comp hw)
    · have := tendsto_nhds_unique hw' (h2.mono_left hle')
      exact w.im_pos.ne' (by simpa using congrArg Complex.im this)

/-- Points that go to the interior of the standard ideal triangle lie in the interior. -/
theorem pos_of_isStandardFace (hc : Continuous c) (h : IsStandardFace c k) {y : idealTriangle}
    (h0 : -1 < (c y).re) (h1 : (c y).re < 0) (h2 : 0 < Complex.normSq (c y) + (c y).re)
    (i : Fin 3) : 0 < (y : Fin 3 → ℝ) i := by
  have : Nonempty idealTriangle := ⟨y⟩
  have hemb : IsClosedEmbedding c := .of_continuous_injective_isClosedMap hc h.1
    (isProperMap_of_isStandardFace hc h).isClosedMap
  let U : Set ℍ := {z | -1 < z.re ∧ z.re < 0 ∧ 0 < Complex.normSq z + z.re}
  have hU : IsOpen U := by
    have h3 : Continuous fun z : ℍ => Complex.normSq z + z.re :=
      (Complex.continuous_normSq.comp continuous_coe).add continuous_re
    exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const h3))
  have hUc : U ⊆ range c := fun z hz => by
    rw [h.2.1]
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hinv (z) (hz : z ∈ U) : c (Function.invFun c z) = z := Function.invFun_eq (hUc hz)
  let f : ℍ → ℝ × ℝ := fun z =>
    ((Function.invFun c z).1 i, (Function.invFun c z).1 (i + 1))
  have hf : ContinuousOn f U := by
    have h3 : ContinuousOn (Function.invFun c) U :=
      hemb.isInducing.continuousOn_iff.2 (continuousOn_id.congr hinv)
    have h4 : Continuous fun y : idealTriangle => (y.1 i, y.1 (i + 1)) :=
      ((continuous_apply i).comp continuous_subtype_val).prodMk
        ((continuous_apply (i + 1)).comp continuous_subtype_val)
    exact h4.comp_continuousOn h3
  have hinj : InjOn f U := by
    intro z hz w hw hzw
    rw [← hinv z hz, ← hinv w hw]
    congr 1
    have h3 := idealTriangle_sum (Function.invFun c z).2 i
    have h4 := idealTriangle_sum (Function.invFun c w).2 i
    have h5 : (Function.invFun c z).1 i = (Function.invFun c w).1 i := congrArg Prod.fst hzw
    have h6 : (Function.invFun c z).1 (i + 1) = (Function.invFun c w).1 (i + 1) :=
      congrArg Prod.snd hzw
    refine Subtype.ext (funext fun j => ?_)
    obtain rfl | rfl | rfl := (by decide : ∀ j i : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) j i
    · exact h5
    · exact h6
    · linarith
  have hO := InvarianceOfDomain.isOpen_image_of_charted (E := ℂ) (F := ℝ × ℝ) (by simp) hU hf hinj
  have h3 : f '' U ⊆ Prod.fst ⁻¹' Ici 0 := by
    rintro _ ⟨z, -, rfl⟩
    exact (Function.invFun c z).2.1.1 i
  have h4 := interior_maximal h3 hO
  rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, interior_Ici] at h4
  have h5 : 0 < (Function.invFun c (c y)).1 i := h4 ⟨c y, ⟨h0, h1, h2⟩, rfl⟩
  rwa [Function.leftInverse_invFun h.1 y] at h5

/-- **The side between the first two corners goes to the imaginary axis.** By invariance of domain
the sides of the triangle go to the boundary of the standard ideal triangle. -/
theorem re_eq_zero_of_isStandardFace (hc : Continuous c) (h : IsStandardFace c k)
    (y : idealTriangle) (hy : (y : Fin 3 → ℝ) (k + 2) = 0) : (c y).re = 0 := by
  let g : Ioo (0 : ℝ) 1 → ℍ := fun τ => c (sidePoint k τ)
  have hg : Continuous g := hc.comp (continuous_sidePoint k)
  have hb (τ) : (g τ).re = 0 ∨ (g τ).re = -1 ∨ (g τ).re ^ 2 + (g τ).im ^ 2 + (g τ).re = 0 := by
    by_contra! hne
    have hm : g τ ∈ standardTriangle := h.2.1 ▸ mem_range_self _
    have hn : Complex.normSq (g τ) = (g τ).re ^ 2 + (g τ).im ^ 2 := by
      rw [Complex.normSq_apply, coe_re, coe_im]
      ring
    refine (pos_of_isStandardFace hc h (lt_of_le_of_ne hm.1 hne.2.1.symm)
      (lt_of_le_of_ne hm.2.1 hne.1) (lt_of_le_of_ne hm.2.2 ?_) (k + 2)).ne'
      (sidePoint_add_two k τ)
    rw [hn]
    exact hne.2.2.symm
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hne (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 a)).NeBot := by
    rwa [← mem_closure_iff_comap_neBot, closure_Ioo zero_ne_one]
  have hre : Continuous fun τ => (g τ).re := continuous_re.comp hg
  have him : Continuous fun τ => (g τ).im := continuous_im.comp hg
  have hcl (u v : ℝ) (huv : u ≠ v) (hu : u ^ 2 + u = 0) (hb : ∀ τ, (g τ).re = u ∨ (g τ).re = v ∨
      (g τ).re ^ 2 + (g τ).im ^ 2 + (g τ).re = 0) : IsClopen {τ | (g τ).re = u} := by
    refine ⟨isClosed_eq hre continuous_const, isClosed_compl_iff.1 ?_⟩
    convert (isClosed_eq hre (continuous_const (y := v))).union
      (isClosed_eq (((hre.pow 2).add (him.pow 2)).add hre) (continuous_const (y := 0))) using 1
    ext τ
    change ¬(g τ).re = u ↔ (g τ).re = v ∨ (g τ).re ^ 2 + (g τ).im ^ 2 + (g τ).re = 0
    refine ⟨(hb τ).resolve_left, fun h h' => ?_⟩
    obtain h | h := h
    · exact huv (h'.symm.trans h)
    · rw [h'] at h
      have := pow_pos (g τ).im_pos 2
      linarith
  obtain h1 | h1 := isClopen_iff.1 (hcl (-1) 0 (by norm_num) (by norm_num) fun τ => by
    have := hb τ
    tauto)
  · obtain h0 | h0 := isClopen_iff.1 (hcl 0 (-1) (by norm_num) (by norm_num) hb)
    · have := hne 1 ⟨zero_le_one, le_rfl⟩
      obtain ⟨τ, hτ⟩ := ((h.2.2.2.1.comp (tendsto_sidePoint_one k)).eventually
        (eventually_gt_atTop 1)).exists
      have h3 := ((hb τ).resolve_left fun h3 => h0.subset h3).resolve_left fun h3 => h1.subset h3
      have h4 : 1 < (g τ).im := hτ
      nlinarith [sq_nonneg ((g τ).re + 1)]
    · obtain ⟨τ, -, rfl⟩ := exists_eq_sidePoint hy
      exact h0.symm.subset (mem_univ τ)
  · have := hne 0 ⟨le_rfl, zero_le_one⟩
    have ht := (Complex.continuous_re.tendsto 0).comp (h.2.2.1.comp (tendsto_sidePoint_zero k))
    obtain ⟨τ, hτ⟩ := (ht.eventually (lt_mem_nhds (neg_one_lt_zero (R := ℝ)))).exists
    exact absurd (h1.symm.subset (mem_univ τ)) hτ.ne'

end Published2.Links.Teichmuller
