/-
Points of a holomorphic curve over which it has no other points.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Chern
import Canon.Lemmas.EmbeddedContact.Adjunction.CommonPoints
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndHeight
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Points over which a curve has no other points

A holomorphic curve in the symplectisation of a contact three-manifold meets its translates in
isolated points, unless it is a cylinder over a closed orbit.  So the points over which it has no
other points are dense.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.image_shift_ne`: the curve is not its translate.
* `EmbeddedContact.Parametrisation.IsCurve.exists_forall_mem_nhds`: a point over which there are no
  other ones.
-/

open EmbeddedContact Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Topology

variable {D : Type*} [TopologicalSpace D]

/-- Most points do not go to a closed set that contains no image of an open set. -/
theorem eventually_residual_notMem {Y : Type*} [TopologicalSpace Y] {w : D → Y} {S : Set D}
    (hS : IsOpen S) (hw : ContinuousOn w S) {T : Set Y} (hT : IsClosed T)
    (h : ∀ U ⊆ S, IsOpen U → U.Nonempty → ¬ MapsTo w U T) :
    ∀ᶠ z in residual D, z ∈ S → w z ∉ T := by
  have h1 : IsOpen ((S ∩ w ⁻¹' Tᶜ) ∪ (closure S)ᶜ) :=
    (hw.isOpen_inter_preimage hS hT.isOpen_compl).union isClosed_closure.isOpen_compl
  have h2 : Dense ((S ∩ w ⁻¹' Tᶜ) ∪ (closure S)ᶜ) := dense_iff_inter_open.2 fun U hU hUn => by
    by_cases h2 : (U ∩ S).Nonempty
    · have h3 := h (U ∩ S) inter_subset_right (hU.inter hS) h2
      simp only [MapsTo, not_forall] at h3
      obtain ⟨z, hz, h3⟩ := h3
      exact ⟨z, hz.1, Or.inl ⟨hz.2, h3⟩⟩
    · obtain ⟨z, hz⟩ := hUn
      exact ⟨z, hz, Or.inr fun hc => h2 (mem_closure_iff.1 hc U hU hz)⟩
  filter_upwards [residual_of_dense_open h1 h2] with z hz hzS
  exact hz.elim And.right fun h => absurd (subset_closure hzS) h

/-- A continuous function on an open part of a surface takes some value at more than countably many
points. -/
theorem exists_not_countable_fibre [ChartedSpace ℂ D] {r : D → ℝ} {U : Set D} (hU : IsOpen U)
    (hUn : U.Nonempty) (hr : ContinuousOn r U) : ∃ c, ¬ {z ∈ U | r z = c}.Countable := by
  by_contra! h
  obtain ⟨z₀, hz₀⟩ := hUn
  set e := chartAt ℂ z₀
  have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e z₀) := (e.isOpen_inter_preimage_symm hU).mem_nhds
    ⟨mem_chart_target ℂ z₀, by simpa [e] using hz₀⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hf : ContinuousOn (fun ζ => r (e.symm ζ)) (Metric.ball (e z₀) ε) :=
    hr.comp (e.continuousOn_symm.mono fun ζ hζ => (hb hζ).1) fun ζ hζ => (hb hζ).2
  have h2 (c : ℝ) : {ζ ∈ Metric.ball (e z₀) ε | r (e.symm ζ) = c}.Countable := by
    refine countable_of_injective_of_countable_image (f := e.symm) (e.symm.injOn.mono
      fun ζ hζ => (hb hζ.1).1) ((h c).mono ?_)
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨(hb hζ.1).2, hζ.2⟩
  obtain ⟨b, hbε, hbr⟩ := ((h2 (r (e.symm (e z₀)))).dense_compl ℝ).inter_open_nonempty _
    Metric.isOpen_ball ⟨e z₀, Metric.mem_ball_self hε⟩
  have hbr : r (e.symm b) ≠ r (e.symm (e z₀)) := fun h => hbr ⟨hbε, h⟩
  set m := (r (e.symm b) + r (e.symm (e z₀))) / 2
  have h3 := ((h2 m).isPreconnected_ball_diff (e z₀) ε).image (fun ζ => r (e.symm ζ))
    (hf.mono sdiff_subset)
  have h4 : m ∈ uIcc (r (e.symm b)) (r (e.symm (e z₀))) := by
    rw [mem_uIcc]
    rcases le_total (r (e.symm b)) (r (e.symm (e z₀))) with h | h
    · exact Or.inl ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    · exact Or.inr ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  obtain ⟨ζ, hζ, hζm⟩ := h3.ordConnected.uIcc_subset
    ⟨b, ⟨hbε, fun h => hbr (by simp only [m] at h; linarith [h.2])⟩, rfl⟩
    ⟨e z₀, ⟨Metric.mem_ball_self hε, fun h => hbr (by simp only [m] at h; linarith [h.2])⟩, rfl⟩ h4
  exact hζ.2 ⟨hζ.1, hζm⟩

end Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

namespace Parametrisation.IsCurve

/-- Where a curve is not vertical its projection to the three-manifold is an immersion. -/
theorem injective_projDeriv (hv : v.IsCurve α J) {z : v.Domain} (hz : z ∈ v.interior)
    (h : ¬ IsVerticalAt α v z) : Injective (v.projDeriv z) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun ha0 => h fun k w => ?_
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (v.map z).2
  have h1 : η ![v.projDeriv z (Complex.I * a), w] = 0 := by
    have h2 := (hv.2.2.2.2.2.1 z hz a).2 w
    rw [ha] at h2
    refine Eq.trans (congrArg (fun q => η ![q, w]) ?_) h2
    exact (sub_zero _).symm.trans (congrArg _ (map_zero (J (v.map z).2)).symm)
  have h2 : k = (k / a).re • a + (k / a).im • (Complex.I * a) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ ha0]
  have h3 : v.projDeriv z k = (k / a).im • v.projDeriv z (Complex.I * a) := by
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, ha, smul_zero, zero_add]
  rw [h3]
  exact (η.vecCons_smul ![w] _ _).trans ((congrArg _ h1).trans (smul_zero _))

theorem continuousOn_snd (hv : v.IsCurve α J) : ContinuousOn (fun z => (v.map z).2) v.interior :=
  continuous_snd.comp_continuousOn hv.2.2.2.2.1.continuousOn

variable [T2Space M] (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hv : v.IsCurve α J) (h0 : ¬ IsOrbitCylinder α v)
include hα hJ hv h0

/-- No open part of a curve lies over a closed orbit, unless the curve is the cylinder over it. -/
theorem not_mapsTo_orbit {C : Set M} (hC : C ∈ reebOrbits α) {U : Set v.Domain}
    (hU : U ⊆ v.interior) (hUo : IsOpen U) (hUn : U.Nonempty) :
    ¬ MapsTo (fun z => (v.map z).2) U C := fun h => by
  obtain ⟨z, hz⟩ := hUn
  obtain ⟨w, hw, hwi⟩ := exists_isCurve_cylinder hα hJ hC
  exact h0 ⟨C, hC, (hv.image_eq_of_eventually hα hJ hw (hU hz)
    ((hUo.eventually_mem hz).mono fun y hy => hwi ▸ ⟨trivial, h hy⟩)).trans hwi⟩

/-- Most points of a curve do not lie over the closed orbits at its ends. -/
theorem eventually_residual_notMem_orbit {σ : v.Domain → ℤˣ} {C : v.Domain → Set M}
    {k : v.Domain → ℕ} (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (k p)) :
    ∀ᶠ z in residual v.Domain, z ∈ v.interior → ∀ p ∈ v.punctures, (v.map z).2 ∉ C p := by
  have h (p) (hp : p ∈ v.punctures) :=
    have hCp : C p ∈ reebOrbits α := (hC p hp).mem_reebOrbits
    eventually_residual_notMem hv.isOpen_interior hv.continuousOn_snd
      (isCompact_of_mem_reebOrbits hα hCp).isClosed fun U => hv.not_mapsTo_orbit hα hJ h0 hCp
  filter_upwards [(eventually_all_finset _).2 h] with z hz hzi p hp using hz p hp hzi

/-- **Curves are not invariant under translations**, unless they are cylinders over closed
orbits. -/
theorem image_shift_ne {c : ℝ} (hc : c ≠ 0) : (v.shift c).image ≠ v.image := fun h => by
  have := hv.1
  have := hv.2.1
  choose! σ C k hC using hv.2.2.2.2.2.2.1
  obtain ⟨z, hz, hzi⟩ := (dense_of_mem_residual (hv.eventually_residual_notMem_orbit hα hJ h0
    hC)).inter_open_nonempty _ hv.isOpen_interior (hv.2.2.2.2.2.2.2.imp fun _ h => h.1)
  have h1 (n : ℕ) : ∃ y ∈ v.interior, v.map y = ((v.map z).1 + n * c, (v.map z).2) := by
    induction n with
    | zero => exact ⟨z, hz, by simp⟩
    | succ n ih =>
      have h2 : ((v.map z).1 + n * c + c, (v.map z).2) ∈ v.image := by
        rw [← h, image_shift]
        exact ⟨_, ih, rfl⟩
      exact h2.imp fun y hy => ⟨hy.1, hy.2.trans (by push_cast; ring_nf)⟩
  choose y hy hy' using h1
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map y atTop)
  have h2 : Tendsto (fun n : ℕ => |(v.map (y n)).1|) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-|(v.map z).1|)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hc)))
    have h3 := abs_sub_abs_le_abs_sub (n * c) (-(v.map z).1)
    rw [abs_neg, sub_neg_eq_add, abs_mul, Nat.abs_cast] at h3
    rw [hy']
    linarith [h3, congrArg abs (add_comm (n * c) (v.map z).1)]
  have hpp : p ∈ v.punctures :=
    ((isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hv).mem_punctures_of_mapClusterPt
      h2 hp
  have h3 : ({(v.map z).2}ᶜ : Set M) ∈ 𝓝ˢ (C p) := isOpen_compl_singleton.mem_nhdsSet.2
    fun x hx hxz => hzi hz p hpp (hxz ▸ hx)
  obtain ⟨n, hn⟩ := (MapClusterPt.frequently hp (eventually_nhdsWithin_iff.1
    (((hC p hpp).tendsToEnd hα).near h3))).exists
  exact hn (fun h => hy n (h ▸ hpp)) 0 (by simp) (show (v.map (y n)).2 = (v.map z).2 by rw [hy'])

/-- No open part of a curve lies over another part, over which the projection is an embedding. -/
theorem not_mapsTo_image {B : Set v.Domain} (hB : IsCompact B) (hBi : B ⊆ v.interior)
    (hinj : InjOn (fun z => (v.map z).2) B) (hd : ∀ z ∈ B, curveDeriv v z ≠ 0) {U : Set v.Domain}
    (hU : U ⊆ v.interior \ B) (hUo : IsOpen U) (hUn : U.Nonempty) :
    ¬ MapsTo (fun z => (v.map z).2) U ((fun z => (v.map z).2) '' B) := fun h => by
  have := hv.1
  have := hv.2.1
  have : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ v.Domain
  have h' (z) (hz : z ∈ U) : ∃ y ∈ B, (v.map y).2 = (v.map z).2 := h hz
  choose! g hgB hg using h'
  have hgc (z) (hz : z ∈ U) : ContinuousAt g z := by
    refine hB.tendsto_nhds_of_unique_mapClusterPt ((hUo.eventually_mem hz).mono hgB)
      fun y hy hyc => hinj hy (hgB z hz) ?_
    by_contra hne
    obtain ⟨N, N', hN, hN', h1⟩ := t2_separation_nhds hne
    have h2 := (continuous_snd.continuousAt.comp (hv.continuousAt (hBi hy))).eventually_mem hN
    have h3 := (continuous_snd.continuousAt.comp (hv.continuousAt (hU hz).1)).eventually_mem
      (show N' ∈ 𝓝 (v.map z).2 from hg z hz ▸ hN')
    obtain ⟨x, h4, h5, h6⟩ := ((hyc.frequently h2).and_eventually
      (h3.and (hUo.eventually_mem hz))).exists
    exact h1.le_bot ⟨h4, (congrArg (· ∈ N') (hg x h6)).mpr h5⟩
  obtain ⟨c, hc⟩ := exists_not_countable_fibre hUo hUn
    (r := fun z => (v.map (g z)).1 - (v.map z).1) fun z hz =>
      ((continuous_fst.continuousAt.comp ((hv.continuousAt (hBi (hgB z hz))).comp (hgc z hz))).sub
        (continuous_fst.continuousAt.comp (hv.continuousAt (hU hz).1))).continuousWithinAt
  refine hc ?_
  have h1 (z) (hz : z ∈ U) (hzc : (v.map (g z)).1 - (v.map z).1 = c) :
      (v.shift c).map z = v.map (g z) := Prod.ext (by
    change (v.map z).1 + c = _
    linarith) (hg z hz).symm
  obtain rfl | hc0 := eq_or_ne c 0
  · refine (hv.countable_compl hα hJ rfl).2.mono fun z hz => mem_compl fun hz' => (hU hz.1).2 ?_
    exact hz'.2.1 (g z) (hBi (hgB z hz.1)) (Prod.ext (sub_eq_zero.1 hz.2) (hg z hz.1)) ▸ hgB z hz.1
  · refine (inter_self _).subst (countable_of_isolated fun z hz => ?_)
    have h2 := (hv.shift c).eventually_map_ne_map hα hJ hv (hv.image_shift_ne hα hJ h0 hc0)
      (hU hz.1).1 (hBi (hgB z hz.1)) (h1 z hz.1 hz.2) (hd _ (hgB z hz.1))
    have h3 : Tendsto (fun y => (y, g y)) (𝓝[≠] z) (𝓝[≠] (z, g z)) :=
      (continuousAt_id.prodMk (hgc z hz.1)).continuousWithinAt.tendsto_nhdsWithin
        fun y hy h => hy (congrArg Prod.fst h)
    exact (h3.eventually h2).mono fun y hy hy' => hy (h1 y hy'.1 hy'.2)

/-- **Most points of a curve lie alone over their points** of the three-manifold. -/
theorem eventually_residual_forall_eq [CompactSpace M] : ∀ᶠ z in residual v.Domain, z ∈ v.interior →
    ¬ IsVerticalAt α v z ∧ ∀ z' ∈ v.interior, (v.map z').2 = (v.map z).2 → z' = z := by
  have := hv.1
  have := hv.2.1
  have : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ v.Domain
  have hi (z) (hz : z ∈ v.interior) : ∀ᶠ y in 𝓝[≠] z, ¬ IsVerticalAt α v y :=
    (hv.exists_hasContactOrder hα hJ h0 hz).2
  -- the points over those at which the curve is vertical
  have h1 : ∀ᶠ z in residual v.Domain, ∀ c ∈ {c | IsVerticalAt α v c} ∩ v.interior,
      z ∈ v.interior → (v.map z).2 ∉ ({(v.map c).2} : Set M) := by
    refine (eventually_countable_ball (countable_of_isolated hi)).2 fun c hc =>
      eventually_residual_notMem hv.isOpen_interior hv.continuousOn_snd isClosed_singleton
        fun U hU hUo hUn h => ?_
    obtain ⟨z, hz⟩ := hUn
    refine h0 (hv.isOrbitCylinder hα hJ (hU hz) ((hUo.eventually_mem hz).mono fun y hy => ?_))
    have h2 : v.projDeriv y = 0 := by
      have h3 : (fun z => (v.map z).2) =ᶠ[𝓝 y] fun _ => (v.map c).2 :=
        (hUo.eventually_mem hy).mono fun x hx => h hx
      exact h3.mfderiv_eq.trans mfderiv_const
    intro a w
    rw [h2]
    exact (Manifold.extDeriv (𝓡 3) α (v.map y).2).map_coord_zero 0 rfl
  -- neighbourhoods of the other points, over which the projection is an embedding
  have h2 (z) (hz : z ∈ v.interior \ {c | IsVerticalAt α v c}) : ∃ B ∈ 𝓝 z, IsCompact B ∧
      B ⊆ v.interior ∧ InjOn (fun z => (v.map z).2) B ∧ ∀ y ∈ B, curveDeriv v y ≠ 0 := by
    have h3 := hv.injective_projDeriv hz.1 hz.2
    obtain ⟨N, hN, hNi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv (J := 𝓘(ℝ, ℂ))
      (I := 𝓡 3) ((contMDiffAt_snd.comp z (hv.2.2.2.2.1.contMDiffAt
        (hv.isOpen_interior.mem_nhds hz.1))).of_le (by simp)) h3
    have h4 : ∀ᶠ y in 𝓝 z, curveDeriv v y ≠ 0 := by
      have h5 := eventually_nhdsWithin_iff.1 (hv.eventually_curveDeriv_ne_zero hα hJ hz.1)
      filter_upwards [h5] with y hy
      obtain rfl | hyz := eq_or_ne y z
      · exact fun h => one_ne_zero (α := ℂ) (h3 ((congrArg (fun L : ℂ →L[ℝ] ℝ × Space => (L 1).2)
          h).trans (map_zero (v.projDeriv y)).symm))
      · exact hy hyz
    obtain ⟨B, ⟨hB, hBc⟩, hBs⟩ := (compact_basis_nhds z).mem_iff.1
      (inter_mem (inter_mem hN h4) (hv.isOpen_interior.mem_nhds hz.1))
    exact ⟨B, hB, hBc, fun y hy => (hBs hy).2, hNi.mono fun y hy => (hBs hy).1.1,
      fun y hy => (hBs hy).1.2⟩
  choose! B hB hBc hBi hinj hd using h2
  obtain ⟨t, ht, htc, hts⟩ := TopologicalSpace.countable_cover_nhdsWithin fun z hz =>
    mem_nhdsWithin_of_mem_nhds (hB z hz)
  have h3 : ∀ᶠ z in residual v.Domain, ∀ c ∈ t, z ∈ v.interior \ B c →
      (v.map z).2 ∉ (fun z => (v.map z).2) '' B c := by
    refine (eventually_countable_ball htc).2 fun c hc => ?_
    have hc' := ht hc
    exact eventually_residual_notMem (hv.isOpen_interior.sdiff (hBc c hc').isClosed)
      (hv.continuousOn_snd.mono sdiff_subset) ((hBc c hc').image_of_continuousOn
        (hv.continuousOn_snd.mono (hBi c hc'))).isClosed fun U =>
          hv.not_mapsTo_image hα hJ h0 (hBc c hc') (hBi c hc') (hinj c hc') (hd c hc')
  filter_upwards [h1, h3] with z h4 h5 hz
  refine ⟨fun h => h4 z ⟨h, hz⟩ hz rfl, fun z' hz' hzz => ?_⟩
  obtain ⟨c, hc, hcz⟩ := mem_iUnion₂.1 (hts ⟨hz', fun h => h4 z' ⟨h, hz'⟩ hz hzz.symm⟩)
  by_cases h6 : z ∈ B c
  · exact hinj c (ht hc) hcz h6 hzz
  · exact absurd ⟨z', hcz, hzz⟩ (h5 c hc ⟨hz, h6⟩)

/-- **Points over which a curve has no other points.**  Some point at which the curve is transverse
to the contact planes and to the Reeb field lies alone over its neighbourhood. -/
theorem exists_forall_mem_nhds [CompactSpace M] (hn : IsNondegenerateReeb α) :
    ∃ z₀ ∈ v.interior, v.heightDeriv z₀ ≠ 0 ∧ ¬ IsVerticalAt α v z₀ ∧
      ∀ O ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (v.map z₀).2, ∀ z ∈ v.interior, (v.map z).2 ∈ N → z ∈ O := by
  have := hv.1
  have := hv.2.1
  choose! σ C k hC using hv.2.2.2.2.2.2.1
  obtain ⟨p, hp⟩ := punctures_nonempty hα hJ hv
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((eventually_heightDeriv_ne_zero hα hJ hn hv hp).and (eventually_mem_interior p)))
  have := Parametrisation.neBot_nhdsNE p
  obtain ⟨z₀, ⟨hzU, hzp⟩, h1, h2⟩ := (dense_of_mem_residual
    ((hv.eventually_residual_forall_eq hα hJ h0).and
      (hv.eventually_residual_notMem_orbit hα hJ h0 hC))).inter_open_nonempty (U \ {p})
        (hUo.sdiff isClosed_singleton) (nonempty_of_mem (f := 𝓝[≠] p)
          (sdiff_mem_nhdsWithin_compl (hUo.mem_nhds hpU) {p}))
  obtain ⟨hz, hzi⟩ := hU z₀ hzU hzp
  refine ⟨z₀, hzi, hz, (h1 hzi).1, fun O hO => ?_⟩
  by_contra! hN
  have hF : (comap (fun z => (v.map z).2) (𝓝 (v.map z₀).2) ⊓ 𝓟 (v.interior \ O)).NeBot :=
    inf_principal_neBot_iff.2 fun A ⟨N, hNn, hNA⟩ => by
      obtain ⟨z, hz, hzN, hzO⟩ := hN N hNn
      exact ⟨z, hNA hzN, hz, hzO⟩
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace
    (comap (fun z => (v.map z).2) (𝓝 (v.map z₀).2) ⊓ 𝓟 (v.interior \ O))
  have h3 {A : Set v.Domain} (hA : A ∈ 𝓝 y) {N : Set M} (hN : N ∈ 𝓝 (v.map z₀).2) :
      ∃ z ∈ A, (v.map z).2 ∈ N ∧ z ∈ v.interior ∧ z ∉ O :=
    clusterPt_iff_nonempty.1 hy hA (inter_mem_inf (preimage_mem_comap hN) (mem_principal_self _))
  by_cases hyi : y ∈ v.interior
  · by_cases hyz : (v.map y).2 = (v.map z₀).2
    · obtain ⟨z, hz, -, -, hzO⟩ := h3 (((h1 hzi).2 y hyi hyz).symm ▸ hO) univ_mem
      exact hzO hz
    · obtain ⟨N, N', hN, hN', h4⟩ := t2_separation_nhds hyz
      obtain ⟨z, hz, hzN, -, -⟩ := h3 ((hv.continuousOn_snd.continuousAt
        (hv.isOpen_interior.mem_nhds hyi)).preimage_mem_nhds hN) hN'
      exact h4.le_bot ⟨hz, hzN⟩
  · have hyp : y ∈ v.punctures := not_not.1 hyi
    have h4 := h2 hzi y hyp
    rw [← (isCompact_of_mem_reebOrbits hα (hC y hyp).mem_reebOrbits).isClosed.closure_eq,
      ← disjoint_nhdsSet_nhds] at h4
    obtain ⟨N, hN, N', hN', h5⟩ := Filter.disjoint_iff.1 h4
    obtain ⟨z, hz, hzN, hzi, -⟩ := h3 (eventually_nhdsWithin_iff.1
      (((hC y hyp).tendsToEnd hα).near hN)) hN'
    exact h5.le_bot ⟨hz (fun h => hyi (h ▸ hzi)) 0 (by simp), hzN⟩

end Parametrisation.IsCurve

end EmbeddedContact
