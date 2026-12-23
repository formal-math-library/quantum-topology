import Canon.Lemmas.HigherFusion.Ribbon.Bun.Atlas
import Canon.Lemmas.Topology.FiniteColours
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Abstract families of manifolds with walls are embedded

A family of manifolds with walls over a space of parameters that is given by charts embeds in some
`ℝ^N`.

## Main results

* `HigherFusion.IsWalledAtlas.exists_isManifold`: the embedding.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace} {Y ι : Type*} [TopologicalSpace Y] {B : Set Q.Point}
  {base : Y → Q.Point} {wall : Set Y} {U : ι → Set Y} {m : ι → Set ℝ × Set ℝ}
  {t : ι → Y → Fin 3 → ℝ}

namespace IsWalledAtlas

/-- A bump function in the coordinates of a chart. -/
theorem exists_bump [T2Space Y] [LocallyCompactSpace Y] [FiniteDimensional ℝ Q.Vec]
    (h : IsWalledAtlas B base wall U m t) {i : ι} {O K : Set Y} (hO : IsOpen O) (hOU : O ⊆ U i)
    (hK : IsCompact K) (hKO : K ⊆ O) : ∃ (β : (Fin 3 → ℝ) × Q.Vec → ℝ) (C : Set Y),
      ContDiff ℝ ∞ β ∧ IsClosed C ∧ C ⊆ O ∧ (∀ y ∈ K, 0 < β (t i y, Q.vec (base y))) ∧
        ∀ y ∈ O, β (t i y, Q.vec (base y)) ≠ 0 → y ∈ C := by
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  obtain ⟨β, hβ, hβ', hβ0⟩ := (isOpen_interior (s := {v : (Fin 3 → ℝ) × Q.Vec |
    ∀ z ∈ U i, (t i z, Q.vec (base z)) = v → z ∈ C})).exists_contDiff_support_eq (n := ⊤)
  refine ⟨β, C, hβ', hC.isClosed, hCO, fun y hy => ?_, fun y hy hy0 => ?_⟩
  · refine lt_of_le_of_ne (hβ0 (mem_range_self _)).1 (Ne.symm ?_)
    rw [← Function.mem_support, hβ, mem_interior_iff_mem_nhds]
    have hc : ContinuousAt (fun v : (Fin 3 → ℝ) × Q.Vec => (v.1, Q.retract v.2))
        (t i y, Q.vec (base y)) :=
      (continuous_fst.prodMk (Q.continuous_retract.comp' continuous_snd)).continuousAt
    have h1 := hc.eventually (p := fun x => ∀ z ∈ U i, (t i z, base z) = x → z ∈ C) (by
      beta_reduce
      rw [Q.retract_vec]
      exact h.eventually_of_eventually (hOU (hKO hy)) (mem_interior_iff_mem_nhds.1 (hKC hy)))
    filter_upwards [h1] with v hv z hz hzv
    exact hv z hz (by rw [← hzv, Q.retract_vec])
  · rw [← Function.mem_support, hβ] at hy0
    exact interior_subset hy0 y (hOU hy) rfl

/-- The coordinates of a family of disjoint parts of charts, with a bump function and the number of
the part.  All of them can be read off where the bump function is positive. -/
theorem exists_colour [T2Space Y] [LocallyCompactSpace Y] [FiniteDimensional ℝ Q.Vec]
    (h : IsWalledAtlas B base wall U m t) {O K : ℕ → Set Y} {a : ℕ → ι} (hO : ∀ n, IsOpen (O n))
    (hOU : ∀ n, O n ⊆ U (a n)) (hK : ∀ n, IsCompact (K n)) (hKO : ∀ n, K n ⊆ O n)
    (hd : Pairwise (Function.onFun Disjoint O)) (hf : LocallyFinite O) :
    ∃ (f : Y → ℝ × (Fin 3 → ℝ) × ℝ) (β : ℕ → (Fin 3 → ℝ) × Q.Vec → ℝ),
      (∀ n, ContDiff ℝ ∞ (β n)) ∧ (∀ n, ∀ y ∈ O n, f y = (β n (t (a n) y, Q.vec (base y)),
        β n (t (a n) y, Q.vec (base y)) • t (a n) y, β n (t (a n) y, Q.vec (base y)) * n)) ∧
          (∀ i, ∀ y ∈ U i, Q.IsSmoothAlong base (t i) f y) ∧
            ∀ n, ∀ y ∈ K n, ∀ᶠ x in 𝓝 (f y), 0 < x.1 ∧ ∀ z, f z = x → z ∈ O n := by
  classical
  choose β C hβ hC hCO hβK hβC using fun n => h.exists_bump (hO n) (hOU n) (hK n) (hKO n)
  let φ : ℕ → (Fin 3 → ℝ) × Q.Vec → ℝ × (Fin 3 → ℝ) × ℝ := fun n v =>
    (β n v, β n v • v.1, β n v * n)
  have hφ : ∀ n, ContDiff ℝ ∞ (φ n) := fun n =>
    (hβ n).prodMk (((hβ n).smul contDiff_fst).prodMk ((hβ n).mul contDiff_const))
  let f : Y → ℝ × (Fin 3 → ℝ) × ℝ := fun y =>
    if hy : ∃ n, y ∈ O n then φ hy.choose (t (a hy.choose) y, Q.vec (base y)) else 0
  have hfO : ∀ n, ∀ y ∈ O n, f y = φ n (t (a n) y, Q.vec (base y)) := fun n y hy => by
    have hy' : ∃ n, y ∈ O n := ⟨n, hy⟩
    have : hy'.choose = n := by
      by_contra hne
      exact disjoint_left.1 (hd hne) hy'.choose_spec hy
    simp only [f, dif_pos hy', this]
  refine ⟨f, β, hβ, hfO, fun i y hi => ?_, fun n y hy => ?_⟩
  · by_cases hy : ∃ n, y ∈ O n
    · obtain ⟨n, hn⟩ := hy
      exact (h.isSmoothAlong i (a n) y hi (hOU n hn)).trans ⟨φ n,
        .of_forall fun v => (hφ n).contDiffAt, mem_of_superset ((hO n).mem_nhds hn) (hfO n)⟩
    · have hS : IsClosed (⋃ n, C n) := (hf.subset hCO).isClosed_iUnion hC
      refine ⟨0, .of_forall fun v => contDiffAt_const, ?_⟩
      filter_upwards [hS.isOpen_compl.mem_nhds fun hy' => hy (mem_iUnion.1 (iUnion_mono hCO hy'))]
        with z hz
      by_cases hz' : ∃ n, z ∈ O n
      · obtain ⟨n, hn⟩ := hz'
        have h0 : β n (t (a n) z, Q.vec (base z)) = 0 := by
          by_contra hne
          exact hz (mem_iUnion.2 ⟨n, hβC n z hn hne⟩)
        rw [hfO n z hn]
        simp only [φ, h0, zero_smul, zero_mul]
        rfl
      · exact dif_neg hz'
  · have h1 : 0 < (f y).1 := by
      rw [hfO n y (hKO n hy)]
      exact hβK n y hy
    have h2 : (f y).2.2 / (f y).1 = n := by
      rw [div_eq_iff h1.ne', hfO n y (hKO n hy)]
      exact mul_comm _ _
    have hc : ContinuousAt (fun x : ℝ × (Fin 3 → ℝ) × ℝ => x.2.2 / x.1) (f y) :=
      (continuous_snd.comp' continuous_snd).continuousAt.div continuous_fst.continuousAt h1.ne'
    have h3 := hc.eventually (p := fun r => r ∈ Ioo (n - 1 : ℝ) (n + 1)) (by
      beta_reduce
      rw [h2]
      exact Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h1), h3] with x hx hx'
    refine ⟨hx, ?_⟩
    rintro z rfl
    by_cases hz : ∃ k, z ∈ O k
    · obtain ⟨k, hk⟩ := hz
      have h4 : (f z).2.2 / (f z).1 = k := by
        rw [div_eq_iff hx.ne', hfO k z hk]
        exact mul_comm _ _
      rw [h4] at hx'
      have h5 : (n : ℝ) < k + 1 := by linarith [hx'.1]
      have h6 : (k : ℝ) < n + 1 := hx'.2
      norm_cast at h5 h6
      rwa [show n = k by omega]
    · exact absurd (congrArg Prod.fst (dif_neg hz : f z = 0)) hx.ne'

/-- Every point of an abstract family has a neighbourhood that goes injectively into the space of
coordinates. -/
theorem exists_injOn (h : IsWalledAtlas B base wall U m t) (y : Y) :
    ∃ V ∈ 𝓝 y, ∃ f : Y → (Fin 3 → ℝ) × Q.Vec, ContinuousOn f V ∧ InjOn f V := by
  obtain ⟨i, hi⟩ := h.exists_mem y
  refine ⟨U i, (h.isOpen i).mem_nhds hi, fun z => (t i z, Q.vec (base z)), fun z hz => ?_,
    fun z hz z' hz' h1 => ?_⟩
  · exact ((h.continuousAt hz).fst.prodMk
      (Q.continuous_vec.continuousAt.comp (h.continuousAt hz).snd)).continuousWithinAt
  · obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact h.injOn i hz hz' (Prod.ext h2 (Function.LeftInverse.injective Q.retract_vec h3))

/-- An abstract family over a closed set of parameters has a smooth map to some `ℝ^N` from whose
values the coordinates of a point can be read off, near every point in one of the charts. -/
theorem exists_coordinates [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℝ Q.Vec]
    (h : IsWalledAtlas B base wall U m t) (hB : IsClosed B) :
    ∃ (N : ℕ) (e : Y → Fin N → ℝ), (∀ i, ∀ y ∈ U i, Q.IsSmoothAlong base (t i) e y) ∧
      ∀ y, ∃ i, y ∈ U i ∧ ∃ (φ : (Fin N → ℝ) → Fin 3 → ℝ) (κ : (Fin 3 → ℝ) × Q.Vec → Fin N → ℝ),
        (∀ᶠ v in 𝓝 (e y), ContDiffAt ℝ ∞ φ v ∧ ∀ z, e z = v → z ∈ U i ∧ φ v = t i z) ∧
          (∀ᶠ x in 𝓝 (t i y, Q.vec (base y)), ContDiffAt ℝ ∞ κ x ∧ φ (κ x) = x.1) ∧
            ∀ᶠ z in 𝓝 y, e z = κ (t i z, Q.vec (base z)) := by
  have := h.locallyCompactSpace hB
  obtain ⟨c, O, K, hOK, hOU, hd, hf, hK⟩ := FiniteColours.exists_colours h.exists_injOn h.isOpen
    (eq_univ_of_forall fun y => mem_iUnion.2 (h.exists_mem y))
  choose a ha using hOU
  choose f β hβ hfO hfs hfK using fun k => h.exists_colour (fun n => (hOK k n).1) (ha k)
    (fun n => (hOK k n).2.1) (fun n => (hOK k n).2.2) (hd k) (hf k)
  let L : (Fin c → ℝ × (Fin 3 → ℝ) × ℝ) ≃L[ℝ]
      (Fin (finrank ℝ (Fin c → ℝ × (Fin 3 → ℝ) × ℝ)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
  have hLe : ∀ k y, L.symm (L fun k => f k y) k = f k y := fun k y =>
    congrFun (L.symm_apply_apply _) k
  refine ⟨_, fun y => L fun k => f k y, fun i y hy => ?_, fun y => ?_⟩
  · choose G hG hfG using fun k => hfs k i y hy
    refine ⟨fun v => L fun k => G k v, ?_, ?_⟩
    · filter_upwards [eventually_all.2 hG] with v hv
      exact L.contDiff.contDiffAt.comp v (contDiffAt_pi.2 hv)
    · filter_upwards [eventually_all.2 hfG] with z hz
      exact congrArg L (funext hz)
  obtain ⟨k, n, hyK⟩ := hK y
  have hyO := (hOK k n).2.2 hyK
  have hyU := ha k n hyO
  let b : (Fin 3 → ℝ) × Q.Vec → ℝ × (Fin 3 → ℝ) × ℝ := fun x =>
    (β k n x, β k n x • x.1, β k n x * n)
  have hb : ContDiff ℝ ∞ b :=
    (hβ k n).prodMk (((hβ k n).smul contDiff_fst).prodMk ((hβ k n).mul contDiff_const))
  have hG : ∀ k', ∃ G : (Fin 3 → ℝ) × Q.Vec → ℝ × (Fin 3 → ℝ) × ℝ,
      (∀ᶠ v in 𝓝 (t (a k n) y, Q.vec (base y)), ContDiffAt ℝ ∞ G v) ∧
        (∀ᶠ z in 𝓝 y, f k' z = G (t (a k n) z, Q.vec (base z))) ∧ (k' = k → G = b) := fun k' => by
    rcases eq_or_ne k' k with rfl | hk
    · exact ⟨b, .of_forall fun v => hb.contDiffAt,
        mem_of_superset ((hOK k' n).1.mem_nhds hyO) (hfO k' n), fun _ => rfl⟩
    · obtain ⟨G, h1, h2⟩ := hfs k' (a k n) y hyU
      exact ⟨G, h1, h2, fun h => absurd h hk⟩
  choose G hG hfG hGb using hG
  have hb0 : 0 < β k n (t (a k n) y, Q.vec (base y)) := by
    have h1 := (hfK k n y hyK).self_of_nhds.1
    rwa [hfO k n y hyO] at h1
  have hc : ContDiff ℝ ∞ fun v => L.symm v k := (contDiff_apply ℝ _ k).comp L.symm.contDiff
  refine ⟨a k n, hyU, fun v => (L.symm v k).1⁻¹ • (L.symm v k).2.1, fun x => L fun k' => G k' x,
    ?_, ?_, ?_⟩
  · have h1 := (hc.continuous.continuousAt (x := L fun k => f k y)).eventually
      (p := fun x => 0 < x.1 ∧ ∀ z, f k z = x → z ∈ O k n) (by
        beta_reduce
        rw [hLe]
        exact hfK k n y hyK)
    filter_upwards [h1] with v hv
    refine ⟨(hc.fst.contDiffAt.inv hv.1.ne').smul hc.snd.fst.contDiffAt, ?_⟩
    rintro z rfl
    have h2 := hv.1
    rw [hLe] at hv h2 ⊢
    have hz := hv.2 z rfl
    rw [hfO k n z hz] at h2 ⊢
    exact ⟨ha k n hz, inv_smul_smul₀ h2.ne' _⟩
  · filter_upwards [eventually_all.2 hG,
      (hβ k n).continuous.continuousAt.eventually (lt_mem_nhds hb0)] with x hx hx'
    refine ⟨L.contDiff.contDiffAt.comp x (contDiffAt_pi.2 hx), ?_⟩
    rw [L.symm_apply_apply, hGb k rfl]
    exact inv_smul_smul₀ (ne_of_gt hx') _
  · filter_upwards [eventually_all.2 hfG] with z hz
    exact congrArg L (funext hz)

/-- **Abstract families embed.**  A family of manifolds with walls that is given by charts, with a
separated and second countable space, embeds over the parameters in some `ℝ^N`, smoothly both ways
in the charts. -/
theorem exists_isManifold [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℝ Q.Vec]
    (h : IsWalledAtlas B base wall U m t) (hB : IsClosed B) :
    ∃ (N : ℕ) (e : Y → Fin N → ℝ), IsEmbedding (fun y => (e y, base y)) ∧
      (∀ i, ∀ y ∈ U i, Q.IsSmoothAlong base (t i) e y ∧ Q.IsSmoothAlong base e (t i) y) ∧
        WalledFamily.IsManifold ⟨N, range fun y => (e y, base y), (fun y => (e y, base y)) '' wall⟩
          B := by
  obtain ⟨N, e, he, hφ⟩ := h.exists_coordinates hB
  have hec : Continuous fun y => (e y, base y) := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨i, hi⟩ := h.exists_mem y
    exact ((he i y hi).continuousAt (h.continuousAt hi).fst (h.continuousAt hi).snd).prodMk
      (h.continuousAt hi).snd
  have hφc : ∀ y (φ : (Fin N → ℝ) → Fin 3 → ℝ), ContDiffAt ℝ ∞ φ (e y) →
      ContinuousAt (fun x : (Fin N → ℝ) × Q.Point => (φ x.1, x.2)) (e y, base y) := fun y φ h1 =>
    (h1.continuousAt.comp (f := Prod.fst) (x := (e y, base y)) continuousAt_fst).prodMk
      continuousAt_snd
  -- points with near images are near
  have hnear : ∀ y (p : Y → Prop), (∀ᶠ z in 𝓝 y, p z) →
      ∀ᶠ x in 𝓝 (e y, base y), ∀ z, (e z, base z) = x → p z := fun y p hp => by
    obtain ⟨i, hi, φ, κ, h1, -, -⟩ := hφ y
    have hφy : φ (e y) = t i y := (h1.self_of_nhds.2 y rfl).2
    have h2 := (hφc y φ h1.self_of_nhds.1).eventually
      (p := fun x => ∀ z ∈ U i, (t i z, base z) = x → p z) (by
        beta_reduce
        rw [hφy]
        exact h.eventually_of_eventually hi hp)
    filter_upwards [h2, continuousAt_fst.eventually h1] with x hx hx'
    rintro z rfl
    obtain ⟨h3, h4⟩ := hx'.2 z rfl
    exact hx z h3 (Prod.ext h4.symm rfl)
  refine ⟨N, e, ⟨isInducing_iff_nhds.2 fun y => le_antisymm (hec.tendsto y).le_comap fun s hs =>
    eventually_comap.2 (hnear y (· ∈ s) hs), fun y z hyz => ?_⟩, fun i y hi => ⟨he i y hi, ?_⟩,
    ⟨?_, image_subset_range _ _⟩⟩
  · obtain ⟨i, hi, φ, κ, h1, -, -⟩ := hφ y
    obtain ⟨h2, h3⟩ := Prod.mk.inj hyz
    obtain ⟨h4, h5⟩ := h1.self_of_nhds.2 z h2.symm
    exact h.injOn i hi h4 (Prod.ext ((h1.self_of_nhds.2 y rfl).2.symm.trans h5) h3)
  · obtain ⟨j, hj, φ, κ, h1, -, -⟩ := hφ y
    refine .trans ⟨fun v => φ v.1, ?_, ?_⟩ (h.isSmoothAlong j i y hj hi)
    · filter_upwards [continuousAt_fst.eventually h1] with v hv
      exact hv.1.comp v contDiffAt_fst
    · filter_upwards [(hec.fst.tendsto y).eventually h1] with z hz
      exact (hz.2 z rfl).2.symm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨i, hi, φ, κ, h1, h2, h3⟩ := hφ y
    have hφy : φ (e y) = t i y := (h1.self_of_nhds.2 y rfl).2
    refine ⟨m i, fun v => φ v.1, κ, h.mem_wallModels i, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [continuousAt_fst.eventually h1] with v hv
      exact hv.1.comp v contDiffAt_fst
    · beta_reduce
      change ∀ᶠ x in 𝓝 (φ (e y), Q.vec (base y)), _
      rw [hφy]
      exact h2.mono fun x hx => hx.1
    · change ∀ᶠ x in 𝓝 (φ (e y), Q.vec (base y)), _
      rw [hφy]
      exact h2.mono fun x hx => hx.2
    · have h4 := (hφc y φ h1.self_of_nhds.1).eventually (p := fun x => x.2 ∈ B → x.1 2 ∈ (m i).1 →
          ∃ z, e z = κ (t i z, Q.vec (base z)) ∧ (t i z, base z) = x) (by
        beta_reduce
        rw [hφy]
        exact h.exists_of_eventually hi h3)
      filter_upwards [h4, hnear y _ h3, continuousAt_fst.eventually h1] with x hx hx' hx1
      refine ⟨?_, fun ⟨h5, h6, h7⟩ => ?_⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨h5, h6⟩ := hx1.2 z rfl
        refine ⟨(h.mem_model h5).1, ?_, ?_⟩
        · exact h6 ▸ (h.mem_model h5).2
        · exact h6 ▸ (hx' z rfl).symm
      · obtain ⟨z, h8, h9⟩ := hx h5 h6
        obtain ⟨h10, h11⟩ := Prod.mk.inj h9
        refine ⟨z, Prod.ext ?_ h11⟩
        exact h8.trans (h7 ▸ h10 ▸ h11 ▸ rfl)
    · filter_upwards [continuousAt_fst.eventually h1] with x hx
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨h5, h6⟩ := hx.2 z rfl
        exact ⟨mem_range_self z, h6 ▸ (h.mem_wall i z h5).1 hz⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        obtain ⟨h5, h6⟩ := hx.2 z rfl
        exact ⟨z, (h.mem_wall i z h5).2 (h6 ▸ hz), rfl⟩

end IsWalledAtlas

end HigherFusion

end
