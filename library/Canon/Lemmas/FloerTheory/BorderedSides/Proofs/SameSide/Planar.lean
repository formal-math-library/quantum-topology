/-
A full system of circles kills off a point what it kills in the closed surface.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Proofs.BetaSystems
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Canon.Lemmas.Knot.AlexanderOne.Proofs.PlanarCut
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Canon.Lemmas.Surface.CircleBands
import Canon.Lemmas.Surface.PlanarSubset
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Full systems off a point

A closed surface of genus `g` without bands about `g` circles that do not cut it is a sphere
without discs.  So a local cocycle of the surface without a point that has potentials on the
circles has one about the point, and after a change by it extends over the point: the circles
kill off the point whatever they kill in the surface.

## Main results

* `FloerTheory.BorderedSides.exists_potential_compl_singleton`: potentials of a punctured sphere.
* `FloerTheory.BorderedSides.isKilledBy_compl_singleton`: the circles off a point.
* `FloerTheory.BorderedSides.isKilledBy_punctured`: the case of the β-circles of a diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves

noncomputable section

namespace FloerTheory.BorderedSides

/-- The open bands of half-width one in a family of annuli. -/
private def Surface.bands {Y : Type*} {n : ℕ} (A : Fin n → Circle × ℝ → Y) : Set Y :=
  ⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1)

/-- A map that is a cocycle about every point but `p` of the standard sphere has a potential off
`p`. -/
theorem exists_potential_compl_singleton {G : Type*} [Group G]
    {ψ : Surface.standard 0 → Surface.standard 0 → G} (p : Surface.standard 0)
    (hs : ∀ a, ψ a a = 1)
    (ht : ∀ a, a ≠ p → ∀ᶠ b in 𝓝 a, ∀ᶠ c in 𝓝 b, ψ a c = ψ a b * ψ b c) :
    ∃ u : Surface.standard 0 → G, ∀ a, a ≠ p → ∀ᶠ b in 𝓝 a, u a = ψ a b * u b := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set σ : Surface.standard 0 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr Surface.standard_zero_eq_sphere
  set st := stereographic' 2 (σ p) with hst
  set g : EuclideanSpace ℝ (Fin 2) → Surface.standard 0 := fun v => σ.symm (st.symm v)
  have hgc : Continuous g := σ.symm.continuous.comp (continuousOn_univ.1
    ((stereographic'_target (n := 2) (σ p)) ▸ st.continuousOn_symm))
  have hgp : ∀ v, g v ≠ p := fun v e => by
    have h := st.map_target (x := v) (by simp [hst])
    rw [hst, stereographic'_source] at h
    exact h (σ.symm_apply_eq.1 e)
  have hΨ : IsLocalCocycle fun v w => ψ (g v) (g w) :=
    ⟨fun v => hs _, fun v => ((hgc.tendsto v).eventually (ht _ (hgp v))).mono fun w hw =>
      (hgc.tendsto w).eventually hw⟩
  obtain ⟨ν, hν⟩ := exists_follows_starConvex hΨ (S := univ) (c := 0) (starConvex_univ 0)
    (f := Subtype.val) continuous_subtype_val
  refine ⟨fun a => ν ⟨st (σ a), trivial⟩, fun a ha => ?_⟩
  have hsrc : ∀ b, b ≠ p → σ b ∈ st.source := fun b hb => by
    rw [hst, stereographic'_source]
    exact fun e => hb (σ.injective e)
  have hinv : ∀ b, b ≠ p → g (st (σ b)) = b := fun b hb => by
    show σ.symm (st.symm (st (σ b))) = b
    rw [st.left_inv (hsrc b hb), σ.symm_apply_apply]
  have hc : Tendsto (fun b => (⟨st (σ b), trivial⟩ : (univ : Set (EuclideanSpace ℝ (Fin 2)))))
      (𝓝 a) (𝓝 ⟨st (σ a), trivial⟩) :=
    tendsto_subtype_rng.2 ((st.continuousAt (hsrc a ha)).tendsto.comp (σ.continuous.tendsto a))
  filter_upwards [hc.eventually (hν ⟨st (σ a), trivial⟩), eventually_ne_nhds ha] with b hb hbp
  simpa only [hinv a ha, hinv b hbp, smul_eq_mul] using hb

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **A full system kills off a point what it kills in the surface.** -/
theorem isKilledBy_compl_singleton {g : ℕ} (hX : Nonempty (X ≃ₜ Surface.standard g))
    {γ : Fin g → Circle → X} (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hc : IsConnected (⋃ i, range (γ i))ᶜ) {q : X} (hq : q ∉ ⋃ i, range (γ i)) {S : Set X}
    (hS : Sutured.Slides.IsKilledBy (fun i => range (γ i)) S) :
    Sutured.Slides.IsKilledBy (fun i => (Subtype.val ⁻¹' range (γ i) : Set ({q}ᶜ : Set X)))
      (Subtype.val ⁻¹' S) := by
  classical
  intro G _ φ hφ hA
  obtain ⟨h⟩ := hX
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : CompactSpace X := h.symm.compactSpace
  -- a gauge trivial near the circles
  have hγc : ∀ i, IsCompact (range (γ i)) := fun i => isCompact_range (he i).isEmbedding.continuous
  have hsub : ∀ i, Subtype.val '' (Subtype.val ⁻¹' range (γ i) : Set ({q}ᶜ : Set X)) =
      range (γ i) := fun i => by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
    exact fun x hx e => hq (mem_iUnion.2 ⟨i, mem_singleton_iff.1 e ▸ hx⟩)
  have hK : IsCompact (⋃ i, (Subtype.val ⁻¹' range (γ i) : Set ({q}ᶜ : Set X))) :=
    isCompact_iUnion fun i => Subtype.isCompact_iff.2 ((hsub i).symm ▸ hγc i)
  obtain ⟨φ', hφ', hback, N, hNo, hKN, hN1⟩ := (Killed.iUnion
    (fun i => (hγc i).isClosed.preimage continuous_subtype_val)
    (fun i j hij => (hd hij).preimage _) hA).exists_gauge hφ hK
  have hopen : IsOpen ({q}ᶜ : Set X) := isOpen_compl_singleton
  have hmap : ∀ w : ({q}ᶜ : Set X), map Subtype.val (𝓝 w) = 𝓝 (w : X) := fun w =>
    hopen.isOpenEmbedding_subtypeVal.map_nhds_eq w
  set N' : Set X := Subtype.val '' N
  have hN'o : IsOpen N' := hopen.isOpenMap_subtype_val N hNo
  set θ : X → X → G := fun x y =>
    if h : x ≠ q ∧ y ≠ q then φ' ⟨x, h.1⟩ ⟨y, h.2⟩ else 1 with hθ
  have hθself : ∀ x, θ x x = 1 := fun x => by
    by_cases hx : x ≠ q ∧ x ≠ q <;> simp [hθ, hx, hφ'.self]
  have hθval : ∀ v w : ({q}ᶜ : Set X), θ v w = φ' v w := fun v w =>
    dif_pos (⟨v.2, w.2⟩ : (v : X) ≠ q ∧ (w : X) ≠ q)
  have hθtrans : ∀ x, x ≠ q → ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, θ x z = θ x y * θ y z := by
    intro x hx
    rw [← hmap ⟨x, hx⟩, eventually_map]
    refine (hφ'.trans _).mono fun y hy => ?_
    rw [← hmap y, eventually_map]
    exact hy.mono fun z hz => by
      simpa only [← hθval ⟨x, hx⟩, ← hθval y] using hz
  have hθN : ∀ x ∈ N', ∀ᶠ y in 𝓝 x, θ x y = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hmap w, eventually_map]
    exact (hN1 w hw).mono fun y hy => (hθval w y).trans hy
  -- bands about the circles where the gauge is trivial
  obtain ⟨B, hB, hBd, hB0⟩ := Surface.exists_bands he hd
  have htube : ∀ i, ∃ δ > 0, ∀ z t, |t| ≤ δ → B i (z, t) ∈ N' := by
    intro i
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℝ))) (hN'o.preimage (hB i).continuous) (by
        rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩
        obtain ⟨w, hw, hwv⟩ := (hsub i).symm.subset (mem_range_self z)
        exact ⟨w, hKN (mem_iUnion.2 ⟨i, hw⟩), hwv.trans (hB0 i z).symm⟩)
    obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨r / 2, half_pos hr, fun z t ht => huv ⟨hu (mem_univ z), hrv ?_⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  choose δ hδ hδN using htube
  let A : Fin g → Circle × ℝ → X := fun i w => B i (w.1, δ i * w.2)
  have hA' : ∀ i, Topology.IsOpenEmbedding (A i) := fun i => (hB i).comp
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft₀ _ (hδ i).ne')).isOpenEmbedding
  have hAr : ∀ i, range (A i) ⊆ range (B i) := fun i => range_comp_subset_range _ _
  have hA0 : ∀ i, A i '' (univ ×ˢ {(0 : ℝ)}) = range (γ i) := fun i => by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨z, by simp [A, hB0]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, by simp [A, hB0]⟩
  set Bc : Set X := ⋃ i, A i '' (univ ×ˢ Icc (-1 : ℝ) 1) with hBcdef
  have hBcN : Bc ⊆ N' := iUnion_subset fun i => by
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    refine hδN i z _ ?_
    rw [abs_mul, abs_of_pos (hδ i)]
    exact mul_le_of_le_one_right (hδ i).le (abs_le.2 ⟨ht.1, ht.2⟩)
  have hBcc : IsClosed Bc := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (hA' i).continuous).isClosed
  set Q : Set X := (Surface.bands A)ᶜ with hQdef
  have hBcQ : Bcᶜ ⊆ interior Q := interior_maximal
    (compl_subset_compl.2 (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
      Ioo_subset_Icc_self))) hBcc.isOpen_compl
  have hqi : q ∈ interior Q := hBcQ fun hm => by
    obtain ⟨w, -, hw⟩ := hBcN hm
    exact w.2 hw
  -- the surface without the bands is a sphere without discs
  have hcut : Surface.IsOfType Q 0 (2 * g) 0 := by
    have h0 : ∀ K : Set ℝ, (⋃ i, (fun w => h (A i w)) '' (univ ×ˢ K)) =
        h '' ⋃ i, A i '' (univ ×ˢ K) := fun K => by
      rw [image_iUnion]
      exact iUnion_congr fun i => (image_image h (A i) _).symm
    have hT := Surface.isOfType_compl_bands_standard (A := fun i w => h (A i w))
      (fun i => h.isOpenEmbedding.comp (hA' i))
      (fun i j hij => disjoint_left.2 fun x ⟨v, hv⟩ ⟨w, hw⟩ => disjoint_left.1 (hBd hij)
        (hAr i ⟨v, rfl⟩) (hAr j ⟨w, h.injective (hw.trans hv.symm)⟩)) (by
        rw [h0, ← h.image_compl, show (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)})) = ⋃ i, range (γ i) from
          iUnion_congr hA0]
        exact hc.image h h.continuous.continuousOn)
    refine hT.of_homeomorph ((h.subtype fun x => ?_).symm)
    show x ∈ (Surface.bands A)ᶜ ↔ h x ∈ (Surface.bands fun i w => h (A i w))ᶜ
    simp only [mem_compl_iff, Surface.bands, h0, h.injective.mem_set_image]
  obtain ⟨D, P, hD, -, -, hP, ⟨e₀⟩⟩ := hcut
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  set R : Set (Surface.standard 0) := ((⋃ j, D j '' ball 0 1) ∪
    ((∅ : Finset (Surface.standard 0)) : Set (Surface.standard 0)))ᶜ
  have hRc : IsClosed R := by
    refine IsOpen.isClosed_compl (IsOpen.union (isOpen_iUnion fun j =>
      (hD j).isOpenMap _ isOpen_ball) ?_)
    simp
  set p : Surface.standard 0 := (e₀ ⟨q, interior_subset hqi⟩).1
  -- points and cocycle read on the sphere
  set ρ : Surface.standard 0 → X := fun a => if ha : a ∈ R then (e₀.symm ⟨a, ha⟩ : Q) else q
  have hρval : ∀ a (ha : a ∈ R), ρ a = (e₀.symm ⟨a, ha⟩ : Q) := fun a ha => dif_pos ha
  have hρc : ContinuousOn ρ R := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e₀.symm.continuous using 1
    exact funext fun a => hρval a a.2
  have hρq : ∀ a ∈ R, a ≠ p → ρ a ≠ q := fun a ha hap heq => hap <| by
    have h1 : e₀.symm ⟨a, ha⟩ = ⟨q, interior_subset hqi⟩ :=
      Subtype.ext ((hρval a ha).symm.trans heq)
    exact congrArg Subtype.val (e₀.symm_apply_eq.1 h1)
  have hinner : ∀ a ∈ R, ρ a ∉ Bc → R ∈ 𝓝 a := by
    intro a ha hout
    have hi := hBcQ hout
    have h1 : Surface.IsPlanarAt (ρ a) := (Surface.isPlanarAt_homeomorph_iff h).1
      (Surface.StandardModel.exists_chart g _)
    have h2 := Surface.IsPlanarAt.of_mem_interior hi h1
    have h3 : (⟨ρ a, interior_subset hi⟩ : Q) = e₀.symm ⟨a, ha⟩ := Subtype.ext (hρval a ha)
    rw [h3, ← Surface.isPlanarAt_homeomorph_iff e₀, e₀.apply_symm_apply] at h2
    exact Surface.IsPlanarAt.mem_nhds_of_subtype ha (Surface.StandardModel.exists_chart 0 _) h2
  set ψ : Surface.standard 0 → Surface.standard 0 → G := fun a b =>
    if a ∈ R ∧ b ∈ R then θ (ρ a) (ρ b) else 1 with hψ
  have hψtrans : ∀ a, a ≠ p → ∀ᶠ b in 𝓝 a, ∀ᶠ c in 𝓝 b, ψ a c = ψ a b * ψ b c := by
    intro a hap
    by_cases ha : a ∈ R
    swap
    · filter_upwards [hRc.isOpen_compl.mem_nhds ha] with b hb
      exact Eventually.of_forall fun c => by
        simp [hψ, ha, show b ∉ R from hb]
    by_cases hin : ρ a ∈ N'
    · have hW : ∀ᶠ b in 𝓝 a, b ∈ R → θ (ρ a) (ρ b) = 1 ∧ ρ b ∈ N' :=
        eventually_nhdsWithin_iff.1 ((hρc a ha).eventually
          ((hθN _ hin).and (hN'o.eventually_mem hin)))
      have hψ1 : ∀ c, (c ∈ R → θ (ρ a) (ρ c) = 1 ∧ ρ c ∈ N') → ψ a c = 1 := fun c hc => by
        by_cases hcR : c ∈ R
        · simp [hψ, ha, hcR, (hc hcR).1]
        · simp [hψ, hcR]
      filter_upwards [hW.eventually_nhds] with b hb
      have hbc : ∀ᶠ c in 𝓝 b, ψ b c = 1 := by
        by_cases hbR : b ∈ R
        · filter_upwards [eventually_nhdsWithin_iff.1 ((hρc b hbR).eventually
            (hθN _ (hb.self_of_nhds hbR).2))] with c hc
          by_cases hcR : c ∈ R
          · simp [hψ, hbR, hcR, hc hcR]
          · simp [hψ, hcR]
        · exact Eventually.of_forall fun c => by simp [hψ, hbR]
      filter_upwards [hb, hbc] with c hc hbc'
      rw [hψ1 c hc, hψ1 b hb.self_of_nhds, hbc', mul_one]
    · have hR := hinner a ha fun hm => hin (hBcN hm)
      have hat : ContinuousAt ρ a := (hρc a ha).continuousAt hR
      filter_upwards [eventually_eventually_nhds.2 (show ∀ᶠ c in 𝓝 a, c ∈ R from hR),
        hat.tendsto.eventually (hθtrans _ (hρq a ha hap))] with b hb hb'
      have hbat : ContinuousAt ρ b := (hρc b hb.self_of_nhds).continuousAt hb
      filter_upwards [hb, hbat.tendsto.eventually hb'] with c hc hc'
      simp [hψ, ha, hc, hb.self_of_nhds, hc']
  obtain ⟨u, hu⟩ := exists_potential_compl_singleton p (fun a => by
    by_cases ha : a ∈ R <;> simp [hψ, ha, hθself]) hψtrans
  -- the potential about the point
  set η : X → Surface.standard 0 := fun x => if hx : x ∈ Q then (e₀ ⟨x, hx⟩).1 else p
  have hηval : ∀ x (hx : x ∈ Q), η x = (e₀ ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have hηc : ContinuousOn η Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e₀.continuous using 1
    exact funext fun x => hηval x x.2
  have hρη : ∀ x (hx : x ∈ Q), η x ∈ R ∧ ρ (η x) = x := fun x hx => by
    rw [hηval x hx]
    exact ⟨(e₀ ⟨x, hx⟩).2, by
      rw [hρval _ (e₀ ⟨x, hx⟩).2, Subtype.coe_eta, e₀.symm_apply_apply]⟩
  have hQ : ∀ x ∈ interior Q, x ≠ q → ∀ᶠ y in 𝓝 x, u (η x) = θ x y * u (η y) := by
    intro x hx hxq
    have hηp : η x ≠ p := fun hηp => hxq <| by
      rw [← (hρη x (interior_subset hx)).2, hηp,
        ← (show η q = p from hηval q (interior_subset hqi)), (hρη q (interior_subset hqi)).2]
    have hat : ContinuousAt η x :=
      (hηc x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.1 hx)
    filter_upwards [hat.tendsto.eventually (hu _ hηp),
      isOpen_interior.eventually_mem hx] with y hy hyi
    obtain ⟨hxR, hxe⟩ := hρη x (interior_subset hx)
    obtain ⟨hyR, hye⟩ := hρη y (interior_subset hyi)
    simpa [hψ, hxR, hyR, hxe, hye] using hy
  set w : X → G := fun x => if x ∈ interior Q then u (η x) else 1 with hw
  set χ : X → X → G := fun x y => if x = q ∨ y = q then 1 else (w x)⁻¹ * θ x y * w y with hχ
  have hχ' : IsLocalCocycle χ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = q <;> simp [hχ, hx, hθself]
    by_cases hx : x = q
    · filter_upwards [(isOpen_interior.eventually_mem (hx ▸ hqi : x ∈ interior Q))] with y hy
      by_cases hyq : y = q
      · exact Eventually.of_forall fun z => by simp [hχ, hx, hyq]
      filter_upwards [hQ y hy hyq, isOpen_interior.eventually_mem hy] with z hz hzi
      have h1 : χ y z = 1 := by
        by_cases hzq : z = q
        · simp [hχ, hzq]
        · simp only [hχ, hw, hyq, hzq, or_self, if_false, if_pos hy, if_pos hzi]
          rw [hz]
          group
      rw [h1]
      simp [hχ, hx]
    · filter_upwards [eventually_ne_nhds hx, hθtrans x hx] with y hy hyz
      filter_upwards [eventually_ne_nhds hy, hyz] with z hz hz'
      simp only [hχ, hx, hy, hz, or_self, if_false, hz']
      group
  have hkill : ∀ i, Killed χ (range (γ i)) := fun i => by
    have hoff : ∀ x ∈ range (γ i), w x = 1 := fun x hx => if_neg fun hxi =>
      (show x ∈ (Surface.bands A)ᶜ from interior_subset hxi) <| mem_iUnion.2 ⟨i, by
        rw [← hA0 i] at hx
        exact image_mono (prod_mono Subset.rfl (singleton_subset_iff.2 (by norm_num))) hx⟩
    refine ⟨fun _ => 1, fun x hx => ?_⟩
    have hxN : x ∈ N' := by
      obtain ⟨v, hv, rfl⟩ := (hsub i).symm.subset hx
      exact ⟨v, hKN (mem_iUnion.2 ⟨i, hv⟩), rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hθN x hxN), self_mem_nhdsWithin] with y hy hyγ
    have hne : ∀ z ∈ range (γ i), z ≠ q := fun z hz e => hq (mem_iUnion.2 ⟨i, e ▸ hz⟩)
    simp [hχ, hne x hx, hne y hyγ, hoff x hx, hoff y hyγ, show θ x y = 1 from hy]
  obtain ⟨ν, hν⟩ := hS G χ hχ' hkill
  refine hback _ ⟨fun v => w v * ν v, fun v hv => ?_⟩
  have ht : Tendsto Subtype.val (𝓝[Subtype.val ⁻¹' S] v) (𝓝[S] (v : X)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto v).mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  filter_upwards [ht.eventually (hν v hv)] with y hy
  have hvq : (v : X) ≠ q := v.2
  have hyq : (y : X) ≠ q := y.2
  rw [← hθval]
  simp only [hχ, hvq, hyq, or_self, if_false] at hy
  show w v * ν v = _
  rw [hy]
  group

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **The β-circles kill off a point what they kill in the closed surface**, after an
identification with another surface. -/
theorem isKilledBy_punctured (m : SurfaceMatch H H') {S : Set H'.Surface}
    (hS : Sutured.Slides.IsKilledBy (fun j => m.map '' range (H.beta j)) S) :
    Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' (m.map '' range (H.beta j)) : Set (punctured H')))
      (Subtype.val ⁻¹' S) := by
  obtain ⟨e₁⟩ := H.genus_spec
  obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (k + H.alphaCount)
  have hr : ∀ j, range (m.map ∘ H.beta j) = m.map '' range (H.beta j) := fun j => range_comp _ _
  have hp : H'.puncture ∉ ⋃ j, m.map '' range (H.beta j) := by
    simp only [mem_iUnion, not_exists]
    rintro j ⟨x, hx, hxp⟩
    rw [← m.map_puncture] at hxp
    exact disjoint_left.1 (H.circle_spec.1 j).2 hx ((m.map.injective hxp) ▸ H.endChart_spec.1)
  have hc : IsConnected (⋃ j, range (m.map ∘ H.beta j))ᶜ := by
    have hcon : IsConnected (⋃ j, range (H.beta j))ᶜ := by
      refine ⟨H.connected.2.nonempty.mono (compl_subset_compl.2 subset_union_right), ?_⟩
      refine H.connected.2.isPreconnected.subset_closure
        (compl_subset_compl.2 subset_union_right) fun x hx => ?_
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      have hK : IsClosed (⋃ j, range (H.beta j)) := isClosed_iUnion_of_finite fun j =>
        (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
      obtain ⟨y, hy, hyp⟩ := mem_closure_iff_nhds.1
        (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton H.puncture) x) _
        (inter_mem ht (hK.isOpen_compl.mem_nhds hx))
      exact ⟨y, hy.1, fun h => h.elim hyp hy.2⟩
    simp only [hr]
    rw [← image_iUnion, show (m.map '' ⋃ j, range (H.beta j))ᶜ =
      m.map '' (⋃ j, range (H.beta j))ᶜ from (m.map.toHomeomorph.image_compl _).symm]
    exact hcon.image _ m.map.continuous.continuousOn
  have h := isKilledBy_compl_singleton (X := H'.Surface)
    ⟨m.map.toHomeomorph.symm.trans (e₁.trans e₂)⟩ (γ := fun j => m.map ∘ H.beta j)
    (fun j => (H.circle_spec.1 j).1.diffeomorph_comp m.map)
    (fun i j hij => by
      show Disjoint (range (m.map ∘ H.beta i)) (range (m.map ∘ H.beta j))
      rw [hr, hr]
      exact disjoint_image_of_injective m.map.injective (H.circle_spec.2.2.1 hij))
    hc (q := H'.puncture) (by simpa only [hr] using hp) (S := S) (by simpa only [hr] using hS)
  simp only [hr] at h
  exact h

/-- The β-circles of a diagram kill off the puncture what they kill in the closed surface. -/
theorem isKilledBy_punctured_self {S : Set H.Surface}
    (hS : Sutured.Slides.IsKilledBy (fun j => range (H.beta j)) S) :
    Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' range (H.beta j) : Set (punctured H))) (Subtype.val ⁻¹' S) := by
  have hid : ∀ j, (SurfaceMatch.refl H).map '' range (H.beta j) = range (H.beta j) :=
    fun j => image_id _
  have h := isKilledBy_punctured (SurfaceMatch.refl H) (S := S)
    (by simpa only [hid] using hS)
  simpa only [hid] using h

end FloerTheory.BorderedSides

end
