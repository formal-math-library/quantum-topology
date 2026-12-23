/-
Two close maps to a closed manifold joined to one.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ClosedBordisms
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Interpolation between close maps

Close points of a closed manifold are joined by paths that depend continuously on them.  Hence a map
close to a given one may be changed to the given one over a part of the manifold.

## Main results

* `HandleCalculus.Gompf.exists_shortPath`: the short paths.
* `HandleCalculus.Gompf.exists_interpolate`: the interpolation.
* `HandleCalculus.Gompf.exists_interpolate_homotopy`: the same with the homotopy.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace HandleCalculus.Gompf

/-- Close points of a closed manifold are joined by paths that depend continuously on them. -/
theorem exists_shortPath_of_manifold {n : ℕ} (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [CompactSpace N]
    [T2Space N] : ∃ (D : Set (N × N)) (γ : I × (N × N) → N), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ContinuousOn γ (univ ×ˢ D) ∧ (∀ p ∈ D, γ (0, p) = p.1) ∧ (∀ p ∈ D, γ (1, p) = p.2) ∧
      ∀ t y, γ (t, (y, y)) = y := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨univ, fun p => p.2.1, isOpen_univ, fun y => hN.elim y,
      continuous_snd.fst.continuousOn, fun p => hN.elim p.1, fun p => hN.elim p.1,
      fun _ y => hN.elim y⟩
  obtain ⟨m, ι, W, r, hι, hW, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := n) (M := N)
  have hιc : Continuous ι := hι.continuous
  let s : I × (N × N) → EuclideanSpace ℝ (Fin m) := fun p =>
    (1 - (p.1 : ℝ)) • ι p.2.1 + (p.1 : ℝ) • ι p.2.2
  have hs : Continuous s := by fun_prop
  let D : Set (N × N) := {p | ∀ t : I, s (t, p) ∈ W}
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun p hp => by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p)
      (P := fun q t => s (t, q) ∈ W) fun t _ =>
        (hs.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_mem
          (hW.mem_nhds (hp t))
    filter_upwards [h] with q hq t using hq t (mem_univ t)
  have hdiag : ∀ t y, s (t, (y, y)) = ι y := fun t y => by
    simp only [s]
    rw [← add_smul, sub_add_cancel, one_smul]
  refine ⟨D, r ∘ s, hD, fun y t => by rw [hdiag]; exact hmem y,
    hr.continuousOn.comp hs.continuousOn fun p hp => hp.2 p.1, fun p _ => ?_, fun p _ => ?_,
    fun t y => ?_⟩
  · simp [s, hinv]
  · simp [s, hinv]
  · rw [comp_apply, hdiag, hinv]

/-- Close points of a closed four-manifold are joined by paths that depend continuously on them. -/
theorem exists_shortPath (N : ClosedFour) : ∃ (D : Set (N.carrier × N.carrier))
    (γ : I × (N.carrier × N.carrier) → N.carrier), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ContinuousOn γ (univ ×ˢ D) ∧ (∀ p ∈ D, γ (0, p) = p.1) ∧ (∀ p ∈ D, γ (1, p) = p.2) ∧
      ∀ t y, γ (t, (y, y)) = y := by
  let d := (FurtherTheorems.StableTheory.overEuclideanDiffeomorph N).toHomeomorph
  obtain ⟨D, γ, hD, hd, hγ, h0, h1, hdiag⟩ := exists_shortPath_of_manifold (n := 4)
    (FurtherTheorems.StableTheory.overEuclidean N).carrier
  refine ⟨Prod.map d d ⁻¹' D, fun p => d.symm (γ (p.1, Prod.map d d p.2)),
    hD.preimage (d.continuous.prodMap d.continuous), fun y => hd (d y),
    d.symm.continuous.comp_continuousOn (hγ.comp (Continuous.continuousOn
      (continuous_fst.prodMk ((d.continuous.prodMap d.continuous).comp continuous_snd)))
        fun p hp => ⟨mem_univ _, hp.2⟩),
    fun p hp => (congrArg d.symm (h0 _ hp)).trans (d.symm_apply_apply _),
    fun p hp => (congrArg d.symm (h1 _ hp)).trans (d.symm_apply_apply _),
    fun t y => (congrArg d.symm (hdiag t (d y))).trans (d.symm_apply_apply y)⟩

/-- **Interpolation.**  Let `P` be a compact part of an open set `V` of a closed four-manifold `N`.
Every map `G` close to a map `h` to `N` is homotopic to `h`, and there is a homotopy from `h` to a
map that is `G` over a neighbourhood of `P`.  The homotopy is constant over a neighbourhood of the
complement of `V`. -/
theorem exists_interpolate_homotopy {X : Type*} [TopologicalSpace X] {N : ClosedFour}
    (h : C(X, N.carrier)) {P V : Set N.carrier} (hP : IsCompact P) (hV : IsOpen V) (hPV : P ⊆ V) :
    ∃ O : Set (X × N.carrier), IsOpen O ∧ (∀ x, (x, h x) ∈ O) ∧ ∀ G : C(X, N.carrier),
      (∀ x, (x, G x) ∈ O) → G.Homotopic h ∧ ∃ (H : C(I × X, N.carrier)) (U U' : Set N.carrier),
        (∀ x, H (0, x) = h x) ∧ IsOpen U ∧ P ⊆ U ∧ (∀ x, H (1, x) ∈ U ↔ G x ∈ U) ∧
        (∀ x, G x ∈ U → H (1, x) = G x) ∧ IsOpen U' ∧ Vᶜ ⊆ U' ∧
        (∀ t x, H (t, x) ∈ U' ↔ h x ∈ U') ∧ ∀ t x, h x ∈ U' → H (t, x) = h x := by
  obtain ⟨D, γ, hD, hd, hγ, h0, h1, hdiag⟩ := exists_shortPath N
  -- a function that is `1` near `P` and `0` near the complement of `V`
  obtain ⟨V₁, hV₁, hPV₁, hV₁V⟩ := normal_exists_closure_subset hP.isClosed hV hPV
  obtain ⟨U₁, hU₁, hPU₁, hU₁V⟩ := normal_exists_closure_subset hP.isClosed hV₁ hPV₁
  obtain ⟨U, hU, hPU, hUU⟩ := normal_exists_closure_subset hP.isClosed hU₁ hPU₁
  obtain ⟨W, hW, hVW, hWV⟩ := normal_exists_closure_subset isClosed_closure hV hV₁V
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed hV₁.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.2 hU₁V)
  let c : C(N.carrier, I) := ⟨fun y => ⟨χ y, hχI y⟩, χ.continuous.subtype_mk _⟩
  have hc1 : ∀ y ∈ U₁, c y = 1 := fun y hy => Subtype.ext (hχ1 (subset_closure hy))
  have hc0 : ∀ y ∉ closure V₁, c y = 0 := fun y hy =>
    Subtype.ext (hχ0 fun h => hy (subset_closure h))
  -- the pairs of points that are close enough
  let Q : Set (N.carrier × N.carrier) := {p | p ∈ D ∧ ∀ t : I,
    (γ (t, p) ∈ closure U → p.1 ∈ U₁) ∧ (γ (t, p) ∉ W → p.1 ∉ closure V₁)}
  have hQ : ∀ y, Q ∈ 𝓝 (y, y) := fun y => by
    have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (y, y))
      (P := fun (p : N.carrier × N.carrier) (t : I) =>
        (γ (t, p) ∈ closure U → p.1 ∈ U₁) ∧ (γ (t, p) ∉ W → p.1 ∉ closure V₁)) fun t _ => by
      have h3 : ContinuousAt γ (t, (y, y)) :=
        hγ.continuousAt (prod_mem_nhds Filter.univ_mem (hD.mem_nhds (hd y)))
      have h4 : ContinuousAt (fun z : (N.carrier × N.carrier) × I => γ (z.2, z.1)) ((y, y), t) :=
        ContinuousAt.comp (f := Prod.swap) (g := γ) h3 continuous_swap.continuousAt
      rw [ContinuousAt, hdiag] at h4
      have h5 : ContinuousAt (fun z : (N.carrier × N.carrier) × I => z.1.1) ((y, y), t) := by
        fun_prop
      refine Filter.Eventually.and ?_ ?_
      · by_cases hy : y ∈ closure U
        · filter_upwards [h5.eventually_mem (hU₁.mem_nhds (hUU hy))] with z hz _ using hz
        · have h6 := h4.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds hy)
          filter_upwards [h6] with z hz h7 using absurd h7 hz
      · by_cases hy : y ∈ W
        · filter_upwards [h4.eventually_mem (hW.mem_nhds hy)] with z hz h6
          exact absurd hz h6
        · filter_upwards [h5.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds
            fun h6 => hy (hVW h6))] with z hz _ using hz
    filter_upwards [hD.mem_nhds (hd y), h2] with p hp hpt
    exact ⟨hp, fun t => hpt t (mem_univ t)⟩
  refine ⟨{q | (h q.1, q.2) ∈ interior Q}, isOpen_interior.preimage
    ((h.continuous.comp continuous_fst).prodMk continuous_snd),
    fun x => mem_interior_iff_mem_nhds.2 (hQ (h x)), fun G hG => ?_⟩
  have hGQ : ∀ x, (h x, G x) ∈ Q := fun x => interior_subset (hG x)
  have hcont : ∀ {Y : Type _} [TopologicalSpace Y] {a : Y → I} {b : Y → X}, Continuous a →
      Continuous b → Continuous fun y => γ (a y, (h (b y), G (b y))) := fun ha hb =>
    hγ.comp_continuous (ha.prodMk ((h.continuous.comp hb).prodMk (G.continuous.comp hb)))
      fun y => ⟨mem_univ _, (hGQ _).1⟩
  let H : C(I × X, N.carrier) := ⟨fun p => γ (p.1 * c (h p.2), (h p.2, G p.2)),
    hcont (by fun_prop) continuous_snd⟩
  have hf1 : ∀ x, h x ∈ U₁ → H (1, x) = G x := fun x hx => by
    show γ (1 * c (h x), (h x, G x)) = _
    rw [one_mul, hc1 _ hx, h1 _ (hGQ x).1]
  have hf0 : ∀ t x, h x ∉ closure V₁ → H (t, x) = h x := fun t x hx => by
    show γ (t * c (h x), (h x, G x)) = _
    rw [hc0 _ hx, mul_zero, h0 _ (hGQ x).1]
  have hGU : ∀ x, G x ∈ U → h x ∈ U₁ := fun x hx => ((hGQ x).2 1).1 (by
    rw [h1 _ (hGQ x).1]
    exact subset_closure hx)
  have hfU : ∀ x, H (1, x) ∈ U → h x ∈ U₁ := fun x hx =>
    ((hGQ x).2 (1 * c (h x))).1 (subset_closure hx)
  have hhW : ∀ x, h x ∈ (closure W)ᶜ → h x ∉ closure V₁ := fun x hx h2 =>
    hx (subset_closure (hVW h2))
  have hfW : ∀ t x, H (t, x) ∈ (closure W)ᶜ → h x ∉ closure V₁ := fun t x hx =>
    ((hGQ x).2 (t * c (h x))).2 fun h2 => hx (subset_closure h2)
  refine ⟨⟨⟨⟨fun p => γ (unitInterval.symm p.1, (h p.2, G p.2)), hcont (by fun_prop) (by fun_prop)⟩,
    fun x => ?_, fun x => ?_⟩⟩, H, U, (closure W)ᶜ, fun x => ?_, hU, hPU,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x hx => hf1 x (hGU x hx),
    isClosed_closure.isOpen_compl, compl_subset_compl.2 hWV,
    fun t x => ⟨fun hx => ?_, fun hx => ?_⟩, fun t x hx => hf0 t x (hhW x hx)⟩
  · simp [h1 _ (hGQ x).1]
  · simp [h0 _ (hGQ x).1]
  · simp [H, h0 _ (hGQ x).1]
  · rwa [← hf1 x (hfU x hx)]
  · rwa [hf1 x (hGU x hx)]
  · rwa [← hf0 t x (hfW t x hx)]
  · rwa [hf0 t x (hhW x hx)]

/-- **Interpolation.**  Let `P` be a compact part of an open set `V` of a closed four-manifold `N`.
Every map `G` close to a map `h` to `N` is homotopic to `h`, and a map `f` homotopic to both is `G`
over a neighbourhood of `P` and `h` over a neighbourhood of the complement of `V`. -/
theorem exists_interpolate {X : Type*} [TopologicalSpace X] {N : ClosedFour} (h : C(X, N.carrier))
    {P V : Set N.carrier} (hP : IsCompact P) (hV : IsOpen V) (hPV : P ⊆ V) :
    ∃ O : Set (X × N.carrier), IsOpen O ∧ (∀ x, (x, h x) ∈ O) ∧ ∀ G : C(X, N.carrier),
      (∀ x, (x, G x) ∈ O) → G.Homotopic h ∧ ∃ (f : C(X, N.carrier)) (U U' : Set N.carrier),
        f.Homotopic h ∧ IsOpen U ∧ P ⊆ U ∧ (∀ x, f x ∈ U ↔ G x ∈ U) ∧ (∀ x, G x ∈ U → f x = G x) ∧
        IsOpen U' ∧ Vᶜ ⊆ U' ∧ (∀ x, f x ∈ U' ↔ h x ∈ U') ∧ ∀ x, h x ∈ U' → f x = h x := by
  obtain ⟨O, hO, hhO, H⟩ := exists_interpolate_homotopy h hP hV hPV
  refine ⟨O, hO, hhO, fun G hG => ?_⟩
  obtain ⟨hGh, H, U, U', h0, hU, hPU, hUf, hUG, hU', hVU, hUh, hUf'⟩ := H G hG
  exact ⟨hGh, H.curry 1, U, U', .symm ⟨⟨H, h0, fun _ => rfl⟩⟩, hU, hPU, hUf, hUG, hU', hVU, hUh 1,
    hUf' 1⟩

end HandleCalculus.Gompf
