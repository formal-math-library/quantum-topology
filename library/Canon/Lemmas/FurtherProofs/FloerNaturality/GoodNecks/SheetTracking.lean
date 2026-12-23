/-
A singled out sheet of a finite-valued map of the plane is a continuous map.
-/
import Canon.Lemmas.FurtherProofs.LightFloer.DecompositionSpace.Cellular
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sheets of finite-valued maps

A finite-valued map with closed graph is given on an open set of the plane, and a condition singles
out at most one of its values at each point off a finite set, on all or nothing of every local
branch.  Followed by a map that is constant off the region where the condition may hold, the singled
out values are a continuous map, which has a limit at each of the finitely many exceptional points.

## Main results

* `FurtherProofs.FloerNaturality.exists_continuousOn_sheet`
-/

open Set Filter Topology Metric

namespace FurtherProofs.FloerNaturality

/-- A map of the plane that is continuous near a point, off this point, and comes near a finite set
has a limit there. -/
theorem exists_tendsto_nhdsNE_of_finite {T : Type*} [TopologicalSpace T] [T2Space T] {g : ℂ → T}
    {z : ℂ} (hg : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt g z') {F : Set T} (hF : F.Finite)
    (hgF : ∀ N : Set T, IsOpen N → F ⊆ N → ∀ᶠ z' in 𝓝[≠] z, g z' ∈ N) :
    ∃ t, Tendsto g (𝓝[≠] z) (𝓝 t) := by
  obtain ⟨O, hO, hdisj⟩ := hF.t2_separation
  have hcov : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ ⋃ t ∈ F, O t :=
    hgF _ (isOpen_biUnion fun t _ => (hO t).2) fun t ht => mem_biUnion ht (hO t).1
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (hg.and hcov)
  rw [← sdiff_eq] at hball
  have hconn : IsPreconnected (g '' (ball z r \ {z})) :=
    (DecompositionSpace.isPreconnected_ball_diff' (by simp) z r).image g fun z' hz' =>
      (hball hz').1.continuousWithinAt
  have hmem : ball z r \ {z} ∈ 𝓝[≠] z := sdiff_mem_nhdsWithin_compl (ball_mem_nhds z hr) {z}
  obtain ⟨w, hw⟩ := Filter.nonempty_of_mem hmem
  obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 (hball hw).2
  set V : Set T := ⋃ u ∈ F \ {t}, O u
  have hV : IsOpen V := isOpen_biUnion fun u _ => (hO u).2
  have htV : Disjoint (O t) V := disjoint_iUnion₂_right.2 fun u hu =>
    hdisj ht hu.1 fun h => hu.2 h.symm
  have hsub : g '' (ball z r \ {z}) ⊆ O t :=
    hconn.subset_left_of_subset_union (hO t).2 hV htV (by
      rintro _ ⟨z', hz', rfl⟩
      obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 (hball hz').2
      by_cases h : u = t
      · exact Or.inl (h ▸ hzu)
      · exact Or.inr (mem_biUnion ⟨hu, h⟩ hzu)) ⟨g w, mem_image_of_mem g hw, hwt⟩
  refine ⟨t, (nhds_basis_opens t).tendsto_right_iff.2 fun N hN => ?_⟩
  filter_upwards [hmem, hgF (N ∪ V) (hN.2.union hV) fun u hu => by
    by_cases h : u = t
    · exact Or.inl (h ▸ hN.1)
    · exact Or.inr (mem_biUnion ⟨hu, h⟩ (hO u).1)] with z' hz' hN'
  exact hN'.resolve_right fun h => htV.le_bot ⟨hsub (mem_image_of_mem g hz'), h⟩

/-- **A singled out sheet of a finite-valued map is a continuous map.**  Let `P` be a finite-valued
map from an open set of the plane to a compact space with closed graph, and let `R` single out at
most one value at each point off a finite set `E`, in an open set `U`, in such a way that near every
value in `U` the map has one continuous branch and `R` holds on all or nothing of it.  After a map
`κ` that is constant off `U`, the singled out values, completed by this constant, form a continuous
map, also at the points of `E`. -/
theorem exists_continuousOn_sheet {S T : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [T2Space T] {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hE : E.Finite)
    {P : ℂ → Set S} (hPfin : ∀ z ∈ Ω, (P z).Finite)
    (hPcl : ∀ z ∈ Ω, ∀ x ∉ P z, ∃ M ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, Disjoint M (P z'))
    {U : Set S} {κ : S → T} (hκ : Continuous κ) {t₀ : T} (hκU : ∀ x ∉ U, κ x = t₀)
    {R : ℂ → S → Prop} (hR : ∀ z ∈ Ω, ∀ x, R z x → x ∈ P z ∧ x ∈ U)
    (huniq : ∀ z ∈ Ω \ E, ∀ x x', R z x → R z x' → x = x')
    (hloc : ∀ z ∈ Ω \ E, ∀ x ∈ P z, x ∈ U → ∃ b : ℂ → S, ContinuousAt b z ∧ b z = x ∧
      ∃ M ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, b z' ∈ P z' ∧ (∀ x' ∈ M, x' ∈ P z' → x' = b z') ∧
        (R z' (b z') ↔ R z x)) :
    ∃ f : ℂ → T, ContinuousOn f Ω ∧ ∀ z ∈ Ω \ E,
      (∀ x, R z x → f z = κ x) ∧ ((∀ x, ¬ R z x) → f z = t₀) := by
  classical
  have hΩE : IsOpen (Ω \ E) := hΩ.sdiff hE.isClosed
  -- by compactness the singled out values near a point go where all their limits go
  have hcompact : ∀ z, ∀ O : Set T, IsOpen O →
      (∀ x, κ x ∉ O → ∃ M ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, ∀ x' ∈ M, ¬ R z' x') →
      ∀ᶠ z' in 𝓝 z, ∀ x', R z' x' → κ x' ∈ O := fun z O hO h => by
    have hK : IsCompact (κ ⁻¹' Oᶜ) := (hO.isClosed_compl.preimage hκ).isCompact
    have := hK.induction_on (p := fun s => ∀ᶠ z' in 𝓝 z, ∀ x' ∈ s, ¬ R z' x') (by simp)
      (fun s t hst ht => ht.mono fun z' hz' x' hx' => hz' x' (hst hx'))
      (fun s t hs ht => (hs.and ht).mono fun z' hz' x' hx' => hx'.elim (hz'.1 x') (hz'.2 x'))
      fun x hx => let ⟨M, hM, hev⟩ := h x hx; ⟨M, mem_nhdsWithin_of_mem_nhds hM, hev⟩
    exact this.mono fun z' hz' x' hx' => by_contra fun hO' => hz' x' hO' hx'
  have hoff : ∀ z ∈ Ω, ∀ x ∉ P z, ∃ M ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, ∀ x' ∈ M, ¬ R z' x' :=
    fun z hz x hx => by
      obtain ⟨M, hM, hev⟩ := hPcl z hz x hx
      refine ⟨M, hM, ?_⟩
      filter_upwards [hev, hΩ.mem_nhds hz] with z' hz' hzΩ x' hx' hRx
      exact hz'.le_bot ⟨hx', (hR z' hzΩ x' hRx).1⟩
  set g : ℂ → T := fun z => if h : ∃ x, R z x then κ h.choose else t₀ with hg
  have hgR : ∀ z ∈ Ω \ E, ∀ x, R z x → g z = κ x := fun z hz x hx => by
    have h : ∃ x, R z x := ⟨x, hx⟩
    rw [hg]
    simp only [dif_pos h, huniq z hz _ x h.choose_spec hx]
  have hgO : ∀ z, ∀ O : Set T, t₀ ∈ O → (∀ x, R z x → κ x ∈ O) → g z ∈ O := fun z O ht h => by
    by_cases hx : ∃ x, R z x
    · simpa only [hg, dif_pos hx] using h _ hx.choose_spec
    · simpa only [hg, dif_neg hx] using ht
  have hgc : ∀ z ∈ Ω \ E, ContinuousAt g z := fun z hz => by
    by_cases hx : ∃ x, R z x
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨b, hb, rfl, M, -, hev⟩ := hloc z hz x (hR z hz.1 x hx).1 (hR z hz.1 x hx).2
      refine (hκ.continuousAt.comp hb).congr ?_
      filter_upwards [hev, hΩE.mem_nhds hz] with z' hz' hzΩ
      exact (hgR z' hzΩ _ (hz'.2.2.2 hx)).symm
    · have hgz : g z = t₀ := by simp only [hg, dif_neg hx]
      refine (nhds_basis_opens (g z)).tendsto_right_iff.2 fun O hO => ?_
      rw [hgz] at hO
      refine (hcompact z O hO.2 fun x hxO => ?_).mono fun z' hz' => hgO z' O hO.1 hz'
      by_cases hxP : x ∈ P z
      · obtain ⟨b, -, -, M, hM, hev⟩ := hloc z hz x hxP
          (by_contra fun hxU => hxO (hκU x hxU ▸ hO.1))
        refine ⟨M, hM, ?_⟩
        filter_upwards [hev, hΩ.mem_nhds hz.1] with z' hz' hzΩ x' hxM hRx
        have hxb := hz'.2.1 x' hxM (hR z' hzΩ x' hRx).1
        exact hx ⟨x, hz'.2.2.1 (hxb ▸ hRx)⟩
      · exact hoff z hz.1 x hxP
  have hEne : ∀ z, ∀ᶠ z' in 𝓝[≠] z, z' ∉ E := fun z => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hE.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl), self_mem_nhdsWithin] with z' hz' hne hzE
    exact hz' ⟨hzE, hne⟩
  have hlim : ∀ z ∈ Ω, ∃ t, Tendsto g (𝓝[≠] z) (𝓝 t) := fun z hz => by
    refine exists_tendsto_nhdsNE_of_finite ?_ (((hPfin z hz).image κ).insert t₀) fun N hN hsub => ?_
    · filter_upwards [hEne z, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hz)] with z' hz' hzΩ
      exact hgc z' ⟨hzΩ, hz'⟩
    · refine mem_nhdsWithin_of_mem_nhds ((hcompact z N hN fun x hx => ?_).mono fun z' hz' =>
        hgO z' N (hsub (mem_insert _ _)) hz')
      exact hoff z hz x fun hxP => hx (hsub (mem_insert_of_mem _ (mem_image_of_mem κ hxP)))
  have : Nonempty T := ⟨t₀⟩
  choose! l hl using hlim
  refine ⟨fun z => if z ∈ E then l z else g z, fun z hz => ContinuousAt.continuousWithinAt ?_,
    fun z hz => ⟨fun x hx => by simpa only [if_neg hz.2] using hgR z hz x hx, fun hx => by
      simp only [if_neg hz.2, hg, dif_neg (not_exists.2 hx)]⟩⟩
  have hfg : (fun z => if z ∈ E then l z else g z) =ᶠ[𝓝[≠] z] g :=
    (hEne z).mono fun z' hz' => if_neg hz'
  rw [continuousAt_iff_punctured_nhds, tendsto_congr' hfg]
  by_cases hzE : z ∈ E
  · simpa only [if_pos hzE] using hl z hz
  · simpa only [if_neg hzE] using (hgc z ⟨hz, hzE⟩).mono_left nhdsWithin_le_nhds

end FurtherProofs.FloerNaturality
