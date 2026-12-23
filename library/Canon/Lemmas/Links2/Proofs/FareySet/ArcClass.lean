import Canon.Lemmas.Links2.Proofs.FareySet.Position
import Canon.Lemmas.Teichmuller.ArcCusps
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Published2.ArcGraph

/-!
# Isotopic arcs and pairs of cusps

Two arcs of a punctured surface are isotopic exactly when they have lifts to the universal cover
that join the same two cusps.

* `Published2.Links.FareySet.IsLine.isotopicArcs`: lines between the same cusps project to isotopic
  arcs.
* `Published2.Links.FareySet.IsLine.exists_samePair`: isotopic arcs have the same cusps.
* `Published2.Links.FareySet.IsLine.ne_of_isIdealArc`: a lift of an ideal arc joins different cusps.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet
open scoped Manifold unitInterval

/-- A closed surface has no boundary, in whichever way it is charted. -/
theorem boundary_eq_empty {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    {g : ℕ} (h : Surface.IsOfType K g 0 0) : (𝓡∂ 2).boundary K = ∅ := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let e' : K ≃ₜ Surface.standard g := e.trans ((Homeomorph.setCongr (by simp)).trans
    (Homeomorph.Set.univ (Surface.standard g)))
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e',
    TopManifold.boundary_eq_empty_of_chartedSpace, preimage_empty]

section Complement

variable {K E : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {M : Finset K} {p : E → {x : K // x ∉ (↑M : Set K)}}
  {cusp : C → Filter E} {α β : ℝ → E} {s t : C × C}

/-- The projection of a line between two cusps, with its ends: a path between marked points. -/
theorem exists_path (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s) :
    ∃ (γ : I → K) (e : Ioo (0 : ℝ) 1 ≃ₜ ℝ), Continuous γ ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
      range γ = closure (Subtype.val '' range fun r => p (α r)) ∧
        (∀ r, γ (toUnitInterval r) = (p (α (e r))).1) ∧
          IsLiftedArc p cusp γ (α ∘ e) s.1 s.2 := by
  have hM := M.finite_toSet
  have hc : Continuous fun r => (p (α r)).1 := continuous_subtype_val.comp
    (T.isQuotientCoveringMap.isCoveringMap.continuous.comp hα.continuous)
  have h0 := (T.tendsto_cuspPoint hM s.1).comp hα.tendsto_atBot
  have h1 := (T.tendsto_cuspPoint hM s.2).comp hα.tendsto_atTop
  let γ : Path (T.cuspPoint hM s.1) (T.cuspPoint hM s.2) :=
    { toFun := Checks.isDenseInducing_sigmoid.extend fun r => (p (α r)).1
      continuous_toFun := Checks.isDenseInducing_sigmoid.continuous_extend fun x => by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact ⟨_, h0.mono_left Checks.comap_sigmoid_zero_le⟩
        rcases eq_or_ne x 1 with rfl | hx1
        · exact ⟨_, h1.mono_left Checks.comap_sigmoid_one_le⟩
        obtain ⟨r, rfl⟩ : x ∈ range unitInterval.sigmoid := by
          rw [unitInterval.range_sigmoid]
          exact ⟨unitInterval.pos_iff_ne_zero.2 hx0, unitInterval.lt_one_iff_ne_one.2 hx1⟩
        exact ⟨_, Checks.isDenseInducing_sigmoid.nhds_eq_comap r ▸ hc.tendsto r⟩
      source' := Checks.isDenseInducing_sigmoid.extend_eq_of_tendsto
        (h0.mono_left Checks.comap_sigmoid_zero_le)
      target' := Checks.isDenseInducing_sigmoid.extend_eq_of_tendsto
        (h1.mono_left Checks.comap_sigmoid_one_le) }
  have hγ : ∀ x, γ (unitInterval.sigmoid x) = (p (α x)).1 :=
    Checks.isDenseInducing_sigmoid.extend_eq hc
  obtain ⟨e, he, h0, h1⟩ := exists_homeomorph_Ioo
  have hγe : ∀ r, γ (toUnitInterval r) = (p (α (e r))).1 := fun r => by
    rw [← hγ]
    exact congrArg γ (Subtype.ext (he r).symm)
  refine ⟨γ, e, γ.continuous, ?_, ?_, ?_, hγe, hα.continuous.comp e.continuous,
    fun r => (hγe r).symm, hα.tendsto_atBot.comp h0, hα.tendsto_atTop.comp h1⟩
  · exact (congrArg (· ∈ M) γ.source).mpr (T.cuspPoint_mem hM _)
  · exact (congrArg (· ∈ M) γ.target).mpr (T.cuspPoint_mem hM _)
  · rw [Checks.range_eq_closure_image γ, ← unitInterval.range_sigmoid, ← range_comp, ← range_comp]
    exact congrArg (fun f => closure (range f)) (funext hγ)

variable [ChartedSpace (EuclideanHalfSpace 2) K]

/-- The closure of a simple arc is a curve with the cusps of its lift. -/
theorem hasCuspPair (hb : (𝓡∂ 2).boundary K = ∅) (T : IdealTriangulation G p cusp ι)
    (hα : IsLine cusp α s) (hinj : Function.Injective fun r => p (α r)) :
    MarkedSurface.HasCuspPair p cusp (closure (Subtype.val '' range fun r => p (α r)))
      s(s.1, s.2) := by
  obtain ⟨γ, e, hγ, h0, h1, hr, hγe, hu⟩ := exists_path T hα
  have hin : ∀ x, x ≠ 0 → x ≠ 1 → ∃ r, γ x = (p (α (e r))).1 ∧ toUnitInterval r = x :=
    fun x hx0 hx1 => by
      obtain ⟨r, rfl⟩ := exists_toUnitInterval_eq hx0 hx1
      exact ⟨r, hγe r, rfl⟩
  have hM : ∀ x, x ≠ 0 → x ≠ 1 → γ x ∉ M := fun x hx0 hx1 => by
    obtain ⟨r, hr, -⟩ := hin x hx0 hx1
    exact hr ▸ (p (α (e r))).2
  refine ⟨γ, hγ, hr, h0, h1, fun x y hxy => ?_, fun x hx0 hx1 => ⟨hM x hx0 hx1, by simp [hb]⟩,
    _, _, _, hu, rfl⟩
  by_cases hx : x = 0 ∨ x = 1 <;> by_cases hy : y = 0 ∨ y = 1
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · push Not at hy
    exact absurd (hxy ▸ (hx.elim (fun h => h ▸ h0) fun h => h ▸ h1)) (hM y hy.1 hy.2)
  · push Not at hx
    exact absurd (hxy ▸ (hy.elim (fun h => h ▸ h0) fun h => h ▸ h1)) (hM x hx.1 hx.2)
  · push Not at hx hy
    obtain ⟨r, h, rfl⟩ := hin x hx.1 hx.2
    obtain ⟨r', h', rfl⟩ := hin y hy.1 hy.2
    exact Or.inl (congrArg toUnitInterval (e.injective (hinj (Subtype.ext
      (h.symm.trans (hxy.trans h'))))))

end Complement

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}
  {α β : ℝ → E} {s t : C × C}

/-- Every simple pair of cusps is an edge of a triangulation. -/
theorem exists_isEdge (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (hs : IsSimplePair G s(s.1, s.2)) :
    ∃ U : IdealTriangulation G p cusp ι, U.IsEdge s(s.1, s.2) := by
  have := T.isFareyAction
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs
    (X := {ArcOrbit.mk _ (isInnerPair hS T (ne_of_simple hs)) hs}) (pairwise_singleton _ _)
  exact ⟨U, U.mk_mem_arcs_iff.1 (hU rfl)⟩

/-- The projection of a line between two cusps is a proper curve in the surface. -/
theorem IsLine.isProperMap (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s) : IsProperMap fun r => p (α r) := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have : LocallyCompactSpace S := hS.2.1.locallyCompactSpace
  refine isProperMap_iff_tendsto_cocompact.2
    ⟨T.isQuotientCoveringMap.isCoveringMap.continuous.comp hα.continuous, ?_⟩
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨(T.tendsto_cusp s.1).comp hα.tendsto_atBot, (T.tendsto_cusp s.2).comp hα.tendsto_atTop⟩

/-- A homeomorphism of surfaces keeps isotopy of subsets. -/
theorem isotopicArcs_image_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {A B : Set X} : Teichmuller.IsotopicArcs (e '' A) (e '' B) ↔ Teichmuller.IsotopicArcs A B := by
  constructor
  · rintro ⟨h, hh, him⟩
    refine ⟨(e.trans h).trans e.symm, hh.conj e, ?_⟩
    have := congrArg (e.symm '' ·) him
    simp only [image_image, Homeomorph.symm_apply_apply, image_id'] at this
    exact this
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(e.symm.trans h).trans e, hh.conj e.symm, ?_⟩
    simp [image_image]

/-- **Lines between the same cusps project to isotopic arcs.** -/
theorem IsLine.isotopicArcs (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (hne : s.1 ≠ s.2) (hα : IsLine cusp α s)
    (hβ : IsLine cusp β s) (ha : Function.Injective fun r => p (α r))
    (hb : Function.Injective fun r => p (β r)) :
    Teichmuller.IsotopicArcs (range fun r => p (α r)) (range fun r => p (β r)) := by
  obtain ⟨U, hU⟩ := exists_isEdge hS T (hα.isSimplePair T ha hne)
  obtain ⟨i, hi⟩ := U.isEdge_iff_exists.mp hU
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := U.exists_surface
  obtain ⟨_, _, _, M, e, hS'⟩ := hS.exists_homeomorph_compl
  have hK := boundary_eq_empty hS.1
  have key : ∀ {γ : ℝ → E}, IsLine cusp γ s → (Function.Injective fun r => p (γ r)) →
      MarkedSurface.AmbientIsotopic (↑M) (closure (Subtype.val '' range fun r => e (p (γ r))))
        (closure (Subtype.val '' (T₀.congr e).edgeSet i)) := fun hγ hi' =>
    MarkedSurface.ambientIsotopic_closure_edgeSet (U.congrSurface e) (T₀ := T₀.congr e) (π := π)
      ⟨h1, h2, h3, h4⟩ (IdealTriangulation.hasFaceLifts_congr hL e)
      (hasCuspPair hK (U.congrSurface e) hγ (e.injective.comp hi')) hi
      ((U.congrSurface e).isInnerEdge_of_isOfType hS' i)
  have hcl : ∀ {γ : ℝ → E}, IsLine cusp γ s → IsClosed (range fun r => e (p (γ r))) := fun hγ => by
    have := e.isClosed_image.2 (hγ.isProperMap hS T).isClosedMap.isClosed_range
    rwa [← range_comp] at this
  rw [← isotopicArcs_image_iff e, ← range_comp, ← range_comp]
  exact (MarkedSurface.ambientIsotopic_closure_iff (hcl hα) (hcl hβ)).1
    (MarkedSurface.exists_isotopy_trans (key hα ha) (MarkedSurface.exists_isotopy_symm (key hβ hb)))

/-- **Isotopic arcs have the same cusps**, up to a deck transformation and the order of the ends. -/
theorem IsLine.exists_samePair (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (hα : IsLine cusp α s) (hβ : IsLine cusp β t)
    (ha : Function.Injective fun r => p (α r)) (hb : Function.Injective fun r => p (β r))
    (h : Teichmuller.IsotopicArcs (range fun r => p (α r)) (range fun r => p (β r))) :
    ∃ g : G, SamePair s (g • t) := by
  obtain ⟨_, _, _, M, e, hS'⟩ := hS.exists_homeomorph_compl
  have hcl : ∀ {γ : ℝ → E} {s : C × C}, IsLine cusp γ s → IsClosed (range fun r => e (p (γ r))) :=
    fun hγ => by
      have := e.isClosed_image.2 (hγ.isProperMap hS T).isClosedMap.isClosed_range
      rwa [← range_comp] at this
  rw [← isotopicArcs_image_iff e, ← range_comp, ← range_comp] at h
  obtain ⟨γ, ψ, hγ, h0, h1, hr, hγψ, hu⟩ := exists_path (T.congrSurface e) hβ
  obtain ⟨g, hg⟩ := (hasCuspPair (boundary_eq_empty hS.1) (T.congrSurface e) hα
    (e.injective.comp ha)).exists_smul_eq_of_ambientIsotopic (T.congrSurface e)
    ((MarkedSurface.ambientIsotopic_closure_iff (hcl hα) (hcl hβ)).2 h) hγ hr h0 h1
    (fun x y hxy => ψ.injective (hb (e.injective (Subtype.ext
      ((hγψ x).symm.trans (hxy.trans (hγψ y))))))) hu
  exact ⟨g, hg.symm⟩

open UpperHalfPlane Teichmuller in
/-- **The two ends of a lift of an ideal arc are different cusps**: otherwise the arc would bound a
disc free of punctures. -/
theorem IsLine.ne_of_isIdealArc (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : _root_.FareySet.IdealTriangulation G p cusp ι) (hα : IsLine cusp α s)
    (ha : Function.Injective fun r => p (α r)) (hI : IsIdealArc j (range fun r => p (α r))) :
    s.1 ≠ s.2 := by
  intro hs
  have : T2Space Sbar := hS.1.t2Space
  have : Finite ι := T.finite_index
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec hS T ⟨h1, h2, h3, h4⟩ hL B
    (lam := fun _ => 1) fun _ => one_pos
  obtain ⟨⟨⟨Δ, hΔ⟩, -⟩, -⟩ := hx.forget_eq
  obtain ⟨q, g, r, -, hr, hu, hg, -⟩ := hx.exists_coordinate s.1
  set u := pennerVec T (fun _ => 1) B
  have hup : ∀ {L : Filter ℝ}, Tendsto α L (cusp s.1) →
      Tendsto (fun t => g⁻¹ • Φ (α t)) L atImInfty := fun {L} hL => by
    have e : ∀ z, horoHeight z (u s.1) = horoHeight z (mobVec g (r, 0)) := fun z => by
      rcases hu with h | h <;> rw [h]
      rw [horoHeight_neg]
    have h : Tendsto (fun t => Φ (α t)) L (comap (fun z => horoHeight z (u s.1)) (𝓝 0)) := by
      rw [← hx.map_cusp s.1]
      exact tendsto_map.comp hL
    rw [funext e, comap_horoHeight_mobVec g hr.ne', map_eq_comap_of_inverse
      (n := fun z : ℍ => g⁻¹ • z) (funext fun z => smul_inv_smul g z)
      (funext fun z => inv_smul_smul g z)] at h
    exact tendsto_comap.comp h
  have hc : Continuous fun r => p (α r) :=
    T.isQuotientCoveringMap.isCoveringMap.continuous.comp hα.continuous
  obtain ⟨-, -, -, -, -, hno⟩ := hI
  exact hno (exists_disc_of_tendsto_cusp (a := ⟨_, hc⟩) (l := ⟨_, Φ.continuous.comp hα.continuous⟩)
    hΔ hS.2.1.isEmbedding hg ha (fun t => congrArg p (Φ.symm_apply_apply _)) (hup hα.tendsto_atBot)
    (hup (hs ▸ hα.tendsto_atTop)))

end Published2.Links.FareySet
