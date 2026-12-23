import Canon.Lemmas.Links2.Proofs.NormalCurve.System
import Canon.Lemmas.QuantumTrace.Lead.Adapt
import Canon.Lemmas.QuantumTrace.Lead.GeomCount
import Canon.Lemmas.QuantumTrace.LiftGluing
import Canon.Lemmas.QuantumTrace.Reindex.BoundaryTransition

/-!
# Normal curve systems read in the faces

The proof of the leading term of the quantum trace takes a multicurve in normal position together
with its pieces in the faces, given as arcs of the model triangle.  A family of closed curves has
such pieces exactly when it is a normal curve system.

## Main results

* `Published2.Links.NormalCurve.exists_isNormalParam_iff`: a family of closed curves on a smooth
  triangulated surface has a system of normal arcs exactly when it is a normal curve system.
-/

open scoped Manifold ContDiff Topology
open Set Surface Filter

universe u v w

namespace Published2.Links.NormalCurve

/-- A map into the image of a compact set under an injective continuous curve is read off this curve
by a continuous function. -/
theorem exists_continuousOn_comp_eq {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set ℝ}
    (hK : IsCompact K) {β : ℝ → X} (hβ : ContinuousOn β K) (hinj : InjOn β K) {s : Set ℝ}
    {δ : ℝ → X} (hδ : ContinuousOn δ s) (hs : ∀ t ∈ s, δ t ∈ β '' K) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ s ∧ ∀ t ∈ s, θ t ∈ K ∧ β (θ t) = δ t := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsClosedEmbedding (K.domRestrict β) :=
    hβ.domRestrict.isClosedEmbedding hinj.injective
  choose! θ hθ hθδ using hs
  refine ⟨θ, ?_, fun t ht => ⟨hθ t ht, hθδ t ht⟩⟩
  rw [continuousOn_iff_continuous_domRestrict] at hδ ⊢
  have h1 : Continuous fun t : s => (⟨θ t, hθ t t.2⟩ : K) :=
    hemb.isInducing.continuous_iff.2 (hδ.congr fun t => (hθδ t t.2).symm)
  exact continuous_subtype_val.comp h1

/-- A connected set covered by finitely many pairwise disjoint closed sets lies in each of them that
it meets. -/
theorem subset_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {K : ι → Set X}
    (hK : ∀ i, IsClosed (K i)) (hd : ∀ i j x, x ∈ K i → x ∈ K j → i = j) {s : Set X}
    (hs : IsPreconnected s) (hsK : s ⊆ ⋃ i, K i) {i : ι} {x : X} (hx : x ∈ s) (hxi : x ∈ K i) :
    s ⊆ K i := by
  have hc : IsClosed (⋃ j : {j // j ≠ i}, K j) := isClosed_iUnion_of_finite fun j => hK j
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ (hK i) hc ?_ ?_).resolve_right ?_
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsK hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  · refine eq_empty_of_forall_notMem ?_
    rintro y ⟨-, hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    exact j.2 (hd _ _ y hj hy)
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    exact j.2 (hd _ _ x hj hxi)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F : Type v}
  {E : Type w} {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S} {n : ℕ}
  {γ : Fin n → ℝ → S} {m : F → ℕ} {α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}}

/-- The curves of a system which has normal arcs in the faces are injective on the intervals of
length at most one. -/
theorem injOn_Ioo (hN : Skein.IsNormalParam lam χ γ α) (i : Fin n) {a b : ℝ} (hab : b - a ≤ 1) :
    InjOn (γ i) (Ioo a b) := by
  intro t ht t' ht' h
  obtain ⟨-, z, rfl⟩ := hN.eq_imp i i t t' h
  have h1 : (z : ℝ) < 1 := by linarith [ht.1, ht'.2]
  have h2 : (-1 : ℝ) < z := by linarith [ht.2, ht'.1]
  have h3 : z < 1 := by exact_mod_cast h1
  have h4 : -1 < z := by exact_mod_cast h2
  obtain rfl : z = 0 := by omega
  simp

/-- A continuous function on an open interval which has its least or its greatest value inside the
interval is not injective. -/
theorem not_injOn_of_le_or_ge {a b c : ℝ} (hc : c ∈ Ioo a b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Ioo a b))
    (h : (∀ t ∈ Ioo a b, θ c ≤ θ t) ∨ ∀ t ∈ Ioo a b, θ t ≤ θ c) : ¬ InjOn θ (Ioo a b) := by
  intro hinj
  have h1 : (a + c) / 2 ∈ Ioo a b := ⟨by linarith [hc.1], by linarith [hc.1, hc.2]⟩
  have h2 : (c + b) / 2 ∈ Ioo a b := ⟨by linarith [hc.1, hc.2], by linarith [hc.2]⟩
  have h1c : (a + c) / 2 < c := by linarith [hc.1]
  have h2c : c < (c + b) / 2 := by linarith [hc.2]
  rcases hθ.strictMonoOn_of_injOn_Ioo (hc.1.trans hc.2) hinj with hm | hm <;> rcases h with h | h
  · exact (hm h1 hc h1c).not_ge (h _ h1)
  · exact (hm hc h2 h2c).not_ge (h _ h2)
  · exact (hm hc h2 h2c).not_ge (h _ h2)
  · exact (hm h1 hc h1c).not_ge (h _ h1)

/-- The points of the faces over the curves of a system which has normal arcs lie on the arcs. -/
theorem exists_faceMap_mem_image (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : Skein.IsNormalParam lam χ γ α) {i : Fin n} {t : ℝ} {f : F} {x : idealTriangle}
    (hx : lam.faceMap f x = γ i t) :
    ∃ j, ModelTriangle.triangulation.{u}.faceMap () x ∈ α f j '' Icc 0 1 := by
  have h1 : ModelTriangle.triangulation.{u}.faceMap () x ∈ χ f ⁻¹' ⋃ i, range (γ i) :=
    mem_iUnion.2 ⟨i, t, by rw [hχ f x, hx]⟩
  rw [hN.preimage_eq f] at h1
  exact mem_iUnion.1 h1

/-- The curves of a system which has normal arcs in the faces do not meet the boundary edges: there
the arcs would end, and a closed curve has no end. -/
theorem notMem_edgeSet_of_isBoundaryEdge
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : Skein.IsNormalParam lam χ γ α) (i : Fin n) (t₀ : ℝ) {e : E} (he : lam.IsBoundaryEdge e) :
    γ i t₀ ∉ lam.edgeSet e := by
  have := lam.t2Space
  rintro ⟨f, k, x₀, rfl, hx₀, hγ⟩
  set τ := ModelTriangle.triangulation.{u} with hτ
  have : T2Space ModelTriangle.{u} := τ.t2Space
  obtain ⟨j, σ, hσ, hσx⟩ := exists_faceMap_mem_image hχ hN hγ
  -- the arc ends at the point of the boundary edge
  have hb₀ : α f j σ ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    (IdealTriangulation.mem_boundary_unit_iff τ).2 ⟨k, x₀, hx₀, hσx.symm⟩
  have hσ01 := (hN.arc_mem_boundary_iff f j σ hσ).1 hb₀
  -- near this point the curve runs in the arc
  have hcont : ∀ j, ContinuousOn (α f j) (Icc 0 1) := fun j =>
    (hN.arc_contMDiffOn f j).continuousOn
  have hev : ∀ᶠ t in 𝓝 t₀, γ i t ∈ (χ f ∘ α f j) '' Icc 0 1 := by
    obtain ⟨ξ, hξ, hξγ⟩ := IdealTriangulation.exists_tendsto_of_isBoundaryEdge he hx₀
      (c := γ i) (l := 𝓝 t₀) (hγ ▸ (hN.contMDiff i).continuous.continuousAt)
    have hcl : IsClosed (⋃ j' : {j' // j' ≠ j}, α f j' '' Icc 0 1) :=
      isClosed_iUnion_of_finite fun j' => (isCompact_Icc.image_of_continuousOn (hcont j')).isClosed
    have hx₀n : τ.faceMap () x₀ ∉ ⋃ j' : {j' // j' ≠ j}, α f j' '' Icc 0 1 := fun h => by
      obtain ⟨j', s, hs, hsx⟩ := mem_iUnion.1 h
      exact j'.2 (hN.arc_eq_imp f j' j s hs σ hσ (hsx.trans hσx.symm)).1
    have h1 : ∀ᶠ t in 𝓝 t₀, τ.faceMap () (ξ t) ∈ (⋃ j' : {j' // j' ≠ j}, α f j' '' Icc 0 1)ᶜ :=
      ((τ.continuous_faceMap ()).continuousAt.tendsto.comp hξ).eventually
        (hcl.isOpen_compl.mem_nhds hx₀n)
    filter_upwards [hξγ, h1] with t ht ht1
    obtain ⟨j', s, hs, hsx⟩ := exists_faceMap_mem_image hχ hN ht
    by_cases h : j' = j
    · subst h
      exact ⟨s, hs, by rw [Function.comp_apply, hsx, hχ f, ht]⟩
    · exact (ht1 (mem_iUnion.2 ⟨⟨j', h⟩, s, hs, hsx⟩)).elim
  -- the arc is injective in the surface
  have huniq : ∀ s ∈ Icc (0 : ℝ) 1, χ f (α f j s) = χ f (α f j σ) → s = σ := by
    intro s hs hss
    obtain ⟨y, hy⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective (α f j s)
    rw [← hy, hσx, hχ f, hχ f] at hss
    obtain ⟨-, rfl⟩ := IdealTriangulation.eq_of_faceMap_eq_of_pos_of_isBoundaryEdge he
      (idealTriangle_pos_of_side x₀.2 hx₀) hss
    exact (hN.arc_eq_imp f j j s hs σ hσ (hy.symm.trans hσx.symm)).2
  have hinj : InjOn (χ f ∘ α f j) (Icc 0 1) := by
    intro s hs s' hs' hss
    rcases hχ.eq_or_mem_boundary hss with ⟨-, h⟩ | ⟨h, h'⟩
    · exact (hN.arc_eq_imp f j j s hs s' hs' h).2
    · have h1 := (hN.arc_mem_boundary_iff f j s hs).1 h
      have h2 := (hN.arc_mem_boundary_iff f j s' hs').1 h'
      by_cases hsσ : s = σ
      · subst hsσ
        exact (huniq s' hs' hss.symm).symm
      · by_cases hs'σ : s' = σ
        · subst hs'σ
          exact huniq s hs hss
        · grind
  -- so the curve is read off the arc by a continuous injective function with an extreme value
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min ε (1 / 2) with hr
  have hr0 : 0 < r := lt_min hε one_half_pos
  have hsub : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), γ i t ∈ (χ f ∘ α f j) '' Icc 0 1 := fun t ht =>
    hball t (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1, min_le_left ε (1 / 2)], by linarith [ht.2, min_le_left ε (1 / 2)]⟩)
  obtain ⟨θ, hθ, hθγ⟩ := exists_continuousOn_comp_eq isCompact_Icc
    ((hχ.continuous f).comp_continuousOn (hcont j)) hinj
    (hN.contMDiff i).continuous.continuousOn hsub
  have ht₀ : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  have hθ₀ : θ t₀ = σ := huniq _ (hθγ t₀ ht₀).1 (by
    rw [hσx, hχ f, hγ]
    exact (hθγ t₀ ht₀).2)
  refine not_injOn_of_le_or_ge ht₀ hθ ?_ fun t ht t' ht' h => ?_
  · rw [hθ₀]
    rcases hσ01 with rfl | rfl
    · exact Or.inl fun t ht => (hθγ t ht).1.1
    · exact Or.inr fun t ht => (hθγ t ht).1.2
  · refine injOn_Ioo hN i (by linarith [min_le_right ε (1 / 2)]) ht ht' ?_
    rw [← (hθγ t ht).2, ← (hθγ t' ht').2, h]

/-- Every curve of a system which has normal arcs in the faces meets an edge. -/
theorem exists_mem_edgeSet (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : Skein.IsNormalParam lam χ γ α) (i : Fin n) : ∃ t e, γ i t ∈ lam.edgeSet e := by
  have := lam.t2Space
  obtain ⟨f, x, hx⟩ := lam.exists_faceMap_eq (γ i 0)
  obtain ⟨j, s, hs, hsx⟩ := exists_faceMap_mem_image hχ hN hx
  have hsub : (χ f ∘ α f j) '' Icc 0 1 ⊆ range (γ i) :=
    subset_of_subset_iUnion (K := fun i => range (γ i))
      (fun i => ((hN.periodic i).compact_of_continuous one_ne_zero
        (hN.contMDiff i).continuous).isClosed)
      (fun i i' p ⟨t, ht⟩ ⟨t', ht'⟩ => (hN.eq_imp i i' t t' (ht.trans ht'.symm)).1)
      (isPreconnected_Icc.image _ ((hχ.continuous f).comp_continuousOn
        (hN.arc_contMDiffOn f j).continuousOn))
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact hN.map_arc_mem f j ht)
      ⟨s, hs, by rw [Function.comp_apply, hsx, hχ f, hx]⟩ ⟨0, rfl⟩
  obtain ⟨t, ht⟩ := hsub ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  obtain ⟨k, -, -, hk, -⟩ := hN.arc_sides f j
  exact ⟨t, lam.side f k, ht ▸ hχ.image_edgeSet f k ▸ mem_image_of_mem (χ f) hk⟩

/-- The curves of a system which has normal arcs in the faces have no turn-backs. -/
theorem hasNoReturn (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : Skein.IsNormalParam lam χ γ α) (i : Fin n) :
    Published2.NormalCurve.HasNoReturn lam (γ i) := by
  rintro f k a b η ⟨hab, hη, hγ, hpos, ha, hb⟩
  set τ := ModelTriangle.triangulation.{u} with hτ
  have : T2Space ModelTriangle.{u} := τ.t2Space
  have hma := left_mem_Icc.2 hab.le
  have hmb := right_mem_Icc.2 hab.le
  -- the passage takes at most one period
  have hlen : b - a ≤ 1 := by
    by_contra h
    have h1 : a + 1 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have h2 : lam.faceMap f (η (a + 1)) = lam.faceMap f (η a) := by
      rw [hγ _ (Ioo_subset_Icc_self h1), hγ a hma, hN.periodic i a]
    have h3 := (lam.eq_of_faceMap_eq_of_pos (hpos _ h1) h2).2
    exact (hpos _ h1 (k + 2)).ne' (h3 ▸ ha)
  -- it runs in one arc of the face
  have hcont : ∀ j, ContinuousOn (α f j) (Icc 0 1) := fun j =>
    (hN.arc_contMDiffOn f j).continuousOn
  have hδ : ContinuousOn (τ.faceMap () ∘ η) (Icc a b) :=
    (τ.continuous_faceMap ()).comp_continuousOn hη
  obtain ⟨j, hj⟩ := exists_faceMap_mem_image hχ hN (hγ a hma)
  have hsub : (τ.faceMap () ∘ η) '' Icc a b ⊆ α f j '' Icc 0 1 :=
    subset_of_subset_iUnion (K := fun j => α f j '' Icc 0 1)
      (fun j => (isCompact_Icc.image_of_continuousOn (hcont j)).isClosed)
      (fun j j' p ⟨t, ht, htp⟩ ⟨t', ht', htp'⟩ =>
        (hN.arc_eq_imp f j j' t ht t' ht' (htp.trans htp'.symm)).1)
      (isPreconnected_Icc.image _ hδ)
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact mem_iUnion.2 (exists_faceMap_mem_image hχ hN (hγ t ht)))
      ⟨a, hma, rfl⟩ hj
  obtain ⟨θ, hθ, hθη⟩ := exists_continuousOn_comp_eq isCompact_Icc (hcont j)
    (fun t ht t' ht' h => (hN.arc_eq_imp f j j t ht t' ht' h).2) hδ
    fun t ht => hsub (mem_image_of_mem _ ht)
  -- from one end of the arc to the same end
  have hside : ∀ t ∈ Icc a b, (η t : Fin 3 → ℝ) (k + 2) = 0 →
      α f j (θ t) ∈ τ.edgeSet k ∧ (θ t = 0 ∨ θ t = 1) := fun t ht h => by
    have h1 : α f j (θ t) ∈ τ.edgeSet k := by
      rw [(hθη t ht).2]
      exact τ.faceMap_mem_edgeSet h
    exact ⟨h1, (hN.arc_mem_boundary_iff f j _ (hθη t ht).1).1
      (IdealTriangulation.edgeSet_subset_boundary (IdealTriangulation.isBoundaryEdge_unit τ k) h1)⟩
  have hend : θ a = θ b := by
    obtain ⟨k₀, k₁, hne, h0, h1⟩ := hN.arc_sides f j
    have key : ∀ {p l}, p ∈ τ.edgeSet k → p ∈ τ.edgeSet l → l = k := fun {p l} hp hl => by
      by_contra h
      exact Set.disjoint_left.1 (τ.edgeSet_disjoint h) hl hp
    obtain ⟨ha1, ha2⟩ := hside a hma ha
    obtain ⟨hb1, hb2⟩ := hside b hmb hb
    rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rw [ha2] at ha1 ⊢ <;>
      rw [hb2] at hb1 ⊢
    · exact (hne ((key ha1 h0).trans (key hb1 h1).symm)).elim
    · exact (hne ((key hb1 h0).trans (key ha1 h1).symm)).elim
  obtain ⟨c, hc, hext⟩ := exists_Ioo_extr_on_Icc hab hθ hend
  refine not_injOn_of_le_or_ge hc (hθ.mono Ioo_subset_Icc_self)
    (hext.imp (fun h t ht => h (Ioo_subset_Icc_self ht)) fun h t ht => h (Ioo_subset_Icc_self ht))
    fun t ht t' ht' h => injOn_Ioo hN i hlen ht ht' ?_
  have h1 := (hθη t (Ioo_subset_Icc_self ht)).2
  rw [h, (hθη t' (Ioo_subset_Icc_self ht')).2] at h1
  rw [← hγ t (Ioo_subset_Icc_self ht), ← hγ t' (Ioo_subset_Icc_self ht'), ← hχ f, ← hχ f]
  exact congrArg (χ f) h1.symm

/-- **Normal curve systems and their arcs.**  On a surface with a smooth ideal triangulation, a
family of closed curves has a system of arcs in the faces, in the sense of the proofs, exactly when
it is a normal curve system. -/
theorem exists_isNormalParam_iff [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) :
    (∃ (m : F → ℕ) (α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}), Skein.IsNormalParam lam χ γ α) ↔
      Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) lam γ := by
  constructor
  · rintro ⟨m, α, hN⟩
    have hb := notMem_edgeSet_of_isBoundaryEdge hχ hN
    refine isNormalSystem_iff.1
      ⟨⟨hN.contMDiff, hN.periodic, hN.mfderiv_ne, hN.eq_imp, fun i t => ?_⟩,
        exists_mem_edgeSet hχ hN, fun i t e he => hN.transverse i t e (fun h => hb i t h he) he,
        fun i => hasNoReturn_iff.2 (hasNoReturn hχ hN i)⟩
    refine (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 fun h1 => ?_
    obtain ⟨e, he, hs⟩ := IdealTriangulation.mem_boundary_iff.1 h1
    exact hb i t he hs
  · intro hN
    replace hN := isNormalSystem_iff.2 hN
    exact hN.exists_isNormalParam h hχ fun i => (hN.isEdgeTransverse i).exists_isCutStructure h
      (hN.contMDiff i) (hN.periodic i) (hN.exists_mem_edgeSet i)

end Published2.Links.NormalCurve
