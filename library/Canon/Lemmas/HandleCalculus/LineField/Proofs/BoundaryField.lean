/-
Pushes off a sheet along the boundary of a cut-open surface.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.BoundaryPieces
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Junction

/-!
# Line fields near the boundary

Along the boundary of a cut-open surface of a region, straight pairs of finitely many sheet
charts, joined at junctions away from the vertices, give pushes off the sheet, and pairs off the
polyhedron nearby.

## Main results

* `HandleCalculus.LineField.exists_boundary_pairs`: the pairs near the boundary.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E} {k : ℕ}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}

/-- Finitely many pairwise disjoint compact sets have pairwise disjoint open neighbourhoods. -/
theorem exists_disjoint_opens {ι V : Type*} [Finite ι] [TopologicalSpace V] [T2Space V]
    {K : ι → Set V} (hK : ∀ i, IsCompact (K i)) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ U : ι → Set V, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  choose! A B hA hB hKA hKB hAB using fun i j (hij : i ≠ j) =>
    SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd i j hij)
  refine ⟨fun i => (⋂ j ∈ {j | i ≠ j}, A i j) ∩ ⋂ j ∈ {j | j ≠ i}, B j i, fun i => ⟨?_, ?_⟩,
    fun i j hij => ?_⟩
  · exact ((toFinite _).isOpen_biInter fun j hj => hA i j hj).inter
      ((toFinite _).isOpen_biInter fun j hj => hB j i hj)
  · exact subset_inter (subset_iInter₂ fun j hj => hKA i j hj)
      (subset_iInter₂ fun j hj => hKB j i hj)
  · exact (hAB i j hij).mono (inter_subset_left.trans (biInter_subset_of_mem hij))
      (inter_subset_right.trans (biInter_subset_of_mem hij))

variable [FiniteDimensional ℝ E]

/-- Near the boundary of a cut-open surface of a region there are pairs that are pushes off the
sheet on the boundary and lie off the polyhedron beside it. -/
theorem exists_boundary_pairs (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (h : IsCutSurface X (regionAt X x₀) C f) :
    ∃ (P : (Fin k → ℝ) → ℝ → Sym2 E) (U : Set (Fin k → ℝ)), IsOpen U ∧
      (C.boundary 2).space ⊆ U ∧
      (∀ y ∈ (C.boundary 2).space,
        IsPushOffAt W.space X C.space (C.boundary 2).space f P y) ∧
      ∀ y ∈ C.space ∩ U, y ∉ (C.boundary 2).space → HasPairs W.space X f C.space P y := by
  classical
  set B := (C.boundary 2).space
  have hBfin : (C.boundary 2).faces.Finite := h.manifold.1.subset fun r hr => hr.1
  have hBc : IsCompact B :=
    hBfin.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hBC : B ⊆ C.space := IsCutSurface.boundary_subset
  -- finitely many sheet charts along the boundary
  have hex : ∀ y : B, ∃ g κ O N Ω, IsSheetChart ω X C f g κ O N ∧ (y : Fin k → ℝ) ∈ N ∧
      g 0 = f y ∧ IsOpen Ω ∧ (y : Fin k → ℝ) ∈ Ω ∧ Ω ∩ C.space ⊆ N := fun y => by
    obtain ⟨g, κ, O, N, hc, hyN, hg0, -⟩ := exists_isSheetChart ω hW hX h (hBC y.2)
    obtain ⟨Ω, hΩ, hyΩ, hsub⟩ := mem_nhdsWithin.1 (hc.mem_nhds y hyN)
    exact ⟨g, κ, O, N, Ω, hc, hyN, hg0, hΩ, hyΩ, hsub⟩
  choose g κ O N Ω hc hyN hg0 hΩ hyΩ hΩN using hex
  obtain ⟨Z, hZ⟩ := hBc.elim_finite_subcover Ω hΩ fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyΩ ⟨y, hy⟩⟩
  -- keep every centre in its own chart only
  let excl : Z → Set (Fin k → ℝ) := fun i =>
    {z | ∃ j : Z, j ≠ i ∧ z = ((j : B) : Fin k → ℝ)}
  have hexcl : ∀ i, IsOpen (excl i)ᶜ := fun i => by
    have hsub : excl i ⊆ range fun j : Z => ((j : B) : Fin k → ℝ) := fun z hz => by
      obtain ⟨j, -, rfl⟩ := hz
      exact ⟨j, rfl⟩
    exact ((toFinite _).subset hsub).isClosed.isOpen_compl
  obtain ⟨K₀, Q, hK₀, hK₀cov, hK₀pair⟩ := exists_graph_pieces (C.boundary 2) hBfin
    (fun t ht => by
      by_contra hgt
      exact not_mem_boundary_of_three_le (C := C) (not_le.1 hgt) ht)
    (Ω := fun i : Z => Ω i ∩ (excl i)ᶜ) (fun i => (hΩ _).inter (hexcl i)) fun z hz => by
      by_cases hzZ : ∃ j : Z, z = ((j : B) : Fin k → ℝ)
      · obtain ⟨j, rfl⟩ := hzZ
        refine mem_iUnion.2 ⟨j, hyΩ _, fun ⟨l, hl, e⟩ => hl ?_⟩
        exact Subtype.ext (Subtype.ext e.symm)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hZ hz)
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi, fun ⟨j, _, e⟩ => hzZ ⟨j, e⟩⟩
  let N' : Z → Set (Fin k → ℝ) := fun i => N i ∩ (excl i)ᶜ
  have hc' : ∀ i : Z, IsSheetChart ω X C f (g i) (κ i) (O i) (N' i) := fun i =>
    (hc i).mono (hexcl i)
  have hKN : ∀ i, IsClosed (K₀ i) ∧ K₀ i ⊆ B ∩ N' i := fun i =>
    ⟨(hK₀ i).1, fun z hz => ⟨((hK₀ i).2 hz).1,
      hΩN _ ⟨((hK₀ i).2 hz).2.1, hBC ((hK₀ i).2 hz).1⟩, ((hK₀ i).2 hz).2.2⟩⟩
  -- the junctions are the points in more than one piece
  set J : Set (Fin k → ℝ) := {z | ∃ i j, i ≠ j ∧ z ∈ K₀ i ∩ K₀ j}
  have hJ : J.Finite := Q.finite_toSet.subset fun z ⟨i, j, hij, hz⟩ => hK₀pair i j hij hz
  obtain ⟨Os, hOs, hOsd⟩ := hJ.t2_separation
  have hjunc : ∀ q ∈ J, ∃ (Ω : Set (Fin k → ℝ)) (Φ : (Fin k → ℝ) → ℝ → Sym2 E) (σ : ℝ),
      IsOpen Ω ∧ q ∈ Ω ∧ Ω ⊆ Os q ∧ 0 < σ ∧
      (∀ y ∈ B ∩ Ω, ∀ (P : (Fin k → ℝ) → ℝ → Sym2 E), ∀ ε > (0 : ℝ),
        (∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc 0 ε, P z s = Φ z s) →
          IsPushOffAt W.space X C.space B f P y ∧
            ∀ᶠ z in 𝓝[C.space] y, z ∉ B → HasPairs W.space X f C.space P z) ∧
      ∀ y ∈ B ∩ closure (Ω ∩ C.space), y ∉ Ω → ∀ i, y ∈ K₀ i →
        ∀ᶠ z in 𝓝[C.space] y, ∀ s ∈ Ioc 0 σ, Φ z s = straightPair (g i) f z s := by
    rintro q ⟨i, j, hij, hqi, hqj⟩
    obtain ⟨δ, hδ, hδO⟩ := nhds_basis_closedBall.mem_iff.1 ((hOs q).2.mem_nhds (hOs q).1)
    -- a centre lies in one piece only
    have hcentre : ∀ l : Z, q ∈ K₀ l → κ l = 2 → sheetParam (g l) f q ≠ 0 := fun l hl _ hu => by
      have hctr : q = ((l : B) : Fin k → ℝ) := by
        have hl' := ((hKN l).2 hl).2
        obtain ⟨-, hgq, -, -⟩ := (hc' l).param_spec hl'
        refine (hc l).injOn hl'.1 (hyN l) ?_
        rw [← hgq, hu, ← hg0, show sheetPoint (0 : ℂ) = 0 by
          ext i; fin_cases i <;> simp [sheetPoint]]
      rcases eq_or_ne l i with rfl | hli
      · exact ((hKN j).2 hqj).2.2 ⟨l, hij, hctr⟩
      · exact ((hKN i).2 hqi).2.2 ⟨l, hli, hctr⟩
    have honly : ∀ a b : Z, a ≠ b → K₀ a ∩ K₀ b ∩ closedBall q δ ⊆ {q} := fun a b hab z hz => by
      have hzJ : z ∈ J := ⟨a, b, hab, hz.1⟩
      by_contra hne
      exact disjoint_left.1 (hOsd hzJ ⟨i, j, hij, hqi, hqj⟩ hne) (hOs z).1 (hδO hz.2)
    obtain ⟨Ω', Φ, σ, h1, h2, h3, h4⟩ := exists_junction h hBc.isClosed hc' hKN
      (fun z hz => hK₀cov hz) ((hKN i).2 hqi).1 hcentre hδ honly
    exact ⟨Ω', Φ, σ, h1, h2, h3.trans (ball_subset_closedBall.trans hδO), h4⟩
  have : Nonempty (Sym2 E) := ⟨s(0, 0)⟩
  choose! Ωq Φ σ hΩq hqΩ hΩO hσ hvalid hends using hjunc
  -- the rest of the pieces
  set rest : Z → Set (Fin k → ℝ) := fun i => K₀ i \ ⋃ q ∈ J, Ωq q
  obtain ⟨U, hU, hUd⟩ := exists_disjoint_opens (K := rest)
    (fun i => (hBc.of_isClosed_subset (hK₀ i).1 fun z hz => ((hK₀ i).2 hz).1).diff
      (isOpen_biUnion hΩq)) fun i j hij => disjoint_left.2 fun z hi hj =>
        hi.2 (mem_biUnion (show z ∈ J from ⟨i, j, hij, hi.1, hj.1⟩) (hqΩ z ⟨i, j, hij, hi.1, hj.1⟩))
  let P : (Fin k → ℝ) → ℝ → Sym2 E := fun z =>
    if hq : ∃ q ∈ J, z ∈ Ωq q then Φ hq.choose z
    else if hi : ∃ i, z ∈ U i then straightPair (g hi.choose) f z
    else fun _ => s(f z, f z)
  have hPq : ∀ q ∈ J, ∀ z ∈ Ωq q, P z = Φ q z := fun q hq z hz => by
    have hex : ∃ q ∈ J, z ∈ Ωq q := ⟨q, hq, hz⟩
    have : hex.choose = q := by_contra fun hne => disjoint_left.1
      (hOsd hex.choose_spec.1 hq hne) (hΩO _ hex.choose_spec.1 hex.choose_spec.2) (hΩO q hq hz)
    simp only [P, dif_pos hex, this]
  have hPi : ∀ z, (∀ q ∈ J, z ∉ Ωq q) → ∀ i, z ∈ U i → P z = straightPair (g i) f z :=
    fun z hz i hi => by
    have hn : ¬∃ q ∈ J, z ∈ Ωq q := fun ⟨q, hq, h'⟩ => hz q hq h'
    have hex : ∃ i, z ∈ U i := ⟨i, hi⟩
    have : hex.choose = i := by_contra fun hne =>
      disjoint_left.1 (hUd _ _ hne) hex.choose_spec hi
    simp only [P, dif_neg hn, dif_pos hex, this]
  have hgood : ∀ y ∈ B, IsPushOffAt W.space X C.space B f P y ∧
      ∀ᶠ z in 𝓝[C.space] y, z ∉ B → HasPairs W.space X f C.space P z := by
    intro y hy
    by_cases hyJ : ∃ q ∈ J, y ∈ Ωq q
    · obtain ⟨q, hq, hyq⟩ := hyJ
      refine hvalid q hq y ⟨hy, hyq⟩ P 1 one_pos ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hΩq q hq).mem_nhds hyq)] with z hz s _
      rw [hPq q hq z hz]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hK₀cov hy)
      have hyrest : y ∈ rest i := ⟨hi, by simpa using hyJ⟩
      obtain ⟨ε, hε, hεσ⟩ : ∃ ε > (0 : ℝ), ∀ q ∈ J, ε ≤ σ q := by
        obtain ⟨ε, h1, hε⟩ := ((hJ.eventually_all.2 fun q hq =>
          (Ioc_mem_nhdsGT (hσ q hq) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (σ q))).and
            self_mem_nhdsWithin).exists
        exact ⟨ε, hε, fun q hq => (h1 q hq).2⟩
      have hev : ∀ᶠ z in 𝓝[C.space] y, ∀ q ∈ J, z ∈ Ωq q → ∀ s ∈ Ioc 0 ε,
          Φ q z s = straightPair (g i) f z s := by
        refine hJ.eventually_all.2 fun q hq => ?_
        by_cases hcl : y ∈ closure (Ωq q ∩ C.space)
        · refine (hends q hq y ⟨hy, hcl⟩ (fun h' => hyJ ⟨q, hq, h'⟩) i hi).mono
            fun z hz _ s hs => hz s ⟨hs.1, hs.2.trans (hεσ q hq)⟩
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl),
            self_mem_nhdsWithin] with z hz hzC hzq
          exact (hz (subset_closure (show z ∈ Ωq q ∩ C.space from ⟨hzq, hzC⟩))).elim
      refine (hc' i).pushOff_straight h hBc.isClosed ((hKN i).2 hi).2 hy
        (inter_mem hev (mem_nhdsWithin_of_mem_nhds ((hU i).1.mem_nhds ((hU i).2 hyrest)))) hε
        fun z hz s hs => ?_
      by_cases hzq : ∃ q ∈ J, z ∈ Ωq q
      · obtain ⟨q, hq, hzq⟩ := hzq
        rw [hPq q hq z hzq]
        exact hz.1 q hq hzq s hs
      · rw [hPi z (fun q hq h' => hzq ⟨q, hq, h'⟩) i hz.2]
  choose! Uy hUy hyUy hUyP using fun y hy => mem_nhdsWithin.1 (hgood y hy).2
  exact ⟨P, ⋃ y ∈ B, Uy y, isOpen_biUnion hUy, fun y hy => mem_biUnion hy (hyUy y hy),
    fun y hy => (hgood y hy).1, fun z hz hzB => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz.2
      exact hUyP y hy ⟨hzy, hz.1⟩ hzB⟩

end HandleCalculus.LineField

end
