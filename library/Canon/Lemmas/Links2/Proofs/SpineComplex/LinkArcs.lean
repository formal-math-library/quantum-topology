/-
The links of the vertices of a spine complex as graphs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Lemmas.Links2.Proofs.SpineComplex.ModelArcs

/-!
# The links of a spine complex

A finite set of edges of a complex that is a subdivided circle, theta graph or tetrahedral graph
covers the drawing of that graph.

## Main results

* `Published2.Links.SpineComplex.exists_drawing_of_cells`: arcs with the right ends make a drawing.
* `Published2.Links.SpineComplex.exists_drawing_circle`, `exists_drawing_theta`,
  `exists_drawing_tetrahedral`: the three forms of a link.
-/

noncomputable section

open Set Geometry
open Canon Canon.GluingSpines Canon.Ends Canon.TriangleSurface

namespace Published2.Links.SpineComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arcs with the right ends that meet only in their ends are a drawing of a graph, with piecewise
affine arcs. -/
theorem exists_drawing_of_cells {V I : Type*} {ends : I → V × V} {p : V → E}
    (hp : Function.Injective p) (hne : ∀ i, (ends i).1 ≠ (ends i).2) {A : I → Set E}
    (hA : ∀ i, IsPLCell 0 (A i) {p (ends i).1, p (ends i).2})
    (hmeet : ∀ i j, i ≠ j → A i ∩ A j ⊆ {p (ends i).1, p (ends i).2}) :
    ∃ γ : I → ℝ → E, IsDrawing ends p γ ∧ (∀ i, γ i '' Icc (-1) 1 = A i) ∧
      ∀ i, IsPiecewiseAffineOn (γ i) (Icc (-1) 1) := by
  choose j hj h1 h2 using fun i ↦ exists_arc_parametrisation (hA i) (b := p (ends i).2) (by simp)
  have hball : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → (fun _ : Fin 1 ↦ u) ∈ Canon.plBall 1 :=
    fun hu _ ↦ abs_le.2 hu
  have hstart : ∀ i, j i (fun _ ↦ -1) = p (ends i).1 := fun i ↦ by
    have : p (ends i).1 ∈ ({j i (fun _ ↦ -1), p (ends i).2} : Set E) := h2 i ▸ by simp
    exact (this.resolve_right fun h ↦ hne i (hp h)).symm
  have hinj : ∀ i, InjOn (fun u : ℝ ↦ j i fun _ ↦ u) (Icc (-1) 1) := fun i u hu v hv h ↦
    congrFun ((hj i).bijOn.injOn (hball hu) (hball hv) h) 0
  have hPL : ∀ i, IsPiecewiseAffineOn (fun u : ℝ ↦ j i fun _ ↦ u) (Icc (-1) 1) := fun i ↦
    (hj i).isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ .id ℝ ℝ).toContinuousAffineMap _).congr
        fun _ _ ↦ rfl) fun u hu ↦ hball hu
  refine ⟨fun i u ↦ j i fun _ ↦ u, ⟨hp, fun i ↦ ?_, hinj, hstart, h1,
    fun i k hik u hu v hv h ↦ ?_⟩, fun i ↦ ?_, hPL⟩
  · exact (hPL i).1
  · have hu' : j i (fun _ ↦ u) ∈ A i ∩ A k :=
      ⟨(hj i).bijOn.mapsTo (hball hu), h ▸ (hj k).bijOn.mapsTo (hball hv)⟩
    rcases hmeet i k hik hu' with h' | h'
    · exact Or.inl (hinj i hu (by simp) (h'.trans (hstart i).symm))
    · exact Or.inr (hinj i hu (by simp) (h'.trans (h1 i).symm))
  · refine Subset.antisymm (image_subset_iff.2 fun u hu ↦ (hj i).bijOn.mapsTo (hball hu))
      fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := (hj i).bijOn.surjOn hx
    exact ⟨y 0, abs_le.1 (hy 0), congrArg (j i) (funext fun k ↦ by rw [Fin.fin_one_eq_zero k])⟩

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {Γ : Finset (Finset E)} {n : ℕ}

/-- The space covered by some edges. -/
def edgeSpace (Z : Finset (Finset E)) : Set E := ⋃ e ∈ Z, convexHull ℝ (e : Set E)

/-- Two edges of a complex meet in a common vertex at most. -/
theorem exists_vertex_of_mem {e f : Finset E} (he : e ∈ K.faces) (hf : f ∈ K.faces)
    (he2 : e.card = 2) (hf2 : f.card = 2) (hne : e ≠ f) {x : E} (hx : x ∈ convexHull ℝ (e : Set E))
    (hx' : x ∈ convexHull ℝ (f : Set E)) : x ∈ e ∧ x ∈ f := by
  have h := K.inter_subset_convexHull he hf ⟨hx, hx'⟩
  rw [← Finset.coe_inter] at h
  have hlt : (e ∩ f).card < 2 := by
    refine lt_of_le_of_ne (he2 ▸ Finset.card_le_card Finset.inter_subset_left) fun h2 ↦ hne ?_
    rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left (he2.trans h2.symm).le]
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hf2.trans h2.symm).le
  have hpos : (e ∩ f).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.coe_empty, convexHull_empty] at h
    exact h
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (e ∩ f).card = 1 by
    have := hpos.card_pos
    omega)
  rw [hz, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at h
  exact Finset.mem_inter.1 (h ▸ hz ▸ Finset.mem_singleton_self z)

/-! ### Arcs between branch vertices -/

open Classical in
/-- The edges of the arc of an edge. -/
def arcEdges (Γ : Finset (Finset E)) (d : Finset E) : Finset (Finset E) :=
  Γ.filter (ArcLinked Γ d)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_arcEdges {d e : Finset E} : e ∈ arcEdges Γ d ↔ e ∈ Γ ∧ ArcLinked Γ d e := by
  classical
  exact Finset.mem_filter

variable (hΓ : ∀ e ∈ Γ, e ∈ K.faces) (h : IsSpineLink Γ n)
include hΓ h

/-- The arc of an edge is an arc between its two ends. -/
theorem isPLCell_arcEdges (hn : n ≠ 0) {d : Finset E} (hd : d ∈ Γ) :
    IsPLCell 0 (edgeSpace (arcEdges Γ d)) (arcEnds Γ d) := by
  have hbranch : ∀ w ∈ branchVertices Γ, ((arcEdges Γ d).filter (w ∈ ·)).card ≤ 1 := fun w hw ↦ by
    refine Finset.card_le_one.2 fun e he f hf ↦ ?_
    obtain ⟨he, hwe⟩ := Finset.mem_filter.1 he
    obtain ⟨hf, hwf⟩ := Finset.mem_filter.1 hf
    exact h.eq_of_linked_at hn hw (mem_arcEdges.1 he).1 hwe hwf
      ((ArcLinked.symm (mem_arcEdges.1 he).2).trans (mem_arcEdges.1 hf).2)
  have hinner : ∀ w ∉ branchVertices Γ, ∀ e ∈ arcEdges Γ d, w ∈ e →
      (arcEdges Γ d).filter (w ∈ ·) = Γ.filter (w ∈ ·) := fun w hw e he hwe ↦ by
    ext f
    simp only [Finset.mem_filter, mem_arcEdges]
    exact ⟨fun hf ↦ ⟨hf.1.1, hf.2⟩, fun hf ↦ ⟨⟨hf.1, (mem_arcEdges.1 he).2.tail
      ⟨(mem_arcEdges.1 he).1, hf.1, w, hwe, hf.2,
        degree_eq_two_of_notMem_branch hf.1 hf.2 hw⟩⟩, hf.2⟩⟩
  have hset : {w | ((arcEdges Γ d).filter (w ∈ ·)).card = 1} = arcEnds Γ d := by
    ext w
    constructor
    · intro hw
      obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < ((arcEdges Γ d).filter (w ∈ ·)).card by
        rw [show ((arcEdges Γ d).filter (w ∈ ·)).card = 1 from hw]; exact one_pos)
      obtain ⟨he, hwe⟩ := Finset.mem_filter.1 he
      refine ⟨by_contra fun hb ↦ ?_, e, (mem_arcEdges.1 he).2, hwe⟩
      have h1 : ((arcEdges Γ d).filter (w ∈ ·)).card = 1 := hw
      rw [hinner w hb e he hwe, degree_eq_two_of_notMem_branch (mem_arcEdges.1 he).1 hwe hb] at h1
      omega
    · rintro ⟨hb, e, hde, hwe⟩
      refine le_antisymm (hbranch w hb) (Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨?_, hwe⟩⟩)
      exact mem_arcEdges.2 ⟨ArcLinked.mem hde hd, hde⟩
  obtain ⟨a, b, -, hab⟩ := h.ends hn d hd
  have ha : a ∈ arcEnds Γ d := by simp [hab]
  obtain ⟨-, f, hdf, haf⟩ := ha
  rw [← hset, edgeSpace]
  refine isPLCell_of_path (K := K) (a := a)
    (fun e he ↦ ⟨hΓ e (mem_arcEdges.1 he).1, h.card_eq e (mem_arcEdges.1 he).1⟩) (fun w ↦ ?_)
    (show a ∈ {w | ((arcEdges Γ d).filter (w ∈ ·)).card = 1} from hset ▸ by simp [hab])
    fun e he w hwe ↦ ?_
  · by_cases hb : w ∈ branchVertices Γ
    · exact (hbranch w hb).trans one_le_two
    · rcases ((arcEdges Γ d).filter (w ∈ ·)).eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · simp [h0]
      · obtain ⟨he, hwe⟩ := Finset.mem_filter.1 he
        rw [hinner w hb e he hwe, degree_eq_two_of_notMem_branch (mem_arcEdges.1 he).1 hwe hb]
  · have hfe : ArcLinked Γ f e := (ArcLinked.symm hdf).trans (mem_arcEdges.1 he).2
    clear he
    induction hfe generalizing w with
    | refl => exact .single ⟨f, mem_arcEdges.2 ⟨ArcLinked.mem hdf hd, hdf⟩, haf, hwe⟩
    | @tail x y hfx hxy ih =>
      obtain ⟨z, hzx, hzy, -⟩ := hxy.2.2
      exact (ih z hzx).tail ⟨y, mem_arcEdges.2 ⟨hxy.2.1, hdf.trans (hfx.tail hxy)⟩, hzy, hwe⟩

/-- Two arcs meet in ends of theirs only. -/
theorem inter_arcEdges_subset {d d' : Finset E} (hdd : ¬ ArcLinked Γ d d') :
    edgeSpace (arcEdges Γ d) ∩ edgeSpace (arcEdges Γ d') ⊆ arcEnds Γ d := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx'
  obtain ⟨he, hde⟩ := mem_arcEdges.1 he
  obtain ⟨hf, hdf⟩ := mem_arcEdges.1 hf
  obtain ⟨h1, h2⟩ := exists_vertex_of_mem (hΓ e he) (hΓ f hf) (h.card_eq e he) (h.card_eq f hf)
    (fun hef ↦ hdd (hde.trans (hef ▸ ArcLinked.symm hdf))) hxe hxf
  refine ⟨by_contra fun hb ↦ hdd ((hde.tail ⟨he, hf, x, h1, h2, ?_⟩).trans (ArcLinked.symm hdf)),
    e, hde, h1⟩
  exact degree_eq_two_of_notMem_branch he h1 hb

/-- A subdivided circle covers the drawing of two arcs with the same ends. -/
theorem exists_drawing_circle (hn : n = 0) :
    ∃ (p : Fin 2 → E) (γ : Fin 2 → ℝ → E),
      IsDrawing (fun _ : Fin 2 ↦ ((0, 1) : Fin 2 × Fin 2)) p γ ∧
        edgeSpace Γ = ⋃ k, γ k '' Icc (-1) 1 ∧ ∀ k, IsPiecewiseAffineOn (γ k) (Icc (-1) 1) := by
  obtain ⟨e, he⟩ := h.nonempty
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (h.card_eq e he)
  have hdeg : ∀ w, ∀ f ∈ Γ, w ∈ f → (Γ.filter (w ∈ ·)).card = 2 := fun w f hf hwf ↦
    degree_eq_two_of_notMem_branch hf hwf fun hb ↦ by
      have := Finset.card_pos.2 ⟨w, hb⟩
      rw [h.card_branch, hn] at this
      omega
  set Z := Γ.erase {a, b} with hZ
  have hfil : ∀ w, Z.filter (w ∈ ·) = (Γ.filter (w ∈ ·)).erase {a, b} := fun w ↦
    Finset.filter_erase _ _ _
  have hle : ∀ w, (Γ.filter (w ∈ ·)).card ≤ 2 := fun w ↦ by
    rcases (Γ.filter (w ∈ ·)).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
    · simp [h0]
    · obtain ⟨hf, hwf⟩ := Finset.mem_filter.1 hf
      exact (hdeg w f hf hwf).le
  have hend : ∀ w ∈ ({a, b} : Finset E), (Z.filter (w ∈ ·)).card = 1 := fun w hw ↦ by
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨he, hw⟩), hdeg w _ he hw]
  have hinner : ∀ w ∉ ({a, b} : Finset E), (Z.filter (w ∈ ·)).card ≠ 1 := fun w hw h1 ↦ by
    have hni : ({a, b} : Finset E) ∉ Γ.filter (w ∈ ·) := fun h' ↦ hw (Finset.mem_filter.1 h').2
    rw [hfil, Finset.erase_eq_of_notMem hni] at h1
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (show 0 < (Γ.filter (w ∈ ·)).card by omega)
    obtain ⟨hf, hwf⟩ := Finset.mem_filter.1 hf
    have := hdeg w f hf hwf
    omega
  have hZle : ∀ w, (Z.filter (w ∈ ·)).card ≤ 2 := fun w ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hle w)
  obtain ⟨w, ⟨hwa, hw1, hw⟩, -⟩ := existsUnique_other_end
    (fun f hf ↦ h.card_eq f (Finset.mem_of_mem_erase hf)) hZle (hend a (by simp))
  have hab' : Relation.ReflTransGen (EdgeLinked Z) a b := by
    have : w ∈ ({a, b} : Finset E) := by_contra fun h' ↦ hinner w h' hw1
    rcases Finset.mem_insert.1 this with h' | h'
    · exact absurd h' hwa
    · rwa [Finset.mem_singleton.1 h'] at hw
  have hreach : ∀ f ∈ Γ, ∀ w ∈ f, Relation.ReflTransGen (EdgeLinked Z) a w := by
    intro f hf
    have := h.connected _ he f hf
    induction this with
    | refl =>
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | h'
      · exact .refl
      · exact Finset.mem_singleton.1 h' ▸ hab'
    | @tail x y _ hxy ih =>
      intro w hw
      by_cases hy : y = {a, b}
      · subst hy
        rcases Finset.mem_insert.1 hw with rfl | h'
        · exact .refl
        · exact Finset.mem_singleton.1 h' ▸ hab'
      · obtain ⟨hx, hy', z, hz⟩ := hxy
        obtain ⟨hzx, hzy⟩ := Finset.mem_inter.1 hz
        exact (ih hx z hzx).tail ⟨y, Finset.mem_erase.2 ⟨hy, hy'⟩, hzy, hw⟩
  have hcell : IsPLCell 0 (edgeSpace Z) {a, b} := by
    have := isPLCell_of_path (K := K) (a := a) (Z := Z)
      (fun f hf ↦ ⟨hΓ f (Finset.mem_of_mem_erase hf), h.card_eq f (Finset.mem_of_mem_erase hf)⟩)
      hZle (hend a (by simp)) fun f hf ↦ hreach f (Finset.mem_of_mem_erase hf)
    rwa [show {w | (Z.filter (w ∈ ·)).card = 1} = ({a, b} : Set E) from Set.ext fun w ↦
      ⟨fun hw ↦ by_contra fun h' ↦ hinner w (by simpa using h') hw,
        fun hw ↦ hend w (by simpa using hw)⟩] at this
  have hseg : convexHull ℝ (({a, b} : Finset E) : Set E) = segment ℝ a b := by
    rw [Finset.coe_pair, convexHull_pair]
  have hmeet : segment ℝ a b ∩ edgeSpace Z ⊆ {a, b} := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 hx'
    obtain ⟨hne, hf⟩ := Finset.mem_erase.1 hf
    have := (exists_vertex_of_mem (hΓ _ he) (hΓ f hf) (h.card_eq _ he) (h.card_eq f hf) hne.symm
      (hseg ▸ hx) hxf).1
    simpa using this
  obtain ⟨γ, hγ, hγA, hPL⟩ := exists_drawing_of_cells (I := Fin 2) (V := Fin 2)
    (ends := fun _ ↦ (0, 1)) (p := ![a, b])
    (A := ![segment ℝ a b, edgeSpace Z])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (fun _ ↦ by simp)
    (fun k ↦ by
      fin_cases k
      · exact isPLCell_segment hab
      · exact hcell)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hmeet
      · exact (inter_comm _ _).subset.trans hmeet
      · exact absurd rfl hij
  refine ⟨_, γ, hγ, ?_, hPL⟩
  simp only [hγA]
  rw [edgeSpace, ← Finset.insert_erase he, Finset.set_biUnion_insert, hseg]
  ext x
  simp [edgeSpace, hZ, Fin.exists_fin_two]

/-- A subdivided theta graph covers the drawing of a theta graph. -/
theorem exists_drawing_theta (hn : n = 2) :
    ∃ (p : Fin 2 → E) (γ : Fin 3 → ℝ → E),
      IsDrawing (fun _ : Fin 3 ↦ ((0, 1) : Fin 2 × Fin 2)) p γ ∧
        edgeSpace Γ = ⋃ k, γ k '' Icc (-1) 1 ∧ ∀ k, IsPiecewiseAffineOn (γ k) (Icc (-1) 1) := by
  obtain ⟨a, b, hab, hbr⟩ := Finset.card_eq_two.1 (h.card_branch.trans hn)
  have ha : a ∈ branchVertices Γ := by simp [hbr]
  let d := (Finset.equivFinOfCardEq (h.branch_three a ha)).symm
  have hd : ∀ k, (d k).1 ∈ Γ ∧ a ∈ (d k).1 := fun k ↦ Finset.mem_filter.1 (d k).2
  have hends : ∀ e ∈ Γ, arcEnds Γ e = {a, b} := fun e he ↦ by
    rw [h.arcEnds_eq_branch hn he, hbr, Finset.coe_pair]
  obtain ⟨γ, hγ, hγA, hPL⟩ := exists_drawing_of_cells (I := Fin 3) (V := Fin 2)
    (ends := fun _ ↦ (0, 1)) (p := ![a, b])
    (A := fun k ↦ edgeSpace (arcEdges Γ (d k).1))
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) (fun _ ↦ by simp)
    (fun k ↦ by simpa [hends _ (hd k).1] using isPLCell_arcEdges hΓ h (by omega) (hd k).1)
    fun i j hij ↦ by
      have := inter_arcEdges_subset hΓ h (d := (d i).1) (d' := (d j).1) fun hl ↦ hij
        (d.injective (Subtype.ext (h.eq_of_linked_at (by omega) ha (hd i).1 (hd i).2 (hd j).2 hl)))
      simpa [hends _ (hd i).1] using this
  refine ⟨_, γ, hγ, ?_, hPL⟩
  simp only [hγA]
  refine Subset.antisymm (iUnion₂_subset fun e he x hx ↦ ?_)
    (iUnion_subset fun k ↦ biUnion_subset_biUnion_left fun e he ↦ (mem_arcEdges.1 he).1)
  obtain ⟨f, ⟨haf, hef⟩, -⟩ := h.existsUnique_edge_at hn ha he
  refine mem_iUnion.2 ⟨d.symm ⟨f, Finset.mem_filter.2 ⟨hef.mem he, haf⟩⟩,
    mem_biUnion (x := e) ?_ hx⟩
  rw [Equiv.apply_symm_apply]
  exact mem_arcEdges.2 ⟨he, ArcLinked.symm hef⟩

/-- A subdivided tetrahedral graph covers the drawing of the graph of the edges of a
tetrahedron. -/
theorem exists_drawing_tetrahedral (hn : n = 4) :
    ∃ (p : Fin 4 → E) (γ : {i : Fin 4 × Fin 4 // i.1 < i.2} → ℝ → E),
      IsDrawing (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} ↦ i.1) p γ ∧
        edgeSpace Γ = ⋃ k, γ k '' Icc (-1) 1 ∧ ∀ k, IsPiecewiseAffineOn (γ k) (Icc (-1) 1) := by
  let p := (Finset.equivFinOfCardEq (h.card_branch.trans hn)).symm
  have hp : Function.Injective fun i ↦ (p i).1 := Subtype.val_injective.comp p.injective
  choose d hdΓ hd using fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} ↦
    h.joined (p i.1.1).1 (p i.1.1).2 (p i.1.2).1 (p i.1.2).2 (hp.ne i.2.ne)
  obtain ⟨γ, hγ, hγA, hPL⟩ := exists_drawing_of_cells (V := Fin 4)
    (ends := fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} ↦ i.1)
    (A := fun k ↦ edgeSpace (arcEdges Γ (d k))) hp (fun i ↦ i.2.ne)
    (fun k ↦ hd k ▸ isPLCell_arcEdges hΓ h (by omega) (hdΓ k)) fun i j hij ↦ by
      have := inter_arcEdges_subset hΓ h (d := d i) (d' := d j) fun hl ↦ hij ?_
      · rwa [hd i] at this
      have he := hl.arcEnds_eq
      rw [hd, hd, Set.pair_eq_pair_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (hp h1).symm (hp h2).symm)
      · have h1 := hp h1
        have h2 := hp h2
        have := i.2
        have := j.2
        omega
  refine ⟨_, γ, hγ, ?_, hPL⟩
  simp only [hγA]
  refine Subset.antisymm (iUnion₂_subset fun e he x hx ↦ ?_)
    (iUnion_subset fun k ↦ biUnion_subset_biUnion_left fun e he ↦ (mem_arcEdges.1 he).1)
  obtain ⟨a, b, hab, hends⟩ := h.ends (by omega) e he
  have ha : a ∈ branchVertices Γ := (show a ∈ arcEnds Γ e by simp [hends]).1
  have hb : b ∈ branchVertices Γ := (show b ∈ arcEnds Γ e by simp [hends]).1
  obtain ⟨i, hi⟩ := p.surjective ⟨a, ha⟩
  obtain ⟨j, hj⟩ := p.surjective ⟨b, hb⟩
  have hi' : (p i).1 = a := congrArg Subtype.val hi
  have hj' : (p j).1 = b := congrArg Subtype.val hj
  obtain ⟨k, hk⟩ : ∃ k, arcEnds Γ (d k) = arcEnds Γ e := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ⟨⟨(i, j), hij⟩, by rw [hd, hi', hj', hends]⟩
    · exact absurd (hi'.symm.trans (hij ▸ hj')) hab
    · exact ⟨⟨(j, i), hij⟩, by rw [hd, hi', hj', hends, Set.pair_comm]⟩
  exact mem_iUnion.2 ⟨k, mem_biUnion (x := e)
    (mem_arcEdges.2 ⟨he, h.linked_of_arcEnds_eq hn (hdΓ k) he hk⟩) hx⟩

end Published2.Links.SpineComplex

end
