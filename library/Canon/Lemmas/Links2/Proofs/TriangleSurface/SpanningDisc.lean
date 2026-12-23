import Canon.Lemmas.Links2.PiecewiseLinear.FiniteRealisation
import Canon.Lemmas.Links2.Proofs.TriangleSurface.BoundaryComplex
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Manifold
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Canon.Published2.SpanningDisc

/-!
# Discs of triangles that span a closed polygon

In the proofs a spanning disc of a closed polygon is a finite set of triangles on abstract vertices,
placed in a real vector space by a map of the vertices.  The triangles are embedded and connected,
no edge lies in three of them, they have no first homology modulo 2, and the edges of the polygon
are those in a single triangle.  The official notion `Published2.IsSpanningDisc` is for simplicial
complexes that are piecewise linear discs.

## Main results

* `Published2.Links.TriangleSurface.isSpanningDisc_iff`: the triangles that span a closed polygon in
  the sense of the proofs are those of the official spanning discs.
* `Published2.Links.TriangleSurface.isSpanningDisc_iff_exists`: all official spanning discs arise in
  this way.
-/

open Set Geometry Geometry.SimplicialComplex Canon.TriangleSurface

namespace Published2.Links.TriangleSurface

variable {α E : Type*} [DecidableEq α] [DecidableEq E] [AddCommGroup E] [Module ℝ E]
  {T : Finset (Finset α)} {x : α → E} {m : ℕ}

omit [DecidableEq α] in
private theorem finite_faces_complex (T : Finset (Finset α)) : (complex T).faces.Finite :=
  (T.finite_toSet.biUnion fun t _ => t.powerset.finite_toSet).subset fun _ ⟨_, t, ht, hs⟩ =>
    mem_iUnion₂.2 ⟨t, ht, Finset.mem_powerset.2 hs⟩

/-- Triangles are embedded by a map of their vertices exactly when it is one-to-one on the vertices
and the images of the triangles and of their faces form a simplicial complex. -/
theorem isEmbedded_iff : Canon.PLDisc.IsEmbedded T x ↔
    (∀ t ∈ T, t.card = 3) ∧ InjOn x (vertices T) ∧
      ∃ D : SimplicialComplex ℝ E, D.faces = (fun s => s.image x) '' (complex T).faces := by
  constructor
  · intro h
    have hinj : InjOn (Finsupp.linearCombination ℝ x) (onFinsupp (𝕜 := ℝ) (complex T)).space := by
      have key : ∀ y ∈ (onFinsupp (𝕜 := ℝ) (complex T)).space, ∃ t ∈ T,
          Canon.PLDisc.IsWeight t y ∧ Finsupp.linearCombination ℝ x y = ∑ v ∈ t, y v • x v := by
        intro y hy
        obtain ⟨s, ⟨-, t, ht, hst⟩, h0, h1, hs⟩ := (mem_space_onFinsupp _ _).1 hy
        obtain ⟨hw, -⟩ := Canon.PLDisc.IsWeight.mono (x := x) ⟨h0, hs, h1⟩ hst
        refine ⟨t, ht, hw, ?_⟩
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_of_support_subset _ (fun v hv => by
          by_contra hvt
          exact Finsupp.mem_support_iff.1 hv (hw.eq_zero v hvt)) _ fun _ _ => zero_smul _ _
      intro y hy z hz hyz
      obtain ⟨s, hs, hw, e⟩ := key y hy
      obtain ⟨t, ht, hw', e'⟩ := key z hz
      exact DFunLike.coe_injective (h.weight_eq hs ht hw hw' (e.symm.trans (hyz.trans e')))
    refine ⟨h.card_eq, h.injOn, (onFinsupp (𝕜 := ℝ) (complex T)).imageOfInjOn _ hinj, ?_⟩
    refine (image_image _ _ _).trans (image_congr fun s _ => ?_)
    simp [Finset.image_image, Function.comp_def]
  · rintro ⟨h3, hx, D, hD⟩
    have hT : ∀ t ∈ T, t.image x ∈ D.faces := fun t ht => hD ▸ mem_image_of_mem _
      ⟨Finset.card_pos.1 (by rw [h3 t ht]; norm_num), t, ht, subset_rfl⟩
    have hxt : ∀ t ∈ T, (t : Set α) ⊆ vertices T := fun t ht v hv => mem_vertices.2 ⟨t, ht, hv⟩
    refine ⟨h3, fun t ht => ?_, fun s hs t ht => ?_⟩
    · exact (D.indep (hT t ht)).comp_embedding ⟨fun v : t => ⟨x v, Finset.mem_image_of_mem x v.2⟩,
        fun v w h => Subtype.ext (hx (hxt t ht v.2) (hxt t ht w.2) (congrArg Subtype.val h))⟩
    · have h := D.inter_subset_convexHull (hT s hs) (hT t ht)
      rwa [Finset.coe_image, Finset.coe_image, ← hx.image_inter (hxt s hs) (hxt t ht),
        ← Finset.coe_inter] at h

omit [AddCommGroup E] [Module ℝ E] in
/-- Let `p 0, …, p m = p 0` be a closed polygon with at least three different vertices. Its edges
are those that lie in a single triangle exactly when it is the official boundary cycle of the
complex of the triangles. -/
theorem boundary_image_iff (h3 : ∀ t ∈ T, t.card = 3) (hx : InjOn x (vertices T)) {p : ℕ → E}
    (hm : 3 ≤ m) (hp : p m = p 0) (hinj : InjOn p (Iio m)) {K : PreAbstractSimplicialComplex E}
    (hK : K.faces = (fun s => s.image x) '' (complex T).faces) :
    (fun e : Finset α => x '' (e : Set α)) '' (boundary T : Set (Finset α)) =
        (fun i => ({p i, p (i + 1)} : Set E)) '' Iio m ↔
      Pseudomanifold.IsBoundaryCycle K fun i : ZMod m => p i.val := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hxt : ∀ t ∈ T, (t : Set α) ⊆ vertices T := fun t ht v hv => mem_vertices.2 ⟨t, ht, hv⟩
  have h3' : ∀ t ∈ T.image (Finset.image x), t.card = 3 := by
    simp only [Finset.forall_mem_image]
    exact fun t ht => (Finset.card_image_of_injOn (hx.mono (hxt t ht))).trans (h3 t ht)
  obtain rfl : K = complex (T.image (Finset.image x)) := by
    refine PreAbstractSimplicialComplex.ext (hK.trans (Set.ext fun s => ⟨?_, ?_⟩))
    · rintro ⟨s, ⟨hs, t, ht, hst⟩, rfl⟩
      exact ⟨hs.image x, _, Finset.mem_image_of_mem _ ht, Finset.image_subset_image hst⟩
    · rintro ⟨hs, t', ht', hst⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨u, hut, rfl⟩ := Finset.subset_image_iff.1 hst
      exact ⟨u, ⟨Finset.image_nonempty.1 hs, t, ht, hut⟩, rfl⟩
  have hsucc : ∀ i : ZMod m, p (i + 1).val = p (i.val + 1) := fun i => by
    rw [ZMod.val_add, ZMod.val_one]
    rcases (show i.val + 1 ≤ m from i.val_lt).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [h, Nat.mod_self, hp]
  have hedge : ∀ S : Set E, S ∈ (fun i => ({p i, p (i + 1)} : Set E)) '' Iio m ↔
      ∃ i : ZMod m, S = {p i.val, p (i + 1).val} := fun S => by
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hsucc, ZMod.val_natCast_of_lt hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.val_lt, by rw [hsucc]⟩
  have hbd : ∀ e : Finset E, e ∈ Pseudomanifold.boundary (complex (T.image (Finset.image x))) 2 ∧
      e.card = 2 ↔ (e : Set E) ∈ (fun f : Finset α => x '' (f : Set α)) '' boundary T := by
    intro e
    have h2 : e ∈ boundary (T.image (Finset.image x)) → e.card = 2 := fun he =>
      (mem_edges.1 (mem_boundary.1 he).1).1
    rw [and_congr_left fun he => mem_boundary_complex_iff h3' he, and_iff_left_of_imp h2,
      boundary_image hx, Finset.mem_image]
    exact exists_congr fun f => and_congr_right fun _ => by
      rw [← Finset.coe_inj, Finset.coe_image]
  constructor
  · refine fun h => ⟨hm, fun i j hij => ZMod.val_injective m (hinj i.val_lt j.val_lt hij),
      fun e => ?_⟩
    rw [hbd, h, hedge]
  · rintro ⟨-, -, h⟩
    ext S
    rw [hedge]
    constructor
    · rintro ⟨e, he, rfl⟩
      simpa only [Finset.coe_image] using
        (h (e.image x)).1 ((hbd _).2 ⟨e, he, Finset.coe_image.symm⟩)
    · rintro ⟨i, rfl⟩
      rw [← Finset.coe_pair, ← hbd, h]
      exact ⟨i, Finset.coe_pair⟩

/-- **Spanning discs.** Let `p 0, …, p m = p 0` be a closed polygon with at least three different
vertices. The triangles `T`, placed by the map `x` of their vertices, span it in the sense of the
proofs exactly when `x` is one-to-one on the vertices and the images of the triangles and of their
faces are the simplices of an official spanning disc of the polygon. -/
theorem isSpanningDisc_iff {p : ℕ → E} (hm : 3 ≤ m) (hp : p m = p 0) (hinj : InjOn p (Iio m)) :
    Canon.PLDisc.IsSpanningDisc T x m p ↔ (∀ t ∈ T, t.card = 3) ∧ InjOn x (vertices T) ∧
      ∃ D : SimplicialComplex ℝ E, D.faces = (fun s => s.image x) '' (complex T).faces ∧
        IsSpanningDisc D fun i : ZMod m => p i.val := by
  have hball : ∀ D : SimplicialComplex ℝ E, (∀ t ∈ T, t.card = 3) → InjOn x (vertices T) →
      D.faces = (fun s => s.image x) '' (complex T).faces →
      (D.IsCombinatorialBall 2 ↔ IsDisc T) := by
    intro D h3 hx hD
    obtain ⟨e⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_image (finite_faces_complex T) x
      D (hx.mono fun v hv => singleton_mem_complex.1 hv) hD
    rw [isDisc_iff, and_iff_right h3]
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  constructor
  · intro h
    obtain ⟨h3, hx, D, hD⟩ := isEmbedded_iff.1 h.toIsEmbedded
    have hb : (boundary T).Nonempty := by
      obtain ⟨e, he, -⟩ := h.boundary_image.ge ⟨0, mem_Iio.2 (by omega), rfl⟩
      exact ⟨e, he⟩
    refine ⟨h3, hx, D, hD, (hball D h3 hx hD).2 ?_,
      (boundary_image_iff h3 hx hm hp hinj hD).1 h.boundary_image⟩
    exact isDisc_of_eulerChar_eq_one h3 h.degree_le h.connected hb
      ((isAcyclic_iff_eulerChar_eq_one h3 h.degree_le h.connected hb).1 h.acyclic)
  · rintro ⟨h3, hx, D, hD, hD2, hc⟩
    have h := (hball D h3 hx hD).1 hD2
    exact ⟨isEmbedded_iff.2 ⟨h3, hx, D, hD⟩, h.degree_le, h.connected,
      (isAcyclic_iff_eulerChar_eq_one h3 h.degree_le h.connected h.boundary_nonempty).2
        h.eulerChar_eq, (boundary_image_iff h3 hx hm hp hinj hD).2 hc⟩

/-- Every simplex of a triangulated disc lies in a triangle. -/
theorem exists_triangle {D : SimplicialComplex ℝ E} (hD : D.IsCombinatorialBall 2) {s : Finset E}
    (hs : s ∈ D.faces) : ∃ t ∈ D.faces, s ⊆ t ∧ t.card = 3 := by
  have hfin : D.faces.Finite := hD.some.isPLMap_toFun.1
  obtain ⟨n, φ, K, hφ, hK⟩ := PreAbstractSimplicialComplex.exists_realisation
    (P := D.toPreAbstractSimplicialComplex) hfin
  have hφs : ∀ s ∈ D.faces, (s : Set E) ⊆ {v | {v} ∈ D.faces} := fun s hs v hv =>
    D.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hKfin : K.faces.Finite := hK ▸ hfin.image _
  have hK2 : K.IsCombinatorialBall 2 := by
    obtain ⟨e⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_image hfin φ K hφ hK
    obtain ⟨e'⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_image hfin id D
      (injOn_id _) (by simp)
    exact hD.map fun f => e.symm.trans (e'.trans f)
  obtain ⟨j, hj, -⟩ := Canon.ShadowRow.isPLCell_of_isCombinatorialBall hKfin hK2
  have h := (Canon.isDisc_topFaces_of_image_eq hKfin hj.isPiecewiseAffineOn hj.bijOn.injOn
    hj.bijOn.image_eq).2.2
  have hsK : s.image φ ∈ simplices (Canon.topFaces hKfin 2) := by
    rw [h, hKfin.mem_toFinset, hK]
    exact mem_image_of_mem _ hs
  obtain ⟨-, t', ht', hst⟩ := mem_simplices.1 hsK
  obtain ⟨ht', h3⟩ := (Canon.mem_topFaces _).1 ht'
  rw [hK] at ht'
  obtain ⟨t, ht, rfl⟩ := ht'
  refine ⟨t, ht, fun v hv => ?_, ?_⟩
  · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hst (Finset.mem_image_of_mem φ hv))
    exact hφ (hφs t ht hw) (hφs s hs hv) hwv ▸ hw
  · rwa [Finset.card_image_of_injOn (hφ.mono (hφs t ht))] at h3

/-- **All spanning discs.** A simplicial complex `D` is an official spanning disc of the closed
polygon `c` exactly when the polygon has at least three vertices, they are different, and `D` is the
complex of a set of triangles that spans the polygon in the sense of the proofs. -/
theorem isSpanningDisc_iff_exists {D : SimplicialComplex ℝ E} {c : ZMod m → E} :
    IsSpanningDisc D c ↔ 3 ≤ m ∧ Function.Injective c ∧ ∃ T : Finset (Finset E),
      D.toPreAbstractSimplicialComplex = complex T ∧
        Canon.PLDisc.IsSpanningDisc T id m fun i : ℕ => c i := by
  have key (hm : 3 ≤ m) (hc : Function.Injective c) (T : Finset (Finset E)) :
      Canon.PLDisc.IsSpanningDisc T id m (fun i : ℕ => c i) ↔ (∀ t ∈ T, t.card = 3) ∧
        ∃ D : SimplicialComplex ℝ E, D.toPreAbstractSimplicialComplex = complex T ∧
          IsSpanningDisc D c := by
    have : NeZero m := ⟨by omega⟩
    rw [isSpanningDisc_iff hm (by simp) fun i hi j hj h => by
      rw [← ZMod.val_natCast_of_lt hi, ← ZMod.val_natCast_of_lt hj, hc h]]
    simp [injOn_id, PreAbstractSimplicialComplex.ext_iff]
  constructor
  · intro h
    have hfin : D.faces.Finite := h.1.some.isPLMap_toFun.1
    let T := hfin.toFinset.filter (·.card = 3)
    have hT : D.toPreAbstractSimplicialComplex = complex T := by
      refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
      · obtain ⟨t, ht, hst, h3⟩ := exists_triangle h.1 hs
        exact ⟨D.nonempty_of_mem_faces hs, t,
          Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ht, h3⟩, hst⟩
      · rintro ⟨hs, t, ht, hst⟩
        exact D.down_closed (hfin.mem_toFinset.1 (Finset.mem_filter.1 ht).1) hst hs
    exact ⟨h.2.1, h.2.2.1, T, hT, (key h.2.1 h.2.2.1 T).2
      ⟨fun t ht => (Finset.mem_filter.1 ht).2, D, hT, h⟩⟩
  · rintro ⟨hm, hc, T, hD, hT⟩
    obtain ⟨-, D', hD', h⟩ := (key hm hc T).1 hT
    obtain rfl : D' = D := SimplicialComplex.ext
      (congrArg PreAbstractSimplicialComplex.faces (hD'.trans hD.symm))
    exact h

end Published2.Links.TriangleSurface
