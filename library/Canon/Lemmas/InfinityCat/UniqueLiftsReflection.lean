import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Extension of sections of discrete left fibrations along reflective inclusions

Let `p : W ⟶ S` have unique lifts from the first vertex, and let `j : L ⟶ K` be a map over `S` such
that every vertex `x` of `K` has an edge `x ⟶ j y` through which the edges from `x` to vertices of
`L` factor.  If `W` has unique lifts ending at a given point along the images of these edges, a map
over `S` from `L` to `W` extends uniquely to `K`.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.existsUnique_of_isInvertibleEdge`: unique lifts with
  given end along invertible edges.
* `InfinityCat.IsDiscreteLeftFibration.existsUnique_extension`: the extension.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

namespace InfinityCat.IsDiscreteLeftFibration

variable {W S K L : SSet.{u}} {p : W ⟶ S} (hp : IsDiscreteLeftFibration p)

include hp

/-- Two edges with the same start over the same edge have the same end. -/
theorem end_eq {w w₁ w₂ : W _⦋0⦌} (f₁ : Edge w w₁) (f₂ : Edge w w₂)
    (h : p.app _ f₁.edge = p.app _ f₂.edge) : w₁ = w₂ := by
  have h' : f₁.edge = f₂.edge := hp.eq_of_app_eq h (by
    rw [vertexOf_zero_one, vertexOf_zero_one, f₁.src_eq, f₂.src_eq])
  rw [← f₁.tgt_eq, ← f₂.tgt_eq, h']

/-- Composable edges have a composite over any composite of their images. -/
theorem exists_composite {x y z : S _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (s : Edge.CompStruct a b c) {w w₁ w₂ : W _⦋0⦌} {f : Edge w w₁} {g : Edge w₁ w₂}
    (hf : p.app _ f.edge = a.edge) (hg : p.app _ g.edge = b.edge) :
    ∃ h : Edge w w₂, p.app _ h.edge = c.edge := by
  have hx : x = p.app _ w := by
    rw [← a.src_eq, ← hf, ← SSet.δ_naturality_apply, f.src_eq]
  have hz : z = p.app _ w₂ := by
    rw [← b.tgt_eq, ← hg, ← SSet.δ_naturality_apply, g.tgt_eq]
  obtain ⟨h, hh, -⟩ := hp.leftFibrations.exists_composite f g (b := c.ofEq hx hz)
    (s.ofEq hf.symm hg.symm rfl)
  exact ⟨h, hh⟩

/-- Edges out of one vertex are joined over any edge that joins their images. -/
theorem exists_comparison {x y z : S _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (s : Edge.CompStruct a b c) {w w₁ w₂ : W _⦋0⦌} {f : Edge w w₁} {h : Edge w w₂}
    (hf : p.app _ f.edge = a.edge) (hh : p.app _ h.edge = c.edge) :
    ∃ g : Edge w₁ w₂, p.app _ g.edge = b.edge := by
  have hy : y = p.app _ w₁ := by
    rw [← a.tgt_eq, ← hf, ← SSet.δ_naturality_apply, f.tgt_eq]
  have hz : z = p.app _ w₂ := by
    rw [← c.tgt_eq, ← hh, ← SSet.δ_naturality_apply, h.tgt_eq]
  obtain ⟨g, hg, -⟩ := hp.leftFibrations.exists_comparison f h (b := b.ofEq hy hz)
    (s.ofEq hf.symm rfl hh.symm)
  exact ⟨g, hg⟩

/-- Every edge has a lift with given start. -/
theorem exists_edge {x y : S _⦋0⦌} (a : Edge x y) {w : W _⦋0⦌} (hw : p.app _ w = x) :
    ∃ (w' : W _⦋0⦌) (f : Edge w w'), p.app _ f.edge = a.edge := by
  obtain ⟨f, ⟨hf, hf₀⟩, -⟩ := hp 1 a.edge w (by rw [vertexOf_zero_one, a.src_eq, hw])
  exact ⟨_, Edge.mk f ((vertexOf_zero_one f).symm.trans hf₀) rfl, hf⟩

/-- Edges over degenerate ones are loops. -/
theorem eq_of_id {x : S _⦋0⦌} {w w' : W _⦋0⦌} (f : Edge w w')
    (hf : p.app _ f.edge = (Edge.id x).edge) : w = w' := by
  have hx : p.app _ w = x := by
    rw [← f.src_eq, SSet.δ_naturality_apply, hf, Edge.src_eq]
  refine hp.end_eq (Edge.id w) f ?_
  rw [hf, ← hx, ← Edge.map_id, Edge.map_edge]

/-- **Invertible edges have unique lifts with given end.** -/
theorem existsUnique_of_isInvertibleEdge {x y : S _⦋0⦌} {a : Edge x y} (ha : IsInvertibleEdge a)
    {w' : W _⦋0⦌} (hw' : p.app _ w' = y) :
    ∃! w : W _⦋0⦌, ∃ f : Edge w w', p.app _ f.edge = a.edge := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := ha
  obtain ⟨w, l', hl⟩ := hp.exists_edge l hw'
  have hw : p.app _ w = x := by
    rw [← l'.tgt_eq, SSet.δ_naturality_apply, hl, l.tgt_eq]
  obtain ⟨w'', f, hf⟩ := hp.exists_edge a hw
  obtain ⟨c, hc⟩ := hp.exists_composite t hl hf
  obtain rfl := hp.eq_of_id c hc
  refine ⟨w, ⟨f, hf⟩, fun w₁ ⟨f₁, h₁⟩ => ?_⟩
  obtain ⟨v, g', hg⟩ := hp.exists_edge g hw'
  obtain ⟨c₁, hc₁⟩ := hp.exists_composite s h₁ hg
  obtain ⟨c₂, hc₂⟩ := hp.exists_composite s hf hg
  exact (hp.eq_of_id c₁ hc₁).trans (hp.eq_of_id c₂ hc₂).symm

/-- Edges with invertible image have unique lifts with given end to a base change. -/
theorem existsUnique_of_isPullback {Y T : SSet.{u}} {g : Y ⟶ W} {q : Y ⟶ T} {r : T ⟶ S}
    (sq : IsPullback g q p r) {x y : T _⦋0⦌} {a : Edge x y} (ha : IsInvertibleEdge (a.map r))
    {w' : Y _⦋0⦌} (hw' : q.app _ w' = y) :
    ∃! w : Y _⦋0⦌, ∃ f : Edge w w', q.app _ f.edge = a.edge := by
  have h : ∀ d, IsPullback (g.app d) (q.app d) (p.app d) (r.app d) := fun d =>
    sq.map ((CategoryTheory.evaluation _ _).obj d)
  simp only [Types.isPullback_iff] at h
  have w : ∀ {d} (z : Y.obj d), p.app _ (g.app _ z) = r.app _ (q.app _ z) := fun z =>
    ConcreteCategory.congr_hom (h _).1 z
  obtain ⟨w₀, ⟨f₀, hf₀⟩, huniq⟩ := hp.existsUnique_of_isInvertibleEdge ha
    (w' := g.app _ w') (by rw [w, hw'])
  obtain ⟨f, hf₁, hf₂⟩ := (h (op ⦋1⦌)).2.2 f₀.edge a.edge hf₀
  have hf : Y.δ 0 f = w' := (h (op ⦋0⦌)).2.1 _ _ ⟨by
    rw [SSet.δ_naturality_apply, hf₁, f₀.tgt_eq], by
    rw [SSet.δ_naturality_apply, hf₂, a.tgt_eq, hw']⟩
  refine ⟨Y.δ 1 f, ⟨Edge.mk f rfl hf, hf₂⟩, fun w₁ ⟨f₁, h₁⟩ => (h (op ⦋0⦌)).2.1 _ _ ⟨?_, ?_⟩⟩
  · refine (huniq _ ⟨f₁.map g, ?_⟩).trans ?_
    · rw [Edge.map_edge, w, h₁, Edge.map_edge]
    · rw [SSet.δ_naturality_apply, hf₁, f₀.src_eq]
  · rw [SSet.δ_naturality_apply, hf₂, ← h₁, ← SSet.δ_naturality_apply, f₁.src_eq]

/-- **Extension along a reflective inclusion.** -/
theorem existsUnique_extension [Quasicategory K] {j : L ⟶ K} {b : K ⟶ S}
    (h : ∀ x : K _⦋0⦌, ∃ (y : L _⦋0⦌) (e : Edge x (j.app _ y)),
      (∀ (z : L _⦋0⦌) (a : Edge x (j.app _ z)),
        ∃ g : Edge y z, Nonempty (Edge.CompStruct e (g.map j) a)) ∧
      ∀ w' : W _⦋0⦌, p.app _ w' = b.app _ (j.app _ y) →
        ∃! w : W _⦋0⦌, ∃ f : Edge w w', p.app _ f.edge = b.app _ e.edge)
    {t : L ⟶ W} (ht : t ≫ p = j ≫ b) : ∃! s : K ⟶ W, s ≫ p = b ∧ j ≫ s = t := by
  have := quasicategory₂_truncation (E := K)
  have ht' : ∀ {n} (y : L.obj n), p.app n (t.app n y) = b.app n (j.app n y) := fun y => by
    rw [← NatTrans.comp_app_apply, ht, NatTrans.comp_app_apply]
  choose y e hfac huniq using h
  choose v f hf using fun x => (huniq x (t.app _ (y x)) (ht' _)).exists
  have hv : ∀ x, p.app _ (v x) = b.app _ x := fun x => by
    rw [← (f x).src_eq, SSet.δ_naturality_apply, hf, ← SSet.δ_naturality_apply, (e x).src_eq]
  have move : ∀ {x x' : K _⦋0⦌} (a : Edge x x') {w : W _⦋0⦌} (f' : Edge (v x) w),
      p.app _ f'.edge = b.app _ a.edge → w = v x' := fun {x x'} a {w} f' hf' => by
    obtain ⟨⟨c, σ⟩⟩ := Truncated.Quasicategory₂.fill21 a.toTruncated (e x').toTruncated
    obtain ⟨g, ⟨τ⟩⟩ := hfac x (y x') (Edge.ofTruncated c)
    obtain ⟨c', hc'⟩ := hp.exists_composite (τ.map b) (hf x) (g := g.map t) (ht' g.edge)
    obtain ⟨f'', hf''⟩ := hp.exists_comparison ((Edge.CompStruct.ofTruncated σ).map b) hf' hc'
    exact (huniq x' (t.app _ (y x')) (ht' _)).unique ⟨f'', hf''⟩ ⟨f x', hf x'⟩
  have hE : ∀ a : K _⦋1⦌, vertexOf (hp.liftSimplex b v hv a) 1 = v (vertexOf a 1) := fun a => by
    refine (vertexOf_last_one _).trans (Eq.trans ?_ (congrArg v (vertexOf_last_one a).symm))
    refine move (Edge.mk' a) (Edge.mk (hp.liftSimplex b v hv a) ?_ rfl) (hp.app_liftSimplex b v hv a)
    rw [← vertexOf_zero_one, ← vertexOf_zero_one]
    exact hp.start_liftSimplex b v hv a
  refine ⟨hp.liftMap b v hv hE, ⟨hp.liftMap_comp b v hv hE, hp.hom_ext ?_ fun z => ?_⟩,
    fun s ⟨hs, hst⟩ => hp.hom_ext (hs.trans (hp.liftMap_comp b v hv hE).symm) fun x => ?_⟩
  · rw [Category.assoc, hp.liftMap_comp, ht]
  · rw [NatTrans.comp_app_apply, hp.liftMap_app_vertex]
    obtain ⟨g, ⟨τ⟩⟩ := hfac (j.app _ z) z (Edge.id _)
    obtain ⟨c, hc⟩ := hp.exists_composite (τ.map b) (hf (j.app _ z)) (g := g.map t) (ht' g.edge)
    exact hp.eq_of_id c (hc.trans (congrArg Edge.edge (Edge.map_id _ b)))
  · rw [hp.liftMap_app_vertex]
    have hs' : ∀ {n} (z : K.obj n), p.app n (s.app n z) = b.app n z := fun z => by
      rw [← NatTrans.comp_app_apply, hs]
    refine (huniq x (t.app _ (y x)) (ht' _)).unique ⟨((e x).map s).ofEq rfl ?_, hs' _⟩ ⟨f x, hf x⟩
    rw [← NatTrans.comp_app_apply, hst]

end InfinityCat.IsDiscreteLeftFibration
