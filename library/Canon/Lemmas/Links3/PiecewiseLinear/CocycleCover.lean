/-
The covering given by a 1-cocycle on a complex of glued tetrahedra is a covering.
-/
import Canon.Lemmas.Links3.PiecewiseLinear.RotationGluing
import Canon.Published3.PiecewiseLinear.CocycleCover
import Mathlib.Topology.Covering.Quotient

/-!
# The covering given by a 1-cocycle

The cocycle becomes exact on the covering, the deck translations act freely and transitively on the
sheets over each vertex, and the projection is a covering map when every edge and every triangle of
the gluing has a marked end, in particular for ordered gluings.
-/

universe u v

namespace Published3

namespace IsEdgeCocycle

variable {τ : Type u} {A : Type v} [AddCommGroup A]
  {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A}

/-- The value `s + c t 0 i` at the corner `i` of the copy `(t, s)` agrees at glued corners. -/
theorem value_eq (hc : IsEdgeCocycle g c) (f : (τ × A) × Fin 4) (i : Fin 4) (hi : i ≠ f.2) :
    (hc.cover.partner f).1.2 + c (hc.cover.partner f).1.1 0 (hc.cover.vertexMap f i) =
      f.1.2 + c f.1.1 0 i := by
  simp only [cover]
  rw [hc.shift_eq (f := (f.1.1, f.2)) hi]
  abel

/-- On the covering that it gives, a 1-cocycle is the coboundary of the function with the value
`s + c t 0 i` at the corner `i` of the copy `(t, s)`. -/
theorem isExactCocycle_cover (hc : IsEdgeCocycle g c) :
    IsExactCocycle hc.cover fun t i j => c t.1 i j :=
  ⟨fun t i => t.2 + c t.1 0 i, hc.value_eq, fun t i j => by
    simp only [← hc.add_eq t.1 0 i j]; abel⟩

/-- The projection of a point of the copy `(t, s)` of a tetrahedron. -/
theorem proj_mk (hc : IsEdgeCocycle g c) (t : τ × A) (x : stdSimplex ℝ (Fin 4)) :
    hc.proj (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨t.1, x⟩ :=
  rfl

/-- The deck translation on the points of the copy `(t, s)` of a tetrahedron. -/
theorem translate_mk (hc : IsEdgeCocycle g c) (b : A) (t : τ) (s : A) (x : stdSimplex ℝ (Fin 4)) :
    hc.translate b (Quot.mk _ ⟨(t, s), x⟩) = Quot.mk _ ⟨(t, b + s), x⟩ :=
  rfl

theorem vadd_def (hc : IsEdgeCocycle g c) (b : A) (p : hc.cover.space) :
    b +ᵥ p = hc.translate b p :=
  rfl

theorem vadd_mk (hc : IsEdgeCocycle g c) (b : A) (t : τ × A) (x : stdSimplex ℝ (Fin 4)) :
    b +ᵥ (Quot.mk _ ⟨t, x⟩ : hc.cover.space) = Quot.mk _ ⟨(t.1, b + t.2), x⟩ :=
  rfl

/-- The projection does not change under deck translations. -/
theorem proj_vadd (hc : IsEdgeCocycle g c) (b : A) (p : hc.cover.space) :
    hc.proj (b +ᵥ p) = hc.proj p := by
  obtain ⟨x⟩ := p
  rfl

/-- Glued points of the tetrahedra have glued lifts, starting from any sheet. -/
theorem exists_lift (hc : IsEdgeCocycle g c) {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen g.Glued x y) (s : A) :
    ∃ s', (Quot.mk _ ⟨(x.1, s), x.2⟩ : hc.cover.space) = Quot.mk _ ⟨(y.1, s'), y.2⟩ := by
  induction h generalizing s with
  | rel x y h =>
    obtain ⟨a, h0, h1, h2⟩ := h
    exact ⟨s + shift g c (x.1, a), Quot.sound ⟨a, h0, Prod.ext h1 rfl, h2⟩⟩
  | refl x => exact ⟨s, rfl⟩
  | symm x y _ ih =>
    obtain ⟨s', h⟩ := ih s
    exact ⟨s - s' + s, by
      have := congr_arg (hc.translate (s - s')) h
      rw [translate_mk, translate_mk] at this
      rw [this, sub_add_cancel]⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨s', h⟩ := ih s
    obtain ⟨s'', h'⟩ := ih' s'
    exact ⟨s'', h.trans h'⟩

/-- Two points of the covering lie over the same point exactly when a deck translation carries one
to the other. -/
theorem proj_eq_iff (hc : IsEdgeCocycle g c) {p q : hc.cover.space} :
    hc.proj p = hc.proj q ↔ p ∈ AddAction.orbit A q := by
  constructor
  · obtain ⟨⟨t, s⟩, x⟩ := p
    obtain ⟨⟨u, r⟩, y⟩ := q
    intro h
    obtain ⟨s', h'⟩ := hc.exists_lift (Quot.eqvGen_exact h) s
    refine ⟨s' - r, ?_⟩
    change _ +ᵥ _ = _
    rw [vadd_mk, sub_add_cancel]
    exact h'.symm
  · rintro ⟨b, rfl⟩
    exact hc.proj_vadd b q

/-- A condition on the set of the coordinates above a level that is not a coordinate is open. -/
theorem isOpen_level (u : ℝ) (Q : Finset (Fin 4) → Prop) :
    IsOpen {x : stdSimplex ℝ (Fin 4) | (∀ i, (x : Fin 4 → ℝ) i ≠ u) ∧
      Q {i | u < (x : Fin 4 → ℝ) i}} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hQ⟩
  have h (i : Fin 4) : ∀ᶠ y : stdSimplex ℝ (Fin 4) in nhds x,
      (y : Fin 4 → ℝ) i ≠ u ∧ (u < (y : Fin 4 → ℝ) i ↔ u < (x : Fin 4 → ℝ) i) := by
    have hc : Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) i :=
      (continuous_apply i).comp continuous_subtype_val
    rcases lt_or_gt_of_ne (hx i) with h | h
    · filter_upwards [hc.continuousAt.eventually_lt_const h] with y hy
      exact ⟨hy.ne, iff_of_false hy.not_gt h.not_gt⟩
    · filter_upwards [hc.continuousAt.eventually_const_lt h] with y hy
      exact ⟨hy.ne', iff_of_true hy h⟩
  filter_upwards [Filter.eventually_all.2 h] with y hy
  exact ⟨fun i => (hy i).1, by simpa only [fun i => (hy i).2] using hQ⟩

/-- If every face of every tetrahedron, of any dimension, has a marked corner, and the marks agree
under the gluing, then the projection is a covering map, with the group of coefficients as the group
of deck translations. -/
theorem isAddQuotientCoveringMap_proj (hc : IsEdgeCocycle g c) (m : τ → Finset (Fin 4) → Fin 4)
    (hm : ∀ t F, F.Nonempty → m t F ∈ F)
    (hg : ∀ (f : τ × Fin 4) (F : Finset (Fin 4)), f.2 ∉ F → F.Nonempty →
      m (g.partner f).1 (F.map (g.vertexMap f).toEmbedding) = g.vertexMap f (m f.1 F)) :
    IsAddQuotientCoveringMap hc.proj A where
  toIsQuotientMap := by
    have h : Continuous hc.proj := continuous_quot_lift _ <| continuous_quot_mk.comp <|
      continuous_sigma fun x =>
        continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := x.1)
    have h' : Continuous fun x : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
        (Quot.mk _ ⟨(x.1, 0), x.2⟩ : hc.cover.space) := continuous_quot_mk.comp <|
      continuous_sigma fun t =>
        continuous_sigmaMk (σ := fun _ : τ × A => stdSimplex ℝ (Fin 4)) (i := (t, 0))
    exact .of_comp h' h isQuotientMap_quot_mk
  continuous_const_vadd b := (hc.translate b).continuous
  apply_eq_iff_mem_orbit := hc.proj_eq_iff
  disjoint := by
    let S (x : stdSimplex ℝ (Fin 4)) (u : ℝ) : Finset (Fin 4) := {i | u < (x : Fin 4 → ℝ) i}
    have h (u : ℝ) (hu : 0 < u) (v : A) : ∃ U : Set hc.cover.space, IsOpen U ∧
        ∀ (t : τ × A) (x : stdSimplex ℝ (Fin 4)), Quot.mk _ ⟨t, x⟩ ∈ U ↔
          (∀ i, (x : Fin 4 → ℝ) i ≠ u) ∧ (S x u).Nonempty ∧ t.2 + c t.1 0 (m t.1 (S x u)) = v := by
      let P (x : Σ _ : τ × A, stdSimplex ℝ (Fin 4)) : Prop := (∀ i, (x.2 : Fin 4 → ℝ) i ≠ u) ∧
        (S x.2 u).Nonempty ∧ x.1.2 + c x.1.1 0 (m x.1.1 (S x.2 u)) = v
      have hP (x y) (hxy : hc.cover.Glued x y) : P x = P y := by
        obtain ⟨a, h0, h1, h2⟩ := hxy
        have hS : S y.2 u = (S x.2 u).map (g.vertexMap (x.1.1, a)).toEmbedding := by
          ext k
          obtain ⟨k, rfl⟩ := (g.vertexMap (x.1.1, a)).surjective k
          simpa [S] using by rw [← h2 k]; rfl
        have ha : a ∉ S x.2 u := by simp [S, h0, hu.le]
        refine propext (and_congr ?_ ?_)
        · exact (forall_congr' fun k => by rw [← h2 k]; rfl).trans
            (g.vertexMap (x.1.1, a)).forall_congr_right
        · rw [hS, Finset.map_nonempty]
          refine and_congr_right fun hne => ?_
          rw [← hc.value_eq (x.1, a) _ (ne_of_mem_of_not_mem (hm x.1.1 _ hne) ha), ← h1]
          exact iff_of_eq (congr_arg (fun k => _ + c _ 0 k = v) (hg (x.1.1, a) _ ha hne).symm)
      refine ⟨{p | Quot.lift P hP p}, ?_, fun t x => Iff.rfl⟩
      rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
      exact fun t => isOpen_level u fun F => F.Nonempty ∧ t.2 + c t.1 0 (m t.1 F) = v
    rintro ⟨⟨t, x⟩⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < (x : Fin 4 → ℝ) i := by
      by_contra! hx
      exact absurd (x.2.2.symm.trans_le (Finset.sum_nonpos fun i _ => hx i)) (by norm_num)
    obtain ⟨u, ⟨hu, hui⟩, hx⟩ : ∃ u ∈ Set.Ioo 0 ((x : Fin 4 → ℝ) i),
        ∀ k, (x : Fin 4 → ℝ) k ≠ u := by
      have hf := Set.finite_range (x : Fin 4 → ℝ)
      obtain ⟨u, hu, hx⟩ := ((Set.Ioo_infinite hi).sdiff hf).nonempty
      exact ⟨u, hu, fun k hk => hx ⟨k, hk⟩⟩
    obtain ⟨U, hU, hmem⟩ := h u hu (t.2 + c t.1 0 (m t.1 (S x u)))
    refine ⟨U, hU.mem_nhds ((hmem t x).2 ⟨hx, ⟨i, by simpa [S] using hui⟩, rfl⟩), fun b => ?_⟩
    rintro ⟨_, ⟨⟨⟨r, y⟩⟩, hy, rfl⟩, hy'⟩
    have h1 := ((hmem r y).1 hy).2.2
    have h2 := ((hmem (r.1, b + r.2) y).1 hy').2.2
    rw [← h1] at h2
    simpa [add_assoc] using h2

/-- For an ordered gluing, the covering that belongs to a 1-cocycle with values in `A` is a
covering, whose deck group is `A`. -/
theorem isAddQuotientCoveringMap_proj_of_isOrdered (hc : IsEdgeCocycle g c) (hg : g.IsOrdered) :
    IsAddQuotientCoveringMap hc.proj A := by
  refine hc.isAddQuotientCoveringMap_proj
    (fun _ F => if h : F.Nonempty then F.min' h else 0) (fun t F h => ?_) fun f F hf h => ?_
  · simp only [dif_pos h, F.min'_mem]
  · simp only [Finset.map_nonempty, dif_pos h]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_map_of_mem _ (F.min'_mem h))) ?_
    refine Finset.le_min' _ _ _ fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := Finset.mem_map.1 hk
    rcases (F.min'_le k hk').eq_or_lt with h' | h'
    · rw [h']; rfl
    · exact (hg f _ _ (ne_of_mem_of_not_mem (F.min'_mem h) hf) (ne_of_mem_of_not_mem hk' hf) h').le

end IsEdgeCocycle

/-- A 1-coboundary is a 1-cocycle. -/
theorem IsExactCocycle.isEdgeCocycle {τ : Type u} {A : Type v} [AddCommGroup A]
    {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A} (h : IsExactCocycle g c) :
    IsEdgeCocycle g c := by
  obtain ⟨h, hg, hc⟩ := h
  exact ⟨fun t i j k => by simp [hc], fun f i j hi hj => by rw [hc, hc, hg f i hi, hg f j hj]⟩

/-- A function on the corners of the tetrahedra that agrees at glued corners is a function on the
vertices of the glued space. -/
theorem exists_vertex_function {τ : Type u} {A : Type v} [Nonempty A] {g : TetrahedralGluing τ}
    {h : τ → Fin 4 → A} (hg : ∀ (f : τ × Fin 4) (i : Fin 4), i ≠ f.2 →
      h (g.partner f).1 (g.vertexMap f i) = h f.1 i) :
    ∃ H : g.space → A, ∀ t i, H (g.vertex t i) = h t i := by
  let P (x : Σ _ : τ, stdSimplex ℝ (Fin 4)) (v : A) : Prop :=
    ∃ i, (x.2 : Fin 4 → ℝ) i = 1 ∧ h x.1 i = v
  have hP (x y) (hxy : g.Glued x y) : P x = P y := by
    obtain ⟨a, h0, h1, h2⟩ := hxy
    ext v
    have (i : Fin 4) : ((x.2 : Fin 4 → ℝ) i = 1 ∧ h x.1 i = v) ↔
        (y.2 : Fin 4 → ℝ) (g.vertexMap (x.1, a) i) = 1 ∧ h y.1 (g.vertexMap (x.1, a) i) = v := by
      rw [h2 i]
      refine and_congr_right fun hi => ?_
      rw [← h1, hg (x.1, a) i (by rintro rfl; simp [h0] at hi)]
    exact (exists_congr this).trans ((g.vertexMap (x.1, a)).exists_congr_right
      (q := fun k => (y.2 : Fin 4 → ℝ) k = 1 ∧ h y.1 k = v))
  refine ⟨fun p => Classical.epsilon (Quot.lift P hP p), fun t k => ?_⟩
  have hk : Quot.lift P hP (g.vertex t k) (h t k) := ⟨k, by simp, rfl⟩
  obtain ⟨i, hi, h'⟩ := Classical.epsilon_spec (p := Quot.lift P hP (g.vertex t k)) ⟨_, hk⟩
  exact h'.symm.trans (by rw [show i = k by by_contra hne; simp [hne] at hi])

/-- A cochain is a 1-coboundary exactly when some function on the vertices of the glued space has it
as the difference of its values at the ends of the edges. -/
theorem isExactCocycle_iff {τ : Type u} {A : Type v} [AddCommGroup A]
    {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A} : IsExactCocycle g c ↔
      ∃ h : g.space → A, ∀ t i j, c t i j = h (g.vertex t j) - h (g.vertex t i) := by
  constructor
  · rintro ⟨h, hg, hc⟩
    obtain ⟨H, hH⟩ := exists_vertex_function hg
    exact ⟨H, fun t i j => by rw [hc, hH, hH]⟩
  · rintro ⟨h, hc⟩
    exact ⟨fun t i => h (g.vertex t i), fun f i hi => congr_arg h (vertex_partner g f hi), hc⟩

/-- On the covering that it gives, a 1-cocycle is the coboundary of a function on the vertices that
the deck translation by `b` changes by `b`. -/
theorem IsEdgeCocycle.exists_primitive {τ : Type u} {A : Type v} [AddCommGroup A]
    {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A} (hc : IsEdgeCocycle g c) :
    ∃ h : hc.cover.space → A,
      (∀ t i j, c t.1 i j = h (hc.cover.vertex t j) - h (hc.cover.vertex t i)) ∧
        ∀ (b : A) t i, h (hc.translate b (hc.cover.vertex t i)) = b + h (hc.cover.vertex t i) := by
  obtain ⟨H, hH⟩ := exists_vertex_function (h := fun (t : τ × A) i => t.2 + c t.1 0 i) hc.value_eq
  refine ⟨H, fun t i j => ?_, fun b t i => ?_⟩
  · rw [hH, hH, ← hc.add_eq t.1 0 i j]
    abel
  · rw [hH, ← add_assoc]
    exact hH (t.1, b + t.2) i

end Published3
