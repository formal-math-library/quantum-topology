import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsWord
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# The planar algebra of a bipartite graph, by darts and by adjacency numbers

A bipartite graph with multiple edges is given twice in the library. `BipartiteMultigraph` has the
number of edges between any two vertices, `PlanarEmbedding.DartGraph` has the edges themselves, each
as two opposite darts, together with positive weights of the vertices that are an eigenvector of the
adjacency matrix. Numbering the edges identifies the two, and the two planar algebras on functions
of loops agree: `BipartiteMultigraph.planarAlgebra`, in which every tangle acts by a state sum, and
`PlanarEmbedding.DartGraph.starCalculus`, which has cups, caps, insertions and a reflection.

## Main definitions

* `Published.Links.BipartiteGraph.multigraph`: the multigraph of a graph given by darts.
* `Published.Links.BipartiteGraph.dartEquiv`: the darts of the one are the darts of the other.
* `Published.Links.BipartiteGraph.loopEquiv`: the spaces of functions on loops are isomorphic.

## Main results

* `Published.Links.BipartiteGraph.isGraphIso_dartEquiv`, `multigraph_dartGraph`: the translations of
  the graphs are inverse to each other.
* `Published.Links.BipartiteGraph.isPerronFrobenius`: the weights are a Perron–Frobenius vector.
* `Published.Links.BipartiteGraph.starCalculus`: every tangle acts in the same way.
* `Published.Links.BipartiteGraph.cup_eq`, `cap_eq`, `ins_eq`, `unit_eq`, `adj_eq`, `wt_eq`: the
  single operations.
-/

noncomputable section

open DartWalk ShadedPlanar PlanarEmbedding
open scoped ComplexConjugate

universe u v w

namespace Published.Links.BipartiteGraph

section Multigraph

variable {V : Type u} {D : Type v} [Fintype D] [DecidableEq V] (H : DartGraph V D)

/-- The darts from one vertex to another. -/
abbrev Between (v w : V) : Type v :=
  {d : D // H.src d = v ∧ H.tgt d = w}

/-- Reversal matches the darts from `v` to `w` with those from `w` to `v`. -/
def reverseEquiv (v w : V) : Between H v w ≃ Between H w v where
  toFun d := ⟨H.rev d.1, (H.src_rev d.1).trans d.2.2, (H.tgt_rev d.1).trans d.2.1⟩
  invFun d := ⟨H.rev d.1, (H.src_rev d.1).trans d.2.2, (H.tgt_rev d.1).trans d.2.1⟩
  left_inv d := Subtype.ext (H.rev_rev d.1)
  right_inv d := Subtype.ext (H.rev_rev d.1)

/-- The bipartite multigraph of a graph given by darts: the number of edges between two vertices is
the number of darts from the one to the other. -/
def multigraph : BipartiteMultigraph V where
  adj v w := Fintype.card (Between H v w)
  adj_comm v w := Fintype.card_congr (reverseEquiv H v w)
  side := H.col
  side_ne v w h := by
    obtain ⟨d, rfl, rfl⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
    rw [H.col_tgt]
    exact Bool.self_ne_not _

/-- Some numbering of the darts from `v` to `w`. -/
def count (v w : V) : Between H v w ≃ Fin ((multigraph H).adj v w) :=
  Fintype.equivFin (Between H v w)

/-- A numbering of the darts from `v` to `w`, for which a dart and its reverse have the same
number. -/
def number (v w : V) : Between H v w ≃ Fin ((multigraph H).adj v w) :=
  if H.col v = false then count H v w
  else ((reverseEquiv H v w).trans (count H w v)).trans (finCongr ((multigraph H).adj_comm w v))

/-- A dart and its reverse have the same number. -/
theorem number_reverse {v w : V} (d : Between H v w) :
    number H w v (reverseEquiv H v w d) = (number H v w d).cast ((multigraph H).adj_comm v w) := by
  have h := H.col_tgt d.1
  rw [d.2.1, d.2.2] at h
  unfold number
  cases hv : H.col v
  · rw [if_neg (by simp [h, hv]), if_pos rfl]
    have h1 : reverseEquiv H w v (reverseEquiv H v w d) = d := Subtype.ext (H.rev_rev d.1)
    simp [h1]
  · rw [if_pos (by simp [h, hv]), if_neg (by simp)]
    rfl

/-- The darts are the darts of the multigraph, with the same start and the same end. -/
def dartEquiv : D ≃ (multigraph H).Dart where
  toFun d := ⟨H.src d, H.tgt d, number H _ _ ⟨d, rfl, rfl⟩⟩
  invFun e := ((number H e.src e.dst).symm e.index).1
  left_inv d := by simp
  right_inv e := by
    have h : ∀ (v w : V) (d : Between H v w),
        (⟨H.src d.1, H.tgt d.1, number H _ _ ⟨d.1, rfl, rfl⟩⟩ : (multigraph H).Dart) =
          ⟨v, w, number H v w d⟩ := by
      rintro _ _ ⟨d, rfl, rfl⟩
      rfl
    exact (h _ _ _).trans (by rw [Equiv.apply_symm_apply])

/-- The reverse of a dart is its reverse in the multigraph. -/
theorem dartEquiv_rev (d : D) : dartEquiv H (H.rev d) = (dartEquiv H d).rev := by
  have h : ∀ (v w : V) (hv : H.src (H.rev d) = v) (hw : H.tgt (H.rev d) = w),
      (⟨H.src (H.rev d), H.tgt (H.rev d), number H _ _ ⟨H.rev d, rfl, rfl⟩⟩ :
        (multigraph H).Dart) = ⟨v, w, number H v w ⟨H.rev d, hv, hw⟩⟩ := by
    rintro _ _ rfl rfl
    rfl
  refine (h _ _ (H.src_rev d) (H.tgt_rev d)).trans ?_
  exact congrArg (BipartiteMultigraph.Dart.mk (H.tgt d) (H.src d))
    (number_reverse H ⟨d, rfl, rfl⟩)

end Multigraph

/-! ### Isomorphic graphs have isomorphic spaces of functions -/

section Relabel

variable {V : Type u} {D : Type v} {D' : Type w} [Fintype D] [Fintype D'] [DecidableEq V]

/-- A bijection of the darts is an isomorphism of two weighted bipartite graphs on the same vertices
when it respects starts, ends and reversal, and the sides and weights agree. -/
structure IsGraphIso (H : DartGraph V D) (H' : DartGraph V D') (e : D ≃ D') : Prop where
  src : ∀ d, H'.src (e d) = H.src d
  tgt : ∀ d, H'.tgt (e d) = H.tgt d
  rev : ∀ d, e (H.rev d) = H'.rev (e d)
  col : H'.col = H.col
  lam : H'.lam = H.lam
  δ : H'.δ = H.δ

/-- Functions on lists of darts, read along a bijection of the darts. -/
def relabel (e : D ≃ D') : (V → List D → ℂ) ≃ₗ[ℂ] (V → List D' → ℂ) where
  toFun f v l := f v (l.map e.symm)
  invFun f v l := f v (l.map e)
  left_inv f := by simp
  right_inv f := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype D] [Fintype D'] [DecidableEq V] in
/-- The relabelled function at the image of a list. -/
theorem relabel_apply_map (e : D ≃ D') (f : V → List D → ℂ) (v : V) (l : List D) :
    relabel e f v (l.map e) = f v l := by
  simp [relabel]

omit [Fintype D] [Fintype D'] [DecidableEq V] in
/-- Two functions agree when they agree on the images of all lists. -/
theorem ext_map (e : D ≃ D') {f g : V → List D' → ℂ}
    (h : ∀ v (l : List D), f v (l.map e) = g v (l.map e)) : f = g := by
  funext v l
  have := h v (l.map e.symm)
  simpa using this

variable {H : DartGraph V D} {H' : DartGraph V D'} {e : D ≃ D'} (he : IsGraphIso H H' e)
include he

/-- The image of a list of darts has the same end. -/
theorem IsGraphIso.endV_map (v : V) (l : List D) : endV H'.tgt v (l.map e) = endV H.tgt v l := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih => rw [List.map_cons, endV_cons, endV_cons, ih, he.tgt]

/-- The image of a walk is a walk. -/
theorem IsGraphIso.isWalk_map (v : V) (l : List D) :
    IsWalk H'.src H'.tgt v (l.map e) ↔ IsWalk H.src H.tgt v l := by
  induction l generalizing v with
  | nil => rfl
  | cons d l ih => rw [List.map_cons, isWalk_cons, isWalk_cons, ih, he.tgt, he.src]

/-- The image of a loop is a loop. -/
theorem IsGraphIso.isLoop_map {s : Bool} {m : ℕ} (v : V) (l : List D) :
    H'.IsLoop s m v (l.map e) ↔ H.IsLoop s m v l := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨he.col ▸ h1, by simpa using h2, (he.isWalk_map v l).1 h3,
      (he.endV_map v l).symm.trans h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨he.col ▸ h1, by simpa using h2, (he.isWalk_map v l).2 h3, (he.endV_map v l).trans h4⟩

/-- Corresponding darts have the same weight. -/
theorem IsGraphIso.wt_apply (d : D) : H'.wt (e d) = H.wt d := by
  rw [DartGraph.wt, DartGraph.wt, he.tgt, he.src, he.lam]

/-- Relabelling respects the empty diagram. -/
theorem IsGraphIso.relabel_unit (s : Bool) : relabel e (H.unit s) = H'.unit s := by
  funext v l
  simp [relabel, DartGraph.unit, he.col]

/-- Relabelling respects the reflection. -/
theorem IsGraphIso.relabel_adj {s : Bool} (f : H.Space s) :
    relabel e (H.adj f) = H'.adj (s := s) (relabel e f) := by
  refine ext_map e fun v l => ?_
  have h : revWalk H'.rev (l.map e) = (revWalk H.rev l).map e := by
    simp [revWalk, he.rev, Function.comp_def]
  rw [relabel_apply_map, DartGraph.adj_apply, DartGraph.adj_apply, h, relabel_apply_map]

/-- Relabelling respects local maxima. -/
theorem IsGraphIso.relabel_cap {s : Bool} (p : ℕ) (f : H.Space s) :
    relabel e (H.cap p f) = H'.cap (s := s) p (relabel e f) := by
  refine ext_map e fun v l => ?_
  rw [relabel_apply_map]
  simp only [DartGraph.cap, LinearMap.coe_mk, AddHom.coe_mk, List.length_map, ← List.map_take,
    ← List.map_drop, he.endV_map, Finset.sum_filter, ← e.sum_comp, he.src, he.wt_apply, ← he.rev,
    ← List.map_cons, ← List.map_append, relabel_apply_map]

/-- Relabelling respects insertions. -/
theorem IsGraphIso.relabel_ins {s t : Bool} (p : ℕ) (x : H.Space t) (y : H.Space s) :
    relabel e (H.ins p x y) = H'.ins (s := s) (t := t) p (relabel e x) (relabel e y) := by
  refine ext_map e fun v l => ?_
  rw [relabel_apply_map]
  simp only [DartGraph.ins, LinearMap.mk₂_apply, List.length_map, ← List.map_take,
    ← List.map_drop, he.endV_map, ← List.map_append, relabel_apply_map]

/-- The value of a local minimum at the image of a list. -/
theorem IsGraphIso.cupVal_map [DecidableEq D] [DecidableEq D'] (u : V) (g : List D' → ℂ) :
    ∀ l : List D, H'.cupVal u g (l.map e) = H.cupVal u (fun r => g (r.map e)) l
  | [] => rfl
  | [_] => rfl
  | d :: d' :: r => by
    simp only [List.map_cons, DartGraph.cupVal, ← he.rev, e.injective.eq_iff, he.src, he.wt_apply]

/-- Relabelling respects local minima. -/
theorem IsGraphIso.relabel_cup [DecidableEq D] [DecidableEq D'] {s : Bool} (p : ℕ)
    (f : H.Space s) : relabel e (H.cup p f) = H'.cup (s := s) p (relabel e f) := by
  refine ext_map e fun v l => ?_
  rw [relabel_apply_map]
  simp only [DartGraph.cup, LinearMap.coe_mk, AddHom.coe_mk, ← List.map_take,
    ← List.map_drop, he.endV_map, he.cupVal_map, ← List.map_append, relabel_apply_map]

/-- Relabelling respects the grading. -/
theorem IsGraphIso.relabel_mem_iff {s : Bool} {m : ℕ} (f : H.Space s) :
    relabel e f ∈ H'.graded s m ↔ f ∈ H.graded s m := by
  constructor
  · intro h v l hl
    exact (he.isLoop_map v l).1 (h v (l.map e) (by rwa [relabel_apply_map]))
  · intro h v l hl
    obtain ⟨l, rfl⟩ : ∃ l', l = l'.map e := ⟨l.map e.symm, by simp⟩
    exact (he.isLoop_map v l).2 (h v l (by rwa [relabel_apply_map] at hl))

end Relabel

/-! ### The planar algebra -/

section PlanarAlgebra

variable {V : Type u} {D : Type v} [Fintype V] [DecidableEq V] [Fintype D] (H : DartGraph V D)

/-- The weights are an eigenvector of the adjacency matrix of the multigraph. -/
theorem eigen_adj (v : V) :
    ∑ w, ((multigraph H).adj v w : ℝ) * H.lam w = H.δ * H.lam v := by
  rw [← H.eigen, ← Finset.sum_fiberwise _ H.tgt]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun d hd => congrArg H.lam (Finset.mem_filter.1 hd).2, Finset.sum_const,
    nsmul_eq_mul, Finset.filter_filter]
  exact congrArg (fun n : ℕ => (n : ℝ) * H.lam w) (Fintype.card_subtype _)

/-- **The two notions of a bipartite graph with multiple edges agree.** A graph
`PlanarEmbedding.DartGraph` on finitely many vertices is isomorphic, by `dartEquiv`, to the graph of
the darts of its multigraph, a `BipartiteMultigraph`, with the same weights and eigenvalue. The
converse is `multigraph_dartGraph`. -/
theorem isGraphIso_dartEquiv :
    IsGraphIso H ((multigraph H).dartGraph H.lam_pos (eigen_adj H)) (dartEquiv H) where
  src _ := rfl
  tgt _ := rfl
  rev := dartEquiv_rev H
  col := rfl
  lam := rfl
  δ := rfl

/-- A function on the loops of the multigraph as a function on lists of darts, zero off the
loops. -/
def ofLoops (c : Colour) : ((multigraph H).Loop c → ℂ) →ₗ[ℂ] H.Space c.1 :=
  (relabel (dartEquiv H)).symm.toLinearMap ∘ₗ
    (multigraph H).embLoop H.lam_pos (eigen_adj H) c

/-- Relabelling takes the function to the extension by zero. -/
theorem relabel_ofLoops {c : Colour} (f : (multigraph H).Loop c → ℂ) :
    relabel (dartEquiv H) (ofLoops H c f) =
      (multigraph H).embLoop H.lam_pos (eigen_adj H) c f :=
  (relabel (dartEquiv H)).apply_symm_apply _

/-- The function lives on the loops of its colour. -/
theorem ofLoops_mem {c : Colour} (f : (multigraph H).Loop c → ℂ) :
    ofLoops H c f ∈ H.graded c.1 (2 * c.2) := by
  refine ((isGraphIso_dartEquiv H).relabel_mem_iff (s := c.1) (ofLoops H c f)).1 ?_
  rw [relabel_ofLoops]
  exact BipartiteMultigraph.embLoop_mem _ _ _ _

/-- The reflection `PlanarEmbedding.DartGraph.adj` is the involution of the planar algebra
`BipartiteMultigraph.planarAlgebra`. -/
theorem adj_eq {c : Colour} (f : (multigraph H).Loop c → ℂ) :
    H.adj (ofLoops H c f) =
      ofLoops H c (((multigraph H).planarAlgebra H.lam H.lam_pos).star f) := by
  refine Eq.symm ((relabel (dartEquiv H)).injective ?_)
  rw [(isGraphIso_dartEquiv H).relabel_adj, relabel_ofLoops, relabel_ofLoops]
  exact BipartiteMultigraph.embLoop_star _ _ _

/-- A tangle acts in the planar algebra as its list of slices acts in the calculus. -/
theorem ofLoops_act [DecidableEq D] {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, (multigraph H).Loop (X i) → ℂ) :
    ofLoops H Y (((multigraph H).planarAlgebra H.lam H.lam_pos).act T x) =
      H.starCalculus.eval (fun i => ofLoops H (X i) (x i)) T.word (H.unit Y.1) := by
  classical
  refine (relabel (dartEquiv H)).injective ?_
  have he := isGraphIso_dartEquiv H
  rw [relabel_ofLoops, BipartiteMultigraph.embLoop_act]
  refine Eq.symm ((H.starCalculus.toSliceCalculus.map_eval
    ((multigraph H).dartGraph H.lam_pos (eigen_adj H)).starCalculus.toSliceCalculus
    (fun _ => (relabel (dartEquiv H)).toLinearMap) ?_ ?_ ?_ (fun i => ofLoops_mem H (x i)) T.valid
    (H.unit_mem Y.1)).trans ?_)
  · exact fun {s p m y} _ _ => he.relabel_cup (s := s) p y
  · exact fun {s p m y} _ _ => he.relabel_cap (s := s) p y
  · exact fun {s t p m j z y} _ _ _ _ _ => he.relabel_ins (s := s) (t := t) p z y
  · exact congrArg₂ (fun (y : ∀ i, V → List (multigraph H).Dart → ℂ) z =>
      ((multigraph H).dartGraph H.lam_pos (eigen_adj H)).starCalculus.eval (s := Y.1)
        (c := fun i => (X i).1) y T.word z)
      (funext fun i => relabel_ofLoops H (x i)) (he.relabel_unit Y.1)

/-- The space of functions on the loops `BipartiteMultigraph.Loop` of the colour `(s, k)` is
isomorphic to the space `PlanarEmbedding.DartGraph.graded s (2 * k)`, whose elements are the
functions on lists of darts that vanish off these loops. -/
def loopEquiv (c : Colour) :
    ((multigraph H).Loop c → ℂ) ≃ₗ[ℂ] H.graded c.1 (2 * c.2) :=
  LinearEquiv.ofBijective ((ofLoops H c).codRestrict _ (ofLoops_mem H)) (by
    constructor
    · intro f g h
      have h' := congrArg (relabel (dartEquiv H)) (congrArg Subtype.val h)
      refine BipartiteMultigraph.embLoop_injective H.lam_pos (eigen_adj H) c ?_
      exact (relabel_ofLoops H f).symm.trans (h'.trans (relabel_ofLoops H g))
    · rintro ⟨g, hg⟩
      refine ⟨fun l => relabel (dartEquiv H) g l.1.1 l.1.2, Subtype.ext ?_⟩
      refine (relabel (dartEquiv H)).injective ?_
      refine (relabel_ofLoops H _).trans ?_
      refine DartGraph.ext_loops (BipartiteMultigraph.embLoop_mem _ _ _ _)
        (((isGraphIso_dartEquiv H).relabel_mem_iff (s := c.1) g).2 hg) fun v l hl => ?_
      exact BipartiteMultigraph.embLoop_apply H.lam_pos (eigen_adj H) _
        ⟨(v, l), ((multigraph H).isLoop_iff H.lam_pos (eigen_adj H)).2 hl⟩)

/-- The isomorphism extends a function by zero. -/
theorem coe_loopEquiv {c : Colour} (f : (multigraph H).Loop c → ℂ) :
    (loopEquiv H c f : H.Space c.1) = ofLoops H c f :=
  rfl

omit [Fintype V] in
/-- There are no loops of odd length. -/
theorem graded_odd (s : Bool) (k : ℕ) : H.graded s (2 * k + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  funext v l
  refine DartGraph.eq_zero_of_not_isLoop hf fun hl => ?_
  have h := H.col_endV hl.isWalk
  rw [hl.endV_eq, hl.length_eq, PlanarEmbedding.shade_succ, shade_even _ (even_two_mul k)] at h
  exact Bool.self_ne_not _ h

variable [DecidableEq D] {s t : Bool}

/-- **The two planar algebras of a weighted bipartite graph agree.** The spaces of
`BipartiteMultigraph.planarAlgebra` are isomorphic to the graded pieces of even length of
`PlanarEmbedding.DartGraph.starCalculus`, and the isomorphisms take the operation of every tangle to
that of its list of cups, caps and insertions, and the involution to the reflection. The pieces of
odd length are zero by `graded_odd`. -/
theorem starCalculus :
    ∃ Φ : ∀ c : Colour, ((multigraph H).Loop c → ℂ) ≃ₗ[ℂ] H.starCalculus.gr c.1 (2 * c.2),
      (∀ (ι : Type) (X : ι → Colour) (Y : Colour) (T : Picture X Y)
        (x : ∀ i, (multigraph H).Loop (X i) → ℂ),
        (Φ Y (((multigraph H).planarAlgebra H.lam H.lam_pos).act T x) : H.Space Y.1) =
          H.starCalculus.eval (fun i => (Φ (X i) (x i) : H.Space (X i).1)) T.word
            (H.starCalculus.unit Y.1)) ∧
      ∀ (c : Colour) (f : (multigraph H).Loop c → ℂ),
        (Φ c (((multigraph H).planarAlgebra H.lam H.lam_pos).star f) : H.Space c.1) =
          H.starCalculus.adj (Φ c f : H.Space c.1) :=
  ⟨loopEquiv H, fun _ _ _ => ofLoops_act H, fun _ f => (adj_eq H f).symm⟩

/-- The empty diagram `PlanarEmbedding.DartGraph.unit` is the unit of the space without points of
`BipartiteMultigraph.planarAlgebra`. -/
theorem unit_eq (s : Bool) :
    H.unit s = ofLoops H (s, 0) (((multigraph H).planarAlgebra H.lam H.lam_pos).unit s 0) :=
  (ofLoops_act H (Picture.unit s 0) nofun).symm

/-- The local minimum `PlanarEmbedding.DartGraph.cup` is the operation, in
`BipartiteMultigraph.planarAlgebra`, of the tangle with one minimum above one disc. -/
theorem cup_eq {p k : ℕ} (hp : p ≤ 2 * k) (f : (multigraph H).Loop (s, k) → ℂ) :
    H.cup p (ofLoops H (s, k) f) = ofLoops H (s, k + 1)
      (((multigraph H).planarAlgebra H.lam H.lam_pos).act (minPicture s p k hp) fun _ => f) := by
  rw [ofLoops_act]
  exact congrArg (H.cup p) (DartGraph.ins_unit (ofLoops_mem H f)).symm

/-- The local maximum `PlanarEmbedding.DartGraph.cap` is the operation, in
`BipartiteMultigraph.planarAlgebra`, of the tangle with one maximum above one disc. -/
theorem cap_eq {p k : ℕ} (hp : p ≤ 2 * k) (f : (multigraph H).Loop (s, k + 1) → ℂ) :
    H.cap p (ofLoops H (s, k + 1) f) = ofLoops H (s, k)
      (((multigraph H).planarAlgebra H.lam H.lam_pos).act (maxPicture s p k hp) fun _ => f) := by
  rw [ofLoops_act]
  exact congrArg (H.cap p) (DartGraph.ins_unit (ofLoops_mem H f)).symm

/-- The insertion `PlanarEmbedding.DartGraph.ins` is the operation, in
`BipartiteMultigraph.planarAlgebra`, of the tangle with one disc above another. -/
theorem ins_eq {p j k : ℕ} (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p)
    (f : (multigraph H).Loop (t, j) → ℂ) (g : (multigraph H).Loop (s, k) → ℂ) :
    H.ins p (ofLoops H (t, j) f) (ofLoops H (s, k) g) = ofLoops H (s, k + j)
      (((multigraph H).planarAlgebra H.lam H.lam_pos).act (insPicture hp ht rfl)
        (pairFamily (P := fun c => (multigraph H).Loop c → ℂ) f g)) := by
  rw [ofLoops_act]
  exact congrArg (H.ins p (ofLoops H (t, j) f)) (DartGraph.ins_unit (ofLoops_mem H g)).symm

/-- An edge traversed forth and back, as a loop of the multigraph. -/
def backtrack (d : D) : (multigraph H).Loop (H.col (H.src d), 1) :=
  ⟨(H.src d, [dartEquiv H d, (dartEquiv H d).rev]), rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq D] in
/-- The weight `PlanarEmbedding.DartGraph.wt` of a dart is the factor of an extremum in
`BipartiteMultigraph.planarAlgebra`: the value of the tangle with one minimum and no disc at the
loop that traverses the edge forth and back. -/
theorem wt_eq (d : D) :
    H.wt d = ((multigraph H).planarAlgebra H.lam H.lam_pos).unit (H.col (H.src d)) 1
      (backtrack H d) := by
  refine Eq.symm ((if_pos rfl).trans ?_)
  exact (congrArg _ (if_pos rfl)).trans (mul_one _)

end PlanarAlgebra

section

variable {V : Type u} {D : Type v} [Fintype D] [DecidableEq V] (H : DartGraph V D)

/-- The eigenvalue of a graph with an edge is positive. -/
theorem delta_pos [Nonempty D] : 0 < H.δ := by
  obtain ⟨d⟩ := ‹Nonempty D›
  have h : 0 < H.δ * H.lam (H.src d) := by
    rw [← H.eigen]
    exact Finset.sum_pos (fun _ _ => H.lam_pos _) ⟨d, by simp⟩
  exact pos_of_mul_pos_left h (H.lam_pos _).le

include H in
/-- A graph with an edge has finitely many vertices. -/
theorem finite_of_dart [Nonempty D] : Finite V := by
  refine Finite.of_surjective H.src fun v => ?_
  by_contra hv
  have h := H.eigen v
  rw [Finset.sum_eq_zero fun d hd => absurd ⟨d, (Finset.mem_filter.1 hd).2⟩ hv] at h
  exact (mul_pos (delta_pos H) (H.lam_pos v)).ne h

/-- The weights and the eigenvalue of a graph `PlanarEmbedding.DartGraph` with an edge are a
Perron–Frobenius pair `BipartiteMultigraph.IsPerronFrobenius` of its multigraph. By `finite_of_dart`
the finiteness of the set of vertices is no restriction. -/
theorem isPerronFrobenius [Fintype V] [Nonempty D] :
    (multigraph H).IsPerronFrobenius H.δ H.lam :=
  ⟨delta_pos H, H.lam_pos, eigen_adj H⟩

end

/-- The multigraph of the graph `PlanarEmbedding.DartGraph` of the darts of a `BipartiteMultigraph`
with a positive eigenvector is this multigraph. -/
theorem multigraph_dartGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : BipartiteMultigraph V) {δ : ℝ} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v)
    (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v) :
    multigraph (G.dartGraph hpos heig) = G := by
  have h : (multigraph (G.dartGraph hpos heig)).adj = G.adj := by
    funext v w
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
    exact
      { toFun d := d.1.index.cast (congrArg₂ G.adj d.2.1 d.2.2)
        invFun i := ⟨⟨v, w, i⟩, rfl, rfl⟩
        left_inv := by
          rintro ⟨d, rfl, rfl⟩
          rfl
        right_inv _ := rfl }
  have key (adj : V → V → ℕ) (h1 h2) (h : adj = G.adj) :
      (⟨adj, h1, G.side, h2⟩ : BipartiteMultigraph V) = G := by
    subst h
    rfl
  exact key _ _ _ h

end Published.Links.BipartiteGraph
