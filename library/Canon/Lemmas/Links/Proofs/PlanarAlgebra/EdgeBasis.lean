/-
The edge frames of a calculus are the separated edge bases of its planar algebra.
-/
import Canon.Lemmas.Links.PlanarAlgebra.PathBasis
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.EdgeFrame
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.FrameTransport
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment

/-!
# Edge frames are separated edge bases

An edge frame `PlanarEmbedding.EdgeFrame` lives in any calculus of cups, caps and insertions and has
any finite set of darts. An edge basis `Published.PlanarAlgebra.EdgeBasis` lives in a planar algebra
and belongs to a bipartite graph. Every calculus has a planar algebra, and every frame has a graph,
so the two can be compared: every frame is an edge basis, and the edge bases that arise are those
without nonzero maps between the projections at different vertices.

## Main definitions

* `Published.Links.EdgeBasis.Corresponds`: a frame and an edge basis with the same data.

## Main results

* `Published.Links.EdgeBasis.edgeFrame`: every frame corresponds to exactly one edge basis.
* `Published.Links.EdgeBasis.existsUnique_frame_iff`: an edge basis corresponds to a frame exactly
  when it is separated, and then to only one.
* `Published.Links.EdgeBasis.exists_not_isSeparated`: not every edge basis is separated.
-/

noncomputable section

open PlanarEmbedding BipartiteMultigraph SharedLemmas.PresentedBoxes Published.PlanarAlgebra
open Published.Links.BipartiteGraph Published.Links.FrameTransport Published.Links.EdgeFrame
open ShadedPlanar (Colour Operations IsSubfactor)

universe u v w

namespace Published.Links.EdgeBasis

section Symm

variable {W W' : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)] {K : SubfactorCalculus W}
  {K' : SubfactorCalculus W'} {f : ∀ s, ℕ → W s →ₗ[ℂ] W' s}

/-- When two calculi agree in even degrees along some maps, they agree along inverse maps. -/
theorem exists_isEvenIso (hf : IsEvenIso K K' f) : ∃ g : ∀ s, ℕ → W' s →ₗ[ℂ] W s,
    IsEvenIso K' K g ∧ ∀ s m z, Even m → z ∈ K'.gr s m → f s m (g s m z) = z := by
  have key : ∀ s m, ∃ g : W' s →ₗ[ℂ] W s, Even m → ∀ y ∈ K.gr s m, g (f s m y) = y := by
    intro s m
    by_cases hm : Even m
    · obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
        ((f s m).domRestrict (K.gr s m)) (LinearMap.ker_eq_bot'.2 fun y hy =>
          Subtype.ext (hf.eq_zero hm y.2 hy))
      exact ⟨(K.gr s m).subtype ∘ₗ g, fun _ y hy =>
        congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose g hg using key
  refine ⟨g, ?_, fun s m z hm hz => ?_⟩
  swap
  · obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
    rw [hg s m hm y hy]
  exact
    { mem := by
        intro s m z hm hz
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
        rwa [hg s m hm y hy]
      eq_zero := by
        intro s m z hm hz h0
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
        rw [hg s m hm y hy] at h0
        rw [h0, map_zero]
      exists_eq := fun {s m y} hm hy => ⟨_, hf.mem hm hy, hg s m hm y hy⟩
      cup := by
        intro s m p z hm hz hp
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
        rw [hg s m hm y hy, ← hf.cup hm hy hp, hg s _ (hm.add even_two) _ (K.cup_mem hy hp)]
      cap := by
        intro s m p z hm hz hp
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq (hm.add even_two) hz
        rw [hg s _ (hm.add even_two) y hy, ← hf.cap hm hy hp, hg s _ hm _ (K.cap_mem hy hp)]
      ins := by
        intro s t m j p x z hm hj ht hx hz hp
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
        obtain ⟨x, hx', rfl⟩ := hf.exists_eq hj hx
        rw [hg s m hm y hy, hg t j hj x hx', ← hf.ins hm hj ht hx' hy hp,
          hg s _ (hm.add hj) _ (K.ins_mem ht hx' hy hp)]
      adj := by
        intro s m z hm hz
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq hm hz
        rw [hg s m hm y hy, ← hf.adj hm hy, hg s m hm _ (K.adj_mem hy)]
      coeff := by
        intro s z hz
        obtain ⟨y, hy, rfl⟩ := hf.exists_eq Even.zero hz
        rw [hg s 0 Even.zero y hy, hf.coeff hy] }

end Symm

section Calculus

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {V : Type v} {E : Type w} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E] {G : BipartiteMultigraph V}

/-- An edge frame of a calculus and an edge basis of a graph in the planar algebra of the calculus
*correspond to each other*, along a bijection between the darts of the frame and those of the graph.
The darts start, end and turn round in the same way, the numbers of strands, the weights and the
projections are equal, and the map of an edge is the adjoint of the box of the dart. -/
structure Corresponds (e : E ≃ G.Dart) (F : EdgeFrame K V E) (B : EdgeBasis (operations K) G) :
    Prop where
  src : ∀ d, (e d).src = F.src d
  dst : ∀ d, (e d).dst = F.tgt d
  rev : ∀ d, (e d).rev = e (F.rev d)
  depth : B.depth = F.dep
  weight : B.weight = F.lam
  proj : ∀ v, (B.proj v : W false) = F.proj v
  box : ∀ d, (B.box _ _ (e d).index : W false) = K.adj (F.edge d)

namespace Corresponds

variable {e : E ≃ G.Dart} {F F' : EdgeFrame K V E} {B B' : EdgeBasis (operations K) G}

/-- An edge basis corresponds to at most one frame. -/
theorem frame_eq (h : Corresponds e F B) (h' : Corresponds e F' B) : F = F' :=
  frame_ext (funext fun d => (h.src d).symm.trans (h'.src d))
    (funext fun d => (h.dst d).symm.trans (h'.dst d))
    (funext fun d => e.injective ((h.rev d).symm.trans (h'.rev d))) (h.depth.symm.trans h'.depth)
    (h.weight.symm.trans h'.weight) (funext fun v => (h.proj v).symm.trans (h'.proj v))
    (funext fun d => by rw [← K.adj_adj (F.edge d), ← h.box, h'.box, K.adj_adj])

/-- A frame corresponds to at most one edge basis. -/
theorem basis_eq (h : Corresponds e F B) (h' : Corresponds e F B') : B = B' := by
  have hp : ∀ v, (B.proj v : W false) = B'.proj v := fun v => (h.proj v).trans (h'.proj v).symm
  have hb : ∀ v w i, (B.box v w i : W false) = B'.box v w i := fun v w i => by
    have h1 := h.box (e.symm ⟨v, w, i⟩)
    have h2 := h'.box (e.symm ⟨v, w, i⟩)
    rw [e.apply_symm_apply] at h1 h2
    exact h1.trans h2.symm
  have hd : B.depth = B'.depth := h.depth.trans h'.depth.symm
  clear h h'
  cases B
  cases B'
  cases hd
  exact basis_ext rfl (heq_of_eq (funext fun v => Subtype.ext (hp v)))
    (heq_of_eq (funext fun v => funext fun w => funext fun i => Subtype.ext (hb v w i)))

end Corresponds

/-- A frame whose darts are those of a bipartite graph, with the depths of the right parity,
corresponds to a separated edge basis of the graph. -/
theorem exists_basis (F : EdgeFrame K V E) (e : E ≃ G.Dart) (hsrc : ∀ d, (e d).src = F.src d)
    (hdst : ∀ d, (e d).dst = F.tgt d) (hrev : ∀ d, (e d).rev = e (F.rev d))
    (hside : ∀ v, (F.dep v).bodd = G.side v) :
    ∃ B : EdgeBasis (operations K) G, IsSeparated B ∧ Corresponds e F B := by
  classical
  set F₁ : EdgeFrame (boxCalculus K) V G.Dart :=
    (transport isEvenIso F).relabel e Dart.src Dart.dst Dart.rev hsrc hdst hrev
  have hF : IsOn (isSubfactor_operations K) F₁ := ⟨rfl, rfl, rfl, hside⟩
  refine ⟨basis hF, isSeparated_basis hF, hsrc, hdst, hrev, rfl, funext (weight_basis hF),
    fun v => ?_, fun d => ?_⟩
  · exact (component_single (two_mul _).symm _).symm.trans ((congrArg (component K false _)
      (towerSingle_proj (F := F₁) v)).trans (map_projBox isEvenIso F v))
  · have hm : F.dep (F.src d) + 1 + F.dep (F.tgt d) = 2 * mid F.dep (e d).src (e d).dst := by
      rw [two_mul_mid hside (e d).index, hsrc, hdst]
      omega
    have hd : F₁.edge (e d) = edgeBox isEvenIso F d :=
      congrArg (edgeBox isEvenIso F) (e.symm_apply_apply d)
    refine (component_single hm _).symm.trans ((congrArg (component K false _)
      (towerSingle_adj_edge hF (e d).index)).trans ?_)
    refine (congrArg (fun y => component K false _ ((boxCalculus K).adj y)) hd).trans ?_
    rw [component_adj (edgeBox_mem isEvenIso F d), map_edgeBox]

/-- Only separated edge bases correspond to frames. -/
theorem Corresponds.isSeparated {e : E ≃ G.Dart} {F : EdgeFrame K V E}
    {B : EdgeBasis (operations K) G} (h : Corresponds e F B) : IsSeparated B := by
  obtain ⟨B', hB', h'⟩ := exists_basis F e h.src h.dst h.rev fun v => by
    rw [← h.depth]
    exact B.bodd_depth v
  rwa [h.basis_eq h']

/-- Every separated edge basis corresponds to a frame, for every naming of the darts. -/
theorem exists_frame {B : EdgeBasis (operations K) G} (hB : IsSeparated B) (e : E ≃ G.Dart) :
    ∃ F : EdgeFrame K V E, Corresponds e F B := by
  classical
  obtain ⟨g, hg, hgf⟩ := exists_isEvenIso (isEvenIso (K := K))
  set F₀ := frame (isSubfactor_operations K) B hB
  refine ⟨(transport hg F₀).relabel e.symm (fun d => (e d).src) (fun d => (e d).dst)
    (fun d => e.symm (e d).rev) (fun d => by rw [e.apply_symm_apply]; rfl)
    (fun d => by rw [e.apply_symm_apply]; rfl) (fun d => by rw [e.apply_symm_apply]; rfl),
    fun _ => rfl, fun _ => rfl, fun d => (e.apply_symm_apply _).symm, rfl, rfl, fun v => ?_,
    fun d => ?_⟩
  · have h1 := hgf _ _ _ (Even.add_self _) (projBox_mem hg F₀ v)
    rw [map_projBox] at h1
    exact (component_single (two_mul _).symm _).symm.trans h1
  · have h1 := hgf _ _ _ (F₀.dep_parity (e d)) (edgeBox_mem hg F₀ (e d))
    rw [map_edgeBox] at h1
    have hm : B.depth (e d).src + 1 + B.depth (e d).dst = 2 * mid B.depth (e d).src (e d).dst :=
      (Nat.add_right_comm _ _ _).trans (two_mul_mid B.bodd_depth (e d).index).symm
    have hb : B.edgeBox (e d).index ∈ (boxCalculus K).gr false
        (B.depth (e d).src + 1 + B.depth (e d).dst) := by
      rw [hm]
      exact towerSingle_mem (P := fun c : Colour => K.gr c.1 (2 * c.2)) (c := (false, _)) _
    have h2 := congrArg K.adj ((component_adj hb).symm.trans h1)
    rw [K.adj_adj, component_single hm] at h2
    exact h2

/-- **Edge frames are edge bases.** Every edge frame `PlanarEmbedding.EdgeFrame` of a calculus
corresponds to exactly one edge basis `Published.PlanarAlgebra.EdgeBasis` of its graph in the planar
algebra of the calculus: the same darts, numbers of strands, weights and projections, and adjoint
maps at the edges. By `existsUnique_frame_iff` the edge bases that arise are those without nonzero
maps between the projections at different vertices. -/
theorem edgeFrame (F : EdgeFrame K V E) : ∃! B : EdgeBasis (operations K) (multigraph F.dartGraph),
    Corresponds (dartEquiv F.dartGraph) F B := by
  obtain ⟨B, -, hB⟩ := exists_basis F (G := multigraph F.dartGraph) (dartEquiv F.dartGraph)
    (fun _ => rfl) (fun _ => rfl) (fun d => (dartEquiv_rev F.dartGraph d).symm) fun v => by
      change (F.dep v).bodd = PlanarEmbedding.shade false (F.dep v)
      simp [shade_eq_shade, ShadedPlanar.shade]
  exact ⟨B, hB, fun B' hB' => hB'.basis_eq hB⟩

/-- An edge basis corresponds to a frame exactly when there are no nonzero maps between the
projections at different vertices, and then to only one. -/
theorem existsUnique_frame_iff (e : E ≃ G.Dart) (B : EdgeBasis (operations K) G) :
    (∃! F : EdgeFrame K V E, Corresponds e F B) ↔ IsSeparated B :=
  ⟨fun ⟨_, h, _⟩ => h.isSeparated, fun hB =>
    let ⟨F, hF⟩ := exists_frame hB e
    ⟨F, hF, fun _ h => h.frame_eq hF⟩⟩

end Calculus

/-! ### An edge basis that is not separated -/

section Double

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {V : Type v} [Fintype V] {G : BipartiteMultigraph V}

/-- Two copies of a bipartite graph, without edges between them. -/
def double (G : BipartiteMultigraph V) : BipartiteMultigraph (V ⊕ V) where
  adj
    | .inl v, .inl w => G.adj v w
    | .inr v, .inr w => G.adj v w
    | _, _ => 0
  adj_comm := by
    rintro (v | v) (w | w)
    · exact G.adj_comm v w
    · rfl
    · rfl
    · exact G.adj_comm v w
  side := Sum.elim G.side G.side
  side_ne := by
    rintro (v | v) (w | w) h
    · exact G.side_ne v w h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact G.side_ne v w h

/-- An edge basis, used for both copies of the graph. -/
def doubleBasis (B : EdgeBasis O G) : EdgeBasis O (double G) where
  depth := Sum.elim B.depth B.depth
  bodd_depth := by rintro (v | v) <;> exact B.bodd_depth v
  proj
    | .inl v => B.proj v
    | .inr v => B.proj v
  isMinimalProjection := by rintro (v | v) <;> exact B.isMinimalProjection v
  box
    | .inl v, .inl w, i => B.box v w i
    | .inr v, .inr w, i => B.box v w i
    | .inl _, .inr _, i => i.elim0
    | .inr _, .inl _, i => i.elim0
  mulStar_box := by
    rintro (v | v) (w | w) i j
    · exact B.mulStar_box v w i j
    · exact i.elim0
    · exact i.elim0
    · exact B.mulStar_box v w i j
  sum_starMul_box := by
    rintro (v | v)
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (fun a b : P (false, B.depth v + 1) => a + b) (B.sum_starMul_box v)
        (Finset.sum_eq_zero fun w _ => ?_)).trans (add_zero _)
      exact Finset.sum_of_isEmpty (ι := Fin 0) _
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (fun a b : P (false, B.depth v + 1) => a + b)
        (Finset.sum_eq_zero fun w _ => ?_) (B.sum_starMul_box v)).trans (zero_add _)
      exact Finset.sum_of_isEmpty (ι := Fin 0) _
  box_reverse := by
    rintro (v | v) (w | w) i
    · exact B.box_reverse v w i
    · exact i.elim0
    · exact i.elim0
    · exact B.box_reverse v w i

/-- It is not separated: each projection is used at two vertices. -/
theorem not_isSeparated_doubleBasis {δ : ℝ} (h : IsSubfactor O δ) (B : EdgeBasis O G) [Nonempty V] :
    ¬ IsSeparated (doubleBasis B) := by
  intro hB
  obtain ⟨v⟩ := ‹Nonempty V›
  have key : join O (B.depth v) (B.proj v) (B.proj v) (by omega) (by omega) (Nat.add_comm _ _) =
      B.proj v := by
    apply towerSingle_injective
    rw [towerSingle_join h, show 2 * B.depth v - B.depth v = B.depth v by omega]
    exact B.act_projBox h v
  exact (B.isMinimalProjection v).2.1
    (hB (v := .inl v) (w := .inr v) Sum.inl_ne_inr (two_mul _) (B.proj v) key key)

end Double

/-- In the subfactor planar algebra with loop parameter two that belongs to two vertices joined by
two edges, two copies of this graph have an edge basis that is not separated. -/
theorem exists_not_isSeparated :
    ∃ B : EdgeBasis ShadedPlanar.segmentOperations (double (Sanity.segment 2)),
      ¬ IsSeparated B := by
  classical
  let ξ : Bool → List (Sanity.segment 2).Dart := fun v =>
    bif v then [⟨false, true, (0 : Fin 2)⟩] else []
  have hξ : ∀ v, IsPath false (ξ v) v := by
    rintro (_ | _)
    · rfl
    · exact ⟨rfl, rfl⟩
  exact ⟨_, not_isSeparated_doubleBasis ShadedPlanar.segmentOperations_isSubfactor
    (LoopFunction.pathBasis ShadedPlanar.segment_pos ShadedPlanar.segment_eigen rfl (fun _ h => h)
      hξ)⟩

end Published.Links.EdgeBasis
