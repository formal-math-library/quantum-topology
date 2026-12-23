/-
Edge frames and edge bases of a graph in a subfactor planar algebra.
-/
import Canon.Lemmas.Links.PlanarAlgebra.LoopCoefficients
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge

/-!
# Edge frames and edge bases

The map from a subfactor planar algebra to the planar algebra of a graph depends on a minimal
projection for every vertex and on orthonormal bases of maps for the edges. The library has these
data twice. `Published.PlanarAlgebra.EdgeBasis` consists of elements of the planar algebra, and
`PlanarEmbedding.EdgeFrame` of boxes in its calculus of cups, caps and insertions, with the darts of
the graph as an index set. The projections and the numbers of strands are the same in both, the
weights are the traces of the projections, and the box of a dart is the adjoint of the map of the
edge.

A frame has one axiom more: there is no nonzero map between the projections at two different
vertices. An edge basis with this property is called separated here.

## Main definitions

* `Published.Links.EdgeFrame.IsSeparated`: there are no maps between different vertices.
* `Published.Links.EdgeFrame.frame`: the frame of a separated edge basis.
* `Published.Links.EdgeFrame.basis`: the edge basis of a frame.
* `Published.Links.EdgeFrame.frameEquiv`: the two constructions are inverse to each other.
-/

noncomputable section

open ShadedPlanar PlanarEmbedding BipartiteMultigraph Published.PlanarAlgebra
open scoped ComplexConjugate

universe u v

namespace Published.Links.EdgeFrame

/-- A frame is determined by its data. -/
theorem frame_ext {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    {K : SubfactorCalculus W} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {F F' : EdgeFrame K V E} (hsrc : F.src = F'.src) (htgt : F.tgt = F'.tgt)
    (hrev : F.rev = F'.rev) (hdep : F.dep = F'.dep) (hlam : F.lam = F'.lam)
    (hproj : F.proj = F'.proj) (hedge : F.edge = F'.edge) : F = F' := by
  cases F
  cases F'
  subst hsrc htgt hrev hdep hlam hproj hedge
  rfl

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {V : Type v} [Fintype V] {G : BipartiteMultigraph V}

/-- An edge basis is determined by its data. -/
theorem basis_ext {B B' : EdgeBasis O G} (hdepth : B.depth = B'.depth) (hproj : HEq B.proj B'.proj)
    (hbox : HEq B.box B'.box) : B = B' := by
  cases B
  cases B'
  cases hdepth
  cases hproj
  cases hbox
  rfl

/-- An edge basis is *separated* when there is no nonzero map between the projections at two
different vertices. -/
def IsSeparated (B : EdgeBasis O G) : Prop :=
  ∀ ⦃v w : V⦄, v ≠ w → ∀ {n : ℕ} (hn : 2 * n = B.depth v + B.depth w) (x : P (false, n)),
    join O (B.depth v) (B.proj v) x (by omega) (by omega) (Nat.add_comm _ _) = x →
      join O (B.depth w) x (B.proj w) (by omega) (by omega) rfl = x → x = 0

variable {δ : ℝ} (h : IsSubfactor O δ) (B : EdgeBasis O G)

/-! ### The frame of an edge basis -/

/-- The projection of a vertex is its own adjoint. -/
theorem adj_projBox (v : V) : (subfactorCalculus h).adj (B.projBox v) = B.projBox v := by
  rw [EdgeBasis.projBox, ← towerSingle_star h (c := (false, B.depth v)),
    (B.isMinimalProjection v).1.1]

/-- A box between the projections at two different vertices of a separated edge basis is zero. -/
theorem eq_zero_of_isSeparated (hB : IsSeparated B) {v w : V} (hvw : v ≠ w) {x : Tower P false}
    (hx : x ∈ (subfactorCalculus h).gr false (B.depth v + B.depth w))
    (hv : (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v) x = x)
    (hw : (subfactorCalculus h).act (B.depth v) (B.depth w) x (B.projBox w) = x) : x = 0 := by
  rcases tower_cases hx with rfl | ⟨n, a, hn, rfl⟩
  · rfl
  have h1 : join O (B.depth v) (B.proj v) a (by omega) (by omega) (Nat.add_comm _ _) = a := by
    apply towerSingle_injective
    rw [towerSingle_join h, show 2 * B.depth v - B.depth v = B.depth v by omega]
    exact hv
  have h2 : join O (B.depth w) a (B.proj w) (by omega) (by omega) rfl = a := by
    apply towerSingle_injective
    rw [towerSingle_join h, show 2 * n - B.depth w = B.depth v by omega]
    exact hw
  rw [hB hvw hn.symm a h1 h2, map_zero]

/-- The projection at the end of an edge absorbs the adjoint of the map of the edge. -/
theorem act_adj_edgeBox_projBox {v w : V} (i : Fin (G.adj v w)) :
    (subfactorCalculus h).act (B.depth v + 1) (B.depth w)
      ((subfactorCalculus h).adj (B.edgeBox i)) (B.projBox w) =
      (subfactorCalculus h).adj (B.edgeBox i) := by
  have e := (subfactorCalculus h).adj_act
    (show Even (B.depth w + (B.depth v + 1)) from ⟨mid B.depth v w, by
      have := two_mul_mid B.bodd_depth i
      omega⟩) (B.projBox_mem h w) (B.edgeBox_mem h i)
  rw [B.act_projBox_edgeBox h, adj_projBox] at e
  exact e.symm

/-- A map from the projection at a vertex to itself is a multiple of this projection. -/
theorem eq_smul_projBox (v : V) {x : Tower P false}
    (hx : x ∈ (subfactorCalculus h).gr false (B.depth v + B.depth v))
    (hv : (subfactorCalculus h).act (B.depth v) (B.depth v) (B.projBox v) x = x)
    (hv' : (subfactorCalculus h).act (B.depth v) (B.depth v) x (B.projBox v) = x) :
    x = ((subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (B.depth v) x) /
      (B.weight v : ℂ)) • B.projBox v := by
  obtain ⟨c, hc⟩ := ((isMinimalProjection_iff h _).1 (B.isMinimalProjection v)).exists_smul
    (x := SubfactorCalculus.EndBox.of x hx) (SubfactorCalculus.EndBox.ext hv)
    (SubfactorCalculus.EndBox.ext hv')
  have e : x = c • B.projBox v := congrArg SubfactorCalculus.EndBox.val hc
  have ht : (subfactorCalculus h).coeff
      ((subfactorCalculus h).contract 0 (B.depth v) (B.projBox v)) = (B.weight v : ℂ) := by
    rw [← trace_eq h, B.ofReal_weight h]
  conv_rhs => rw [e, map_smul, map_smul, ht, smul_eq_mul,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (B.weight_pos h v).ne')]
  exact e

variable [DecidableEq V] [DecidableEq G.Dart]

/-- The edge frame of a separated edge basis, on the darts of the graph. The box of a dart is the
adjoint of the map of the edge. -/
def frame (hB : IsSeparated B) : EdgeFrame (subfactorCalculus h) V G.Dart where
  src := Dart.src
  tgt := Dart.dst
  rev := Dart.rev
  rev_rev := Dart.rev_rev
  src_rev := Dart.src_rev
  dep := B.depth
  lam := B.weight
  lam_pos := B.weight_pos h
  proj := B.projBox
  edge d := (subfactorCalculus h).adj (B.edgeBox d.index)
  dep_parity d := ⟨mid B.depth d.src d.dst, by
    have := two_mul_mid B.bodd_depth d.index
    omega⟩
  proj_mem := B.projBox_mem h
  adj_proj := adj_projBox h B
  proj_act := B.act_projBox h
  trace_proj v := by rw [← trace_eq h, B.ofReal_weight h]
  schur _ _ _ _ hx hv hw hvw := eq_zero_of_isSeparated h B hB hvw hx hv hw
  scalar v _ hx hv hv' := eq_smul_projBox h B v hx hv hv'
  edge_mem d := B.adj_edgeBox_mem h d.index
  proj_edge d := B.act_projBox_adj_edgeBox h d.index
  edge_proj d := act_adj_edgeBox_projBox h B d.index
  orth := by
    rintro ⟨v, w, i⟩ ⟨v', w', j⟩ (rfl : v = v') hne
    dsimp only
    rw [(subfactorCalculus h).adj_adj]
    by_cases hw : w = w'
    · subst hw
      rw [B.act_adj_edgeBox h, if_neg fun hij => hne (by rw [hij])]
    · refine eq_zero_of_isSeparated h B hB hw ?_ ?_ ?_
      · exact (subfactorCalculus h).act_mem (B.edgeBox_mem h i) (B.adj_edgeBox_mem h j)
      · rw [← (subfactorCalculus h).act_assoc (B.projBox_mem h w) (B.edgeBox_mem h i)
          (B.adj_edgeBox_mem h j), B.act_projBox_edgeBox h]
      · rw [(subfactorCalculus h).act_assoc (B.edgeBox_mem h i) (B.adj_edgeBox_mem h j)
          (B.projBox_mem h w'), act_adj_edgeBox_projBox]
  norm d := by rw [(subfactorCalculus h).adj_adj, B.act_adj_edgeBox h, if_pos rfl]
  complete v := by
    rw [sum_darts, ← B.sum_adj_act_edgeBox h v, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    simp only [(subfactorCalculus h).adj_adj]
  edge_rev d := by
    rw [(subfactorCalculus h).adj_adj]
    refine (congrArg (subfactorCalculus h).adj (B.edgeBox_reverse' h d.index)).trans ?_
    rw [map_smulₛₗ, (subfactorCalculus h).adj_adj, Complex.conj_ofReal]

/-- An edge frame on the darts of a bipartite graph *belongs to the graph* when its darts start,
end and turn round as in the graph, and the depth of a vertex is even exactly on the side `+`. -/
structure IsOn (F : EdgeFrame (subfactorCalculus h) V G.Dart) : Prop where
  src : F.src = Dart.src
  tgt : F.tgt = Dart.dst
  rev : F.rev = Dart.rev
  bodd_dep : ∀ v, (F.dep v).bodd = G.side v

/-- The edge frame of a separated edge basis belongs to the graph. -/
theorem isOn_frame (hB : IsSeparated B) : IsOn h (frame h B hB) :=
  ⟨rfl, rfl, rfl, B.bodd_depth⟩

/-! ### The edge basis of a frame -/

omit [Fintype V] [DecidableEq V] [DecidableEq G.Dart] in
/-- An element on `2 * n` points is its component of this degree. -/
theorem towerSingle_apply {s : Bool} {n m : ℕ} (hm : m = 2 * n) {x : Tower P s}
    (hx : x ∈ towerGr P s m) : towerSingle (c := (s, n)) (x n) = x := by
  rcases tower_cases hx with rfl | ⟨k, a, hk, rfl⟩
  · exact map_zero _
  · obtain rfl : k = n := by omega
    exact congrArg _ (Pi.single_eq_same (M := fun k => P (s, k)) k a)

section Basis

variable {h} {F : EdgeFrame (subfactorCalculus h) V G.Dart} (hF : IsOn h F)

omit hF in
/-- The projection of a frame is the box of an element of the planar algebra. -/
theorem towerSingle_proj (v : V) :
    towerSingle (c := (false, F.dep v)) (F.proj v (F.dep v)) = F.proj v :=
  towerSingle_apply (two_mul _).symm (F.proj_mem v)

include hF in
/-- The adjoint of the box of a dart is the box of an element of the planar algebra. -/
theorem towerSingle_adj_edge {v w : V} (i : Fin (G.adj v w)) :
    towerSingle (c := (false, mid F.dep v w))
      ((subfactorCalculus h).adj (F.edge ⟨v, w, i⟩) (mid F.dep v w)) =
      (subfactorCalculus h).adj (F.edge ⟨v, w, i⟩) := by
  refine towerSingle_apply ?_ (F.adj_edge_mem ⟨v, w, i⟩)
  rw [two_mul_mid hF.bodd_dep i, hF.src, hF.tgt]
  dsimp only
  omega

omit hF in
/-- The projections of a frame are minimal. -/
theorem isMinimalProjection_proj (v : V) : O.IsMinimalProjection (F.proj v (F.dep v)) := by
  obtain ⟨p, hp, he⟩ : ∃ p : (subfactorCalculus h).EndBox (F.dep v),
      boxEquiv h _ (F.proj v (F.dep v)) = p ∧ SubfactorCalculus.EndBox.val p = F.proj v :=
    ⟨_, rfl, towerSingle_proj v⟩
  have hpp : p * p = p := SubfactorCalculus.EndBox.ext (by
    rw [SubfactorCalculus.EndBox.val_mul, he]
    exact F.proj_act v)
  rw [isMinimalProjection_iff h, hp]
  refine ⟨isStarProjection_iff'.2 ⟨hpp, SubfactorCalculus.EndBox.ext ?_⟩, fun h0 => ?_,
    fun x => ?_⟩
  · rw [SubfactorCalculus.EndBox.val_star, he]
    exact F.adj_proj v
  · have e := F.trace_proj v
    rw [← he, h0, map_zero, map_zero, map_zero] at e
    exact (F.lam_pos v).ne (by exact_mod_cast e)
  · have h1 : p * (p * x * p) = p * x * p := by rw [← mul_assoc, ← mul_assoc, hpp]
    have h2 : p * x * p * p = p * x * p := by rw [mul_assoc, hpp]
    have e := F.scalar v _ (SubfactorCalculus.EndBox.val_mem (p * x * p))
      (by rw [← he]; exact congrArg SubfactorCalculus.EndBox.val h1)
      (by rw [← he]; exact congrArg SubfactorCalculus.EndBox.val h2)
    rw [← he] at e
    exact ⟨_, SubfactorCalculus.EndBox.ext e⟩

/-- The edge basis of an edge frame that belongs to a bipartite graph. -/
def basis : EdgeBasis O G where
  depth := F.dep
  bodd_depth := hF.bodd_dep
  proj v := F.proj v (F.dep v)
  isMinimalProjection := isMinimalProjection_proj
  box v w i := (subfactorCalculus h).adj (F.edge ⟨v, w, i⟩) (mid F.dep v w)
  mulStar_box v w i j := by
    apply towerSingle_injective
    rw [mulStar, towerSingle_join h, towerSingle_star h, towerSingle_adj_edge hF,
      towerSingle_adj_edge hF, two_mul_mid hF.bodd_dep i, (subfactorCalculus h).adj_adj,
      show F.dep v + F.dep w + 1 - (F.dep v + 1) = F.dep w by omega]
    split_ifs with hij
    · subst hij
      have e := F.norm ⟨v, w, i⟩
      rw [hF.src, hF.tgt] at e
      rw [towerSingle_proj]
      exact e
    · have e := F.orth ⟨v, w, i⟩ ⟨v, w, j⟩ (by rw [hF.src]) fun e => hij (by cases e; rfl)
      rw [hF.src, hF.tgt] at e
      rw [map_zero]
      exact e
  sum_starMul_box v := by
    apply towerSingle_injective
    have e := F.complete v
    rw [hF.src, hF.tgt, sum_darts, ← Finset.univ_sigma_univ, Finset.sum_sigma] at e
    rw [map_sum, towerSingle_incl h, towerSingle_proj, ← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [starMul, towerSingle_join h, towerSingle_star h, towerSingle_adj_edge hF,
      two_mul_mid hF.bodd_dep i, (subfactorCalculus h).adj_adj,
      show F.dep v + F.dep w + 1 - F.dep w = F.dep v + 1 by omega]
  box_reverse v w i := by
    apply towerSingle_injective
    have e := F.edge_rev ⟨v, w, i⟩
    have e' := F.proj_edge ⟨v, w, i⟩
    rw [hF.src, hF.tgt, hF.rev] at e
    rw [hF.src] at e'
    have ht : ∀ v, (O.rightTrace (F.proj v (F.dep v))).re = F.lam v := fun v => by
      rw [trace_eq h, towerSingle_proj, F.trace_proj, Complex.ofReal_re]
    rw [towerSingle_adj_edge hF, map_smul, bend, towerSingle_join h, towerSingle_star h,
      towerSingle_adj_edge hF, towerSingle_proj, (subfactorCalculus h).adj_adj, ht, ht,
      show 2 * F.dep v - F.dep v = F.dep v by omega]
    refine (congrArg (subfactorCalculus h).adj e).trans ?_
    rw [map_smulₛₗ, (subfactorCalculus h).adj_adj, Complex.conj_ofReal]
    exact congrArg _ e'.symm

/-- The edge basis of a frame is separated. -/
theorem isSeparated_basis : IsSeparated (basis hF) := by
  intro v w hvw n hn x hv hw
  have hn' : F.dep v + F.dep w = 2 * n := hn.symm
  have ev := congrArg towerSingle hv
  have ew := congrArg towerSingle hw
  rw [towerSingle_join h, show 2 * (basis hF).depth v - (basis hF).depth v = F.dep v from
    (by omega : 2 * F.dep v - F.dep v = F.dep v)] at ev
  rw [towerSingle_join h, show 2 * n - (basis hF).depth w = F.dep v from
    (by omega : 2 * n - F.dep w = F.dep v)] at ew
  refine towerSingle_injective (c := (false, n)) ((F.schur v w _ ⟨n, by omega⟩ ?_ ?_ ?_ hvw).trans
    (map_zero _).symm)
  · rw [hn']
    exact towerSingle_mem (c := (false, n)) x
  · rw [← towerSingle_proj v]
    exact ev
  · rw [← towerSingle_proj w]
    exact ew

/-- The trace of a projection of a frame is its weight. -/
theorem weight_basis (v : V) : (basis hF).weight v = F.lam v := by
  show (O.rightTrace (F.proj v (F.dep v))).re = F.lam v
  rw [trace_eq h, towerSingle_proj, F.trace_proj, Complex.ofReal_re]

/-- A frame is the frame of its edge basis. -/
theorem frame_basis : frame h (basis hF) (isSeparated_basis hF) = F := by
  have hlam : (basis hF).weight = F.lam := funext (weight_basis hF)
  have hproj : (basis hF).projBox = F.proj := funext towerSingle_proj
  have hedge : (fun d : G.Dart => (subfactorCalculus h).adj ((basis hF).edgeBox d.index)) =
      F.edge := funext fun d =>
    (congrArg (subfactorCalculus h).adj (towerSingle_adj_edge hF d.index)).trans
      ((subfactorCalculus h).adj_adj _)
  exact frame_ext hF.src.symm hF.tgt.symm hF.rev.symm rfl hlam hproj hedge

end Basis

/-- A separated edge basis is the edge basis of its frame. -/
theorem basis_frame (hB : IsSeparated B) : basis (isOn_frame h B hB) = B := by
  have hproj : (fun v => B.projBox v (B.depth v)) = B.proj := funext fun v =>
    Pi.single_eq_same (M := fun k => P (false, k)) (B.depth v) (B.proj v)
  have hbox : (fun v w i => (subfactorCalculus h).adj ((frame h B hB).edge ⟨v, w, i⟩)
      (mid B.depth v w)) = B.box := funext fun v => funext fun w => funext fun i =>
    (congrFun ((subfactorCalculus h).adj_adj (B.edgeBox i)) _).trans
      (Pi.single_eq_same (M := fun k => P (false, k)) (mid B.depth v w) (B.box v w i))
  exact basis_ext rfl (heq_of_eq hproj) (heq_of_eq hbox)

/-- The separated edge bases of a bipartite graph and the edge frames that belong to the graph
correspond to each other. -/
def frameEquiv : {B : EdgeBasis O G // IsSeparated B} ≃
    {F : EdgeFrame (subfactorCalculus h) V G.Dart // IsOn h F} where
  toFun B := ⟨frame h B.1 B.2, isOn_frame h B.1 B.2⟩
  invFun F := ⟨basis F.2, isSeparated_basis F.2⟩
  left_inv B := Subtype.ext (basis_frame h B.1 B.2)
  right_inv F := Subtype.ext (frame_basis F.2)

end Published.Links.EdgeFrame
