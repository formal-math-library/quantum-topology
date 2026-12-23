/-
The surface matrices of the proofs are the official exchange matrices of marked surfaces.
-/
import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Lemmas.Links2.Proofs.Cluster.SurfaceType
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.SurfaceClass

/-!
# Exchange matrices of marked surfaces

The proof of Muller's theorem uses the matrices `Canon.TriangleGluing.IsSurfaceMatrix`: a gluing of
triangles is cut along some of its edges, and the other interior edges index the matrix.  The
official matrices `Published2.Cluster.IsMarkedSurfaceMatrix` are the exchange matrices of ideal
triangulations of marked surfaces.  Up to the names of the indices these are the same matrices.

## Main results

* `Published2.Links.TriangleGluing.isMarkedSurfaceMatrix_of_isSurfaceMatrix`: every matrix of the
  proofs is an official one.
* `Published2.Links.TriangleGluing.isMarkedSurfaceMatrix_iff`: the official matrices are those of
  the proofs with renamed indices.
-/

noncomputable section

open Canon Surface Surface.DartPattern Published2.Links.ClusterSurfaceType
open Relation (TransGen)

namespace Published2.Links.TriangleGluing

/-- An official exchange matrix of a marked surface is, with other names of its indices, a matrix of
the proofs: the triangulation is cut nowhere. -/
private theorem exists_isSurfaceMatrix {n : Type*} {A : Matrix n n ℤ}
    (h : Published2.Cluster.IsMarkedSurfaceMatrix A) :
    ∃ (m : Type) (e : n ≃ m), TriangleGluing.IsSurfaceMatrix m (Matrix.reindex e e A) := by
  classical
  obtain ⟨S, _, F, E, _, _, T, e, hT, h2, hA⟩ := h
  have := T.finite_edges
  set G := ofSurface T
  set P := ofSide T.side T.side_le_two
  have hP : P.NoPuncture :=
    noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT)
  have hB : P.TwoBdry := twoBdry_ofSide _ _ hP fun f => by
    obtain ⟨g, g', k, l, hg, hg', hne⟩ := T.exists_vertex_ne_of_nontrivial_vertexSet h2 f
    exact ⟨g, g', k, l, hg, hg', fun h => hne (T.vertex_eq_vertex_iff.2 h)⟩
  let M : Finset E := (Set.toFinite {e | ¬T.IsBoundaryEdge e}).toFinset
  have hM : ∀ i, i ∈ M ↔ ¬T.IsBoundaryEdge i := fun i => by simp [M]
  have hM2 : (M : Set E) ⊆ {e | G.IsInteriorEdge e} := fun i hi =>
    (G.ncard_incidences i).resolve_left fun h1 => (hM i).1 hi
      ((G.isBoundaryEdge_iff_existsUnique (side := T.side) (Equiv.refl E) (Equiv.refl F)
        (fun _ _ => rfl) i).1 h1)
  have hb : ∀ d, P.tw d = d ↔ T.side d.1 d.2 ∉ M := fun d => by
    rw [hM, not_not]
    exact sideTwin_eq_self_iff T.side d
  -- turning about a vertex lengthens the way to the end of the fan
  have hc : ∀ c, ¬TransGen G.NextCorner c c := fun c h => by
    have key : ∀ a b, TransGen G.NextCorner a b →
        P.dist (a.1, a.2 + 1) < P.dist (b.1, b.2 + 1) := fun a b hab => by
      have h1 : ∀ a b, G.NextCorner a b → P.dist (a.1, a.2 + 1) < P.dist (b.1, b.2 + 1) :=
        fun a b hab => by
          obtain ⟨h3, h4⟩ := (cornerGlued_iff_rot T.side T.side_le_two _ _).1
            ((G.nextCorner_iff_cornerGlued (side := T.side) (Equiv.refl E) (Equiv.refl F)
              (fun _ _ => rfl) a b).1 hab)
          have h5 := hP.dist_rot h3
          simp only [Equiv.refl_apply] at h4 h5
          rw [h5, h4]
          exact Nat.lt_succ_self _
      induction hab with
      | single h => exact h1 _ _ h
      | tail _ h ih => exact ih.trans (h1 _ _ h)
    exact lt_irrefl _ (key c c h)
  have hL : ∀ {d b}, P.Conn d b → G.Linked M d.1 b.1 := fun {d b} h => by
    induction h with
    | rel d b h =>
      rcases h with rfl | rfl
      · exact .refl _
      · by_cases hd : P.tw d = d
        · rw [hd]
          exact .refl _
        · refine .rel _ _ ⟨d, P.tw d, ⟨Ne.symm hd, (side_sideTwin T.side d).symm, ?_⟩, rfl, rfl⟩
          by_contra h
          exact hd ((hb d).2 h)
    | refl d => exact .refl _
    | symm d b _ ih => exact ih.symm
    | trans d b c _ _ ih ih' => exact ih.trans ih'
  have h2 : G.HasTwoWalls (M : Set E) := fun f => by
    obtain ⟨b, b', hne, hb1, hb2, h, h'⟩ := hB (f, 0)
    exact ⟨b, b', hne, hL h, hL h', (hb b).1 hb1, (hb b').1 hb2⟩
  refine ⟨M, e.trans (Equiv.subtypeEquivRight fun i => (hM i).symm), ?_⟩
  convert TriangleGluing.IsSurfaceMatrix.of G M hc hM2 h2 using 1
  ext i j
  have h3 := congrFun (congrFun hA ⟨i.1, (hM _).1 i.2⟩) ⟨j.1, (hM _).1 j.2⟩
  rw [Canon.TriangleGluing.principalMatrix, G.skewAdjacency_eq_neg_of_labelling (side := T.side)
    (Equiv.refl E) (Equiv.refl F) (fun _ _ => rfl), neg_neg]
  exact h3

open Classical in
/-- The labels of the sides after the surface is cut along the edges outside `M`: each side on such
an edge has a label of its own. -/
private def cutLabel {E F : Type} (G : TriangleGluing E F) (M : Finset E) (d : F × Fin 3) :
    E ⊕ F × Fin 3 :=
  if G.side d.1 d.2 ∈ M then .inl (G.side d.1 d.2) else .inr d

/-- Two sides have one label after the cut when they are glued along an edge of `M`. -/
private theorem cutLabel_eq_iff {E F : Type} {G : TriangleGluing E F} {M : Finset E}
    {d d' : F × Fin 3} :
    cutLabel G M d = cutLabel G M d' ↔ d = d' ∨ G.Glued (M : Set E) d d' := by
  unfold cutLabel
  split_ifs with h h' h'
  · rw [Sum.inl_injective.eq_iff]
    exact ⟨fun e => or_iff_not_imp_left.2 fun hne => ⟨hne, e, h⟩,
      fun h => h.elim (fun e => e ▸ rfl) fun h => h.2.1⟩
  · exact iff_of_false not_false fun h1 =>
      h' (h1.elim (fun e => e ▸ h) fun h1 => h1.2.1 ▸ h)
  · exact iff_of_false not_false fun h1 =>
      h (h1.elim (fun e => e ▸ h') fun h1 => h1.2.2)
  · rw [Sum.inr_injective.eq_iff]
    exact ⟨.inl, fun h1 => h1.resolve_right fun h1 => h h1.2.2⟩

/-- **Every surface matrix of the proofs is an official exchange matrix of a marked surface**, which
is the surface cut along the edges that are not indices. -/
theorem isMarkedSurfaceMatrix_of_isSurfaceMatrix {m : Type} {B : Matrix m m ℤ}
    (h : TriangleGluing.IsSurfaceMatrix m B) : Published2.Cluster.IsMarkedSurfaceMatrix B := by
  classical
  cases h with | @of E F _ G M hc hM h₂ => ?_
  let lab : F × Fin 3 → Set.range (cutLabel G M) := Set.rangeFactorization (cutLabel G M)
  have hlab1 : ∀ d d', lab d = lab d' ↔ d = d' ∨ G.Glued (M : Set E) d d' := fun d d' =>
    Subtype.ext_iff.trans cutLabel_eq_iff
  have h0 : ∀ p q r : F × Fin 3, lab (p.1, p.2) = lab (q.1, q.2) →
      lab (q.1, q.2) = lab (r.1, r.2) → p = q ∨ q = r ∨ p = r := fun p q r hpq hqr => by
    rcases (hlab1 p q).1 hpq with h | h
    · exact .inl h
    rcases (hlab1 q r).1 hqr with h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (h.symm.unique h'))
  set side' : F → Fin 3 → Set.range (cutLabel G M) := fun f k => lab (f, k)
  set P := ofSide side' h0
  have hglue : ∀ {a b}, G.Glued (M : Set E) a b → P.tw a = b := fun {a b} h =>
    sideTwin_eq_of side' h0 h.1.symm ((hlab1 b a).2 (.inr h.symm))
  have htw : ∀ d, P.tw d = d ↔ G.side d.1 d.2 ∉ M := fun d => by
    refine ⟨fun h hd => ?_, fun h => (sideTwin_eq_self_iff side' d).2 ⟨d, rfl, fun p hp => ?_⟩⟩
    · obtain ⟨b, hb⟩ := TriangleGluing.exists_glued hM hd
      exact hb.1 (h.symm.trans (hglue hb))
    · exact ((hlab1 p d).1 hp).resolve_right fun h' => h h'.symm.2.2
  have hlab : IsLabelling P lab := fun d e => by
    rw [hlab1]
    constructor
    · rintro (rfl | h)
      exacts [.inl rfl, .inr (hglue h).symm]
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact (hlab1 _ _).1 (side_sideTwin side' d).symm
  have hP : P.NoPuncture := by
    let R : F × Fin 3 → F × Fin 3 → Prop := fun a b => TransGen G.NextCorner
      (a.1, a.2 + 2) (b.1, b.2 + 2)
    have : IsTrans _ R := ⟨fun _ _ _ h h' => h.trans h'⟩
    have : Std.Irrefl R := ⟨fun a => hc _⟩
    intro d
    induction d using (Finite.wellFounded_of_trans_of_irrefl R).induction with
    | _ d ih =>
    by_cases hd : P.tw d = d
    · exact ⟨d, 0, .base hd⟩
    · obtain ⟨b, hb⟩ := TriangleGluing.exists_glued hM (not_not.1 fun h => hd ((htw d).2 h))
      have h1 : ((P.rot d).1, (P.rot d).2 + 2) = b := by
        rw [← hglue hb]
        exact Prod.ext rfl (fin_three_add_one_add_two _)
      have h2 : (d.1, d.2 + 2 + 1) = d := Prod.ext rfl (fin_three_add_two_add_one' _)
      obtain ⟨b', n, hb'⟩ := ih (P.rot d) (.single (by
        rw [h1]
        exact ⟨by rw [fin_three_add_two_add_one']; exact hb.2.1, h2.trans_ne hb.1⟩))
      exact ⟨b', n + 1, .step hd hb'⟩
  have hL : ∀ {f g}, G.Linked (M : Set E) f g → ∀ k l, P.Conn (f, k) (g, l) := fun {f g} h => by
    induction h with
    | rel f g h =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := h
      intro k l
      refine (conn_ofSide_same side' h0 a.1 k a.2).trans
        (.trans ?_ (conn_ofSide_same side' h0 b.1 b.2 l))
      have h1 := conn_tw (P := P) a
      rwa [hglue hab] at h1
    | refl f => exact conn_ofSide_same side' h0 f
    | symm f g _ ih => exact fun k l => (ih l k).symm
    | trans f g c _ _ ih ih' => exact fun k l => (ih k 0).trans (ih' 0 l)
  have hB : P.TwoBdry := fun d => by
    obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := h₂ d.1
    exact ⟨a, b, hab, (htw a).2 ha', (htw b).2 hb', hL ha _ _, hL hb _ _⟩
  obtain ⟨S, _, F', hF', T, hT, hV, hbd, hadj⟩ :=
    exists_triangulation hP hB hlab Set.rangeFactorization_surjective
  have hlabM : ∀ (d : F × Fin 3) (i : M),
      (lab d : E ⊕ F × Fin 3) = .inl (i : E) ↔ G.side d.1 d.2 = i := fun d i => by
    change cutLabel G M d = _ ↔ _
    rw [cutLabel]
    split_ifs with h
    · exact Sum.inl_injective.eq_iff
    · exact iff_of_false not_false fun h' => h (h' ▸ i.2)
  have hs : ∀ i : M, ∃ d : F × Fin 3, G.side d.1 d.2 = i := fun i =>
    Set.nonempty_of_ncard_ne_zero (s := G.incidences i) (by
      rw [show (G.incidences i).ncard = 2 from hM i.2]
      exact two_ne_zero)
  let φ : M → {e // ¬T.IsBoundaryEdge e} := fun i => ⟨⟨.inl i, by
    obtain ⟨d, hd⟩ := hs i
    exact ⟨d, (hlabM d i).2 hd⟩⟩, by
    obtain ⟨d, hd⟩ := hs i
    have h1 := hbd (lab d)
    rw [hlab.existsUnique_iff, htw, hd] at h1
    rw [show (⟨.inl (i : E), _⟩ : Set.range (cutLabel G M)) = lab d from
      Subtype.ext ((hlabM d i).2 hd).symm, h1]
    exact not_not.2 i.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun i j h => Subtype.ext (Sum.inl_injective (congrArg (fun e => e.1.1) h)), ?_⟩
    rintro ⟨⟨e, d, rfl⟩, he⟩
    have h1 : G.side d.1 d.2 ∈ M := by
      by_contra h
      exact he ((hbd (lab d)).2 ((hlab.existsUnique_iff d).2 ((htw d).2 h)))
    exact ⟨⟨_, h1⟩, Subtype.ext (Subtype.ext ((hlabM d ⟨_, h1⟩).2 rfl).symm)⟩
  refine ⟨S, _, F', _, hF', inferInstance, T, Equiv.ofBijective φ hφ, hT, hV, ?_⟩
  ext i j
  obtain ⟨i, rfl⟩ := hφ.2 i
  obtain ⟨j, rfl⟩ := hφ.2 j
  have hψ : ∀ i, (Equiv.ofBijective φ hφ).symm (φ i) = i :=
    (Equiv.ofBijective φ hφ).symm_apply_apply
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hψ, hψ]
  refine Eq.trans ?_ (congrFun (congrFun hadj (φ i).1) (φ j).1).symm
  rw [Canon.TriangleGluing.principalMatrix, G.skewAdjacency_eq_neg_of_labelling (side := G.side)
    (Equiv.refl E) (Equiv.refl F) (fun _ _ => rfl), neg_neg, adj, Surface.skewAdjacency,
    Matrix.of_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have h3 : ∀ d i, lab d = (φ i).1 ↔ G.side d.1 d.2 = i := fun d i =>
    Subtype.ext_iff.trans (hlabM d i)
  simp only [h3]
  rfl

/-- **Exchange matrices of marked surfaces**: a square matrix is an official one exactly if, with
other names of its indices, it is a surface matrix of the proofs. -/
theorem isMarkedSurfaceMatrix_iff {n : Type*} {A : Matrix n n ℤ} :
    Published2.Cluster.IsMarkedSurfaceMatrix A ↔
      ∃ (m : Type) (e : n ≃ m), TriangleGluing.IsSurfaceMatrix m (Matrix.reindex e e A) := by
  refine ⟨exists_isSurfaceMatrix, fun ⟨m, e, h⟩ => ?_⟩
  obtain ⟨S, hS, F, E, hF, hE, T, e', hT, h2, hA⟩ := isMarkedSurfaceMatrix_of_isSurfaceMatrix h
  exact ⟨S, hS, F, E, hF, hE, T, e.trans e', hT, h2, hA⟩

end Published2.Links.TriangleGluing
