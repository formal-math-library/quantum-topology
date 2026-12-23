/-
Boundary flats from a second tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FibreVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VertexTypes
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.VertexAssembly

/-!
# Two trees of tori

The group of a closed three-manifold acts on the tree of its characteristic tori, whose vertices are
hyperbolic, Seifert or Klein, and on the tree of some of them.  Let every edge of the second tree
have an end that is the vertex of a fibre class.  Then its edges are boundary flats at both ends: a
path of the first tree from one side of the edge to the other passes a piece whose group meets that
of the first end in the edge.

## Main results

* `UniversalPairing.IsFibreVertex.exists_inf_eq`: the piece on the other side of an edge.
* `UniversalPairing.IsTorusTree.isPieceVertex`: the edges are boundary flats.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {Γ V U : Type} [Group Γ] [MulAction Γ V] [MulAction Γ U] {T : SimpleGraph V}
  {R : SimpleGraph U}

/-- What fixes a vertex on each side of an edge fixes the edge. -/
theorem smul_eq_of_dist_lt (hT : T.IsTree) (hadj : PreservesAdj Γ T) {p q y z : V}
    (hpq : T.Adj p q) (hy : T.dist y p < T.dist y q) (hz : T.dist z q < T.dist z p) {g : Γ}
    (hgy : g • y = y) (hgz : g • z = z) : g • p = p ∧ g • q = q := by
  obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist y z
  obtain ⟨⟨⟨a, b⟩, hab⟩, hd, ha, hb⟩ := W.exists_boundary_dart {x | T.dist x p < T.dist x q} hy
    (not_lt.2 hz.le)
  have hfix : ∀ x ∈ W.support, g • x = x := fun x hx => by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    exact smul_eq_of_between hT hadj hgy hgz (dist_getVert hT W hW hi).2
  have hga := hfix a (W.dart_fst_mem_support_of_mem_darts hd)
  have hgb := hfix b (W.dart_snd_mem_support_of_mem_darts hd)
  -- the dart is the edge
  have h1 := hT.dist_eq_dist_add_one_of_adj a hpq
  have h2 := hT.dist_eq_dist_add_one_of_adj b hpq
  have h3 := hT.connected.dist_triangle (u := b) (v := a) (w := p)
  have h4 := hT.connected.dist_triangle (u := a) (v := b) (w := q)
  have h5 : T.dist a b = 1 := dist_eq_one_iff_adj.2 hab
  have h6 : T.dist p q = 1 := dist_eq_one_iff_adj.2 hpq
  have h7 := dist_comm (G := T) (u := b) (v := a)
  change T.dist a p < T.dist a q at ha
  change ¬ T.dist b p < T.dist b q at hb
  have h8 : T.dist a p = 0 := by
    by_contra h
    have h9 : Between T a q b := by
      unfold Between
      omega
    have := h9.dist_eq hT (z := p) (by unfold Between; omega) (by omega)
    omega
  rw [← hT.connected.dist_eq_zero_iff.1 h8,
    ← hT.connected.dist_eq_zero_iff.1 (show T.dist b q = 0 by omega)]
  exact ⟨hga, hgb⟩

/-- Let a property hold at one vertex of a tree of tori and not at another one.  Then it changes
between two vertices with the group of an edge in common; Klein vertices are passed by. -/
theorem IsTorusTree.exists_adj_of_not (hR : IsTorusTree Γ R)
    (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w) {P : U → Prop}
    {x z : U} (hx : ¬ IsKleinVertex Γ R x) (hz : ¬ IsKleinVertex Γ R z) (hPx : P x) (hPz : ¬ P z) :
    ∃ a b c, R.Adj a b ∧ ¬ IsKleinVertex Γ R a ∧ ¬ IsKleinVertex Γ R c ∧ P a ∧ ¬ P c ∧
      stabilizer Γ a ⊓ stabilizer Γ b ≤ stabilizer Γ c := by
  induction h : R.dist x z using Nat.strong_induction_on generalizing x with | _ n ih =>
  subst h
  have hxz : x ≠ z := fun e => hPz (e ▸ hPx)
  obtain ⟨a, ha, hda, -⟩ := hR.exists_adj hxz
  by_cases hKa : IsKleinVertex Γ R a
  · have haz : a ≠ z := fun e => hz (e ▸ hKa)
    obtain ⟨b, hb, hdb, -⟩ := hR.exists_adj haz
    have hKb := hKK hb hKa
    by_cases hPb : P b
    · exact ih _ (by omega) hKb hPb rfl
    · refine ⟨x, a, b, ha, hx, hKb, hPx, hPb, fun g hg => ?_⟩
      obtain ⟨k, c, hk, hc, hkc, hall, -⟩ := id hKa
      have hgb := hR.smul_adj g hb
      rw [hg.2] at hgb
      have hxb : x ≠ b := by
        rintro rfl
        omega
      have hgx : g • x = x := hg.1
      have h1 := hall x ha.symm
      have h2 := hall b hb
      have h3 := hall _ hgb
      have h4 : g • b ≠ x := fun e => hxb (smul_left_cancel g (hgx.trans e.symm))
      change g • b = b
      grind
  · by_cases hPa : P a
    · exact ih _ (by omega) hKa hPa rfl
    · exact ⟨x, a, a, ha, hx, hKa, hPx, hPa, inf_le_right⟩

variable (hT : IsTorusTree Γ T) (hd : ∀ d : PowerClass Γ, IsFibreClass d →
    ∃ v : V, stabilizer Γ d ≤ stabilizer Γ v) (hR : IsTorusTree Γ R)
  (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
  (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w)
include hT hd hR hV

/-- The pieces at the vertices of one tree fix vertices of the other one. -/
theorem IsTorusTree.exists_isPieceGroup {x : U} (hx : ¬ IsKleinVertex Γ R x) :
    ∃ (K : Subgroup Γ) (y : V), IsPieceGroup K ∧ stabilizer Γ x ≤ K ∧ K ≤ stabilizer Γ y := by
  rcases hV x with h | ⟨t, h⟩ | h
  · have hK := h.isSolidPiece hR.isCommutativeTree
    obtain ⟨y, hy, -⟩ := IsUnsplit.existsUnique_le_stabilizer hK.isRigidPiece.1 hT.isCommutativeTree
    exact ⟨_, y, .inl hK, le_rfl, hy⟩
  · obtain ⟨y, hy⟩ := hd _ h.isFibreClass
    exact ⟨_, y, .inr ⟨_, h.isFibreClass, rfl⟩, h.le_stabilizer, hy⟩
  · exact (hx h).elim

include hKK

/-- **The piece on the other side of an edge.** -/
theorem IsFibreVertex.exists_inf_eq {p q : V} {c : PowerClass Γ} (hp : IsFibreVertex T p c)
    (hpq : T.Adj p q) (hq : ¬ stabilizer Γ q ≤ stabilizer Γ p) :
    ∃ K : Subgroup Γ, IsPieceGroup K ∧ stabilizer Γ p ⊓ K = stabilizer Γ p ⊓ stabilizer Γ q := by
  obtain ⟨x, t, hx, rfl⟩ := (hR.isFibreClass_iff hV hKK).1 hp.isFibreClass
  obtain ⟨g, hgq, hgp⟩ := SetLike.not_le_iff_exists.1 hq
  have hadj : PreservesAdj Γ T := fun g _ _ h => hT.smul_adj g h
  have hpq1 : T.dist p p < T.dist p q := by
    rw [dist_self, dist_eq_one_iff_adj.2 hpq]
    exact one_pos
  have hxK : ¬ IsKleinVertex Γ R x := fun h =>
    (h.isEmpty_fibreClass hR).false hx.exists_fibreClass.choose
  have hxp : stabilizer Γ x ≤ stabilizer Γ p := hx.le_stabilizer.trans hp.stabilizer_eq.le
  -- the vertices on the side of `p`
  obtain ⟨a, b, z, hab, -, hz, ⟨K, y, -, haK, hKy, hy⟩, hPz, hle⟩ :=
    hR.exists_adj_of_not hKK (P := fun x => ∃ (K : Subgroup Γ) (y : V), IsPieceGroup K ∧
      stabilizer Γ x ≤ K ∧ K ≤ stabilizer Γ y ∧ T.dist y p < T.dist y q) (z := g • x) hxK
    (fun h => hxK (by simpa using h.smul (fun g _ _ h => hR.smul_adj g h) g⁻¹))
    ⟨_, p, .inr ⟨_, hp.isFibreClass, rfl⟩, hx.le_stabilizer, hp.stabilizer_eq.le, hpq1⟩ (by
      rintro ⟨K, y, -, h1, h2, h3⟩
      obtain ⟨k, l, hk, hl, hkl⟩ := hx.exists_not_commute
      have hfix : ∀ k : Γ, k • x = x → MulAut.conj g k • y = y ∧
          MulAut.conj g k • g • p = g • p := fun k hk => by
        have h4 : k • p = p := hxp hk
        refine ⟨h2 (h1 ?_), ?_⟩ <;> simp [mul_smul, hk, h4]
      obtain rfl : y = g • p := by
        by_contra h
        exact hkl ((commute_of_fix_two hT.isTree hadj hT.isCommutativeTree.commute h (hfix k hk).1
          (hfix k hk).2 (hfix l hl).1 (hfix l hl).2).of_map (MulAut.conj g).injective)
      refine hgp (hT.isTree.connected.dist_eq_zero_iff.1 (Nat.lt_one_iff.1 (h3.trans_eq ?_)))
      rw [← dist_eq_one_iff_adj.2 (hT.smul_adj g hpq), mem_stabilizer_iff.1 hgq])
  obtain ⟨L, w, hL, hzL, hLw⟩ := hT.exists_isPieceGroup hd hR hV hz
  have hw : T.dist w q < T.dist w p := by
    have h1 : ¬ T.dist w p < T.dist w q := fun h => hPz ⟨L, w, hL, hzL, hLw, h⟩
    have h2 := hT.isTree.dist_eq_dist_add_one_of_adj w hpq
    omega
  have hE : stabilizer Γ a ⊓ stabilizer Γ b = stabilizer Γ p ⊓ stabilizer Γ q :=
    (hR.isFlat hV hKK hab).eq_of_le (hp.isFlat hT hpq) fun k hk =>
      smul_eq_of_dist_lt hT.isTree hadj hpq hy hw (hKy (haK hk.1)) (hLw (hzL (hle hk)))
  exact ⟨L, hL, le_antisymm (fun k hk => ⟨hk.1, (smul_eq_of_dist_lt hT.isTree hadj hpq hpq1 hw hk.1
    (hLw hk.2)).2⟩) (le_inf inf_le_left (hE.ge.trans (hle.trans hzL)))⟩

omit hd in
/-- **The edges are boundary flats**, if every edge has an end that is the vertex of a fibre class,
and the group of the other end is not contained in that of this end. -/
theorem IsTorusTree.isPieceVertex
    (hW : ∀ ⦃v w⦄, T.Adj v w → (∃ c, IsFibreVertex (Γ := Γ) T v c) ∨
      ∃ c, IsFibreVertex (Γ := Γ) T w c)
    (hq : ∀ ⦃v w c⦄, IsFibreVertex (Γ := Γ) T v c → T.Adj v w →
      (∀ d : PowerClass Γ, ¬ IsFibreVertex T w d) → ¬ stabilizer Γ w ≤ stabilizer Γ v) (v : V) :
    IsPieceVertex Γ T v where
  __ := hT.isCommutativeTree
  exists_stabilizer_le hd := hT.exists_stabilizer_le_of_isFibreVertex hW hd
  edge_mem w hvw := by
    by_cases hw : ∃ c, IsFibreVertex (Γ := Γ) T w c
    · obtain ⟨c, hc⟩ := hw
      refine ⟨?_, inf_le_left, .inl ⟨_, .inr ⟨c, hc.isFibreClass, hc.stabilizer_eq.symm⟩, rfl⟩⟩
      rw [inf_comm]
      exact hc.isFlat hT hvw.symm
    · obtain ⟨c, hc⟩ := (hW hvw).resolve_right hw
      exact ⟨hc.isFlat hT hvw, inf_le_left, .inl (hc.exists_inf_eq hT
        (fun _ => hT.exists_stabilizer_le_of_isFibreVertex hW) hR hV hKK hvw
        (hq hc hvw fun d hd => hw ⟨d, hd⟩))⟩

end UniversalPairing
