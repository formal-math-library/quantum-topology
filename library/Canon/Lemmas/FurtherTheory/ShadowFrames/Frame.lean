/-
The vertex-and-edge factor for arbitrary dual families.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.Germs
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.Symmetry

/-!
# The contraction of a frame

With one vector at the first end of every singular edge and one of the opposite space, the germs
get vectors and the vertices values.  The product of the values is linear in each of the vectors
when every singular vertex has valence two or four, so its sum over dual families at the edges
does not depend on the families: it is the vertex-and-edge factor.

## Main definitions

* `FurtherTheory.ShadowFrames.germVectorOf`, `FurtherTheory.ShadowFrames.pairValueOf`,
  `FurtherTheory.ShadowFrames.quadValueOf`: germs and vertices for given vectors at the edges.
* `FurtherTheory.ShadowFrames.nodeValue`: the value at a vertex of valence two or four.
* `FurtherTheory.ShadowFrames.edgeForm`: the pairing of the two spaces of an edge.

## Main results

* `FurtherTheory.ShadowFrames.vertexEdgeFactor_eq_sum`: the factor for any dual families.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation) (F : T.GermFrame)
  (col : Finset E → ι)

/-- The space of the first germ of an edge. -/
abbrev firstSpace (e : FirstEnds F) : Type v :=
  germSpace V ε F col e.1.1 e.1.2

/-- The space opposite to that of the first germ of an edge. -/
abbrev secondSpace (e : FirstEnds F) : Type v :=
  multiplicitySpace V (negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 2)))
    (negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 1)))
    (negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 0)))

open Classical in
/-- The vector at the germ `w x` for given vectors at the two ends of every edge. -/
def germVectorOf (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e) (w x : E) :
    germSpace V ε F col w x :=
  if h : T.IsSingularEdge w x ∧ F.isFirst w x then u ⟨(w, x), h⟩
  else if h : T.IsSingularEdge x w ∧ F.isFirst x w then
    relist k V r (germLeg ε col w x) ![F.side x w 2, F.side x w 1, F.side x w 0] (F.side w x)
      (recast V (u' ⟨(x, w), h⟩))
  else 0

/-- The vertices of valence two and four. -/
abbrev Nodes (T : SimplicialComplex ℝ E) : Type _ :=
  {w : E // (T.branches w).ncard = 2} ⊕ {w : E // (T.branches w).ncard = 4}

/-- The number at a vertex of valence two for given vectors at the germs. -/
def pairValueOf (vec : ∀ w x, germSpace V ε F col w x) (w : E) : k :=
  multiplicityPairing k θ V (vec w (F.pairNumbering w 0)) (recast V (vec w (F.pairNumbering w 1)))

/-- The number at a true vertex for given vectors at the germs. -/
def quadValueOf (vec : ∀ w x, germSpace V ε F col w x) (w : E) : k :=
  let leg := fun p i =>
    germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)
  let v := fun p => vec w (F.quadNumbering w p)
  normalisedSixJ k θ V (a := leg 0 0) (b := leg 0 1) (c := leg 0 2) (d := leg 1 1)
    (e := leg 1 2) (f := leg 2 1) (v 0) (recast V (v 1)) (recast V (v 2)) (recast V (v 3))

/-- The value at a vertex of valence two or four. -/
def nodeValue (vec : ∀ w x, germSpace V ε F col w x) : Nodes T → k
  | .inl w => pairValueOf k θ V ε F col vec w
  | .inr w => quadValueOf k θ V ε F col vec w

/-- The vertex of a node. -/
def nodePoint : Nodes T → E
  | .inl w => w
  | .inr w => w

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- The pairing of the two spaces of an edge. -/
def edgeForm (e : FirstEnds F) : firstSpace V ε F col e →ₗ[k] secondSpace V ε F col e →ₗ[k] k :=
  pairForm k (tripleCap (legPairing θ V (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 0)))
    (legPairing θ V (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 1)))
    (legPairing θ V (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 2))))

variable {k θ V r ε F col}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- Composites of linear maps are linear. -/
theorem isLinearMap_comp {M N P : Type*} {_ : AddCommMonoid M} {_ : Module k M}
    {_ : AddCommMonoid N} {_ : Module k N} {_ : AddCommMonoid P} {_ : Module k P} {f : N → P}
    {g : M → N} (hf : IsLinearMap k f) (hg : IsLinearMap k g) : IsLinearMap k fun m => f (g m) :=
  ⟨fun a b => by rw [hg.map_add, hf.map_add], fun a b => by rw [hg.map_smul, hf.map_smul]⟩

/-- The value at a vertex is linear in the vector at each of its germs: if fields of vectors
agree off the germ `w₀ x₀` and are linear there, the value at `w₀` is linear. -/
theorem isLinearMap_nodeValue {M : Type*} [AddCommGroup M] [Module k M] (n : Nodes T) {x₀ : E}
    (hx : x₀ ∈ T.branches (nodePoint n)) (vec : M → ∀ w x, germSpace V ε F col w x)
    (hlin : IsLinearMap k fun m => vec m (nodePoint n) x₀)
    (hconst : ∀ x, x ≠ x₀ → ∀ m m', vec m (nodePoint n) x = vec m' (nodePoint n) x) :
    IsLinearMap k fun m => nodeValue k θ V ε F col (vec m) n := by
  have hc : ∀ {x y z x' y' z'},
      IsLinearMap k (recast V : multiplicitySpace V x y z → multiplicitySpace V x' y' z') :=
    fun {x y z x' y' z'} => isLinearMap_recast V
  obtain ⟨w, hw⟩ | ⟨w, hw⟩ := n <;>
    simp only [nodePoint, nodeValue, pairValueOf, quadValueOf] at hx hlin hconst ⊢
  · obtain ⟨p, rfl⟩ := (F.pair_spec w hw).1.symm.subset hx
    have hi := injective_of_range_ncard _ (F.pair_spec w hw).1 hw
    have hne : ∀ q, q ≠ p → ∀ m, vec m w (F.pairNumbering w q) = vec 0 w (F.pairNumbering w q) :=
      fun q hq m => hconst _ (hi.ne hq) m 0
    simp only [multiplicityPairing_eq_pairForm]
    fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hlin hne
    · simp only [hne 1 (by decide)]
      exact isLinearMap_comp ((pairForm k (tripleCap _ _ _)).flip _).isLinear hlin
    · simp only [hne 0 (by decide)]
      exact isLinearMap_comp (pairForm k (tripleCap _ _ _) _).isLinear (isLinearMap_comp hc hlin)
  · obtain ⟨p, rfl⟩ := (F.quad_spec w hw).1.symm.subset hx
    have hi := injective_of_range_ncard _ (F.quad_spec w hw).1 hw
    have hne : ∀ q, q ≠ p → ∀ m, vec m w (F.quadNumbering w q) = vec 0 w (F.quadNumbering w q) :=
      fun q hq m => hconst _ (hi.ne hq) m 0
    fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hlin hne
    · simp only [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]
      exact (isLinearMap_comp
        (TetrahedralSymbol.isLinearMap_normalisedSixJ_first (k := k) V θ _ _ _) hlin :)
    · simp only [hne 0 (by decide), hne 2 (by decide), hne 3 (by decide)]
      exact (isLinearMap_comp
        (TetrahedralSymbol.isLinearMap_normalisedSixJ_second (k := k) V θ _ _ _)
        (isLinearMap_comp hc hlin) :)
    · simp only [hne 0 (by decide), hne 1 (by decide), hne 3 (by decide)]
      exact (isLinearMap_comp
        (TetrahedralSymbol.isLinearMap_normalisedSixJ_third (k := k) V θ _ _ _)
        (isLinearMap_comp hc hlin) :)
    · simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide)]
      exact (isLinearMap_comp
        (TetrahedralSymbol.isLinearMap_normalisedSixJ_fourth (k := k) V θ _ _ _)
        (isLinearMap_comp hc hlin) :)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The value at a vertex only sees the vectors at its germs. -/
theorem nodeValue_congr {vec vec' : ∀ w x, germSpace V ε F col w x} (n : Nodes T)
    (h : ∀ x, vec (nodePoint n) x = vec' (nodePoint n) x) :
    nodeValue k θ V ε F col vec n = nodeValue k θ V ε F col vec' n := by
  obtain n | n := n <;> simp only [nodePoint] at h <;>
    simp only [nodeValue, pairValueOf, quadValueOf, h]

omit [DecidableEq E] in
/-- A node for every singular vertex, when all have valence two or four. -/
theorem exists_node (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4) {w x : E} (h : T.IsSingularEdge w x) :
    ∃ n : Nodes T, nodePoint n = w :=
  (hval w x h).elim (fun h => ⟨.inl ⟨w, h⟩, rfl⟩) fun h => ⟨.inr ⟨w, h⟩, rfl⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- Two nodes have two vertices. -/
theorem nodePoint_injective : Function.Injective (nodePoint (T := T)) := by
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) (rfl : a = b) <;> first | rfl | omega

/-- The product over all vertices is linear in the vector at one germ. -/
theorem isLinearMap_prod_nodeValue [Fintype (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {M : Type*} [AddCommGroup M] [Module k M] {w₀ x₀ : E} (hx : T.IsSingularEdge w₀ x₀)
    (vec : M → ∀ w x, germSpace V ε F col w x) (hlin : IsLinearMap k fun m => vec m w₀ x₀)
    (hconst : ∀ w x, (w, x) ≠ (w₀, x₀) → ∀ m m', vec m w x = vec m' w x) :
    IsLinearMap k fun m => ∏ n, nodeValue k θ V ε F col (vec m) n := by
  classical
  obtain ⟨n₀, rfl⟩ := exists_node hval hx
  have e : ∀ m, ∏ n, nodeValue k θ V ε F col (vec m) n =
      nodeValue k θ V ε F col (vec m) n₀ *
        ∏ n ∈ Finset.univ.erase n₀, nodeValue k θ V ε F col (vec 0) n := by
    intro m
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n₀)]
    refine congrArg _ (Finset.prod_congr rfl fun n hn => nodeValue_congr n fun x => ?_)
    exact hconst _ x (fun h => (Finset.ne_of_mem_erase hn) (nodePoint_injective
      (congrArg Prod.fst h))) m 0
  have l := isLinearMap_nodeValue (θ := θ) n₀ hx vec hlin
    fun x hx => hconst _ x fun h => hx (congrArg Prod.snd h)
  simp only [e]
  exact ⟨fun a b => by rw [l.map_add, add_mul],
    fun a b => by rw [l.map_smul, smul_mul_assoc]⟩

section Sum

variable (hT : T.faces.Finite)

include hT

omit [DecidableEq E] in
/-- The points of the faces of a finite complex are finitely many. -/
theorem finite_vertices : {w : E | ∃ t ∈ T.faces, w ∈ t}.Finite :=
  (hT.biUnion fun t _ => t.finite_toSet).subset fun _ ⟨_, ht, hw⟩ => mem_biUnion ht hw

omit [DecidableEq E] hT in
/-- The singular edges of a complex join its points. -/
theorem exists_face_of_isSingularEdge {w x : E} (h : T.IsSingularEdge w x) :
    (∃ t ∈ T.faces, w ∈ t) ∧ ∃ t ∈ T.faces, x ∈ t := by
  obtain ⟨t, ht, -, hwt, hxt⟩ := Set.encard_ne_zero.1
    (fun h0 => absurd (h0 ▸ h.2) (by norm_num))
  exact ⟨⟨t, ht, hwt⟩, ⟨t, ht, hxt⟩⟩

omit [DecidableEq E] in
/-- Finitely many vertices have valence two or four. -/
theorem finite_nodes : Finite (Nodes T) := by
  have hsub : ∀ w : E, 0 < (T.branches w).ncard → w ∈ {w : E | ∃ t ∈ T.faces, w ∈ t} := fun w h =>
    (exists_face_of_isSingularEdge (Set.nonempty_of_ncard_ne_zero h.ne').choose_spec).1
  have h2 : Finite {w : E // (T.branches w).ncard = 2} :=
    ((finite_vertices hT).subset fun w (h : (T.branches w).ncard = 2) =>
      hsub w (by omega)).to_subtype
  have h4 : Finite {w : E // (T.branches w).ncard = 4} :=
    ((finite_vertices hT).subset fun w (h : (T.branches w).ncard = 4) =>
      hsub w (by omega)).to_subtype
  infer_instance

/-- Finitely many edges are singular. -/
theorem finite_firstEnds (F : T.GermFrame) : Finite (FirstEnds F) :=
  (((finite_vertices hT).prod (finite_vertices hT)).subset fun e
    (h : T.IsSingularEdge e.1 e.2 ∧ F.isFirst e.1 e.2) =>
      exists_face_of_isSingularEdge h.1).to_subtype

end Sum

/-- **The vertex-and-edge factor for any dual families at the edges.** -/
theorem vertexEdgeFactor_eq_sum [Fintype (FirstEnds F)] [Fintype (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {κ : FirstEnds F → Type*} [∀ e, Fintype (κ e)]
    (b : ∀ e, κ e → firstSpace V ε F col e) (b' : ∀ e, κ e → secondSpace V ε F col e)
    (hb : ∀ e, IsDualPair (edgeForm k θ V ε F col e) (b e) (b' e)) :
    vertexEdgeFactor k θ V r ε F col =
      ∑ p : ∀ e, κ e, ∏ n, nodeValue k θ V ε F col
        (germVectorOf k V r ε F col (fun e => b e (p e)) fun e => b' e (p e)) n := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let vec := fun (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e) =>
    germVectorOf k V r ε F col u u'
  let val := fun u u' => ∏ n, nodeValue k θ V ε F col (vec u u') n
  have h₁ : ∀ [DecidableEq (FirstEnds F)] u' (e : FirstEnds F) (u : ∀ e, firstSpace V ε F col e),
      IsLinearMap k fun m => val (Function.update u e m) u' := by
    intro _ u' e u
    have ev : ∀ m, vec (Function.update u e m) u' e.1.1 e.1.2 = m := fun m => by
      simp only [vec, germVectorOf, dif_pos e.2]
      exact Function.update_self ..
    refine isLinearMap_prod_nodeValue hval e.2.1 _ ⟨fun a b => by rw [ev, ev, ev],
      fun a b => by rw [ev, ev]⟩ fun w x hne m m' => ?_
    simp only [vec, germVectorOf]
    split_ifs with h h' <;> try rfl
    rw [Function.update_of_ne, Function.update_of_ne] <;>
      exact fun he => hne (congrArg Subtype.val he)
  have h₂ : ∀ [DecidableEq (FirstEnds F)] u (e : FirstEnds F) (u' : ∀ e, secondSpace V ε F col e),
      IsLinearMap k fun m => val u (Function.update u' e m) := by
    intro _ u e u'
    have hn : ¬(T.IsSingularEdge e.1.2 e.1.1 ∧ F.isFirst e.1.2 e.1.1) := fun h =>
      ((F.isFirst_spec _ _ e.2.1).1 e.2.2) h.2
    have hs : T.IsSingularEdge e.1.2 e.1.1 := by
      refine ⟨e.2.1.1.symm, ?_⟩
      simpa only [and_comm (a := e.1.2 ∈ _)] using e.2.1.2
    let L := relistLinear V k r (germLeg ε col e.1.2 e.1.1)
      ![F.side e.1.1 e.1.2 2, F.side e.1.1 e.1.2 1, F.side e.1.1 e.1.2 0] (F.side e.1.2 e.1.1)
      (x := negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 2)))
      (y := negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 1)))
      (z := negLeg (germLeg ε col e.1.1 e.1.2 (F.side e.1.1 e.1.2 0)))
    have ev : ∀ m, vec u (Function.update u' e m) e.1.2 e.1.1 = L m := fun m => by
      simp only [vec, germVectorOf, dif_neg hn, dif_pos e.2]
      rw [Function.update_self]
      simp only [L, relistLinear, LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply]
    refine isLinearMap_prod_nodeValue hval hs _ ⟨fun a b => by rw [ev, ev, ev, map_add],
      fun a b => by rw [ev, ev, map_smul]⟩ fun w x hne m m' => ?_
    simp only [vec, germVectorOf]
    split_ifs with h h' <;> try rfl
    rw [Function.update_of_ne, Function.update_of_ne] <;>
      exact fun he => hne (Prod.ext (congrArg (·.1.2) he) (congrArg (·.1.1) he))
  let G : (∀ e, firstSpace V ε F col e) → MultilinearMap k (secondSpace V ε F col) k := fun u =>
    { toFun := fun u' => val u u'
      map_update_add' := fun u' e a b => (h₂ u e u').map_add a b
      map_update_smul' := fun u' e a b => (h₂ u e u').map_smul a b }
  let M : MultilinearMap k (firstSpace V ε F col) (MultilinearMap k (secondSpace V ε F col) k) :=
    { toFun := G
      map_update_add' := fun u e a b => MultilinearMap.ext fun u' => by
        simpa [G] using (h₁ u' e u).map_add a b
      map_update_smul' := fun u e a b => MultilinearMap.ext fun u' => by
        simpa [G] using (h₁ u' e u).map_smul a b }
  classical
  choose c' hc' hdual using fun e : FirstEnds F =>
    exists_dual_multiplicityPairing V k θ
      (Module.Free.chooseBasis k (firstSpace V ε F col e))
  refine Eq.trans ?_ (sum_dualPair_eq (edgeForm k θ V ε F col) M _ _ b b' hc' hb)
  rw [vertexEdgeFactor, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hvec : germVector k θ V r ε F col s = vec
      (fun e => Module.Free.chooseBasis k (firstSpace V ε F col e) (s e))
      (fun e => c' e (s e)) := by
    funext w x
    simp only [vec, germVectorOf, germVector]
    split_ifs with h h' <;> try rfl
    exact congrArg (fun t => relist k V r _ _ _ (recast V t))
      (dualGermVector_eq V k θ _ _ (hdual ⟨(x, w), h'⟩ _))
  have : Finite {w : E // (T.branches w).ncard = 2} :=
    Finite.of_injective (Sum.inl : _ → Nodes T) Sum.inl_injective
  have : Finite {w : E // (T.branches w).ncard = 4} :=
    Finite.of_injective (Sum.inr : _ → Nodes T) Sum.inr_injective
  let _ := Fintype.ofFinite {w : E // (T.branches w).ncard = 2}
  let _ := Fintype.ofFinite {w : E // (T.branches w).ncard = 4}
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  show _ = ∏ n, nodeValue k θ V ε F col (vec _ _) n
  rw [← hvec]
  convert (Fintype.prod_sum_type fun n : _ ⊕ _ =>
    nodeValue k θ V ε F col (germVector k θ V r ε F col s) n).symm using 2 <;>
      first | rfl | (ext; simp)

end FurtherTheory.ShadowFrames

end
