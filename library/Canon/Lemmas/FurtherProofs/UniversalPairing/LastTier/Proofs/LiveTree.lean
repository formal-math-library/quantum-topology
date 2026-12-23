/-
The marks of a union on the tree of the surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Subtrees

/-!
# The marks of a union on the tree of the surface

The fundamental group of a union of two manifolds with boundary `S` acts on the tree of `S`, and
every mark lives on a subtree.  Let the marks of a family live at a common vertex.  Then either all
of them come from the second part of the union, or they come from the first part and live together
at no other vertex.  In the second case an element of the group that carries the family to marks of
the first part belongs to the first part.

## Main definitions

* `UniversalPairing.BasedMarks.IsFree`: families that do not belong to one component of `S`.
* `UniversalPairing.UnionMarks.LiveTree`: the tree of the surface of a union, with the subtrees of
  the marks.

## Main results

* `UniversalPairing.UnionMarks.LiveTree.exists_or`: families with a common vertex.
-/

open Function Set BordismB MulAction SimpleGraph FundamentalGroup Canon.TreeSplitting
  LowDimensionalTopology.Splitting

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {C : Type}
  {M : ConnectedComponents S.carrier → Type} {R : Type} {s t : R → ConnectedComponents S.carrier}

/-- **Free families of points**: they do not all belong to one component of the boundary. -/
def BasedMarks.IsFree {A : SigmaManifold S} (W : BasedMarks A C M s t) {O : Type} (w : O → W.Pt) :
    Prop :=
  ∀ k (g : FundamentalGroup A.carrier W.base), ∃ o, ∀ z, w o ≠ g • W.mark k z

theorem BasedMarks.IsFree.smul {A : SigmaManifold S} {W : BasedMarks A C M s t} {O : Type}
    {w : O → W.Pt} (hw : W.IsFree w) (g : FundamentalGroup A.carrier W.base) :
    W.IsFree fun o => g • w o := fun k g' => by
  obtain ⟨o, ho⟩ := hw k (g⁻¹ * g')
  exact ⟨o, fun z e => ho z (by rw [mul_smul, ← e, inv_smul_smul])⟩

namespace UnionMarks

variable {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t} (U : UnionMarks V W) {x y : Bool}
  {a : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}

/-- **The tree of the surface** of a union, on which the fundamental group acts at the base point of
the first part, with the subtrees on which the marks live. -/
structure LiveTree (h : (A x).IsUnionAlong (A y) a b X i j) where
  /-- The vertices. -/
  Vertex : Type
  [action : MulAction (FundamentalGroup X.carrier (unionLeft h (W x).base)) Vertex]
  /-- The tree. -/
  tree : SimpleGraph Vertex
  isTree : tree.IsTree
  adj_smul : PreservesAdj (FundamentalGroup X.carrier (unionLeft h (W x).base)) tree
  /-- The vertices at which a mark lives. -/
  live : V.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base)) → Set Vertex
  isSubtree (w) : IsSubtree tree (live w)
  smul_mem_live (g) {w v} : v ∈ live w → g • v ∈ live (V.map (MulAut.conj g) w)
  /-- The vertex of the first part. -/
  left : Vertex
  stabilizer_left : stabilizer _ left = (FundamentalGroup.map (unionLeft h) (W x).base).range
  left_mem_live {w} : left ∈ live w ↔ w ∈ range (U.mark (isPart_left h))
  /-- The vertices of the second part. -/
  right : Path (unionLeft h (W x).base) (unionRight h (W y).base) → Vertex
  stabilizer_right (p) : stabilizer _ (right p) =
    ((fundamentalGroupMulEquivOfPath p).symm.toMonoidHom.comp
      (FundamentalGroup.map (unionRight h) (W y).base)).range
  right_mem_live {p w} : right p ∈ live w ↔
    V.map (fundamentalGroupMulEquivOfPath p) w ∈ range (U.mark (isPart_right h))
  right_ne_left (p) : right p ≠ left
  exists_smul_left {v} : v ∉ range right →
    ∃ g : FundamentalGroup X.carrier (unionLeft h (W x).base), g • left = v
  mem_range_right {v w} : tree.Adj v w → v ∈ range right ∨ w ∈ range right
  exists_smul_right {v} : tree.Adj left v →
    ∃ g k, v = FundamentalGroup.map (unionLeft h) (W x).base g • right (unionPath W h k)
  /-- A mark that lives at both ends of an edge belongs to a component of `S`. -/
  exists_mark {k w} : left ∈ live w → right (unionPath W h k) ∈ live w →
    ∃ z, U.mark (isPart_left h) ((W x).mark k z) = w

namespace LiveTree

variable {U} {h : (A x).IsUnionAlong (A y) a b X i j} (T : U.LiveTree h) {O : Type}
  {w : O → (W x).Pt}

instance : MulAction (FundamentalGroup X.carrier (unionLeft h (W x).base)) T.Vertex :=
  T.action

theorem smul_mem_live_iff {g : FundamentalGroup X.carrier (unionLeft h (W x).base)}
    {w : V.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base))} {v : T.Vertex} :
    g • v ∈ T.live w ↔ v ∈ T.live (V.map (MulAut.conj g⁻¹) w) := by
  constructor <;> intro hv
  · have h1 := T.smul_mem_live g⁻¹ hv
    rwa [inv_smul_smul] at h1
  · have h1 := T.smul_mem_live g hv
    have h2 : MulAut.conj g * MulAut.conj g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [← V.map_trans] at h1
    exact (congrArg (fun e => V.map e w) h2).trans (V.map_refl _) ▸ h1

/-- The points of a free family live together only at the vertex of the first part. -/
theorem eq_left (hinj : Injective (U.mark (isPart_left h))) (hw : (W x).IsFree w) {v : T.Vertex}
    (hv : ∀ o, v ∈ T.live (U.mark (isPart_left h) (w o))) : v = T.left := by
  by_contra hne
  obtain ⟨u, hu, hud⟩ := exists_adj_dist_add_one T.isTree.connected (Ne.symm hne)
  have hleft : ∀ w, T.left ∈ T.live (U.mark (isPart_left h) w) := fun w =>
    T.left_mem_live.2 ⟨w, rfl⟩
  obtain ⟨g, k, rfl⟩ := T.exists_smul_right hu
  obtain ⟨o, ho⟩ := hw k g
  have h1 := (T.isSubtree _).mem_of_between (hleft (w o)) (hv o) (show _ + _ = _ by
    rw [dist_eq_one_iff_adj.2 hu, add_comm, hud])
  have h2 := T.smul_mem_live (FundamentalGroup.map (unionLeft h) _ g)⁻¹ h1
  rw [inv_smul_smul, ← map_inv, ← U.mark_smul] at h2
  obtain ⟨z, hz⟩ := T.exists_mark (hleft _) h2
  exact ho z (by rw [hinj hz, smul_inv_smul])

/-- Points that live together only at the vertex of the first part are a free family. -/
theorem isFree (hw : ∀ v, (∀ o, v ∈ T.live (U.mark (isPart_left h) (w o))) → v = T.left) :
    (W x).IsFree w := fun k g => by
  by_contra! hno
  have h1 : ∀ z, T.right (unionPath W h k) ∈ T.live (U.mark (isPart_left h) ((W x).mark k z)) :=
    fun z => T.right_mem_live.2 ⟨_, (U.map_path h k z).symm⟩
  have h2 := hw (FundamentalGroup.map (unionLeft h) _ g • T.right (unionPath W h k)) fun o => by
    obtain ⟨z, hz⟩ := hno o
    rw [hz, U.mark_smul]
    exact T.smul_mem_live _ (h1 z)
  have h3 : FundamentalGroup.map (unionLeft h) _ g ∈ stabilizer _ T.left :=
    T.stabilizer_left.ge ⟨g, rfl⟩
  exact T.right_ne_left _ (MulAction.injective _ (h2.trans h3.symm))

include T in
/-- The marks of a free family do not all come from the second part. -/
theorem exists_notMem_range (hinj : Injective (U.mark (isPart_left h))) (hw : (W x).IsFree w)
    (p : Path (unionLeft h (W x).base) (unionRight h (W y).base)) :
    ∃ o, V.map (fundamentalGroupMulEquivOfPath p) (U.mark (isPart_left h) (w o)) ∉
      range (U.mark (isPart_right h)) := by
  by_contra! hno
  exact T.right_ne_left p (T.eq_left hinj hw fun o => T.right_mem_live.2 (hno o))

include T in
/-- **An element that carries a family to a free family** of marks of the first part belongs to this
part. -/
theorem exists_map_eq (hinj : Injective (U.mark (isPart_left h))) {w' : O → (W x).Pt}
    (hw' : (W x).IsFree w') {g : FundamentalGroup X.carrier (unionLeft h (W x).base)}
    (hg : ∀ o, V.map (MulAut.conj g) (U.mark (isPart_left h) (w o)) =
      U.mark (isPart_left h) (w' o)) :
    ∃ g₀, FundamentalGroup.map (unionLeft h) _ g₀ = g := by
  refine T.stabilizer_left.le (T.eq_left hinj hw' fun o => ?_)
  rw [← hg]
  exact T.smul_mem_live g (T.left_mem_live.2 ⟨_, rfl⟩)

/-- **Marks with a common vertex** all come from the second part, or they are a free family of the
first part. -/
theorem exists_or {w : O → V.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base))}
    {v : T.Vertex} (hv : ∀ o, v ∈ T.live (w o)) :
    (∃ p, ∀ o, V.map (fundamentalGroupMulEquivOfPath p) (w o) ∈ range (U.mark (isPart_right h))) ∨
      ∃ g w', (W x).IsFree w' ∧
        ∀ o, V.map (MulAut.conj g) (w o) = U.mark (isPart_left h) (w' o) := by
  have hS : IsSubtree T.tree {v | ∀ o, v ∈ T.live (w o)} :=
    ⟨⟨v, hv⟩, fun _ _ _ hx hy hz o => (T.isSubtree _).mem_of_between (hx o) (hy o) hz⟩
  by_cases hr : ∃ p, ∀ o, T.right p ∈ T.live (w o)
  · exact .inl (hr.imp fun p hp o => T.right_mem_live.1 (hp o))
  obtain ⟨u, hu⟩ := (hS.exists_mem_or_eq_singleton T.isTree fun _ _ =>
    T.mem_range_right).resolve_left fun ⟨_, h1, p, h2⟩ => hr ⟨p, h2 ▸ h1⟩
  have hmem : ∀ o, u ∈ T.live (w o) := hu.ge rfl
  obtain ⟨g, rfl⟩ := T.exists_smul_left (v := u) fun ⟨p, hp⟩ => hr ⟨p, hp ▸ hmem⟩
  choose w' hw' using fun o => T.left_mem_live.1 (T.smul_mem_live_iff.1 (hmem o))
  refine .inr ⟨g⁻¹, w', T.isFree fun v hv => smul_left_cancel g (hu.le fun o => ?_),
    fun o => (hw' o).symm⟩
  exact T.smul_mem_live_iff.2 (hw' o ▸ hv o)

end LiveTree

end UnionMarks

end UniversalPairing
