import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyMap
import Canon.Lemmas.HigherCat.EdgeNaturality
import Canon.Lemmas.FurtherNotions.ClosedCellPaths
import Canon.Lemmas.FurtherNotions.ColouredBoundaryFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.MovingIntervals

/-!
# A family of bordisms with constant ends does not change the class

The class of a bordism with coloured boundary in the homotopy category is that of every bordism to
which it is joined by a family with constant ends.  Such a family may keep the bordism near its ends
only: the intervals at which it is cut are then made smaller.

Two paths of arrows with the same paths of sources and of targets have the same isomorphisms at
their ends.  So if the classes of their starts agree, then those of their ends do.  This is used for
a family with constant ends and the constant family, and for the families in which the smaller
intervals of two bordisms grow to the given ones.

## Main results

* `FurtherNotions.homOfEdge_eq_of_paths`, `FurtherNotions.ClosedCells.hom_eq_of_edges`: paths of arrows with
  the same paths of sources and of targets.
* `FurtherNotions.hom_eq_of_smaller`: bordisms with the same ends have the same class if they have the
  same class for smaller intervals.
* `FurtherNotions.hom_eq_of_family`: **the ends of a family of bordisms with constant ends have the same
  class.**
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle HigherBord
  FusionFieldTheory Set

universe u

namespace FurtherNotions

section Paths

/-- Two paths of arrows have the same path of sources and the same path of targets.  If the classes
of their starts agree, so do those of their ends. -/
theorem homOfEdge_eq_of_paths {X : NUpleSimplicialSpace.{u} 1} {γ γ' : Δ[1] ⟶ X.zeroSlice _⦋1⦌}
    {p q p' q' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₀ : intervalVertex 0 ≫ γ = SSet.const p)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const q) (h₀' : intervalVertex 0 ≫ γ' = SSet.const p')
    (h₁' : intervalVertex 1 ≫ γ' = SSet.const q')
    (h : ∀ j : Fin 2, γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      γ' ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)
    (H : ∀ {x y : X.Obj} (hs ht hs' ht'),
      hoCat.homOfEdge (x := x) (y := y) p hs ht = hoCat.homOfEdge p' hs' ht')
    {x y : X.Obj} (hs ht hs' ht') :
    hoCat.homOfEdge (x := x) (y := y) q hs ht = hoCat.homOfEdge q' hs' ht' := by
  have hv : ∀ {α : Δ[1] ⟶ X.zeroSlice _⦋1⦌} {i : Fin 2} {a : (X.zeroSlice _⦋1⦌) _⦋0⦌} {s : X.Obj}
      (j : Fin 2), intervalVertex i ≫ α = SSet.const a →
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a = X.objZero s →
      intervalVertex i ≫ α ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const (X.objZero s) := fun j ha hs => by
    rw [← Category.assoc, ha, SSet.const_comp]
    exact congrArg SSet.const hs
  obtain ⟨x₁, hx⟩ := X.bijective_objZero.2 (edgeSource X.zeroSlice p)
  obtain ⟨y₁, hy⟩ := X.bijective_objZero.2 (edgeTarget X.zeroSlice p)
  have he : ∀ j : Fin 2, (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) p' =
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) p := fun j => by
    have e := congrArg (fun f => SSet.yonedaEquiv (intervalVertex 0 ≫ f)) (h j)
    simp only [← Category.assoc, h₀, h₀', SSet.const_comp, SSet.yonedaEquiv_const] at e
    exact e.symm
  have sq := hoCat.homOfEdge_comp_pathClass h₀ h₁ rfl rfl hx.symm hy.symm hs ht
    (hv 0 h₀ hx.symm) (hv 0 h₁ hs) (hv 1 h₀ hy.symm) (hv 1 h₁ ht)
  have sq' := hoCat.homOfEdge_comp_pathClass h₀' h₁' (h 0).symm (h 1).symm ((he 0).trans hx.symm)
    ((he 1).trans hy.symm) hs' ht' (hv 0 h₀ hx.symm) (hv 0 h₁ hs) (hv 1 h₀ hy.symm) (hv 1 h₁ ht)
  have := hoCat.isIso_pathClass (γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hv 0 h₀ hx.symm) (hv 0 h₁ hs)
  exact (cancel_epi _).1 (sq.symm.trans ((congrArg (· ≫ _) (H _ _ _ _)).trans sq'))

/-- The ends of an edge of cells with unit faces have unit faces. -/
theorem hasUnitFaces_of_edge {k n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory} {p q : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (e : SSet.Edge p q) (h : HasUnitFaceFamily k A K (SSet.yonedaEquiv.symm e.edge)) :
    closedCells.HasUnitFaces k A K p ∧ closedCells.HasUnitFaces k A K q := by
  refine ⟨(hasUnitFaceFamily_const_iff k A K p).1 ?_, (hasUnitFaceFamily_const_iff k A K q).1 ?_⟩
  · rw [← intervalVertex_zero_comp_edge e]
    exact h.comp _
  · rw [← intervalVertex_one_comp_edge e]
    exact h.comp _

/-- Two edges of closed cells have the same sources and the same targets.  If the classes of their
starts agree, so do those of their ends. -/
theorem ClosedCells.hom_eq_of_edges {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}
    {p q p' q' : ((A.obj (1 : ℕ)).obj (op (ClosedCells.index k ⦋1⦌))) _⦋0⦌}
    (hp : ClosedCells.IsClosed k A p) (hp' : ClosedCells.IsClosed k A p')
    (hq : ClosedCells.IsClosed k A q) (hq' : ClosedCells.IsClosed k A q') (e : SSet.Edge p q)
    (e' : SSet.Edge p' q')
    (h : HasUnitFaceFamily k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (SSet.yonedaEquiv.symm e.edge))
    (h' : HasUnitFaceFamily k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (SSet.yonedaEquiv.symm e'.edge))
    (hends : ∀ j : Fin 2, ((A.obj (1 : ℕ)).map
        (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋1⦌) e.edge =
      ((A.obj (1 : ℕ)).map
        (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋1⦌) e'.edge)
    (H : ∀ {x y : (closedCells k (n := 1) A).Obj} (hs ht hs' ht'),
      ClosedCells.hom (x := x) (y := y) hp hs ht = ClosedCells.hom hp' hs' ht')
    {x y : (closedCells k (n := 1) A).Obj} (hs ht hs' ht') :
    ClosedCells.hom (x := x) (y := y) hq hs ht = ClosedCells.hom hq' hs' ht' := by
  obtain ⟨h₀, h₁⟩ := ClosedCells.intervalVertex_comp_familyLift e h hp hq
  obtain ⟨h₀', h₁'⟩ := ClosedCells.intervalVertex_comp_familyLift e' h' hp' hq'
  refine homOfEdge_eq_of_paths h₀ h₁ h₀' h₁' (fun j => ?_) H hs ht hs' ht'
  refine (familyLift_structureMap _ _ h).trans (Eq.symm ?_)
  refine eq_familyLift_of_eq (σ := SSet.yonedaEquiv.symm e'.edge ≫ (A.obj (1 : ℕ)).map
    (ClosedCells.indexMap k (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op) ?_
    (fun _ => familyLift_structureMap _ _ h') _
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine (hends j).symm.trans ?_
  exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm

end Paths

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- A family of bordisms with coloured boundary without points over its intervals in the first `k`
directions has unit faces there. -/
theorem hasUnitFaceFamily_of_notMem_Ioo {k m l : ℕ} {K : Fin m → SimplexCategory}
    (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋l⦌)
    (hp : ∀ z ∈ p.1.2 0, ∀ i : Fin (m + k), (i : ℕ) < k → ∀ t,
      z.1.1.2.1 i ∉ Ioo ((p.1.1 i).a t z.1.1.2.2) ((p.1.1 i).b t z.1.1.2.2)) :
    HasUnitFaceFamily k (PBordStrBdryGamma F E n (m + k)) K (SSet.yonedaEquiv.symm p) :=
  hasUnitFaceFamily_of_eq_empty p fun L χ i hi hχ => eq_empty_of_forall_notMem fun z hz => by
    have h : z.1.1.2.1 i ∈ Ioo ((p.1.1 i).a ((χ i).toOrderHom 0) z.1.1.2.2)
      ((p.1.1 i).b ((χ i).toOrderHom (Fin.last _)) z.1.1.2.2) := hz.2 i
    rw [hχ (Fin.last _) 0] at h
    exact hp z hz.1 i hi _ h

/-- Faces of two bordisms with the same intervals agree exactly when the bordisms agree over these
faces. -/
theorem reindex_eq_iff {d l : ℕ} {k k' : Fin d → ℕ} {p p' : StableBdryTuple F E n d 1 k l}
    (hI : p.1.1 = p'.1.1) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    p.reindex g = p'.reindex g ↔ ∀ z : GraphInf F E d l,
      z.1.1.2 ∈ boxFamily (fun i => (p.1.1 i).reindex (g i)) → (z ∈ p.1.2 0 ↔ z ∈ p'.1.2 0) := by
  obtain ⟨⟨I, G⟩, hp⟩ := p
  obtain ⟨⟨I', G'⟩, hp'⟩ := p'
  obtain rfl : I = I' := hI
  refine ⟨fun h z hz => ?_, fun h => Subtype.ext (Prod.ext rfl (funext fun β => ?_))⟩
  · have h1 := Set.ext_iff.1 (congrArg (fun q : StableBdryTuple F E n d 1 k' l => q.1.2 0) h) z
    exact ⟨fun hG => (h1.1 ⟨hG, hz⟩).1, fun hG => (h1.2 ⟨hG, hz⟩).1⟩
  · obtain rfl : β = 0 := Fin.eq_zero β
    exact Set.ext fun z => and_congr_left fun hz => h z hz

/-- Intervals that start inside those of `p` move inside them. -/
theorem movingIntervals_mem {d : ℕ} {K : Fin d → SimplexCategory}
    (p : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {J : ∀ i, IntSimplex (K i).len 0}
    (hJ : ∀ i j t, (p.1.1 i).a j t ≤ (J i).a j t ∧ (J i).b j t ≤ (p.1.1 i).b j t) (i : Fin d)
    (j : Fin ((K i).len + 1)) (s : ExtSimplex 1) (t : ExtSimplex 0) :
    (p.1.1 i).a j t ≤ (movingIntervals p J i).a j s ∧
      (movingIntervals p J i).b j s ≤ (p.1.1 i).b j t := by
  obtain rfl : t = ExtSimplex.map (fun _ => 0) s := Subsingleton.elim _ _
  have hw0 := Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 1] s)
  have hw1 := Real.smoothTransition.le_one (ExtSimplex.affine ![0, 1] s)
  obtain ⟨h1, h2⟩ := hJ i j (ExtSimplex.map (fun _ => 0) s)
  simp only [movingIntervals, IntSimplex.conv, IntSimplex.spatial_a, IntSimplex.spatial_b]
  constructor <;> nlinarith

/-- **Smaller intervals determine the class.**  Two bordisms `q` and `q'` with the same intervals
and the same ends have the same class if the bordisms `p` and `p'`, in which the intervals are
replaced by smaller ones, have. -/
theorem hom_eq_of_smaller
    {q q' p p' : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj
      (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
    (hq : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) q)
    (hq' : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) q') (hI : q'.1.1 = q.1.1)
    {J : ∀ i, IntSimplex (ClosedCells.index 3 ⦋1⦌ i).len 0}
    (hJ : ∀ i j t, (q.1.1 i).a j t ≤ (J i).a j t ∧ (J i).b j t ≤ (q.1.1 i).b j t)
    (hp : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p)
    (hp' : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p')
    (hpq : p.1 = (J, fun β => q.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily J}))
    (hpq' : p'.1 = (J, fun β => q'.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily J}))
    (H : ∀ {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj} (hs ht hs' ht'),
      ClosedCells.hom (x := x) (y := y) hp hs ht = ClosedCells.hom hp' hs' ht')
    {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj} (hs ht hs' ht') :
    ClosedCells.hom (x := x) (y := y) hq hs ht = ClosedCells.hom hq' hs' ht' := by
  have hM := movingIntervals_mem q hJ
  have hover : LiesOver (movingIntervals q J) fun i => (q.1.1 i).spatial fun _ => 0 :=
    fun i j s t h1 h2 => ⟨j, (hM i j s _).1.trans h1, h2.trans (hM i j s _).2⟩
  have hmove : movingIntervals q' J = movingIntervals q J := by
    unfold movingIntervals
    rw [hI]
  obtain ⟨p₁, e, h₁, he⟩ := exists_edge_movingIntervals q J hover
  obtain ⟨p₁', e', h₁', he'⟩ := exists_edge_movingIntervals q' J (by rwa [hmove, hI])
  obtain rfl : p = p₁ := Subtype.ext (hpq.trans h₁.symm)
  obtain rfl : p' = p₁' := Subtype.ext (hpq'.trans h₁'.symm)
  rw [hmove] at he'
  have hu : ∀ {r p : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj
      (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌} (_ : ClosedCells.IsClosed 3 _ r) (_ : r.1.1 = q.1.1)
      (e : SSet.Edge p r) (_ : e.edge.1 = (movingIntervals q J, fun β =>
        GraphInf.map (fun _ => 0) ⁻¹' r.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily (movingIntervals q J)})),
      HasUnitFaceFamily 3 (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (SSet.yonedaEquiv.symm e.edge) := by
    intro r p hr hrI e he
    refine hasUnitFaceFamily_of_notMem_Ioo (k := 3) (m := 1) e.edge fun z hz i hi t h => ?_
    refine notMem_Ioo_of_hasUnitFaces hr ((congrFun (congrArg Prod.snd he) 0).subset hz).1 hi t ?_
    have hi' := congrFun (congrArg Prod.fst he) i
    rw [hi'] at h
    rw [hrI]
    exact ⟨(hM i t _ _).1.trans_lt h.1, h.2.trans_le (hM i t _ _).2⟩
  refine ClosedCells.hom_eq_of_edges hp hp' hq hq' e e' (hu hq rfl e he) (hu hq' hI e' he')
    (fun j => ?_) H hs ht hs' ht'
  -- the faces of `q` and of `q'` in the last direction agree
  have hc : ∀ j : Fin 2, ((ClosedCells.space 3 (PBordStrBdryGamma F E n 4)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) (ClosedCells.cell hq) =
      ((ClosedCells.space 3 (PBordStrBdryGamma F E n 4)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) (ClosedCells.cell hq') :=
    Fin.forall_fin_two.2 ⟨hs.trans hs'.symm, ht.trans ht'.symm⟩
  have hf : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
        (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) q =
      (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
        (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) q' :=
    (closedCells.toCell_ofCell 3 (n := 1) _ _ _ _).symm.trans
      ((congrArg ((closedCells.toCell 3 (n := 1) _ _).app (op ⦋0⦌))
        ((ClosedCells.map_cell _ hq).symm.trans ((hc j).trans (ClosedCells.map_cell _ hq')))).trans
          (closedCells.toCell_ofCell 3 (n := 1) _ _ _ _))
  refine (reindex_eq_iff ((congrArg Prod.fst he).trans (congrArg Prod.fst he').symm) _).2
    fun z hz => ?_
  have h1 := (reindex_eq_iff hI.symm _).1 hf (GraphInf.map (fun _ => 0) z) fun i => ?_
  · exact (Set.ext_iff.1 (congrFun (congrArg Prod.snd he) 0) z).trans
      (Iff.trans (and_congr_left fun _ => h1)
        (Set.ext_iff.1 (congrFun (congrArg Prod.snd he') 0) z).symm)
  · have hz' := hz i
    rw [he] at hz'
    exact ⟨(hM i _ _ _).1.trans_lt hz'.1, hz'.2.trans_le (hM i _ _ _).2⟩

/-- The ends `p` and `p'` of a family of bordisms with constant intervals have the same class if the
family is constant over these. -/
theorem hom_eq_of_constant_ends
    {p p' : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
    (hp : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p)
    (hp' : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) p') (e : SSet.Edge p p')
    (h : HasUnitFaceFamily 3 (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (SSet.yonedaEquiv.symm e.edge))
    (hI : e.edge.1.1 = fun i => (p.1.1 i).spatial fun _ => 0)
    (hends : ∀ (j : Fin 2) (z : GraphInf F E 4 1), (z.1.1.2 ∈ boxFamily fun i =>
        (e.edge.1.1 i).reindex
          (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) i).toOrderHom) →
      (z ∈ e.edge.1.2 0 ↔ GraphInf.map (fun _ => 0) z ∈ p.1.2 0))
    {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj} (hs ht hs' ht') :
    ClosedCells.hom (x := x) (y := y) hp hs ht = ClosedCells.hom hp' hs' ht' := by
  have hid : (SSet.Edge.id p).edge = StableBdryTuple.spatial (fun _ => 0) p :=
    congrArg (StableBdryTuple.spatial · p) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  refine (ClosedCells.hom_eq_of_edges hp hp hp' hp e (SSet.Edge.id p) h ?_ (fun j => ?_)
    (fun _ _ _ _ => rfl) hs' ht' hs ht).symm
  · rw [hid]
    exact hasUnitFaceFamily_of_notMem_Ioo (k := 3) (m := 1) _ fun z hz i hi t =>
      notMem_Ioo_of_hasUnitFaces hp hz hi t
  · rw [hid]
    exact (reindex_eq_iff hI _).2 (hends j)

/-- **A family of bordisms with constant ends does not change the class.**  The family `ε` runs from
`q` to `q'`, which have the same intervals and the same ends.  In the last direction its intervals
`[a, b₀]` and `[a₁, b]` are smaller than theirs, and it is constant over them. -/
theorem hom_eq_of_family
    {q q' : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
    (hq : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) q)
    (hq' : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) q')
    {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj}
    (hs : edgeSource (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq) =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x)
    (ht : edgeTarget (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq) =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero y)
    (hs' : edgeSource (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq') =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x)
    (ht' : edgeTarget (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq') =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero y)
    {b₀ a₁ : ℝ}
    (hb₀ : b₀ ≤ (q.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0))
    (ha₁ : (q.1.1 3).a (1 : Fin 2) (ExtSimplex.vertex 0) ≤ a₁)
    (ε : StableBdryTuple F E n 4 1 (fun i => (ClosedCells.index 3 ⦋1⦌ i).len) 1)
    (hI : q'.1.1 = q.1.1)
    (hεI : ∀ i : Fin 4, (i : ℕ) < 3 → ε.1.1 i = (q.1.1 i).spatial fun _ => 0)
    (hεa : ∀ s, (ε.1.1 3).a (0 : Fin 2) s = (q.1.1 3).a (0 : Fin 2) (ExtSimplex.vertex 0) ∧
      (ε.1.1 3).a (1 : Fin 2) s = a₁)
    (hεb : ∀ s, (ε.1.1 3).b (0 : Fin 2) s = b₀ ∧
      (ε.1.1 3).b (1 : Fin 2) s = (q.1.1 3).b (1 : Fin 2) (ExtSimplex.vertex 0))
    (h₀ : (ε.spatial fun _ : Fin 1 => 0).1.2 = q.1.2)
    (h₁ : (ε.spatial fun _ : Fin 1 => 1).1.2 = q'.1.2)
    (hempty : ∀ z ∈ ε.1.2 0, ∀ i : Fin 4, (i : ℕ) < 3 → ∀ t,
      z.1.1.2.1 i ∉ Ioo ((ε.1.1 i).a t z.1.1.2.2) ((ε.1.1 i).b t z.1.1.2.2))
    (hconst : ∀ z : GraphInf F E 4 1, z.1.1.2.1 3 ≤ b₀ ∨ a₁ ≤ z.1.1.2.1 3 →
      (z ∈ ε.1.2 0 ↔ GraphInf.map (fun _ => 0) z ∈ q.1.2 0)) :
    ClosedCells.hom hq hs ht = ClosedCells.hom hq' hs' ht' := by
  -- the intervals of `ε` are constant
  let J : ∀ i : Fin 4, IntSimplex (ClosedCells.index 3 ⦋1⦌ i).len 0 :=
    fun i => (ε.1.1 i).spatial fun _ => 0
  have h3 : ∀ i : Fin 4, (i : ℕ) < 3 ∨ i = 3 := by decide
  have hi : ∀ i : Fin 4, (i : ℕ) < 3 → J i = q.1.1 i := fun i hi =>
    (congrArg (IntSimplex.spatial _) (hεI i hi)).trans (spatial_spatial_zero _ _)
  have hJ : ∀ i j t, (q.1.1 i).a j t ≤ (J i).a j t ∧ (J i).b j t ≤ (q.1.1 i).b j t := by
    intro i j t
    rcases h3 i with h | rfl
    · rw [hi i h]
      exact ⟨le_rfl, le_rfl⟩
    · obtain rfl : t = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      have h : ∀ j : Fin 2, (q.1.1 3).a j (ExtSimplex.vertex 0) ≤ (J 3).a j (ExtSimplex.vertex 0) ∧
          (J 3).b j (ExtSimplex.vertex 0) ≤ (q.1.1 3).b j (ExtSimplex.vertex 0) :=
        Fin.forall_fin_two.2 ⟨⟨(hεa _).1.ge, (hεb _).1.trans_le hb₀⟩,
          ⟨ha₁.trans (hεa _).2.ge, (hεb _).2.le⟩⟩
      exact h j
  have hε : ∀ i, ε.1.1 i = (J i).spatial fun _ => 0 := by
    intro i
    rcases h3 i with h | rfl
    · rw [hi i h, hεI i h]
    · have h : ∀ (j : Fin 2) s s', (ε.1.1 3).a j s = (ε.1.1 3).a j s' ∧
          (ε.1.1 3).b j s = (ε.1.1 3).b j s' := Fin.forall_fin_two.2
        ⟨fun s s' => ⟨(hεa s).1.trans (hεa s').1.symm, (hεb s).1.trans (hεb s').1.symm⟩,
          fun s s' => ⟨(hεa s).2.trans (hεa s').2.symm, (hεb s).2.trans (hεb s').2.symm⟩⟩
      exact IntSimplex.ext (funext fun j => funext fun s => (h j _ _).1)
        (funext fun j => funext fun s => (h j _ _).2)
  have hv : ∀ f : Fin 1 → Fin 2,
      (ε.spatial f).1 = (J, fun β => (ε.spatial f).1.2 β ∩ {z | z.1.1.2 ∈ boxFamily J}) := by
    intro f
    have h : (ε.spatial f).1.1 = J := funext fun i =>
      (congrArg (IntSimplex.spatial f) (hε i)).trans (spatial_spatial_zero _ _)
    rw [← h]
    exact Prod.ext rfl (funext fun β => (inter_eq_left.2 ((ε.spatial f).subset_box β)).symm)
  let e : SSet.Edge (X := ((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj
      (op (ClosedCells.index 3 ⦋1⦌))) (ε.spatial fun _ => 0) (ε.spatial fun _ => 1) :=
    ⟨ε, congrArg (StableBdryTuple.spatial · ε) (funext fun i => by rw [Fin.eq_zero i]; rfl),
      congrArg (StableBdryTuple.spatial · ε) (funext fun i => by rw [Fin.eq_zero i]; rfl)⟩
  have he : HasUnitFaceFamily 3 (PBordStrBdryGamma F E n 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) (SSet.yonedaEquiv.symm e.edge) :=
    hasUnitFaceFamily_of_notMem_Ioo (k := 3) (m := 1) ε hempty
  obtain ⟨hc, hc'⟩ := hasUnitFaces_of_edge (k := 3) (n := 1) (A := PBordStrBdryGamma F E n 4)
    (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) e he
  have hz : ∀ (j : Fin 2) (z : GraphInf F E 4 1), (z.1.1.2 ∈ boxFamily fun i => (ε.1.1 i).reindex
      (ClosedCells.indexMap 3 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) i).toOrderHom) →
        z.1.1.2.1 3 ≤ b₀ ∨ a₁ ≤ z.1.1.2.1 3 := Fin.forall_fin_two.2
    ⟨fun z h => Or.inl ((h 3).2.trans_eq (hεb _).1).le,
      fun z h => Or.inr ((hεa _).2.symm.trans_lt (h 3).1).le⟩
  refine hom_eq_of_smaller hq hq' hI hJ hc hc' ((hv _).trans (by rw [h₀]))
    ((hv _).trans (by rw [h₁])) (fun hs ht hs' ht' => hom_eq_of_constant_ends hc hc' e he
      (funext hε) (fun j z h => (hconst z (hz j z h)).trans ?_) hs ht hs' ht') hs ht hs' ht'
  rw [h₀]

end FurtherNotions
