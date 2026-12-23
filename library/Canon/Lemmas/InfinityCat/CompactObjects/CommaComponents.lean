import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.SSet.ConstantMaps

/-!
# Components of a comma object under a vertex

For a vertex `x` of a quasicategory `X` and a map `q : F ⟶ X`, a vertex of the comma object of
`x` and `q` has a vertex `s` of `F` below it and a morphism `x ⟶ q s` in the homotopy category.
Two vertices are joined by an edge over `η` exactly when composition with the image of `η` carries
the one morphism to the other.  So the maps from the comma object to a constant simplicial set are
the functions of these pairs that are invariant under the edges of `F`.

## Main results

* `SSet.commaArrow`: the pair of a vertex.
* `SSet.exists_commaArrow_eq`: every pair occurs.
* `SSet.exists_commaArrow_eq_comp`: edges of the comma object preserve the pairs up to the edges
  of `F`.
* `SSet.nonempty_edge_of_commaArrow`: and every such relation is given by an edge.
* `SSet.exists_toConst`: functions constant on edges are maps to constant simplicial sets.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

namespace SSet

/-- A function of the vertices that is constant along edges is a map to a constant simplicial
set. -/
theorem exists_toConst {A : SSet.{u}} {T : Type u} (f : A _⦋0⦌ → T)
    (hf : ∀ {a b : A _⦋0⦌}, Edge a b → f a = f b) :
    ∃ φ : A ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T, ∀ a : A _⦋0⦌, φ.app _ a = f a := by
  have key : ∀ {n : ℕ} (y : A _⦋n⦌) (i : Fin (n + 1)),
      f (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y) =
        f (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) := fun {n} y i =>
    hf (Edge.mk (A.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le _)).op y)
      (by
        rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => A.map θ.op y) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl))))
      (by
        rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => A.map θ.op y) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))))
  refine ⟨{ app := fun n => ↾fun y => f (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)
            naturality := ?_ }, fun a => ?_⟩
  · rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ g
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    change f (A.map _ (A.map g y)) = f (A.map _ y)
    rw [← Functor.map_comp_apply, key y (g.unop 0)]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋m⦌ => f (A.map θ.op y)) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => rfl)))
  · refine congrArg f
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => A.map θ.op a) (Subsingleton.elim _ (𝟙 _))).trans ?_)
    simp

variable {X F : SSet.{u}} [Quasicategory X] {x : X _⦋0⦌} {q : F ⟶ X}

/-- The class of an edge in the homotopy category. -/
abbrev edgeClass {a b : X _⦋0⦌} (e : Edge a b) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) a ⟶
      Truncated.HomotopyCategory.mk b :=
  Truncated.HomotopyCategory.homMk e.toTruncated

omit [Quasicategory X] in
/-- A homotopy of maps out of the point is the homotopy of its one component. -/
theorem eq_constEdge (h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) {a b : X _⦋0⦌} (e : Edge a b)
    (he : e.edge = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ h)) :
    h = constEdge Δ[0] e := by
  rw [constEdge, he, Equiv.symm_apply_apply, ← Category.assoc]
  refine (Category.id_comp h).symm.trans (congrArg (· ≫ h) ?_)
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- Homotopies of edges out of the point compose exactly when the edges do. -/
theorem constCls_comp_iff {a b c : X _⦋0⦌} (d : Edge a b) (e : Edge b c) (f : Edge a c) :
    constCls (Δ[0] : SSet.{u}) d ≫ constCls Δ[0] e = constCls Δ[0] f ↔
      edgeClass d ≫ edgeClass e = edgeClass f := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
      (a₀ := ι₀_constEdge d) (a₁ := ι₁_constEdge d) (b₀ := ι₀_constEdge e) (b₁ := ι₁_constEdge e)
      (c₀ := ι₀_constEdge f) (c₁ := ι₁_constEdge f) h₂ h₀ h₁ (stdSimplex.obj₀Equiv.symm 0)
    have hedge : ∀ {p r : X _⦋0⦌} (g : Edge p r),
        yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          constEdge (Δ[0] : SSet.{u}) g) = g.edge := fun g => by
      rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have hc : ∀ p : X _⦋0⦌, (const p : (Δ[0] : SSet.{u}) ⟶ X).app _
        (stdSimplex.obj₀Equiv.symm 0) = p := fun p => const_app_zero p _
    exact Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := d) (e₁₂ := e) (e₀₂ := f) s.simplex
        (s.d₂.trans (hedge d)) (s.d₀.trans (hedge e)) (s.d₁.trans (hedge f))).toTruncated
  · obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff d e f).2 h
    exact constCls_comp s

/-- The vertex of `F` below a vertex of the comma object. -/
noncomputable abbrev commaPoint (v : (comma (const (X := Δ[0]) x) q) _⦋0⦌) : F _⦋0⦌ :=
  ((comma.toProd (const (X := Δ[0]) x) q).app _ v).2

omit [Quasicategory X] in
/-- The cylinder of a vertex of the comma object has the vertex `x` and its point as ends. -/
theorem commaCylinder_vertex_ends (v : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    ι₀ ≫ commaCylinder (yonedaEquiv.symm v) = const x ∧
      ι₁ ≫ commaCylinder (yonedaEquiv.symm v) = const (q.app _ (commaPoint v)) := by
  refine ⟨?_, ?_⟩
  · rw [ι₀_commaCylinder, comp_const, comp_const, comp_const]
  · rw [ι₁_commaCylinder, ← Category.assoc, ← Category.assoc]
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
      yonedaEquiv_const]
    rfl

/-- The edge of a vertex of the comma object. -/
noncomputable def commaEdge (v : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    Edge x (q.app _ (commaPoint v)) :=
  (MapEdge.component (commaCylinder (yonedaEquiv.symm v)) (commaCylinder_vertex_ends v).1
    (commaCylinder_vertex_ends v).2 (stdSimplex.obj₀Equiv.symm 0)).ofEq
    (const_app_zero x _) (const_app_zero _ _)

omit [Quasicategory X] in
/-- The cylinder of a vertex is the homotopy of its edge. -/
theorem commaCylinder_vertex (v : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    commaCylinder (yonedaEquiv.symm v) = constEdge Δ[0] (commaEdge v) :=
  eq_constEdge _ _ rfl

/-- A vertex of the comma object as a point of `F` and a morphism out of `x`. -/
noncomputable def commaArrow (v : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    Σ k : F _⦋0⦌, Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory.mk (q.app _ k) :=
  ⟨commaPoint v, edgeClass (commaEdge v)⟩

/-- Every point with a morphism out of `x` to its image comes from a vertex. -/
theorem exists_commaArrow_eq (k : F _⦋0⦌)
    (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory.mk (q.app _ k)) :
    ∃ v : (comma (const (X := Δ[0]) x) q) _⦋0⦌, commaArrow v = ⟨k, α⟩ := by
  obtain ⟨u, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq α
  obtain ⟨f, hf, hp⟩ := exists_commaCylinder_eq (p := const (X := Δ[0]) x) (q := q)
    (lift (𝟙 Δ[0]) (const k)) (constEdge Δ[0] u)
    ((ι₀_constEdge u).trans (by rw [lift_fst_assoc, Category.id_comp]))
    ((ι₁_constEdge u).trans (by rw [lift_snd_assoc, const_comp]; rfl))
  refine ⟨yonedaEquiv f, ?_⟩
  have hk : commaPoint (x := x) (q := q) (yonedaEquiv f) = k := by
    have h := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ F => yonedaEquiv (g ≫ snd _ F)) hp
    simp only [lift_snd, yonedaEquiv_comp, yonedaEquiv_const] at h
    exact h
  have he : (commaEdge (x := x) (q := q) (yonedaEquiv f)).edge = u.edge := by
    change yonedaEquiv (lift (const _) (𝟙 Δ[1]) ≫
      commaCylinder (yonedaEquiv.symm (yonedaEquiv f))) = u.edge
    rw [Equiv.symm_apply_apply, hf, constEdge, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  generalize hv : commaEdge (x := x) (q := q) (yonedaEquiv f) = u' at he
  unfold commaArrow
  rw [hv]
  clear hv
  revert u'
  rw [hk]
  intro u' he
  rw [Edge.ext he]

/-- Along an edge of the comma object the morphism changes by the image of the edge below. -/
theorem exists_commaArrow_eq_comp {v w : (comma (const (X := Δ[0]) x) q) _⦋0⦌} (g : Edge v w) :
    ∃ η : Edge (commaPoint v) (commaPoint w),
      η.edge = ((comma.toProd (const (X := Δ[0]) x) q).app _ g.edge).2 ∧
        edgeClass (commaEdge v) ≫ edgeClass (η.map q) = edgeClass (commaEdge w) := by
  let η : Edge (commaPoint v) (commaPoint w) :=
    (g.map (comma.toProd (const (X := Δ[0]) x) q)).map (snd Δ[0] F)
  refine ⟨η, rfl, (constCls_comp_iff _ _ _).1 ?_⟩
  let f : Δ[1] ⟶ comma (const (X := Δ[0]) x) q := yonedaEquiv.symm g.edge
  let G : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X := (snd Δ[0] Δ[1] ▷ Δ[1]) ≫ commaCylinder f
  have hη : yonedaEquiv.symm (η.map q).edge = f ≫ comma.toProd _ q ≫ snd Δ[0] F ≫ q := by
    refine yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hG₀ : ι₀ ≫ G = const x := by
    simp only [G, ι₀_comp_assoc, ι₀_commaCylinder, comp_const]
  have hG₁ : ι₁ ≫ G = constEdge Δ[0] (η.map q) := by
    simp only [G, ι₁_comp_assoc, ι₁_commaCylinder, constEdge, hη]
  have hend : ∀ (i : Fin 2) (z : (comma (const (X := Δ[0]) x) q) _⦋0⦌),
      (comma (const (X := Δ[0]) x) q).δ i g.edge = z →
        ∀ t : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1],
        t ≫ snd Δ[0] Δ[1] = stdSimplex.δ i →
          (t ▷ Δ[1]) ≫ G = commaCylinder (yonedaEquiv.symm z) := by
    intro i z hz t ht
    rw [← hz, ← δ_comp_yonedaEquiv_symm, commaCylinder_comp]
    simp only [G, f, ← comp_whiskerRight_assoc, ht]
  have sq := MapEdge.cls_square G (const x) (constEdge Δ[0] (commaEdge w))
    (constEdge Δ[0] (commaEdge v)) (constEdge Δ[0] (η.map q))
    (f := const x) (g := const x)
    (comp_const _ _) (comp_const _ _)
    (ι₀_constEdge _) (ι₁_constEdge _) (ι₀_constEdge _) (ι₁_constEdge _)
    (ι₀_constEdge _) (ι₁_constEdge _) hG₀
    ((hend 0 w g.tgt_eq ι₁ (yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl))).trans
      (commaCylinder_vertex w))
    ((hend 1 v g.src_eq ι₀ (yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl))).trans
      (commaCylinder_vertex v)) hG₁
  refine Eq.trans sq.symm ?_
  have : MapEdge.cls (f := const x) (g := const x) (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
      (comp_const _ _) (comp_const _ _) = 𝟙 _ := by
    refine Eq.trans ?_ (MapEdge.cls_fst (const x : (Δ[0] : SSet.{u}) ⟶ X) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _))
    congr 1
  rw [this, Category.id_comp]
  rfl

/-- Two vertices are joined by an edge over any edge below that carries one morphism to the
other. -/
theorem nonempty_edge_of_commaArrow {v w : (comma (const (X := Δ[0]) x) q) _⦋0⦌}
    (η : Edge (commaPoint v) (commaPoint w))
    (h : edgeClass (commaEdge v) ≫ edgeClass (η.map q) = edgeClass (commaEdge w)) :
    Nonempty (Edge v w) := by
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (p := const (X := Δ[0]) x)
    (ι₀_constEdge (commaEdge v)) (ι₁_constEdge (commaEdge v))
    (ι₀_constEdge (commaEdge w)) (ι₁_constEdge (commaEdge w)) (η.map q)
    ((constCls_comp_iff _ _ _).2 h)
  obtain ⟨⟨⟨G, a⟩, hG₀, hG₁⟩, hsrc, htgt⟩ := e
  obtain rfl : a = yonedaEquiv.symm (η.map q).edge :=
    yonedaEquiv.injective (he.trans (Equiv.apply_symm_apply _ _).symm)
  have hG₀' : ι₀ ≫ (G : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) =
      fst (Δ[0] : SSet.{u}) Δ[1] ≫ const x := hG₀
  have hG₁' : ι₁ ≫ (G : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) =
      snd (Δ[0] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm (η.map q).edge := hG₁
  let j : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  obtain ⟨g, hg, hgp⟩ := exists_commaCylinder_eq (p := const (X := Δ[0]) x) (q := q)
    (lift (stdSimplex.isTerminalObj₀.from _) (yonedaEquiv.symm η.edge)) ((j ▷ Δ[1]) ≫ G)
    (by rw [ι₀_comp_assoc, hG₀', lift_fst_assoc]; simp only [comp_const])
    (by
      rw [ι₁_comp_assoc, hG₁', lift_snd_assoc]
      simp only [lift_snd_assoc, Category.id_comp]
      exact yonedaEquiv_symm_comp η.edge q |>.symm)
  have hface : ∀ (i : Fin 2) (z : (comma (const (X := Δ[0]) x) q) _⦋0⦌),
      (((Δ[0] : SSet.{u}) ◁ stdSimplex.δ i) ▷ Δ[1]) ≫ G =
        (fst Δ[0] Δ[0] ▷ Δ[1]) ≫ constEdge Δ[0] (commaEdge z) →
      F.δ i η.edge = commaPoint z →
        (comma (const (X := Δ[0]) x) q).δ i (yonedaEquiv g) = z := by
    intro i z hz hp
    apply yonedaEquiv.symm.injective
    rw [← δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine comma_hom_ext ?_ ?_
    · rw [commaCylinder_comp, hg, ← commaCylinder_vertex] at *
      have t : stdSimplex.δ i ≫ j = lift (𝟙 _) (𝟙 _) ≫ ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ i) := by
        refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        simp [j]
      rw [← comp_whiskerRight_assoc, t, comp_whiskerRight_assoc, hz,
        ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hgp, comp_lift]
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [lift_snd, δ_comp_yonedaEquiv_symm, hp]
      refine yonedaEquiv.injective ?_
      rw [Equiv.apply_symm_apply, Category.assoc, yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
  exact ⟨Edge.mk (yonedaEquiv g)
    (hface 1 v (congrArg (fun t => t.1.1) hsrc) η.src_eq)
    (hface 0 w (congrArg (fun t => t.1.1) htgt) η.tgt_eq)⟩

end SSet
