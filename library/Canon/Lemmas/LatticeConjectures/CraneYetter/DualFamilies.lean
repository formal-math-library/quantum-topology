import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerNetShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopFlow
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopGauge
import Canon.Lemmas.LatticeConjectures.CraneYetter.LoopLabels
import Canon.Lemmas.LatticeConjectures.CraneYetter.UnitaryBundles
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitUnion
import Canon.Lemmas.SimplicialComplex.OrientedFaces

/-!
# The nets at the two vertices of a tetrahedron

The kernel of a net at a vertex of the dual cellulation, between the bundles of the inner edge and
of the two triangles of its legs, is that of one family at the upper vertex and of its mirror at
the lower one. Where the selected curves are those of a vertex of the triangulation, their points
at a tetrahedron are on the edges at the place of the vertex, and each triangle at the vertex has
one change of its bundle to the labels of its two edges, shared by its two tetrahedra.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.innerFamily`: the family of a net at a vertex.
* `LatticeConjectures.avoidsPlace`: the selection at a place.
* `LatticeConjectures.flowLabels`, `LatticeConjectures.edgePoint`: the loops at a vertex.
* `LatticeConjectures.lowTriangleBundle`, `LatticeConjectures.midTriangleBundle`,
  `LatticeConjectures.highTriangleBundle`: the bundles of the triangles at a vertex.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.vertexKernel_netKernels`: the kernels.
* `LatticeConjectures.act_localPoint`, `LatticeConjectures.pointLabel_localPoint_flow`,
  `LatticeConjectures.trianglePoint_eq_legPoint`: the points at a tetrahedron.
* `LatticeConjectures.bundleWord_triangle_off`: the triangles without the vertex.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u v w

namespace LatticeConjectures.DualCellulation.Gluing

open LatticeConjectures.Modular

noncomputable section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section Generic

/-- A restriction of a family along equalities of bundles is read through the same equalities. -/
theorem restrict_app_of {Z X₁ X₂ Z' X₁' X₂' W P₁ P₂ A A' : T.Obj}
    (F : SplitFamily Z X₁ X₂) (h₀ : Z' = Z) (h₁ : X₁ = X₁') (h₂ : X₂ = X₂')
    (e₀ : Z ≅ W) (e₁ : X₁ ≅ P₁) (e₂ : X₂ ≅ P₂) {G : W ⊗ (A ⊗ A') ⟶ (P₁ ⊗ A) ⊗ (P₂ ⊗ A')}
    (h : F.app A A' ≫ ((e₁.hom ▷ A) ⊗ₘ (e₂.hom ▷ A')) = e₀.hom ▷ (A ⊗ A') ≫ G) :
    (F.restrict (eqToHom h₀) (eqToHom h₁) (eqToHom h₂)).app A A' ≫
        (((eqToIso h₁.symm ≪≫ e₁).hom ▷ A) ⊗ₘ ((eqToIso h₂.symm ≪≫ e₂).hom ▷ A')) =
      (eqToIso h₀ ≪≫ e₀).hom ▷ (A ⊗ A') ≫ G := by
  subst h₀ h₁ h₂
  simpa [SplitFamily.restrict] using h

/-- A restricted family is read through the restricted changes. -/
theorem restrict_app_eq {Z X₁ X₂ Z' X₁' X₂' W P₁ P₂ A A' : T.Obj}
    {F : SplitFamily Z X₁ X₂} {g₀ : Z' = Z} {g₁ : X₁ = X₁'} {g₂ : X₂ = X₂'}
    {e₀ : Z ≅ W} {e₁ : X₁ ≅ P₁} {e₂ : X₂ ≅ P₂} {H : W ⊗ (A ⊗ A') ⟶ (P₁ ⊗ A) ⊗ (P₂ ⊗ A')}
    (h : F.app A A' ≫ ((e₁.hom ▷ A) ⊗ₘ (e₂.hom ▷ A')) = e₀.hom ▷ (A ⊗ A') ≫ H)
    {E₀ : Z' ≅ W} {E₁ : X₁' ≅ P₁} {E₂ : X₂' ≅ P₂} (hE₀ : eqToIso g₀ ≪≫ e₀ = E₀)
    (hE₁ : eqToIso g₁.symm ≪≫ e₁ = E₁) (hE₂ : eqToIso g₂.symm ≪≫ e₂ = E₂) :
    (F.restrict (eqToHom g₀) (eqToHom g₁) (eqToHom g₂)).app A A' ≫
        ((E₁.hom ▷ A) ⊗ₘ (E₂.hom ▷ A')) = E₀.hom ▷ (A ⊗ A') ≫ H := by
  subst hE₀ hE₁ hE₂
  exact restrict_app_of _ g₀ g₁ g₂ e₀ e₁ e₂ h

/-- A kernel read along equalities of edges is that of the restricted family. -/
theorem cast_kernel {ι : Type w} {X : ι → T.Obj} {e₀ e₁ e₂ f₀ f₁ f₂ : ι}
    (F : SplitFamily (X e₀) (X e₁) (X e₂)) (up : Bool) {K : VertexKernel T (X e₀) (X e₁) (X e₂)}
    (hF : K = bif up then F.kernel else F.mirror.kernel)
    (hK : VertexKernel T (X e₀) (X e₁) (X e₂) = VertexKernel T (X f₀) (X f₁) (X f₂))
    (h₀ : e₀ = f₀) (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) :
    cast hK K = bif up then (F.restrict (eqToHom (congrArg X h₀.symm))
        (eqToHom (congrArg X h₁)) (eqToHom (congrArg X h₂))).kernel
      else (F.restrict (eqToHom (congrArg X h₀.symm))
        (eqToHom (congrArg X h₁)) (eqToHom (congrArg X h₂))).mirror.kernel := by
  subst h₀ h₁ h₂
  have hF' : F.restrict (eqToHom rfl) (eqToHom rfl) (eqToHom rfl) = F := by
    cases F
    simp [SplitFamily.restrict]
  rw [hF']
  exact hF

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {P : Type*}

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- The kernel of a net at a root that points out of the upper end of its edge. -/
theorem netKernels_eq_bif (L : PlaquetteCurves Γ P) (act : P → Bool) (lab : P → M)
    (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (r : D) (up : Bool)
    (h : b.1 (Γ.edge r) = r ↔ (!up) = true) :
    netKernels L act lab B b r = bif up then (netFamily L act b.1 lab B r (!up)).kernel
      else (netFamily L act b.1 lab B r (!up)).mirror.kernel := by
  unfold netKernels
  cases up
  · exact if_pos (h.2 rfl)
  · exact if_neg fun hr => Bool.noConfusion (h.1 hr)

end Generic

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet]
  (act : G.Plaquette → Bool) (lab : G.Plaquette → M) (B : T.Braiding)

variable (T) in
/-- The strings of a net on an edge. -/
abbrev strings (e : Tet ⊕ Tri) : T.Obj :=
  netBundle (ofSystem G.dualSystem) act G.dualDir T lab e

/-- The family of a net at a vertex between the bundles of the inner edge and of the two legs in
the order of their splitting. -/
def innerFamily (σ : Tet) (s : Bool) :
    SplitFamily (G.strings T act lab (.inl σ))
      (G.strings T act lab (.inr (G.face σ (statePair (G.pos σ) s).1)))
      (G.strings T act lab (.inr (G.face σ (statePair (G.pos σ) s).2))) :=
  (netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).restrict
    (eqToHom (congrArg (G.strings T act lab) (G.edge_root σ s).symm))
    (eqToHom (congrArg (G.strings T act lab) (G.edge_legs σ s).1))
    (eqToHom (congrArg (G.strings T act lab) (G.edge_legs σ s).2))

variable {act}

/-- A shape of a net read between the edges of the dart system holds for the family between the
edges of the tetrahedron. -/
theorem innerFamily_app_of {σ : Tet} {s : Bool} {Z P₁ P₂ A A' : T.Obj}
    (e₀ : G.strings T act lab (G.dualMap.edge ((σ, s), 0)) ≅ Z)
    (e₁ : G.strings T act lab (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) ≅ P₁)
    (e₂ : G.strings T act lab (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) ≅ P₂)
    {F : Z ⊗ (A ⊗ A') ⟶ (P₁ ⊗ A) ⊗ (P₂ ⊗ A')}
    (h : (netFamily (ofSystem G.dualSystem) act G.dualDir lab B ((σ, s), 0) (!s)).app A A' ≫
        ((e₁.hom ▷ A) ⊗ₘ (e₂.hom ▷ A')) = e₀.hom ▷ (A ⊗ A') ≫ F) :
    (G.innerFamily act lab B σ s).app A A' ≫
        (((eqToIso (congrArg (G.strings T act lab) (G.edge_legs σ s).1.symm) ≪≫ e₁).hom ▷ A) ⊗ₘ
          ((eqToIso (congrArg (G.strings T act lab) (G.edge_legs σ s).2.symm) ≪≫ e₂).hom ▷ A')) =
      (eqToIso (congrArg (G.strings T act lab) (G.edge_root σ s).symm) ≪≫ e₀).hom ▷ (A ⊗ A') ≫
        F := by
  unfold innerFamily
  with_reducible exact restrict_app_of _ _ _ _ e₀ e₁ e₂ h

/-- The bundle of an edge with two selected points read at an equal edge. -/
theorem pairNetBundle_cast {e e' : Tet ⊕ Tri} (he : e = e') {x₁ x₂ : G.Point} {p q : M × Bool}
    (h : bundleWord (ofSystem G.dualSystem) act G.dualDir e' = below [x₁, x₂])
    (hx : Modular.pointLabel (ofSystem G.dualSystem) lab x₁ = p)
    (hy : Modular.pointLabel (ofSystem G.dualSystem) lab x₂ = q) :
    eqToIso (congrArg (G.strings T act lab) he) ≪≫ pairNetBundle h hx hy =
      pairNetBundle (he ▸ h) hx hy := by
  subst he
  simp

/-- The bundle of an edge with one selected point in each sheet read at an equal edge. -/
theorem sheetsNetBundle_cast {lab : G.Plaquette → M} {e e' : Tet ⊕ Tri}
    (he : e = e') {x₁ x₂ : G.Point} {p q : M × Bool}
    (h : bundleWord (ofSystem G.dualSystem) act G.dualDir e' = onePerSheet x₁ x₂)
    (hx : Modular.pointLabel (ofSystem G.dualSystem) lab x₁ = p)
    (hy : Modular.pointLabel (ofSystem G.dualSystem) lab x₂ = q) :
    eqToIso (congrArg (G.strings T act lab) he) ≪≫ sheetsNetBundle h hx hy =
      sheetsNetBundle (he ▸ h) hx hy := by
  subst he
  simp

/-- The bundle of an edge without selected points read at an equal edge. -/
theorem noneNetBundle_cast {lab : G.Plaquette → M} {e e' : Tet ⊕ Tri} (he : e = e')
    (h : bundleWord (ofSystem G.dualSystem) act G.dualDir e' = below []) :
    eqToIso (congrArg (G.strings T act lab) he) ≪≫ noneNetBundle T lab h =
      noneNetBundle T lab (he ▸ h) := by
  subst he
  simp

/-- A chord of the table, seen as a chord of the net from the ends of its two points. -/
theorem vertexChord_endPoint (σ : Tet) (s out : Bool) {y y' : LocalPoint}
    (h : localChord (G.pos σ) y = y') :
    vertexChord (ofSystem G.dualSystem) out
        ((bif out then joinPoint else id) (G.localPoint σ s y)) =
      (bif out then joinPoint else id) (G.localPoint σ s y') := by
  have hc := (G.chordPerm_localPoint σ s y).trans (congrArg (G.localPoint σ s) h)
  cases out
  · exact hc
  · exact congrArg joinPoint ((congrArg G.chordPerm (joinPoint_joinPoint _)).trans hc)

/-- **The kernels of a net at a vertex**: the family at the upper vertex, its mirror below. -/
theorem vertexKernel_netKernels (σ : Tet) (s : Bool) :
    G.vertexKernel (netKernels (ofSystem G.dualSystem) act lab B G.dualBranching) σ s =
      bif s then (G.innerFamily act lab B σ s).kernel
      else (G.innerFamily act lab B σ s).mirror.kernel := by
  unfold vertexKernel innerFamily
  with_reducible
    exact cast_kernel (X := G.strings T act lab) _ s
      (netKernels_eq_bif (ofSystem G.dualSystem) act lab B G.dualBranching ((σ, s), 0) s
        ((G.dualDir_inner_iff σ s))) _ (G.edge_root σ s) (G.edge_legs σ s).1 (G.edge_legs σ s).2

end

end LatticeConjectures.DualCellulation.Gluing

namespace LatticeConjectures

open DualCellulation LatticeConjectures.Modular PreAbstractSimplicialComplex

/-- The points on the edges of a tetrahedron that contain the vertex at the place `k`. -/
def avoidsPlace (k : Fin 4) (pos s : Bool) (y : LocalPoint) : Bool :=
  decide ((facePair pos s y).1 ≠ k ∧ (facePair pos s y).2 ≠ k)

noncomputable section

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] {oτ : τ.Orientation 3}
  (hG : IsGluingOf τ oτ G) {v : Fin τ.numVertices}

include hG in
/-- **The selection at a vertex of a tetrahedron.** The curves at `v` pass through the points on
the edges of the tetrahedron at its place. -/
theorem act_localPoint {act : G.Plaquette → Bool}
    (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)
    {σ : Tet.{u} τ} {k : Fin 4} (hk : σ.down.toFun k = v) (s : Bool) (y : LocalPoint) :
    act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
      avoidsPlace k (G.pos σ) s y := by
  obtain ⟨c, d, hcd, h1, h2, h3, h4, h⟩ := exists_offPair _ _ (facePair_lt (G.pos σ) s y)
  have hinj := OrdTetrahedron.toFun_injective σ.down
  rw [Bool.eq_iff_iff, hact, G.plaquetteEdge_pointCurve, G.pointLabel_localPoint,
    hG.2.2 σ _ _ c d (facePair_lt _ _ _) hcd h1 h2 h3 h4, ← hk, hinj.eq_iff, hinj.eq_iff, h,
    avoidsPlace, decide_eq_true_iff]

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

variable (G v) in
/-- The labelling of the curves at `v` by labels `j` of the edges: a curve that runs as `ω` says
carries at `v` the point of its edge. -/
abbrev flowLabels (ω : Edg τ → Bool) (j : EdgeAt v → M) : G.Plaquette → M :=
  loopLabels T G (fun q => ω (G.plaquetteEdge q) != decide ((G.plaquetteEdge q).1.2 = v)) v j

/-- The point of the loop of an edge at `v`, seen from `v`. -/
abbrev edgePoint (ω : Edg τ → Bool) (j : EdgeAt v → M) (e : EdgeAt v) : M × Bool :=
  loopSeen T (ω e.1 == decide (e.1.1.2 = v)) (j e)

variable {ω : Edg τ → Bool} {j : EdgeAt v → M}

omit [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] in
/-- A loop seen from `v` is the point of its edge. -/
theorem loopPoint_flowLabels [Finite (Tet.{u} τ)] {p : G.Plaquette} (e : EdgeAt v)
    (he : G.plaquetteEdge p = e.1) :
    loopPoint (flowLabels G v T ω j) (fun q => ω (G.plaquetteEdge q)) v p =
      edgePoint T ω j e := by
  obtain ⟨e, h⟩ := e
  subst he
  rw [loopPoint, flowLabels, loopLabels_of_mem T G _ v j h, edgePoint, loopSeen, loopLabel]
  dsimp only
  cases ω (G.plaquetteEdge p) <;> cases decide ((G.plaquetteEdge p).1.2 = v) <;> rfl

/-- The curves have one direction on each edge, as their plaquettes are those edges. -/
theorem exists_edgeFlow (hb : Function.Bijective G.plaquetteEdge) :
    ∃ ω : Edg τ → Bool, ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
      isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
        (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
          localExit s y) := by
  obtain ⟨δ, hδ⟩ := G.exists_isExit_eq
  refine ⟨fun e => δ ((Equiv.ofBijective _ hb).symm e), fun σ s y => ?_⟩
  exact (hδ σ s y).trans (congrArg (fun p => δ p != localExit s y)
    ((Equiv.ofBijective _ hb).symm_apply_apply _).symm)

variable (hω : ∀ (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint),
  isExit (ofSystem G.dualSystem) (G.localPoint σ s y) =
    (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y))) !=
      localExit s y))

include hω in
/-- The flow at the points of the triangles. -/
theorem isExit_trianglePoint (t : Tri τ) (r : Fin 3) :
    isExit (ofSystem G.dualSystem) (G.trianglePoint t r) =
      (ω (G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.trianglePoint t r))) !=
        decide (r.val % 2 = 1)) := by
  obtain ⟨σ, k, hk, -, hd⟩ := G.exists_tail_leg t
  rw [G.trianglePoint_eq_localPoint hd, hω]
  exact congrArg _ ((by decide : ∀ k r : Fin 3, k ≠ 0 →
    localExit true ⟨k, false, false, r⟩ = decide (r.val % 2 = 1)) k r hk)

include hω in
/-- **The label of a selected point of a tetrahedron**: the point of the loop of its edge, or the
opposite one where the curves of reference leave as the edge enters `v`. -/
theorem pointLabel_localPoint_flow (σ : Tet.{u} τ) (s : Bool) (y : LocalPoint) (e : EdgeAt v)
    (he : G.edgeAt σ (facePair (G.pos σ) s y).1 (facePair (G.pos σ) s y).2 = e.1) :
    Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.localPoint σ s y) =
      (bif localExit s y == decide (e.1.1.2 = v) then opposite else id) (edgePoint T ω j e) := by
  have hp : G.plaquetteEdge (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) = e.1 :=
    (G.plaquetteEdge_pointCurve _).trans ((G.pointLabel_localPoint σ s y).trans he)
  rw [← loopPoint_flowLabels T e hp]
  refine Prod.ext ?_ ?_
  · cases localExit s y == decide (e.1.1.2 = v) <;> rfl
  · refine (hω σ s y).trans ?_
    rw [loopPoint, hp]
    cases ω e.1 <;> cases localExit s y <;> cases decide (e.1.1.2 = v) <;> rfl

/-- **The points of a triangle at both of its tetrahedra.** -/
theorem trianglePoint_eq_legPoint (σ : Tet.{u} τ) (s : Bool) {k : Fin 3} (hk : k ≠ 0)
    (r : Fin 3) :
    G.trianglePoint (G.face σ (legFace (G.pos σ) s k)) r =
      (bif !s then joinPoint else id)
        (G.localPoint σ s ⟨k, false, false, bif s then r else Fin.rev r⟩) := by
  have he : G.dualMap.edge ((σ, s), k) = .inr (G.face σ (legFace (G.pos σ) s k)) :=
    congrArg Prod.fst (G.dartEquiv_leg σ s hk)
  have h := G.bundleWord_dart (act := fun _ => true) (sel := fun _ => true)
    (σ := σ) (s := s) (fun _ => rfl) k false
  rw [he, bundleWord, selectPoints, List.filter_true, (G.edgeWord_triangle _).1,
    List.filter_true, show (decide (k = 0) == s) = !s by simp [hk]] at h
  have hl : localSide k false false (!s) =
      ([2, 1, 0] : List (Fin 3)).map fun r : Fin 3 =>
        (⟨k, false, false, bif s then r else Fin.rev r⟩ : LocalPoint) :=
    (by decide : ∀ (k : Fin 3) (s : Bool), localSide k false false (!s) =
      ([2, 1, 0] : List (Fin 3)).map fun r : Fin 3 =>
        (⟨k, false, false, bif s then r else Fin.rev r⟩ : LocalPoint)) k s
  rw [hl, List.map_map] at h
  simp only [List.map_cons, List.map_nil, Function.comp_apply] at h
  obtain ⟨h₂, h'⟩ := List.cons.inj h
  obtain ⟨h₁, h''⟩ := List.cons.inj h'
  fin_cases r
  exacts [(List.cons.inj h'').1, h₁, h₂]

variable {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)

include hG hact in
/-- The strings on a triangle in both sheets, from those below. -/
theorem bundleWord_eq_below {t : Tri τ} {x y : G.Point}
    (h : bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) false = [x, y]) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) = below [x, y] := by
  funext top
  cases top
  · exact h
  · rw [bundleWord_triangle hG hact t true]
    rfl

include hG hact in
/-- A triangle without `v` carries no strings. -/
theorem bundleWord_triangle_off {t : Tri τ} (h₁ : t.1.1 ≠ v) (h₂ : t.1.2.1 ≠ v)
    (h₃ : t.1.2.2 ≠ v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) = below [] := by
  funext top
  rw [bundleWord_triangle hG hact t top]
  cases top <;> simp [below, h₁, h₂, h₃] <;> rfl

variable (j) in
include hG hω hact in
/-- The strings of a triangle whose first vertex is `v`, with the labels of its two edges. -/
theorem trianglePoints_low (t : Tri τ) (ht : t.1.1 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) =
        below [G.trianglePoint t 2, G.trianglePoint t 1] ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 2) =
        opposite (edgePoint T ω j ⟨t.edge2, Or.inl ht⟩) ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 1) =
        edgePoint T ω j ⟨t.edge1, Or.inl ht⟩ := by
  have h := bundleWord_triangle_low hG hact (ω := fun q => ω (G.plaquetteEdge q))
    (isExit_trianglePoint hω) (flowLabels G v T ω j) t ht
  exact ⟨bundleWord_eq_below hG hact h.1,
    h.2.1.trans (congrArg opposite (loopPoint_flowLabels T ⟨t.edge2, Or.inl ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 2)))),
    h.2.2.trans (loopPoint_flowLabels T ⟨t.edge1, Or.inl ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 1)))⟩

variable (j) in
include hG hω hact in
/-- The strings of a triangle whose middle vertex is `v`, with the labels of its two edges. -/
theorem trianglePoints_mid (t : Tri τ) (ht : t.1.2.1 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) =
        below [G.trianglePoint t 2, G.trianglePoint t 0] ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 2) =
        edgePoint T ω j ⟨t.edge2, Or.inr ht⟩ ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 0) =
        opposite (edgePoint T ω j ⟨t.edge0, Or.inl ht⟩) := by
  have h := bundleWord_triangle_mid hG hact (ω := fun q => ω (G.plaquetteEdge q))
    (isExit_trianglePoint hω) (flowLabels G v T ω j) t ht
  exact ⟨bundleWord_eq_below hG hact h.1,
    h.2.1.trans (loopPoint_flowLabels T ⟨t.edge2, Or.inr ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 2))),
    h.2.2.trans (congrArg opposite (loopPoint_flowLabels T ⟨t.edge0, Or.inl ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 0))))⟩

variable (j) in
include hG hω hact in
/-- The strings of a triangle whose last vertex is `v`, with the labels of its two edges. -/
theorem trianglePoints_high (t : Tri τ) (ht : t.1.2.2 = v) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) =
        below [G.trianglePoint t 1, G.trianglePoint t 0] ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 1) =
        opposite (edgePoint T ω j ⟨t.edge1, Or.inr ht⟩) ∧
      Modular.pointLabel (ofSystem G.dualSystem) (flowLabels G v T ω j) (G.trianglePoint t 0) =
        edgePoint T ω j ⟨t.edge0, Or.inr ht⟩ := by
  have h := bundleWord_triangle_high hG hact (ω := fun q => ω (G.plaquetteEdge q))
    (isExit_trianglePoint hω) (flowLabels G v T ω j) t ht
  exact ⟨bundleWord_eq_below hG hact h.1,
    h.2.1.trans (congrArg opposite (loopPoint_flowLabels T ⟨t.edge1, Or.inr ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 1)))),
    h.2.2.trans (loopPoint_flowLabels T ⟨t.edge0, Or.inr ht⟩
      (Subtype.ext (plaquetteEdge_trianglePoint_val hG t 0)))⟩

variable (j) in
include hG hact hω in
/-- The bundle of a triangle whose first vertex is `v`, with the labels of its two edges. -/
def lowTriangleBundle (t : {t : Tri τ // t.1.1 = v}) :
    netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j) (.inr t.1) ≅
      simpleObj T (T.dual (j ⟨t.1.edge2, Or.inl t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge1, Or.inl t.2⟩) :=
  have h := trianglePoints_low hG T j hω hact t.1 t.2
  pairNetBundle h.1 h.2.1 h.2.2 ≪≫
    (loopBackIso T _ _ ⊗ᵢ loopIso T _ _)

variable (j) in
include hG hact hω in
/-- The bundle of a triangle whose middle vertex is `v`, with the labels of its two edges. -/
def midTriangleBundle (t : {t : Tri τ // t.1.2.1 = v}) :
    netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j) (.inr t.1) ≅
      simpleObj T (j ⟨t.1.edge2, Or.inr t.2⟩) ⊗
        simpleObj T (T.dual (j ⟨t.1.edge0, Or.inl t.2⟩)) :=
  have h := trianglePoints_mid hG T j hω hact t.1 t.2
  pairNetBundle h.1 h.2.1 h.2.2 ≪≫
    (loopIso T _ _ ⊗ᵢ loopBackIso T _ _)

variable (j) in
include hG hact hω in
/-- The bundle of a triangle whose last vertex is `v`, with the labels of its two edges. -/
def highTriangleBundle (t : {t : Tri τ // t.1.2.2 = v}) :
    netBundle (ofSystem G.dualSystem) act G.dualDir T (flowLabels G v T ω j) (.inr t.1) ≅
      simpleObj T (T.dual (j ⟨t.1.edge1, Or.inr t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge0, Or.inr t.2⟩) :=
  have h := trianglePoints_high hG T j hω hact t.1 t.2
  pairNetBundle h.1 h.2.1 h.2.2 ≪≫
    (loopBackIso T _ _ ⊗ᵢ loopIso T _ _)

include hG hact hω in
/-- **The bundles of the triangles are unitary changes.** -/
theorem isUnitaryIso_triangleBundles :
    (∀ t, IsUnitaryIso (lowTriangleBundle hG T j hω hact t)) ∧
      (∀ t, IsUnitaryIso (midTriangleBundle hG T j hω hact t)) ∧
        ∀ t, IsUnitaryIso (highTriangleBundle hG T j hω hact t) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩ <;>
    refine (isUnitaryIso_pairNetBundle _ _ _).trans (isUnitaryIso_tensorIso ?_ ?_)
  all_goals first | exact adjointHom_loopIso _ _ | exact adjointHom_loopBackIso _ _

end

end LatticeConjectures
