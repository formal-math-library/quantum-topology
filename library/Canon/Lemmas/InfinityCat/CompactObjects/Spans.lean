import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverEdges
import Canon.Lemmas.InfinityCat.CompactObjects.EdgeCocone
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Spans of edges and their cocones

Two edges with the same source are a diagram on the horn `Λ[2, 0]`.  A cocone under it gives two
edges with the same composite; when the two edges are one edge `q : e ⟶ o` and the cocone is a
colimit cocone, its vertex has an edge to `o`.  Transport of a cocone under a point composes in
the homotopy category, and edges out of an object with contractible mapping spaces are unique
there.

## Main results

* `InfinityCat.edgeSpan`, `InfinityCat.exists_legs_edgeSpan`: spans and their cocones.
* `InfinityCat.exists_edge_of_edgeSpan_self`: the fold.
* `InfinityCat.homMk_eq_of_isHomInitial`: edges out of initial objects.
* `InfinityCat.sliceOver.homMk_transport`: transport.
* `InfinityCat.sliceOver.exists_lift_of_compStruct`: triangles give cocones under edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D K : SSet.{u}} {π : K ⟶ D} {e o o' x y : D _⦋0⦌}

/-- The initial end of the map of an edge. -/
@[reassoc]
theorem δ_one_toMap (q : Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ q.toMap = (SSet.const x : Δ[0] ⟶ D) :=
  yonedaEquiv.injective (by
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const, Edge.toMap, Equiv.apply_symm_apply,
      q.src_eq])

/-- The final end of the map of an edge. -/
@[reassoc]
theorem δ_zero_toMap (q : Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ q.toMap = (SSet.const y : Δ[0] ⟶ D) :=
  yonedaEquiv.injective (by
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const, Edge.toMap, Equiv.apply_symm_apply,
      q.tgt_eq])

/-- The diagram of two edges with the same source. -/
noncomputable def edgeSpan (q : Edge e o) (q' : Edge e o') : (Λ[2, 0] : SSet.{u}) ⟶ D :=
  horn₂₀.isPushout.desc q.toMap q'.toMap (by rw [δ_one_toMap, δ_one_toMap])

/-- The first edge of a span. -/
@[reassoc]
theorem ι₀₁_edgeSpan (q : Edge e o) (q' : Edge e o') : horn₂₀.ι₀₁ ≫ edgeSpan q q' = q.toMap :=
  horn₂₀.isPushout.inl_desc _ _ _

/-- The second edge of a span. -/
@[reassoc]
theorem ι₀₂_edgeSpan (q : Edge e o) (q' : Edge e o') : horn₂₀.ι₀₂ ≫ edgeSpan q q' = q'.toMap :=
  horn₂₀.isPushout.inr_desc _ _ _

/-- The fold of the two edges of the horn. -/
noncomputable def hornFold : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (𝟙 _) rfl

/-- The span of an edge with itself is that edge on the fold. -/
theorem hornFold_toMap (q : Edge e o) : hornFold ≫ q.toMap = edgeSpan q q := by
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [ι₀₁_edgeSpan, hornFold, IsPushout.inl_desc_assoc, Category.id_comp]
  · rw [ι₀₂_edgeSpan, hornFold, IsPushout.inr_desc_assoc, Category.id_comp]

/-- The edge of `Δ[1]`. -/
def unitEdge : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i => by fin_cases i; rfl))))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i => by fin_cases i; rfl))))

/-- The diagonal of the square. -/
def squareDiagonal : Edge (X := (Δ[1] ⊗ Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (X := (Δ[1] ⊗ Δ[1] : SSet.{u})) (unitEdge.edge, unitEdge.edge)
    (Prod.ext unitEdge.src_eq unitEdge.src_eq) (Prod.ext unitEdge.tgt_eq unitEdge.tgt_eq)

/-- The square on a triangle with its last vertex repeated. -/
def coneToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun p => if p.2 = 0 then p.1.castSucc else 2, fun p p' hp => by
    dsimp only
    split_ifs with h h' h'
    · exact Fin.castSucc_le_castSucc_iff.2 hp.1
    · exact Fin.le_last _
    · exact absurd (le_antisymm (hp.2.trans h'.le) (Fin.zero_le _)) h
    · exact le_rfl⟩

/-- The first end of the square on a triangle is its first edge. -/
@[reassoc]
theorem ι₀_coneToTriangle :
    ι₀ ≫ coneToTriangle.{u} = stdSimplex.δ (2 : Fin 3) := by
  ext d a
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact (Fin.succAbove_last_apply _).symm

/-- The second end of the square on a triangle is its last vertex. -/
@[reassoc]
theorem ι₁_coneToTriangle : ι₁ ≫ coneToTriangle.{u} =
    (SSet.const (stdSimplex.obj₀Equiv.symm 2) : (Δ[1] : SSet.{u}) ⟶ _) := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The sides of the square on a triangle are its edges into the last vertex. -/
@[reassoc]
theorem side_coneToTriangle (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ coneToTriangle =
      stdSimplex.δ (if i = 0 then (1 : Fin 3) else 0) := by
  ext d c
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  change ite (stdSimplex.asOrderHom c l = 0) i.castSucc 2 =
    Fin.succAbove _ (stdSimplex.asOrderHom c l)
  generalize stdSimplex.asOrderHom c l = z
  revert i z
  decide

/-- A cocone under a span gives two edges with the same composite. -/
theorem exists_legs_edgeSpan [Quasicategory D] (q : Edge e o) (q' : Edge e o')
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D} (h₀ : ι₀ ≫ h = edgeSpan q q')
    (h₁ : ι₁ ≫ h = SSet.const x) :
    ∃ (i : Edge o x) (i' : Edge o' x),
      Truncated.HomotopyCategory.homMk q.toTruncated ≫
          Truncated.HomotopyCategory.homMk i.toTruncated =
        Truncated.HomotopyCategory.homMk q'.toTruncated ≫
          Truncated.HomotopyCategory.homMk i'.toTruncated := by
  obtain ⟨leg, hleg⟩ := exists_legs_of_cylinder h₀ h₁
  obtain ⟨T⟩ := hleg _ _ (unitEdge.map horn₂₀.ι₀₁)
  obtain ⟨T'⟩ := hleg _ _ (unitEdge.map horn₂₀.ι₀₂)
  have key : ∀ {o₁ : D _⦋0⦌} (j : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u})) (q₁ : Edge e o₁),
      j ≫ edgeSpan q q' = q₁.toMap →
      (edgeSpan q q').app _ (j.app _ (stdSimplex.obj₀Equiv.symm 0)) = e ∧
        (edgeSpan q q').app _ (j.app _ (stdSimplex.obj₀Equiv.symm 1)) = o₁ ∧
        ((unitEdge.map j).map (edgeSpan q q')).edge = q₁.edge := by
    intro o₁ j q₁ hj
    have he : ((unitEdge.map j).map (edgeSpan q q')).edge = q₁.edge := by
      change (j ≫ edgeSpan q q').app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = _
      rw [hj]
      exact (Equiv.apply_symm_apply yonedaEquiv q₁.edge)
    refine ⟨?_, ?_, he⟩
    · exact ((unitEdge.map j).map (edgeSpan q q')).src_eq.symm.trans
        ((congrArg (D.δ 1) he).trans q₁.src_eq)
    · exact ((unitEdge.map j).map (edgeSpan q q')).tgt_eq.symm.trans
        ((congrArg (D.δ 0) he).trans q₁.tgt_eq)
  obtain ⟨a₀, a₁, a⟩ := key _ q (ι₀₁_edgeSpan q q')
  obtain ⟨b₀, b₁, b⟩ := key _ q' (ι₀₂_edgeSpan q q')
  have hv : (horn₂₀.ι₀₁ : (Δ[1] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (horn₂₀.ι₀₂ : (Δ[1] : SSet.{u}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  let l : Edge e x := (leg _).ofEq a₀ rfl
  have s : Edge.CompStruct q ((leg _).ofEq a₁ rfl) l := T.ofEq a rfl rfl
  have s' : Edge.CompStruct q' ((leg _).ofEq b₁ rfl) l := T'.ofEq b rfl (congrArg (fun a => (leg a).edge) hv.symm)
  exact ⟨_, _, (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).symm⟩

/-- The vertex of a colimit cocone under the span of an edge to `o` with itself has an edge
to `o`. -/
theorem exists_edge_of_edgeSpan_self [Quasicategory D] (q : Edge e o)
    {h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D} (h₀ : ι₀ ≫ h = edgeSpan q q)
    (hh : IsColimitCocone h x) : Nonempty (Edge x o) := by
  have hx : ι₁ ≫ h = SSet.const x := hh.1
  let top : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    mapOfPair ⟨fun p => if p.2 = 0 then p.1 else 1, fun p p' hp => by
      dsimp only
      split_ifs with h h' h'
      · exact hp.1
      · exact Fin.le_last _
      · exact absurd (le_antisymm (hp.2.trans h'.le) (Fin.zero_le _)) h
      · exact le_rfl⟩
  have top₀ : ι₀ ≫ top = 𝟙 (Δ[1] : SSet.{u}) := by
    ext d t
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have top₁ : ι₁ ≫ top = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ _) := by
    ext d t
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have ho : q.toMap.app _ (stdSimplex.obj₀Equiv.symm 1) = o := by
    have := congrArg yonedaEquiv (δ_zero_toMap q)
    rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at this
  obtain ⟨f, -, hf⟩ := exists_lift_of_cocone (z := o) (edgeSpan q q)
    (hornFold ▷ Δ[1] ≫ top ≫ q.toMap)
    (by rw [ι₀_comp_assoc, reassoc_of% top₀, hornFold_toMap])
    (by rw [ι₁_comp_assoc, reassoc_of% top₁, const_comp, comp_const, ho])
  obtain ⟨g₂⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) (cone (Λ[2, 0] : SSet.{u}))
    (altSliceOver (SSet.yonedaEquiv.symm o))
  obtain ⟨g, -, -, hg⟩ := isOrth_coneBase h x hh hx o (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    (snd _ _ ≫ f) g₂ (by rw [Category.assoc, hf, coneBase_coneDesc, h₀])
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  let g₀ : (Δ[0] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm o) :=
    lift (𝟙 _) (conePoint _) ≫ g
  have hg₀ : g₀ ≫ altSliceOver.forget _ = SSet.const x := by
    rw [Category.assoc, hg, lift_snd_assoc, conePoint, coneDesc, pushout.inr_desc]
  let φ : Δ[1] ⟶ D :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ g₀ ▷ Δ[1] ≫ altSliceOver.cocone o
  have hsnd : g₀ ▷ Δ[1] ≫ altSliceOver.cocone o = snd _ _ ≫ φ := by
    have e : snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [reassoc_of% e]
  have e0 : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    have := congrArg (ι₀ ≫ ·) hsnd
    simp only [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg₀, ι₀_snd_assoc, const_comp] at this
    exact (yonedaEquiv_const _).symm.trans ((congrArg yonedaEquiv this.symm).trans
      (yonedaEquiv_const _))
  have e1 : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = o := by
    have := congrArg (ι₁ ≫ ·) hsnd
    simp only [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, ι₁_snd_assoc, const_comp] at this
    exact (yonedaEquiv_const _).symm.trans ((congrArg yonedaEquiv this.symm).trans
      (yonedaEquiv_const _))
  exact ⟨(unitEdge.map φ).ofEq e0 e1⟩

/-- Edges out of an object with contractible mapping spaces are homotopic. -/
theorem homMk_eq_of_isHomInitial [Quasicategory D] (ho : IsHomInitial D o) (j j' : Edge o y) :
    Truncated.HomotopyCategory.homMk j.toTruncated =
      Truncated.HomotopyCategory.homMk j'.toTruncated := by
  let S : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  have hends : ∀ (a b : Edge o y), S.ι ≫ a.toMap = S.ι ≫ b.toMap := fun a b =>
    boundary.hom_ext fun i => by
      rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
      fin_cases i
      · exact (δ_zero_toMap a).trans (δ_zero_toMap b).symm
      · exact (δ_one_toMap a).trans (δ_one_toMap b).symm
  obtain ⟨F, hF₀, hF₁, hFS⟩ := (isStronglyInitial_of_isHomInitial ho).exists_extension_ends (S := S)
    (fst (S : SSet.{u}) Δ[1] ≫ S.ι ≫ j.toMap) j.toMap j'.toMap (ι₀_fst_assoc _ _)
    (by rw [ι₁_fst_assoc, hends j j'])
    fun n b hb => by
      have hz : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b =
          stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hb 0
        exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm
          (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)) (Fin.zero_le _)
      rw [hz]
      have := congrArg yonedaEquiv (δ_one_toMap j)
      rwa [yonedaEquiv_const, stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at this
  let d : Edge o y := squareDiagonal.map F |>.ofEq
      (by
        have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ D =>
          f.app _ (stdSimplex.obj₀Equiv.symm 0)) hF₀
        refine h.trans ?_
        have := congrArg yonedaEquiv (δ_one_toMap j)
        rwa [yonedaEquiv_const, stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at this)
      (by
        have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ D =>
          f.app _ (stdSimplex.obj₀Equiv.symm 1)) hF₁
        refine h.trans ?_
        have := congrArg yonedaEquiv (δ_zero_toMap j')
        rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at this)
  have side : ∀ (i : Fin 2) (z : D _⦋0⦌),
      stdSimplex.δ (i.rev) ≫ j.toMap = (SSet.const z : Δ[0] ⟶ D) →
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ F =
        SSet.const z := by
    intro i z hz
    let c : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.from _ ≫ boundary.ι i.rev
    have hc : lift c (𝟙 _) ≫ S.ι ▷ Δ[1] =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) := by
      rw [lift_whiskerRight]
      congr 1
      rw [Category.assoc, boundary.ι_ι]
      fin_cases i
      · exact (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) stdSimplex.δ_one_eq_const).trans
          (comp_const _ _)
      · exact (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) stdSimplex.δ_zero_eq_const).trans
          (comp_const _ _)
    rw [← hc, Category.assoc, hFS, lift_fst_assoc, Category.assoc, boundary.ι_ι_assoc, hz,
      comp_const]
  have hid : ∀ z : D _⦋0⦌, (Edge.id z).edge = yonedaEquiv (SSet.const z : Δ[1] ⟶ D) := fun z => by
    rw [← Edge.toMap_id, Edge.toMap, Equiv.apply_symm_apply]
  have hsq := homMk_square F j (Edge.id y) (Edge.id o) j' d
    (by
      rw [← Equiv.apply_symm_apply yonedaEquiv j.edge]
      exact congrArg yonedaEquiv hF₀.symm)
    (by rw [side 1 y (δ_zero_toMap j), hid])
    (by rw [side 0 o (δ_one_toMap j), hid])
    (by
      rw [← Equiv.apply_symm_apply yonedaEquiv j'.edge]
      exact congrArg yonedaEquiv hF₁.symm)
    (by rfl)
  obtain ⟨a, b⟩ := hsq
  have hy := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) y
  have ho' := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) o
  have a' := (congrArg (Truncated.HomotopyCategory.homMk j.toTruncated ≫ ·) hy).symm.trans a
  have b' := (congrArg (· ≫ Truncated.HomotopyCategory.homMk j'.toTruncated) ho').symm.trans b
  exact (Category.comp_id _).symm.trans ((a'.trans b'.symm).trans (Category.id_comp _))

namespace sliceOver

/-- Transport of a cocone under a point composes the edge with the image of the edge of the
base. -/
theorem homMk_transport [Quasicategory D] {k k' : K _⦋0⦌} (l : Edge k k') {t : Edge e (π.app _ k)}
    {t' : Edge e (π.app _ k')}
    (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ sliceOver π (SSet.const e : Δ[0] ⟶ D))
    (hH : H ≫ proj π _ = snd _ _ ≫ l.toMap) (h₀ h₁ h₀' h₁')
    (ht : ι₀ ≫ H = hom (snd _ _ ≫ t.toMap) (SSet.const k) h₀ h₁)
    (ht' : ι₁ ≫ H = hom (snd _ _ ≫ t'.toMap) (SSet.const k') h₀' h₁') :
    Truncated.HomotopyCategory.homMk t.toTruncated ≫
        Truncated.HomotopyCategory.homMk (l.map π).toTruncated =
      Truncated.HomotopyCategory.homMk t'.toTruncated := by
  obtain ⟨G, g₀, g₁, hG⟩ := exists_hom_eq H
  let pt : ∀ {Z : SSet.{u}}, Z ⟶ (Δ[0] : SSet.{u}) := fun {Z} => stdSimplex.isTerminalObj₀.from Z
  -- the square, with the index in the first variable
  let φ : Δ[1] ⊗ Δ[1] ⟶ D := lift (lift pt (lift pt (fst _ _))) (snd _ _) ≫ G
  have hr : ∀ (i : Fin 2) (J : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1]),
      J ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
          lift (lift pt (lift pt (fst _ _))) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift (lift pt pt) (𝟙 _) ≫ (Δ[0] ◁ J) ▷ Δ[1] := by
    intro i J hJ
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [hJ]
    · simp
  have hG₀ : (Δ[0] ◁ (ι₀ : (Δ[0] : SSet.{u}) ⟶ _)) ▷ Δ[1] ≫ G = snd _ _ ≫ t.toMap := by
    have e := congrArg (ι₀ ≫ ·) hG
    simp only [comp_hom] at e
    exact hom_inj (e.trans ht)
  have hG₁ : (Δ[0] ◁ (ι₁ : (Δ[0] : SSet.{u}) ⟶ _)) ▷ Δ[1] ≫ G = snd _ _ ≫ t'.toMap := by
    have e := congrArg (ι₁ ≫ ·) hG
    simp only [comp_hom] at e
    exact hom_inj (e.trans ht')
  have hφ₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ φ = t.toMap := by
    rw [reassoc_of% (hr 0 ι₀ (ι₀_snd _)), hG₀, lift_snd_assoc, Category.id_comp]
  have hφ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ φ = t'.toMap := by
    rw [reassoc_of% (hr 1 ι₁ (ι₁_snd _)), hG₁, lift_snd_assoc, Category.id_comp]
  have hψ : ∀ (i : Fin 2) (J : (Δ[0] : SSet.{u}) ⊗ (Δ[0] ⊗ Δ[1]) ⟶ _),
      J ≫ fst _ _ = 𝟙 _ → J ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          lift (lift pt (lift pt (fst _ _))) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift pt (lift pt (𝟙 Δ[1])) ≫ J := by
    intro i J hJ hJ'
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, hJ, Category.comp_id, lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
    · rw [Category.assoc, Category.assoc, hJ', lift_snd, lift_snd, comp_const]
  have hψ₀ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ =
      (SSet.const e : Δ[1] ⟶ D) := by
    rw [reassoc_of% (hψ 0 ι₀ (ι₀_fst _) (ι₀_snd _)), g₀, lift_fst_assoc, comp_const]
  have hψ₁ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ φ =
      (l.map π).toMap := by
    rw [reassoc_of% (hψ 1 ι₁ (ι₁_fst _) (ι₁_snd _)), g₁, lift_snd_assoc, hH, Category.assoc,
      lift_snd_assoc, Category.id_comp]
    exact yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans ((congrArg (π.app _)
      (Equiv.apply_symm_apply yonedaEquiv l.edge)).trans
        (Equiv.apply_symm_apply yonedaEquiv (l.map π).edge).symm))
  have h00 : φ.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) = e := by
    refine (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ D =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) hψ₀).trans ?_
    exact SSet.const_app_vertex _ _
  have h11 : φ.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) = π.app _ k' := by
    have e' := congrArg yonedaEquiv (δ_zero_toMap (l.map π))
    rw [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at e'
    exact (congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ D =>
      f.app _ (stdSimplex.obj₀Equiv.symm 1)) hψ₁).trans e'
  let d : Edge e (π.app _ k') := squareDiagonal.map φ |>.ofEq h00 h11
  obtain ⟨a, b⟩ := homMk_square φ (Edge.id e) t' t (l.map π) d
    (by rw [hψ₀, ← Edge.toMap_id, Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hφ₁, Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hφ₀, Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hψ₁, Edge.toMap, Equiv.apply_symm_apply])
    (by rfl)
  have he := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) e
  have a' := (congrArg (· ≫ Truncated.HomotopyCategory.homMk t'.toTruncated) he).symm.trans a
  exact b.trans (a'.symm.trans (Category.id_comp _))

/-- A triangle gives a cocone under its first edge, over its long edge. -/
theorem exists_lift_of_compStruct {k : K _⦋0⦌} {q : Edge e o} {j : Edge o (π.app _ k)}
    {t : Edge e (π.app _ k)} (s : Edge.CompStruct q j t) (h₀ h₁) :
    ∃ w : Δ[0] ⟶ sliceOver π q.toMap,
      w ≫ restrict π (stdSimplex.δ (1 : Fin 2)) (δ_one_toMap q) =
        hom (snd _ _ ≫ t.toMap) (SSet.const k) h₀ h₁ := by
  obtain ⟨c₂, c₁, c₀⟩ := s.δ_comp_simplex
  have hk : (SSet.yonedaEquiv.symm s.simplex).app _ (stdSimplex.obj₀Equiv.symm 2) = π.app _ k := by
    have e₀ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 2) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by decide
    have e₁ := congrArg yonedaEquiv (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) c₀)
    dsimp only at e₁
    rw [reassoc_of% e₀, const_comp, yonedaEquiv_const, δ_zero_toMap, yonedaEquiv_const] at e₁
    exact e₁
  let G : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ D :=
    fst _ _ ▷ _ ≫ coneToTriangle ≫ SSet.yonedaEquiv.symm s.simplex
  have G₀ : ι₀ ≫ G = fst _ _ ≫ q.toMap := by rw [ι₀_comp_assoc, ι₀_coneToTriangle_assoc, c₂]
  have G₁ : ι₁ ≫ G = snd _ _ ≫ SSet.const k ≫ π := by
    rw [ι₁_comp_assoc, ι₁_coneToTriangle_assoc, const_comp, comp_const, const_comp, comp_const, hk]
  refine ⟨hom G (SSet.const k) G₀ G₁, ?_⟩
  rw [hom_restrict]
  congr 1
  have e₂ : (stdSimplex.δ (1 : Fin 2) ▷ (Δ[0] : SSet.{u})) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ coneToTriangle =
      snd _ _ ≫ stdSimplex.δ (1 : Fin 3) := by
    ext d ⟨⟨a, b⟩, c⟩
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change ite (stdSimplex.asOrderHom c i = 0) _ _ = Fin.succAbove 1 (stdSimplex.asOrderHom c i)
    obtain hc | hc : stdSimplex.asOrderHom c i = 0 ∨ stdSimplex.asOrderHom c i = 1 := by
      rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom c i, rfl⟩ with h | h <;> simp [← h]
    · rw [if_pos hc, hc]
      change Fin.castSucc (Fin.succAbove (1 : Fin 2) (stdSimplex.asOrderHom a i)) = _
      rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom a i) 0]
      rfl
    · rw [if_neg (by rw [hc]; decide), hc]
      rfl
  rw [reassoc_of% e₂, c₁]

end sliceOver

end InfinityCat
