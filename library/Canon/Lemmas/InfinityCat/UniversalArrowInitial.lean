import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.UnderObjects
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Universal arrows are initial objects of the comma category

Let `G : D ⟶ C` be a map of quasicategories and `e : c ⟶ G d` an edge.  The objects under the
vertex `(d, e)` of `c / G` form a left fibration over `c / G`, and, by composition with the
projection, a trivial fibration over the objects under `d`.  On the fibres over a vertex `y` of
`D` the first map is, up to homotopy, the comparison map `Map(d, y) ⟶ Map(c, G y)`.  So if `e`
is a universal arrow the first map is a trivial fibration, and `(d, e)` is strongly initial as
the identity of `(d, e)` is; conversely a strongly initial vertex makes it a trivial fibration (Lurie, *Higher topos theory*, Propositions 4.4.4.5 and 5.2.4.2).

## Main results

* `InfinityCat.underObjects.isStronglyInitial_of_isUniversalArrow`: the vertex of a universal
  arrow is strongly initial.
* `InfinityCat.underObjects.isUniversalArrow_of_isStronglyInitial`: the converse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped SSet.modelCategoryQuillen

namespace InfinityCat

namespace underObjects

variable {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌}

/-- The vertex of `c / G` of an edge from `c` to a value of `G`. -/
noncomputable def ofEdge {d : D _⦋0⦌} (e : Edge c (G.app _ d)) : (underObjects G c) _⦋0⦌ :=
  SSet.yonedaEquiv (mk (SSet.const d) (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (ι₀_snd_edge e _) ((ι₁_snd_edge e _).trans (const_comp _ _).symm))

/-- The vertex of an edge lies over its object. -/
theorem base_ofEdge {d : D _⦋0⦌} (e : Edge c (G.app _ d)) : (base G c).app _ (ofEdge e) = d := by
  rw [ofEdge, ← SSet.yonedaEquiv_comp, mk_base, yonedaEquiv_const]

/-- The family of a constant map at the vertex of an edge is the edge. -/
theorem homotopy_const_ofEdge {d : D _⦋0⦌} (e : Edge c (G.app _ d)) (T : SSet.{u}) :
    homotopy (SSet.const (ofEdge e) : T ⟶ underObjects G c) =
      snd T Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [show (SSet.const (ofEdge e) : T ⟶ underObjects G c) =
      stdSimplex.isTerminalObj₀.from T ≫ SSet.yonedaEquiv.symm (ofEdge e) by
    rw [SSet.yonedaEquiv_symm_zero, comp_const], ofEdge, Equiv.symm_apply_apply, homotopy_comp,
    homotopy_mk, whiskerRight_snd_assoc]

/-- Maps into a mapping space with the same family of arrows are equal. -/
theorem _root_.InfinityCat.MapSpace.hom_ext_family {a b : C _⦋0⦌} {M : SSet.{u}}
    {φ φ' : M ⟶ SSet.mapSpace C a b} (h : MapSpace.family φ = MapSpace.family φ') : φ = φ' := by
  have key : ∀ ψ : M ⟶ SSet.mapSpace C a b, MapSpace.family ψ = lift (snd M Δ[1]) (fst M Δ[1]) ≫
      MonoidalClosed.uncurry (ψ ≫ MapSpace.toArrows) := fun ψ => by
    rw [MapSpace.family_eq, MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [key, key] at h
  refine pullback.hom_ext (MonoidalClosed.uncurry_injective ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := congrArg (lift (snd Δ[1] M) (fst Δ[1] M) ≫ ·) h
  simp only [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp] at this
  exact this

/-- The map from a fibre of `c / G` to the mapping space. -/
theorem exists_fibreFamily (G : D ⟶ C) (c : C _⦋0⦌) (y : D _⦋0⦌) :
    ∃ ν : pullback (base G c) (SSet.const y : Δ[0] ⟶ D) ⟶ SSet.mapSpace C c (G.app _ y),
      IsIso ν ∧ MapSpace.family ν =
        homotopy (pullback.fst (base G c) (SSet.const y : Δ[0] ⟶ D)) := by
  let M := pullback (base G c) (SSet.const y : Δ[0] ⟶ D)
  obtain ⟨ν, hν⟩ := MapSpace.exists_family_eq (a := c) (b := G.app _ y)
    (homotopy (pullback.fst (base G c) (SSet.const y : Δ[0] ⟶ D))) (homotopy_ends _).1
    (by rw [(homotopy_ends _).2, pullback.condition, comp_const, const_comp])
  let μ₀ : SSet.mapSpace C c (G.app _ y) ⟶ underObjects G c :=
    mk (SSet.const y) (mapSpaceEval C c (G.app _ y)) MapSpace.ι₀_eval
      (MapSpace.ι₁_eval.trans (const_comp _ _).symm)
  let μ : SSet.mapSpace C c (G.app _ y) ⟶ M :=
    pullback.lift μ₀ (stdSimplex.isTerminalObj₀.from _) (by rw [mk_base, comp_const])
  have h₁ : ν ≫ μ = 𝟙 M := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, comp_const, pullback.condition, comp_const]
    · rw [homotopy_comp, homotopy_mk]
      exact hν
  have h₂ : μ ≫ ν = 𝟙 _ := by
    refine MapSpace.hom_ext_family ?_
    rw [MapSpace.family_comp, hν, MapSpace.family_id, ← homotopy_comp, pullback.lift_fst,
      homotopy_mk]
  exact ⟨ν, ⟨μ, h₁, h₂⟩, hν⟩

/-- The fibres of `c / G` are Kan complexes. -/
theorem kanComplex_fibre [Quasicategory C] (G : D ⟶ C) (c : C _⦋0⦌) (y : D _⦋0⦌) :
    KanComplex (pullback (base G c) (SSet.const y : Δ[0] ⟶ D)) := by
  have h : leftFibrations (pullback.snd (base G c) (SSet.const y : Δ[0] ⟶ D)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback _ _) (leftFibrations_base G c)
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := h.fibration_of_kanComplex
  exact HomotopicalAlgebra.isFibrant_of_fibration
    (pullback.snd (base G c) (SSet.const y : Δ[0] ⟶ D))

/-- The constant family at a vertex, its identity, is strongly initial among the objects under
it. -/
theorem isStronglyInitial_mk_const {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    IsStronglyInitial (SSet.yonedaEquiv (mk (G := 𝟙 X) (c := x) (SSet.const x : Δ[0] ⟶ X)
      (SSet.const x) (comp_const _ _) ((comp_const _ _).trans (Category.comp_id _).symm))) := by
  intro n σ hσ
  let f : Δ[0] ⟶ underObjects (𝟙 X) x :=
    mk (SSet.const x) (SSet.const x) (comp_const _ _)
      ((comp_const _ _).trans (Category.comp_id _).symm)
  let g : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X := lift (snd _ _) (fst _ _) ≫ homotopy σ
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero ∂Δ[n + 1]
    (fun b => by simp [boundary_obj_eq_univ]) g (SSet.const x) (by
      rw [comp_const, ← (homotopy_ends σ).1]
      ext k y
      rfl) fun m b _ hbA => by
    have hb : b 0 = 0 := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hbA h
      obtain ⟨i, hi⟩ := hsurj 0
      exact le_antisymm (((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _)
    refine ⟨x, ?_⟩
    rw [show (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b,
        by simp [boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 from
      Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hb)]
    have e : SSet.yonedaEquiv.symm (boundaryVertex n 0) ≫ σ = f := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hσ]
    have := congrArg (fun f => homotopy f) e
    simp only [homotopy_comp, f, homotopy_mk] at this
    exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app (op ⦋1⦌)
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) this).trans
      (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map φ.op x) (Subsingleton.elim _ _))
  let L : Δ[n + 1] ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
  refine ⟨mk (ι₁ ≫ L) L ?_ (Category.comp_id _).symm, hom_ext ?_ ?_⟩
  · rw [← hl₀, ← Category.assoc]
    refine congrArg (· ≫ l) ?_
    ext k y <;> rfl
  · rw [Category.assoc, mk_base, ← ι₁_comp_assoc]
    refine (congrArg (ι₁ ≫ lift (snd _ _) (fst _ _) ≫ ·) hl).trans ?_
    exact (homotopy_ends σ).2.trans (Category.comp_id _)
  · rw [homotopy_comp, homotopy_mk]
    exact congrArg (lift (snd _ _) (fst _ _) ≫ ·) hl

/-- The identity is strongly initial among the objects under a vertex. -/
theorem isStronglyInitial_id {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    ∃ i : (underObjects (𝟙 X) x) _⦋0⦌, IsStronglyInitial i ∧ (base (𝟙 X) x).app _ i = x :=
  ⟨_, isStronglyInitial_mk_const x, by rw [← SSet.yonedaEquiv_comp, mk_base, yonedaEquiv_const]⟩

variable [Quasicategory C] [Quasicategory D]

omit [Quasicategory C] [Quasicategory D] in
/-- The projection from the objects under a strongly initial vertex is a trivial fibration. -/
theorem trivialFibrations_base_of_isStronglyInitial {T : SSet.{u}} {x : T _⦋0⦌}
    (hx : IsStronglyInitial x) : trivialFibrations (base (𝟙 T) x) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {top bot} sq => ?_⟩
  let pt : T ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from T
  have hx' : IsInitialOver pt x := fun n σ τ _ hσ =>
    (hx n σ hσ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨F, hFA, hF₀, hF₁, -⟩ := IsInitialOver.exists_cylinder_lift (π := pt) ∂Δ[m]
    (homotopy top) (g₀ := SSet.const x) (g₁ := bot)
    (by rw [(homotopy_ends top).1, comp_const])
    (by rw [(homotopy_ends top).2, Category.comp_id, sq.w])
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun k c' _ => by rwa [const_app_vertex]
  exact ⟨⟨⟨mk bot F hF₀ (by rw [hF₁, Category.comp_id]), hom_ext
    (by rw [Category.assoc, mk_base, sq.w]) (by rw [homotopy_comp, homotopy_mk, hFA]),
    mk_base _ _ _ _⟩⟩⟩

omit [Quasicategory D] in
/-- In the fibres over a vertex `y` the family of an object under `(d, e)` has the class of the
composite of `e` with the image of its projection. -/
theorem cls_family_eq {d y : D _⦋0⦌} {e : Edge c (G.app _ d)} {M : SSet.{u}}
    (f : M ⟶ underObjects (𝟙 (underObjects G c)) (ofEdge e))
    (π : M ⟶ SSet.mapSpace C c (G.app _ y))
    (hπ : MapSpace.family π = homotopy (f ≫ base _ _)) (α : M ⟶ SSet.mapSpace D d y)
    (hα : MapSpace.family α = homotopy f ≫ base G c)
    {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)} (hφ : IsComparisonMap G e y φ) :
    MapSpace.cls π = MapSpace.cls (α ≫ φ) := by
  have hsq := MapEdge.cls_square (homotopy (homotopy f)) (f := SSet.const c) (g := SSet.const c)
    (g' := SSet.const (G.app _ d)) (k := SSet.const (G.app _ y))
    (fst M Δ[1] ≫ SSet.const c) (MapSpace.family π) (snd M Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (MapSpace.family α ≫ G) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (MapSpace.ι₀_family π)
    (MapSpace.ι₁_family π) (ι₀_snd_edge e M) (ι₁_snd_edge e M)
    (by rw [MapSpace.ι₀_family_assoc, const_comp]) (by rw [MapSpace.ι₁_family_assoc, const_comp])
    (by rw [(homotopy_ends _).1, comp_const])
    (by rw [← homotopy_comp, (homotopy_ends f).2, Category.comp_id, hπ])
    (by rw [← homotopy_comp, (homotopy_ends f).1, homotopy_const_ofEdge])
    (by rw [(homotopy_ends _).2, hα])
  rw [MapEdge.cls_fst, Category.id_comp] at hsq
  refine hsq.trans ?_
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1
    ((isComparisonMap_iff φ).1 hφ)
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(α ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  on_goal 1 => refine (congrArg ((α ▷ Δ[1]) ≫ ·) s₂).trans ?_
  on_goal 2 => refine (congrArg ((α ▷ Δ[1]) ≫ ·) s₀).trans ?_
  on_goal 3 => refine (congrArg ((α ▷ Δ[1]) ≫ ·) s₁).trans ?_
  · rw [whiskerRight_snd_assoc]
  · rw [MapSpace.family_id, ← Category.assoc]
    rfl
  · rw [MapSpace.family_comp]

/-- The mapping spaces of a quasicategory are Kan complexes. -/
theorem kanComplex_mapSpace (x : C _⦋0⦌) (x' : C _⦋0⦌) : KanComplex (SSet.mapSpace C x x') := by
  obtain ⟨ν, hν, -⟩ := exists_fibreFamily (𝟙 C) x x'
  have := kanComplex_fibre (𝟙 C) x x'
  have : HomotopicalAlgebra.Fibration (inv ν) := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.rlp_of_isIso (T := _) (inv ν)
  exact (HomotopicalAlgebra.isFibrant_of_fibration (inv ν) :)

omit [Quasicategory D] in
/-- The fibres over a vertex `y` of `D` of the objects under `(d, e)` and of `c / G`: the first is
weakly equivalent to `Map(d, y)`, and the map between them is homotopic to the comparison map. -/
theorem exists_comparison_span [Quasicategory D] {d : D _⦋0⦌} (e : Edge c (G.app _ d))
    (y : D _⦋0⦌) :
    ∃ (P : SSet.{u}) (f : P ⟶ underObjects (𝟙 (underObjects G c)) (ofEdge e))
      (π : P ⟶ pullback (base G c) (SSet.const y : Δ[0] ⟶ D))
      (α : P ⟶ SSet.mapSpace D d y)
      (ν : pullback (base G c) (SSet.const y : Δ[0] ⟶ D) ⟶ SSet.mapSpace C c (G.app _ y)),
      IsPullback f π (base _ _) (pullback.fst _ _) ∧ IsIso ν ∧ HigherCat.IsWeakEquivalence α ∧
        ∀ φ, IsComparisonMap G e y φ → Nonempty (SSet.Homotopy (π ≫ ν) (α ≫ φ)) := by
  let Φ := base (𝟙 (underObjects G c)) (ofEdge e)
  let Ψ := postcomp (base G c) (ofEdge e)
  have hΨ : trivialFibrations Ψ := trivialFibrations_postcomp (leftFibrations_base G c) _
  let A := pullback (base (𝟙 D) ((base G c).app _ (ofEdge e))) (SSet.const y : Δ[0] ⟶ D)
  let P := pullback (Φ ≫ base G c) (SSet.const y : Δ[0] ⟶ D)
  let π : P ⟶ pullback (base G c) (SSet.const y : Δ[0] ⟶ D) := pullback.lift (pullback.fst _ _ ≫ Φ) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)
  have sqπ : IsPullback (pullback.fst (Φ ≫ base G c) (SSet.const y)) π Φ (pullback.fst _ _) :=
    IsPullback.of_bot (by
      simp only [π, pullback.lift_snd]
      exact IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  have hΨb : Ψ ≫ base (𝟙 D) _ = Φ ≫ base G c := mk_base _ _ _ _
  let α : P ⟶ A := pullback.lift (pullback.fst _ _ ≫ Ψ) (pullback.snd _ _)
    (by rw [Category.assoc, hΨb, pullback.condition])
  have sqα : IsPullback (pullback.fst (Φ ≫ base G c) (SSet.const y)) α Ψ (pullback.fst _ _) :=
    IsPullback.of_bot (by
      simp only [α, pullback.lift_snd, hΨb]
      exact IsPullback.of_hasPullback _ _)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  have hα : trivialFibrations α := trivialFibrations_of_isPullback sqα hΨ
  obtain ⟨νC, hνC, hfC⟩ := exists_fibreFamily G c y
  obtain ⟨νD, hνD, hfD⟩ := exists_fibreFamily (𝟙 D) ((base G c).app _ (ofEdge e)) y
  -- the map to the mapping space of `D` starts at `d`
  obtain ⟨α', hα'⟩ := MapSpace.exists_family_eq (a := d) (b := y)
    (homotopy (pullback.fst (Φ ≫ base G c) (SSet.const y : Δ[0] ⟶ D)) ≫ base G c)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp, base_ofEdge])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.comp_id, Category.assoc,
      pullback.condition, comp_const])
  have hwα : HigherCat.IsWeakEquivalence α' := by
    have hw : HigherCat.IsWeakEquivalence (α ≫ νD) :=
      (CobordismLow.isWeakEquivalence_of_rlp fun j _ => hα j ‹_›).comp
        (HigherCat.isWeakEquivalence_of_isIso νD)
    have key : ∀ (d' : D _⦋0⦌) (_ : d' = d) (a : P ⟶ SSet.mapSpace D d' y),
        MapSpace.family a = homotopy (pullback.fst (Φ ≫ base G c) (SSet.const y)) ≫ base G c →
        HigherCat.IsWeakEquivalence a → HigherCat.IsWeakEquivalence α' := by
      rintro _ rfl a ha hwa
      rwa [MapSpace.hom_ext_family (φ' := a) (hα'.trans ha.symm)]
    refine key _ (base_ofEdge e) (α ≫ νD) ?_ hw
    refine (MapSpace.family_comp α νD).trans ((congrArg _ hfD).trans ?_)
    rw [← homotopy_comp, pullback.lift_fst, homotopy_comp]
    simp only [Ψ, postcomp, homotopy_mk]
    rw [← Category.assoc, ← homotopy_comp, Category.comp_id]
  refine ⟨P, pullback.fst (Φ ≫ base G c) (SSet.const y), π, α', νC, sqπ, hνC, hwα,
    fun φ hφ => (MapSpace.nonempty_homotopy_iff _ _).2 (cls_family_eq
      (pullback.fst (Φ ≫ base G c) (SSet.const y : Δ[0] ⟶ D)) (π ≫ νC)
      (by rw [MapSpace.family_comp, hfC, ← homotopy_comp, pullback.lift_fst]) α' hα' hφ)⟩

/-- The vertex of `c / G` of a universal arrow is strongly initial. -/
theorem isStronglyInitial_of_isUniversalArrow {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsUniversalArrow G e) : IsStronglyInitial (ofEdge e) := by
  have := quasicategory G c
  obtain ⟨i₀, hi₀, hi₀b⟩ := isStronglyInitial_id (ofEdge e)
  have hΦ := leftFibrations_base (𝟙 (underObjects G c)) (ofEdge e)
  rw [← hi₀b]
  refine (isStronglyInitial_app_iff_of_trivialFibration
    (hΦ.rlp_monomorphisms_of_fibres fun t n u hu => ?_) i₀).2 hi₀
  let y : D _⦋0⦌ := (base G c).app _ t
  obtain ⟨P, f, π, α, ν, sqπ, hν, hwα, hcomp⟩ := exists_comparison_span e y
  obtain ⟨φ, hφ, φ', ⟨H₁⟩, ⟨H₂⟩⟩ := he y
  obtain ⟨H⟩ := hcomp φ hφ
  have hwπ : HigherCat.IsWeakEquivalence π := by
    refine (HigherCat.isWeakEquivalence_of_isIso ν).of_comp_right ?_
    exact (hwα.comp (HigherCat.isWeakEquivalence_of_homotopyInverse φ φ'
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₁)
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₂))).of_homotopyClass_eq
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H).symm
  have := kanComplex_fibre G c y
  have hπ : leftFibrations π :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) sqπ hΦ
  have := hπ.fibration_of_kanComplex
  have := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hwπ ∂Δ[n].ι
    (MorphismProperty.monomorphisms.infer_property _)
  let t' : Δ[n] ⟶ pullback (base G c) (SSet.const y : Δ[0] ⟶ D) :=
    pullback.lift (SSet.const t) (stdSimplex.isTerminalObj₀.from _) (by rw [const_comp, comp_const])
  have sq : CommSq (sqπ.lift u (∂Δ[n].ι ≫ t')
      (by rw [Category.assoc, pullback.lift_fst, hu, comp_const])) ∂Δ[n].ι π t' :=
    ⟨sqπ.lift_snd _ _ _⟩
  refine ⟨sq.lift ≫ f, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, sqπ.lift_fst]
  · rw [Category.assoc, sqπ.w, ← Category.assoc, sq.fac_right, pullback.lift_fst]

/-- An edge whose vertex of `c / G` is strongly initial is a universal arrow. -/
theorem isUniversalArrow_of_isStronglyInitial {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsStronglyInitial (ofEdge e)) : IsUniversalArrow G e := by
  intro y
  have := quasicategory G c
  obtain ⟨P, f, π, α, ν, sqπ, hν, hwα, hcomp⟩ := exists_comparison_span e y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap e y
  obtain ⟨H⟩ := hcomp φ hφ
  have hπ : trivialFibrations π :=
    trivialFibrations_of_isPullback sqπ (trivialFibrations_base_of_isStronglyInitial he)
  have hwφ : HigherCat.IsWeakEquivalence φ := by
    refine hwα.of_comp_left ?_
    exact ((CobordismLow.isWeakEquivalence_of_rlp fun j _ => hπ j ‹_›).comp
      (HigherCat.isWeakEquivalence_of_isIso ν)).of_homotopyClass_eq
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H)
  have := kanComplex_mapSpace (C := C) c (G.app _ y)
  have := kanComplex_mapSpace (C := D) d y
  obtain ⟨ψ, h₁, h₂⟩ := hwφ.exists_homotopyInverse
  have hcls : ∀ {X : SSet.{u}} [Quasicategory X] {a b : X _⦋0⦌} {M : SSet.{u}}
      {f g : M ⟶ SSet.mapSpace X a b}, HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g →
        MapSpace.cls f = MapSpace.cls g := by
    intro X _ a b M f g h
    have h' := HigherCat.HomotopyClass.mk_eq_mk_iff.1 h
    clear h
    induction h' with
    | rel f g hfg => exact (MapSpace.nonempty_homotopy_iff f g).1 hfg
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact ⟨φ, hφ, (MapSpace.isHomotopyEquivalence_iff φ).2 ⟨ψ, hcls h₁, hcls h₂⟩⟩

end underObjects

end InfinityCat
