/-
The marked entries of the action pulled back along a monad.
-/
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Monadicity.ModuleChart
import Canon.Lemmas.InfinityCat.Monadicity.ModuleNaturality
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The marked entries over a monad

Over the inclusion of an interval an edge of the action pulled back along a monad `T` whose
marked entry is invertible is coCartesian, and coCartesian for the action over `N(Δᵒᵖ)` also,
as `T` sends the inclusions to coCartesian edges; conversely an edge that is
coCartesian for either has an invertible marked entry as soon as one with the same start has
(compare Lurie, *Higher algebra*, Lemma 4.2.3.2).

## Main results

* `InfinityCat.Monadicity.markedOf`: the marked entries.
* `InfinityCat.Monadicity.isCoCartesianEdge_of_markedOf`,
  `InfinityCat.Monadicity.isCoCartesianEdge_fst_of_markedOf`.
* `InfinityCat.Monadicity.isInvertibleEdge_markedOf_of_fst`,
  `InfinityCat.Monadicity.isInvertibleEdge_markedOf_of_lift`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {C : SSet.{u}} {T : (monads C) _⦋0⦌}

/-- The marked entry of a simplex of the action pulled back along a monad. -/
def markedOf {n : ℕ} (s : (monadAction T) _⦋n⦌) : C _⦋n⦌ :=
  markedEntry (k := op ⦋n⦌) ((pullback.fst (evaluationAction C) (monadSection T)).app (op ⦋n⦌) s)

/-- An edge of `N(Δᵒᵖ)` whose map of intervals preserves the greatest element. -/
def KeepsLast (e : (NDelta.{u} 1) _⦋1⦌) : Prop :=
  ((ComposableArrows.hom e).unop 0).toOrderHom (Fin.last _) = Fin.last _

/-- Along an operator that keeps the last vertex the marked entry restricts to the marked entry. -/
theorem map_markedOf {n k : ℕ} (s : (monadAction T) _⦋n⦌) (ψ : ⦋k⦌ ⟶ ⦋n⦌)
    (hψ : ψ.toOrderHom (Fin.last k) = Fin.last n) :
    C.map ψ.op (markedOf s) = markedOf ((monadAction T).map ψ.op s) := by
  refine map_markedEntry_app_of_full pullback.condition (monadSection_comp T) s ψ fun c _ => ?_
  have key : ∀ (x : Fin (n + 1)), x = Fin.last n →
      ((((ComposableArrows.map' c (x : ℕ) n (Fin.le_last x) le_rfl)).unop 0).toOrderHom
        (Fin.last _) : ℕ) = ((c.obj x).unop.shape 0).len := by
    rintro _ rfl
    rw [show ComposableArrows.map' c n n le_rfl le_rfl = 𝟙 _ from c.map_id _]
    rfl
  exact key _ hψ

/-- A face through the last vertex of a triangle has the face of the marked entry as marked
entry. -/
theorem δ_markedOf (s : (monadAction T) _⦋2⦌) (i : Fin 3)
    (hi : (SimplexCategory.δ i).toOrderHom (Fin.last 1) = Fin.last 2) :
    C.δ i (markedOf s) = markedOf ((monadAction T).δ i s) :=
  map_markedOf s (SimplexCategory.δ i) hi

/-- The first face of a triangle whose last edge keeps the last vertex has the face of the
marked entry as marked entry. -/
theorem δ_two_markedOf (s : (monadAction T) _⦋2⦌)
    (h : KeepsLast ((pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      ((monadAction T).δ 0 s))) :
    C.δ 2 (markedOf s) = markedOf ((monadAction T).δ 2 s) := by
  refine map_markedEntry_app_of_full pullback.condition (monadSection_comp T) s
    (SimplexCategory.δ 2) ?_
  rintro c rfl
  rw [δ_naturality_apply] at h
  exact congrArg Fin.val h

/-- The first face of a triangle over an edge from `[1]` onto the first vertex of `[0]`: the
monad acts on the marked entry. -/
theorem δ_two_markedOf_of_first (s : (monadAction T) _⦋2⦌)
    (hf : (pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      ((monadAction T).δ 2 s) = (NDelta.{u} 1).σ 0 (NDelta.corolla 1))
    (h : ((ComposableArrows.hom ((pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      ((monadAction T).δ 0 s))).unop 0).toOrderHom (Fin.last _) = 0) :
    C.δ 2 (markedOf s) =
      (monadEndofunctor C T).app (op ⦋1⦌) (markedOf ((monadAction T).δ 2 s)) := by
  refine (map_markedEntry_app_of_first pullback.condition (monadSection_comp T) s
    (SimplexCategory.δ 2) ?_ ?_ (len_homVertexEquiv_symm_corolla T)).trans ?_
  · refine hf.trans (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op (NDelta.corolla 1)) ?_)
    exact Subsingleton.elim _ _
  · rw [δ_naturality_apply] at h
    exact h
  · exact congrArg (fun φ : C ⟶ C => φ.app (op ⦋1⦌)
      (markedOf ((monadAction T).δ 2 s)))
      (monadEndofunctor_eq T (monadSection T) rfl (len_homVertexEquiv_symm_corolla T)).symm

/-- The marked entry of a simplex of the chart is its part in `C`. -/
theorem markedOf_monadChart {n : ℕ} (j : (nerve TopDelta.{u}ᵒᵖ) _⦋n⦌) (c : C _⦋n⦌) :
    markedOf ((monadChart T).app (op ⦋n⦌) (j, c)) = c := by
  have e : (pullback.fst (evaluationAction C) (monadSection T)).app (op ⦋n⦌)
      ((monadChart T).app (op ⦋n⦌) (j, c)) = (chartFamily T).toHom.app (op ⦋n⦌) (j, c) :=
    congrArg (fun φ : nerve TopDelta.{u}ᵒᵖ ⊗ C ⟶ evaluationTotal C => φ.app (op ⦋n⦌) (j, c))
      (pullback.lift_fst (chartFamily T).toHom _ (chartFamily_action T))
  rw [markedOf, e]
  refine Eq.trans ?_ (congrArg (fun φ : Family _ (evaluationDiagram C) => (φ.val ⦋n⦌ (j, c)).2)
    (chartFamily T).ofHom_toHom)
  exact (congrArg Prod.snd (lastValue_rfl _)).symm

variable [Quasicategory C]

omit [Quasicategory C] in
/-- An edge of the value of the action at an object is invertible as soon as both of its parts
are. -/
theorem isInvertibleEdge_evaluation {X : SmallDeltaOp.{u}}
    (z : ((evaluationDiagram C).obj X) _⦋1⦌)
    (h₁ : ((compositionDiagram C).obj X).IsInvertibleEdge z.1) (h₂ : C.IsInvertibleEdge z.2) :
    ((evaluationDiagram C).obj X).IsInvertibleEdge z := by
  obtain ⟨I⟩ := h₁
  obtain ⟨J⟩ := h₂
  exact ⟨{ inv := InfinityCat.LocalizationExistence.pairEdge I.inv J.inv
           homInvId := InfinityCat.LocalizationExistence.pairCompStruct I.homInvId J.homInvId
           invHomId := InfinityCat.LocalizationExistence.pairCompStruct I.invHomId J.invHomId }⟩

/-- A monad sends an inclusion of intervals to an edge with invertible last value. -/
theorem isInvertibleEdge_lastValue_monadSection {e : (NDelta.{u} 1) _⦋1⦌}
    (he : NDelta.IsInertEdge e) {X : SmallDeltaOp.{u}}
    (hX : (show RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ from
      (monadSection T).app _ e).chain.obj (Fin.last 1) = X) :
    ((compositionDiagram C).obj X).IsInvertibleEdge
      (lastValue (show RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ from
        (monadSection T).app _ e) hX) := by
  have h := (isDeltaAlg_monadSection T).2 e (isCoCartesianEdge_id e) he
  refine isInvertibleEdge_lastValue (quasicategory_compositionDiagram C) ?_ hX
  have h' := isCoCartesianEdge_comp_iso (inv SmallDeltaOp.toNDelta) h
  rwa [compositionMonoidal, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h'

/-- The last value of an edge over a monad has the monad's last value and the marked entry as
parts, so it is invertible over an inclusion of intervals when the marked entry is. -/
theorem isInvertibleEdge_lastValue_fst (a : (monadAction T) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((pullback.snd (evaluationAction C) (monadSection T)).app _ a))
    (ha : C.IsInvertibleEdge (markedOf a)) :
    ((evaluationDiagram C).obj ((show RelativeNerveSimplex (evaluationDiagram C) ⦋1⦌ from
      (pullback.fst (evaluationAction C) (monadSection T)).app _ a).chain.obj (Fin.last 1))
      ).IsInvertibleEdge (lastValue (show RelativeNerveSimplex (evaluationDiagram C) ⦋1⦌ from
        (pullback.fst (evaluationAction C) (monadSection T)).app _ a) rfl) := by
  let s : RelativeNerveSimplex (evaluationDiagram C) ⦋1⦌ :=
    (pullback.fst (evaluationAction C) (monadSection T)).app _ a
  have hs : lastValue s rfl = s.family ⦋1⦌ (𝟙 _) := lastValue_rfl s
  have key : ∀ (t : RelativeNerveSimplex (compositionDiagram C) ⦋1⦌),
      t = (evaluationAction C).app _ s → ∀ h,
        ((compositionDiagram C).obj (s.chain.obj (Fin.last 1))).IsInvertibleEdge (lastValue t h) →
        ((compositionDiagram C).obj (s.chain.obj (Fin.last 1))).IsInvertibleEdge
          (s.family ⦋1⦌ (𝟙 _)).1 := by
    rintro _ rfl h hinv
    have e : lastValue ((evaluationAction C).app (op ⦋1⦌) s : RelativeNerveSimplex _ ⦋1⦌) h =
        (s.family ⦋1⦌ (𝟙 _)).1 :=
      lastValue_rfl (mapSimplex (forgetMarked C) s)
    rwa [e] at hinv
  have hcond : (monadSection T).app _
      ((pullback.snd (evaluationAction C) (monadSection T)).app _ a) =
      (evaluationAction C).app _ s :=
    (congrArg (fun φ : monadAction T ⟶ compositionTotal C => φ.app (op ⦋1⦌) a)
      pullback.condition).symm
  rw [hs]
  exact isInvertibleEdge_evaluation _ (key _ hcond _ (isInvertibleEdge_lastValue_monadSection hi
    (congrArg (fun t : RelativeNerveSimplex (compositionDiagram C) ⦋1⦌ =>
      t.chain.obj (Fin.last 1)) hcond))) ha

/-- Over an inclusion of intervals an edge with invertible marked entry is coCartesian for the
action over `N(Δᵒᵖ)`. -/
theorem isCoCartesianEdge_fst_of_markedOf (a : (monadAction T) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((pullback.snd (evaluationAction C) (monadSection T)).app _ a))
    (ha : C.IsInvertibleEdge (markedOf a)) :
    IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C)
      ((pullback.fst (evaluationAction C) (monadSection T)).app _ a) := by
  rw [evaluationAction_comp]
  refine isCoCartesianEdge_comp_iso _ (isCoCartesianEdge_proj (quasicategory_evaluationDiagram C) _ ?_)
  obtain ⟨I⟩ := isInvertibleEdge_lastValue_fst a hi ha
  exact ⟨I.ofEq rfl⟩

/-- Over an inclusion of intervals an edge over a monad with invertible marked entry is
coCartesian. -/
theorem isCoCartesianEdge_of_markedOf (a : (monadAction T) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((pullback.snd (evaluationAction C) (monadSection T)).app _ a))
    (ha : C.IsInvertibleEdge (markedOf a)) :
    IsCoCartesianEdge (pullback.snd (evaluationAction C) (monadSection T)) a := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
    (isCoCartesianEdge_nerveMapNat (forgetMarked C) (fun _ => innerFibration_fst _ C)
      (quasicategory_compositionDiagram C) _ ?_)
  obtain ⟨I⟩ := isInvertibleEdge_lastValue_fst a hi ha
  exact ⟨I.ofEq rfl⟩

/-- An edge coCartesian for the action over `N(Δᵒᵖ)` has an invertible marked entry. -/
theorem isInvertibleEdge_markedEntry {e : (evaluationTotal C) _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj (evaluationDiagram C)) e) :
    C.IsInvertibleEdge (markedEntry (k := op ⦋1⦌) e) := by
  have h := isInvertibleEdge_lastValue (quasicategory_evaluationDiagram C) he rfl
  have h₂ := InfinityCat.LocalizationExistence.isInvertibleEdge_app (snd _ C) h
  refine (congrArg C.IsInvertibleEdge ?_).mp h₂
  exact congrArg Prod.snd (lastValue_rfl _)

/-- An edge over a monad coCartesian for the action over `N(Δᵒᵖ)` has an invertible marked
entry. -/
theorem isInvertibleEdge_markedOf_of_fst (a : (monadAction T) _⦋1⦌)
    (ha : IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C)
      ((pullback.fst (evaluationAction C) (monadSection T)).app _ a)) :
    C.IsInvertibleEdge (markedOf a) := by
  rw [evaluationAction_comp] at ha
  have h := isCoCartesianEdge_comp_iso (inv SmallDeltaOp.toNDelta) ha
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  exact isInvertibleEdge_markedEntry h

/-- An invertible edge over a monad has an invertible marked entry. -/
theorem isInvertibleEdge_markedOf_of_invertible (a : (monadAction T) _⦋1⦌)
    (ha : Nonempty (Edge.mk' a).InvStruct) : C.IsInvertibleEdge (markedOf a) := by
  have := innerFibration_proj (evaluationDiagram C) (quasicategory_evaluationDiagram C)
  refine isInvertibleEdge_markedEntry (isCoCartesianEdge_of_invStruct _ ?_)
  exact ⟨(ha.some.map (pullback.fst (evaluationAction C) (monadSection T))).ofEq rfl⟩

/-- A coCartesian edge over a monad has an invertible marked entry as soon as an edge with the
same start over the same edge has. -/
theorem isInvertibleEdge_markedOf_of_lift (a a₀ : (monadAction T) _⦋1⦌)
    (ha : IsCoCartesianEdge (pullback.snd (evaluationAction C) (monadSection T)) a)
    (hs : (monadAction T).δ 1 a₀ = (monadAction T).δ 1 a)
    (hq : (pullback.snd (evaluationAction C) (monadSection T)).app _ a₀ =
      (pullback.snd (evaluationAction C) (monadSection T)).app _ a)
    (hi : NDelta.IsInertEdge ((pullback.snd (evaluationAction C) (monadSection T)).app _ a))
    (h₀ : C.IsInvertibleEdge (markedOf a₀)) : C.IsInvertibleEdge (markedOf a) := by
  let q := pullback.snd (evaluationAction C) (monadSection T)
  have hq₀ : InnerFibration q := inferInstance
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨t, h₂, h₁, ht⟩ := ha.exists_two_simplex a₀ hs
    ((NDelta.{u} 1).σ 1 (q.app _ a)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans hq.symm)
  have hw : IsCoCartesianEdge q ((monadAction T).δ 0 t) :=
    IsCoCartesianEdge.second_of_triangle hq₀ t (by rw [h₂]; exact ha)
      (by rw [h₁]; exact isCoCartesianEdge_of_markedOf a₀ (hq ▸ hi) h₀)
  have hd : q.app _ ((monadAction T).δ 0 t) =
      (NDelta.{u} 1).σ 0 ((NDelta.{u} 1).δ 0 (q.app _ a)) := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have hkeep : KeepsLast (q.app _ ((monadAction T).δ 0 t)) := by
    rw [hd]
    exact congrArg (fun g => (g.unop 0).toOrderHom (Fin.last _))
      ((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 from (NDelta.{u} 1).δ 0 (q.app _ a)).map_id 0)
  have e₂ := δ_two_markedOf t hkeep
  have e₁ := δ_markedOf t 1 rfl
  have e₀ := δ_markedOf t 0 rfl
  rw [h₂] at e₂
  rw [h₁] at e₁
  rw [← e₂]
  refine (isInvertibleEdge_δ_two_iff (markedOf t) ?_).2 (by rw [e₁]; exact h₀)
  rw [e₀]
  exact isInvertibleEdge_markedOf_of_invertible _ (hw.invStruct_of_degenerate hd)

/-- The first face of the marked entry of a triangle is invertible as soon as the first edge is
over an inclusion of intervals and has an invertible marked entry. -/
theorem isInvertibleEdge_δ_two_markedOf (s : (monadAction T) _⦋2⦌)
    (hi : NDelta.IsInertEdge ((pullback.snd (evaluationAction C) (monadSection T)).app _
      ((monadAction T).δ 2 s)))
    (h : C.IsInvertibleEdge (markedOf ((monadAction T).δ 2 s))) :
    C.IsInvertibleEdge (C.δ 2 (markedOf s)) := by
  let s' : RelativeNerveSimplex (evaluationDiagram C) ⦋2⦌ :=
    (pullback.fst (evaluationAction C) (monadSection T)).app (op ⦋2⦌) s
  have hb := isInvertibleEdge_lastValue_fst _ hi h
  have he : (pullback.fst (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      ((monadAction T).δ 2 s) =
        (evaluationTotal C).map (SimplexCategory.δ (2 : Fin 3)).op s' :=
    NatTrans.naturality_apply _ _ _
  have key : ∀ (t : RelativeNerveSimplex (evaluationDiagram C) ⦋1⦌),
      t = (evaluationTotal C).map (SimplexCategory.δ (2 : Fin 3)).op s' →
      ((evaluationDiagram C).obj (t.chain.obj (Fin.last 1))).IsInvertibleEdge (lastValue t rfl) →
      C.IsInvertibleEdge (C.δ 2 (markedOf s)) := by
    rintro _ rfl ht
    have h₂ := InfinityCat.LocalizationExistence.isInvertibleEdge_app
      ((evaluationDiagram C).map (eqToHom rfl ≫ s'.chain.map (homOfLE (Fin.le_last
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (Fin.last 1)))) ≫ eqToHom rfl) ≫ snd _ C) ht
    refine (congrArg C.IsInvertibleEdge ?_).mp h₂
    refine (congrArg Prod.snd (map_lastValue s' (SimplexCategory.δ (2 : Fin 3)) rfl rfl).symm).trans
      ?_
    exact congrArg (fun z => C.δ 2 (Prod.snd z)) (lastValue_rfl s')
  exact key _ he hb

end

end InfinityCat.Monadicity
