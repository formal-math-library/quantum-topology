import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.LoopingCell

/-!
# Coherent transformations out of a pair of points

Over a category with an object that has a unique arrow to every object, the homotopy coherent
transformations out of the constant diagram at a two-element set are the pairs of values at
that object. Pointed at one of the two points, the transformations into a diagram of Kan complexes
are classified by their value at the other one; and pointing over a weakly contractible space of
restrictions changes nothing.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- The section of the evaluation at a universal element, evaluated at an element, is the map of
the arrow that classifies the element; the diagrams may live in any universe. -/
theorem UniversalElement.coherentNatSection_evalAt_elem {P : D ⥤ Type u} {c d : D}
    (w : UniversalElement P c) (G : D ⥤ SSet.{u}) (x : P.obj d) :
    w.coherentNatSection G ≫ coherentNat.evalAt (F := P ⋙ discrete) d x = G.map (w.arrow x) := by
  ext Δ y
  change SSet.yonedaEquiv ((w.sect (G := G) (SSet.yonedaEquiv.symm y)).evalAt d x) = _
  have h : (w.sect (G := G) (SSet.yonedaEquiv.symm y)).evalAt d x =
      SSet.yonedaEquiv.symm y ≫ G.map (w.arrow x) := by
    refine (lift_const_lift (A := discrete.obj (P.obj d)) x _ _).trans ?_
    refine (congrArg (_ ≫ ·) (w.lift_const_sect _ 0 (ComposableArrows.mk₀ d) x)).trans ?_
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ?_
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun t => SSet.yonedaEquiv.symm y ≫ G.map t) (Category.comp_id _)
  rw [h]
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

/-- The section of the evaluation at a universal element is a weak homotopy equivalence. -/
theorem UniversalElement.isWeakEquivalence_section {P : D ⥤ Type u} {c : D}
    (w : UniversalElement P c) (G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (w.coherentNatSection G) :=
  IsWeakEquivalence.of_comp_right (w.isWeakEquivalence_evalAt G)
    (by rw [w.coherentNatSection_evalAt]; exact isWeakEquivalence_id _)

namespace PointPair

variable (D) in
/-- The constant diagram at one point. -/
abbrev one : D ⥤ Type u := (Functor.const D).obj (ULift.{u} PUnit.{1})

variable (D) in
/-- The constant diagram at two points. -/
abbrev two : D ⥤ Type u := (Functor.const D).obj (ULift.{u} Bool)

/-- The inclusion of one of the two points. -/
def incl (b : Bool) : one.{u} D ⟶ two.{u} D := (Functor.const D).map (↾fun _ => ULift.up b)

/-- A transformation out of two points is determined by its restrictions to each. -/
def toPair (G : D ⥤ SSet.{u}) :
    coherentNat (two.{u} D ⋙ discrete) G ⟶
      coherentNat (one.{u} D ⋙ discrete) G ⊗ coherentNat (one.{u} D ⋙ discrete) G :=
  lift (coherentNat.precomp (Functor.whiskerRight (incl false) discrete) G)
    (coherentNat.precomp (Functor.whiskerRight (incl true) discrete) G)

/-- A transformation out of two points is the same as a pair of transformations out of one. -/
theorem isIso_toPair (G : D ⥤ SSet.{u}) : IsIso (toPair G) := by
  have : ∀ Δ, IsIso ((toPair G).app Δ) := fun Δ => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ h => ?_, ?_⟩
    · refine Subtype.ext (funext fun m => funext fun σ => discrete_tensor_hom_ext fun p => ?_)
      obtain ⟨_ | _⟩ := p
      · exact congrArg (fun t => lift (SSet.const (Y := discrete.obj (ULift.{u} PUnit.{1}))
            (ULift.up PUnit.unit))
          (𝟙 _) ≫ t) (congrFun (congrFun (congrArg (fun q => q.1.1) h) m) σ)
      · exact congrArg (fun t => lift (SSet.const (Y := discrete.obj (ULift.{u} PUnit.{1}))
            (ULift.up PUnit.unit))
          (𝟙 _) ≫ t) (congrFun (congrFun (congrArg (fun q => q.2.1) h) m) σ)
    · rintro ⟨φ, ψ⟩
      let χ : CoherentFamily (two.{u} D ⋙ discrete) G (SSet.stdSimplex.obj Δ.unop) := fun m σ =>
        discreteDesc fun p => lift (SSet.const (Y := discrete.obj (ULift.{u} PUnit.{1}))
            (ULift.up PUnit.unit))
          (𝟙 _) ≫ (bif p.down then ψ.1 m σ else φ.1 m σ)
      have hχ : χ.IsCoherent := fun k n θ σ => by
        ext q ⟨⟨b⟩, r⟩
        cases b
        · exact congrArg (fun f => f.app q (ULift.up PUnit.unit, r)) (φ.2 k n θ σ)
        · exact congrArg (fun f => f.app q (ULift.up PUnit.unit, r)) (ψ.2 k n θ σ)
      refine ⟨⟨χ, hχ⟩, Prod.ext (Subtype.ext (funext fun m => funext fun σ => ?_))
        (Subtype.ext (funext fun m => funext fun σ => ?_))⟩
      · ext q ⟨_, r⟩
        rfl
      · ext q ⟨_, r⟩
        rfl
  exact NatIso.isIso_of_isIso_app _

/-- The vertex of the pair of points at one of the two. -/
abbrev vertex (b : Bool) (d : D) : ((two.{u} D ⋙ discrete).obj d) _⦋0⦌ := ULift.up b

/-- Over a category in which an object has a unique arrow to every other, evaluation there at the
two points is a weak homotopy equivalence onto the pairs. -/
theorem isWeakEquivalence_evalAt_pair {c : D} (w : UniversalElement (one.{u} D) c)
    (G : D ⥤ SSet.{u}) (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsWeakEquivalence (lift (coherentNat.evalAt (G := G) c (vertex false c))
      (coherentNat.evalAt (G := G) c (vertex true c))) := by
  have : SSet.KanComplex (G.obj c) := hG c
  have : SSet.KanComplex (coherentNat (one.{u} D ⋙ discrete) G) :=
    coherentNat.kanComplex_of_kanComplex hG
  have := isIso_toPair G
  have h := w.isWeakEquivalence_evalAt G
  have e : toPair G ≫ (coherentNat.evalAt c w.elt ⊗ₘ coherentNat.evalAt c w.elt) =
      lift (coherentNat.evalAt (G := G) c (vertex false c))
        (coherentNat.evalAt (G := G) c (vertex true c)) := by
    rw [toPair, lift_map, coherentNat.precomp_evalAt, coherentNat.precomp_evalAt]
    rfl
  rw [← e]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_tensorHom_of_kanComplex h h)

end PointPair

/-- Over a weakly contractible Kan complex, the projection of a homotopy fibre to the total space
is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_of_toUnit {X Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Z] (hZ : IsWeakEquivalence (toUnit Z)) (f : X ⟶ Z) (g : Δ[0] ⟶ Z) :
    IsWeakEquivalence (hoPullback.fst f g) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let c : Z ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Z
  have hc : IsWeakEquivalence c := by
    have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
    refine (isWeakEquivalence_of_isIso (toUnit Δ[0])).of_comp_right ?_
    rw [toUnit_unique (c ≫ toUnit _) (toUnit Z)]
    exact hZ
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f) (g := g)
    (f' := f ≫ c) (g' := 𝟙 Δ[0]) (isWeakEquivalence_id X) (isWeakEquivalence_id _) hc
    (Category.id_comp _).symm (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h := hm.comp (isWeakEquivalence_hoPullback_fst_of_isIso (f ≫ c) (𝟙 Δ[0]))
  rwa [hoPullback.map_fst, Category.comp_id] at h

namespace PointPair

/-- Pointed at one of the two points, transformations into Kan complexes are classified by their
value at the other one. -/
theorem isWeakEquivalence_fst_evalAt {c : D} (w : UniversalElement (one.{u} D) c)
    (G : D ⥤ SSet.{u}) (hG : ∀ d, SSet.KanComplex (G.obj d)) (b : Bool)
    (g : Δ[0] ⟶ coherentNat (one.{u} D ⋙ discrete) G) :
    IsWeakEquivalence (hoPullback.fst
      (coherentNat.precomp (Functor.whiskerRight (incl b) discrete) G) g ≫
        coherentNat.evalAt (G := G) c (vertex (!b) c)) := by
  have : SSet.KanComplex (G.obj c) := hG c
  have : SSet.KanComplex (coherentNat (one.{u} D ⋙ discrete) G) :=
    coherentNat.kanComplex_of_kanComplex hG
  have : SSet.KanComplex (coherentNat (two.{u} D ⋙ discrete) G) :=
    coherentNat.kanComplex_of_kanComplex hG
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let α := lift (coherentNat.evalAt (G := G) c (vertex (!b) c))
      (coherentNat.evalAt (G := G) c (vertex b c))
  have hα : IsWeakEquivalence α := by
    cases b
    · have h := (isWeakEquivalence_evalAt_pair w G hG).comp
        (isWeakEquivalence_of_isIso (β_ (G.obj c) (G.obj c)).hom)
      have e : lift (coherentNat.evalAt (G := G) c (vertex false c))
          (coherentNat.evalAt (G := G) c (vertex true c)) ≫ (β_ (G.obj c) (G.obj c)).hom = α := by
        ext : 1 <;> simp [α]
      rwa [e] at h
    · exact isWeakEquivalence_evalAt_pair w G hG
  have hf : coherentNat.precomp (Functor.whiskerRight (incl b) discrete) G ≫
      coherentNat.evalAt c w.elt = α ≫ snd _ _ := by
    rw [coherentNat.precomp_evalAt, lift_snd]
    rfl
  have : SSet.KanComplex (G.obj c ⊗ G.obj c) := kanComplex_tensor _ _
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (g := g)
    (g' := g ≫ coherentNat.evalAt c w.elt) hα (isWeakEquivalence_id _)
    (w.isWeakEquivalence_evalAt G) hf (Category.id_comp _).symm
  let x := g ≫ coherentNat.evalAt (G := G) c w.elt
  have hs : (lift (𝟙 (G.obj c)) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x)) ≫ snd _ _ =
      SSet.stdSimplex.isTerminalObj₀.from (G.obj c) ≫ x := lift_snd _ _
  have := fibration_snd (G.obj c) (G.obj c)
  have hsq : IsPullback (lift (𝟙 (G.obj c)) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x))
      (SSet.stdSimplex.isTerminalObj₀.from (G.obj c)) (snd _ _) x := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hs (fun s => s.fst ≫ fst _ _)
      (fun s => ?_) (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h₁ _ => ?_)
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · rw [Category.assoc, lift_snd, s.condition, ← Category.assoc]
        exact congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← h₁, Category.assoc, lift_fst, Category.comp_id]
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst hsq
  have hp : IsWeakEquivalence (hoPullback.fst (snd (G.obj c) (G.obj c)) x ≫ fst _ _) := by
    refine IsWeakEquivalence.of_comp_left hl ?_
    rw [hoPullback.lift_fst_assoc, lift_fst]
    exact isWeakEquivalence_id _
  have h := hm.comp hp
  rwa [hoPullback.map_fst_assoc, lift_fst] at h

end PointPair

end HigherCat
