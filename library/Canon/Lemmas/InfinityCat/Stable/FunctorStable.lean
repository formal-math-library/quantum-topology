import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Functor categories into stable categories are stable

The opposite of a stable ∞-category is stable.  The maps from a simplicial set to a stable
∞-category form a stable ∞-category, in which zero objects, pushout squares and pullback squares
with zero lower left corners are detected at every vertex (Lurie, *Higher algebra*,
Proposition 1.1.3.1).

## Main results

* `InfinityCat.isStableCategory_op`
* `InfinityCat.isPullbackSquare_iff_evalAt`
* `InfinityCat.isStableCategory_ihom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {K C : SSet.{u}}

/-- The lower left corner of a reversed square is zero exactly when that of the square is. -/
theorem isZeroVertex_opSquare {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} :
    IsZeroVertex C.op ((opSquare z).app _ (unitSquareVertex 0 1)) ↔
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) := by
  rw [opSquare_app_vertex]
  exact isZeroVertex_op_iff _

/-- Null squares of a stable ∞-category are pullback squares exactly when pushout squares. -/
theorem isPullbackSquare_iff_isPushoutSquare (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
  hC.pullback_iff_pushout _ _ hz

/-- **A quasicategory is stable as soon as edges extend to null pushout and null pullback
squares and null squares are pullback squares exactly when pushout squares.** -/
theorem isStableCategory_of_squares [Quasicategory C] (h₀ : ∃ v, IsZeroVertex C v)
    (hfib : ∀ {x y : C _⦋0⦌} (f : Edge x y), ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hcofib : ∀ {x'' x : C _⦋0⦌} (g : Edge x'' x), ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hiff : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      (IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))) :
    IsStableCategory C where
  quasicategory := inferInstance
  exists_zero := h₀
  exists_fiber x y f := by
    obtain ⟨z, hf, hz, hpb⟩ := hfib f
    obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
      ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg (C.δ 1) hf).trans f.src_eq)
    obtain rfl : z.app _ (unitSquareVertex 1 1) = y :=
      ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) hf).trans f.tgt_eq)
    obtain rfl : (unitSquareEdge 1 0 1 1).map z = f := Edge.ext hf
    exact ⟨_, _, _, _, _, _, _, _, hz, hpb⟩
  exists_cofiber x'' x g := by
    obtain ⟨z, hg, hz, hpo⟩ := hcofib g
    obtain rfl : z.app _ (unitSquareVertex 0 0) = x'' :=
      ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (C.δ 1) hg).trans g.src_eq)
    obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
      ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) hg).trans g.tgt_eq)
    obtain rfl : (unitSquareEdge 0 0 1 0).map z = g := Edge.ext hg
    exact ⟨_, _, _, _, _, _, _, _, hz, hpo⟩
  pullback_iff_pushout x'' x y'' y f'' g g'' f h τ₁ τ₂ hy := by
    obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hv, hpo⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
    rw [← hpo, ← NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
      (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂]
    exact hiff z (hv.symm ▸ hy)

/-- A reversed edge is read at the exchanged corners of the reversed square. -/
theorem opSquare_app_upperEdge (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    (opSquare z).app _ (unitSquareEdge 0 0 1 0).edge =
      opObjEquiv.symm (z.app _ (unitSquareEdge 1 0 1 1).edge) := by
  refine congrArg (fun v => opObjEquiv.symm (z.app (op ⦋1⦌) v)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- An edge of the opposite, read in the category. -/
def unopEdge {a b : C.op _⦋0⦌} (g : Edge a b) : Edge (opObjEquiv b) (opObjEquiv a) :=
  Edge.mk (opObjEquiv g.edge)
    ((congrArg opObjEquiv (op_δ C 0 g.edge)).symm.trans (congrArg opObjEquiv g.tgt_eq))
    ((congrArg opObjEquiv (op_δ C 1 g.edge)).symm.trans (congrArg opObjEquiv g.src_eq))

/-- **The opposite of a stable ∞-category is stable.** -/
theorem isStableCategory_op (hC : IsStableCategory C) : IsStableCategory C.op := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨v, hv⟩ := hC.exists_zero
  have hsq : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op,
      ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, opSquare w = z := fun z =>
    ⟨opSquare z ≫ opFunctorCompOpFunctorIso.hom.app C, by
      ext d ⟨s, t⟩
      refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
  refine isStableCategory_of_squares ⟨_, (isZeroVertex_op_iff v).2 hv⟩ (fun {x y} f => ?_)
    (fun {x'' x} g => ?_) fun z hz => ?_
  · obtain ⟨y'', y', f'', g, f', h, τ₁, τ₂, hy, hpo⟩ := hC.exists_cofiber (unopEdge f)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, hiff⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    refine ⟨opSquare w, ?_, isZeroVertex_opSquare.2 (hw.symm ▸ hy),
      (isPushoutSquare_iff_opSquare w).1 (hiff.2 hpo)⟩
    refine Eq.trans ?_ (opObjEquiv.symm_apply_apply f.edge)
    have e : w.app _ (unitSquareEdge 0 0 1 0).edge = opObjEquiv f.edge := by
      change _ = (unopEdge f).edge
      rw [← τ₂.d₂, ← h₂]
      exact ((unitSquareTriangle 1 0).map w).d₂.symm
    rw [← e]
    refine congrArg (fun v => opObjEquiv.symm (w.app (op ⦋1⦌) v)) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber (unopEdge g)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    refine ⟨opSquare w, ?_, isZeroVertex_opSquare.2 (hw.symm ▸ hy),
      (isPullbackSquare_iff_opSquare w).1 ((NerveSquare.isPullbackSquare_congr
        (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2
          hpb)⟩
    rw [opSquare_app_upperEdge]
    refine (congrArg opObjEquiv.symm ?_).trans (opObjEquiv.symm_apply_apply g.edge)
    change _ = (unopEdge g).edge
    rw [← τ₂.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map w).d₀.symm
  · obtain ⟨w, rfl⟩ := hsq z
    rw [← isPushoutSquare_iff_opSquare, ← isPullbackSquare_iff_opSquare]
    exact (isPullbackSquare_iff_isPushoutSquare hC w (isZeroVertex_opSquare.1 hz)).symm

/-- The maps into the opposite as the opposite of the maps. -/
noncomputable def ihomOpIso (K C : SSet.{u}) :
    ((ihom K).obj C).op ≅ (ihom K.op).obj C.op :=
  asIso ((expComparison opFunctor.{u} K).natTrans.app C)

/-- Reversal commutes with evaluation. -/
theorem ihomOpIso_hom_evalAt (k : K _⦋0⦌) :
    (ihomOpIso K C).hom ≫ SSet.evalAt C.op (opObjEquiv.symm k) =
      opFunctor.map (SSet.evalAt C k) :=
  (opFunctor_map_lift_const_ev K C k).symm

/-- A vertex that is a zero vertex at every vertex is a zero vertex of the maps. -/
theorem isZeroVertex_of_evalAt [Quasicategory C] {v : ((ihom K).obj C) _⦋0⦌}
    (hv : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ v)) :
    IsZeroVertex ((ihom K).obj C) v := by
  refine ⟨?_, isHomTerminal_of_evalAt fun k => (hv k).2⟩
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory ((ihom K).obj C).op := SSet.JoyalHorn.quasicategory_op
  rw [isHomInitial_iff_isHomTerminal_op, ← isStronglyFinal_iff_isHomTerminal]
  let Φ := ihomOpIso K C
  have h : IsStronglyFinal (Φ.hom.app _ (opObjEquiv.symm v)) := by
    refine (isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_of_evalAt fun k => ?_)
    obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) (opObjEquiv.symm v)) (ihomOpIso_hom_evalAt (C := C) k)
    exact e.symm ▸ ((isHomInitial_iff_isHomTerminal_op _).1 (hv k).1)
  have := h.app_of_isIso (φ := Φ.inv)
  rwa [Iso.hom_inv_id_app_apply] at this

/-- A square reversed and read through an isomorphism. -/
theorem opSquare_comp {D : SSet.{u}} (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    opSquare z ≫ opFunctor.map F = opSquare (z ≫ F) := by
  simp [opSquare]

/-- Pushout squares are invariant under isomorphisms. -/
theorem isPushoutSquare_comp_iso_iff [Quasicategory C] {D : SSet.{u}} [Quasicategory D]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) [IsIso F] :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
        ((unitSquareTriangle 1 0).map (z ≫ F)) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  rw [isPushoutSquare_iff_squareSpan, isPushoutSquare_iff_squareSpan,
    ← isColimitCocone_comp_iso_iff F]
  simp only [Category.assoc]
  rfl

/-- **A square of maps that is null at every vertex is a pullback square exactly when it is one at
every vertex.** -/
theorem isPullbackSquare_iff_evalAt [Quasicategory ((ihom K).obj C)] (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C)
    (hz : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ (z.app _ (unitSquareVertex 0 1)))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      ∀ k : K _⦋0⦌, IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ SSet.evalAt C k))
        ((unitSquareTriangle 1 0).map (z ≫ SSet.evalAt C k)) := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory ((ihom K).obj C).op := SSet.JoyalHorn.quasicategory_op
  let Φ := ihomOpIso K C
  have he : ∀ k, (opSquare z ≫ Φ.hom) ≫ SSet.evalAt C.op (opObjEquiv.symm k) =
      opSquare (z ≫ SSet.evalAt C k) := fun k => by
    rw [Category.assoc, ihomOpIso_hom_evalAt, opSquare_comp]
  have : Quasicategory ((ihom K.op).obj C.op) := quasicategory_of_iso Φ
  rw [isPullbackSquare_iff_opSquare, ← isPushoutSquare_comp_iso_iff _ Φ.hom,
    isPushoutSquare_iff_evalAt (isStableCategory_op hC) _ fun k => ?_]
  · refine ⟨fun h k => ?_, fun h k => ?_⟩
    · rw [isPullbackSquare_iff_opSquare, ← he]
      exact h _
    · obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      rw [he]
      exact (isPullbackSquare_iff_opSquare _).1 (h k)
  · obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) (unitSquareVertex 0 1)) (he k)
    change IsZeroVertex C.op (((opSquare z ≫ Φ.hom) ≫ SSet.evalAt C.op _).app _ _)
    exact e.symm ▸ isZeroVertex_opSquare.2 (hz k)

/-- **The maps into a stable ∞-category form a stable ∞-category.** -/
theorem isStableCategory_ihom (K : SSet.{u}) (hC : IsStableCategory C) :
    IsStableCategory ((ihom K).obj C) := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc⟩ := hC.exists_zero
  let v := homVertexEquiv K C (const c)
  have hv : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ v) := fun k => by
    rwa [show (SSet.evalAt C k).app _ v = c from
      (evalAt_app_diagramVertex (const c) k).trans (SSet.const_app_vertex c k)]
  have hvz := isZeroVertex_of_evalAt hv
  have hnull : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C,
      IsZeroVertex ((ihom K).obj C) (z.app _ (unitSquareVertex 0 1)) →
        ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ (z.app _ (unitSquareVertex 0 1))) := by
    intro z hz k
    obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hz.2).nonempty_edge v
    obtain ⟨I⟩ := (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial hvz.1)
      (isStronglyInitial_of_isHomInitial hz.1) e).nonempty_invStruct
    have J := I.map (SSet.evalAt C k)
    exact ⟨((isStronglyInitial_of_isHomInitial (hv k).1).of_invStruct J).isHomInitial,
      (isStronglyFinal_iff_isHomTerminal _).1 (((isStronglyFinal_iff_isHomTerminal _).2
        (hv k).2).of_edge_from (isInvertibleEdge_of_invStruct J))⟩
  refine isStableCategory_of_squares ⟨v, hvz⟩ (fun {x y} f => ?_) (fun {x'' x} g => ?_)
    fun z hz => ?_
  · have : Quasicategory ((ihom K).obj C).op := SSet.JoyalHorn.quasicategory_op
    let Φ := ihomOpIso K C
    have : Quasicategory ((ihom K.op).obj C.op) := quasicategory_of_iso Φ
    let f' : Edge (Φ.hom.app _ (opObjEquiv.symm y)) (Φ.hom.app _ (opObjEquiv.symm x)) :=
      (InfinityCat.opEdge f).map Φ.hom
    obtain ⟨z, hf, hzv, hpo⟩ := exists_cofiber_ihom (isStableCategory_op hC) f'
      (Φ.hom.app _ (opObjEquiv.symm v)) fun k => by
        obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
        have e := congrArg (fun φ => φ.app (op ⦋0⦌) (opObjEquiv.symm v))
          (ihomOpIso_hom_evalAt (C := C) k)
        exact e.symm ▸ ((isZeroVertex_op_iff _).2 (hv k))
    let w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C :=
      opSquare (z ≫ Φ.inv) ≫ opFunctorCompOpFunctorIso.hom.app _
    have hw : opSquare w = z ≫ Φ.inv := by
      ext d ⟨s, t⟩
      refine congrArg ((z ≫ Φ.inv).app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
    refine ⟨w, ?_, ?_, ?_⟩
    · have e := opSquare_app_upperEdge w
      rw [hw, comp_app, ConcreteCategory.comp_apply, hf, Edge.map_edge,
        Iso.hom_inv_id_app_apply] at e
      exact opObjEquiv.symm.injective e.symm
    · refine isZeroVertex_of_evalAt fun k => ?_
      have e := opSquare_app_vertex w 0 1
      rw [hw, comp_app, ConcreteCategory.comp_apply, hzv, Iso.hom_inv_id_app_apply] at e
      rw [show w.app _ (unitSquareVertex 0 1) = v from (opObjEquiv.symm.injective e).symm]
      exact hv k
    · rw [isPullbackSquare_iff_opSquare, hw, ← isPushoutSquare_comp_iso_iff _ Φ.hom,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hpo
  · obtain ⟨z, hg, hzv, hpo⟩ := exists_cofiber_ihom hC g v hv
    exact ⟨z, hg, hzv.symm ▸ hvz, hpo⟩
  · rw [isPullbackSquare_iff_evalAt hC z (hnull z hz), isPushoutSquare_iff_evalAt hC z (hnull z hz)]
    exact forall_congr' fun k =>
      isPullbackSquare_iff_isPushoutSquare hC (z ≫ SSet.evalAt C k) (hnull z hz k)

end InfinityCat
