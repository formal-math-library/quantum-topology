import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout

/-!
# Pushout squares from initial vertices over two slices

Let `z : Z ⟶ K` and `v : K ⟶ S` be left fibrations.  If the fibre product of `z` with the slice
under `m` has a strongly initial vertex with arrow `σ : m ⟶ y`, and that with the slice under `y`
one with arrow `α`, then the images in `S` of `σ`, `σ` and `α` are three sides of a pushout
square, whose corner is the image of the end of `α`.

## Main results

* `InfinityCat.exists_isPushoutSquare_of_initial_slices`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K S Z : SSet.{u}} {z : Z ⟶ K} {v : K ⟶ S}

/-- A vertex of the fibre product with a slice as a triple with the same arrow and end. -/
theorem exists_triple_of_slice {m : K _⦋0⦌}
    {c : (pullback z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ t : (arrowTriples (SSet.const m : Δ[0] ⟶ K) z) _⦋0⦌, IsStronglyInitial t ∧
      SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z)) =
        (DerivedGeometry.slicePointEdge
          ((pullback.snd z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ c)).edge ∧
      (tripleEnd (SSet.const m : Δ[0] ⟶ K) z).app _ t =
        (pullback.fst z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ c := by
  let e := (DerivedGeometry.isPullback_fibreProduct z
    (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).isoPullback
  let x := e.inv.app _ c
  have hx : x.1.2 = (pullback.snd z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ c :=
    congrArg (fun φ : pullback z (altSlice.forget (SSet.const m : Δ[0] ⟶ K)) ⟶
      altSlice (SSet.const m : Δ[0] ⟶ K) => φ.app _ c) (IsPullback.isoPullback_inv_snd
        (DerivedGeometry.isPullback_fibreProduct z
          (altSlice.forget (SSet.const m : Δ[0] ⟶ K))))
  let t := DerivedGeometry.pointFibreProduct.pairsIso z m
  refine ⟨t.hom.app _ x, (isStronglyInitial_app_iff_of_isIso t.hom x).2
    ((isStronglyInitial_app_iff_of_isIso e.inv c).2 hc), ?_, ?_⟩
  rotate_left
  · refine Eq.trans ?_ (congrArg (fun φ : pullback z (altSlice.forget (SSet.const m : Δ[0] ⟶ K)) ⟶
      Z => φ.app _ c) (IsPullback.isoPullback_inv_fst (DerivedGeometry.isPullback_fibreProduct z
        (altSlice.forget (SSet.const m : Δ[0] ⟶ K)))))
    have h : SSet.yonedaEquiv.symm (t.hom.app _ x) ≫ tripleEnd (SSet.const m : Δ[0] ⟶ K) z =
        SSet.yonedaEquiv.symm x.1.1 :=
      (congrArg (· ≫ tripleEnd (SSet.const m : Δ[0] ⟶ K) z)
        (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans (pullback.lift_snd _ _ _)
    rw [SSet.yonedaEquiv_symm_comp] at h
    exact SSet.yonedaEquiv.symm.injective h
  rw [← hx]
  have harr : SSet.yonedaEquiv.symm (t.hom.app _ x) ≫
      tripleArrow (SSet.const m : Δ[0] ⟶ K) z =
        DerivedGeometry.pointFibreProduct.sliceArrows m x.1.2 :=
    (congrArg (· ≫ tripleArrow (SSet.const m : Δ[0] ⟶ K) z)
      (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))
  refine congrArg SSet.yonedaEquiv ?_
  rw [SSet.yonedaEquiv_symm_zero] at harr
  have hc₀ : lift (SSet.const (t.hom.app _ x)) (𝟙 Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        SSet.const (X := (Δ[0] : SSet.{u})) (t.hom.app _ x) ▷ Δ[1] := by
    rw [lift_whiskerRight, SSet.comp_const]
  rw [hc₀, Category.assoc, ← toHomotopy_comp, harr, toHomotopy_toArrows, ← Category.assoc,
    lift_whiskerRight, comp_lift]
  refine congrArg (fun a => lift a (𝟙 Δ[1]) ≫ x.1.2.1.1)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An initial triple at the start of an edge is initial among the triples over it. -/
theorem isStronglyInitial_arrowTriplesMap_start [Quasicategory K] (hz : leftFibrations z)
    {σ : (Δ[1] : SSet.{u}) ⟶ K} {q : (Δ[0] : SSet.{u}) ⟶ K}
    (hq : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ = q)
    {t : (arrowTriples q z) _⦋0⦌} (ht : IsStronglyInitial t) :
    IsStronglyInitial ((arrowTriplesMap _ hq z).app _ t) := by
  subst hq
  have h := LocalComma.isStronglyInitial_edgeStart z σ hz _ ht.leftAnodyne
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h

/-- **Initial vertices over the slices at the two ends of their arrow give a pushout square.** -/
theorem exists_isPushoutSquare_of_initial_slices [Quasicategory K] [Quasicategory S]
    (hv : leftFibrations v) (hz : leftFibrations z) {m y : K _⦋0⦌}
    {c : (pullback z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))) _⦋0⦌}
    (hc : IsStronglyInitial c) (σ : Edge m y)
    (hσ : (DerivedGeometry.slicePointEdge
      ((pullback.snd z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))).app _ c)).edge = σ.edge)
    {c' : (pullback z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))) _⦋0⦌}
    (hc' : IsStronglyInitial c') :
    ∃ s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ S,
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareEdge 0 0 1 0).edge = v.app _ σ.edge ∧
        s.app _ (unitSquareEdge 0 0 0 1).edge = v.app _ σ.edge ∧
        s.app _ (unitSquareEdge 1 0 1 1).edge = v.app _ (DerivedGeometry.slicePointEdge
          ((pullback.snd z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))).app _ c')).edge := by
  obtain ⟨t, ht, hta, -⟩ := exists_triple_of_slice hc
  obtain ⟨t', ht', hta', -⟩ := exists_triple_of_slice hc'
  let σ' := SSet.yonedaEquiv.symm σ.edge
  have hm : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ σ' = SSet.const m := by
    rw [const_comp]
    exact congrArg SSet.const
      ((SSet.yonedaEquiv_symm_app_vertex_zero σ.edge).trans σ.src_eq)
  have hy : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ σ' = SSet.const y := by
    rw [const_comp]
    exact congrArg SSet.const
      ((SSet.yonedaEquiv_symm_app_vertex_one σ.edge).trans σ.tgt_eq)
  obtain ⟨e, he₀, he₁, hept⟩ := exists_edge_over_interval hz hm hy ht t'
  have hx₀ := isStronglyInitial_arrowTriplesMap_start hz hm ht
  let h := e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ' z)
  have hat : ∀ (i : Fin 2) {q : (Δ[0] : SSet.{u}) ⟶ K}
      (k : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ σ' = q)
      (r : (arrowTriples q z) _⦋0⦌),
      e.app _ (stdSimplex.obj₀Equiv.symm i) = (arrowTriplesMap _ k z).app _ r →
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ h) =
        SSet.yonedaEquiv (lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow q z)) := by
    intro i q k r hr
    refine congrArg SSet.yonedaEquiv ?_
    rw [← arrowTriplesMap_arrow _ k z, toHomotopy_comp, ← Category.assoc, ← Category.assoc,
      lift_whiskerRight, lift_whiskerRight, const_comp, const_comp, hr]
  refine ⟨h ≫ v, ?_, ?_, ?_, ?_⟩
  · simp only [h]
    exact isPushoutSquare_toHomotopy_of_initial_triples hv hz hy hx₀ ht' e he₀ he₁ hept
  · have hs : ι₀ ≫ h = σ' := by
      rw [ι₀_comp_assoc, ← comp_source, ← triplePoint_comp, ← Category.assoc, hept,
        Category.id_comp]
    refine congrArg (v.app _) (Eq.trans ?_ ((congrArg SSet.yonedaEquiv hs).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv σ.edge)))
    refine congrArg (h.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  · refine congrArg (v.app _) ((Eq.trans ?_ ((hat 0 hm t he₀).trans hta)).trans hσ)
    refine congrArg (h.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  · refine congrArg (v.app _) (Eq.trans ?_ ((hat 1 hy t' he₁).trans hta'))
    refine congrArg (h.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl

end InfinityCat
