import Canon.Lemmas.InfinityCat.CoherentSlicePushout
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SlicePushout

/-!
# Strict pushouts in a coherent nerve

Let a square in a simplicial category with Kan mapping objects be a pushout on the simplices of
the mapping objects out of it, one of the two precompositions out of the span being a Kan
fibration.  Then some pushout square of the coherent nerve has the four objects as corners.
Indeed, the slices under the two objects of the span are left fibrations over the slice `K` under
the first object, so initial vertices of their fibre products give an edge of triples over `K`,
and this is a pushout square (Lurie, *Higher topos theory*, Theorem 4.2.4.1).

## Main results

* `CoherentNerve.exists_isPushoutSquare_of_strictPushout`.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat Limits HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z S : SSet.{u}} {z : Z ⟶ K}

/-- Initial vertices over the slices at the two ends of an edge give a pushout square below a left
fibration, whose corners are the ends of the edge and of the two vertices. -/
theorem exists_isPushoutSquare_corners [Quasicategory K] [Quasicategory S] {v : K ⟶ S}
    (hv : leftFibrations v) (hz : leftFibrations z) {m y : K _⦋0⦌} (σ : Edge m y)
    {c : (pullback z (altSlice.forget (SSet.const m : Δ[0] ⟶ K))) _⦋0⦌} (hc : IsStronglyInitial c)
    {c' : (pullback z (altSlice.forget (SSet.const y : Δ[0] ⟶ K))) _⦋0⦌}
    (hc' : IsStronglyInitial c') :
    ∃ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S,
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = v.app _ m ∧
        s.app _ (unitSquareVertex 1 0) = v.app _ y ∧
        s.app _ (unitSquareVertex 0 1) = (z ≫ v).app _ ((pullback.fst z _).app _ c) ∧
        s.app _ (unitSquareVertex 1 1) = (z ≫ v).app _ ((pullback.fst z _).app _ c') := by
  obtain ⟨t, ht, hta, htz⟩ := exists_triple_of_slice hc
  obtain ⟨t', ht', hta', htz'⟩ := exists_triple_of_slice hc'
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
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ h =
        lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow q z) := by
    intro i q k r hr
    rw [← arrowTriplesMap_arrow _ k z, toHomotopy_comp, ← Category.assoc, ← Category.assoc,
      lift_whiskerRight, lift_whiskerRight, const_comp, const_comp, hr]
  have hcorner : ∀ (i j : Fin 2) {q : (Δ[0] : SSet.{u}) ⟶ K}
      (k : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ σ' = q)
      (r : (arrowTriples q z) _⦋0⦌),
      e.app _ (stdSimplex.obj₀Equiv.symm i) = (arrowTriplesMap _ k z).app _ r →
      h.app _ (unitSquareVertex i j) = (lift (SSet.const r) (𝟙 Δ[1]) ≫
        toHomotopy (tripleArrow q z)).app _ (stdSimplex.obj₀Equiv.symm j) := by
    intro i j q k r hr
    rw [← hat i k r hr]
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm i) (stdSimplex.obj₀Equiv.symm j)).symm
  have hedge : ∀ {q : K _⦋0⦌} (r : (arrowTriples (SSet.const q : Δ[0] ⟶ K) z) _⦋0⦌)
      (w : (pullback z (altSlice.forget (SSet.const q : Δ[0] ⟶ K))) _⦋0⦌)
      (_ : SSet.yonedaEquiv (lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z)) =
        (DerivedGeometry.slicePointEdge
          ((pullback.snd z (altSlice.forget (SSet.const q : Δ[0] ⟶ K))).app _ w)).edge),
      (lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z)).app _
          (stdSimplex.obj₀Equiv.symm 0) = q ∧
        (lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z)).app _
          (stdSimplex.obj₀Equiv.symm 1) = z.app _ ((pullback.fst z _).app _ w) := by
    intro q r w hr
    let φ := lift (SSet.const r) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow (SSet.const q) z)
    let E := DerivedGeometry.slicePointEdge
      ((pullback.snd z (altSlice.forget (SSet.const q : Δ[0] ⟶ K))).app _ w)
    have hφ : φ = SSet.yonedaEquiv.symm E.edge := (Equiv.eq_symm_apply _).2 hr
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ K => ψ.app _ _) hφ).trans
        ((SSet.yonedaEquiv_symm_app_vertex_zero E.edge).trans E.src_eq)
    · refine (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ K => ψ.app _ _) hφ).trans
        ((SSet.yonedaEquiv_symm_app_vertex_one E.edge).trans (E.tgt_eq.trans ?_))
      exact (congrArg (fun ψ : pullback z (altSlice.forget (SSet.const q : Δ[0] ⟶ K)) ⟶ K =>
        ψ.app _ w) pullback.condition).symm
  refine ⟨h ≫ v, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h]
    exact isPushoutSquare_toHomotopy_of_initial_triples hv hz hy hx₀ ht' e he₀ he₁ hept
  · exact congrArg (v.app _) ((hcorner 0 0 hm t he₀).trans (hedge t c hta).1)
  · exact congrArg (v.app _) ((hcorner 1 0 hy t' he₁).trans (hedge t' c' hta').1)
  · exact congrArg (v.app _) ((hcorner 0 1 hm t he₀).trans (hedge t c hta).2)
  · exact congrArg (v.app _) ((hcorner 1 1 hy t' he₁).trans (hedge t' c' hta').2)

end InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- **A strict pushout with a fibration gives a pushout square of the coherent nerve.** -/
theorem exists_isPushoutSquare_of_strictPushout [∀ X Y : C, SSet.KanComplex (sHom X Y)]
    {r a b m : C} {fa : r ⟶ a} {fb : r ⟶ b} [∀ y : C, Fibration (sPrecomp fa y)]
    [∀ y : C, Fibration (sPrecomp fb y)] (ia : a ⟶ m) (ib : b ⟶ m) (hw : fa ≫ ia = fb ≫ ib)
    (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (wa : (sHom a y).obj d) (wb : (sHom b y).obj d),
      sComp (constSimplex fa d) wa = sComp (constSimplex fb d) wb →
        ∃! x : (sHom m y).obj d,
          sComp (constSimplex ia d) x = wa ∧ sComp (constSimplex ib d) x = wb) :
    ∃ s : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ SimplicialNerve C,
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = vertexOf r ∧
        s.app _ (unitSquareVertex 1 0) = vertexOf b ∧
        s.app _ (unitSquareVertex 0 1) = vertexOf a ∧
        s.app _ (unitSquareVertex 1 1) = vertexOf m := by
  let K := underSlice r
  let v := altSlice.forget (SSet.const (vertexOf r) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  have hv : leftFibrations v := altSlice.leftFibrations_forget _
  have : SSet.InnerFibration v := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  obtain ⟨w, hwi, hwa, -⟩ := exists_isStronglyInitial_pullback_restrictSlice ia ib hw hp
  let o : K _⦋0⦌ := altSlice.coconeVertexOf (p := (SSet.const (vertexOf r) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) (SSet.const (vertexOf r)) (vertexOf r)
      (SSet.comp_const _ _) (SSet.comp_const _ _)
  let xa : K _⦋0⦌ := altSlice.edgeVertex (vertexOf r) (morphismEdge fa)
  let xb : K _⦋0⦌ := altSlice.edgeVertex (vertexOf r) (morphismEdge fb)
  have ho : IsStronglyInitial o := HomInitial.isStronglyInitial_identity _
  obtain ⟨ε, hε₀, hε₁⟩ := exists_edge_of_isStronglyInitial ho (SSet.const xb)
  have hends : ∀ (i : Fin 2) (x : K _⦋0⦌),
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ ε = SSet.const x →
        ε.app _ (stdSimplex.obj₀Equiv.symm i) = x := fun i x h => by
    have h' := congrArg (fun φ : Δ[0] ⟶ K => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h
    simp only [SSet.const_comp, SSet.const_app_vertex] at h'
    exact h'
  let σ : Edge o xb := (edgeOfHom ε).ofEq (hends 0 o hε₀) (hends 1 xb hε₁)
  have hA := leftFibrations_restrictSlice fa
  have hB := leftFibrations_restrictSlice fb
  let z := altSlice.forget (SSet.const xa : (Δ[0] : SSet.{max u v}) ⟶ K)
  have hz : leftFibrations z := altSlice.leftFibrations_forget _
  have hid : leftFibrations (𝟙 K) := (leftHornInclusions.{max u v}.rlp).id_mem K
  have hxa := HomInitial.isStronglyInitial_identity xa
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : (pullback z (𝟙 K)) _⦋0⦌, IsStronglyInitial w₀ ∧
      (pullback.fst z (𝟙 K)).app _ w₀ = altSlice.coconeVertexOf (p := (SSet.const xa :
        (Δ[0] : SSet.{max u v}) ⟶ K)) (SSet.const xa) xa
          (SSet.comp_const _ _) (SSet.comp_const _ _) := by
    refine ⟨(inv (pullback.fst z (𝟙 K))).app _ _, (isStronglyInitial_app_iff_of_isIso _ _).2 hxa,
      ?_⟩
    exact congrArg (fun φ : altSlice (SSet.const xa : (Δ[0] : SSet.{max u v}) ⟶ K) ⟶ _ =>
      φ.app _ _) (IsIso.inv_hom_id (pullback.fst z (𝟙 K)))
  obtain ⟨c, hc, hc_eq⟩ := hz.exists_isStronglyInitial_pullback hid hz
    (altSlice.leftFibrations_forget (SSet.const o : (Δ[0] : SSet.{max u v}) ⟶ K))
    hxa ho hxa (HomInitial.isStronglyInitial_identity o) rfl rfl hw₀.1
  obtain ⟨c', hc', hc'_eq⟩ := hA.exists_isStronglyInitial_pullback hB hz
    (altSlice.leftFibrations_forget (SSet.const xb : (Δ[0] : SSet.{max u v}) ⟶ K))
    (HomInitial.isStronglyInitial_identity (vertexOf a))
    (HomInitial.isStronglyInitial_identity (vertexOf b))
    hxa (HomInitial.isStronglyInitial_identity xb) (restrictSlice_identity fa).symm
    (restrictSlice_identity fb).symm hwi
  obtain ⟨s, hs, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPushoutSquare_corners hv hz σ hc hc'
  refine ⟨s, hs, h₀₀.trans rfl, h₁₀.trans rfl, h₀₁.trans ?_, h₁₁.trans ?_⟩
  · refine (congrArg (v.app _) hc_eq).trans ?_
    exact (congrArg (fun x => v.app _ (z.app _ x)) hw₀.2).trans rfl
  · refine (congrArg (v.app _) hc'_eq).trans ?_
    refine (congrArg (fun φ : underSlice a ⟶ SimplicialNerve C =>
      φ.app _ ((pullback.fst (restrictSlice fa) (restrictSlice fb)).app _ w)) (restrictSlice_forget fa)).trans ?_
    exact (congrArg (fun x => (altSlice.forget _).app _ x) hwa).trans rfl

end CoherentNerve

end
