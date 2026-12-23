import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Sums

/-!
# Central elements move along surfaces

The value of a bordism does not see at which of the edges of one surface a central element of the
algebra of the surface acts.

## Main results

* `FurtherTheory.EulerRT.value_mulEdge`: this, for an edge of each end.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices
  DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier) [IsEmpty (PointVertex W.complex)]
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
  (D : Decoration W.complex W.inMap W.outMap μ ν)

include hW in
theorem stateSumMap_mulEdge {s : SurfaceCell M.complex} {s' : SurfaceCell N.complex}
    {t t' : SurfaceCell W.complex} (hs : s.cell.image W.inMap ⊆ t.cell)
    (hs' : s'.cell.image W.outMap ⊆ t'.cell) (h : SurfaceJoined W.complex ∅ t t')
    (g : ObjectColouring M.complex → k) :
    D.stateSumMap (mulEdge s (z s.label) g) = mulEdge s' (z s'.label) (D.stateSumMap g) := by
  classical
  have hfin : ∀ K : StratifiedComplex (trivialRTLabel k) 1,
      Finite (SurfaceCell K) ∧ Finite (∀ p : LineCell K, Fin p.label.rank) :=
    fun K => ⟨inferInstance, inferInstance⟩
  have := (hfin M.complex).1
  have := Fintype.ofFinite (SurfaceCell M.complex)
  have := (hfin M.complex).2
  have := Fintype.ofFinite (∀ p : LineCell M.complex, Fin p.label.rank)
  have hmap : ∀ g y, D.stateSumMap g y = ∑ x₂, ∑ x₁ : ∀ s : SurfaceCell M.complex, Fin s.label.rank,
      D.1.stateSum W.inMap W.outMap (x₁, x₂) y * g (x₁, x₂) := fun g y => by
    refine (finsum_eq_sum_of_fintype _).trans ?_
    rw [Fintype.sum_prod_type_right]
  funext y
  rw [hmap]
  have h₁ : ∀ x₂, _ := fun x₂ => sum_mul_mulFactor (A := fun s : SurfaceCell M.complex =>
    s.label.toSurfaceAlgebra) s (z s.label) (fun x₁ => D.1.stateSum W.inMap W.outMap (x₁, x₂) y)
      fun x₁ => g (x₁, x₂)
  have h₂ : ∀ x₁ x₂, _ := fun x₁ x₂ =>
    sum_coord_mul_stateSum hW (x₁, x₂) y z D.1 D.anchor_mem hs hs' h
  refine (sum_congr rfl fun x₂ _ => (h₁ x₂).trans (sum_congr rfl fun x₁ _ =>
    congrArg (· * g (x₁, x₂)) (h₂ x₁ x₂))).trans (Eq.trans ?_ (mulEdge_apply s' _ _ y).symm)
  simp only [hmap, mul_sum, sum_mul]
  refine Eq.trans (sum_congr rfl fun x₂ _ => ?_) sum_comm
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun x₁ _ => mul_assoc _ _ _

/-- **Transport.**  The value of a bordism does not see whether a central element acts on an
incoming or on an outgoing edge of a surface. -/
theorem value_mulEdge {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) {s : SurfaceCell X.complex}
    {s' : SurfaceCell Y.complex} {t t' : SurfaceCell W.complex}
    (hs : s.cell.image W.inMap ⊆ t.cell) (hs' : s'.cell.image W.outMap ⊆ t'.cell)
    (h : SurfaceJoined W.complex ∅ t t') (z : ∀ σ : SurfaceLabel k, Subalgebra.center k σ.carrier)
    (g : EndColouring X.complex → k) :
    value d (mulEdge s (z s.label) g) = mulEdge s' (z s'.label) (value d g) := by
  let hf := fixesStrata_higherLabel (k := k)
  let D := decoration ((TrivialRT.toPointed k).bordism W).isDecorated (framing hf d)
  obtain ⟨g, rfl⟩ : ∃ g', g' ∘ endColouring hf X.complex = g :=
    ⟨g ∘ (endColouring hf X.complex).symm, funext fun a =>
      congrArg g ((endColouring hf X.complex).symm_apply_apply a)⟩
  refine (congrArg (value d) (mulEdge_comp_endColouring hf s _ g)).trans ((value_comp d D _).trans
    (Eq.trans ?_ (congrArg (mulEdge s' _) (value_comp d D g)).symm))
  refine Eq.trans ?_ (mulEdge_comp_endColouring hf s' _ _).symm
  exact congrArg (· ∘ endColouring hf Y.complex) (stateSumMap_mulEdge
    ((TrivialRT.toPointed k).bordism W).isDecorated z D (s := surfaceCell hf _ s)
      (s' := surfaceCell hf _ s') (t := surfaceCell hf _ t) (t' := surfaceCell hf _ t') hs hs'
        ((surfaceJoined_surfaceCell hf).2 h) g)

end FurtherTheory.EulerRT
