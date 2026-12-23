/-
The complexes of the half slide and the collapse of their columns.
-/
import Canon.Lemmas.FoamCategories.Invariance.NatComplexes
import Canon.Lemmas.FoamCategories.Invariance.SlideTerms

/-!
# The complexes of the half slide

For each of the four terms of a column the products of divided powers in the degrees `q ≥ 0`,
with the cups as differentials, form a complex (`FoamCat.SlideCase.complex`).  The crossing is a
map from the complex of `E_j E_i E_i^(l+q) F_i^(r+q)` to that of `E_i E_j E_i^(l+q) F_i^(r+q)`
(`FoamCat.SlideCase.crossMap`) whose columns collapse onto the thick crossing from
`E_j E_i^(l+q+1) F_i^(r+q)` to `E_i^(l+q+1) E_j F_i^(r+q)`
(`FoamCat.SlideCase.columnData`).

## Main definitions

* `FoamCat.SlideCase.complex`, `FoamCat.SlideCase.crossMap`, `FoamCat.SlideCase.columnData`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KLRAlgebra MulOpposite

noncomputable section

namespace FoamCat.SlideCase

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (S : SlideCase h Q C)

/-- The empty sum of 1-morphisms between the two weights of a half slide. -/
def zeroObj : S.Hom (c := c) (α := α) hα hQ0 hQ :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (Idempotents.toKaroubi _).obj { ι := PEmpty.{1}, X := fun x => x.elim }

/-- The empty sum is a zero object. -/
theorem isZero_zeroObj : Limits.IsZero (S.zeroObj (c := c) (α := α) hα hQ0 hQ) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine (Limits.IsZero.iff_id_eq_zero _).2 (Idempotents.Karoubi.hom_ext _ _ ?_)
  funext x
  exact x.elim

/-- The differential out of a term. -/
def diffHom (t : SlideTerm) (q : ℕ) :
    S.obj (c := c) (α := α) hα hQ0 hQ t q ⟶ S.obj hα hQ0 hQ t (q + 1) :=
  (S.exists_diffHom hα hQ0 hQ hQs t q).choose

/-- The operator of a differential. -/
theorem op_diffHom (t : SlideTerm) (q : ℕ) :
    divOp (S.diffHom hα hQ0 hQ hQs t q) =
      (S.data α c hQ0 hQs).diff t (S.l + q) (S.r + q) :=
  (S.exists_diffHom hα hQ0 hQ hQs t q).choose_spec

/-- The maps of the column in degree `q`. -/
def homs (q : ℕ) : S.ColumnHoms (c := c) (α := α) hα hQ0 hQ hQs q :=
  (S.nonempty_columnHoms hα hQ0 hQ hQs q).some

/-- Two differentials compose to zero. -/
theorem diffHom_comp (t : SlideTerm) (q : ℕ) :
    S.diffHom (c := c) (α := α) hα hQ0 hQ hQs t q ≫ S.diffHom hα hQ0 hQ hQs t (q + 1) = 0 := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ divOp_zero.symm))
  rw [S.op_diffHom, S.op_diffHom]
  exact (S.data α c hQ0 hQs).diff_mul_diff rfl rfl (h := h) (c := c) t (S.l + q) (S.r + q)

/-- The complex of one of the four terms. -/
def complex (t : SlideTerm) : CochainComplex (S.Hom (c := c) (α := α) hα hQ0 hQ) ℤ :=
  natComplex (S.zeroObj hα hQ0 hQ) (S.diffHom hα hQ0 hQ hQs t) (S.diffHom_comp hα hQ0 hQ hQs t)

/-- The crossing commutes with the differentials. -/
theorem cross_diffHom (q : ℕ) :
    (S.homs hα hQ0 hQ hQs q).cross ≫ S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .srcB q =
      S.diffHom hα hQ0 hQ hQs .srcA q ≫ (S.homs hα hQ0 hQ hQs (q + 1)).cross := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_cross, (S.homs hα hQ0 hQ hQs (q + 1)).op_cross, S.op_diffHom,
    S.op_diffHom]
  exact (S.data α c hQ0 hQs).cross_comm (S.l + q) (S.r + q)

/-- The crossing, as a map of complexes. -/
def crossMap : S.complex (c := c) (α := α) hα hQ0 hQ hQs .srcA ⟶ S.complex hα hQ0 hQ hQs .srcB :=
  natMap (S.isZero_zeroObj hα hQ0 hQ) _ _ (fun q => (S.homs hα hQ0 hQ hQs q).cross)
    (S.cross_diffHom hα hQ0 hQ hQs)

/-- The projection of the source commutes with the differentials. -/
theorem projA_diffHom (q : ℕ) :
    (S.homs hα hQ0 hQ hQs q).projA ≫ S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowL q =
      S.diffHom hα hQ0 hQ hQs .srcA q ≫ (S.homs hα hQ0 hQ hQs (q + 1)).projA := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_projA, (S.homs hα hQ0 hQ hQs (q + 1)).op_projA, S.op_diffHom,
    S.op_diffHom]
  exact (S.data α c hQ0 hQs).projA_comm (S.l + q) (S.r + q)

/-- The projection of the target commutes with the differentials. -/
theorem projB_diffHom (q : ℕ) :
    (S.homs hα hQ0 hQ hQs q).projB ≫ S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowW q =
      S.diffHom hα hQ0 hQ hQs .srcB q ≫ (S.homs hα hQ0 hQ hQs (q + 1)).projB := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_projB, (S.homs hα hQ0 hQ hQs (q + 1)).op_projB, S.op_diffHom,
    S.op_diffHom]
  exact (S.data α c hQ0 hQs).projB_comm (S.l + q) (S.r + q)

/-- The crossing followed by the projection is the projection followed by the thick crossing. -/
theorem cross_projB (q : ℕ) :
    (S.homs (c := c) (α := α) hα hQ0 hQ hQs q).cross ≫ (S.homs hα hQ0 hQ hQs q).projB =
      (S.homs hα hQ0 hQ hQs q).projA ≫ (S.homs hα hQ0 hQ hQs q).low := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (divOp_comp _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_cross, (S.homs hα hQ0 hQ hQs q).op_projA,
    (S.homs hα hQ0 hQ hQs q).op_projB, (S.homs hα hQ0 hQ hQs q).op_low]
  exact (S.data α c hQ0 hQs).cross_projB (S.l + q) (S.r + q)

/-- The inclusion splits the projection of the source. -/
theorem inclA_projA (q : ℕ) :
    (S.homs (c := c) (α := α) hα hQ0 hQ hQs q).inclA ≫ (S.homs hα hQ0 hQ hQs q).projA = 𝟙 _ := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (S.op_id hα hQ0 hQ hQs _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_inclA, (S.homs hα hQ0 hQ hQs q).op_projA]
  exact (S.data α c hQ0 hQs).inclA_projA (S.l + q) (S.r + q)

/-- The inclusion splits the projection of the target. -/
theorem inclB_projB (q : ℕ) :
    (S.homs (c := c) (α := α) hα hQ0 hQ hQs q).inclB ≫ (S.homs hα hQ0 hQ hQs q).projB = 𝟙 _ := by
  refine divOp_injective ((divOp_comp _ _).trans (Eq.trans ?_ (S.op_id hα hQ0 hQ hQs _ _).symm))
  rw [(S.homs hα hQ0 hQ hQs q).op_inclB, (S.homs hα hQ0 hQ hQs q).op_projB]
  exact (S.data α c hQ0 hQs).inclB_projB (S.l + q) (S.r + q)

/-- The thick crossing commutes with the differentials. -/
theorem low_diffHom (q : ℕ) :
    (S.homs hα hQ0 hQ hQs q).low ≫ S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowW q =
      S.diffHom hα hQ0 hQ hQs .lowL q ≫ (S.homs hα hQ0 hQ hQs (q + 1)).low := by
  have e : ∀ {q' : ℕ} (f g : S.obj (c := c) (α := α) hα hQ0 hQ .lowL q ⟶
      S.obj hα hQ0 hQ .lowW q'),
      (S.homs hα hQ0 hQ hQs q).projA ≫ f = (S.homs hα hQ0 hQ hQs q).projA ≫ g → f = g :=
    fun f g h => by
      have := (S.homs hα hQ0 hQ hQs q).inclA ≫= h
      rwa [← Category.assoc, ← Category.assoc, S.inclA_projA, Category.id_comp,
        Category.id_comp] at this
  refine e _ _ ?_
  rw [← Category.assoc, ← S.cross_projB, Category.assoc, S.projB_diffHom, ← Category.assoc,
    S.cross_diffHom, Category.assoc, S.cross_projB, ← Category.assoc, ← S.projA_diffHom,
    Category.assoc]

/-- **The columns collapse** onto the thick crossing. -/
def columnData :
    ColumnData (S.crossMap (c := c) (α := α) hα hQ0 hQ hQs) (S.complex hα hQ0 hQ hQs .lowL)
      (S.complex hα hQ0 hQ hQs .lowW) :=
  natColumnData (S.isZero_zeroObj hα hQ0 hQ) _ _
    (fun q => (S.homs hα hQ0 hQ hQs q).projA) (fun q => (S.homs hα hQ0 hQ hQs q).projB)
    (fun q => (S.homs hα hQ0 hQ hQs q).low) (fun q => (S.homs hα hQ0 hQ hQs q).inclA)
    (fun q => (S.homs hα hQ0 hQ hQs q).inclB) (fun q => (S.homs hα hQ0 hQ hQs q).back)
    (S.projA_diffHom hα hQ0 hQ hQs) (S.projB_diffHom hα hQ0 hQ hQs)
    (S.low_diffHom hα hQ0 hQ hQs) (S.cross_projB hα hQ0 hQ hQs)
    (fun q => divOp_injective ((divOp_comp _ _).trans (Eq.trans (by
      rw [(S.homs hα hQ0 hQ hQs q).op_inclA, (S.homs hα hQ0 hQ hQs q).op_cross,
        (S.homs hα hQ0 hQ hQs q).op_low, (S.homs hα hQ0 hQ hQs q).op_inclB]
      exact (S.data α c hQ0 hQs).inclA_cross (S.l + q) (S.r + q)) (divOp_comp _ _).symm)))
    (S.inclA_projA hα hQ0 hQ hQs) (S.inclB_projB hα hQ0 hQ hQs)
    (fun q => divOp_injective ((divOp_comp _ _).trans (Eq.trans (by
      rw [(S.homs hα hQ0 hQ hQs q).op_back, (S.homs hα hQ0 hQ hQs q).op_projA]
      exact (S.data α c hQ0 hQs).back_projA (S.l + q) (S.r + q)) divOp_zero.symm)))
    (fun q => divOp_injective ((divOp_add _ _).trans (Eq.trans (by
      rw [divOp_comp, divOp_comp, (S.homs hα hQ0 hQ hQs q).op_projA,
        (S.homs hα hQ0 hQ hQs q).op_inclA, (S.homs hα hQ0 hQ hQs q).op_cross,
        (S.homs hα hQ0 hQ hQs q).op_back]
      exact (S.data α c hQ0 hQs).totalA (S.l + q) (S.r + q)) (S.op_id hα hQ0 hQ hQs _ _).symm)))
    (fun q => divOp_injective ((divOp_add _ _).trans (Eq.trans (by
      rw [divOp_comp, divOp_comp, (S.homs hα hQ0 hQ hQs q).op_projB,
        (S.homs hα hQ0 hQ hQs q).op_inclB, (S.homs hα hQ0 hQ hQs q).op_back,
        (S.homs hα hQ0 hQ hQs q).op_cross]
      exact (S.data α c hQ0 hQs).totalB (S.l + q) (S.r + q)) (S.op_id hα hQ0 hQ hQs _ _).symm)))

end FoamCat.SlideCase

end
