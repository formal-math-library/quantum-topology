import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.Bordism.Higher.StrProductInterval
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.Family

/-!
# The product of a framed family with a line, raised over a height

The vertical tangent spaces of the product `FurtherNotions.HalfInterval.product` of a family of
`n`-dimensional bordisms are those of the family plus a line.  So a framing of the family followed
by the direction of the line is a framing of the product.

## Main definitions

* `FurtherNotions.HalfInterval.framedProduct`: the framed product.

## Main results

* `FurtherNotions.HalfInterval.mem_graphInf_framedProduct`: its graph.
-/

open Bundle

namespace FurtherNotions.HalfInterval

open HigherBord

noncomputable section

variable {r n l : ℕ} {K : Fin n → ℕ} {K' : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
  {I' : ∀ i, IntSimplex (K' i) l} {γ : ExtSimplex l → ℝ}

/-- The vertical tangent space of the product is that of the family times the line. -/
def verticalEquiv (σ : PBordSimplex r n n K l) (hγ : ExtSimplex.IsSmooth γ)
    (x : productSet k I' γ σ.M) :
    verticalSpace (productSet k I' γ σ.M) x ≃ₗ[ℝ] verticalSpace σ.M (dropPoint k x.1) × ℝ where
  toFun v := (⟨(fun i => v.1.1 i.succ, k.removeNth v.1.2),
    ((mem_verticalSpace_productSet σ hγ x.2 v.1).1 v.2).2⟩, v.1.2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(Fin.cons w.2 w.1.1.1, k.insertNth w.2 w.1.1.2),
    (mem_verticalSpace_productSet σ hγ x.2 _).2 ⟨by simp, by simp⟩⟩
  left_inv v := by
    have h := ((mem_verticalSpace_productSet σ hγ x.2 v.1).1 v.2).1
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (Fin.insertNth_self_removeNth _ _))
    cases i using Fin.cases with
    | zero => exact h.symm
    | succ i => rfl
  right_inv w := Prod.ext (Subtype.ext (Prod.ext (by simp) (by simp))) (by simp)

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K l)

/-- The point of the vertical tangent bundle of a family under one of the product. -/
def dropVertical (hγ : ExtSimplex.IsSmooth γ) (q : verticalBundle (productSet k I' γ σ.M)) :
    verticalBundle σ.M :=
  ⟨(dropPoint k q.1.1, (fun i => q.1.2.1 i.succ, k.removeNth q.1.2.2)), q.2.1.2.2,
    ((mem_verticalSpace_productSet σ.toPBordSimplex hγ q.2.1 q.1.2).1 q.2.2).2⟩

/-- The projection of the vertical tangent bundle of the product to that of the family is
continuous. -/
theorem continuous_dropVertical (hγ : ExtSimplex.IsSmooth γ) :
    Continuous (dropVertical (k := k) (I' := I') σ hγ) := by
  have hv : Continuous fun v : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      ((fun i => v.1 i.succ, k.removeNth v.2) : (Fin r → ℝ) × (Fin n → ℝ)) :=
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply (k.succAbove i)).comp continuous_snd)
  exact (((continuous_dropPoint k).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (hv.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The product of a framed family with a line, framed by the family followed by the line. -/
def framedProduct (h : IsProductBox k σ.I I' γ)
    (hσ : ∀ x ∈ σ.M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (tailProj k r l)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) (n + 1) K' l :=
  StrSimplex.ofContinuous (product σ.toPBordSimplex h hσ) (fun _ => PUnit.unit) continuous_const
    (fun x => (verticalEquiv σ.toPBordSimplex h.smooth x).trans
      (((σ.triv ⟨dropPoint k x.1, x.2.2.2⟩).prodCongr (LinearEquiv.refl ℝ ℝ)).trans
        (euclideanSnoc n)))
    (by
      have h₁ : Continuous fun q : verticalBundle (productSet k I' γ σ.M) =>
          (TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin n))
            (σ.total (dropVertical σ h.smooth q))).2 :=
        continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous.comp
            (σ.continuous_total.comp (continuous_dropVertical σ h.smooth)))
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff.2 (continuous_const.prodMk
          ((continuous_euclideanSnoc n).comp (h₁.prodMk ((continuous_apply k).comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))))

/-- A triple of the graph of a product without its parts along the line. -/
def dropGraph (k : Fin (n + 1))
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :
    GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l :=
  (((fun i => z.1.1.1 (i + 1), k.removeNth z.1.1.2.1, z.1.1.2.2),
      (fun i => z.1.2.1 (i + 1), k.removeNth z.1.2.2)),
    ⟨PUnit.unit, WithLp.toLp 2 fun i : Fin n =>
      (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) i.castSucc⟩)

variable {σ}

/-- The framing of the product: that of the family, followed by the coordinate of the line. -/
theorem framedProduct_total (h : IsProductBox k σ.I I' γ)
    (hσ : ∀ x ∈ σ.M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (tailProj k r l)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)
    (q : verticalBundle (productSet k I' γ σ.M)) :
    (framedProduct σ h hσ).total q = ⟨PUnit.unit, euclideanSnoc n
      ((TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin n))
        (σ.total (dropVertical σ h.smooth q))).2, q.1.2.2 k)⟩ :=
  rfl

/-- Extension by zero of the coordinates after the first. -/
theorem extendZero_tail (v : Fin (r + 1) → ℝ) (i : ℕ) :
    extendZero (r + 1) v (i + 1) = extendZero r (fun i => v i.succ) i :=
  congrFun (extendZero_eq_shiftInf v rfl) (i + 1)

/-- Extension by zero with a number in front. -/
theorem extendZero_cons (a : ℕ → ℝ) (v : Fin r → ℝ) (h : extendZero r v = fun i => a (i + 1)) :
    extendZero (r + 1) (Fin.cons (a 0) v) = a := by
  funext i
  cases i with
  | zero => simp [extendZero]
  | succ i => exact (extendZero_tail _ i).trans (congrFun h i)

/-- The graph of the framed product. -/
theorem mem_graphInf_framedProduct (h : IsProductBox k σ.I I' γ)
    (hσ : ∀ x ∈ σ.M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (tailProj k r l)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l) :
    z ∈ (framedProduct σ h hσ).graphInf ↔ z.1.1.2 ∈ boxFamily I' ∧
      z.1.1.1 0 = z.1.1.2.1 k - γ z.1.1.2.2 ∧ z.1.2.1 0 = z.1.2.2 k ∧
        GraphInf.lastCoord z = z.1.2.2 k ∧ dropGraph k z ∈ σ.graphInf := by
  constructor
  · rintro ⟨q, rfl⟩
    have hv := ((mem_verticalSpace_productSet σ.toPBordSimplex h.smooth q.2.1 q.1.2).1 q.2.2).1
    refine ⟨q.2.1.1, ?_, ?_, ?_, ⟨dropVertical σ h.smooth q, ?_⟩⟩
    · simpa [Total.toInf, extendZero] using q.2.1.2.1
    · simpa [extendZero] using hv
    · refine (congrArg (fun e => GraphInf.lastCoord (_, e)) (framedProduct_total h hσ q)).trans ?_
      simp [GraphInf.lastCoord]
    · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · exact funext fun i => (extendZero_tail q.1.1.1 i).symm
      · exact funext fun i => (extendZero_tail q.1.2.1 i).symm
      · refine Eq.trans ?_ (congrArg (fun e => (dropGraph k (_, e)).2)
          (framedProduct_total h hσ q)).symm
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        ext i
        simp [dropGraph]
  · rintro ⟨hbox, hx, hv, hl, q, hq⟩
    have h₁ : extendZero r q.1.1.1 = fun i => z.1.1.1 (i + 1) := congrArg (fun y => y.1.1.1) hq
    have h₂ : q.1.1.2 = (k.removeNth z.1.1.2.1, z.1.1.2.2) := congrArg (fun y => y.1.1.2) hq
    have h₃ : extendZero r q.1.2.1 = fun i => z.1.2.1 (i + 1) := congrArg (fun y => y.1.2.1) hq
    have h₄ : q.1.2.2 = k.removeNth z.1.2.2 := congrArg (fun y => y.1.2.2) hq
    have h₅ : σ.total q = (dropGraph k z).2 := congrArg Prod.snd hq
    let x : Total (r + 1) (n + 1) l := (Fin.cons (z.1.1.1 0) q.1.1.1, z.1.1.2)
    have hd : dropPoint k x = q.1.1 := Prod.ext rfl h₂.symm
    have hd' : ((fun i => (Fin.cons (z.1.2.1 0) q.1.2.1 : Fin (r + 1) → ℝ) i.succ,
        k.removeNth z.1.2.2) : (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 := Prod.ext rfl h₄.symm
    have hxM : x ∈ productSet k I' γ σ.M := ⟨hbox, hx, hd ▸ q.2.1⟩
    let q' : verticalBundle (productSet k I' γ σ.M) :=
      ⟨(x, (Fin.cons (z.1.2.1 0) q.1.2.1, z.1.2.2)), hxM,
        (mem_verticalSpace_productSet σ.toPBordSimplex h.smooth hxM _).2
          ⟨hv, by rw [hd', hd]; exact q.2.2⟩⟩
    refine ⟨q', Prod.ext (Prod.ext (Prod.ext (extendZero_cons _ _ h₁) rfl)
      (Prod.ext (extendZero_cons _ _ h₃) rfl)) ?_⟩
    change (framedProduct σ h hσ).total q' = z.2
    rw [framedProduct_total, show σ.total (dropVertical σ h.smooth q') = σ.total q from
      σ.total_congr (Prod.ext hd hd'), h₅]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext i
    cases i using Fin.lastCases with
    | last => simpa [q', GraphInf.lastCoord] using hl.symm
    | cast i => simp [dropGraph]

end

end FurtherNotions.HalfInterval
