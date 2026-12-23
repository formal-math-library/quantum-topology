/-
The family of torsors of a torsor with connection.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic

/-!
# The family of a torsor with connection

A torsor with connection on the chart of a chart point `τ` gives at a point `z` its base change
along the map `τ → z` that fixes the coordinate. A map of points moves the coordinate by a
nilpotent and acts by the Taylor series of the connection in it, so the family is strictly
functorial; horizontal maps give maps of families.

## Main definitions

* `LanglandsStatement.ProjectiveLine.ChartConnection.toFamily`

## Main results

* `LanglandsStatement.ProjectiveLine.ChartConnection.valuesMap_eq_taylor`
* `LanglandsStatement.ProjectiveLine.ChartConnection.familyObj_map_apply`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra RightComodule
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

namespace ChartConnection

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra ℚ R]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

/-- The derivative of the chart. -/
def coordDeriv (hτ : IsChartPoint E τ) : Derivation k τ.alg τ.alg :=
  hτ.exists_derivation.choose

omit [CharZero k] in
/-- It takes the coordinate to one. -/
theorem coordDeriv_pt (hτ : IsChartPoint E τ) : coordDeriv hτ τ.pt = 1 :=
  hτ.exists_derivation.choose_spec

/-- Two maps of values out of a chart differ by the Taylor series of the derivative. -/
theorem valuesMap_eq_taylor (hτ : IsChartPoint E τ) {w : LinePoint k} (p p' : τ ⟶ w)
    (x : R ⊗[k] τ.alg) :
    valuesMap R p' x = taylor (baseDerivation R (coordDeriv hτ) : R ⊗[k] τ.alg →ₗ[k] R ⊗[k] τ.alg)
      (1 ⊗ₜ (p'.toAlgHom τ.pt - p.toAlgHom τ.pt) : R ⊗[k] w.alg) (valuesMap R p).toLinearMap x := by
  set e := p'.toAlgHom τ.pt - p.toAlgHom τ.pt
  obtain ⟨n, hn⟩ : IsNilpotent e := by
    rw [show e = (p'.toAlgHom τ.pt - w.pt) - (p.toAlgHom τ.pt - w.pt) from
      (sub_sub_sub_cancel_right _ _ _).symm]
    exact (Commute.all _ _).isNilpotent_sub (isNilpotent_pt p') (isNilpotent_pt p)
  let ι : w.alg →ₐ[k] R ⊗[k] w.alg := Algebra.TensorProduct.includeRight
  have hn' : (1 ⊗ₜ e : R ⊗[k] w.alg) ^ n = 0 := by
    rw [show (1 ⊗ₜ e : R ⊗[k] w.alg) = ι e from rfl, ← map_pow, hn, map_zero]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r b =>
    rw [taylor_apply _ hn']
    have hpow : ∀ i, ((baseDerivation R (coordDeriv hτ) :
        R ⊗[k] τ.alg →ₗ[k] R ⊗[k] τ.alg) ^ i) (r ⊗ₜ b) =
          r ⊗ₜ (((coordDeriv hτ : τ.alg →ₗ[k] τ.alg) ^ i) b) := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl
    have hdp : ∀ i, dividedPow (1 ⊗ₜ e : R ⊗[k] w.alg) i = 1 ⊗ₜ dividedPow e i := fun i ↦
      (map_dividedPow ι.toRingHom e i).symm
    have h := hτ.eq_taylor (coordDeriv_pt hτ) p p' b
    rw [taylor_apply _ hn] at h
    refine (show valuesMap R p' (r ⊗ₜ b) = r ⊗ₜ p'.toAlgHom b from rfl).trans ?_
    rw [h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpow, hdp]
    show r ⊗ₜ (dividedPow e i * p.toAlgHom (((coordDeriv hτ : τ.alg →ₗ[k] τ.alg) ^ i) b)) =
      (1 ⊗ₜ dividedPow e i : R ⊗[k] w.alg) *
        (r ⊗ₜ p.toAlgHom (((coordDeriv hτ : τ.alg →ₗ[k] τ.alg) ^ i) b))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit [CharZero k] [Algebra ℚ R] in
/-- Values along the identity. -/
theorem valuesMap_id (z : LinePoint k) (x : R ⊗[k] z.alg) : valuesMap R (𝟙 z) x = x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((values R).map_id z)) x

omit [CharZero k] [Algebra ℚ R] in
/-- Values along a composite. -/
theorem valuesMap_comp {z w v : LinePoint k} (f : z ⟶ w) (g : w ⟶ v) (x : R ⊗[k] z.alg) :
    valuesMap R (f ≫ g) x = valuesMap R g (valuesMap R f x) :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((values R).map_comp f g)) x

/-- The map from the chart point to a point that fixes the coordinate. -/
def pointHom (hτ : IsChartPoint E τ) (z : E.FullSubcategory) : τ ⟶ z.obj :=
  (hτ.exists_hom z.property z.obj.pt (by rw [sub_self]; exact .zero)).choose

omit [CharZero k] in
/-- It fixes the coordinate. -/
theorem pointHom_pt (hτ : IsChartPoint E τ) (z : E.FullSubcategory) :
    (pointHom hτ z).toAlgHom τ.pt = z.obj.pt :=
  (hτ.exists_hom z.property z.obj.pt (by rw [sub_self]; exact .zero)).choose_spec

/-- The displacement of a map of points, in the values. -/
def displacement (R : Type u) [CommRing R] [Algebra k R] {z w : LinePoint k} (f : z ⟶ w) :
    R ⊗[k] w.alg :=
  1 ⊗ₜ (f.toAlgHom z.pt - w.pt)

omit [CharZero k] [Algebra ℚ R] in
/-- It is nilpotent. -/
theorem isNilpotent_displacement {z w : LinePoint k} (f : z ⟶ w) :
    IsNilpotent (displacement R f) :=
  (isNilpotent_pt f).map (Algebra.TensorProduct.includeRight : w.alg →ₐ[k] R ⊗[k] w.alg)

/-- The map of torsors of a map of points, on the chart. -/
def chartTransport (hτ : IsChartPoint E τ) (P : ChartConnection H R τ) {z w : E.FullSubcategory}
    (f : z ⟶ w) : AffineTorsor.Hom (valuesMap R (pointHom hτ z ≫ f.hom)) P.torsor
      (P.torsor.baseChange (valuesMap R (pointHom hτ w))) :=
  (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).transport
    (baseDerivation R (coordDeriv hτ)) P.deriv (P.deriv_algebraMap hτ (coordDeriv_pt hτ))
    P.equivariant (isNilpotent_displacement f.hom) fun x ↦ by
      rw [valuesMap_eq_taylor hτ (pointHom hτ w) (pointHom hτ z ≫ f.hom) x]
      refine congrArg (fun e : R ⊗[k] w.obj.alg ↦ taylor
        (baseDerivation R (coordDeriv hτ) : R ⊗[k] τ.alg →ₗ[k] R ⊗[k] τ.alg) e
          (valuesMap R (pointHom hτ w)).toLinearMap x) ?_
      show (1 : R) ⊗ₜ _ = (1 : R) ⊗ₜ _
      rw [pointHom_pt, comp_toAlgHom, AlgHom.comp_apply, pointHom_pt]

/-- The map of the family of a connection along a map of points. -/
theorem existsUnique_familyMap (hτ : IsChartPoint E τ) (P : ChartConnection H R τ)
    {z w : E.FullSubcategory} (f : z ⟶ w) :
    ∃! e : AffineTorsor.Hom (valuesMap R f.hom)
      (P.torsor.baseChange (valuesMap R (pointHom hτ z)))
      (P.torsor.baseChange (valuesMap R (pointHom hτ w))),
      e.toAlgHom.comp (P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).toAlgHom =
        (P.chartTransport hτ f).toAlgHom :=
  (P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).existsUnique_extend
    (valuesMap_comp (pointHom hτ z) f.hom) (P.chartTransport hτ f)

/-- The family of a torsor with connection. -/
def familyObj (hτ : IsChartPoint E τ) (P : ChartConnection H R τ) : TorsorFamily H R E where
  torsor z := P.torsor.baseChange (valuesMap R (pointHom hτ z))
  isLocallyTrivial z :=
    P.isLocallyTrivial.of_hom (P.torsor.baseChangeHom (valuesMap R (pointHom hτ z)))
  map f := (P.existsUnique_familyMap hτ f).choose
  map_id z := by
    let b := P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))
    refine congrArg AffineTorsor.Hom.toAlgHom
      (b.extend_unique (e' := ⟨AlgHom.id k _, (AffineTorsor.Hom.id _).isEquivariant, fun x ↦
        (congrArg (algebraMap _ (P.torsor.baseChange (valuesMap R (pointHom hτ z))).A)
          (valuesMap_id z.obj x)).symm⟩) ?_)
    refine (P.existsUnique_familyMap hτ (𝟙 z)).choose_spec.1.trans (AlgHom.ext fun a ↦ ?_)
    rw [chartTransport, AffineTorsor.Hom.transport_apply,
      show displacement R (𝟙 z : z ⟶ z).hom = 0 by
        show (1 : R) ⊗ₜ[k] ((AlgHom.id k z.obj.alg) z.obj.pt - z.obj.pt) = 0
        rw [AlgHom.id_apply, sub_self, TensorProduct.tmul_zero],
      taylor_zero]
    rfl
  map_comp {z w v} f g := by
    let b := P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))
    let Mf := (P.existsUnique_familyMap hτ f).choose
    let Mg := (P.existsUnique_familyMap hτ g).choose
    refine congrArg AffineTorsor.Hom.toAlgHom (b.extend_unique
      (e' := Mg.comp Mf (χ := valuesMap R (f ≫ g).hom) (valuesMap_comp f.hom g.hom)) ?_)
    refine (P.existsUnique_familyMap hτ (f ≫ g)).choose_spec.1.trans (AlgHom.ext fun a ↦ ?_)
    let d := (P.deriv : P.torsor.A →ₗ[k] P.torsor.A)
    have hf : ∀ a, Mf.toAlgHom (b.toAlgHom a) = (P.chartTransport hτ f).toAlgHom a :=
      DFunLike.congr_fun (P.existsUnique_familyMap hτ f).choose_spec.1
    have hg : Mg.toAlgHom.toLinearMap ∘ₗ
        (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap =
        taylor d (displacement R g.hom)
          (P.torsor.baseChangeHom (valuesMap R (pointHom hτ v))).toAlgHom.toLinearMap :=
      LinearMap.ext fun a ↦ (DFunLike.congr_fun
        (P.existsUnique_familyMap hτ g).choose_spec.1 a).trans
          (AffineTorsor.Hom.transport_apply ..)
    show _ = Mg.toAlgHom (Mf.toAlgHom (b.toAlgHom a))
    rw [hf, chartTransport, chartTransport, AffineTorsor.Hom.map_transport,
      AffineTorsor.Hom.transport_apply, AlgHom.comp_toLinearMap, hg,
      taylor_taylor d (isNilpotent_displacement g.hom)
        ((isNilpotent_displacement f.hom).map (valuesMap R g.hom))]
    refine congrArg (fun e : R ⊗[k] v.obj.alg ↦ taylor d e
      (P.torsor.baseChangeHom (valuesMap R (pointHom hτ v))).toAlgHom.toLinearMap a) ?_
    show (1 : R) ⊗ₜ[k] _ = (1 : R) ⊗ₜ[k] _ + valuesMap R g.hom ((1 : R) ⊗ₜ[k] _)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TensorProduct.tmul_add, map_sub,
      show (f ≫ g).hom.toAlgHom z.obj.pt = g.hom.toAlgHom (f.hom.toAlgHom z.obj.pt) from rfl]
    congr 1
    abel

/-- The value of the map of the family on the image of the chart. -/
theorem familyObj_map_apply (hτ : IsChartPoint E τ) (P : ChartConnection H R τ)
    {z w : E.FullSubcategory} (f : z ⟶ w) (a : P.torsor.A) :
    ((P.familyObj hτ).map f).toAlgHom
        ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).toAlgHom a) =
      taylor (P.deriv : P.torsor.A →ₗ[k] P.torsor.A) (displacement R f.hom)
        (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap a :=
  (DFunLike.congr_fun (P.existsUnique_familyMap hτ f).choose_spec.1 a).trans
    (AffineTorsor.Hom.transport_apply ..)

/-- The map of families of a horizontal map at a point. -/
def familyMapApp (hτ : IsChartPoint E τ) {P Q : ChartConnection H R τ} (φ : P ⟶ Q)
    (z : E.FullSubcategory) :
    AffineTorsor.Hom (AlgHom.id k (R ⊗[k] z.obj.alg)) ((P.familyObj hτ).torsor z)
      ((Q.familyObj hτ).torsor z) :=
  ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).existsUnique_extend
    (χ := AlgHom.id k _) (fun _ ↦ rfl)
    ((Q.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).comp φ.map
      (χ := valuesMap R (pointHom hτ z)) fun _ ↦ rfl)).choose

/-- Its value on the image of the chart. -/
theorem familyMapApp_apply (hτ : IsChartPoint E τ) {P Q : ChartConnection H R τ} (φ : P ⟶ Q)
    (z : E.FullSubcategory) (a : P.torsor.A) :
    (familyMapApp hτ φ z).toAlgHom
        ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).toAlgHom a) =
      (Q.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).toAlgHom (φ.map.toAlgHom a) :=
  DFunLike.congr_fun
    (((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).existsUnique_extend
      (χ := AlgHom.id k _) (fun _ ↦ rfl)
      ((Q.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).comp φ.map
        (χ := valuesMap R (pointHom hτ z)) fun _ ↦ rfl)).choose_spec.1) a

/-- **Connections give families.** -/
def toFamily (hτ : IsChartPoint E τ) : ChartConnection H R τ ⥤ TorsorFamily H R E where
  obj P := P.familyObj hτ
  map {P Q} φ :=
    { app := familyMapApp hτ φ
      naturality := fun {z w} f ↦ congrArg AffineTorsor.Hom.toAlgHom
        ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).extend_unique
          (e := ((Q.familyObj hτ).map f).comp (familyMapApp hτ φ z)
            (χ := valuesMap R f.hom) fun _ ↦ rfl)
          (e' := (familyMapApp hτ φ w).comp ((P.familyObj hτ).map f)
            (χ := valuesMap R f.hom) fun _ ↦ rfl) (AlgHom.ext fun a ↦ by
          have hnil := isNilpotent_displacement (R := R) f.hom
          refine ((congrArg ((Q.familyObj hτ).map f).toAlgHom (familyMapApp_apply hτ φ z a)).trans
            (Q.familyObj_map_apply hτ f (φ.map.toAlgHom a))).trans (Eq.trans ?_
              (congrArg (familyMapApp hτ φ w).toAlgHom (P.familyObj_map_apply hτ f a)).symm)
          refine Eq.trans ?_ (LinearMap.congr_fun ((familyMapApp hτ φ w).map_taylor_toLinearMap
            (P.deriv : P.torsor.A →ₗ[k] P.torsor.A)
            (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap hnil) a).symm
          have hcomp : (familyMapApp hτ φ w).toAlgHom.toLinearMap ∘ₗ
              (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap =
            (Q.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap ∘ₗ
              φ.map.toAlgHom.toLinearMap := LinearMap.ext (familyMapApp_apply hτ φ w)
          rw [AlgHom.id_apply]
          refine Eq.trans ?_ (congrArg (fun L : P.torsor.A →ₗ[k]
              (Q.torsor.baseChange (valuesMap R (pointHom hτ w))).A ↦
            taylor (P.deriv : P.torsor.A →ₗ[k] P.torsor.A)
            (displacement R f.hom) L a) hcomp).symm
          exact LinearMap.congr_fun (taylor_comp (d := (P.deriv : P.torsor.A →ₗ[k] P.torsor.A))
            (d' := (Q.deriv : Q.torsor.A →ₗ[k] Q.torsor.A))
            (Q := (Q.torsor.baseChange (valuesMap R (pointHom hτ w))).A)
            φ.map.toAlgHom.toLinearMap φ.map_deriv (displacement R f.hom)
            (Q.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap) a)) }
  map_id P := TorsorFamily.hom_ext fun z ↦ congrArg AffineTorsor.Hom.toAlgHom
    ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).extend_unique
      (e := familyMapApp hτ (𝟙 P) z) (e' := .id _)
      (AlgHom.ext fun a ↦ familyMapApp_apply hτ (𝟙 P) z a))
  map_comp {P Q S} φ ψ := TorsorFamily.hom_ext fun z ↦ congrArg AffineTorsor.Hom.toAlgHom
    ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).extend_unique
      (e := familyMapApp hτ (φ ≫ ψ) z)
      (e' := (familyMapApp hτ ψ z).comp (familyMapApp hτ φ z) fun _ ↦ rfl) (AlgHom.ext fun a ↦
      (familyMapApp_apply hτ (φ ≫ ψ) z a).trans
        ((familyMapApp_apply hτ ψ z (φ.map.toAlgHom a)).symm.trans
          (congrArg (familyMapApp hτ ψ z).toAlgHom (familyMapApp_apply hτ φ z a).symm))))

end ChartConnection

end LanglandsStatement.ProjectiveLine

end
