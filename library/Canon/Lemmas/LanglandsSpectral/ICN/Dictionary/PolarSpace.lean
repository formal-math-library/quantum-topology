import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ConnectionPrestack
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PolarLegs
import Canon.Lemmas.RingTheory.SymmetricAlgebraSmooth

/-!
# The space of polar parts of a family on two charts

A polar part of a family of torsors on two charts is an adjoint row of the first chart modulo the
equation `h` of the poles.  When `A₀/h` is finite dimensional these rows form a finite projective
module over the parameters, and the symmetric algebra of its dual carries the universal polar part:
it is smooth over the parameters.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions

* `LanglandsSpectral.PoleChart.polarLeg`: a polar displacement as a leg into the dual numbers.

## Main results

* `LanglandsSpectral.PoleChart.isCarriedAt_polar`: images of polar displacements.
* `LanglandsSpectral.PoleChart.exists_universal_polarFamily`: the universal polar part.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry HopfAlgebra
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open LanglandsSpectral.LocallyTrivialTorsor (pushHom)
open scoped TensorProduct

set_option maxSynthPendingDepth 3

namespace LanglandsSpectral.PoleChart

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {a c : ChartFamily H P.C}

/-- The inclusion of the first chart in the dual numbers modulo the poles, over the parameters. -/
abbrev polarIncl (a : ChartFamily H P.C) :=
  Algebra.TensorProduct.map (AlgHom.id k a.base) (PolarLeg.incl k P.h)

/-- A polar displacement as a leg. -/
def polarLeg (m : P.VertexDisplacement a .polar) :
    AffineTorsor.Hom (polarIncl a) a.family.P₀ (a.family.P₀.baseChange (polarIncl a)) where
  toAlgHom := m.hom.map.toAlgHom
  isEquivariant := m.hom.map.isEquivariant
  map_algebraMap x := (m.hom.map.map_algebraMap x).trans
    (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom m.base_eq) x))

/-- Polar displacements with one leg are equal. -/
theorem polarLeg_injective {m m' : P.VertexDisplacement a .polar} (e : polarLeg m = polarLeg m') :
    m = m' :=
  LocallyTrivialTorsor.Displacement.ext (DerivedGeometry.LocallyTrivialTorsor.Hom.ext
    (m.base_eq.trans m'.base_eq.symm) (congrArg AffineTorsor.Hom.toAlgHom e :))

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  [Algebra.FiniteType k H] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The displacement of a row. -/
abbrev IsPolarRow (v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)))
    (m : P.VertexDisplacement a .polar) : Prop :=
  PolarLeg.IsRowLeg P.h (a.family.P₀.baseChangeHom (polarIncl a)) hb v (polarLeg m)

omit [Algebra.FiniteType k H] in
/-- The retraction of the pushed torsor as a map over the reduction. -/
theorem exists_retraction (a : ChartFamily H P.C) :
    ∃ Q : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k a.base) (PolarLeg.red k P.h))
        (a.family.P₀.baseChange (polarIncl a)) a.family.P₀,
      (∀ x, Q.toAlgHom ((a.family.P₀.baseChangeHom (polarIncl a)).toAlgHom x) = x) ∧
      Q.toAlgHom = (LocallyTrivialTorsor.retraction ((vertexTorsors H P).obj (a, .polar))
        (P.vertexValue a .polar) (P.vertexReduce a .polar)
        (P.vertexValue_vertexReduce a .polar)).map.toAlgHom := by
  let r := LocallyTrivialTorsor.retraction ((vertexTorsors H P).obj (a, .polar))
    (P.vertexValue a .polar) (P.vertexReduce a .polar) (P.vertexValue_vertexReduce a .polar)
  exact ⟨⟨r.map.toAlgHom, r.map.isEquivariant, r.map.map_algebraMap⟩,
    fun x ↦ DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom)
      (LocallyTrivialTorsor.pushHom_retraction (P.vertexReduce a .polar)
        (P.vertexValue_vertexReduce a .polar))) x, rfl⟩

/-- Every row has a polar displacement. -/
theorem exists_isPolarRow (v : a.family.P₀.rows (fun i l ↦ antipode k (d l i))) :
    ∃ m : P.VertexDisplacement a .polar, IsPolarRow hb v m := by
  obtain ⟨ℓ, hℓ⟩ := PolarLeg.exists_isRowLeg P.h (a.family.P₀.baseChangeHom (polarIncl a)) hb v
  obtain ⟨Q, hQ, hQr⟩ := exists_retraction a
  refine ⟨⟨⟨P.vertexValue a .polar, ℓ⟩, rfl, ?_⟩, hℓ⟩
  refine DerivedGeometry.LocallyTrivialTorsor.Hom.ext (P.vertexValue_vertexReduce a .polar)
    (AlgHom.ext fun x ↦ ?_)
  refine ((DFunLike.congr_fun hQr (ℓ.toAlgHom x)).symm.trans
    (congrArg Q.toAlgHom (hℓ x))).trans ?_
  change _ = x
  rw [map_add, map_mul, hQ, Q.map_algebraMap,
    show Algebra.TensorProduct.map (AlgHom.id k a.base) (PolarLeg.red k P.h)
        (PolarLeg.eps (k := k) (R := a.base) P.h) = 0 from
      (congrArg ((1 : a.base) ⊗ₜ[k] ·) (TrivSqZeroExt.fst_inr P.C.A₀ (1 : P.C.A₀))).trans
        (TensorProduct.tmul_zero _ _),
    map_zero, zero_mul, add_zero]
  exact hQ x

/-- Every polar displacement is that of a row. -/
theorem exists_row_of_displacement
    (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (m : P.VertexDisplacement a .polar) :
    ∃ v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)), IsPolarRow hb v m := by
  obtain ⟨Q, hQ, hQr⟩ := exists_retraction a
  refine PolarLeg.exists_isRowLeg_of_retract P.h _ (a.family.P₀.baseChangeHom _) hd Q hQ _
    fun x ↦ ?_
  rw [hQr]
  exact DFunLike.congr_fun (congrArg (fun f ↦ f.map.toAlgHom) m.comp_retraction) x

omit [Algebra.FiniteType k H] in
/-- The map of pushed torsors of a map of families at an arrow of vertices. -/
abbrev carryHom (φ : a ⟶ c) {v w : PoleVertex.{u}} (f : v ⟶ w) (hv : isPrimed v = false) :
    LocallyTrivialTorsor.pushObj ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v) ⟶
      LocallyTrivialTorsor.pushObj ((vertexTorsors H P).obj (c, w)) (P.vertexValue c w) :=
  LocallyTrivialTorsor.pushCarry ((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (c, w)))
    ((vertexAlgebras H P).map ((φ, f) : (a, v) ⟶ (c, w))) (P.vertexValue_naturality φ f hv)

omit [Algebra.FiniteType k H] in
/-- The map of pushed torsors on the image of an element. -/
theorem carryHom_pushHom_apply (φ : a ⟶ c) {v w : PoleVertex.{u}} (f : v ⟶ w)
    (hv : isPrimed v = false) (x : ((vertexTorsors H P).obj (a, v)).torsor.A) :
    (carryHom φ f hv).map.toAlgHom
        ((pushHom ((vertexTorsors H P).obj (a, v)) (P.vertexValue a v)).map.toAlgHom x) =
      (pushHom ((vertexTorsors H P).obj (c, w)) (P.vertexValue c w)).map.toAlgHom
        (((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (c, w))).map.toAlgHom x) :=
  DFunLike.congr_fun (congrArg (fun g ↦ g.map.toAlgHom)
    (LocallyTrivialTorsor.pushHom_pushCarry _ _ (P.vertexValue_naturality φ f hv))) x

omit [Algebra.FiniteType k H] in
/-- Images of displacements are tested on elements. -/
theorem isCarriedAt_of_apply {φ : a ⟶ c} {v w : PoleVertex.{u}} {f : v ⟶ w}
    {hv : isPrimed v = false} (hvw : IsChartVertex v → v = w) {m : P.VertexDisplacement a v}
    {m' : P.VertexDisplacement c w}
    (h : ∀ x, m'.hom.map.toAlgHom
        (((vertexTorsors H P).map ((φ, f) : (a, v) ⟶ (c, w))).map.toAlgHom x) =
      (carryHom φ f hv).map.toAlgHom (m.hom.map.toAlgHom x)) :
    IsCarriedAt φ f hv m m' := by
  refine DerivedGeometry.LocallyTrivialTorsor.Hom.ext ?_ (AlgHom.ext h)
  change _ ≫ m'.hom.base = m.hom.base ≫ _
  rw [m.base_eq, m'.base_eq]
  exact (P.vertexTwist_naturality φ f hvw).symm

/-- **Images of polar displacements**: the row is carried along. -/
theorem isCarriedAt_polar (φ : a ⟶ c) {v : a.family.P₀.rows (fun i l ↦ antipode k (d l i))}
    {m : P.VertexDisplacement a .polar} {m' : P.VertexDisplacement c .polar}
    (hv : IsPolarRow hb v m) (hw : IsPolarRow hb (φ.map.hom₀.mapRows v) m') :
    IsCarriedAt φ (𝟙 PoleVertex.polar) rfl m m' := by
  let t := carryHom φ (𝟙 PoleVertex.polar) rfl
  let θ : AffineTorsor.Hom (Algebra.TensorProduct.map φ.base.hom
        (AlgHom.id k (PolarLeg.Target P.h)))
      (a.family.P₀.baseChange (polarIncl a)) (c.family.P₀.baseChange (polarIncl c)) :=
    ⟨t.map.toAlgHom, t.map.isEquivariant, t.map.map_algebraMap⟩
  have hθ : ∀ x, θ.toAlgHom ((a.family.P₀.baseChangeHom (polarIncl a)).toAlgHom x) =
      (c.family.P₀.baseChangeHom (polarIncl c)).toAlgHom (φ.map.hom₀.toAlgHom x) :=
    carryHom_pushHom_apply φ (𝟙 PoleVertex.polar) rfl
  exact isCarriedAt_of_apply (fun _ ↦ rfl)
    fun x ↦ (hv.natural _ φ.map.hom₀ θ hθ hw x).symm

omit [Algebra.FiniteType k H] in
/-- Every polar displacement is the polar part of a connection along polar vertices. -/
theorem exists_polarConnection (m : P.VertexDisplacement a .polar) :
    ∃ A : P.Connection IsPolarVertex.{u}.ι a,
      A.disp ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ = m := by
  classical
  refine ⟨⟨fun j ↦ if hj : j.obj = .polar then cast (congrArg (P.VertexDisplacement a) hj.symm) m
    else
    (Connection.zero (ι := IsPolarVertex.{u}.ι) (fun i ↦ i.property) a).disp j, ?_⟩, dif_pos rfl⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨g⟩ h
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd trivial h
    | skip
  cases g
  simp only [dite_true, cast_eq]
  exact isCarriedAt_id rfl m

omit [Algebra.FiniteType k H] in
/-- A connection along polar vertices is determined by its polar displacement. -/
theorem isPushforward_polar_iff {φ : a ⟶ c} {A : P.Connection IsPolarVertex.{u}.ι a}
    {A' : P.Connection IsPolarVertex.{u}.ι c} {m : P.VertexDisplacement a .polar}
    (hA : A.disp ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ = m) :
    Connection.IsPushforward φ A A' ↔ IsCarriedAt φ (𝟙 PoleVertex.polar) rfl m
      (A'.disp ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩) := by
  subst hA
  refine ⟨fun h ↦ h ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ (fun h' ↦ h'),
    fun h ↦ ?_⟩
  rintro ⟨v, hv⟩ h'
  rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h
    | exact absurd trivial h'

variable (c) in
/-- The reduction of the first chart modulo the poles, over the parameters. -/
abbrev polarMod :=
  Algebra.TensorProduct.map (AlgHom.id k c.base) (Ideal.Quotient.mkₐ k (Ideal.span {P.h}))

omit [CharZero k] [Algebra.Smooth k H] [Algebra.FiniteType k H] in
/-- The map of reductions of a map of families, with the rows. -/
private theorem exists_modHom (φ : a ⟶ c) :
    ∃ f : AffineTorsor.Hom
        (Algebra.TensorProduct.map φ.base.hom (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
        (a.family.P₀.baseChange (polarMod a)) (c.family.P₀.baseChange (polarMod c)),
      ∀ v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)),
        f.mapRows ((a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
          (c.family.P₀.baseChangeHom (polarMod c)).mapRows (φ.map.hom₀.mapRows v) := by
  obtain ⟨f, hf, -⟩ := (a.family.P₀.baseChangeHom (polarMod a)).existsUnique_extend
    (χ := Algebra.TensorProduct.map φ.base.hom (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
    (χ' := (polarMod c).comp (Algebra.TensorProduct.map φ.base.hom (AlgHom.id k P.C.A₀)))
    (fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r t => simp)
    ((c.family.P₀.baseChangeHom (polarMod c)).comp φ.map.hom₀ fun _ ↦ rfl)
  exact ⟨f, fun v ↦ Subtype.ext (funext fun j ↦ DFunLike.congr_fun hf _)⟩

/-- Polar displacements of rows agree exactly when the rows agree modulo `h`. -/
theorem polar_eq_iff {v w : a.family.P₀.rows (fun i l ↦ antipode k (d l i))}
    {m m' : P.VertexDisplacement a .polar} (hv : IsPolarRow hb v m) (hw : IsPolarRow hb w m') :
    m = m' ↔ (a.family.P₀.baseChangeHom (polarMod a)).mapRows v =
      (a.family.P₀.baseChangeHom (polarMod a)).mapRows w :=
  ⟨fun e ↦ (PolarLeg.eq_iff_mapRows_eq P.h _ _ hv hw).1 (congrArg polarLeg e),
    fun e ↦ polarLeg_injective ((PolarLeg.eq_iff_mapRows_eq P.h _ _ hv hw).2 e)⟩

omit hb in
variable (d) in
/-- The adjoint rows of the first chart modulo the poles. -/
abbrev PolarRows (a : ChartFamily H P.C) : Type u :=
  (a.family.P₀.baseChange (polarMod a)).rows (fun i l ↦ antipode k (d l i))

variable (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
include hb hd

/-- **Polar displacements are rows modulo the poles**, naturally in the family. -/
private theorem exists_polarClass :
    ∃ cl : ∀ a : ChartFamily H P.C, P.VertexDisplacement a .polar → PolarRows d a,
      (∀ a, Function.Bijective (cl a)) ∧
        ∀ {a c : ChartFamily H P.C} (φ : a ⟶ c) (m : P.VertexDisplacement a .polar)
          (m' : P.VertexDisplacement c .polar)
          (f : AffineTorsor.Hom
            (Algebra.TensorProduct.map φ.base.hom (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
            (a.family.P₀.baseChange (polarMod a)) (c.family.P₀.baseChange (polarMod c))),
          (∀ v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)),
            f.mapRows ((a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
              (c.family.P₀.baseChangeHom (polarMod c)).mapRows (φ.map.hom₀.mapRows v)) →
          (IsCarriedAt φ (𝟙 PoleVertex.polar) rfl m m' ↔ f.mapRows (cl a m) = cl c m') := by
  choose r hr using fun (a : ChartFamily H P.C) (m : P.VertexDisplacement a .polar) ↦
    exists_row_of_displacement hb hd m
  have hinj : ∀ (a : ChartFamily H P.C) (m m' : P.VertexDisplacement a .polar),
      (a.family.P₀.baseChangeHom (polarMod a)).mapRows (r a m) =
        (a.family.P₀.baseChangeHom (polarMod a)).mapRows (r a m') → m = m' :=
    fun a m m' ↦ (polar_eq_iff hb (hr a m) (hr a m')).2
  refine ⟨fun a m ↦ (a.family.P₀.baseChangeHom (polarMod a)).mapRows (r a m),
    fun a ↦ ⟨fun m m' ↦ hinj a m m', fun w ↦ ?_⟩, fun {a c} φ m m' f hf ↦ ?_⟩
  · obtain ⟨v, rfl⟩ :=
      PolarLeg.surjective_mapRows P.h (a.family.P₀.baseChangeHom (polarMod a)) hd w
    obtain ⟨m, hm⟩ := exists_isPolarRow hb v
    exact ⟨m, (polar_eq_iff hb (hr a m) hm).1 rfl⟩
  obtain ⟨m'', hm''⟩ := exists_isPolarRow hb (φ.map.hom₀.mapRows (r a m))
  have h := isCarriedAt_polar hb φ (hr a m) hm''
  rw [hf, ← polar_eq_iff hb hm'' (hr c m')]
  exact ⟨(existsUnique_isCarriedAt φ _ rfl (fun _ ↦ rfl) m).unique h, fun e ↦ e ▸ h⟩

omit [CharZero k] [Algebra.Smooth k H] [Algebra.FiniteType k H] in
omit hb in
/-- **Base change of rows modulo the poles** along a map of families. -/
private theorem exists_polarRowsEquiv (φ : a ⟶ c) [Algebra a.base c.base]
    [IsScalarTower k a.base c.base] (hφ : φ.base.hom = IsScalarTower.toAlgHom k a.base c.base) :
    ∃ e : c.base ⊗[a.base] PolarRows d a ≃ₗ[c.base] PolarRows d c,
      ∀ s v, e (s ⊗ₜ (a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
        (s ⊗ₜ[k] (1 : P.C.A₀ ⧸ Ideal.span {P.h})) •
          (c.family.P₀.baseChangeHom (polarMod c)).mapRows (φ.map.hom₀.mapRows v) := by
  obtain ⟨f, hf⟩ := exists_modHom (d := d) φ
  let f' : AffineTorsor.Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k a.base c.base)
      (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
      (a.family.P₀.baseChange (polarMod a)) (c.family.P₀.baseChange (polarMod c)) :=
    ⟨f.toAlgHom, f.isEquivariant, hφ ▸ f.map_algebraMap⟩
  obtain ⟨e, he⟩ := f'.exists_rowsEquiv hd
  exact ⟨e, fun s v ↦ (he s _).trans (congrArg _ ((show _ = f.mapRows _ from rfl).trans (hf v)))⟩

omit [CharZero k] [Algebra.Smooth k H] [Algebra.FiniteType k H] in
omit hb in
/-- Base changes of rows modulo the poles are compatible. -/
private theorem polarRowsEquiv_rTensor {y : ChartFamily H P.C} {φ : a ⟶ c} {φ' : a ⟶ y} {χ : c ⟶ y}
    (hχ : φ ≫ χ = φ') [Algebra a.base c.base] [Algebra a.base y.base]
    [IsScalarTower k a.base c.base] [IsScalarTower k a.base y.base]
    (g : c.base →ₐ[a.base] y.base) (hg : χ.base.hom = g.restrictScalars k)
    {f : AffineTorsor.Hom
      (Algebra.TensorProduct.map χ.base.hom (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
      (c.family.P₀.baseChange (polarMod c)) (y.family.P₀.baseChange (polarMod y))}
    (hf : ∀ v : c.family.P₀.rows (fun i l ↦ antipode k (d l i)),
      f.mapRows ((c.family.P₀.baseChangeHom (polarMod c)).mapRows v) =
        (y.family.P₀.baseChangeHom (polarMod y)).mapRows (χ.map.hom₀.mapRows v))
    {e : c.base ⊗[a.base] PolarRows d a ≃ₗ[c.base] PolarRows d c}
    (he : ∀ s v, e (s ⊗ₜ (a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
      (s ⊗ₜ[k] (1 : P.C.A₀ ⧸ Ideal.span {P.h})) •
        (c.family.P₀.baseChangeHom (polarMod c)).mapRows (φ.map.hom₀.mapRows v))
    {e' : y.base ⊗[a.base] PolarRows d a ≃ₗ[y.base] PolarRows d y}
    (he' : ∀ s v, e' (s ⊗ₜ (a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
      (s ⊗ₜ[k] (1 : P.C.A₀ ⧸ Ideal.span {P.h})) •
        (y.family.P₀.baseChangeHom (polarMod y)).mapRows (φ'.map.hom₀.mapRows v))
    (t : c.base ⊗[a.base] PolarRows d a) :
    e' (g.toLinearMap.rTensor _ t) = f.mapRows (e t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul s w =>
    obtain ⟨v, rfl⟩ :=
      PolarLeg.surjective_mapRows P.h (a.family.P₀.baseChangeHom (polarMod a)) hd w
    subst hχ
    rw [LinearMap.rTensor_tmul]
    refine (he' (g s) v).trans ?_
    refine Eq.trans ?_ (congrArg f.mapRows (he s v)).symm
    refine Eq.trans ?_ ((f.mapRows_smul _ _).trans (congrArg _ (hf _))).symm
    refine congrArg₂ HSMul.hSMul ?_ (congrArg _ (Subtype.ext (funext fun _ ↦ rfl)))
    exact ((Algebra.TensorProduct.map_tmul _ _ s _).trans
      (congrArg (fun w : y.base ↦ w ⊗ₜ[k] (1 : P.C.A₀ ⧸ Ideal.span {P.h}))
        (DFunLike.congr_fun hg s))).symm

omit [CharZero k] [Algebra.Smooth k H] [Algebra.FiniteType k H] in
omit hb in
/-- The rows modulo the poles are a finite projective module over the parameters. -/
theorem finite_projective_polarRows [Module.Finite k (P.C.A₀ ⧸ Ideal.span {P.h})]
    (a : ChartFamily H P.C) :
    Module.Finite a.base (PolarRows d a) ∧ Module.Projective a.base (PolarRows d a) := by
  let T' := a.family.P₀.baseChange (polarMod a)
  have := T'.isScalarTower_rows (c := fun i l ↦ antipode k (d l i))
  have : Module.Finite (↑a.base ⊗[k] (P.C.A₀ ⧸ Ideal.span {P.h})) (PolarRows d a) :=
    T'.isTorsor.finite_equivariantRows hd
  have : Module.Projective (↑a.base ⊗[k] (P.C.A₀ ⧸ Ideal.span {P.h})) (PolarRows d a) :=
    T'.isTorsor.projective_equivariantRows hd
  exact ⟨Module.Finite.trans (↑a.base ⊗[k] (P.C.A₀ ⧸ Ideal.span {P.h})) _,
    ClassicalLanglands.Picard.projective_trans (B := ↑a.base ⊗[k] (P.C.A₀ ⧸ Ideal.span {P.h}))⟩

omit [Algebra.FiniteType k H] in
omit hb in
/-- **A base change of rows modulo the poles carrying the universal tensor is universal.** -/
private theorem existsUnique_polar_of_rowsEquiv {cl : ∀ a : ChartFamily H P.C,
      P.VertexDisplacement a .polar → PolarRows d a}
    (hnat : ∀ {a c : ChartFamily H P.C} (φ : a ⟶ c) (m : P.VertexDisplacement a .polar)
      (m' : P.VertexDisplacement c .polar)
      (f : AffineTorsor.Hom
        (Algebra.TensorProduct.map φ.base.hom (AlgHom.id k (P.C.A₀ ⧸ Ideal.span {P.h})))
        (a.family.P₀.baseChange (polarMod a)) (c.family.P₀.baseChange (polarMod c))),
      (∀ v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)),
        f.mapRows ((a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
          (c.family.P₀.baseChangeHom (polarMod c)).mapRows (φ.map.hom₀.mapRows v)) →
      (IsCarriedAt φ (𝟙 PoleVertex.polar) rfl m m' ↔ f.mapRows (cl a m) = cl c m'))
    {z : ChartFamily H P.C} (α : a ⟶ z) [Algebra a.base z.base] [IsScalarTower k a.base z.base]
    (hα : ∀ r, α.base.hom r = algebraMap a.base z.base r)
    {eS : z.base ⊗[a.base] PolarRows d a ≃ₗ[z.base] PolarRows d z}
    (heS : ∀ s v, eS (s ⊗ₜ (a.family.P₀.baseChangeHom (polarMod a)).mapRows v) =
      (s ⊗ₜ[k] (1 : P.C.A₀ ⧸ Ideal.span {P.h})) •
        (z.family.P₀.baseChangeHom (polarMod z)).mapRows (α.map.hom₀.mapRows v))
    {u : z.base ⊗[a.base] PolarRows d a}
    (hu : ∀ (T : Type u) [CommRing T] [Algebra a.base T] (t : T ⊗[a.base] PolarRows d a),
      ∃! g : z.base →ₐ[a.base] T, g.toLinearMap.rTensor _ u = t)
    {Au : P.Connection IsPolarVertex.{u}.ι z} {mu : P.VertexDisplacement z .polar}
    (hAu : Au.disp ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩ = mu) (hmu : cl z mu = eS u)
    (y : PolarFamily H P) (α' : a ⟶ y.family) :
    ∃! β : (⟨z, Au⟩ : PolarFamily H P) ⟶ y, α ≫ β.map = α' := by
  let _ : Algebra a.base y.family.base := α'.base.hom.toRingHom.toAlgebra
  have : IsScalarTower k a.base y.family.base :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (α'.base.hom.commutes r).symm
  obtain ⟨ey, hey⟩ := exists_polarRowsEquiv hd α' rfl
  let J₀ : IsPolarVertex.{u}.FullSubcategory := ⟨.polar, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have key : ∀ (g : z.base →ₐ[a.base] y.family.base) (χ : z ⟶ y.family),
      α ≫ χ = α' → χ.base.hom = g.restrictScalars k →
        (Connection.IsPushforward χ Au y.conn ↔
          g.toLinearMap.rTensor _ u = ey.symm (cl _ (y.conn.disp J₀))) := by
    intro g χ hχ hg
    obtain ⟨fχ, hfχ⟩ := exists_modHom (d := d) χ
    have e₂ : ey (g.toLinearMap.rTensor _ u) = fχ.mapRows (cl z mu) :=
      (polarRowsEquiv_rTensor hd hχ g hg hfχ heS hey u).trans (congrArg fχ.mapRows hmu.symm)
    have e₃ := hnat χ mu (y.conn.disp J₀) fχ hfχ
    exact (isPushforward_polar_iff hAu).trans
      (Iff.trans ⟨fun hp ↦ e₂.trans (e₃.1 hp), fun e ↦ e₃.2 (e₂.symm.trans e)⟩
        (LinearEquiv.eq_symm_apply ey).symm)
  obtain ⟨g, hg, huniq⟩ := hu y.family.base (ey.symm (cl _ (y.conn.disp J₀)))
  obtain ⟨χ, ⟨hχb, hχ⟩, hχu⟩ := existsUnique_lift_comp (H := H) α
    (CommAlgCat.ofHom (g.restrictScalars k)) α'
    (CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ((congrArg g (hα r)).trans (g.commutes r)).symm))
  have hp := (key g χ hχ (congrArg CommAlgCat.Hom.hom hχb)).2 hg
  refine ⟨⟨χ, hp⟩, hχ, fun β hβ ↦ ConnectionFamily.hom_ext (hχu β.map ⟨?_, hβ⟩)⟩
  let g' : z.base →ₐ[a.base] y.family.base :=
    { β.map.base.hom.toRingHom with
      commutes' := fun r ↦ (congrArg β.map.base.hom (hα r).symm).trans (DFunLike.congr_fun
        (congrArg (fun q : a ⟶ y.family ↦ q.base.hom) hβ) r) }
  obtain rfl := huniq g' ((key g' β.map hβ rfl).1 β.isPushforward)
  rfl

omit hb hd in
/-- **The universal polar part.** -/
theorem exists_universal_polarFamily [Module.Finite k (P.C.A₀ ⧸ Ideal.span {P.h})]
    (a : ChartFamily H P.C) :
    ∃ (x : PolarFamily H P) (α : a ⟶ x.family), α.base.hom.toRingHom.Smooth ∧
      ∀ (y : PolarFamily H P) (α' : a ⟶ y.family), ∃! β : x ⟶ y, α ≫ β.map = α' := by
  let B := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) B).transpose_antipode
  obtain ⟨cl, hcl, hnat⟩ := exists_polarClass (P := P)
    (FDComod.coact_basis (adjointComodule k H) B) hc
  obtain ⟨_, _⟩ := finite_projective_polarRows hc a
  let M := PolarRows (FDComod.coeff (adjointComodule k H) B) a
  let f : ↑a.base →ₐ[k] SymmetricAlgebra a.base (Module.Dual a.base M) :=
    IsScalarTower.toAlgHom k a.base _
  obtain ⟨TS, ⟨hS⟩⟩ := a.family.exists_hom f
  let z : ChartFamily H P.C := ⟨CommAlgCat.of k
    (SymmetricAlgebra a.base (Module.Dual a.base M)), TS⟩
  let α : a ⟶ z := ⟨CommAlgCat.ofHom f, hS⟩
  let _ : Algebra a.base z.base :=
    inferInstanceAs (Algebra a.base (SymmetricAlgebra a.base (Module.Dual a.base M)))
  have : IsScalarTower k a.base z.base :=
    inferInstanceAs (IsScalarTower k a.base (SymmetricAlgebra a.base (Module.Dual a.base M)))
  obtain ⟨eS, heS⟩ := exists_polarRowsEquiv hc α rfl
  obtain ⟨u, hu⟩ := SymmetricAlgebra.exists_universal_tensor a.base M
  obtain ⟨mu, hmu⟩ := (hcl z).2 (eS u)
  obtain ⟨Au, hAu⟩ := exists_polarConnection mu
  exact ⟨⟨z, Au⟩, α,
    RingHom.smooth_algebraMap.2 (SymmetricAlgebra.smooth (R := a.base) (M := Module.Dual a.base M)),
    fun y α' ↦ existsUnique_polar_of_rowsEquiv hc hnat α (fun _ ↦ rfl) heS hu hAu hmu y α'⟩

end LanglandsSpectral.PoleChart

end
