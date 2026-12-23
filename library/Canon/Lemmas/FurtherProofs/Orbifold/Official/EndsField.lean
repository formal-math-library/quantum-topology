/-
The almost complex structure of a bifold with cylindrical ends as a self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinear
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldForm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingField
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RegularForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticForms

/-!
# Almost complex structures over a bifold with ends

An orthogonal almost complex structure over a bifold of dimension four with cylindrical ends, which
is given on the ends by unit vector fields of the slices, is a smooth self-dual two-form of length
one over the orbifold with its ends.  Its actions on one-forms and on pairs of a section and a
self-dual two-form are the products with this two-form.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds.HasFields`: almost complex structures which are
  given by vector fields on the ends.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.readPair`: pairs of a section and a self-dual
  two-form on the bifold over the orbifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsFormOf`: almost complex structures as
  self-dual two-forms.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isFormOf`: **the two-form.**
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set InstantonWeb
open FarTopology.Excision (ComplexField OrbifoldField selfDual)
open GaugeAnalysis.ComplexField (isOneForm_oneFormI)
open FurtherProofs.InstantonKnot (fieldForm formMap formMap_apply formProduct formProduct_apply
  imaginaryPart mul_productMatrix productMatrix sum_smul_sum_smul toForm_imaginaryPart
  valueTurn_mul_productMatrix valueTurn_mul_transpose)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {R : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- On the ends the almost complex structure `J` takes `∂/∂t` to the vector fields `ξ`. -/
def HasFields (D : BifoldEnds g P N ε ρ) (J : ComplexField g)
    (ξ : ∀ e, OrbifoldField (N e).metric) : Prop :=
  ∀ e i t, ρ e < ε e * t → ∀ x ∈ (N e).atlas.domain i,
    J.toFun (D.index e i) (timeCons t x) 0 0 = 0 ∧
      ∀ k : Fin 3, J.toFun (D.index e i) (timeCons t x) k.succ 0 = (ξ e).toFun i x k

/-- Products with self-dual two-forms in other frames and fibres. -/
theorem formMap_formProduct {B : Matrix (Fin 4) (Fin 4) ℝ}
    {w w' : PiLp 2 fun _ : Fin 4 => ℝ} (h : B * productMatrix w = productMatrix w' * B)
    (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : FormSpace) :
    formMap B L (-formProduct ℍ[ℝ] w a) = -formProduct ℍ[ℝ] w' (formMap B L a) := by
  refine PiLp.ext fun i => ?_
  simp only [formMap_apply, formProduct_apply, PiLp.neg_apply, map_neg, map_sum, map_smul,
    sum_smul_sum_smul, h]

private theorem neg_sum_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {a : Fin 4 → ℝ}
    {x : Fin 3 → ℝ} (h0 : a 0 = 0) (h : ∀ k : Fin 3, a k.succ = x k) (v : Fin 4 → V) :
    -∑ i, a i • v i = -∑ k, x k • v k.succ := by
  rw [Fin.sum_univ_succ, h0, zero_smul, zero_add]
  simp only [h]

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

/-- A pair of a section and a self-dual two-form on the bifold over the orbifold.  The two-form is
given by its components with one time index. -/
def readPair (v : FrameZeroForm A × FrameTwoForm A) : Bifold A → FormSpace :=
  m.readValue (-v.1, (2 : ℝ)⁻¹ • v.2)

/-- The two-form in the frames of the orbifold with its ends. -/
private theorem exists_fieldForm (J : ComplexField g) :
    ∃ w : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ,
      ((MetricBundle.trivial m.frame ℝ).values.IsSmooth fun x => fieldForm (w x)) ∧
      ∀ x, ‖w x‖ = 1 ∧ (∀ u : FrameOneForm A, m.read (J.oneFormI u) x =
        -formProduct ℍ[ℝ] (fieldForm (w x)) (m.read u x)) ∧
      ∀ v : FrameZeroForm A × FrameTwoForm A,
        (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) →
          m.readPair (J.valueI v) x =
            -formProduct ℍ[ℝ] (fieldForm (w x)) (m.readPair v x) := by
  obtain ⟨w, hw, h1⟩ := Official.exists_fieldForm ho hA J
  have hB (x : Bifold A) := m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)
  have h2 (x : Bifold A) : ∃ w' : PiLp 2 fun _ : Fin 3 => ℝ,
      fieldForm w' = WithLp.toLp 2 (valueTurn (m.matrix x) *ᵥ fieldForm (w x)) := by
    refine ⟨WithLp.toLp 2 fun i => (valueTurn (m.matrix x) *ᵥ fieldForm (w x)) i.succ, ?_⟩
    refine PiLp.ext fun i => Fin.cases ?_ (fun i => rfl) i
    have h3 : fieldForm (w x) 0 = 0 := rfl
    show 0 = (valueTurn (m.matrix x) *ᵥ fieldForm (w x)) 0
    simp [valueTurn, Matrix.mulVec, dotProduct, Pi.single_apply, h3]
  choose w' hw' using h2
  refine ⟨w', ?_, fun x => ⟨?_, fun u => ?_, fun v hv => ?_⟩⟩
  · have h3 := m.isBundleMap.isSmooth_valueTurn (fun x _ => hB x) rfl hw
    exact (congrArg (MetricBundle.trivial m.frame ℝ).values.IsSmooth (funext hw')).mpr h3
  · have h3 (v : PiLp 2 fun _ : Fin 3 => ℝ) : ‖v‖ ^ 2 = fieldForm v ⬝ᵥ fieldForm v := by
      have h4 : fieldForm v 0 = 0 := rfl
      rw [PiLp.norm_sq_eq_of_L2, dotProduct, Fin.sum_univ_succ (n := 3), h4, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ => (sq_abs _).trans (sq _)
    refine ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_).trans (h1 x).1
    rw [h3, h3, hw', WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      mul_eq_one_comm.1 (valueTurn_mul_transpose (hB x)), Matrix.vecMul_one]
  · have h3 : m.matrix x * productMatrix (fieldForm (w x)) =
        productMatrix (fieldForm (w' x)) * m.matrix x := by
      rw [hw']
      exact mul_productMatrix (hB x) _
    exact (congrArg _ ((h1 x).2.1 u)).trans (formMap_formProduct h3 _ _)
  · have h3 : valueTurn (m.matrix x) * productMatrix (fieldForm (w x)) =
        productMatrix (fieldForm (w' x)) * valueTurn (m.matrix x) := by
      rw [hw']
      exact valueTurn_mul_productMatrix (hB x) _
    have h4 (v : FrameZeroForm A × FrameTwoForm A) : m.readPair v x = formMap
        (valueTurn (m.matrix x)) (m.turn x).symm (toValue g hA (v.1, (2 : ℝ)⁻¹ • v.2) x) := by
      rw [readPair, readValue, neg_neg]
    rw [h4, h4, (h1 x).2.2 v hv]
    exact formMap_formProduct h3 _ _

/-- The self-dual two-form `w` over the orbifold is the almost complex structure `J`, which is given
by the vector fields `ξ` on the ends: the actions of `J` are the products with `w`. -/
structure IsFormOf [MeasurableSpace W] [BorelSpace W] (J : ComplexField g)
    (ξ : ∀ e, OrbifoldField (N e).metric) (w : m.bundle.TwoForm) : Prop where
  isSmooth : (MetricBundle.trivial m.frame ℝ).values.IsSmooth fun x => fieldForm (w.toFun x)
  isAtEnds : m.ends.IsAtEnds (fun e => BifoldSlice.unitForm (ξ e) (S e)) w
  read_oneFormI (u : FrameOneForm A) (x : Bifold A) :
    m.read (J.oneFormI u) x = -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (m.read u x)
  readPair_valueI (v : FrameZeroForm A × FrameTwoForm A) :
    (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) → ∀ x,
      m.readPair (J.valueI v) x = -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (m.readPair v x)

variable {J : ComplexField g} {ξ : ∀ e, OrbifoldField (N e).metric} (h : D.HasFields J ξ)
include h

/-- The time component of the image of a one-form on an end. -/
private theorem read_oneFormI_zero {b : FrameOneForm A} (hb : P.IsOneForm b) {e : κ}
    {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) (ht : ρ e < ε e * D.time δ e p.1) :
    m.read (J.oneFormI b) ((m.ends.endAt e).map p) 0 = -∑ j, fieldValue (N e).convex_domain (ξ e)
      p.2 j • m.read b ((m.ends.endAt e).map p) j.succ := by
  set t := D.time δ e p.1
  have h1 := congrArg (fun a : FormSpace => a 0)
    (m.formMap_toForm e p (isOneForm_oneFormI J hb) hp)
  have h2 (j : Fin 3) := congrArg (fun a : FormSpace => a j.succ) (m.formMap_toForm e p hb hp)
  have h3 := congrArg (fun a => a.fst) (toPair_pairI (N e).convex_domain (ξ e)
    (0, slicePart (D.index e) b t) p.2)
  refine h1.trans ((congrArg spinValue ?_).trans (h3.trans ?_))
  · let y : Over (N e).atlas := lift p.2
    have h4 := h e y.index t ht _ y.coord_mem
    exact neg_sum_smul_eq (a := fun ν => J.toFun (D.index e y.index) (timeCons t y.coord) ν 0)
      h4.1 h4.2 _
  · exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => congrArg _ (h2 j).symm)

/-- The two-form at the regular points of an end. -/
private theorem eq_neg_fieldValue {w : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : ∀ x (u : FrameOneForm A),
      m.read (J.oneFormI u) x = -formProduct ℍ[ℝ] (fieldForm (w x)) (m.read u x)) {e : κ}
    {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) (ht : ρ e < ε e * D.time δ e p.1)
    (hr : (lift ((m.ends.endAt e).map p) : Over A) ∈ regular) :
    w ((m.ends.endAt e).map p) = -WithLp.toLp 2 (fieldValue (N e).convex_domain (ξ e) p.2) := by
  set x := (m.ends.endAt e).map p
  refine PiLp.ext fun j => ?_
  set q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  obtain ⟨b, hb, h1⟩ : ∃ b, P.IsOneForm b ∧ m.read b x =
      WithLp.toLp 2 fun i => if i = j.succ then q else 0 := by
    obtain ⟨s, hs, h1⟩ := m.bundle.imaginaryForms.exists_read_eventuallyEq hr
      (m.frame.cover.mem_source_index _) (m.bundle.imaginaryForms.cover.turn _ (lift x)
        (imaginaryPart (WithLp.toLp 2 fun i => if i = j.succ then q else 0)))
    obtain ⟨b, hb, h2⟩ := m.exists_read_eq (QuaternionBundle.isConnection_toForm hs)
    have h3 := (m.bundle.imaginaryForms.cover.turn _ (lift x)).injective h1.self_of_nhds
    rw [Function.comp_apply, proj_lift] at h3
    refine ⟨b, hb, (congrFun h2 x).trans ((congrArg _ h3).trans (toForm_imaginaryPart fun i => ?_))⟩
    by_cases hi : i = j.succ <;> simp [hi, q]
  have h2 := (congrArg (fun a : FormSpace => a 0) (hw x b)).symm.trans
    (m.read_oneFormI_zero h hb hp ht)
  rw [PiLp.neg_apply, neg_inj, formProduct_apply, h1] at h2
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.succ_inj] at h2
  have h3 := smul_left_injective ℝ (fun h => one_ne_zero (congrArg QuaternionAlgebra.imI h) :
    q ≠ 0) h2
  rw [productMatrix_fieldForm] at h3
  refine neg_eq_iff_eq_neg.1 (Eq.trans ?_ h3)
  fin_cases j <;> rfl

variable [MeasurableSpace W] [BorelSpace W]

/-- **The two-form of an almost complex structure** over a bifold with ends. -/
theorem exists_isFormOf : ∃ w : m.bundle.TwoForm, m.IsFormOf J ξ w := by
  obtain ⟨w, hw, h1⟩ := m.exists_fieldForm J
  have h2 (e : κ) (p : ℝ × (N e).Slice) (hp : |δ| < ε e * p.1) :
      w ((m.ends.endAt e).map p) = (BifoldSlice.unitForm (ξ e) (S e)).toFun p.2 := by
    refine (BifoldSlice.isSmooth_unitForm (ξ e) (S e)).eq_toFun (m.ends.endAt e) (abs_nonneg δ) hw
      (fun q hq hr => ?_) hp
    refine (m.eq_neg_fieldValue h (fun x => (h1 x).2.1) ((abs_nonneg δ).trans_lt hq) ?_ hr).trans
      (BifoldSlice.toFun_unitForm (ξ e) (S e) q.2).symm
    rw [D.sign_mul_time]
    linarith [neg_abs_le δ]
  obtain ⟨w, rfl, h3⟩ := m.ends.exists_isAtEnds hw (fun x => (h1 x).1) ⟨|δ|, h2⟩
  exact ⟨w, hw, h3, fun u x => (h1 x).2.1 u, fun v hv x => (h1 x).2.2 v hv⟩

end Model

end FurtherProofs.Orbifold.Official.BifoldEnds
