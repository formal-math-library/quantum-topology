/-
Orientations which belong to a two-form, along isometries and isomorphisms of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.CobordismSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedLabels

/-!
# Two-forms under isometries and isomorphisms of bundles

A family of equations over a four-orbifold with ends is carried to another orbifold by an isometry,
and there to an isomorphic bundle.  The ends keep their slices up to isomorphisms of the bundles.
Orientations which belong to a two-form are carried to those which belong to the two-form which
corresponds.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.trans`: families which correspond
  twice.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isOrientedBy_signs`: **the orientations**.
-/

open scoped Manifold Quaternion ENNReal
open Filter Manifold MeasureTheory Set

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Pieces fieldForm formMap formMap_apply imaginaryProduct
  mul_productMatrix productMatrix sum_smul_sum_smul toForm toForm_imaginaryProduct
  valueTurn_mul_productMatrix)
open PropertyP (FormSpace valueTurn)

/-- Pieces which are carried over twice. -/
private theorem isCarried_prodCongr_trans {E F E₁ F₁ G H G₁ H₁ K L K₁ L₁ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
    {P : Pieces E F (E × E₁) (F × F₁)} {Q : Pieces G H (G × G₁) (H × H₁)}
    {R : Pieces K L (K × K₁) (L × L₁)} {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H}
    {a₁ : E₁ ≃L[ℝ] G₁} {b₁ : F₁ ≃L[ℝ] H₁} {c : G ≃L[ℝ] K} {d : H ≃L[ℝ] L} {c₁ : G₁ ≃L[ℝ] K₁}
    {d₁ : H₁ ≃L[ℝ] L₁} (h : P.IsCarried Q a b (a.prodCongr a₁) (b.prodCongr b₁))
    (h' : Q.IsCarried R c d (c.prodCongr c₁) (d.prodCongr d₁)) :
    P.IsCarried R (a.trans c) (b.trans d) ((a.trans c).prodCongr (a₁.trans c₁))
      ((b.trans d).prodCongr (b₁.trans d₁)) where
  cut u := (h'.cut (a u)).trans (congrArg (c.prodCongr c₁) (h.cut u))
  cutF u := (h'.cutF (b u)).trans (congrArg (d.prodCongr d₁) (h.cutF u))
  glue u := (h'.glue (a.prodCongr a₁ u)).trans (congrArg c (h.glue u))
  glueF u := (h'.glueF (b.prodCongr b₁ u)).trans (congrArg d (h.glueF u))

namespace QuaternionBundle.Ends.IsMatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M' : Type*} [TopologicalSpace M']
  [OrbifoldSpace I' M'] [MeasurableSpace M'] [BorelSpace M'] [T2Space M'] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] {M'' : Type*} [TopologicalSpace M''] [OrbifoldSpace I'' M'']
  [MeasurableSpace M''] [BorelSpace M''] [T2Space M''] {T : MetricFrame I M 4}
  {T' : MetricFrame I' M' 4} {T'' : MetricFrame I'' M'' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E₀ : Type*} [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*}
  {S S' S'' : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {W : F.Ends S ε} {W' : F'.Ends S' ε} {W'' : F''.Ends S'' ε} {P : Family F Λ} {P' : Family F' Λ}
  {P'' : Family F'' Λ} {φ : (M → FormSpace) → M' → FormSpace}
  {φ' : (M' → FormSpace) → M'' → FormSpace}
  {a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets}
  {a' : F'.imaginaryForms.jets ≃L[ℝ] F''.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
  {b' : Lp (ImaginaryForm 4) 2 T'.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume}
  {c : ∀ k, (S k).CriticalClass → (S' k).CriticalClass}
  {c' : ∀ k, (S' k).CriticalClass → (S'' k).CriticalClass}
  {G : ∀ k, {B // (S k).term.IsCritical B} → {B // (S' k).term.IsCritical B}}
  {G' : ∀ k, {B // (S' k).term.IsCritical B} → {B // (S'' k).term.IsCritical B}}
  {a₀ : ∀ k, (S k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      (S' k).bundle.cylinder.imaginaryForms.jets}
  {a₀' : ∀ k, (S' k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      (S'' k).bundle.cylinder.imaginaryForms.jets}
  {b₀ : ∀ k, Lp (ImaginaryForm 4) 2 (S k).frame.cylinder.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2
      (S' k).frame.cylinder.volume}
  {b₀' : ∀ k, Lp (ImaginaryForm 4) 2 (S' k).frame.cylinder.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2
      (S'' k).frame.cylinder.volume}

/-- **Families which correspond twice.** -/
theorem trans (h : IsMatching W W' P P' φ a b c G a₀ b₀)
    (h' : IsMatching W' W'' P' P'' φ' a' b' c' G' a₀' b₀') :
    IsMatching W W'' P P'' (φ' ∘ φ) (a.trans a') (b.trans b') (fun k => c' k ∘ c k)
      (fun k => G' k ∘ G k) (fun k => (a₀ k).trans (a₀' k)) fun k => (b₀ k).trans (b₀' k) where
  exists_sectionDist_le := by
    obtain ⟨C, hC⟩ := h.exists_sectionDist_le
    obtain ⟨C', hC'⟩ := h'.exists_sectionDist_le
    refine ⟨C' * C, fun A B => (hC' _ _).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC A B) _
  isField hA := h'.isField (h.isField hA)
  mem_withLimits hA := h'.mem_withLimits (h.mem_withLimits hA)
  mem_near hA := h'.mem_near (h.mem_near hA)
  mk_apply k B := (h'.mk_apply k _).trans (congrArg (c' k) (h.mk_apply k B))
  fieldOperator_apply z L := (h'.fieldOperator_apply (z.1, φ z.2) (a L)).trans
    (congrArg b' (h.fieldOperator_apply z L))
  exists_boundedGaugeGroup g := by
    obtain ⟨g', h1, h2, h3⟩ := h.exists_boundedGaugeGroup g
    obtain ⟨g'', h1', h2', h3'⟩ := h'.exists_boundedGaugeGroup g'
    exact ⟨g'', fun A => (congrArg φ' (h1 A)).trans (h1' _), fun L => (h2' _).trans
      (congrArg a' (h2 L)), fun f => (h3' _).trans (congrArg b' (h3 f))⟩
  eventually_isCarried k := by
    filter_upwards [h.eventually_isCarried k, h'.eventually_isCarried k] with r h1 h2
    exact isCarried_prodCongr_trans h1 h2

theorem signs_trans (h : IsMatching W W' P P' φ a b c G a₀ b₀)
    (h' : IsMatching W' W'' P' P'' φ' a' b' c' G' a₀' b₀')
    (o : ∀ x, P''.Signs (W''.withLimits x)) :
    (h.trans h').signs o = h.signs (h'.signs o) := rfl

private theorem signs_eq (h : IsMatching W W' P P' φ a b c G a₀ b₀)
    {H : ∀ k, {B // (S k).term.IsCritical B} → {B // (S' k).term.IsCritical B}}
    {a₁ : ∀ k, (S k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      (S' k).bundle.cylinder.imaginaryForms.jets}
    {b₁ : ∀ k, Lp (ImaginaryForm 4) 2 (S k).frame.cylinder.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2
      (S' k).frame.cylinder.volume} (h' : IsMatching W W' P P' φ a b c H a₁ b₁)
    (o : ∀ x, P'.Signs (W'.withLimits x)) : h.signs o = h'.signs o := rfl

end QuaternionBundle.Ends.IsMatching

/-- Linear maps of one-forms commute with products if their matrices do so. -/
private theorem apply_imaginaryProduct {A : Matrix (Fin 4) (Fin 4) ℝ}
    {w w' : PiLp 2 fun _ : Fin 4 => ℝ} (h : productMatrix w' * A = A * productMatrix w)
    {u : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {v : ImaginaryForm 4 → ImaginaryForm 4}
    (hv : ∀ a, toForm (v a) = formMap A u (toForm a)) (a : ImaginaryForm 4) :
    v (imaginaryProduct w a) = imaginaryProduct w' (v a) := by
  refine toForm.injective (PiLp.ext fun i => ?_)
  have h1 (B : Matrix (Fin 4) (Fin 4) ℝ) := sum_smul_sum_smul B (a := fun l => u (toForm a l))
  rw [hv, toForm_imaginaryProduct, toForm_imaginaryProduct, hv]
  simp only [formMap_apply, InstantonKnot.formProduct_apply, map_sum, map_smul, h1, h]

/-- The product with a two-form in a turned frame, on the values. -/
private theorem productMatrix_mul_valueTurn {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {w w' : Fin 4 → ℝ}
    (h : productMatrix w' * R = R * productMatrix w) :
    productMatrix w' * valueTurn R = valueTurn R * productMatrix w := by
  have h1 : productMatrix w' = productMatrix ((valueTurn R).mulVec w) := by
    have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2
    have h3 : IsUnit R.det := h2 ▸ isUnit_one
    rw [← Matrix.mul_nonsing_inv_cancel_right R (productMatrix w') h3, h, mul_productMatrix hR,
      Matrix.mul_nonsing_inv_cancel_right _ _ h3]
  rw [h1, valueTurn_mul_productMatrix hR]

section Structures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [T2Space N] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : QuaternionBundle T} {F₁ F' : QuaternionBundle T'} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P₁ : Family F₁ Λ} {P' : Family F' Λ}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h₁ : F₁.IsEquivalence F j U K} {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d : N → FormSpace}
  {h₂ : F₁.IsTurn F' V d} (hP : h₁.IsImage (P.problem fun _ _ => ()) (P₁.problem fun _ _ => ()))
  (hP' : h₂.IsImage (P'.problem fun _ _ => ()) (P₁.problem fun _ _ => ())) {w : F.TwoForm}
  {w' : F'.TwoForm} (hw : ∀ᵐ y ∂T'.volume, productMatrix (fieldForm (w'.toFun y)) * h₁.matrix y =
    h₁.matrix y * productMatrix (fieldForm (w.toFun (j y))))
include hw

/-- The complex structures of the one-forms of class `L²_1` correspond. -/
private theorem jets_jetStructure (L : F'.imaginaryForms.jets) :
    (hP'.transfer.jets.trans hP.ofFamilies.jets.symm) (w'.jetStructure L) =
      w.jetStructure ((hP'.transfer.jets.trans hP.ofFamilies.jets.symm) L) := by
  refine hP.ofFamilies.jets.symm_apply_eq.2 (F₁.imaginaryForms.injective_jetValue (Lp.ext ?_))
  obtain ⟨L', hL'⟩ : ∃ L' : F.imaginaryForms.jets, hP.ofFamilies.jets L' = hP'.transfer.jets L :=
    hP.ofFamilies.jets.surjective _
  have h0 : (hP'.transfer.jets.trans hP.ofFamilies.jets.symm) L = L' :=
    hP.ofFamilies.jets.symm_apply_eq.2 hL'.symm
  have h3 := w.coeFn_lpStructure (F.imaginaryForms.jetValue L')
  rw [← w.jetValue_jetStructure] at h3
  have h4 := w'.coeFn_lpStructure (F'.imaginaryForms.jetValue L)
  rw [← w'.jetValue_jetStructure] at h4
  rw [h0]
  filter_upwards [h₂.exists_jetEquiv.choose_spec.2 (w'.jetStructure L),
    h₂.exists_jetEquiv.choose_spec.2 L, h4, (h₁.ae_iff _).2 h3, hw,
    hP.jetValue_jets P.continuous_metric P₁.continuous_metric (w.jetStructure L'),
    hP.jetValue_jets P.continuous_metric P₁.continuous_metric L'] with y e1 e2 e3 e4 e5 e6 e7
  refine (e1.trans ?_).trans e6.symm
  rw [e3, e4, map_neg, map_neg, h₂.variation_imaginaryProduct,
    apply_imaginaryProduct e5 (h₁.toForm_variation y)]
  refine congrArg (fun a => -imaginaryProduct (fieldForm (w'.toFun y)) a) ?_
  exact e2.symm.trans ((congrArg (fun L => F₁.imaginaryForms.jetValue L y) hL'.symm).trans e7)

/-- The complex structures of the square integrable forms correspond, if the frames of the metrics
do so in the same way as the given ones. -/
private theorem values_lpStructure (l : Λ)
    (hl : ∀ᵐ y ∂T'.volume, h₁.turn (P₁.metric l) (P.metric l) y = h₁.matrix y)
    (f : Lp (ImaginaryForm 4) 2 T'.volume) :
    ((hP'.transfer.values l).trans (hP.ofFamilies.values l).symm) (w'.lpStructure f) =
      w.lpStructure (((hP'.transfer.values l).trans (hP.ofFamilies.values l).symm) f) := by
  refine (hP.ofFamilies.values l).symm_apply_eq.2 (Lp.ext ?_)
  obtain ⟨f', hf'⟩ := (hP.ofFamilies.values l).surjective (hP'.transfer.values l f)
  have h0 : ((hP'.transfer.values l).trans (hP.ofFamilies.values l).symm) f = f' :=
    (hP.ofFamilies.values l).symm_apply_eq.2 hf'.symm
  rw [h0]
  filter_upwards [h₂.exists_lpEquiv.choose_spec (w'.lpStructure f),
    h₂.exists_lpEquiv.choose_spec f, w'.coeFn_lpStructure f,
    (h₁.ae_iff _).2 (w.coeFn_lpStructure f'), hw,
    hP.coeFn_values P.continuous_metric P₁.continuous_metric l (w.lpStructure f'),
    hP.coeFn_values P.continuous_metric P₁.continuous_metric l f', hl]
    with y e1 e2 e3 e4 e5 e6 e7 e8
  refine (e1.trans ?_).trans e6.symm
  have hR : h₁.matrix y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := e8 ▸ hP.turn_mem l y
  rw [e3, e4, map_neg, map_neg, h₂.variation_imaginaryProduct,
    apply_imaginaryProduct (v := hP.value l y) (productMatrix_mul_valueTurn hR e5)
      fun a => e8 ▸ hP.toForm_value l y a]
  refine congrArg (fun a => -imaginaryProduct (fieldForm (w'.toFun y)) a) ?_
  have e9 := congrArg (fun f : Lp (ImaginaryForm 4) 2 T'.volume => f y) hf'.symm
  exact e2.symm.trans (e9.trans e7)

end Structures

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [SigmaCompactSpace N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F₁ F' : QuaternionBundle T'} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {P₁ : Family F₁ Λ} {P' : Family F' Λ}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h₁ : F₁.IsEquivalence F j U K} {V₁ : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d₁ : N → FormSpace}
  {h₂ : F₁.IsTurn F' V₁ d₁}
  (hP : h₁.IsImage (P.problem fun _ _ => ()) (P₁.problem fun _ _ => ()))
  (hP' : h₂.IsImage (P'.problem fun _ _ => ()) (P₁.problem fun _ _ => ()))
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {S : κ → SliceDatum J} {ε : κ → ℝ} {B : ∀ k, QuaternionBundle (S k).frame}
  {Q : ∀ k, SliceTerm (B k)} {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {W : F.Ends (fun k => (S k).withBundle (B k) (Q k)) ε}
  {W₁ : F₁.Ends (fun k => (S k).withBundle (B k) (Q k)) ε} {W' : F'.Ends S ε} {R R' : ℝ}
  (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (b k))
  (hQ : ∀ k A, (S k).bundle.IsConnection A →
    (Q k).function ((hV k).carry A) = (S k).term.function A)

/-- **Orientations which belong to a two-form** correspond along equivalences of orbifolds and
isomorphisms of bundles. -/
theorem IsTurn.isOrientedBy_signs (hW : W₁.IsCarried W' V₁ V R)
    (hj : ∀ k t y, R' < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hl : ∀ l l' x, OrbifoldSpace.lift (I := I') x ∈ OrbifoldSpace.regular →
      h₁.turn (P₁.metric l) (P.metric l) x = h₁.turn (P₁.metric l') (P.metric l') x)
    (hPW : P.IsCylindrical W) (hPW' : P'.IsCylindrical W') {l₀ : Λ}
    (hl₀ : ∀ x, (P.metric l₀).toFun x = 1) (hl₀' : ∀ x, (P'.metric l₀).toFun x = 1)
    {D : ∀ k, (S k).NormalSigns} {D' : ∀ k, ((S k).withBundle (B k) (Q k)).NormalSigns}
    (hD : ∀ k, (hV k).CarriesNormalSigns (hQ k) (D k) (D' k)) {r : κ → ℕ} {w : F.TwoForm}
    {w' : F'.TwoForm} (hw : ∀ᵐ y ∂T'.volume, productMatrix (fieldForm (w'.toFun y)) * h₁.matrix y =
      h₁.matrix y * productMatrix (fieldForm (w.toFun (j y))))
    (hS : ∀ k, (S k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    (hwW : W'.IsAtEnds (fun k => (D k).unitForm) w')
    {σ : ∀ x, P.Signs (W.withLimits x)} {δ : ∀ k, (S k).CriticalClass → ZMod 2}
    {o : ∀ k, (S k).Signs} (hσ : W'.IsCoherent r δ o P' ((IsTurn.isMatching_carry hV hQ hW hP'
      0).signs ((hP.isMatching_symm (W := W) (W' := W₁) hj hl 0).signs σ)))
    (hD₀ : ∀ k, (D k).Gives (δ k) (o k)) (hσw : W.IsOrientedBy D' r w σ) : W'.IsOrientedBy D r w'
      ((IsTurn.isMatching_carry hV hQ hW hP' 0).signs
        ((hP.isMatching_symm (W := W) (W' := W₁) hj hl 0).signs σ)) := by
  choose Ψ h1 h2 h3 hD using hD
  have e1 : (fun k => ⇑(Ψ k).critical) = fun k => id ∘ (hV k).critical (hQ k) :=
    funext fun k => funext fun B => Subtype.ext (h3 k B)
  have e2 : (fun k => (Ψ k).jets) = fun k => (((hV k).isImage_family (hQ k) (Λ := Unit)
      (f := fun _ _ => ()) (f' := fun _ _ => ()) fun _ _ => rfl).transfer.jets).trans
        (.refl ℝ _) := funext fun k => h1 k
  have e3 : (fun k => (Ψ k).values) = fun k => (((hV k).isImage_family (hQ k) (Λ := Unit)
      (f := fun _ _ => ()) (f' := fun _ _ => ()) fun _ _ => rfl).transfer.values ()).trans
        (.refl ℝ _) := funext fun k => h2 k
  have hmc := (IsTurn.isMatching_carry hV hQ hW hP' 0).trans
    (hP.isMatching_symm (W := W) (W' := W₁) hj hl 0)
  have hm : Ends.IsMatching W' W P' P (h₁.carry.symm ∘ h₂.carry)
      (hP'.transfer.jets.trans hP.ofFamilies.jets.symm)
      ((hP'.transfer.values 0).trans (hP.ofFamilies.values 0).symm)
      (fun k => id ∘ (hV k).classes (hQ k)) (fun k => (Ψ k).critical)
      (fun k => (Ψ k).jets) fun k => (Ψ k).values := by
    rw [e1, e2, e3]
    exact hmc
  have hs := (hm.signs_eq hmc σ).trans ((IsTurn.isMatching_carry hV hQ hW hP'
    0).signs_trans (hP.isMatching_symm (W := W) (W' := W₁) hj hl 0) σ)
  rw [← hs] at hσ ⊢
  refine hm.isOrientedBy hPW' hPW hD hS hr hwW (jets_jetStructure hP hP' hw)
    (values_lpStructure hP hP' hw 0 ?_) hl₀' hl₀ hσ hD₀ hσw
  refine T'.ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T'.volume_cover_compl_regular] with y hy
  have h4 x : (P₁.metric l₀).toFun x = (P'.metric l₀).toFun x := hP'.metric_eq l₀ x
  rw [hl 0 l₀ _ (OrbifoldSpace.lift_mem_regular_iff.2 (not_not.1 hy)),
    IsEquivalence.turn, hl₀, inv_one, mul_one, h4, hl₀', one_mul]

end QuaternionBundle

end FurtherProofs.Orbifold
