/-
Automorphisms keep the signs which belong to a two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedLabels

/-!
# Automorphisms keep the signs which belong to a two-form

Let an automorphism of the bundle over a four-orbifold with ends not depend on the time far out, and
let it keep the signs over the cylinders.  It commutes with the complex structures of a self-dual
two-form, so it keeps the signs which belong to this two-form.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.isMultiple_carried`: **the signs are
  kept.**
-/

open scoped Manifold Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsEndSymmetry IsMultiple Pieces
  Tail carried complexSigns comp_comp_mem_endClass corner_carried endClass endSign endSigns
  isInvertible_carried isInvertible_padded padded toForm)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

section Classes

variable {ι κ : Type*} [Fintype κ] {l : Filter ι} {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D L S : E →L[ℝ] F}
  {K K₀ K₁ : ∀ k, E₀ k →L[ℝ] F₀ k}

/-- An isomorphism which carries one operator with limits at the ends to such an operator does so
with all of them. -/
private theorem comp_comp_mem_endClass_of_mem {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    {a₀ : ∀ k, E₀ k ≃L[ℝ] E₀ k} {b₀ : ∀ k, F₀ k ≃L[ℝ] F₀ k} (hS : S ∈ endClass l P D K)
    (h : ∀ k, ∀ᶠ i in l, (P k i).IsCarried (P k i) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k)))
    (hL : L ∈ endClass l P D K₀)
    (hL' : b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈ endClass l P D K₁) :
    b.toContinuousLinearMap ∘L S ∘L a.symm.toContinuousLinearMap ∈ endClass l P D fun k =>
      (b₀ k).toContinuousLinearMap ∘L K k ∘L (a₀ k).symm.toContinuousLinearMap := by
  have h1 : S ∈ endClass l P L K := ⟨by
    filter_upwards [hS.1, hL.1] with i h1 h2
    convert sub_mem h1 h2 using 1
    rw [← ContinuousLinearMap.sub_comp, sub_sub_sub_cancel_right], hS.2⟩
  have h2 := comp_comp_mem_endClass
    (D' := b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap) h1 h
    (.of_forall fun i => by
      rw [sub_self, ContinuousLinearMap.zero_comp]
      exact zero_mem _)
  refine ⟨?_, h2.2⟩
  filter_upwards [h2.1, hL'.1] with i h1 h2
  convert add_mem h1 h2 using 1
  rw [← ContinuousLinearMap.add_comp, sub_add_sub_cancel]

omit [Fintype κ] in
private theorem comp_comp_symm_eq {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (h : L ∘L a.toContinuousLinearMap = b.toContinuousLinearMap ∘L S) :
    b.toContinuousLinearMap ∘L S ∘L a.symm.toContinuousLinearMap = L := by
  rw [← ContinuousLinearMap.comp_assoc, ← h]
  exact ContinuousLinearMap.ext fun x => congrArg L (a.apply_symm_apply x)

end Classes

section Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

/-- Complex linear isomorphisms keep the complex sign of an operator which has one. -/
private theorem complexSigns_carried {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (ha : ∀ u, a (J u) = J (a u)) (hb : ∀ v, b (J' v) = J' (b v))
    {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (i : S.IsInvertible)
    (h : complexSigns J J' S ≠ 0) :
    (complexSigns J J').carried a.symm b.symm S = complexSigns J J' S := by
  have h1 : IsAlmostComplex (J.prodMap Tail.I) (J'.prodMap Tail.I) (padded S) := by
    by_contra h1
    refine h (show complexSign _ _ (padded S) = 0 from dif_neg fun ⟨P, hP, hPS⟩ => h1 ?_)
    exact hP.isAlmostComplex.of_sub_mem hPS
  have h2 := complexSign_comp (prodMap_comp_self hJ Tail.I_comp_I)
    (prodMap_comp_self hJ' Tail.I_comp_I)
    (B := (b.prodCongr (.refl ℝ Tail)).toContinuousLinearMap) (J₂' := J'.prodMap Tail.I)
    ⟨⟨_, rfl⟩, ?_⟩ (C := (a.symm.prodCongr (.refl ℝ Tail)).toContinuousLinearMap)
    (J₂ := J.prodMap Tail.I) ⟨⟨_, rfl⟩, ?_⟩ (isInvertible_padded i) h1
  · exact h2
  · exact ContinuousLinearMap.ext fun x => Prod.ext (hb x.1) rfl
  · refine ContinuousLinearMap.ext fun x => Prod.ext (a.injective ?_) rfl
    simp [ha]

end Complex

open SliceDatum (Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable {W : F.Ends N ε} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → PropertyP.FormSpace}
  (h : F.IsTurn F V c) {u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {d : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (d k)} {R : ℝ}
  (hW : W.IsSymmetry (fun _ : Unit => V) (fun _ => hu) R)
  {a : F.imaginaryForms.jets ≃L[ℝ] F.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  (ha : ∀ J, F.imaginaryForms.jetValue (a J) = b (F.imaginaryForms.jetValue J))
  (hb : ∀ f, b f =ᵐ[T.volume] fun x => h.variation x (f x)) {D : ∀ k, (N k).NormalSigns}
  {a₀ : ∀ k, (N k).bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
    (N k).bundle.cylinder.imaginaryForms.jets}
  {b₀ : ∀ k, Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
  {g : ∀ k, Label (D k).unitForm → Label (D k).unitForm}
  (hD : ∀ k, (D k).IsAction (hu k) (a₀ k) (b₀ k) (g k))
include h hW ha hb hD

omit [Fintype κ] in
/-- The cuts of the ends are carried along. -/
private theorem eventually_isCarried (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W.pieces k r) a b (a.prodCongr (a₀ k))
      (b.prodCongr (b₀ k)) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have h1 (p : ℝ × (N k).Slice) (hp : R < ε k * p.1) :
      (h.variation ((W.endAt k).map p) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) =
        (hu k).cylinder.variation (0, p.2) := by
    refine ContinuousLinearMap.ext fun q => toForm.injective ((h.toForm_variation _ q).trans
      (Eq.trans ?_ ((hu k).cylinder.toForm_variation _ q).symm))
    rw [hW.apply_map () k hp]
  exact W.isEndSystem.eventually_isCarried (Φ := fun k => (W.toEnd k).toEnd) (k := k)
    (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _) (a := a) (b := b) (a₀ := a₀ k) (b₀ := b₀ k)
    (A := fun x => h.variation x) (B := fun x => h.variation x)
    (A₀ := fun y => (hu k).cylinder.variation (0, y))
    (B₀ := fun y => (hu k).cylinder.variation (0, y)) (fun J => ha J ▸ hb _) hb
    (fun J => (hD k).jetValue_apply J ▸ (hD k).coeFn_apply (hu k) _) ((hD k).coeFn_apply (hu k))
    h1 h1

variable {r : κ → ℕ}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {x₀ x₁ : ∀ k, Label (D k).unitForm}

/-- Such automorphisms are symmetries of the classes of operators with given limits. -/
private theorem isEndSymmetry_of_mem (hL : L ∈ W.labelClass x₀ 1)
    (hL' : b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈ W.labelClass x₁ 1) :
    IsEndSymmetry atTop W.pieces (fun x => W.labelClass x 1)
      (fun k t t' => (N k).lines (ε k) t.term t'.term) (fun k => endSigns (ε k) (D k).signs)
      (labelSign ε r (fun k => (D k).degree) 0) a b a₀ b₀ g where
  isCarried := eventually_isCarried h hW ha hb hD
  mem {x S} hS := by
    have h1 := comp_comp_mem_endClass_of_mem hS (eventually_isCarried h hW ha hb hD) hL hL'
    have h2 : (fun k => (b₀ k).toContinuousLinearMap ∘L (N k).line (.const ℝ (x k).term) ∘L
        (a₀ k).symm.toContinuousLinearMap) = fun k => (N k).line (.const ℝ (g k (x k)).term) :=
      funext fun k => comp_comp_symm_eq ((hD k).line_comp (x k))
    rw [h2] at h1
    exact h1
  mem_cylinder hK := (hD _).mem_lines hK
  isMultiple k s t := (hD k).isMultiple (W.sign_mul_self k) s t
  changeSign x k t := by simp only [labelSign, endSign, (hD _).degree_eq]

omit [Fintype κ] hW hD [J.Boundaryless] [I.Boundaryless] [T2Space M] ha in
/-- The complex structure of the square integrable forms is kept. -/
private theorem lpStructure_apply (w : F.TwoForm) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    b (w.lpStructure f) = w.lpStructure (b f) := by
  refine Lp.ext ?_
  filter_upwards [hb (w.lpStructure f), w.coeFn_lpStructure f, w.coeFn_lpStructure (b f), hb f]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_neg, h.variation_imaginaryProduct]

omit [Fintype κ] hW hD [J.Boundaryless] [T2Space M] in
/-- The complex structure of the one-forms of class `L²_1` is kept. -/
private theorem jetStructure_apply (w : F.TwoForm) (K : F.imaginaryForms.jets) :
    a (w.jetStructure K) = w.jetStructure (a K) :=
  F.imaginaryForms.injective_jetValue <| (ha _).trans <|
    (congrArg b (w.jetValue_jetStructure K)).trans <| (lpStructure_apply h hb w _).trans <|
      (congrArg w.lpStructure (ha K).symm).trans (w.jetValue_jetStructure _).symm

/-- **Automorphisms keep the signs which belong to a two-form**, if they carry one operator with
given limits to such an operator. -/
theorem AreFormSigns.isMultiple_carried [DecidableEq κ] {w : F.TwoForm}
    {σ : (∀ k, Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : W.AreFormSigns D r w σ) (hN : ∀ k, (N k).term.IsRegular) (hL : L ∈ W.labelClass x₀ 1)
    (hL' : b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈ W.labelClass x₁ 1)
    (x : ∀ k, Label (D k).unitForm) : IsMultiple 1 (W.labelClass x 1) (σ x 1)
      ((σ (fun k => g k (x k)) 1).carried a.symm b.symm) := by
  have hS := hσ.areLabelSigns
  let C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm := fun _ => Classical.arbitrary _
  have hg := isEndSymmetry_of_mem h hW ha hb hD (r := r) hL hL'
  refine hg.isMultiple_one ((W.hasEnds_isMoving hN).1 1) hS.orients hS.mul_self
    (fun x => (hS.orientsMoving x).orients 1) (fun x k t => hS.multiplies x k t 1)
    (x₀ := fun k => .inr (C k)) (fun p q K hK i => ?_) x
  choose C' hC' using fun k => (hD k).apply_inr (C k)
  have h1 := hσ.isMultiple_complexSigns C K hK i
  have h2 := hσ.isMultiple_complexSigns C' (carried a b K)
    (by simp only [← hC', corner_carried]; exact hg.mem hK) (isInvertible_carried i)
  have h3 := complexSigns_carried w.jetStructure_comp_self w.lpStructure_comp_self
    (jetStructure_apply h ha hb w) (lpStructure_apply h hb w) i fun h3 => by
      have h4 := ((hS.orientsMoving fun k => .inr (C k)).orients 1).mul_self hK i
      rw [← one_mul (σ _ 1 K), ← h1, h3, zero_mul] at h4
      exact zero_ne_one h4
  simp only [hC']
  exact (one_mul _).symm.trans (h2.symm.trans (h3.trans h1))

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
