/-
Products of forms on the connections which can be integrated.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand

/-!
# Products of forms

The product of two forms on the connections has a derivative by Leibniz' rule.  So products of forms
that can be integrated over spaces of solutions can be integrated, too.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.leibniz`: the derivative of a product.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsIntegrand.wedge`: products can be integrated.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}

/-- The product of a form of degree `k + 1` and one of degree `l`, as a form of degree
`k + l + 1`. -/
def SectionForm.succWedge (Ω : SectionForm M V (k + 1)) (Ω' : SectionForm M V l) :
    SectionForm M V (k + l + 1) :=
  fun A => (Ω.wedge Ω' A).domDomCongr (finCongr (Nat.add_right_comm k 1 l))

end

section

variable {P X Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {a : P → X} {b : P → Y} {w : X → Y → Z}

/-- Products of smooth functions are smooth. -/
private theorem contDiffOn_bilinear (hw : ∃ W : X →L[ℝ] Y →L[ℝ] Z, ∀ x y, W x y = w x y)
    {U : Set P} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun p => w (a p) (b p)) U := by
  obtain ⟨W, hW⟩ := hw
  exact ((W.contDiff.comp_contDiffOn ha).clm_apply hb).congr fun p _ => (hW _ _).symm

/-- The derivative of a product has two parts. -/
private theorem fderiv_of_forall (hw : ∃ W : X →L[ℝ] Y →L[ℝ] Z, ∀ x y, W x y = w x y)
    {p : P} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) {q : (P →L[ℝ] Z) → Prop}
    (hq : ∀ L L' : P →L[ℝ] Z, (∀ v, L v = w (fderiv ℝ a p v) (b p)) →
      (∀ v, L' v = w (a p) (fderiv ℝ b p v)) → q (L + L')) :
    q (fderiv ℝ (fun p => w (a p) (b p)) p) := by
  obtain ⟨W, hW⟩ := hw
  have h1 : fderiv ℝ (fun p => w (a p) (b p)) p = _ :=
    (congrArg (fderiv ℝ · p) (funext fun p => (hW _ _).symm)).trans
      ((W.hasFDerivAt_of_bilinear ha.hasFDerivAt hb.hasFDerivAt).fderiv.trans (add_comm _ _))
  exact h1 ▸ hq _ _ (fun v => hW _ _) fun v => hW _ _

end

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k l : ℕ}
  {a : P → P [⋀^Fin k]→L[ℝ] ℝ} {b : P → P [⋀^Fin l]→L[ℝ] ℝ}

/-- Leibniz' rule for forms on a vector space. -/
private theorem extDeriv_wedgeAt {p : P} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (v : Fin (k + l + 1) → P) :
    _root_.extDeriv (fun p => wedgeAt (a p) (b p)) p v =
      wedgeAt (_root_.extDeriv a p) (b p) (v ∘ ⇑(finCongr (Nat.add_right_comm k 1 l))) +
        (-1 : ℝ) ^ k • wedgeAt (a p) (_root_.extDeriv b p) v :=
  fderiv_of_forall WedgeAlgebra.exists_continuousBilinear_wedgeAt ha hb
    (q := fun D => ContinuousAlternatingMap.alternatizeUncurryFin D v = _) fun L L' h2 h3 =>
    (DFunLike.congr_fun (ContinuousAlternatingMap.alternatizeUncurryFin_add L L') v).trans
      (congrArg₂ (· + ·) (WedgeAlgebra.alternatizeUncurryFin_wedgeAt_left h2 v)
        (WedgeAlgebra.alternatizeUncurryFin_wedgeAt_right h3 v))

end

namespace MetricBundle.IsExtDeriv

variable {M V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n k l : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {𝒟 : Set (M → V)}
  {Ω : SectionForm M V k} {Ω' : SectionForm M V (k + 1)} {β : SectionForm M V l}
  {β' : SectionForm M V (l + 1)}

/-- **Leibniz' rule.** -/
theorem leibniz (h : F.IsExtDeriv 𝒟 Ω Ω') (hβ : F.IsExtDeriv 𝒟 β β') :
    F.IsExtDeriv 𝒟 (Ω.wedge β) (Ω'.succWedge β + (-1 : ℝ) ^ k • Ω.wedge β') where
  contDiffOn {P _ _ _ U B} hU hB h𝒟 :=
    (contDiffOn_bilinear WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (h.contDiffOn hU hB h𝒟) (hβ.contDiffOn hU hB h𝒟)).congr fun p _ =>
      SectionForm.pullback_wedge _ _ _ _
  extDeriv_eq {P _ _ _ U B} hU hB h𝒟 p hp := by
    ext v
    have h1 := extDeriv_wedgeAt (h.differentiableAt hU hB h𝒟 hp)
      (hβ.differentiableAt hU hB h𝒟 hp) v
    have h4 := congrArg (fun c => wedgeAt c (β.pullback B p)
      (v ∘ ⇑(finCongr (Nat.add_right_comm k 1 l)))) (h.extDeriv_eq hU hB h𝒟 p hp)
    have h5 := congrArg (fun c => wedgeAt (Ω.pullback B p) c v) (hβ.extDeriv_eq hU hB h𝒟 p hp)
    refine (congrArg (fun f => _root_.extDeriv f p v)
      (funext (SectionForm.pullback_wedge Ω β B))).trans (h1.trans ?_)
    exact congrArg₂ (· + (-1 : ℝ) ^ k • ·)
      (h4.trans (DFunLike.congr_fun (SectionForm.pullback_wedge Ω' β B p).symm _))
      (h5.trans (DFunLike.congr_fun (SectionForm.pullback_wedge Ω β' B p).symm v))

end MetricBundle.IsExtDeriv

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n k l : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {S : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
  {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
  {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}
  {β : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) l}
  {β' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (l + 1)}

/-- **Products of forms that can be integrated** can be integrated. -/
theorem IsIntegrand.wedge (h : F.IsIntegrand S Ω Ω') (hβ : F.IsIntegrand S β β') :
    F.IsIntegrand S (Ω.wedge β) (Ω'.succWedge β + (-1 : ℝ) ^ k • Ω.wedge β') := by
  obtain ⟨𝒟, h1, h2, h3, h4⟩ := h.exists_isExtDeriv
  obtain ⟨𝒟', h1', h2', h3', h4'⟩ := hβ.exists_isExtDeriv
  obtain ⟨K, hK, h5, h6⟩ := h.exists_isCompact
  obtain ⟨K', hK', h5', h6'⟩ := hβ.exists_isCompact
  have h7 := (h3.mono inter_subset_left).wedge (h2'.mono (inter_subset_right (s := 𝒟)))
  have h8 : F.IsBasic (𝒟 ∩ 𝒟') (Ω'.succWedge β) :=
    ⟨fun hA hA' hu ha => h7.apply_gaugeTransform hA hA' hu fun i => ha _,
      fun {A ξ a i} hA hA' hξ hξ' ha => h7.apply_eq_zero
        (i := (finCongr (Nat.add_right_comm k 1 l)).symm i) hA hA' hξ hξ' ha⟩
  refine ⟨⟨𝒟 ∩ 𝒟', (h1.mono inter_subset_left).leibniz (h1'.mono inter_subset_right),
    (h2.mono inter_subset_left).wedge (h2'.mono inter_subset_right),
    h8.add (((h2.mono inter_subset_left).wedge (h3'.mono inter_subset_right)).const_smul _),
    fun A hA => (h4 A hA).inter (h4' A hA)⟩, K ∪ K', hK.union hK',
    (h5.mono subset_union_left).wedge (h5'.mono subset_union_right), ?_⟩
  have h9 := (h6.mono subset_union_left).wedge (h5'.mono (subset_union_right (s := K)))
  exact SectionForm.SeesOnly.add (fun _ _ _ _ hA ha => h9 hA fun i => ha _)
    (((h5.mono subset_union_left).wedge (h6'.mono subset_union_right)).const_smul _)

end QuaternionBundle

end FurtherProofs.InstantonKnot
