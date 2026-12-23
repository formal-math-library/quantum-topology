/-
Automorphisms of a bundle over a three-orbifold act on the limits at an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.CarriedHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Automorphisms act on the limits

A group of automorphisms of the bundle over a three-orbifold acts on the sections over the slice and
on the forms over the cylinder, so on the limits of the linearised equations: on the critical
connections and on the complex linear limits.  A gauge transformation acts as the conjugation with
it.  On the critical connections the action is free, and signs in normal form may be chosen so that
the whole group keeps them.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.exists_isKeptBy`: signs which a group of
  automorphisms keeps.
-/

open scoped Manifold BoundedContinuousFunction Quaternion Topology
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open FurtherProofs.InstantonKnot
  (BorderFunction carried carriedTerm carriedTerm_mul carriedTerm_one CarriesTerm
  carriesTerm_carriedTerm complexSigns consForm corner_carried formMap_one_apply imaginary
  ImaginaryForm imaginaryPair imaginaryPair_imaginarySymbol imaginaryProduct imaginarySymbol
  imaginarySymbol_zero isInvertible_carried IsLineAction IsMultiple isMultiple_complexSigns
  IsNormalLine lipschitzWith_carriedTerm pairsIn productMatrix toForm toForm_conjugate
  toForm_imaginaryProduct valuesIn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
  {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

variable (N G) in
/-- The automorphisms in `G` on the sections over the slice and on the forms over the cylinder. -/
private structure Action where
  /-- The sections over the slice. -/
  sections : G →* SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N.bundle.imaginaryPairs
  /-- The forms over a point of the cylinder. -/
  fibre : G → N.Slice → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4
  /-- The forms of class `L²_1` over the cylinder. -/
  jets : G →* N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets
  /-- The square integrable forms over the cylinder. -/
  lp : G →* Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume
  sections_apply (g : G) (u : SmoothSection N.bundle.imaginaryPairs) (y : N.Slice) :
    (sections g u y).1.fst = g.1 y (u y).1.fst ∧
      ∀ i, (sections g u y).1.snd i = g.1 y ((u y).1.snd i)
  toForm_fibre (g : G) (y : N.Slice) (a : ImaginaryForm 4) (i : Fin 4) :
    toForm (fibre g y a) i = g.1 y (toForm a i)
  isJet_jets (g : G) (K : N.bundle.cylinder.imaginaryForms.jets)
    (w : ℝ × N.Slice → ImaginaryForm 4) : N.bundle.cylinder.imaginaryForms.IsJet K.1 w →
      N.bundle.cylinder.imaginaryForms.IsJet (jets g K).1 fun p => fibre g p.2 (w p)
  jetValue_jets (g : G) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (jets g K) =
      lp g (N.bundle.cylinder.imaginaryForms.jetValue K)
  coeFn_lp (g : G) (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    lp g f =ᵐ[N.frame.cylinder.volume] fun p => fibre g p.2 (f p)

/-- Maps of sections are determined by the components of the images. -/
private theorem ext_sections {Φ Ψ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ]
      SmoothSection N.bundle.imaginaryPairs} (h : ∀ u x, (Φ u x).1.fst = (Ψ u x).1.fst ∧
        ∀ i, (Φ u x).1.snd i = (Ψ u x).1.snd i) : Φ = Ψ :=
  LinearIsometryEquiv.ext fun u => DFunLike.ext _ _ fun x => Subtype.ext <|
    WithLp.ofLp_injective 2 <| Prod.ext (h u x).1 (PiLp.ext (h u x).2)

/-- The automorphisms act on the sections over the slice. -/
private theorem exists_sections (hG : G ≤ N.bundle.automorphisms) :
    ∃ U : G →* SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N.bundle.imaginaryPairs,
      ∀ g u x, (U g u x).1.fst = g.1 x (u x).1.fst ∧
        ∀ i, (U g u x).1.snd i = g.1 x ((u x).1.snd i) := by
  have h (g : G) : ∃ Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ]
      SmoothSection N.bundle.imaginaryPairs, ∀ u x, (Φ u x).1.fst = g.1 x (u x).1.fst ∧
        ∀ i, (Φ u x).1.snd i = g.1 x ((u x).1.snd i) := by
    obtain ⟨c, hc⟩ := exists_isTurn (hG (inv_mem g.2))
    obtain ⟨Φ, hΦ, -⟩ := hc.isBundleMap.exists_isometry
    exact ⟨Φ, hΦ⟩
  choose U hU using h
  refine ⟨⟨⟨U, ext_sections (hU 1)⟩, fun g k => ext_sections fun u x => ⟨?_, fun i => ?_⟩⟩, hU⟩
  · exact (hU (g * k) u x).1.trans ((congrArg (g.1 x) (hU k u x).1).symm.trans
      (hU g (U k u) x).1.symm)
  · exact ((hU (g * k) u x).2 i).trans ((congrArg (g.1 x) ((hU k u x).2 i)).symm.trans
      ((hU g (U k u) x).2 i).symm)

/-- The automorphisms act on the forms over the cylinder. -/
private theorem nonempty_action (hG : G ≤ N.bundle.automorphisms) : Nonempty (N.Action G) := by
  obtain ⟨U, hU⟩ := exists_sections hG
  choose c hc using fun g : G => exists_isTurn (hG (inv_mem g.2))
  let A (g : G) (y : N.Slice) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
    ((hc g).cylinder.variation (0, y)).toContinuousLinearMap
  have hA (g : G) (p : ℝ × N.Slice) (a : ImaginaryForm 4) (i : Fin 4) :
      toForm ((hc g).cylinder.variation p a) i = g.1 p.2 (toForm a i) := by
    rw [IsTurn.toForm_variation]
    exact formMap_one_apply _ _ _
  have hA' (g : G) (p : ℝ × N.Slice) (a : ImaginaryForm 4) :
      (hc g).cylinder.variation p a = A g p.2 a :=
    toForm.injective (PiLp.ext fun i => (hA g p a i).trans (hA g (0, p.2) a i).symm)
  have hA1 (y : N.Slice) (a : ImaginaryForm 4) : A 1 y a = a :=
    toForm.injective (PiLp.ext (hA 1 (0, y) a))
  have hAm (g k : G) (y : N.Slice) (a : ImaginaryForm 4) : A (g * k) y a = A g y (A k y a) :=
    toForm.injective (PiLp.ext fun i => (hA (g * k) (0, y) a i).trans
      ((congrArg (g.1 y) (hA k (0, y) a i)).symm.trans (hA g (0, y) _ i).symm))
  choose e he he' using fun g => (hc g).cylinder.exists_jetEquiv
  choose q hq using fun g => (hc g).cylinder.exists_lpEquiv
  simp only [hA'] at he he' hq
  have hqm (g k : G) (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
      q (g * k) f = q g (q k f) := Lp.ext <| by
    filter_upwards [hq (g * k) f, hq g (q k f), hq k f] with p h1 h2 h3
    rw [h1, h2, h3, hAm]
  have hq1 (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) : q 1 f = f := Lp.ext <| by
    filter_upwards [hq 1 f] with p h1
    rw [h1, hA1]
  have heq (g : G) (K : N.bundle.cylinder.imaginaryForms.jets) :
      N.bundle.cylinder.imaginaryForms.jetValue (e g K) =
        q g (N.bundle.cylinder.imaginaryForms.jetValue K) :=
    Lp.ext ((he' g K).trans (hq g _).symm)
  exact ⟨⟨U, A, ⟨⟨e, ContinuousLinearEquiv.ext <| funext fun K =>
      N.bundle.cylinder.imaginaryForms.injective_jetValue ((heq 1 K).trans (hq1 _))⟩, fun g k =>
      ContinuousLinearEquiv.ext <| funext fun K =>
        N.bundle.cylinder.imaginaryForms.injective_jetValue ((heq (g * k) K).trans
          ((hqm g k _).trans ((congrArg (q g) (heq k K)).symm.trans (heq g (e k K)).symm)))⟩,
    ⟨⟨q, ContinuousLinearEquiv.ext (funext hq1)⟩, fun g k =>
      ContinuousLinearEquiv.ext (funext (hqm g k))⟩, hU, fun g y => hA g (0, y),
    fun g K w => (he g K w).2, heq, hq⟩⟩

namespace Action

variable (α : N.Action G) (v : N.UnitForm)

/-- The sections in other coordinates. -/
private theorem sections_eq (g : G) (u : SmoothSection N.bundle.imaginaryPairs) (y : N.Slice) :
    α.sections g u y = imaginaryPair (α.fibre g y (imaginaryPair.symm (u y))) := by
  refine Subtype.ext ((consForm 3 ℍ[ℝ]).injective ?_)
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  rw [h1]
  refine PiLp.ext fun i => ?_
  rw [α.toForm_fibre, ← h1, LinearIsometryEquiv.apply_symm_apply]
  exact Fin.cases (α.sections_apply g u y).1 (α.sections_apply g u y).2 i

/-- The operators over the cylinder are carried along. -/
private theorem line_jets {g : G} {c c' : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (α.sections g) (c t)
      (c' t)) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line c' (α.jets g K) = α.lp g (N.line c K) := by
  let Z (y : N.Slice) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
      pairsIn imaginary (valuesIn 3 imaginary) :=
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)) ∘L
      α.fibre g y ∘L
        (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
  have hZ (y : N.Slice) (a : ImaginaryForm 4) :
      imaginaryPair (α.fibre g y a) = Z y (imaginaryPair a) :=
    congrArg (fun b => imaginaryPair (α.fibre g y b)) (imaginaryPair.symm_apply_apply a).symm
  exact N.bundle.isParallelSymbol_imaginaryPairs.lineOperator_eq
    (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) (F' := N.bundle.cylinder.imaginaryForms)
    (γ := imaginarySymbol) (ρ := imaginaryPair.toContinuousLinearEquiv)
    (σ := imaginaryPair.toContinuousLinearEquiv)
    N.bundle.isParallel_imaginaryPair (IsParallel.symm N.bundle.isParallel_imaginaryPair)
    (fun i p => Fin.cases (congrArg imaginaryPair (imaginarySymbol_zero p))
      (fun i => imaginaryPair_imaginarySymbol i p) i)
    (U := α.sections g) (Z := Z) (α.sections_eq g) (A := α.fibre g) hZ (B := α.fibre g) hZ
    (a := (α.jets g).toContinuousLinearMap) (α.isJet_jets g)
    (b := (α.lp g).toContinuousLinearMap) (α.coeFn_lp g) hc K

private theorem line_eq_comp {g : G} {c c' : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (α.sections g) (c t)
      (c' t)) : N.line c' = (α.lp g).toContinuousLinearMap ∘L N.line c ∘L
        (α.jets g).symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun K => (congrArg _ ((α.jets g).apply_symm_apply K).symm).trans
    (α.line_jets hc _)

private theorem fibre_imaginaryProduct (g : G) (y : N.Slice) (w : PiLp 2 fun _ : Fin 4 => ℝ)
    (a : ImaginaryForm 4) :
    α.fibre g y (imaginaryProduct w a) = imaginaryProduct w (α.fibre g y a) :=
  toForm.injective <| PiLp.ext fun i => by
    rw [α.toForm_fibre, toForm_imaginaryProduct, toForm_imaginaryProduct]
    change g.1 y (∑ k, productMatrix w i k • toForm a k) =
      ∑ k, productMatrix w i k • toForm (α.fibre g y a) k
    simp only [map_sum, map_smul, α.toForm_fibre]

/-- The automorphisms keep the complex structure. -/
private theorem lp_lpStructure (g : G) (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    α.lp g (v.lpStructure f) = v.lpStructure (α.lp g f) := by
  refine Lp.ext ?_
  filter_upwards [α.coeFn_lp g (v.lpStructure f), v.coeFn_valueTerm f,
    v.coeFn_valueTerm (α.lp g f), α.coeFn_lp g f] with p h1 h2 h3 h4
  refine h1.trans ((congrArg (α.fibre g p.2) h2).trans (Eq.trans ?_ h3.symm))
  rw [h4, map_neg, fibre_imaginaryProduct]

private theorem jets_jetStructure (g : G) (K : N.bundle.cylinder.imaginaryForms.jets) :
    α.jets g (v.jetStructure K) = v.jetStructure (α.jets g K) :=
  N.bundle.cylinder.imaginaryForms.injective_jetValue <| (α.jetValue_jets g _).trans <|
    (congrArg _ (v.jetValue_jetStructure K)).trans <| (α.lp_lpStructure v g _).trans <|
      (congrArg _ (α.jetValue_jets g K).symm).trans (v.jetValue_jetStructure _).symm

/-- The action on the forms over the cylinder is determined by that on the fibres. -/
private theorem eq_jets_lp {g : G}
    {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (hb : ∀ f, ∀ᵐ p ∂N.frame.cylinder.volume, ∀ i, toForm (b f p) i = g.1 p.2 (toForm (f p) i))
    (ha : ∀ K, N.bundle.cylinder.imaginaryForms.jetValue (a K) =
      b (N.bundle.cylinder.imaginaryForms.jetValue K)) : a = α.jets g ∧ b = α.lp g := by
  have h1 : b = α.lp g := ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [hb f, α.coeFn_lp g f] with p h1 h2
    refine Eq.trans (toForm.injective (PiLp.ext fun i => ?_)) h2.symm
    exact (h1 i).trans (α.toForm_fibre g p.2 (f p) i).symm
  refine ⟨ContinuousLinearEquiv.ext <| funext fun K =>
    N.bundle.cylinder.imaginaryForms.injective_jetValue ?_, h1⟩
  exact (ha K).trans (h1 ▸ (α.jetValue_jets g K).symm)

variable (hG : N.IsSymmetryGroup G)
include hG

/-- The linearised equations on the slice are carried along. -/
private theorem carriesTerm_limitTerm {g : G} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsTurn N.bundle (g⁻¹).1 c) {X : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : N.bundle.IsConnection X) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (α.sections g)
      (N.term.limitTerm hX) (N.term.limitTerm (h.isConnection_carry.2 hX)) := by
  obtain ⟨Φ, hΦ, h1⟩ := h.exists_carriesTerm (hG.isFreeSymmetry h (g⁻¹).2).keeps
  have h2 : Φ = α.sections g := ext_sections fun u x =>
    ⟨(hΦ u x).1.trans (α.sections_apply g u x).1.symm,
      fun i => ((hΦ u x).2 i).trans ((α.sections_apply g u x).2 i).symm⟩
  exact h2 ▸ h1 hX

private theorem exists_carriesTerm (g : G) : ∃ b b', CarriesTerm
    N.bundle.isParallelSymbol_imaginaryPairs.operator (α.sections g) b b' :=
  let ⟨_, h⟩ := exists_isTurn (hG.le_automorphisms (g⁻¹).2)
  ⟨_, _, α.carriesTerm_limitTerm hG h isConnection_zero⟩

/-- The image of a term. -/
private def term (g : G) : N.ZeroTerm → N.ZeroTerm :=
  carriedTerm (U := α.sections) (α.exists_carriesTerm hG) g

private theorem carriesTerm_term (g : G) (β : N.ZeroTerm) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (α.sections g) β
      (α.term hG g β) :=
  carriesTerm_carriedTerm (U := α.sections) (α.exists_carriesTerm hG) g β

/-- The automorphisms act on the operators over the cylinder. -/
private theorem mem_lines {ε : ℝ} (g : G) {β β' : N.ZeroTerm}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β β') :
    (α.lp g).toContinuousLinearMap ∘L K ∘L (α.jets g).symm.toContinuousLinearMap ∈
      N.lines ε (α.term hG g β) (α.term hG g β') := by
  obtain ⟨b, h1, h2, rfl⟩ := hK
  have h := lipschitzWith_carriedTerm (U := α.sections) (α.exists_carriesTerm hG) g
  exact ⟨b.comp _ h, (h.continuous.tendsto β).comp h1, (h.continuous.tendsto β').comp h2,
    (α.line_eq_comp fun t => α.carriesTerm_term hG g (b t)).symm⟩

/-- The automorphisms act on the complex linear limits. -/
private abbrev complexAction : MulAction G (ComplexTerm v) where
  smul g β := ⟨α.term hG g β.1, by
    rw [α.line_eq_comp (c := .const ℝ β.1) fun _ => α.carriesTerm_term hG g β.1]
    exact .comp ⟨_, rfl⟩ (β.2.1.comp ⟨_, rfl⟩), ContinuousLinearMap.ext fun K => by
    obtain ⟨K, rfl⟩ := (α.jets g).surjective K
    have h1 := α.line_jets (c := .const ℝ β.1) (c' := .const ℝ (α.term hG g β.1))
      fun _ => α.carriesTerm_term hG g β.1
    exact (congrArg (N.line (.const ℝ (α.term hG g β.1))) (α.jets_jetStructure v g K).symm).trans <|
      (h1 _).trans <| (congrArg (α.lp g) (DFunLike.congr_fun β.2.2 K)).trans <|
        (α.lp_lpStructure v g _).trans (congrArg v.lpStructure (h1 K).symm)⟩
  one_smul β := Subtype.ext <|
    carriedTerm_one (U := α.sections) (α.exists_carriesTerm hG) β.1
  mul_smul g k β := Subtype.ext <|
    carriedTerm_mul (U := α.sections) (α.exists_carriesTerm hG) g k β.1

end Action

namespace IsSymmetryGroup

variable (hG : N.IsSymmetryGroup G)

/-- The automorphisms act on the critical connections. -/
private abbrev criticalAction : MulAction G {B // N.term.IsCritical B} where
  smul g B :=
    have h := (exists_isTurn (hG.le_automorphisms (g⁻¹).2)).choose_spec
    ⟨h.carry B.1, (hG.isFreeSymmetry h (g⁻¹).2).isCritical_carry.2 B.2⟩
  one_smul B := Subtype.ext <| by
    have h := (exists_isTurn (hG.le_automorphisms ((1 : G)⁻¹).2)).choose_spec
    refine (h.gaugeTransform_eq_carry (one_mem _) (fun x q => ?_) B.2.1).symm.trans
      (gaugeTransform_one B.1)
    exact (by rw [inv_one, mul_one, one_mul] : q = (1 : ℍ[ℝ])⁻¹ * q * 1)
  mul_smul g k B := Subtype.ext <| by
    have h := (exists_isTurn (hG.le_automorphisms ((g * k)⁻¹).2)).choose_spec
    have h1 := (exists_isTurn (hG.le_automorphisms (k⁻¹).2)).choose_spec
    have h2 := (exists_isTurn (hG.le_automorphisms (g⁻¹).2)).choose_spec
    obtain ⟨d, h3, h4⟩ := h1.exists_mul h2
    exact (h.carry_eq h3 B.2.1).trans (h4 B.1)

include hG in
/-- An automorphism which fixes a critical connection is the identity. -/
private theorem eq_one_of_carry_eq (hN : N.term.IsRegular) {g : G}
    {c B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle (g⁻¹).1 c)
    (hB : N.term.IsCritical B) (hgB : h.carry B = B) : g = 1 := by
  obtain ⟨v, hv, hvg⟩ := (hG.isFreeSymmetry h (g⁻¹).2).isInner hB
    (hgB.symm ▸ IsGaugeEquivalent.refl B)
  have h1 := hN.eq_one_or_of_gaugeTransform_eq hB hv
    ((h.gaugeTransform_eq_carry hv hvg hB.1).trans hgB)
  refine Subtype.ext (funext fun y => LinearIsometryEquiv.ext fun q => (hvg y q).trans ?_)
  rcases h1 y with h | h <;> simp [h]

/-- The automorphisms act on the operators with given limits. -/
private theorem mem_lines_smul (α : N.Action G) {v : N.UnitForm} {ε : ℝ} (g : G) {s t : Label v}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε s.term t.term) :
    letI := hG.criticalAction
    letI := α.complexAction v hG
    (α.lp g).toContinuousLinearMap ∘L K ∘L (α.jets g).symm.toContinuousLinearMap ∈
      N.lines ε (Label.term (g • s)) (Label.term (g • t)) := by
  let := hG.criticalAction
  let := α.complexAction v hG
  have h1 (s : Label v) : α.term hG g s.term = Label.term (g • s) := by
    rcases s with B | β
    · exact (α.carriesTerm_term hG g _).eq (α.carriesTerm_limitTerm hG _ B.2.1)
    · rfl
  exact (congrArg₂ (N.lines ε) (h1 s) (h1 t)).le (α.mem_lines hG g hK)

/-- There are signs which the automorphisms keep. -/
private theorem exists_isNormalLine (α : N.Action G) (hN : N.term.IsRegular) (v : N.UnitForm)
    {ε : ℝ} (hε : ε * ε = 1) :
    letI := hG.criticalAction
    letI := α.complexAction v hG
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε s.term t.term) α.jets α.lp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ := by
  let := hG.criticalAction
  let := α.complexAction v hG
  obtain ⟨σ, hσ⟩ := SliceDatum.exists_isNormalLine hN v hε
  have h2 : IsLineAction atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε s.term t.term) α.jets α.lp :=
    { isCarried := fun g => .of_forall fun r => .of_forall fun _ =>
        MetricFrame.End.isCarried_laterPieces (Ψ := N.frame.cylinderEnd ε hε) _
          (A₀ := α.fibre g) (B₀ := α.fibre g)
          (fun K => (α.jetValue_jets g K).symm ▸ α.coeFn_lp g _)
          (α.coeFn_lp g) r _
      mem := fun g _ _ _ hK => hG.mem_lines_smul α g hK }
  obtain ⟨C⟩ := (inferInstance : Nonempty (ComplexTerm v))
  refine h2.exists_isNormalLine (fun r s t => .of_forall fun a =>
    isGlueing_lines hε (Label.isInvertible_line hN) a r s t) hσ.orients hσ.multiplies
    (c := .inr C) ⟨C, rfl⟩ ?_ (ρ := fun _ => 1) (fun _ => one_mul 1)
    (fun s t => hσ.eq_given s.2 t.2) ?_ ?_
  · rintro g - ⟨β, rfl⟩
    exact ⟨g • β, rfl⟩
  · rintro g - ⟨β, rfl⟩ - ⟨β', rfl⟩
    exact isMultiple_complexSigns v.jetStructure_comp_self
      (ContinuousLinearMap.ext v.valueTerm_valueTerm) (α.jets_jetStructure v g)
      (α.lp_lpStructure v g) fun K hK => isAlmostComplex_of_mem_lines hε hK
  · intro s hs g hg
    rcases s with B | β
    swap
    · exact (hs ⟨β, rfl⟩).elim
    obtain rfl := hG.eq_one_of_carry_eq hN (exists_isTurn (hG.le_automorphisms (g⁻¹).2)).choose_spec
      B.2 (congrArg Subtype.val (Sum.inl_injective hg))
    exact ⟨map_one _, map_one _, one_smul G⟩

/-- The action on the limits is determined. -/
private theorem smul_eq (α : N.Action G) {v : N.UnitForm} {g : G} {s s' : Label v}
    (h : N.CarriesLabel (g⁻¹).1 s s')
    (hs : N.line (.const ℝ s'.term) ∘L (α.jets g).toContinuousLinearMap =
      (α.lp g).toContinuousLinearMap ∘L N.line (.const ℝ s.term)) :
    letI := hG.criticalAction
    letI := α.complexAction v hG
    g • s = s' := by
  let := hG.criticalAction
  let := α.complexAction v hG
  rcases s with B | β <;> rcases s' with B' | β'
  · obtain ⟨c, h1, h2⟩ := h
    exact congrArg Sum.inl (Subtype.ext ((IsTurn.carry_eq _ h1 B.2.1).trans h2))
  · exact h.elim
  · exact h.elim
  · refine congrArg Sum.inr (Subtype.ext (injective_line_const ?_))
    refine (α.line_eq_comp (c := .const ℝ β.1) (c' := .const ℝ (α.term hG g β.1)) fun _ =>
      α.carriesTerm_term hG g β.1).trans ?_
    rw [← ContinuousLinearMap.comp_assoc]
    refine (congrArg (· ∘L _) hs.symm).trans (ContinuousLinearMap.ext fun K => ?_)
    exact congrArg (N.line (.const ℝ β'.1)) ((α.jets g).apply_symm_apply K)

include hG in
/-- Signs which agree with signs that the automorphisms keep. -/
private theorem isMultiple_smul (α : N.Action G) {v : N.UnitForm} {σ σ' : Label v → Label v →
    BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} {g : G} {s t : Label v}
    (hσ : letI := hG.criticalAction
      letI := α.complexAction v hG
      IsMultiple 1 (N.lines (-1) s.term t.term) (σ s t)
        ((σ (g • s) (g • t)).carried (α.jets g).symm (α.lp g).symm))
    (h : ∀ s t, IsMultiple 1 (N.lines (-1) s.term t.term) (σ s t) (σ' s t)) :
    letI := hG.criticalAction
    letI := α.complexAction v hG
    IsMultiple 1 (N.lines (-1) s.term t.term) (σ' s t)
      ((σ' (g • s) (g • t)).carried (α.jets g).symm (α.lp g).symm) := by
  let := hG.criticalAction
  let := α.complexAction v hG
  intro p q S hS i
  have h1 := h (g • s) (g • t) (carried (α.jets g) (α.lp g) S)
    (by rw [corner_carried]; exact hG.mem_lines_smul α g hS) (isInvertible_carried i)
  refine h1.trans ?_
  rw [one_mul, one_mul]
  refine Eq.trans ?_ (h s t S hS i).symm
  rw [one_mul]
  exact (hσ S hS i).trans (one_mul _)

include hG in
/-- **Signs which a group of automorphisms keeps** exist for all limits, and are in normal form. -/
theorem exists_isKeptBy (hN : N.term.IsRegular) (v : N.UnitForm) (h : (-1 : ℝ) * -1 = 1) :
    ∃ σ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
      (fun s t : Label v => N.lines (-1) s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ ∧
        ∀ (d : Label v → ZMod 2) (hd : ∀ C, d (.inr C) = 0) (σ' : Label v → Label v →
          BorderFunction N.bundle.cylinder.imaginaryForms.jets
            (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) (hσ' : N.AreNormalSigns d σ'),
          (∀ s t, IsMultiple 1 (N.lines (-1) s.term t.term) (σ s t) (σ' s t)) →
            ∀ u ∈ G, NormalSigns.IsKeptBy ⟨v, d, hd, σ', hσ'⟩ u := by
  obtain ⟨α⟩ := nonempty_action hG.le_automorphisms
  let := hG.criticalAction
  let := α.complexAction v hG
  obtain ⟨σ, hσ⟩ := hG.exists_isNormalLine α hN v h
  refine ⟨σ, { hσ with isKept := fun k s t => ?_ }, fun d hd σ' hσ' h0 u hu => ?_⟩
  · obtain ⟨K, hK, hkK⟩ := N.bundle.exists_mem_innerAutomorphisms k.2
    let g : G := ⟨K, hG.innerAutomorphisms_le hK⟩
    obtain ⟨ha, hb⟩ := α.eq_jets_lp (g := g) (a := N.conjugateJets k) (b := N.conjugateLp k)
      (fun f => by
        filter_upwards [coeFn_conjugateLp k f] with p hp i
        rw [hp, toForm_conjugate]
        exact (hkK p.2 _).symm) (jetValue_conjugateJets k)
    have h1 (s : Label v) : g • s = k • s := by
      refine hG.smul_eq α ?_ ?_
      · rcases s with B | β
        · obtain ⟨c, hc⟩ := exists_isTurn (hG.le_automorphisms (g⁻¹).2)
          refine ⟨c, hc, (hc.gaugeTransform_eq_carry (k⁻¹).2 (fun x q => ?_) B.2.1).symm⟩
          exact (hkK x q).trans (congrArg (fun w => w * q * (k.1 x)⁻¹) (inv_inv (k.1 x)).symm)
        · trivial
      · rw [Label.line_smul, ha, hb]
        exact ContinuousLinearMap.ext fun K =>
          congrArg (fun K => α.lp g (N.line (.const ℝ s.term) K)) ((α.jets g).symm_apply_apply K)
    rw [ha, hb, ← h1, ← h1]
    exact hσ.isKept g s t
  · intro a b hb ha s t s' t' hs ht hs' ht'
    let g : G := (⟨u, hu⟩ : G)⁻¹
    have hg : u = (g⁻¹).1 := congrArg Subtype.val (inv_inv (⟨u, hu⟩ : G)).symm
    obtain ⟨h1, h2⟩ := α.eq_jets_lp (g := g) hb ha
    subst h1 h2
    have h3 := hG.smul_eq α ((congrArg (N.CarriesLabel · s s') hg).mp hs) hs'
    have h4 := hG.smul_eq α ((congrArg (N.CarriesLabel · t t') hg).mp ht) ht'
    subst h3 h4
    exact hG.isMultiple_smul α (hσ.isKept g s t) h0

end IsSymmetryGroup

end FurtherProofs.Orbifold.SliceDatum
