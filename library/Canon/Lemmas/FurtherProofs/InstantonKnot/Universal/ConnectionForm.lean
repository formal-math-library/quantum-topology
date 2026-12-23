/-
Differential forms on spaces of sections of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Variation
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family

/-!
# Differential forms on spaces of sections

A form of degree `k` on a space of sections, such as the connections on a bundle, has for each
section an alternating function of `k` variations.  It is pulled back to the parameters of a smooth
family of sections.  Smoothness and the exterior derivative are understood through these pull-backs,
for the families in a given class of sections.

## Main definitions

* `FurtherProofs.InstantonKnot.SectionForm M V k`: forms of degree `k`.
* `FurtherProofs.InstantonKnot.SectionForm.pullback`: the form on the parameters of a family.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv`: the exterior derivative.
* `FurtherProofs.InstantonKnot.SectionForm.wedge`: products.
* `FurtherProofs.InstantonKnot.SectionForm.ofLinear`: forms of degree one.
* `FurtherProofs.InstantonKnot.SectionForm.comap`: forms that see only a part of the sections.
* `FurtherProofs.InstantonKnot.SectionForm.SeesOnly`: forms that see the sections on a set only.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.closed`: derivatives are closed.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.wedge`: the derivative of a product with a
  closed form.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The forms of degree `k` on the sections of a bundle over `M` with fibre `V`: an alternating
function of `k` variations for each section. -/
abbrev SectionForm (M V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) : Type _ :=
  (M → V) → (M → V) [⋀^Fin k]→ₗ[ℝ] ℝ

/-- Alternating functions whose values are smooth are smooth. -/
theorem contDiffOn_alternating_of_apply {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k : ℕ}
    {β : Q → P [⋀^Fin k]→L[ℝ] ℝ} {U : Set Q} (h : ∀ v, ContDiffOn ℝ ∞ (fun q => β q v) U) :
    ContDiffOn ℝ ∞ β U := by
  let e := Module.finBasis ℝ P
  let L : (P [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] (Fin k → Fin (Module.finrank ℝ P)) → ℝ :=
    LinearMap.pi fun s => (ContinuousAlternatingMap.apply ℝ P ℝ (e ∘ s)).toLinearMap
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro β hβ
    exact ContinuousAlternatingMap.toAlternatingMap_injective
      (e.ext_alternating fun s _ => congrFun hβ s)
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective hL
  have h1 : ContDiffOn ℝ ∞ (fun q => L (β q)) U := contDiffOn_pi.2 fun s => h (e ∘ s)
  exact (R.toContinuousLinearMap.contDiff.comp_contDiffOn h1).congr fun q _ =>
    (LinearMap.congr_fun hR (β q)).symm

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace SectionForm

/-- The product of two forms. -/
def wedge (Ω : SectionForm M V k) (Ω' : SectionForm M V l) : SectionForm M V (k + l) := fun A =>
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap ((Ω A).domCoprod (Ω' A))).domDomCongr finSumFinEquiv

theorem wedge_apply (Ω : SectionForm M V k) (Ω' : SectionForm M V l) (A : M → V)
    (a : Fin (k + l) → M → V) : Ω.wedge Ω' A a = ((k.factorial : ℝ) * l.factorial)⁻¹ *
      WedgeAlgebra.altSum (fun a => Ω A (a ∘ Fin.castAdd l) * Ω' A (a ∘ Fin.natAdd k)) a := by
  have h := congrArg (fun f => LinearMap.mul' ℝ ℝ (f (a ∘ finSumFinEquiv)))
    (MultilinearMap.domCoprod_alternization_eq (Ω A) (Ω' A))
  have h1 : ((k.factorial : ℝ) * l.factorial) * Ω.wedge Ω' A a =
      WedgeAlgebra.altSum (fun a => Ω A (a ∘ Fin.castAdd l) * Ω' A (a ∘ Fin.natAdd k)) a := by
    rw [AlternatingMap.smul_apply, map_nsmul, nsmul_eq_mul, MultilinearMap.alternatization_apply,
      map_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h
    refine Eq.trans h.symm (Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_)
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
    simp [Function.comp_def]
  rw [← h1, inv_mul_cancel_left₀ (by positivity)]

/-- The form of degree one with the values `f A a`. -/
def ofLinear (f : (M → V) → (M → V) →ₗ[ℝ] ℝ) : SectionForm M V 1 :=
  fun A => AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (f A)

/-- The form on the sections of a bundle over `M` that sees them only through the linear map `L` to
the sections of a bundle over `N`, such as the restriction to a submanifold. -/
def comap {N W : Type*} [AddCommGroup W] [Module ℝ W] (L : (M → V) →ₗ[ℝ] N → W)
    (Ω : SectionForm N W k) : SectionForm M V k := fun A => (Ω (L A)).compLinearMap L

/-- The form sees the sections only on the set `K`. -/
def SeesOnly (Ω : SectionForm M V k) (K : Set M) : Prop :=
  ∀ ⦃A A' : M → V⦄ ⦃a a' : Fin k → M → V⦄, EqOn A A' K → (∀ i, EqOn (a i) (a' i) K) →
    Ω A a = Ω A' a'

section SeesOnly

variable {Ω Ω₁ : SectionForm M V k} {Ω' : SectionForm M V l} {K K' : Set M}

theorem SeesOnly.mono (h : Ω.SeesOnly K) (hK : K ⊆ K') : Ω.SeesOnly K' :=
  fun _ _ _ _ hA ha => h (hA.mono hK) fun i => (ha i).mono hK

theorem SeesOnly.add (h : Ω.SeesOnly K) (h₁ : Ω₁.SeesOnly K) : (Ω + Ω₁).SeesOnly K :=
  fun _ _ _ _ hA ha => congrArg₂ (· + ·) (h hA ha) (h₁ hA ha)

theorem SeesOnly.const_smul (h : Ω.SeesOnly K) (c : ℝ) : (c • Ω).SeesOnly K :=
  fun _ _ _ _ hA ha => congrArg (c • ·) (h hA ha)

theorem SeesOnly.wedge (h : Ω.SeesOnly K) (h' : Ω'.SeesOnly K) : (Ω.wedge Ω').SeesOnly K :=
  fun _ _ _ _ hA ha => by
    rw [wedge_apply, wedge_apply]
    exact congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
      (congrArg₂ (· * ·) (h hA fun i => ha _) (h' hA fun i => ha _)))

end SeesOnly

variable [FiniteDimensional ℝ P]

/-- The pull-back of a form to the parameters of a family of sections. -/
def pullback (Ω : SectionForm M V k) (B : P → M → V) (p : P) : P [⋀^Fin k]→L[ℝ] ℝ where
  toMultilinearMap := ((Ω (B p)).compLinearMap (variation B p)).toMultilinearMap
  cont := MultilinearMap.continuous_of_finiteDimensional_real _
  map_eq_zero_of_eq' := ((Ω (B p)).compLinearMap (variation B p)).map_eq_zero_of_eq'

theorem pullback_apply (Ω : SectionForm M V k) (B : P → M → V) (p : P) (v : Fin k → P) :
    Ω.pullback B p v = Ω (B p) fun i => variation B p (v i) := rfl

theorem pullback_comap {N W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : (M → V) →ₗ[ℝ] N → W} {B : P → M → V} {p : P}
    (h : variation (fun q => L (B q)) p = L ∘ₗ variation B p) (Ω : SectionForm N W k) :
    (Ω.comap L).pullback B p = Ω.pullback (fun q => L (B q)) p := by
  ext v
  rw [pullback_apply, pullback_apply, h]
  rfl

theorem pullback_wedge (Ω : SectionForm M V k) (Ω' : SectionForm M V l) (B : P → M → V) (p : P) :
    (Ω.wedge Ω').pullback B p = wedgeAt (Ω.pullback B p) (Ω'.pullback B p) := by
  ext v
  rw [pullback_apply, wedge_apply, WedgeAlgebra.wedgeAt_apply]
  rfl

theorem pullback_add (Ω Ω' : SectionForm M V k) (B : P → M → V) :
    (Ω + Ω').pullback B = Ω.pullback B + Ω'.pullback B := rfl

theorem pullback_smul (c : ℝ) (Ω : SectionForm M V k) (B : P → M → V) :
    (c • Ω).pullback B = c • Ω.pullback B := rfl

end SectionForm

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {𝒟 : Set (M → V)}

/-- Second derivatives of a smooth family are symmetric. -/
theorem IsSmoothFamily.fderiv_comm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {B : P → M → V} (hU : IsOpen U) (hB : F.IsSmoothFamily U B) {p : P} (hp : p ∈ U) (v w : P)
    (x : M) : _root_.fderiv ℝ (fun q => _root_.fderiv ℝ (fun q => B q x) q w) p v =
      _root_.fderiv ℝ (fun q => _root_.fderiv ℝ (fun q => B q x) q v) p w := by
  have h : ContDiffAt ℝ 2 (fun q => B q x) p :=
    ((hB.contDiffOn x).contDiffAt (hU.mem_nhds hp)).of_le ENat.LEInfty.out
  have h1 : DifferentiableAt ℝ (_root_.fderiv ℝ fun q => B q x) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply h1 (differentiableAt_const w),
    fderiv_clm_apply h1 (differentiableAt_const v)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq v w

/-- The form `Ω'` is the exterior derivative of `Ω` on the class `𝒟` of sections: for smooth
families in this class the pull-back of `Ω` is smooth, and that of `Ω'` is its exterior
derivative. -/
structure IsExtDeriv (F : MetricBundle T V) (𝒟 : Set (M → V)) (Ω : SectionForm M V k)
    (Ω' : SectionForm M V (k + 1)) : Prop where
  contDiffOn {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → V} : IsOpen U → F.IsSmoothFamily U B → MapsTo B U 𝒟 →
      ContDiffOn ℝ ∞ (Ω.pullback B) U
  extDeriv_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → V} : IsOpen U → F.IsSmoothFamily U B → MapsTo B U 𝒟 →
      ∀ p ∈ U, _root_.extDeriv (Ω.pullback B) p = Ω'.pullback B p

section

variable {Ω : SectionForm M V k} {Ω' : SectionForm M V (k + 1)}

/-- The exterior derivative through the values of the forms. -/
theorem isExtDeriv_of_apply (h : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {B : P → M → V}, IsOpen U → F.IsSmoothFamily U B →
      MapsTo B U 𝒟 → (∀ v, ContDiffOn ℝ ∞ (fun p => Ω.pullback B p v) U) ∧ ∀ p ∈ U, ∀ v,
        ∑ i : Fin (k + 1), (-1) ^ i.val •
          fderiv ℝ (fun q => Ω.pullback B q (i.removeNth v)) p (v i) = Ω'.pullback B p v) :
    F.IsExtDeriv 𝒟 Ω Ω' where
  contDiffOn hU hB h𝒟 := contDiffOn_alternating_of_apply (h hU hB h𝒟).1
  extDeriv_eq {P _ _ _ U B} hU hB h𝒟 p hp := by
    obtain ⟨h1, h2⟩ := h hU hB h𝒟
    have h3 := (contDiffOn_alternating_of_apply h1).contDiffAt (hU.mem_nhds hp)
    ext v
    exact (extDeriv_apply (h3.differentiableAt (by simp)) v).trans (h2 p hp v)

/-- The exterior derivative of forms of degree one. -/
theorem isExtDeriv_ofLinear {f : (M → V) → (M → V) →ₗ[ℝ] ℝ} {Ω' : SectionForm M V 2}
    (h : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → V}, IsOpen U → F.IsSmoothFamily U B → MapsTo B U 𝒟 →
        ∃ g : P → P → ℝ, (∀ w, ∀ p ∈ U, f (B p) (variation B p w) = g w p) ∧
          (∀ w, ContDiffOn ℝ ∞ (g w) U) ∧ ∀ p ∈ U, ∀ v w, fderiv ℝ (g w) p v - fderiv ℝ (g v) p w =
            Ω' (B p) ![variation B p v, variation B p w]) :
    F.IsExtDeriv 𝒟 (.ofLinear f) Ω' :=
  isExtDeriv_of_apply fun {P _ _ _ U B} hU hB h𝒟 => by
    obtain ⟨g, h0, h1, h2⟩ := h hU hB h𝒟
    refine ⟨fun v => (h1 (v 0)).congr (h0 (v 0)), fun p hp v => ?_⟩
    have h3 : (fun i => variation B p (v i)) = ![variation B p (v 0), variation B p (v 1)] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have h4 (w : P) : (fun q => f (B q) (variation B q w)) =ᶠ[𝓝 p] g w :=
      Filter.eventually_of_mem (hU.mem_nhds hp) (h0 w)
    rw [SectionForm.pullback_apply, h3, ← h2 p hp, Fin.sum_univ_two, sub_eq_add_neg,
      ← (h4 _).fderiv_eq, ← (h4 _).fderiv_eq, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul]
    rfl

end

namespace IsExtDeriv

variable {Ω Ω₁ : SectionForm M V k} {Ω' Ω₁' : SectionForm M V (k + 1)} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P} {B : P → M → V}

theorem differentiableAt (h : F.IsExtDeriv 𝒟 Ω Ω') (hU : IsOpen U) (hB : F.IsSmoothFamily U B)
    (h𝒟 : MapsTo B U 𝒟) {p : P} (hp : p ∈ U) : DifferentiableAt ℝ (Ω.pullback B) p :=
  ((h.contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

theorem mono {𝒟' : Set (M → V)} (h : F.IsExtDeriv 𝒟 Ω Ω') (h𝒟 : 𝒟' ⊆ 𝒟) :
    F.IsExtDeriv 𝒟' Ω Ω' where
  contDiffOn hU hB hB' := h.contDiffOn hU hB (hB'.mono_right h𝒟)
  extDeriv_eq hU hB hB' := h.extDeriv_eq hU hB (hB'.mono_right h𝒟)

theorem add (h : F.IsExtDeriv 𝒟 Ω Ω') (h₁ : F.IsExtDeriv 𝒟 Ω₁ Ω₁') :
    F.IsExtDeriv 𝒟 (Ω + Ω₁) (Ω' + Ω₁') where
  contDiffOn hU hB h𝒟 := (h.contDiffOn hU hB h𝒟).add (h₁.contDiffOn hU hB h𝒟)
  extDeriv_eq hU hB h𝒟 p hp := by
    rw [SectionForm.pullback_add, extDeriv_add (h.differentiableAt hU hB h𝒟 hp)
      (h₁.differentiableAt hU hB h𝒟 hp), h.extDeriv_eq hU hB h𝒟 p hp, h₁.extDeriv_eq hU hB h𝒟 p hp]
    rfl

theorem const_smul (h : F.IsExtDeriv 𝒟 Ω Ω') (c : ℝ) : F.IsExtDeriv 𝒟 (c • Ω) (c • Ω') where
  contDiffOn hU hB h𝒟 := (h.contDiffOn hU hB h𝒟).const_smul c
  extDeriv_eq hU hB h𝒟 p hp := by
    rw [SectionForm.pullback_smul, _root_.extDeriv_smul, h.extDeriv_eq hU hB h𝒟 p hp]
    rfl

/-- **Derivatives are closed.** -/
theorem closed (h : F.IsExtDeriv 𝒟 Ω Ω') : F.IsExtDeriv 𝒟 Ω' 0 where
  contDiffOn {P _ _ _ U B} hU hB h𝒟 := by
    have h1 := (h.contDiffOn hU hB h𝒟).fderiv_of_isOpen hU (m := ∞) (by simp)
    exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ).contDiff.comp_contDiffOn
      h1).congr fun p hp => (h.extDeriv_eq hU hB h𝒟 p hp).symm
  extDeriv_eq {P _ _ _ U B} hU hB h𝒟 p hp := by
    have h1 : Ω'.pullback B =ᶠ[𝓝 p] _root_.extDeriv (Ω.pullback B) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => (h.extDeriv_eq hU hB h𝒟 q hq).symm
    rw [h1.extDeriv_eq]
    exact extDeriv_extDeriv_apply ((h.contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

/-- **Forms that see the sections only through a linear map** have the derivatives of those which
they come from. -/
theorem comap {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {n' : ℕ} {T' : MetricFrame I' N n'} {F' : MetricBundle T' W}
    {𝒟' : Set (N → W)} {L : (M → V) →ₗ[ℝ] N → W}
    (hL : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {U : Set P} {B : P → M → V}, IsOpen U → F.IsSmoothFamily U B → MapsTo B U 𝒟 →
        F'.IsSmoothFamily U (fun q => L (B q)) ∧ MapsTo (fun q => L (B q)) U 𝒟' ∧
          ∀ p ∈ U, variation (fun q => L (B q)) p = L ∘ₗ variation B p)
    {Ω : SectionForm N W k} {Ω' : SectionForm N W (k + 1)} (h : F'.IsExtDeriv 𝒟' Ω Ω') :
    F.IsExtDeriv 𝒟 (Ω.comap L) (Ω'.comap L) where
  contDiffOn hU hB h𝒟 := by
    obtain ⟨h1, h2, h3⟩ := hL hU hB h𝒟
    exact (h.contDiffOn hU h1 h2).congr fun p hp => SectionForm.pullback_comap (h3 p hp) Ω
  extDeriv_eq {P _ _ _ U B} hU hB h𝒟 p hp := by
    obtain ⟨h1, h2, h3⟩ := hL hU hB h𝒟
    have h4 : (Ω.comap L).pullback B =ᶠ[𝓝 p] Ω.pullback fun q => L (B q) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => SectionForm.pullback_comap (h3 q hq) Ω
    rw [h4.extDeriv_eq, h.extDeriv_eq hU h1 h2 p hp, SectionForm.pullback_comap (h3 p hp)]

/-- **The derivative of a product** whose first factor is closed. -/
theorem wedge (h : F.IsExtDeriv 𝒟 Ω 0) {β : SectionForm M V l} {β' : SectionForm M V (l + 1)}
    (hβ : F.IsExtDeriv 𝒟 β β') : F.IsExtDeriv 𝒟 (Ω.wedge β) ((-1 : ℝ) ^ k • Ω.wedge β') where
  contDiffOn {P _ _ _ U B} hU hB h𝒟 := by
    obtain ⟨W, hW⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (E := P) (A := ℝ) (p := k) (q := l)
    refine ((W.contDiff.comp_contDiffOn (h.contDiffOn hU hB h𝒟)).clm_apply
      (hβ.contDiffOn hU hB h𝒟)).congr fun p _ => ?_
    rw [SectionForm.pullback_wedge, Function.comp_apply, hW]
  extDeriv_eq {P _ _ _ U B} hU hB h𝒟 p hp := by
    obtain ⟨W, hW⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (E := P) (A := ℝ) (p := k) (q := l)
    have h1 : (Ω.wedge β).pullback B = fun p => W (Ω.pullback B p) (β.pullback B p) :=
      funext fun p => by rw [SectionForm.pullback_wedge, hW]
    have h2 := W.hasFDerivAt_of_bilinear (h.differentiableAt hU hB h𝒟 hp).hasFDerivAt
      (hβ.differentiableAt hU hB h𝒟 hp).hasFDerivAt
    ext v
    have h3 := WedgeAlgebra.alternatizeUncurryFin_wedgeAt_left (A := ℝ)
      (D := fderiv ℝ (Ω.pullback B) p) (b := β.pullback B p)
      (L := W.precompL _ (fderiv ℝ (Ω.pullback B) p) (β.pullback B p)) (fun w => by simp [hW]) v
    have h4 := WedgeAlgebra.alternatizeUncurryFin_wedgeAt_right (A := ℝ) (a := Ω.pullback B p)
      (D := fderiv ℝ (β.pullback B) p)
      (L := W.precompR _ (Ω.pullback B p) (fderiv ℝ (β.pullback B) p)) (fun w => by simp [hW]) v
    have h5 : wedgeAt (_root_.extDeriv (Ω.pullback B) p) (β.pullback B p) = 0 := by
      have h0 := WedgeAlgebra.wedgeAt_smul_left (0 : ℝ) (_root_.extDeriv (Ω.pullback B) p)
        (β.pullback B p)
      rw [zero_smul, zero_smul] at h0
      rw [h.extDeriv_eq hU hB h𝒟 p hp]
      exact h0
    have h6 := hβ.extDeriv_eq hU hB h𝒟 p hp
    rw [_root_.extDeriv] at h5 h6
    rw [h1, _root_.extDeriv, h2.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.add_apply, h3, h4, h5, h6, SectionForm.pullback_smul,
      Pi.smul_apply, SectionForm.pullback_wedge]
    exact add_zero _

end IsExtDeriv

end MetricBundle

end FurtherProofs.InstantonKnot

end
