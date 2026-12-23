/-
Regular solutions on isomorphic bundles over a four-orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension

/-!
# Regular solutions on isomorphic bundles

Two bundles over a four-orbifold with cylindrical ends are the same near a closed set, which
contains the ends, and they are isomorphic by a gauge transformation far out.  If the solutions of
small dimension on the one bundle are regular, then so are those on the other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_problemIsomorphism`,
  `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.exists_isomorphism`: isomorphic
  bundles have isomorphic problems.
* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.isRegularTo`: regular solutions.
-/

open scoped Manifold Quaternion Topology
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply norm_formMap_one)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {C : Set M} {x : M} {u : M → ℍ[ℝ]}

/-- Smooth sections of a bundle which is the same near `C`. -/
private theorem isSmoothAt_iff (h : F'.IsRelative F C) (hx : x ∈ C) :
    F'.IsSmoothAt u x ↔ F.IsSmoothAt u x := by
  obtain ⟨K, hK, -, hKC, e⟩ := h.exists_isIdentification
  exact e.isSmoothAt_comp_iff (disjoint_right.1 hKC hx)

/-- Gauge transforms on a bundle which is the same near `C`. -/
private theorem gaugeTransform_eq (h : F'.IsRelative F C) (hx : x ∈ C) (hu : F.IsSmoothAt u x)
    (A : M → FormSpace) : F'.gaugeTransform u A x = F.gaugeTransform u A x := by
  obtain ⟨K, hK, -, hKC, e⟩ := h.exists_isIdentification
  refine PiLp.ext fun i => ?_
  rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply]
  exact congrArg (_ + (u x)⁻¹ * ·) (e.deriv_comp (disjoint_right.1 hKC hx) hu.isDiffAt i)

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T T₁ T₂ : MetricFrame I M 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {C : Set M} {r : ℝ} {x : ∀ k, (N k).CriticalClass}

omit [Finite κ] in
/-- **The limits are the same** on isomorphic bundles. -/
private theorem mem_withLimits (h₁ : F₁.IsRelative F C) (h₂ : F₂.IsRelative F C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hr : 0 < r) {g : M → ℍ[ℝ]}
    {A A' : M → FormSpace} (hA' : F₂.IsConnection A')
    (hg : ∀ x, r < W.time x → (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ A' x = F.gaugeTransform g A x)
    (hA : A ∈ (h₁.ends W hWC).withLimits x) : A' ∈ (h₂.ends W hWC).withLimits x := by
  obtain ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, hc⟩ := hA
  obtain ⟨D, hD⟩ := hn.exists_norm_le
  have h0 {y : M} (hy : r < W.time y) : g y ≠ 0 :=
    norm_ne_zero_iff.1 ((hg y hy).1.2.trans_ne one_ne_zero)
  have hw {y : M} (hy : r < W.time y) : F.IsSmoothAt (g⁻¹ * u) y :=
    QuaternionBundle.isSmoothAt_mul (QuaternionBundle.isSmoothAt_inv (hg y hy).1.1 (h0 hy))
      ((isSmoothAt_iff h₁ (hWC y (hr.trans hy))).1 (hu.1.isSmoothAt y))
  have key {y : M} (hy : r < W.time y) :
      F₂.gaugeTransform (g⁻¹ * u) A' y = F₁.gaugeTransform u A y := by
    have h1 : g * (g⁻¹ * u) =ᶠ[𝓝 y] u := by
      filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds hy]
        with z hz
      simp [h0 hz]
    rw [gaugeTransform_eq h₂ (hWC y (hr.trans hy)) (hw hy),
      QuaternionBundle.gaugeTransform_apply_congr _ (hg y hy).2,
      ← QuaternionBundle.gaugeTransform_mul_apply (hg y hy).1.1.isDiffAt (hw hy).isDiffAt (h0 hy),
      QuaternionBundle.gaugeTransform_congr h1, gaugeTransform_eq h₁ (hWC y (hr.trans hy))
        ((isSmoothAt_iff h₁ (hWC y (hr.trans hy))).1 (hu.1.isSmoothAt y))]
  refine mem_withLimits_of_far (Φ := (h₂.ends W hWC).toEnd) (B := A₀) (w := g⁻¹ * u) (t := r)
    (C := D) (h₂.ends W hWC).isEndSystem hA' hc (fun y hy => ⟨⟨(isSmoothAt_iff h₂
      (hWC y (hr.trans hy))).2 (hw hy), ?_⟩, (key hy).symm ▸ hD y⟩) ?_
  · rw [Pi.mul_apply, norm_mul, hu.2, mul_one, Pi.inv_apply, norm_inv, (hg y hy).1.2, inv_one]
  · have h1 := hn.memLp_two.restrict {y | r < W.time y}
    rw [h₁.isIdentification_frame.volume_eq, ← h₂.isIdentification_frame.volume_eq] at h1
    refine h1.ae_eq ((ae_restrict_mem (measurableSet_lt measurable_const
      W.isEndSystem.contMDiff.continuous.measurable)).mono fun y hy => ?_)
    exact congrArg (· - A₀ y) (key hy).symm

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

section

variable {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {g : M → ℍ[ℝ]}
  (hU : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b)
  (hg : ∀ᶠ y in 𝓝ˢ {y | r ≤ W.time y},
    (F.IsSmoothAt g y ∧ ‖g y‖ = 1) ∧ ∀ q, U y q = (g y)⁻¹ * q * g y)
include hU hg

/-- **Solutions on isomorphic bundles.**  A bounded connection with limits on the one bundle
corresponds to one on the other bundle under an isomorphism, for which the reference connections
differ by a bounded form.  This is the given isomorphism up to a gauge transformation. -/
private theorem exists_bounded (hr : 0 < r) (h₁ : F₁.IsRelative F C) (h₂ : F₂.IsRelative F C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) {A : M → FormSpace} (hA : F₁.theory.IsField A)
    (hx : A ∈ (h₁.ends W hWC).withLimits x) :
    ∃ v ∈ F₂.gaugeGroup, ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : M → FormSpace),
      F₁.IsBundleMap F₂ (.refl M) V (fun _ => 1) c ∧ (∀ y q, V y q = (v y)⁻¹ * U y q * v y) ∧
      (∃ D, ∀ y, ‖c y‖ ≤ D) ∧
      (∀ᶠ y in 𝓝ˢ {y | r ≤ W.time y}, (F.IsSmoothAt (g * v) y ∧ ‖(g * v) y‖ = 1) ∧
        ∀ q, V y q = ((g * v) y)⁻¹ * q * (g * v) y) ∧
      ∃ B ∈ (h₂.ends W hWC).withLimits x,
        A = fun y => formMap 1 ((V y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B y) + c y := by
  have hrC : {y | r ≤ W.time y} ⊆ C := fun y hy => hWC y (hr.trans_le hy)
  obtain ⟨O, hO, hrO, hOg, hOA⟩ := hU.exists_isOpen (h₁.mono hrC) (h₂.mono hrC) hg
  have hU' := hU
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl] at hU'
  obtain ⟨A', h3, h4, -⟩ := hU'.exists_eq hA.1
  have hA' : F₂.IsConnection A' := ⟨MetricBundle.isSmooth_iff.2 fun x => (h4 x (mem_univ x)).1,
    fun x => (h4 x (mem_univ x)).2⟩
  obtain ⟨A₀, R, hA₀, ⟨v, hv, hn⟩, hc⟩ := mem_withLimits h₁ h₂ hWC hr hA' (fun y hy =>
    ⟨(hOg y (hrO hy.le)).1, (hOA A A' hA' h3).2 y (hrO hy.le)⟩) hx
  obtain ⟨D, hD⟩ := hA.2
  obtain ⟨D₀, hD₀⟩ := (h₂.ends W hWC).exists_norm_le hA₀ hc
  obtain ⟨D₁, hD₁⟩ := hn.exists_norm_le
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv
  have hv' := QuaternionBundle.inv_mem_gaugeGroup hv
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hv.2 y)
  have hV' := QuaternionBundle.isBundleMap_of_mem_gaugeGroup hv' (U := fun y => (V y).symm)
    fun y q => by rw [LinearIsometryEquiv.symm_symm, hV, inv_inv]
  have h5 : F₂.gaugeTransform (fun y => (v y)⁻¹) (F₂.gaugeTransform v A') = A' := by
    have h6 : (v * fun y => (v y)⁻¹) = 1 := funext fun y => mul_inv_cancel₀ (h0 y)
    rw [← QuaternionBundle.gaugeTransform_mul hv hv', h6, QuaternionBundle.gaugeTransform_one]
  have h6 (y : M) (i : Fin 4) : A' y i = V y (F₂.gaugeTransform v A' y i) +
      F₂.gaugeTransform (fun y => (v y)⁻¹) 0 y i := by
    conv_lhs => rw [← h5]
    rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply (A := 0)]
    simp [hV]
  have h7 (y : M) : A y = formMap 1 (((U y).trans (V y).symm).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F₂.gaugeTransform v A' y) + (b y + formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (F₂.gaugeTransform (fun y => (v y)⁻¹) 0 y)) := PiLp.ext fun i => by
    simp only [h3 y, PiLp.add_apply, formMap_one_apply, h6]
    simp [add_comm, add_left_comm]
  have h8 (y : M) (q : ℍ[ℝ]) : (V y).symm q = (v y)⁻¹ * q * v y := by
    rw [LinearIsometryEquiv.symm_apply_eq, hV]
    simp [mul_assoc, h0 y]
  refine ⟨v, hv, fun y => (U y).trans (V y).symm, _, by simpa using hU.trans hV',
    fun y q => h8 y _, ⟨D + (D₁ + D₀), fun y => ?_⟩, ?_, F₂.gaugeTransform v A',
      ⟨A₀, R, hA₀, .of_isNear hn, hc⟩, funext h7⟩
  · rw [eq_sub_of_add_eq' (h7 y).symm]
    refine (norm_sub_le _ _).trans (add_le_add (hD y) ?_)
    rw [norm_formMap_one]
    exact (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hD₁ y) (hD₀ y))
  · have h9 : {y | 0 < W.time y} ∈ 𝓝ˢ {y | r ≤ W.time y} :=
      (isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhdsSet.2
        fun y hy => hr.trans_le hy
    filter_upwards [hO.mem_nhdsSet.2 hrO, h9] with y hy hy'
    obtain ⟨h10, h11⟩ := hOg y hy
    refine ⟨⟨QuaternionBundle.isSmoothAt_mul h10.1 ((isSmoothAt_iff h₂ (hWC y hy')).1
      (hv.1.isSmoothAt y)), by rw [Pi.mul_apply, norm_mul, h10.2, hv.2, mul_one]⟩, fun q => ?_⟩
    refine (h8 y (U y q)).trans ?_
    rw [h11]
    simp [mul_assoc]

/-- **Isomorphic bundles have isomorphic problems**, as the perturbations lie far out, where the
isomorphism of the bundles is a gauge transformation.  Up to a gauge transformation of the second
bundle it carries a given connection to one with the same limits. -/
theorem QuaternionBundle.IsBundleMap.exists_problemIsomorphism (hr : 0 < r)
    (h₁ : F₁.IsRelative F C) (h₂ : F₂.IsRelative F C) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hPC : P.IsWithin C) (hPr : P.IsWithin {x | r ≤ W.time x})
    {A : M → FormSpace} (hA : F₁.theory.IsField A) (hx : A ∈ (h₁.ends W hWC).withLimits x) :
    ∃ v ∈ F₂.gaugeGroup, ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : M → FormSpace)
      (e : ((h₂.carryFamily hC hPC).problem fun _ _ => ()).Isomorphism
        ((h₁.carryFamily hC hPC).problem fun _ _ => ())),
      F₁.IsBundleMap F₂ (.refl M) V (fun _ => 1) c ∧ (∀ y q, V y q = (v y)⁻¹ * U y q * v y) ∧
      (∀ᶠ y in 𝓝ˢ {y | r ≤ W.time y}, (F.IsSmoothAt (g * v) y ∧ ‖(g * v) y‖ = 1) ∧
        ∀ q, V y q = ((g * v) y)⁻¹ * q * (g * v) y) ∧
      (∀ B, e.field B = fun y => formMap 1 ((V y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B y) + c y) ∧
      ∃ B ∈ (h₂.ends W hWC).withLimits x, e.field B = A := by
  have hrC : {y | r ≤ W.time y} ⊆ C := fun y hy => hWC y (hr.trans_le hy)
  obtain ⟨v, hv, V, c, hV, hVU, hc, hg', B, hB, hAB⟩ := exists_bounded hU hg hr h₁ h₂ hWC hA hx
  obtain ⟨O, hO, hrO, hOg, hOA⟩ := hV.exists_isOpen (h₁.mono hrC) (h₂.mono hrC) hg'
  have hT : T₁.IsIdentification T₂ (.refl M) := by
    simpa using h₁.isIdentification_frame.trans h₂.isIdentification_frame.symm
  obtain ⟨e, he⟩ := hV.exists_isomorphism (P := (h₂.carryFamily hC hPC).problem fun _ _ => ())
    (P' := (h₁.carryFamily hC hPC).problem fun _ _ => ()) hT hc (fun _ _ => rfl) (fun _ _ => rfl)
    fun l A' y hA' => PiLp.ext fun i => by
      obtain ⟨h3, h4⟩ := hOA _ A' hA' fun _ => rfl
      rw [formMap_one_apply]
      refine (LinearIsometryEquiv.eq_symm_apply _).2 ?_
      exact (h₁.equation_eq_apply h₂ hC hPC (isClosed_le continuous_const
        W.isEndSystem.contMDiff.continuous) hrC hPr hO hrO hOg
          ((hV.isConnection_iff hT.isPositive rfl rfl).2 hA') hA' h3 h4 l y i).symm
  exact ⟨v, hv, V, c, e, hV, hVU, hg', he, B, hB, (he B).trans hAB.symm⟩

end

/-- **Isomorphic bundles have isomorphic problems**, if the isomorphism is a gauge transformation
where the perturbations lie.  It can be chosen so that a given connection corresponds to one with
the same limits. -/
theorem QuaternionBundle.AreIsomorphicAlong.exists_isomorphism
    (h : F.AreIsomorphicAlong {x | r ≤ W.time x} F₁ F₂) (hr : 0 < r) (h₁ : F₁.IsRelative F C)
    (h₂ : F₂.IsRelative F C) (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hPC : P.IsWithin C) (hPr : P.IsWithin {x | r ≤ W.time x}) {A : M → FormSpace}
    (hA : F₁.theory.IsField A) (hx : A ∈ (h₁.ends W hWC).withLimits x) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (g : M → ℍ[ℝ])
      (e : ((h₂.carryFamily hC hPC).problem fun _ _ => ()).Isomorphism
        ((h₁.carryFamily hC hPC).problem fun _ _ => ())),
      F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b ∧
      (∀ᶠ y in 𝓝ˢ {y | r ≤ W.time y},
        (F.IsSmoothAt g y ∧ ‖g y‖ = 1) ∧ ∀ q, U y q = (g y)⁻¹ * q * g y) ∧
      (∀ B, e.field B = fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (B y) + b y) ∧
      ∃ B ∈ (h₂.ends W hWC).withLimits x, e.field B = A := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  obtain ⟨v, -, V, c, e, hV, -, hVg, he⟩ :=
    hU.exists_problemIsomorphism hg hr h₁ h₂ hC hWC hPC hPr hA hx
  exact ⟨V, c, g * v, e, hV, hVg, he⟩

/-- **Regular problems on isomorphic bundles.** -/
theorem QuaternionBundle.AreIsomorphicAlong.isRegularTo
    (h : F.AreIsomorphicAlong {x | r ≤ W.time x} F₁ F₂) (hr : 0 < r) (h₁ : F₁.IsRelative F C)
    (h₂ : F₂.IsRelative F C) (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hPC : P.IsWithin C) (hPr : P.IsWithin {x | r ≤ W.time x}) {K : Set Λ} {k : ℤ}
    (h' : ((h₂.carryFamily hC hPC).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (h₂.ends W hWC).withLimits x ∧ z.1 ∈ K} k) :
    ((h₁.carryFamily hC hPC).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (h₁.ends W hWC).withLimits x ∧ z.1 ∈ K} k := by
  intro z hz
  obtain ⟨U, b, g, e, -, -, -, B, hB, he⟩ :=
    h.exists_isomorphism hr h₁ h₂ hC hWC hPC hPr hz.1.isField hz.2.1
  refine (e.isRegularTo_iff (K := {z})).2 (h'.mono fun w hw => ?_) z ⟨hz.1, rfl⟩
  obtain rfl : e.pairs w = z := hw
  have h1 : w.2 = B := e.field.injective he.symm
  exact ⟨h1 ▸ hB, hz.2.2⟩

end FurtherProofs.Orbifold
