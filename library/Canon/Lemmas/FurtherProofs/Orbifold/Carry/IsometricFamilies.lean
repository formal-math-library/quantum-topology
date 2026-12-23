/-
Families of equations on isometric orbifolds with isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.EndFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.FormOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.GivenFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ComposedIsomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.LivingFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans

/-!
# Families of equations on isometric orbifolds with isomorphic bundles

Two isometric four-orbifolds with ends have the same frames off a compact set.  Let a bundle over
one of them be isomorphic to a bundle over the other one, and on the ends by isomorphisms of the
bundles of the slices.  Then each family of metrics and perturbations on the one orbifold which has
no terms in the compact set is isomorphic to a family on the other one, for the other bundle.

## Main result

* `FurtherProofs.Orbifold.exists_isomorphicFamily`: **the family**, with its limits and its
  coherent orientations, also those which belong to a two-form.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (carried fieldForm formMap formMap_formMap productMatrix)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Operators which are carried over twice. -/
private theorem carried_trans {X Y X' Y' X'' Y'' U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup X'']
    [NormedSpace ℝ X''] [NormedAddCommGroup Y''] [NormedSpace ℝ Y''] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : X ≃L[ℝ] X') (a' : X' ≃L[ℝ] X'')
    (b : Y ≃L[ℝ] Y') (b' : Y' ≃L[ℝ] Y'') (S : X × U →L[ℝ] Y × W) :
    carried (a.trans a') (b.trans b') S = carried a' b' (carried a b S) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] {T' : MetricFrame I' N 4}

/-- The metric of the frames. -/
private theorem isIsometry_stretch_one {i : OpenPartialHomeomorph N M} (h : T'.IsIsometry T i) :
    (T'.stretch 1).IsIsometry T i := fun x hx => by
  obtain ⟨e, he, h1⟩ := h x hx
  refine ⟨e, he, h1.contMDiffOn, h1.contMDiffOn_symm, fun y hy => ?_⟩
  obtain ⟨R, hR, h2⟩ := h1.exists_turn y hy
  refine ⟨R, hR, fun k => Eq.trans (congrArg _ ?_) (h2 k)⟩
  show ∑ m, (1 : Matrix (Fin 4) (Fin 4) ℝ) k m • T'.cover.frame m y = T'.cover.frame k y
  simp [Matrix.one_apply]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [T2Space N]
  [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N] {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {S : κ → SliceDatum J} {ε : κ → ℝ} {B : ∀ k, QuaternionBundle (S k).frame}
  {Q : ∀ k, SliceTerm (B k)} {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (W : F.Ends (fun k => (S k).withBundle (B k) (Q k)) ε) (W' : F'.Ends S ε) {j : M ≃ₜ N}
  {K : Set M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : ℝ} {Λ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **Families on isometric orbifolds with isomorphic bundles.**  On the ends the isomorphism is
that of the slices.  Off a compact set, where there are no terms, the frames of the metrics
agree. -/
theorem exists_isomorphicFamily (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (b k))
    (hQ : ∀ k A, (S k).bundle.IsConnection A →
      (Q k).function ((hV k).carry A) = (S k).term.function A)
    (hK : IsCompact K) (hj : T.IsIsometry T' j.toOpenPartialHomeomorph)
    (hjK : T.IsIdentification T' (j.toOpenPartialHomeomorph.restr Kᶜ))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.toMetricBundle.IsCovered F'.toMetricBundle j.toOpenPartialHomeomorph U)
    (hjW : ∀ k t y, 0 < ε k * t → j ((W.endAt k).map (t, y)) = (W'.endAt k).map (t, y))
    (hR : 0 ≤ R) (hUV : ∀ k t y, R < ε k * t →
      lift ((W.endAt k).map (t, y)) ∈ (regular : Set (Cover I M)) →
        U ((W.endAt k).map (t, y)) = V k y)
    {P : Family F Λ} {c : ℝ} (hc : 0 ≤ c) (hP : P.IsCylindricalAfter W c) {C : Set M}
    (hC : IsClosed C) (hKC : ∀ x ∈ K, x ∉ C ∧ W.time x ≤ 0)
    (hPQ : F.LivesOn C P.fixedTerm.toFun) (hPC : ∀ l, F.LivesOn C (P.term l))
    (hG : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ l, (P.metric l).toFun y = 1) :
    ∃ (V' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : M → Matrix (Fin 4) (Fin 4) ℝ) (d : M → FormSpace)
      (P' : Family F' Λ) (e : (P'.problem fun _ _ => ()).Isomorphism (P.problem fun _ _ => ())),
      F.IsBundleMap F' j.toOpenPartialHomeomorph V' D d ∧ (∀ x ∉ K, D x = 1) ∧
      (∀ x, lift x ∈ (regular : Set (Cover I M)) → V' x = U x) ∧
      P'.IsCylindrical W' ∧ (∀ l x, (P'.metric l).toFun (j x) = (P.metric l).toFun x) ∧
      (∀ A x, e.field A x = formMap (D x) ((V' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x)) + d x) ∧
      (∀ l A, F'.IsConnection A → ∀ x, P.term l (e.field A) x =
        formMap 1 ((V' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P'.term l A (j x))) ∧
      (∀ A (x : ∀ k, (S k).CriticalClass),
        e.field A ∈ W.withLimits (fun k => (hV k).classes (hQ k) (x k)) ↔ A ∈ W'.withLimits x) ∧
      ∀ {r : κ → ℕ} {δ : ∀ k, (S k).CriticalClass → ZMod 2} {o : ∀ k, (S k).Signs}
        {o' : ∀ k, ((S k).withBundle (B k) (Q k)).Signs},
        (∀ k, (hV k).CarriesSigns (hQ k) (o k) (o' k)) →
        ∀ {σ : ∀ x, P.Signs (W.withLimits x)},
        W.IsCoherent r (fun k s => δ k (((hV k).classes (hQ k)).symm s)) o' P σ →
        ∃ σ' : ∀ x, P'.Signs (W'.withLimits x), W'.IsCoherent r δ o P' σ' ∧
          (∀ x, e.IsTurned (σ' x) (σ fun k => (hV k).classes (hQ k) (x k)) 1) ∧
          ∀ {s : ∀ k, (S k).NormalSigns} {s' : ∀ k, ((S k).withBundle (B k) (Q k)).NormalSigns}
            {w : F.TwoForm} {w' : F'.TwoForm} {l₀ : Λ}, (∀ k, (s k).Gives (δ k) (o k)) →
            (∀ k, (hV k).CarriesNormalSigns (hQ k) (s k) (s' k)) →
            W'.IsAtEnds (fun k => (s k).unitForm) w' → (∀ x, (P.metric l₀).toFun x = 1) →
            (∀ᵐ x ∂T.volume, productMatrix (fieldForm (w.toFun x)) * D x =
              D x * productMatrix (fieldForm (w'.toFun (j x)))) →
            (∀ k, (S k).term.IsRegular) → (∀ j k, ε j = ε k → r j = r k → j = k) →
            W.IsOrientedBy s' r w σ → W'.IsOrientedBy s r w' σ' := by
  obtain ⟨F₁, W₁, V₁, d₁, h₁, h₂, hW, hVU⟩ := exists_isEquivalence_of_isIsometry W W' hV hK hj hjK
    hmul hU (fun x hx => (hKC x hx).2) hjW hR hUV
  -- the copy of the family
  have hjW₁ (k : κ) (t : ℝ) (y : (S k).Slice) (ht : 0 < ε k * t) :
      j.symm.toOpenPartialHomeomorph ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) := by
    rw [hW.map_eq k ht, ← hjW k t y ht]
    exact j.symm_apply_apply _
  have hK₁ : ∀ y ∈ j '' K, j.symm.toOpenPartialHomeomorph y ∈ K := by
    rintro - ⟨x, hx, rfl⟩
    exact ((j.symm_apply_apply x).symm ▸ hx : j.symm (j x) ∈ K)
  have hG₁ (y : N) (hy : y ∈ j '' K) := hG _ (hK₁ y hy)
  have hKW₁ (y : N) (hy : y ∈ j '' K) : W₁.time y ≤ c := by
    have h3 := h₁.max_time_eq (W := W) (W' := W₁) hjW₁ hc hc y
    rw [max_eq_left ((hKC _ (hK₁ y hy)).2.trans hc)] at h3
    exact max_eq_left_iff.1 h3.symm
  have hC₁ (y : N) (hy : y ∈ j '' K) := (hKC _ (hK₁ y hy)).1
  obtain ⟨P₁, hP₁, hPP₁, -⟩ := h₁.exists_isCopyAt hC hC₁ hjW₁ hKW₁ hc (G := 1) (fun _ _ => rfl)
    (fun _ => .one) hP hG₁ hPQ hPC
  have hI₁ := h₁.isImage_of_isCopyAt (isIsometry_stretch_one (MetricFrame.IsIsometry.symm hj))
    (fun _ _ => rfl) hG₁ hPP₁ hC₁
  -- the family for the other bundle
  obtain ⟨P', hP', hPP', hPt⟩ := h₂.exists_family_of_isCarried hW hV hQ hP₁.isCylindrical
  have hI₂ : h₂.IsImage (P'.problem fun _ _ => ()) (P₁.problem fun _ _ => ()) :=
    ⟨fun l x => congr(($hPP' l).toFun x).symm, fun l A x hA => hPt l A hA x, fun _ _ => rfl⟩
  let e₁ := (hI₁.transfer P.continuous_metric P₁.continuous_metric).isomorphism
  let e := hI₂.transfer.isomorphism.trans e₁.symm
  have he (A : N → FormSpace) : h₁.carry (e.field A) = h₂.carry A :=
    e₁.field.apply_symm_apply (h₂.carry A)
  have he' (A : N → FormSpace) (x : M) : e.field A x = formMap (h₁.matrix (j x))⁻¹
      ((V₁ (j x)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x)) + formMap (h₁.matrix (j x))⁻¹ (.id ℝ ℍ[ℝ])
        (d₁ (j x) - h₁.shift (j x)) := by
    rw [h₁.carry.eq_symm_apply.2 (he A)]
    show formMap (h₁.matrix (j x))⁻¹ _ (h₂.carry A (j x) - h₁.shift (j x)) = _
    rw [h₂.carry_apply, add_sub_assoc, map_add, formMap_formMap]
    simp
  refine ⟨fun x => V₁ (j x), fun x => (h₁.matrix (j x))⁻¹, fun x => formMap (h₁.matrix (j x))⁻¹
    (.id ℝ ℍ[ℝ]) (d₁ (j x) - h₁.shift (j x)), P', e, ?_, fun x hx => ?_, hVU, hP', fun l x => ?_,
    he', fun l A hA x => ?_, fun A x => ?_, fun {r δ o o'} ho {σ} hσ => ?_⟩
  · have h3 := (h₁.isBundleMap.symm h₁.isPositive).trans h₂.isBundleMap
    convert h3 using 2
    · exact (OpenPartialHomeomorph.trans_refl _).symm
    · rfl
    · exact (mul_one _).symm
    · exact (map_sub _ _ _).trans (neg_add_eq_sub _ _).symm
  · beta_reduce
    rw [h₁.matrix_eq_one fun ⟨y, hy, h⟩ => hx (j.injective h ▸ hy), inv_one]
  · rw [hPP', (hPP₁ l).metric_eq]
    exact (mul_one _).trans (congrArg _ (j.symm_apply_apply x))
  · have hA' := h₂.isConnection_carry.2 hA
    have hA₁ := h₁.isConnection_carry.1 ((he A).symm ▸ hA')
    refine Eq.trans ?_ (hPt l A hA (j x))
    refine Eq.trans (congrArg _ (j.symm_apply_apply x).symm) ((hPP₁ l).term_eq (j x) hA' hA₁
      fun y hy => ?_).symm
    exact (congrFun (he A) y).symm.trans (h₁.carry_eq fun hy' => hC₁ y hy' hy)
  · exact (h₁.carry_mem_withLimits (W := W) (W' := W₁) hjW₁).symm.trans
      (he A ▸ h₂.carry_mem_withLimits_iff hW hV hQ)
  · have h3 (l : Λ) (y : N) : h₁.turn (P₁.metric l) (P.metric l) y = h₁.matrix y := by
      have h4 : (P₁.metric l).toFun y = (P.metric l).toFun (j.symm y) :=
        ((hPP₁ l).metric_eq y).trans (mul_one _)
      rw [QuaternionBundle.IsEquivalence.turn, h4]
      show _ * _ * ((P.metric l).toFun (j.symm y))⁻¹ = _
      by_cases hy : y ∈ j '' K
      · have h5 : (P.metric l).toFun (j.symm y) = 1 := (hG₁ y hy).self_of_nhds l
        rw [h5, one_mul, inv_one, mul_one]
      · rw [h₁.matrix_eq_one hy, mul_one]
        exact Matrix.mul_nonsing_inv _ ((P.metric l).det_pos _).ne'.isUnit
    have hl (l l' : Λ) (y : N) (_ : lift (I := I') y ∈ regular) := (h3 l y).trans (h3 l' y).symm
    have hm₁ := hI₁.isMatching_symm (W := W) (W' := W₁) hjW₁ hl 0
    have hm₂ := QuaternionBundle.IsTurn.isMatching_carry hV hQ hW hI₂ 0
    have hσ' : W'.IsCoherent r δ o P' (hm₂.signs (hm₁.signs σ)) :=
      hm₂.isCoherent_signs_of_isPullback
        (fun k s => congrArg (δ k) (((hV k).classes (hQ k)).symm_apply_apply s))
        (fun k X Y => (ho k).exists_isPullback X Y) (hm₁.isCoherent_signs hσ)
    refine ⟨hm₂.signs (hm₁.signs σ), hσ', fun x => ?_, fun {s s' w w' l₀} hs hss hw' hl₀ hw hS hr
      hσw => QuaternionBundle.IsTurn.isOrientedBy_signs hI₁ hI₂ hV hQ hW hjW₁ hl hP.isCylindrical
        hP' hl₀ (fun y => ?_) hss ?_ hS hr hw' hσ' hs hσw⟩
    rotate_left
    · rw [hPP', (hPP₁ l₀).metric_eq]
      exact (mul_one _).trans (hl₀ _)
    · filter_upwards [(h₁.ae_iff _).2 hw] with y hy
      have h4 : (h₁.matrix y).det = 1 :=
        h3 0 y ▸ (Matrix.mem_specialOrthogonalGroup_iff.1 (hI₁.turn_mem 0 y)).2
      replace h4 : IsUnit (h₁.matrix y).det := h4 ▸ isUnit_one
      have h5 : j (j.symm.toOpenPartialHomeomorph y) = y := j.apply_symm_apply y
      rw [h5] at hy
      rw [← Matrix.mul_nonsing_inv_cancel_left _ (productMatrix _ * _) h4, ← Matrix.mul_assoc _ _
        (h₁.matrix y), ← hy, Matrix.nonsing_inv_mul_cancel_right _ _ h4]
    · intro z z' hz hzz' p q L hL hi
      refine Eq.trans ?_ (one_mul _).symm
      have h4 : carried e.jets (e.values z.1.1) L = carried
          (hI₁.transfer P.continuous_metric P₁.continuous_metric).jets.symm
          ((hI₁.transfer P.continuous_metric P₁.continuous_metric).values 0).symm
          (carried hI₂.transfer.jets (hI₂.transfer.values 0) L) := by
        rw [← hI₁.values_eq hl z.1.1 0]
        exact carried_trans _ _ _ _ L
      exact congrArg₂ (fun z L => (σ _).sign z L) (Subtype.ext hzz') h4

end FurtherProofs.Orbifold
