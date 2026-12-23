/-
Bundles over an orbifold which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group

/-!
# Bundles which are the same near a closed set

Two bundles of quaternion algebras over a Riemannian four-orbifold are the same off a compact set.
Then their ends are the same, and perturbations which only depend on the connection on a closed set
off this compact set are perturbations for both.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative F' F C`: the bundles are the same near `C`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.ends`: the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.carryTerm`: a perturbation.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.carryFamily`: a family of perturbations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.carryTerm_eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.term_carryFamily`: they agree with the given
  ones.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The bundles `F'` and `F` over the same Riemannian orbifold are the same off a compact set which
does not meet `C`, and they are isomorphic near each point. -/
structure QuaternionBundle.IsRelative {n : ℕ} {T T' : MetricFrame I M n} (F' : QuaternionBundle T')
    (F : QuaternionBundle T) (C : Set M) : Prop where
  isIdentification_frame : T'.IsIdentification T (.refl M)
  exists_isIdentification : ∃ (K : Set M) (hK : IsClosed K), IsCompact K ∧ Disjoint K C ∧
    F'.toMetricBundle.IsIdentification F.toMetricBundle (.ofSet Kᶜ hK.isOpen_compl)
  exists_isBundleMap (x : M) : ∃ (O : Set M) (hO : IsOpen O) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]), x ∈ O ∧
      F'.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b

namespace QuaternionBundle.IsRelative

variable {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M}
  (h : F'.IsRelative F C)

include h in
/-- A smaller set. -/
theorem mono {C' : Set M} (hC : C' ⊆ C) : F'.IsRelative F C' where
  isIdentification_frame := h.isIdentification_frame
  exists_isIdentification := by
    obtain ⟨K, hK, hKc, hKC, hF⟩ := h.exists_isIdentification
    exact ⟨K, hK, hKc, hKC.mono_right hC, hF⟩
  exists_isBundleMap := h.exists_isBundleMap

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

include h in
/-- An end of `F` on which both bundles agree is one of `F'`. -/
theorem isIdentification_endAt (W : F.Ends N ε) (hW : ∀ x, 0 < W.time x → x ∈ C) (k : κ) :
    (N k).bundle.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle (W.endAt k).map := by
  obtain ⟨K, hK, -, hKC, hF⟩ := h.exists_isIdentification
  refine (W.endAt k).isIdentification.trans_ofSet hF.symm fun x hx hxK =>
    disjoint_left.1 hKC hxK (hW x ?_)
  exact W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hx⟩)

/-- The ends of `F` as those of `F'`. -/
def ends (W : F.Ends N ε) (hW : ∀ x, 0 < W.time x → x ∈ C) : F'.Ends N ε where
  endAt k :=
    { map := (W.endAt k).map
      mem_source_map := (W.endAt k).mem_source_map
      isIdentification := h.isIdentification_endAt W hW k }
  sign_mul_self := W.sign_mul_self
  time := W.time
  isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
    W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩

end Ends

variable [I.Boundaryless]

/-- Each bundle is the same as itself. -/
theorem refl {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) (C : Set M) :
    F.IsRelative F C where
  isIdentification_frame := F.toMetricBundle.isIdentification_refl.toIsIdentification
  exists_isIdentification := ⟨∅, isClosed_empty, isCompact_empty, empty_disjoint C,
    F.toMetricBundle.isIdentification_ofSet _⟩
  exists_isBundleMap x := by
    obtain ⟨b, hb⟩ := one_mem F.automorphisms
    exact ⟨univ, isOpen_univ, 1, b, mem_univ x, by rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl]⟩

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

include h in
/-- **Perturbations within `C`** are carried over. -/
theorem exists_perturbation (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C) :
    ∃ P' : Perturbation F', P'.support = P.support ∧
      (∀ f, P'.majorant.toFun f = C.indicator (P.majorant.toFun (C.indicator f))) ∧
      ∀ A A' : M → FormSpace, F.IsConnection A → F'.IsConnection A' → EqOn A A' C →
        P'.toFun A' = P.toFun A := by
  obtain ⟨K, hK, hKc, hKC, hF⟩ := h.exists_isIdentification
  set j : OpenPartialHomeomorph M M := .ofSet Kᶜ hK.isOpen_compl
  have hj : (OpenPartialHomeomorph.refl M).restr Kᶜ ≈ j :=
    ⟨by simp [j, hK.isOpen_compl.interior_eq], fun _ _ => rfl⟩
  obtain ⟨δ, χ, χ', hχ, h1⟩ :=
    (hF.toIsIdentification.of_eqOnSource hj).exists_isSharedCutoff_of_isCompact rfl rfl hKc hC
      fun x hx => disjoint_left.1 hKC hx
  have hF' := hF.of_eqOnSource hj
  obtain ⟨P', -, h3, h4⟩ := hχ.symm.exists_perturbation h1 hF'.symm (fun f g => hP.eqOn) hC
    hP.support_subset
  have h5 (A : M → FormSpace) (x : M) : P'.toFun A x =
      Kᶜ.indicator (P.toFun fun y => χ' y • A y) x := by
    rw [h4, show ((OpenPartialHomeomorph.refl M).restr Kᶜ).symm.target = Kᶜ from hj.1]
    rfl
  refine ⟨{ P' with
    support := P.support
    eq_zero := fun {A x} hx => ?_ }, rfl, fun f => ?_, fun A A' hA hA' hAA' => funext fun x => ?_⟩
  · rw [h5]
    exact indicator_apply_eq_zero.2 fun _ => P.eq_zero hx
  · refine (h3 f).trans ?_
    rw [show ((OpenPartialHomeomorph.refl M).restr Kᶜ).symm '' C = C from image_id C]
    rfl
  · refine (h5 _ x).trans ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (not_not.2 hx),
        P.eq_zero fun h => disjoint_left.1 hKC hx (hP.support_subset h)]
    · rw [indicator_of_mem hx]
      refine congrFun (hP.toFun_eq ?_ hA fun y hy => ?_) x
      · refine ⟨hχ.symm.isSmooth_smul_comp hF'.symm.forms hA'.1, fun y i => ?_⟩
        show (χ' y • A' y i).re = 0
        rw [Quaternion.re_smul, hA'.2, smul_zero]
      · beta_reduce
        rw [(h1 y hy).eq_of_nhds, Pi.one_apply, one_smul, hAA' hy]

/-- The perturbation `P` of `F` as one of `F'`. -/
def carryTerm (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C) : Perturbation F' :=
  (h.exists_perturbation hC hP).choose

theorem support_carryTerm (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C) :
    (h.carryTerm hC hP).support = P.support :=
  (h.exists_perturbation hC hP).choose_spec.1

theorem majorant_carryTerm (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C)
    (f : M → ℝ≥0∞) : (h.carryTerm hC hP).majorant.toFun f =
      C.indicator (P.majorant.toFun (C.indicator f)) :=
  (h.exists_perturbation hC hP).choose_spec.2.1 f

/-- On connections which agree on `C` both perturbations have the same values. -/
theorem carryTerm_eq (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C)
    {A A' : M → FormSpace} (hA : F.IsConnection A) (hA' : F'.IsConnection A') (h' : EqOn A A' C) :
    (h.carryTerm hC hP).toFun A' = P.toFun A :=
  (h.exists_perturbation hC hP).choose_spec.2.2 A A' hA hA' h'

/-- The perturbation of `F'` lies in `C`. -/
theorem isWithin_carryTerm (hC : IsClosed C) {P : Perturbation F} (hP : P.IsWithin C) :
    (h.carryTerm hC hP).IsWithin C where
  support_subset := (h.support_carryTerm hC hP).trans_subset hP.support_subset
  eqOn hfg x _ := by rw [h.majorant_carryTerm, h.majorant_carryTerm, indicator_congr hfg]

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- The family `P` of perturbations of `F` as one of `F'`. -/
def carryFamily (hC : IsClosed C) (hP : P.IsWithin C) : Family F' Λ where
  metric l := h.isIdentification_frame.carryMetric (P.metric l)
  isSmoothFamily_metric :=
    h.isIdentification_frame.isSmoothFamily_carryMetric P.isSmoothFamily_metric
  core := P.core
  isCompact_core := P.isCompact_core
  metric_eq_one l _ hx := P.metric_eq_one l hx
  fixedTerm := h.carryTerm hC hP.fixedTerm
  Index := P.Index
  localTerm m := h.carryTerm hC (hP.localTerm m)
  hasCompactDomain m := by
    obtain ⟨L, hL, h1⟩ := P.hasCompactDomain m
    refine ⟨L, hL, fun f g hfg => ?_⟩
    rw [majorant_carryTerm, majorant_carryTerm, h1 _ (C.indicator g) fun x hx => ?_]
    exact indicator_eq_indicator Iff.rfl (hfg hx)
  support_subset m := (h.support_carryTerm hC _).trans_subset (P.support_subset m)
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient

/-- The family of `F'` lies in `C`. -/
theorem isWithin_carryFamily (hC : IsClosed C) (hP : P.IsWithin C) :
    (h.carryFamily hC hP).IsWithin C :=
  ⟨h.isWithin_carryTerm hC hP.fixedTerm, fun m => h.isWithin_carryTerm hC (hP.localTerm m)⟩

/-- On connections which agree on `C` both families have the same terms. -/
theorem term_carryFamily (hC : IsClosed C) (hP : P.IsWithin C) {A A' : M → FormSpace}
    (hA : F.IsConnection A) (hA' : F'.IsConnection A') (h' : EqOn A A' C) (l : Λ) :
    (h.carryFamily hC hP).term l A' = P.term l A :=
  funext fun x => congrArg₂ (· + ·) (congrFun (h.carryTerm_eq hC hP.fixedTerm hA hA' h') x)
    (Finset.sum_congr rfl fun m _ =>
      congrArg _ (congrFun (h.carryTerm_eq hC (hP.localTerm m) hA hA' h') x))

end QuaternionBundle.IsRelative

/-- **Perturbations within a closed set** also lie in larger sets, if their majorant is cut off. -/
theorem Perturbation.IsWithin.exists_forall_isWithin [I.Boundaryless] [T2Space M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {C : Set M} {P : Perturbation F} (hP : P.IsWithin C)
    (hC : IsClosed C) :
    ∃ P' : Perturbation F, P'.support = P.support ∧
      (∀ f, P'.majorant.toFun f = C.indicator (P.majorant.toFun (C.indicator f))) ∧
        (∀ A, F.IsConnection A → P'.toFun A = P.toFun A) ∧ ∀ S, C ⊆ S → P'.IsWithin S := by
  have h := QuaternionBundle.IsRelative.refl F C
  refine ⟨h.carryTerm hC hP, h.support_carryTerm hC hP, h.majorant_carryTerm hC hP,
    fun A hA => h.carryTerm_eq hC hP hA hA fun _ _ => rfl, fun S hS =>
      ⟨(h.support_carryTerm hC hP).trans_subset (hP.support_subset.trans hS), fun hfg x _ => ?_⟩⟩
  rw [h.majorant_carryTerm, h.majorant_carryTerm, indicator_congr fun y hy => hfg (hS hy)]

end FurtherProofs.Orbifold
