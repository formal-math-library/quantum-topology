/-
Tame almost complex structures with prescribed pieces.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.ComplexPart
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Tame almost complex structures with prescribed pieces

Let `η` be a smooth nondegenerate two-form on a manifold.  An endomorphism `A` of a tangent space
is tamed by `η` if `η (v, A v)` is positive for all `v ≠ 0`.  This is a convex condition, so smooth
fields of tame endomorphisms can be glued with a partition of unity; their complex parts are almost
complex structures, and they are tame again.

## Main results

* `exists_complexStructure`: a tame field of endomorphisms gives a tame almost complex structure,
  which agrees with it wherever its square is `-1`.
* `exists_isTamedAt_eq`: a tame complex structure on an open set extends from a closed part of it.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The two-form `η` tames the endomorphism `A` of the tangent space at `x`. -/
def IsTamedAt (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ v, v ≠ 0 → 0 < η x ![v, A v]

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The two-form at a point as a pairing. -/
def pairingAt (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (show E [⋀^Fin 2]→L[ℝ] ℝ from η x).toContinuousMultilinearMap.curryLeft

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pairing has the values of the two-form. -/
theorem pairingAt_apply (x : M) (u v : E) :
    pairingAt η x u v = (show E [⋀^Fin 2]→L[ℝ] ℝ from η x) ![u, v] := by
  simp only [pairingAt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  exact congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from η x) (funext fun i => by fin_cases i <;> rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pairing is alternating. -/
theorem pairingAt_self (x : M) (v : E) : pairingAt η x v v = 0 := by
  rw [pairingAt_apply]
  exact (show E [⋀^Fin 2]→L[ℝ] ℝ from η x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl
    (by decide)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A mean of tame endomorphisms is tame. -/
theorem isTamedAt_add {x : M} {A B : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : IsTamedAt η x A) (hB : IsTamedAt η x B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsTamedAt η x (a • A + b • B) := by
  let A' : E →L[ℝ] E := A
  let B' : E →L[ℝ] E := B
  intro (v : E) hv
  have h1 : 0 < pairingAt η x v (A' v) := (hA v hv).trans_eq (pairingAt_apply x v (A' v)).symm
  have h2 : 0 < pairingAt η x v (B' v) := (hB v hv).trans_eq (pairingAt_apply x v (B' v)).symm
  refine lt_of_lt_of_eq ?_ (pairingAt_apply x v ((a • A' + b • B') v))
  rw [add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rw [hab]; linarith
  · linarith [mul_pos ha h1, mul_nonneg hb h2.le]

/-- **Tame complex structures are a smooth retract of tame endomorphisms.** -/
theorem exists_complexStructure {A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (A x))
    (ht : ∀ x, IsTamedAt η x (A x)) :
    ∃ J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (J x)) ∧
      (∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∀ x, IsTamedAt η x (J x)) ∧
      ∀ x, (A x).comp (A x) = -ContinuousLinearMap.id ℝ (TangentSpace I x) → J x = A x := by
  have hcE : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A' : M → E →L[ℝ] E := fun x => A x
  have hu : ∀ x, IsUnreal (A' x) := fun x =>
    isUnreal_of_pos (pairingAt_self (η := η) x) fun v hv =>
      (ht x v hv).trans_eq (pairingAt_apply x v (A' x v)).symm
  let J' : M → E →L[ℝ] E := fun x => complexPart (A' x)
  have h1 : ∀ x, J' x * J' x = -1 := fun x => complexPart_mul_self (hu x)
  have h2 : ∀ x, ∀ v : E, v ≠ 0 → 0 < (show E [⋀^Fin 2]→L[ℝ] ℝ from η x) ![v, J' x v] :=
    fun x v hv => (pos_complexPart (pairingAt_self (η := η) x) (fun w hw =>
      (ht x w hw).trans_eq (pairingAt_apply x w (A' x w)).symm) v hv).trans_eq
      (pairingAt_apply x v (J' x v))
  have h3 : ∀ x, A' x * A' x = -1 → J' x = A' x := fun x hx => complexPart_eq_self (hu x) hx
  refine ⟨J', fun x₀ => ?_, h1, h2, h3⟩
  set e := trivializationAt (E →L[ℝ] E)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
  set t := trivializationAt E (TangentSpace I : M → Type _) x₀
  let Φ : ∀ x, x ∈ e.baseSet → (E →L[ℝ] E) →A[ℝ] (E →L[ℝ] E) := fun x hx =>
    (show E ≃L[ℝ] E from t.continuousLinearEquivAt ℝ x hx.1).conjContinuousAlgEquiv
  have key : ∀ x (hx : x ∈ e.baseSet) (B : E →L[ℝ] E),
      (e ⟨x, (B : TangentSpace I x →L[ℝ] TangentSpace I x)⟩).2 = Φ x hx B :=
    fun x hx B => ContinuousLinearMap.inCoordinates_eq hx.1 hx.1
  have hcoord : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => (e ⟨x, (A' x : TangentSpace I x →L[ℝ] TangentSpace I x)⟩).2) x₀ :=
    (e.contMDiffAt_section_iff hx₀).1 (hA x₀)
  refine (e.contMDiffAt_section_iff hx₀).2 ?_
  have hc : ContDiffAt ℝ ∞ (complexPart : (E →L[ℝ] E) → E →L[ℝ] E)
      (e ⟨x₀, (A' x₀ : TangentSpace I x₀ →L[ℝ] TangentSpace I x₀)⟩).2 :=
    contDiffOn_complexPart.contDiffAt (isOpen_setOf_isUnreal.mem_nhds
      (key x₀ hx₀ _ ▸ (hu x₀).map (Φ x₀ hx₀)))
  refine (ContDiffAt.comp_contMDiffAt (x := x₀) hc hcoord).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  exact (key x hx _).trans ((complexPart_map (hu x) (Φ x hx)).symm.trans
    (congrArg complexPart (key x hx _).symm))

/-- **Tame endomorphisms exist near each point.** -/
theorem exists_isTamedAt_near (hη : Manifold.IsSmoothForm I η)
    (hn : ∀ x v, (∀ w, η x ![v, w] = 0) → v = 0) (x₀ : M) :
    ∃ U ∈ 𝓝 x₀, ∃ A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (A x)) U ∧
      ∀ x ∈ U, IsTamedAt η x (A x) := by
  set t := trivializationAt E (TangentSpace I : M → Type _) x₀
  set e := trivializationAt (E →L[ℝ] E)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x₀
  have hfd : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) := FiniteDimensional.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ) (M₁ := fun _ => E)
      (M₂ := ℝ) ∘ₗ ContinuousAlternatingMap.toContinuousMultilinearMapLinear)
    (ContinuousMultilinearMap.toMultilinearMap_injective.comp
      ContinuousAlternatingMap.toContinuousMultilinearMap_injective)
  let b := Module.finBasis ℝ E
  let S : (E [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun g => ∑ i, (g.toContinuousLinearMap ![0, b i] 0).smulRight (b i)
      map_add' := fun g g' => by
        ext v
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        ext v
        simp [Finset.smul_sum, smul_smul] }
  have hS : ∀ (g : E [⋀^Fin 2]→L[ℝ] ℝ) v, S g v = ∑ i, g ![v, b i] • b i := fun g v => by
    have h : ∀ i, Function.update ![0, b i] 0 v = ![v, b i] := fun i => by
      funext j; fin_cases j <;> simp
    simp [S, h]
  let g : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
    (show E [⋀^Fin 2]→L[ℝ] ℝ from η x).compContinuousLinearMap (t.symmL ℝ x)
  have hg : ContMDiffOn I 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞ g (chartAt H x₀).source := by
    have h : ContMDiffOn I 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞
        (fun x => Manifold.formInChartB I x₀ η (extChartAt I x₀ x)) (chartAt H x₀).source :=
      (hη x₀).contMDiffOn.comp contMDiffOn_extChartAt fun x hx =>
        (extChartAt I x₀).map_source (by rwa [extChartAt_source])
    refine h.congr fun x hx => ?_
    have hx' : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
      (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
    unfold Manifold.formInChartB
    rw [hx']
    exact congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from η x).compContinuousLinearMap
      (TangentBundle.symmL_trivializationAt_eq_core hx)
  let A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x := fun x =>
    (t.symmL ℝ x).comp ((S (g x)).comp (t.continuousLinearMapAt ℝ x))
  refine ⟨(chartAt H x₀).source, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀), A,
    ?_, fun x hx v hv => ?_⟩
  · refine (e.contMDiffOn_section_iff (chartAt H x₀).open_source fun x hx => ⟨hx, hx⟩).2 ?_
    refine (S.toContinuousLinearMap.contMDiff.comp_contMDiffOn hg).congr fun x hx => ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change t.continuousLinearMapAt ℝ x (t.symmL ℝ x (S (g x) (t.continuousLinearMapAt ℝ x
      (t.symmL ℝ x v)))) = S (g x) v
    rw [t.continuousLinearMapAt_symmL hx, t.continuousLinearMapAt_symmL hx]
  · set v' := t.continuousLinearMapAt ℝ x v
    have h1 : t.symmL ℝ x v' = v := t.symmL_continuousLinearMapAt hx v
    have h2 : ∀ w, g x ![v', w] = η x ![v, t.symmL ℝ x w] := fun w => by
      refine congrArg (η x) (funext fun j => ?_)
      fin_cases j
      · exact h1
      · rfl
    have h3 : ∀ w, (g x).toContinuousLinearMap ![v', 0] 1 w = g x ![v', w] := fun w => by
      refine congrArg (g x) (funext fun j => ?_)
      fin_cases j <;> simp
    have h4 : η x ![v, A x v] = ∑ i, g x ![v', b i] ^ 2 := by
      refine (h2 (S (g x) v')).symm.trans ?_
      rw [← h3, hS, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h3, smul_eq_mul, sq]
    rw [h4]
    refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h => hv (hn x v fun w => ?_)
    have h5 : ∀ i, g x ![v', b i] = 0 := fun i =>
      pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm i (Finset.mem_univ i))
    have h6 : (g x).toContinuousLinearMap ![v', 0] 1 = 0 :=
      ContinuousLinearMap.coe_injective (b.ext fun i => (h3 _).trans (h5 i))
    have h7 := (h3 (t.continuousLinearMapAt ℝ x w)).symm.trans (DFunLike.congr_fun h6 _)
    rw [h2, t.symmL_continuousLinearMapAt hx] at h7
    exact h7

/-- **A tame almost complex structure with prescribed pieces.**  A complex structure which is tamed
by the two-form on an open set is, near a closed part of that set, the restriction of one that is
tamed everywhere. -/
theorem exists_isTamedAt_eq [T2Space M] [SigmaCompactSpace M] (hη : Manifold.IsSmoothForm I η)
    (hn : ∀ x v, (∀ w, η x ![v, w] = 0) → v = 0) {K U : Set M} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) {J₀ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (J₀ x)) U)
    (h₀ : ∀ x ∈ U, (J₀ x).comp (J₀ x) = -ContinuousLinearMap.id ℝ (TangentSpace I x))
    (ht : ∀ x ∈ U, IsTamedAt η x (J₀ x)) :
    ∃ J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) x (J x)) ∧
      (∀ x, (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∀ x, IsTamedAt η x (J x)) ∧ ∀ᶠ x in 𝓝ˢ K, J x = J₀ x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  let t : ∀ x : M, Set (TangentSpace I x →L[ℝ] TangentSpace I x) := fun x =>
    {A | IsTamedAt η x A ∧ (x ∈ closure V → A = J₀ x)}
  have hconv : ∀ x, Convex ℝ (t x) := fun x A hA B hB a b ha hb hab => by
    refine ⟨fun v hv => ?_, fun hx => ?_⟩
    · exact isTamedAt_add hA.1 hB.1 ha hb hab v hv
    · rw [hA.2 hx, hB.2 hx, ← add_smul, hab, one_smul]
  obtain ⟨A, hA⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (F_fiber := E →L[ℝ] E) (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) t hconv
    fun x₀ => by
      by_cases hx : x₀ ∈ U
      · exact ⟨U, hU.mem_nhds hx, J₀, hs, fun y hy => ⟨ht y hy, fun _ => rfl⟩⟩
      · obtain ⟨W, hW, B, hB, hBt⟩ := exists_isTamedAt_near hη hn x₀
        refine ⟨W ∩ (closure V)ᶜ, inter_mem hW (isClosed_closure.isOpen_compl.mem_nhds
          fun h => hx (hVU h)), B, hB.mono inter_subset_left, fun y hy =>
            ⟨hBt y hy.1, fun h => absurd h hy.2⟩⟩
  obtain ⟨J, hJ, hJ2, hJt, hJA⟩ := exists_complexStructure A.contMDiff fun x => (hA x).1
  refine ⟨J, hJ, hJ2, hJt, ?_⟩
  filter_upwards [hV.mem_nhdsSet.2 hKV] with x hx
  have hx' := subset_closure hx
  rw [← (hA x).2 hx']
  exact hJA x (by rw [(hA x).2 hx']; exact h₀ x (hVU hx'))

end FurtherProofs.TautFoliation
