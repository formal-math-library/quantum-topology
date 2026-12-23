import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Analysis.RCLike.Basic

/-!
# The relator near a representation with central infinitesimal centraliser

Let `Z` be a subspace of the centre of the Lie algebra.  Near a point of `G ^ (2g)` at which the
relator is `1` and the vectors fixed by the images of the generators are those of `Z`, they stay
those of `Z` and the differential of the relator has rank at most its rank at the point.  The two
cases in use are the centre and the vectors fixed by the whole group, which is smaller when the
group is not connected.

## Main results

* `Goldman.rightLogDeriv_translatedFamily_relator`: the variation of the relator.
* `Goldman.eventually_fixedSpace_eq`: having a given central centraliser is an open condition.
* `Goldman.range_fderiv_relatorCoord`: the range of the differential at the point.
* `Goldman.ker_fderiv_relatorCoord`: its kernel.
* `Goldman.eventually_finrank_fderiv_relatorCoord_le`: the rank near the point.
* `Goldman.invariants_chartAdRep_le_center`: the vectors fixed by the whole group are central.
* `Goldman.invariants_chartAdRep_eq_center`: in a connected group they are the whole centre.
-/

open Set Filter Function LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {g : ℕ}

/-- The family of homomorphisms of a free group given by translating the chart at the identity
to the values `x₀` on the generators. -/
def translatedFamily (x₀ : Fin g ⊕ Fin g → G) (ξ : Fin g ⊕ Fin g → E) :
    FreeGroup (Fin g ⊕ Fin g) →* G :=
  FreeGroup.lift fun i => x₀ i * param I G (ξ i)

/-- The coordinates of `x₀` in the translated chart. -/
abbrev basePoint (g : ℕ) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] :
    Fin g ⊕ Fin g → E :=
  fun _ => origin I G

/-- The relator of the surface group of genus `g` in the free group. -/
def freeRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  commutatorPrefix (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i)) g

/-- The relator of the translated family, read in the chart at the identity. -/
def relatorCoord (x₀ : Fin g ⊕ Fin g → G) (ξ : Fin g ⊕ Fin g → E) : E :=
  chart I G (translatedFamily I x₀ ξ (freeRelator g))

/-- A homomorphism maps products of commutators to products of commutators. -/
theorem map_commutatorPrefix {Γ Δ : Type*} [Group Γ] [Group Δ] (φ : Γ →* Δ) (a b : Fin g → Γ)
    (n : ℕ) : φ (commutatorPrefix a b n) = commutatorPrefix (φ ∘ a) (φ ∘ b) n := by
  simp [commutatorPrefix, map_list_prod, List.map_take, List.map_ofFn, comp_def,
    map_commutatorElement]

variable (G) in
/-- The centre of the Lie algebra, in terms of the structure form. -/
def centerSubmodule : Submodule 𝕜 E :=
  LinearMap.ker (structureForm I G).flip.toLinearMap

/-- Membership in the centre. -/
theorem mem_centerSubmodule {z : E} :
    z ∈ centerSubmodule I G ↔ ∀ a, structureForm I G a z = 0 := by
  simp [centerSubmodule, ContinuousLinearMap.ext_iff]

variable [LieGroup I ∞ G] [I.Boundaryless]

/-- The adjoint action as a representation of the group. -/
def chartAdRep : Representation 𝕜 G E where
  toFun k := (chartAd I k).toLinearMap
  map_one' := by ext; simp
  map_mul' k l := by ext; simp [chartAd_mul]

/-- The values of the adjoint representation. -/
@[simp] theorem chartAdRep_apply (k : G) (z : E) : chartAdRep I k z = chartAd I k z := rfl

/-- The centre is stable under the adjoint action. -/
theorem chartAd_mem_centerSubmodule (k : G) {z : E} (hz : z ∈ centerSubmodule I G) :
    chartAd I k z ∈ centerSubmodule I G := by
  rw [mem_centerSubmodule] at hz ⊢
  intro a
  rw [← chartAd_apply_inv I k a, ← chartAd_structureForm, hz, map_zero]

/-- Along a smooth map on a preconnected open set the action on a central vector is constant. -/
theorem chartAd_inv_eq_of_mem_centerSubmodule {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] {y : P → G} {O : Set P} (hO : IsOpen O) (hO' : IsPreconnected O)
    (hy : ∀ q ∈ O, ContMDiffAt 𝓘(𝕜, P) I ∞ y q) {z : E} (hz : z ∈ centerSubmodule I G)
    {p q : P} (hp : p ∈ O) (hq : q ∈ O) : chartAd I (y q)⁻¹ z = chartAd I (y p)⁻¹ z := by
  have hd : ∀ r ∈ O, DifferentiableAt 𝕜 (fun r => chartAd I (y r)⁻¹) r := fun r hr =>
    (contDiffAt_chartAd I (hy r hr).inv).differentiableAt (by simp)
  let _ : NormedSpace ℝ P := .restrictScalars ℝ 𝕜 P
  refine hO.is_const_of_fderiv_eq_zero hO'
    (fun r hr => ((hd r hr).clm_apply (differentiableAt_const z)).differentiableWithinAt)
    (fun r hr => ?_) hq hp
  ext u
  rw [fderiv_clm_apply (hd r hr) (differentiableAt_const z)]
  simp [fderiv_chartAd_inv I (Eventually.mono (hO.mem_nhds hr) hy),
    mem_centerSubmodule I |>.1 (chartAd_mem_centerSubmodule I (y r)⁻¹ hz)]

/-- The vectors fixed by the whole group are central. -/
theorem invariants_chartAdRep_le_center :
    Representation.invariants (chartAdRep (G := G) I) ≤ centerSubmodule I G := by
  intro z hz
  rw [Representation.mem_invariants] at hz
  refine (mem_centerSubmodule I).2 fun a => ?_
  have hy : ∀ᶠ q in 𝓝 (origin I G), ContMDiffAt 𝓘(𝕜, E) I ∞ (param I G) q :=
    ((isOpen_extChartAt_target (I := I) (1 : G)).eventually_mem (mem_extChartAt_target 1)).mono
      fun q hq => contMDiffAt_param I hq
  have hd := ((contDiffAt_chartAd I hy.self_of_nhds.inv).differentiableAt (by simp))
  have h := fderiv_chartAd_inv I hy a z
  have h0 : fderiv 𝕜 (fun q => chartAd I (param I G q)⁻¹ z) (origin I G) = 0 := by
    rw [show (fun q => chartAd I (param I G q)⁻¹ z) = fun _ => z from funext fun q => hz _]
    exact fderiv_const_apply z
  rw [fderiv_clm_apply hd (differentiableAt_const z)] at h0
  have h1 : fderiv 𝕜 (fun q => chartAd I (param I G q)⁻¹) (origin I G) a z = 0 := by
    simpa using DFunLike.congr_fun h0 a
  rw [h1] at h
  simpa [show logDeriv I (param I G) (origin I G) = ContinuousLinearMap.id 𝕜 E from
    chartLogDeriv_origin I G] using h.symm

/-- In a connected group the adjoint action fixes the centre of the Lie algebra. -/
theorem chartAd_apply_of_mem_centerSubmodule [PreconnectedSpace G] {z : E}
    (hz : z ∈ centerSubmodule I G) (k : G) : chartAd I k z = z := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hloc : IsLocallyConstant fun k : G => chartAd I k⁻¹ z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun k => ?_
    let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_extChartAt_target (I := I) (1 : G)) _ (mem_extChartAt_target 1)
    have hmul : Tendsto (fun k' => k' * k⁻¹) (𝓝 k) (𝓝 1) :=
      (continuous_mul_const k⁻¹).tendsto' _ _ (mul_inv_cancel k)
    filter_upwards [hmul.eventually (extChartAt_source_mem_nhds (I := I) (1 : G)),
      hmul.eventually ((continuousAt_extChartAt (I := I) (1 : G)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr))] with k' h1 h2
    have h := chartAd_inv_eq_of_mem_centerSubmodule I Metric.isOpen_ball
      (convex_ball _ r).isPreconnected (y := fun q => param I G q * k)
      (fun q hq => (contMDiffAt_param I (hball hq)).mul contMDiffAt_const) hz
      (Metric.mem_ball_self hr) h2
    rwa [param_origin, one_mul, show param I G (extChartAt I (1 : G) (k' * k⁻¹)) = k' * k⁻¹ from
      (extChartAt I (1 : G)).left_inv h1, inv_mul_cancel_right] at h
  simpa using hloc.apply_eq_of_preconnectedSpace k⁻¹ 1

/-- In a connected group the vectors fixed by the whole group are those of the centre. -/
theorem invariants_chartAdRep_eq_center [PreconnectedSpace G] :
    Representation.invariants (chartAdRep (G := G) I) = centerSubmodule I G :=
  le_antisymm (invariants_chartAdRep_le_center I) fun _ hz k =>
    chartAd_apply_of_mem_centerSubmodule I hz k

/-- The values of the translated family are smooth near the base point. -/
theorem eventually_contMDiffAt_translatedFamily (x₀ : Fin g ⊕ Fin g → G) :
    ∀ᶠ ξ in 𝓝 (basePoint I g G), (∀ i, ξ i ∈ (extChartAt I (1 : G)).target) ∧
      ∀ w, ContMDiffAt 𝓘(𝕜, Fin g ⊕ Fin g → E) I ∞ (fun η => translatedFamily I x₀ η w) ξ := by
  have h : ∀ᶠ ξ in 𝓝 (basePoint I g G), ∀ i, ξ i ∈ (extChartAt I (1 : G)).target :=
    eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (1 : G)).mem_nhds (mem_extChartAt_target 1))
  refine h.mono fun ξ hξ => ⟨hξ, fun w => ?_⟩
  have hgen : ∀ i, ContMDiffAt 𝓘(𝕜, Fin g ⊕ Fin g → E) I ∞
      (fun η : Fin g ⊕ Fin g → E => x₀ i * param I G (η i)) ξ := fun i =>
    contMDiffAt_const.mul ((contMDiffAt_param I (hξ i)).comp ξ
      ((contDiff_apply 𝕜 E i).contDiffAt.contMDiffAt))
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiffAt_const
  | of i => simpa [translatedFamily] using hgen i
  | inv_of i h => simpa [translatedFamily] using (hgen i).inv
  | mul v w hv hw =>
    simp only [map_mul]
    exact hv.mul hw

/-- The variation of a generator. -/
theorem rightLogDeriv_translatedFamily_of (x₀ : Fin g ⊕ Fin g → G) {ξ : Fin g ⊕ Fin g → E}
    (hξ : ∀ i, ξ i ∈ (extChartAt I (1 : G)).target) (i : Fin g ⊕ Fin g) :
    rightLogDeriv I (fun η => translatedFamily I x₀ η (FreeGroup.of i)) ξ =
      chartAd I (x₀ i * param I G (ξ i)) ∘L chartLogDeriv I G (ξ i) ∘L
        ContinuousLinearMap.proj i := by
  have hs := (contMDiffAt_param I (hξ i)).comp ξ ((contDiff_apply 𝕜 E i).contDiffAt.contMDiffAt)
  have heq : (fun η : Fin g ⊕ Fin g → E => chart I G (param I G (η i))) =ᶠ[𝓝 ξ]
      fun η => η i := by
    filter_upwards [(continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (hξ i))] with η hη
    exact (extChartAt I (1 : G)).right_inv hη
  simp only [rightLogDeriv, translatedFamily, FreeGroup.lift_apply_of, logDeriv_const_mul]
  rw [logDeriv_eq_chartLogDeriv_comp I (x := fun η : Fin g ⊕ Fin g → E => param I G (η i)) hs
      ((extChartAt I (1 : G)).map_target (hξ i)),
    heq.fderiv_eq, heq.eq_of_nhds,
    show fderiv 𝕜 (fun η : Fin g ⊕ Fin g → E => η i) ξ = ContinuousLinearMap.proj i from
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin g ⊕ Fin g => E) i).fderiv]

/-- The variation of the relator is the relator differential of those of the generators. -/
theorem rightLogDeriv_translatedFamily_relator (x₀ : Fin g ⊕ Fin g → G)
    {ξ : Fin g ⊕ Fin g → E}
    (hξ : ∀ w, ContMDiffAt 𝓘(𝕜, Fin g ⊕ Fin g → E) I ∞ (fun η => translatedFamily I x₀ η w) ξ)
    (v : Fin g ⊕ Fin g → E) :
    rightLogDeriv I (fun η => translatedFamily I x₀ η (freeRelator g)) ξ v =
      relatorDifferential ((chartAdRep I).comp (translatedFamily I x₀ ξ))
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
        (fun i => rightLogDeriv I (fun η => translatedFamily I x₀ η
            (FreeGroup.of (Sum.inl i))) ξ v,
          fun i => rightLogDeriv I (fun η => translatedFamily I x₀ η
            (FreeGroup.of (Sum.inr i))) ξ v) :=
  relatorDifferential_apply_cocycle
    (u := fun w => rightLogDeriv I (fun η => translatedFamily I x₀ η w) ξ v) fun a b => by
    simp [rightLogDeriv_map_mul I hξ, -map_mul]

/-- The vectors fixed by the generators under the translated family. -/
abbrev familyFixedSpace (x₀ : Fin g ⊕ Fin g → G) (ξ : Fin g ⊕ Fin g → E) : Submodule 𝕜 E :=
  fixedSpace ((chartAdRep I).comp (translatedFamily I x₀ ξ))
    (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))

/-- Being fixed by the generators, one index set at a time. -/
theorem mem_familyFixedSpace {x₀ : Fin g ⊕ Fin g → G} {ξ : Fin g ⊕ Fin g → E} {z : E} :
    z ∈ familyFixedSpace I x₀ ξ ↔ ∀ i, chartAd I (x₀ i * param I G (ξ i)) z = z := by
  simp [mem_fixedSpace, translatedFamily, Sum.forall, forall_and, chartAd_mul]

variable [FiniteDimensional 𝕜 E]

/-- Having exactly a given central subspace fixed is an open condition. -/
theorem eventually_fixedSpace_eq {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule I G)
    (x₀ : Fin g ⊕ Fin g → G) (h0 : familyFixedSpace I x₀ (basePoint I g G) = Z) :
    ∀ᶠ ξ in 𝓝 (basePoint I g G), familyFixedSpace I x₀ ξ = Z := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (eventually_contMDiffAt_translatedFamily I x₀)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl Z
  let T : (Fin g ⊕ Fin g → E) → Q →L[𝕜] (Fin g ⊕ Fin g → E) := fun ξ =>
    ContinuousLinearMap.pi fun i =>
      (chartAd I (x₀ i * param I G (ξ i)) - ContinuousLinearMap.id 𝕜 E) ∘L Q.subtypeL
  have hT : ContinuousAt T (basePoint I g G) := by
    refine continuousAt_clm_apply.2 fun q =>
      (contDiffAt_pi' (𝕜 := 𝕜) (n := ∞) fun i => ?_).continuousAt
    exact ((contDiffAt_chartAd I (by simpa [translatedFamily] using
      (eventually_contMDiffAt_translatedFamily I x₀).self_of_nhds.2 (FreeGroup.of i))).sub
        contDiffAt_const).clm_apply contDiffAt_const
  have hT0 : Injective (T (basePoint I g G)) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have hz : (q : E) ∈ familyFixedSpace I x₀ (basePoint I g G) :=
      (mem_familyFixedSpace I).2 fun i => sub_eq_zero.1 (congrFun hq i)
    exact Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint _ (h0 ▸ hz) q.2)
  filter_upwards [hT.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hT0),
    Metric.ball_mem_nhds _ hr] with ξ hξ hξr
  have hC : Z ≤ familyFixedSpace I x₀ ξ := fun z hz =>
    (mem_familyFixedSpace I).2 fun i => by
      have hy : ∀ η ∈ Metric.ball (basePoint I g G) r, ContMDiffAt 𝓘(𝕜, Fin g ⊕ Fin g → E) I ∞
          (fun η => (x₀ i * param I G (η i))⁻¹) η := fun η hη => by
        simpa [translatedFamily] using ((hball hη).2 (FreeGroup.of i)).inv
      let _ : NormedSpace ℝ (Fin g ⊕ Fin g → E) := .restrictScalars ℝ 𝕜 _
      have h := chartAd_inv_eq_of_mem_centerSubmodule I Metric.isOpen_ball
        (convex_ball _ r).isPreconnected hy (hZ hz) (Metric.mem_ball_self hr) hξr
      simp only [inv_inv] at h
      rw [h]
      exact (mem_familyFixedSpace I).1 (h0.symm ▸ hz) i
  refine le_antisymm (fun z hz => ?_) hC
  obtain ⟨c, hc, q, hq, rfl⟩ :=
    Submodule.mem_sup.1 (hQ.sup_eq_top ▸ Submodule.mem_top : z ∈ Z ⊔ Q)
  have hq' : T ξ ⟨q, hq⟩ = 0 := funext fun i => by
    have h1 := (mem_familyFixedSpace I).1 hz i
    have h2 := (mem_familyFixedSpace I).1 (hC hc) i
    rw [map_add, h2, add_right_inj] at h1
    simp [T, h1]
  have : q = 0 := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hξ _ hq')
  simpa [this] using hc

variable (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd I k a) (chartAd I k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

include hB hsym hnd in
/-- The range of the relator differential is the orthogonal of the fixed vectors. -/
theorem range_relatorDifferential_eq {Z : Submodule 𝕜 E} (x₀ : Fin g ⊕ Fin g → G)
    {ξ : Fin g ⊕ Fin g → E} (h : familyFixedSpace I x₀ ξ = Z) :
    LinearMap.range (relatorDifferential ((chartAdRep I).comp (translatedFamily I x₀ ξ))
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))) =
      B.toBilinForm.orthogonal Z := by
  rw [← h]
  exact range_relatorDifferential (fun w a b => hB _ a b)
    ⟨hnd, fun b hb => hnd b fun a => by rw [hsym]; exact hb a⟩
    fun a b hab => by rw [← hab]; exact hsym b a

include hB hsym hnd in
/-- At the base point the range of the differential of the relator is the orthogonal of the
fixed vectors. -/
theorem range_fderiv_relatorCoord {Z : Submodule 𝕜 E} (x₀ : Fin g ⊕ Fin g → G)
    (hR : translatedFamily I x₀ (basePoint I g G) (freeRelator g) = 1)
    (h0 : familyFixedSpace I x₀ (basePoint I g G) = Z) :
    LinearMap.range (fderiv 𝕜 (relatorCoord I x₀) (basePoint I g G)).toLinearMap =
      B.toBilinForm.orthogonal Z := by
  obtain ⟨hξ, hsm⟩ := (eventually_contMDiffAt_translatedFamily I x₀).self_of_nhds
  have hD : fderiv 𝕜 (relatorCoord I x₀) (basePoint I g G) =
      rightLogDeriv I (fun η => translatedFamily I x₀ η (freeRelator g)) (basePoint I g G) := by
    rw [rightLogDeriv, hR, chartAd_one, ContinuousLinearMap.id_comp, logDeriv_of_eq_one I
      (x := fun η => translatedFamily I x₀ η (freeRelator g)) hR]
    rfl
  rw [← range_relatorDifferential_eq I B hB hsym hnd x₀ h0, hD]
  ext e
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    rightLogDeriv_translatedFamily_relator I x₀ hsm]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨η, rfl⟩
    refine ⟨fun i => chartAd I (x₀ i)⁻¹ (Sum.elim η.1 η.2 i), congrArg _ ?_⟩
    have key : ∀ i, rightLogDeriv I (fun η => translatedFamily I x₀ η (FreeGroup.of i))
        (basePoint I g G) (fun i => chartAd I (x₀ i)⁻¹ (Sum.elim η.1 η.2 i)) =
        Sum.elim η.1 η.2 i := fun i => by
      rw [rightLogDeriv_translatedFamily_of I x₀ hξ]
      simp [chartLogDeriv_origin, chartAd_apply_inv]
    exact Prod.ext (funext fun i => key (Sum.inl i)) (funext fun i => key (Sum.inr i))

omit [FiniteDimensional 𝕜 E] in
/-- The kernel of the differential of the relator at the base point consists of the tangent vectors
whose variations on the generators satisfy the linearised relation. -/
theorem ker_fderiv_relatorCoord (x₀ : Fin g ⊕ Fin g → G)
    (hR : translatedFamily I x₀ (basePoint I g G) (freeRelator g) = 1) (v : Fin g ⊕ Fin g → E) :
    fderiv 𝕜 (relatorCoord I x₀) (basePoint I g G) v = 0 ↔
      relatorDifferential ((chartAdRep I).comp (translatedFamily I x₀ (basePoint I g G)))
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
        (fun i => chartAd I (x₀ (Sum.inl i)) (v (Sum.inl i)),
          fun i => chartAd I (x₀ (Sum.inr i)) (v (Sum.inr i))) = 0 := by
  obtain ⟨hξ, hsm⟩ := (eventually_contMDiffAt_translatedFamily I x₀).self_of_nhds
  have hD : fderiv 𝕜 (relatorCoord I x₀) (basePoint I g G) =
      rightLogDeriv I (fun η => translatedFamily I x₀ η (freeRelator g)) (basePoint I g G) := by
    rw [rightLogDeriv, hR, chartAd_one, ContinuousLinearMap.id_comp, logDeriv_of_eq_one I
      (x := fun η => translatedFamily I x₀ η (freeRelator g)) hR]
    rfl
  rw [hD, rightLogDeriv_translatedFamily_relator I x₀ hsm]
  simp [rightLogDeriv_translatedFamily_of I x₀ hξ, chartLogDeriv_origin]

include hB hsym hnd in
/-- Near the base point the rank of the differential of the relator is at most the rank there. -/
theorem eventually_finrank_fderiv_relatorCoord_le {Z : Submodule 𝕜 E}
    (hZ : Z ≤ centerSubmodule I G) (x₀ : Fin g ⊕ Fin g → G)
    (hR : translatedFamily I x₀ (basePoint I g G) (freeRelator g) = 1)
    (h0 : familyFixedSpace I x₀ (basePoint I g G) = Z) :
    ∀ᶠ ξ in 𝓝 (basePoint I g G), ContDiffAt 𝕜 ∞ (relatorCoord I x₀) ξ ∧
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 (relatorCoord I x₀) ξ).toLinearMap) ≤
      Module.finrank 𝕜
        (LinearMap.range (fderiv 𝕜 (relatorCoord I x₀) (basePoint I g G)).toLinearMap) := by
  have hsm := eventually_contMDiffAt_translatedFamily I x₀
  have hR0 := hsm.self_of_nhds.2 (freeRelator g)
  have hsrc := eventually_mem_chart I hR0.continuousAt hR
  have hK : ∀ᶠ ξ in 𝓝 (basePoint I g G),
      Injective (chartLogDeriv I G (relatorCoord I x₀ ξ)) := by
    refine (ContinuousAt.comp ?_ (contDiffAt_chart_comp_of_eq_one I hR0 hR).continuousAt)
      |>.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    · rw [hR]
      exact (contDiffAt_logDeriv I
        (contMDiffAt_param I (mem_extChartAt_target (1 : G)))).continuousAt
    · simp only [mem_ofPred_eq, comp_apply]
      rw [hR]
      show Injective (chartLogDeriv I G (origin I G))
      rw [chartLogDeriv_origin]
      exact fun a b h => h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hsm
  filter_upwards [hsm, hsrc, hK, eventually_fixedSpace_eq I hZ x₀ h0, Metric.ball_mem_nhds _ hr]
    with ξ hξ hs hinj hfix hξr
  refine ⟨contDiffAt_chart_comp I (hξ.2 _) (by simpa using hs), ?_⟩
  rw [range_fderiv_relatorCoord I B hB hsym hnd x₀ hR h0]
  have hθ : logDeriv I (fun η => translatedFamily I x₀ η (freeRelator g)) ξ =
      chartLogDeriv I G (relatorCoord I x₀ ξ) ∘L fderiv 𝕜 (relatorCoord I x₀) ξ :=
    logDeriv_eq_chartLogDeriv_comp I (hξ.2 _) hs
  calc Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 (relatorCoord I x₀) ξ).toLinearMap)
      = Module.finrank 𝕜 (Submodule.map (chartLogDeriv I G (relatorCoord I x₀ ξ)).toLinearMap
          (LinearMap.range (fderiv 𝕜 (relatorCoord I x₀) ξ).toLinearMap)) :=
        (Submodule.equivMapOfInjective _ hinj _).finrank_eq
    _ ≤ Module.finrank 𝕜 (B.toBilinForm.orthogonal Z) := by
      refine Submodule.finrank_mono ?_
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show chartLogDeriv I G (relatorCoord I x₀ ξ) (fderiv 𝕜 (relatorCoord I x₀) ξ v) ∈ _
      rw [← ContinuousLinearMap.comp_apply, ← hθ]
      set k := translatedFamily I x₀ ξ (freeRelator g)
      have hmem : rightLogDeriv I (fun η => translatedFamily I x₀ η (freeRelator g)) ξ v ∈
          B.toBilinForm.orthogonal Z := by
        rw [rightLogDeriv_translatedFamily_relator I x₀ hξ.2,
          ← range_relatorDifferential_eq I B hB hsym hnd x₀ hfix]
        exact LinearMap.mem_range_self _ _
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hmem ⊢
      intro z hz
      -- the value of the relator is near `1`, so it fixes central vectors
      let _ : NormedSpace ℝ (Fin g ⊕ Fin g → E) := .restrictScalars ℝ 𝕜 _
      have hkz := chartAd_inv_eq_of_mem_centerSubmodule I Metric.isOpen_ball
        (convex_ball _ r).isPreconnected (fun η hη => ((hball hη).2 (freeRelator g)).inv) (hZ hz)
        (Metric.mem_ball_self hr) hξr
      simp only [inv_inv, hR, chartAd_one, ContinuousLinearMap.id_apply] at hkz
      refine (hB k z _).symm.trans ?_
      rw [hkz]
      exact hmem _ hz

end Goldman
