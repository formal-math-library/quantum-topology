/-
Charts of the space of representations of a surface group at points with central infinitesimal
centraliser.
-/
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Symplectic.ConstantRank
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.RCLike.Basic

/-!
# Charts of the representations of a surface group

A representation of a group isomorphic to a surface group is given by its values on the
generators.  Near a representation whose infinitesimal centraliser is a given subspace `Z` of the
centre, for example the whole centre, these values form the level set of the relator, a submanifold
whose tangent vectors are the cocycles.

## Main results

* `Goldman.centralizerLocus`: the representations with infinitesimal centraliser `Z`.
* `Goldman.isInducing_genValues`: the topology of pointwise convergence comes from the generators.
* `Goldman.exists_localParametrization_of_fixed`: the charts, with all cocycles as tangent vectors.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

variable (G π) in
/-- The representations whose infinitesimal centraliser is `Z`: the vectors fixed by the adjoint
action of all values are those of `Z`. -/
def centralizerLocus (Z : Submodule 𝕜 E) : Set (π →* G) :=
  {φ | ∀ X : E, (∀ γ, chartAd 𝓘(𝕜, E) (φ γ) X = X) ↔ X ∈ Z}

/-- The values of a representation on the standard generators. -/
def genValues (φ : π →* G) (i : Fin g ⊕ Fin g) : G := φ (e.symm (PresentedGroup.of i))

omit [TopologicalSpace G] in
/-- A representation is read on words in the generators from its values on them. -/
theorem apply_symm_mk (φ : π →* G) (w : FreeGroup (Fin g ⊕ Fin g)) :
    φ (e.symm (PresentedGroup.mk {SurfaceGroup.relator g} w)) =
      FreeGroup.lift (genValues e φ) w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (φ.comp (e.symm.toMonoidHom.comp (PresentedGroup.mk _)))
    (FreeGroup.lift (genValues e φ)) fun i => by simp [genValues, PresentedGroup.of]) w

/-- The product of commutators in the free group is the relator. -/
theorem freeRelator_eq_relator (g : ℕ) : freeRelator g = SurfaceGroup.relator g :=
  commutatorPrefix_self _ _

omit [TopologicalSpace G] in
/-- The values of a representation satisfy the relation. -/
theorem lift_genValues_freeRelator (φ : π →* G) :
    FreeGroup.lift (genValues e φ) (freeRelator g) = 1 := by
  rw [← apply_symm_mk, freeRelator_eq_relator, PresentedGroup.one_of_mem (mem_singleton _),
    map_one, map_one]

/-- The representation with given values on the generators. -/
def homOfValues (y : Fin g ⊕ Fin g → G) (hy : FreeGroup.lift y (freeRelator g) = 1) : π →* G :=
  (PresentedGroup.toGroup (f := y) fun r hr => by
    rw [mem_singleton_iff.1 hr, ← freeRelator_eq_relator]; exact hy).comp e.toMonoidHom

omit [TopologicalSpace G] in
/-- The values of the representation with given values. -/
@[simp] theorem genValues_homOfValues (y : Fin g ⊕ Fin g → G)
    (hy : FreeGroup.lift y (freeRelator g) = 1) : genValues e (homOfValues e y hy) = y := by
  funext i
  simp [genValues, homOfValues]

omit [TopologicalSpace G] in
/-- Representations with the same values on the generators are equal. -/
theorem genValues_injective : Injective (genValues (G := G) e) := fun φ φ' h => by
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
  rw [← e.symm_apply_apply γ, ← hw, apply_symm_mk, apply_symm_mk, h]

/-- The topology of pointwise convergence comes from the values on the generators. -/
theorem isInducing_genValues [IsTopologicalGroup G] :
    @Topology.IsInducing _ _ (homTopology π G) _ (genValues (G := G) e) := by
  let _ := homTopology π G
  refine ⟨le_antisymm ?_ ?_⟩
  · refine continuous_iff_le_induced.1 (continuous_pi fun i => ?_)
    exact (continuous_apply (e.symm (PresentedGroup.of i))).comp continuous_induced_dom
  · let _ := TopologicalSpace.induced (genValues (G := G) e) inferInstance
    refine continuous_iff_le_induced.1 (continuous_pi fun γ => ?_)
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    have hγ : (fun φ : π →* G => φ γ) = fun φ => FreeGroup.lift (genValues e φ) w := by
      funext φ
      rw [← e.symm_apply_apply γ, ← hw, apply_symm_mk]
    rw [hγ]
    clear hγ hw
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      exact (continuous_apply i).comp (continuous_induced_dom (f := genValues (G := G) e))
    | inv_of i h =>
      simp only [map_inv]
      exact h.inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw

/-- The differential of the inclusion of an open subset of a vector space is the identity. -/
theorem mfderiv_opens_val {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (U : Opens F)
    (x : U) : mfderiv 𝓘(𝕜, F) 𝓘(𝕜, F) (Subtype.val : U → F) x = ContinuousLinearMap.id 𝕜 F := by
  have hd : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, F) (Subtype.val : U → F) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hev : writtenInExtChartAt 𝓘(𝕜, F) 𝓘(𝕜, F) x (Subtype.val : U → F)
      =ᶠ[𝓝 (x : F)] id := by
    filter_upwards [Opens.chartAt_subtype_val_symm_eventuallyEq (H := F) U (x := x)] with q hq
    simpa only [writtenInExtChartAt, chartAt_self_eq, extChartAt, Function.comp_def,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id, mfld_simps]
      using hq.symm
  rw [hd.mfderiv]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact hev.fderiv_eq.trans fderiv_id

variable [LieGroup 𝓘(𝕜, E) ∞ G]

/-- A representation has infinitesimal centraliser `Z` when the generators fix exactly `Z`. -/
theorem mem_centralizerLocus_iff (φ : π →* G) {Z : Submodule 𝕜 E} :
    φ ∈ centralizerLocus G π Z ↔
      familyFixedSpace 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G) = Z := by
  have hfix : ∀ z : E, z ∈ familyFixedSpace 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G) ↔
      ∀ γ, chartAd 𝓘(𝕜, E) (φ γ) z = z := fun z => by
    rw [mem_familyFixedSpace]
    simp only [param_origin, mul_one]
    refine ⟨fun h γ => ?_, fun h i => h _⟩
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    rw [← e.symm_apply_apply γ, ← hw]
    clear hw
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact h i
    | inv_of i hi =>
      simp only [map_inv] at hi ⊢
      conv_lhs => rw [← hi]
      simpa using chartAd_apply_inv 𝓘(𝕜, E)
        (φ (e.symm (PresentedGroup.mk _ (FreeGroup.of i))))⁻¹ z
    | mul v w hv hw =>
      rw [map_mul, map_mul, map_mul, chartAd_mul, ContinuousLinearMap.comp_apply, hw, hv]
  rw [centralizerLocus, mem_ofPred_eq, SetLike.ext_iff]
  simp only [hfix]

/-- Minimal infinitesimal centraliser means infinitesimal centraliser equal to the vectors fixed by
the whole group. -/
theorem minimalInfinitesimalCentralizer_eq :
    minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π =
      centralizerLocus G π (Representation.invariants (chartAdRep (G := G) 𝓘(𝕜, E))) :=
  Set.ext fun φ => forall_congr' fun X => iff_congr
    (forall_congr' fun γ => Eq.congr_left (adRepresentation_apply (φ γ) X))
    (Iff.trans (forall_congr' fun k => Eq.congr_left (adRepresentation_apply k X))
      (Representation.mem_invariants (chartAdRep (G := G) 𝓘(𝕜, E)) X).symm)

/-- For a connected group minimal infinitesimal centraliser means infinitesimal centraliser equal
to the centre of the Lie algebra. -/
theorem minimalInfinitesimalCentralizer_eq_center [PreconnectedSpace G] :
    minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π =
      centralizerLocus G π (centerSubmodule 𝓘(𝕜, E) G) := by
  rw [minimalInfinitesimalCentralizer_eq, invariants_chartAdRep_eq_center]

/-- In a connected group a representation has minimal infinitesimal centraliser when only the
centre is fixed by the generators. -/
theorem mem_minimalInfinitesimalCentralizer_iff [PreconnectedSpace G] (φ : π →* G) :
    φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π ↔
      familyFixedSpace 𝓘(𝕜, E) (genValues e φ) (basePoint 𝓘(𝕜, E) g G) =
        centerSubmodule 𝓘(𝕜, E) G := by
  rw [minimalInfinitesimalCentralizer_eq_center, mem_centralizerLocus_iff e]

variable [FiniteDimensional 𝕜 E] (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

include e hB hsym hnd in
/-- **Charts at the points with central infinitesimal centraliser**: a parametrisation with values
in the points with the same centraliser in which every cocycle is a tangent vector at the base
point. -/
theorem exists_localParametrization_of_fixed {Z : Submodule 𝕜 E}
    (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) (φ : π →* G) (hφ : φ ∈ centralizerLocus G π Z) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n)))
      (ρ : EuclideanSpace 𝕜 (Fin n) → (π →* G)) (x : V),
      IsLocalParametrization 𝓘(𝕜, E) (fun y : V => ρ y) ∧ ρ x = φ ∧
      (∀ y : V, ρ y ∈ centralizerLocus G π Z) ∧
      (∀ γ, ∀ y ∈ V, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
        (fun z => ρ z γ) y) ∧
      ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ a) (u b)) →
        ∃ v, ∀ γ, rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y γ) (x : EuclideanSpace 𝕜 (Fin n)) v =
          u γ := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  set x₀ := genValues e φ with hx₀
  set p := basePoint 𝓘(𝕜, E) g G
  have hR : translatedFamily 𝓘(𝕜, E) x₀ p (freeRelator g) = 1 := by
    simpa [translatedFamily, p] using lift_genValues_freeRelator e φ
  have h0 := (mem_centralizerLocus_iff e φ).1 hφ
  have hrk := eventually_finrank_fderiv_relatorCoord_le 𝓘(𝕜, E) B hB hsym hnd hZ x₀ hR h0
  have hsm := eventually_contMDiffAt_translatedFamily 𝓘(𝕜, E) x₀
  have hsrc := eventually_mem_chart 𝓘(𝕜, E) (hsm.self_of_nhds.2 (freeRelator g)).continuousAt hR
  obtain ⟨O, hOsub, hO, hpO⟩ := eventually_nhds_iff.1
    (hsm.and (hsrc.and (eventually_fixedSpace_eq 𝓘(𝕜, E) hZ x₀ h0)))
  set K := LinearMap.ker (fderiv 𝕜 (relatorCoord 𝓘(𝕜, E) x₀) p).toLinearMap
  obtain ⟨e₁, hp₁, he₁p, he₁s, he₁t, he₁lev, he₁d⟩ :=
    exists_levelSet_chart (relatorCoord 𝓘(𝕜, E) x₀) p (hrk.mono fun _ h => h.1)
        (hrk.mono fun _ h => h.2)
  set n := Module.finrank 𝕜 K
  let L : K ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let j : EuclideanSpace 𝕜 (Fin n) →L[𝕜] _ × K :=
    (0 : EuclideanSpace 𝕜 (Fin n) →L[𝕜]
      LinearMap.range (fderiv 𝕜 (relatorCoord 𝓘(𝕜, E) x₀) p).toLinearMap).prod
          L.symm.toContinuousLinearMap
  let ξ : EuclideanSpace 𝕜 (Fin n) → Fin g ⊕ Fin g → E := fun y => e₁.symm (j y)
  let V : Opens (EuclideanSpace 𝕜 (Fin n)) :=
    ⟨j ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' O),
      (e₁.isOpen_inter_preimage_symm hO).preimage j.continuous⟩
  have hj0 : j 0 = 0 := map_zero j
  have hξ0 : ξ 0 = p := by
    show e₁.symm (j 0) = p
    rw [hj0, ← he₁p, e₁.left_inv hp₁]
  have hV0 : (0 : EuclideanSpace 𝕜 (Fin n)) ∈ V := by
    refine ⟨?_, show ξ 0 ∈ O from hξ0.symm ▸ hpO⟩
    rw [hj0, ← he₁p]
    exact e₁.map_source hp₁
  let val : EuclideanSpace 𝕜 (Fin n) → Fin g ⊕ Fin g → G := fun y i =>
    x₀ i * param 𝓘(𝕜, E) G (ξ y i)
  have hrel : ∀ y ∈ V, FreeGroup.lift (val y) (freeRelator g) = 1 := fun y hy => by
    have hlev := (he₁lev _ (e₁.map_target hy.1)).2 (by rw [e₁.right_inv hy.1]; rfl)
    have hsrc' := (hOsub _ hy.2).2.1
    exact (extChartAt 𝓘(𝕜, E) (1 : G)).injOn hsrc' (mem_extChartAt_source 1)
      (hlev.trans (by simp [relatorCoord, hR]; rfl))
  let ρ : EuclideanSpace 𝕜 (Fin n) → (π →* G) := fun y =>
    if hy : y ∈ V then homOfValues e (val y) (hrel y hy) else φ
  have hρval : ∀ y ∈ V, genValues e (ρ y) = val y := fun y hy => by
    simp [ρ, dif_pos hy]
  have hρ0 : ρ 0 = φ := genValues_injective e (by
    rw [hρval 0 hV0]
    funext i
    simp [val, hξ0, p, x₀])
  have hρsm : ∀ γ, ∀ y ∈ V, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
      (fun z => ρ z γ) y := fun γ y hy => by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    have hξsm : ContDiffAt 𝕜 ∞ ξ y :=
      (he₁t.contDiffAt (e₁.open_target.mem_nhds hy.1)).comp y j.contDiff.contDiffAt
    refine (((hOsub _ hy.2).1.2 w).comp y hξsm.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [V.isOpen.mem_nhds hy] with z hz
    show ρ z γ = FreeGroup.lift (val z) w
    rw [← hρval z hz, ← apply_symm_mk, hw, e.symm_apply_apply]
  have hgen : ∀ i, ∀ y ∈ V, ρ y (e.symm (PresentedGroup.of i)) = x₀ i * param 𝓘(𝕜, E) G (ξ y i) :=
    fun i y hy => congrFun (hρval y hy) i
  -- the coordinates of a representation
  let co : (π →* G) → Fin g ⊕ Fin g → E := fun φ' i => chart 𝓘(𝕜, E) G ((x₀ i)⁻¹ * genValues e φ' i)
  have hco : ∀ y ∈ V, co (ρ y) = ξ y := fun y hy => funext fun i => by
    show chart 𝓘(𝕜, E) G ((x₀ i)⁻¹ * genValues e (ρ y) i) = _
    rw [hρval y hy, inv_mul_cancel_left]
    exact (extChartAt 𝓘(𝕜, E) (1 : G)).right_inv ((hOsub _ hy.2).1.1 i)
  refine ⟨n, V, ρ, ⟨0, hV0⟩, ⟨?_, ?_, fun γ y => ?_, ?_⟩, hρ0, fun y => ?_, hρsm, fun u hu => ?_⟩
  case _ =>
    -- an embedding
    let _ := homTopology π G
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
    have hind := isInducing_genValues (G := G) e
    have hcont : Continuous fun y : V => ρ y := hind.continuous_iff.2 (continuous_pi fun i =>
      continuous_iff_continuousAt.2 fun y =>
        ((hρsm (e.symm (PresentedGroup.of i)) y y.2).continuousAt).comp
          continuous_subtype_val.continuousAt)
    let back : range (fun y : V => ρ y) → EuclideanSpace 𝕜 (Fin n) := fun φ' =>
      L (e₁ (co φ')).2
    have hback : ∀ y : V, back ⟨ρ y, y, rfl⟩ = y := fun y => by
      show L (e₁ (co (ρ y))).2 = y
      rw [hco y y.2]
      show L (e₁ (e₁.symm (j y))).2 = y
      rw [e₁.right_inv y.2.1]
      exact L.apply_symm_apply _
    have hbackc : Continuous back := by
      refine L.continuous.comp (continuous_snd.comp (continuous_iff_continuousAt.2 ?_))
      rintro ⟨_, y, rfl⟩
      refine ContinuousAt.comp (g := e₁)
        (e₁.continuousAt (show co (ρ y) ∈ e₁.source from hco y y.2 ▸ e₁.map_target y.2.1))
        (continuousAt_pi.2 fun i => ?_)
      refine ContinuousAt.comp (g := chart 𝓘(𝕜, E) G) ?_
        ((continuous_const.mul ((continuous_apply i).comp (hind.continuous.comp
          continuous_subtype_val))).continuousAt)
      refine continuousAt_extChartAt' ?_
      show (x₀ i)⁻¹ * genValues e (ρ y) i ∈ _
      rw [hρval y y.2, inv_mul_cancel_left]
      exact (extChartAt 𝓘(𝕜, E) (1 : G)).map_target ((hOsub _ y.2.2).1.1 i)
    have hmem : ∀ φ', back φ' ∈ V := by
      rintro ⟨_, y, rfl⟩
      exact (hback y).symm ▸ y.2
    have hemb : Topology.IsEmbedding (rangeFactorization fun y : V => ρ y) :=
      Function.LeftInverse.isEmbedding
        (f := fun φ' => (⟨back φ', hmem φ'⟩ : V))
        (fun y => Subtype.ext (hback y)) (hbackc.subtype_mk hmem) hcont.rangeFactorization
    exact Topology.IsEmbedding.subtypeVal.comp hemb
  case _ =>
    -- with open image
    let _ := homTopology π G
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
    have hind := isInducing_genValues (G := G) e
    have hrange : range (fun y : V => ρ y) =
        {φ' | (∀ i, (x₀ i)⁻¹ * genValues e φ' i ∈ (chartAt E (1 : G)).source) ∧
          co φ' ∈ e₁.source ∩ O} := by
      ext φ'
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨fun i => ?_, ?_, ?_⟩
        · rw [← extChartAt_source 𝓘(𝕜, E), hρval y y.2, inv_mul_cancel_left]
          exact (extChartAt 𝓘(𝕜, E) (1 : G)).map_target ((hOsub _ y.2.2).1.1 i)
        · rw [hco y y.2]; exact e₁.map_target y.2.1
        · rw [hco y y.2]; exact y.2.2
      · rintro ⟨hs, hsrc', hO'⟩
        have hval' : (fun i => x₀ i * param 𝓘(𝕜, E) G (co φ' i)) = genValues e φ' :=
            funext fun i => by
          show x₀ i * (extChartAt 𝓘(𝕜, E) (1 : G)).symm (extChartAt 𝓘(𝕜, E) (1 : G) _) = _
          rw [(extChartAt 𝓘(𝕜, E) (1 : G)).left_inv (by rw [extChartAt_source]; exact hs i),
            mul_inv_cancel_left]
        have hlev : relatorCoord 𝓘(𝕜, E) x₀ (co φ') = relatorCoord 𝓘(𝕜, E) x₀ p := by
          simp only [relatorCoord, hR]
          show chart 𝓘(𝕜, E) G
              (FreeGroup.lift (fun i => x₀ i * param 𝓘(𝕜, E) G (co φ' i)) (freeRelator g)) = _
          rw [hval', lift_genValues_freeRelator]
        have hj : j (L (e₁ (co φ')).2) = e₁ (co φ') :=
          Prod.ext ((he₁lev _ hsrc').1 hlev).symm (L.symm_apply_apply _)
        have hy : L (e₁ (co φ')).2 ∈ V := by
          refine ⟨?_, ?_⟩
          · rw [hj]; exact e₁.map_source hsrc'
          · show e₁.symm (j _) ∈ O
            rw [hj, e₁.left_inv hsrc']; exact hO'
        refine ⟨⟨_, hy⟩, genValues_injective e ?_⟩
        show genValues e (ρ _) = _
        rw [hρval _ hy, ← hval']
        funext i
        show x₀ i * param 𝓘(𝕜, E) G (e₁.symm (j _) i) = _
        rw [hj, e₁.left_inv hsrc']
    rw [hrange]
    have hs : IsOpen {φ' : π →* G |
        ∀ i, (x₀ i)⁻¹ * genValues e φ' i ∈ (chartAt E (1 : G)).source} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (chartAt E (1 : G)).open_source.preimage
        (continuous_const.mul ((continuous_apply i).comp hind.continuous))
    refine (ContinuousOn.isOpen_inter_preimage (f := co) ?_ hs (e₁.open_source.inter hO))
    refine continuousOn_pi.2 fun i => (continuousOn_extChartAt (I := 𝓘(𝕜, E)) (1 : G)).comp
      (continuous_const.mul ((continuous_apply i).comp hind.continuous)).continuousOn fun φ' h => ?_
    rw [extChartAt_source]
    exact h i
  case _ => exact contMDiffAt_subtype_iff.2 (hρsm γ y y.2)
  case _ =>
    -- an immersion
    intro y v hv
    set v' : EuclideanSpace 𝕜 (Fin n) := v
    have hzero : ∀ γ, mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) (fun z => ρ z γ) y v' = 0 := by
      intro γ
      have hc := mfderiv_comp_apply y
        ((hρsm γ y y.2).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
      rw [mfderiv_opens_val] at hc
      exact hc.symm.trans (hv γ)
    have hξsm : ContDiffAt 𝕜 ∞ ξ y :=
      (he₁t.contDiffAt (e₁.open_target.mem_nhds y.2.1)).comp _ j.contDiff.contDiffAt
    have hdξ : fderiv 𝕜 ξ y v' = 0 := funext fun i => by
      have hi : (fun z => chart 𝓘(𝕜, E) G ((x₀ i)⁻¹ * ρ z (e.symm (PresentedGroup.of i)))) =ᶠ[𝓝 ↑y]
          fun z => ξ z i := by
        filter_upwards [V.isOpen.mem_nhds y.2] with z hz
        rw [hgen i z hz, inv_mul_cancel_left]
        exact (extChartAt 𝓘(𝕜, E) (1 : G)).right_inv ((hOsub _ hz.2).1.1 i)
      have hout : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) (fun h => chart 𝓘(𝕜, E) G ((x₀ i)⁻¹ * h))
          (ρ y (e.symm (PresentedGroup.of i))) := by
        refine ((contMDiffAt_extChartAt' (n := ∞) ?_).comp _
          (contMDiffAt_const.mul contMDiffAt_id)).mdifferentiableAt (by simp)
        show (x₀ i)⁻¹ * ρ y (e.symm (PresentedGroup.of i)) ∈ _
        rw [hgen i y y.2, inv_mul_cancel_left, ← extChartAt_source 𝓘(𝕜, E)]
        exact (extChartAt 𝓘(𝕜, E) (1 : G)).map_target ((hOsub _ y.2.2).1.1 i)
      have h1 := mfderiv_comp_apply (y : EuclideanSpace 𝕜 (Fin n)) hout
        ((hρsm (e.symm (PresentedGroup.of i)) y y.2).mdifferentiableAt (by simp)) v'
      rw [hzero] at h1
      have h2 : fderiv 𝕜 (fun z => ξ z i) y v' = 0 := by
        rw [← hi.fderiv_eq, ← mfderiv_eq_fderiv]
        exact h1.trans (map_zero _)
      rw [fderiv_apply (hξsm.differentiableAt (by simp))] at h2
      exact h2
    have hleft : (fun z => L (e₁ (ξ z)).2) =ᶠ[𝓝 (y : EuclideanSpace 𝕜 (Fin n))] fun z => z := by
      filter_upwards [V.isOpen.mem_nhds y.2] with z hz
      show L (e₁ (e₁.symm (j z))).2 = z
      rw [e₁.right_inv hz.1]
      exact L.apply_symm_apply _
    have hd := (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜
        (LinearMap.range (fderiv 𝕜 (relatorCoord 𝓘(𝕜, E) x₀) p).toLinearMap) K)).hasFDerivAt.comp
      (y : EuclideanSpace 𝕜 (Fin n)) (f := fun z => e₁ (ξ z))
        (((he₁s.contDiffAt (e₁.open_source.mem_nhds (e₁.map_target y.2.1))).differentiableAt
          (by simp)).hasFDerivAt.comp (y : EuclideanSpace 𝕜 (Fin n)) (f := ξ)
            (hξsm.differentiableAt (by simp)).hasFDerivAt)
    have h3 := DFunLike.congr_fun
      ((hd.congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id _)) v'
    simp only [ContinuousLinearMap.comp_apply, hdξ, map_zero] at h3
    exact h3.symm
  case _ =>
    -- the same centraliser
    refine (mem_centralizerLocus_iff e _).2 (Eq.trans ?_ (hOsub _ y.2.2).2.2)
    ext z
    simp [mem_familyFixedSpace, hρval y y.2, val, ξ]
  case _ =>
    -- all cocycles are tangent
    let w : Fin g ⊕ Fin g → E := fun i =>
        chartAd 𝓘(𝕜, E) (x₀ i)⁻¹ (u (e.symm (PresentedGroup.of i)))
    have hwK : fderiv 𝕜 (relatorCoord 𝓘(𝕜, E) x₀) p w = 0 := by
      rw [ker_fderiv_relatorCoord 𝓘(𝕜, E) x₀ hR]
      have h1 := relatorDifferential_apply_cocycle
        (ρ := (chartAdRep 𝓘(𝕜, E)).comp (translatedFamily 𝓘(𝕜, E) x₀ p))
        (a := fun i => FreeGroup.of (Sum.inl i)) (b := fun i => FreeGroup.of (Sum.inr i))
        (u := fun v => u (e.symm (PresentedGroup.mk {SurfaceGroup.relator g} v))) fun a b => by
          rw [map_mul, map_mul, hu, apply_symm_mk]
          simp [translatedFamily, p, x₀]
      rw [← freeRelator, freeRelator_eq_relator, PresentedGroup.one_of_mem (mem_singleton _),
        map_one] at h1
      have hu1 : u 1 = 0 := by simpa using hu 1 1
      refine Eq.trans ?_ hu1
      refine Eq.trans ?_ h1.symm
      congr 1
      exact Prod.ext (funext fun i => by simp [w, chartAd_apply_inv, PresentedGroup.of])
        (funext fun i => by simp [w, chartAd_apply_inv, PresentedGroup.of])
    refine ⟨L ⟨w, hwK⟩, fun γ => ?_⟩
    have hdξ : HasFDerivAt ξ (K.subtypeL ∘L L.symm.toContinuousLinearMap) 0 := by
      have := HasFDerivAt.comp (0 : EuclideanSpace 𝕜 (Fin n))
        (g := fun k : K => e₁.symm (0, k)) (f := L.symm) ((map_zero L.symm).symm ▸ he₁d)
        L.symm.toContinuousLinearMap.hasFDerivAt
      exact this
    have hsm0 : ∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ (fun z => ρ z γ) 0 :=
      fun γ => hρsm γ 0 hV0
    obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective _ (e γ)
    rw [← e.symm_apply_apply γ, ← hv]
    clear hv
    show rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y _) 0 (L ⟨w, hwK⟩) = _
    induction v using FreeGroup.induction_on with
    | C1 =>
      have hu1 : u 1 = 0 := by simpa using hu 1 1
      simp [hu1]
    | of i =>
      have heq : (fun z => ρ z (e.symm (PresentedGroup.of i))) =ᶠ[𝓝 0]
          fun z => translatedFamily 𝓘(𝕜, E) x₀ (ξ z) (FreeGroup.of i) := by
        filter_upwards [V.isOpen.mem_nhds hV0] with z hz
        simp [hgen i z hz, translatedFamily]
      show rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y (e.symm (PresentedGroup.of i))) 0 _ =
        u (e.symm (PresentedGroup.of i))
      rw [rightLogDeriv_congr 𝓘(𝕜, E) heq,
        rightLogDeriv_comp 𝓘(𝕜, E) (y := fun η => translatedFamily 𝓘(𝕜, E) x₀ η (FreeGroup.of i))
          (hξ0.symm ▸ hsm.self_of_nhds.2 _) hdξ.differentiableAt, hdξ.fderiv, hξ0,
        rightLogDeriv_translatedFamily_of 𝓘(𝕜, E) x₀ hsm.self_of_nhds.1]
      simp [chartLogDeriv_origin, w, chartAd_apply_inv]
    | inv_of i hi =>
      have key : ∀ (u : π → E), (∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ a) (u b)) → ∀ a,
          u a⁻¹ = -chartAd 𝓘(𝕜, E) (φ a⁻¹) (u a) := fun u hu a => by
        have h1 : u 1 = 0 := by simpa using hu 1 1
        have := hu a⁻¹ a
        rw [inv_mul_cancel, h1] at this
        exact eq_neg_of_add_eq_zero_left this.symm
      have hc : ∀ a b, rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y (a * b)) 0 (L ⟨w, hwK⟩) =
          rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y a) 0 (L ⟨w, hwK⟩) +
            chartAd 𝓘(𝕜, E) (φ a) (rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y b) 0 (L ⟨w, hwK⟩)) :=
                fun a b => by
        rw [rightLogDeriv_map_mul 𝓘(𝕜, E) hsm0, hρ0]
        rfl
      rw [map_inv (PresentedGroup.mk _), map_inv e.symm]
      rw [key u hu, key (fun a => rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y a) 0 (L ⟨w, hwK⟩)) hc, hi]
    | mul a b ha hb =>
      rw [map_mul (PresentedGroup.mk _), map_mul e.symm, hu, ← ha, ← hb,
        rightLogDeriv_map_mul 𝓘(𝕜, E) hsm0, hρ0]
      rfl

include e hB hsym hnd in
/-- **Charts at the points with minimal infinitesimal centraliser**: a parametrisation with values
in these points in which every cocycle is a tangent vector at the base point. -/
theorem exists_localParametrization (φ : π →* G)
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) :
    ∃ (n : ℕ) (V : Opens (EuclideanSpace 𝕜 (Fin n)))
      (ρ : EuclideanSpace 𝕜 (Fin n) → (π →* G)) (x : V),
      IsLocalParametrization 𝓘(𝕜, E) (fun y : V => ρ y) ∧ ρ x = φ ∧
      (∀ y : V, ρ y ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) ∧
      (∀ γ, ∀ y ∈ V, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
        (fun z => ρ z γ) y) ∧
      ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ a) (u b)) →
        ∃ v, ∀ γ, rightLogDeriv 𝓘(𝕜, E) (fun y => ρ y γ) (x : EuclideanSpace 𝕜 (Fin n)) v =
          u γ := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ ⊢
  exact exists_localParametrization_of_fixed e B hB hsym hnd
    (invariants_chartAdRep_le_center 𝓘(𝕜, E)) φ hφ

end Goldman
