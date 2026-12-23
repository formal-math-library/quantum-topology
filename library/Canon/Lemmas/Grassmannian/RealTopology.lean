/-
The classical topology of a Grassmannian of a Euclidean space.
-/
import Canon.Lemmas.Analysis.StarProjection
import Canon.Lemmas.Grassmannian.Coframe
import Canon.Topology.Grassmannian
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The classical topology of a real Grassmannian

In a Euclidean space the subspaces of codimension `l`, with their classical topology, are the
orthogonal projections onto them, with the topology of the operator norm.  So the space is compact
and Hausdorff, and its topology is the quotient topology of the orthonormal frames.

## Main results

* `Module.Grassmannian.exists_homeomorph_realGrassmannian`.
* `Module.Grassmannian.exists_isQuotientMap_orthonormal`.
-/

open Module Set Topology

attribute [local instance] Module.Grassmannian.classicalTopology

namespace Module.Grassmannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n l : ℕ}

/-- The projection onto a subspace of dimension `n`. -/
noncomputable abbrev projectionOnto (W : Submodule ℝ E) (h : finrank ℝ W = n) :
    RealGrassmannian n E :=
  ⟨W.starProjection, isStarProjection_starProjection, by rwa [Submodule.range_starProjection]⟩

theorem toSubmodule_projectionOnto (W : Submodule ℝ E) (h : finrank ℝ W = n) :
    (projectionOnto W h).toSubmodule = W :=
  Submodule.range_starProjection W

theorem eq_projectionOnto {W : Submodule ℝ E} (h : finrank ℝ W = n) {P : RealGrassmannian n E}
    (hP : P.toSubmodule = W) : P = projectionOnto W h :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1
    isStarProjection_starProjection).2 (hP.trans (Submodule.range_starProjection W).symm))

instance : CompactSpace (RealGrassmannian n E) :=
  isCompact_iff_compactSpace.1 (StarProjection.isCompact_setOf_finrank_range_eq n)

/-- A family of subspaces of dimension `n` is continuous if the pairs of a parameter and the
projection onto its member form a closed set. -/
theorem continuous_of_isClosed_graph {X : Type*} [TopologicalSpace X]
    (f : X → RealGrassmannian n E) (h : IsClosed {p : X × RealGrassmannian n E | p.2 = f p.1}) :
    Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  convert isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd)) using 1
  ext x
  refine ⟨fun hx => ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩, ?_⟩
  rintro ⟨p, ⟨hp : p.2 = f p.1, hpC⟩, rfl⟩
  exact mem_preimage.2 (hp ▸ hpC)

theorem finrank_toSubmodule (h : n + l = finrank ℝ E) (W : Grassmannian ℝ E l) :
    finrank ℝ W.toSubmodule = n := by
  have := Submodule.finrank_quotient_add_finrank W.toSubmodule
  rw [finrank_quotient] at this
  omega

theorem exists_toSubmodule_eq_of_finrank (h : n + l = finrank ℝ E) {W : Submodule ℝ E}
    (hW : finrank ℝ W = n) : ∃ P : Grassmannian ℝ E l, P.toSubmodule = W := by
  refine exists_toSubmodule_eq W ?_
  have := Submodule.finrank_quotient_add_finrank W
  rw [← finrank_eq_rank]
  exact congrArg _ (by omega)

theorem finrank_iInf_ker (h : n + l = finrank ℝ E) {φ : Fin l → Dual ℝ E}
    (hφ : LinearIndependent ℝ φ) :
    finrank ℝ (⨅ i, LinearMap.ker (φ i) : Submodule ℝ E) = n := by
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (range φ))
  have h2 : (Submodule.span ℝ (range φ)).dualCoannihilator = ⨅ i, LinearMap.ker (φ i) := by
    refine SetLike.coe_injective ?_
    rw [Submodule.coe_dualCoannihilator_span]
    ext x
    simp
  rw [finrank_span_eq_card hφ, Fintype.card_fin, h2] at h1
  omega

/-- The orthonormal families form a compact set. -/
theorem isCompact_setOf_orthonormal (l : ℕ) : IsCompact {u : Fin l → E | Orthonormal ℝ u} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_sphere (0 : E) 1) ?_
    fun u hu i _ => mem_sphere_zero_iff_norm.2 (hu.1 i)
  simp only [orthonormal_iff_ite, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const

theorem exists_orthonormal_span_eq {W : Submodule ℝ E} (hW : finrank ℝ W = n) :
    ∃ v : Fin n → E, Orthonormal ℝ v ∧ Submodule.span ℝ (range v) = W := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  refine ⟨fun i => b i, b.orthonormal.comp_linearIsometry W.subtypeₗᵢ, ?_⟩
  have h1 : (range fun i => (b i : E)) = W.subtype '' range b := by
    rw [← range_comp]
    rfl
  rw [h1, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- The projection onto a subspace depends continuously on the subspace. -/
theorem continuous_starProjection (h : n + l = finrank ℝ E) :
    Continuous fun W : Grassmannian ℝ E l => W.toSubmodule.starProjection := by
  let : TopologicalSpace (Dual ℝ E) := moduleTopology ℝ (Dual ℝ E)
  have : IsModuleTopology ℝ (Dual ℝ E) := ⟨rfl⟩
  have : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  let : TopologicalSpace (Submodule ℝ E) :=
    .coinduced (fun φ : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  refine Continuous.comp (g := fun U : Submodule ℝ E => U.starProjection) ?_ continuous_induced_dom
  rw [continuous_coinduced_dom]
  refine continuous_subtype_val.comp (continuous_of_isClosed_graph
    (fun φ : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} =>
      projectionOnto _ (finrank_iInf_ker h φ.2)) ?_)
  have key : ∀ p : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} × RealGrassmannian n E,
      p.2 = projectionOnto _ (finrank_iInf_ker h p.1.2) ↔ ∀ x i, p.1.1 i (p.2.1 x) = 0 := by
    refine fun p => ⟨fun hp x i => ?_, fun hp => eq_projectionOnto _ ?_⟩
    · have : p.2.1 x ∈ (⨅ i, LinearMap.ker (p.1.1 i) : Submodule ℝ E) := by
        rw [hp]
        exact Submodule.starProjection_apply_mem _ x
      exact (Submodule.mem_iInf _).1 this i
    · refine Submodule.eq_of_le_of_finrank_eq ?_ (p.2.2.2.trans (finrank_iInf_ker h p.1.2).symm)
      rintro _ ⟨x, rfl⟩
      exact (Submodule.mem_iInf _).2 fun i => hp x i
  simp only [key, ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_eq ?_ continuous_const
  have h1 : Continuous fun p : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} ×
      RealGrassmannian n E => p.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun p : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} ×
      RealGrassmannian n E => p.2.1 x :=
    (continuous_subtype_val.comp continuous_snd).clm_apply continuous_const
  exact (IsModuleTopology.continuous_bilinear_of_finite_left
    (LinearMap.id : Dual ℝ E →ₗ[ℝ] E →ₗ[ℝ] ℝ)).comp (h1.prodMk h2)

/-- A Grassmannian of a Euclidean space is compact. -/
theorem compactSpace_of_finrank_eq (h : n + l = finrank ℝ E) :
    CompactSpace (Grassmannian ℝ E l) := by
  let : TopologicalSpace (Dual ℝ E) := moduleTopology ℝ (Dual ℝ E)
  have : IsModuleTopology ℝ (Dual ℝ E) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℝ (Dual ℝ E)
  have : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have := isCompact_iff_compactSpace.1 (isCompact_setOf_orthonormal (E := E) l)
  have hker : ∀ u : Fin l → E, (⨅ i, LinearMap.ker (innerₗ E (u i))) =
      (Submodule.span ℝ (range u))ᗮ := fun u => by
    ext x
    rw [Submodule.mem_iInf, Submodule.mem_orthogonal]
    refine ⟨fun hx y hy => ?_, fun hx i => hx _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => exact inner_zero_left x
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
  let φ : {u : Fin l → E | Orthonormal ℝ u} → {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} :=
    fun u => ⟨fun i => innerₗ E (u.1 i), u.2.linearIndependent.map' (innerₗ E)
      (LinearMap.ker_eq_bot'.2 fun x hx => inner_self_eq_zero.1 (LinearMap.congr_fun hx x))⟩
  have hφ : Continuous φ := Continuous.subtype_mk (continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap (innerₗ E)).comp
      ((continuous_apply i).comp continuous_subtype_val)) _
  choose g hg using fun u => exists_toSubmodule_eq_of_finrank h (finrank_iInf_ker h (φ u).2)
  refine Function.Surjective.compactSpace (f := g) ?_ fun W => ?_
  · refine continuous_induced_rng.2 ?_
    let : TopologicalSpace (Submodule ℝ E) :=
      .coinduced (fun φ : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} =>
        ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
    have hπ : Continuous fun φ : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} =>
        ⨅ i, LinearMap.ker (φ.1 i) := continuous_coinduced_rng
    rw [show (fun W : Grassmannian ℝ E l => W.toSubmodule) ∘ g =
      (fun φ : {φ : Fin l → Dual ℝ E // LinearIndependent ℝ φ} => ⨅ i, LinearMap.ker (φ.1 i)) ∘ φ
        from funext hg]
    exact hπ.comp hφ
  · have h1 := W.toSubmodule.finrank_add_finrank_orthogonal
    rw [finrank_toSubmodule h W, ← h] at h1
    obtain ⟨u, hu, huW⟩ := exists_orthonormal_span_eq (Nat.add_left_cancel h1)
    refine ⟨⟨u, hu⟩, Grassmannian.ext ?_⟩
    rw [hg]
    exact (hker u).trans (by rw [huW, Submodule.orthogonal_orthogonal])

/-- In a Euclidean space the classical topology is the topology of the orthogonal projections. -/
theorem exists_homeomorph_realGrassmannian (h : n + l = finrank ℝ E) :
    ∃ e : Grassmannian ℝ E l ≃ₜ RealGrassmannian n E, ∀ W, (e W).toSubmodule = W.toSubmodule := by
  have := compactSpace_of_finrank_eq h
  choose g hg using fun P : RealGrassmannian n E => exists_toSubmodule_eq_of_finrank h P.2.2
  let e : Grassmannian ℝ E l ≃ RealGrassmannian n E :=
    { toFun := fun W => projectionOnto W.toSubmodule (finrank_toSubmodule h W)
      invFun := g
      left_inv := fun W => Grassmannian.ext ((hg _).trans (toSubmodule_projectionOnto _ _))
      right_inv := fun P => (eq_projectionOnto _ (hg P).symm).symm }
  have he : Continuous e := (continuous_starProjection h).subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2, fun W =>
    toSubmodule_projectionOnto _ (finrank_toSubmodule h W)⟩

/-- In a Euclidean space the classical topology is the quotient topology of the orthonormal
frames. -/
theorem exists_isQuotientMap_orthonormal (h : n + l = finrank ℝ E) :
    ∃ p : {v : Fin n → E // Orthonormal ℝ v} → Grassmannian ℝ E l,
      IsQuotientMap p ∧ ∀ v, (p v).toSubmodule = Submodule.span ℝ (range v.1) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realGrassmannian h
  have : CompactSpace {v : Fin n → E // Orthonormal ℝ v} :=
    isCompact_iff_compactSpace.1 (isCompact_setOf_orthonormal n)
  have hdim : ∀ v : {v : Fin n → E // Orthonormal ℝ v},
      finrank ℝ (Submodule.span ℝ (range v.1)) = n := fun v =>
    (finrank_span_eq_card v.2.linearIndependent).trans (Fintype.card_fin n)
  have hc : Continuous fun v : {v : Fin n → E // Orthonormal ℝ v} => projectionOnto _ (hdim v) := by
    refine continuous_of_isClosed_graph _ ?_
    have key : ∀ p : {v : Fin n → E // Orthonormal ℝ v} × RealGrassmannian n E,
        p.2 = projectionOnto _ (hdim p.1) ↔ ∀ i, p.2.1 (p.1.1 i) = p.1.1 i := by
      refine fun p => ⟨fun hp i => ?_, fun hp => eq_projectionOnto _ ?_⟩
      · rw [hp]
        exact Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨i, rfl⟩)
      · refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_)
          ((hdim p.1).trans p.2.2.2.symm)).symm
        rintro _ ⟨i, rfl⟩
        exact ⟨p.1.1 i, hp i⟩
    simp only [key, ofPred_forall]
    refine isClosed_iInter fun i => isClosed_eq ?_ ?_
    · exact (continuous_subtype_val.comp continuous_snd).clm_apply
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hspan : ∀ v, (e.symm (projectionOnto _ (hdim v))).toSubmodule =
      Submodule.span ℝ (range v.1) := fun v => by
    rw [← he, e.apply_symm_apply, toSubmodule_projectionOnto]
  refine ⟨fun v => e.symm (projectionOnto _ (hdim v)), ?_, hspan⟩
  have : T2Space (Grassmannian ℝ E l) := e.symm.t2Space
  have hp := e.symm.continuous.comp hc
  refine hp.isClosedMap.isQuotientMap hp fun W => ?_
  obtain ⟨v, hv, hvW⟩ := exists_orthonormal_span_eq (finrank_toSubmodule h W)
  exact ⟨⟨v, hv⟩, Grassmannian.ext ((hspan _).trans hvW)⟩

end Module.Grassmannian
