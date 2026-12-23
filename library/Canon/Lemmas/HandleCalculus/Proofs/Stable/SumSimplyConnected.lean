/-
Interior sums of simply connected bordisms are simply connected.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HandleCalculus.Proofs.Stable.Stabilisation
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Stabilisations of simply connected bordisms

Removing the centre of a four-dimensional ball does not change the fundamental group, and the two
punctured pieces of a sum meet in a punctured four-space, so the sum of simply connected bordisms
is simply connected; in particular stabilisations are.

## Main results

* `HandleCalculus.isSimplyConnected_compl_centre`
* `HandleCalculus.simplyConnectedSpace_interiorSum`
* `HandleCalculus.simplyConnectedSpace_stabilisation`
-/

open Set Function Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

/-- A simply connected space less the centre of an embedded four-space is simply connected. -/
theorem isSimplyConnected_compl_centre {X : Type*} [TopologicalSpace X] [T1Space X]
    [SimplyConnectedSpace X] {i : EuclideanSpace ℝ (Fin 4) → X} (hi : IsOpenEmbedding i) :
    IsSimplyConnected ({i 0}ᶜ : Set X) := by
  have hV : IsSimplyConnected (range i) := by
    rw [← image_univ, hi.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin 4))) :=
      convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hVN : IsSimplyConnected (range i \ {i 0}) := by
    rw [← image_univ, ← image_singleton, ← image_sdiff hi.injective,
      hi.isEmbedding.isSimplyConnected_image]
    exact convex_univ.isSimplyConnected_diff_singleton
      (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)
  have hI : ({i 0}ᶜ : Set X) ∩ range i = range i \ {i 0} := by rw [inter_comm]; rfl
  have hpc : IsPathConnected ({i 0}ᶜ : Set X) := by
    refine isPathConnected_of_isOpen_union_of_inter isOpen_compl_singleton
      hi.isOpen_range ?_ (hI ▸ hVN.isPathConnected)
    exact eq_univ_of_forall fun x => (em (x = i 0)).elim (fun h => Or.inr ⟨0, h.symm⟩) Or.inl
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 hpc, fun x γ => ?_⟩
  have hb := (FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton isClosed_singleton
    hi.isOpen_range ⟨0, rfl⟩ hV hVN x).1
  have := Subsingleton.elim
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i 0}ᶜ : Set X), X)) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i 0}ᶜ : Set X), X)) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))
  exact Path.Homotopic.Quotient.eq.1 (hb this)

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' V : BordismB A B}

/-- An injective local diffeomorphism on an open set embeds it openly. -/
theorem isOpenEmbedding_domRestrict {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N] {f : M → N}
    {U : Set M} (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ f U)
    (hfi : InjOn f U) : IsOpenEmbedding (U.domRestrict f) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuousOn_iff_continuous_domRestrict.1 fun x hx =>
      (hf ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt)
    (fun x y e => Subtype.ext (hfi x.2 y.2 e)) fun V hV => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [domRestrict_apply, ← hf.isLocalHomeomorphOn.map_nhds_eq x.2]
  refine Filter.mem_map.2 (Filter.mem_of_superset
    ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨x, hx, rfl⟩) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

/-- A sum of simply connected bordisms is simply connected. -/
theorem simplyConnectedSpace_interiorSum [SimplyConnectedSpace W.carrier]
    [SimplyConnectedSpace S.carrier] (h : IsInteriorSum S W W') :
    SimplyConnectedSpace W'.carrier := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  have hi₁ := IsOpenEmbedding.of_continuous_injective_isOpenMap hd.left.contMDiff.continuous
    hd.left_inj hd.left.isOpenMap
  have hi₂ := IsOpenEmbedding.of_continuous_injective_isOpenMap hd.right.contMDiff.continuous
    hd.right_inj hd.right.isOpenMap
  have e₁ := isOpenEmbedding_domRestrict isOpen_compl_singleton hd.smooth₁ hd.injOn₁
  have e₂ := isOpenEmbedding_domRestrict isOpen_compl_singleton hd.smooth₂ hd.injOn₂
  have s₁ : IsSimplyConnected (j₁ '' {i₁ 0}ᶜ) := by
    rw [← range_domRestrict, ← image_univ, e₁.isEmbedding.isSimplyConnected_image]
    have : SimplyConnectedSpace ↥({i₁ 0}ᶜ : Set W.carrier) := isSimplyConnected_compl_centre hi₁
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have s₂ : IsSimplyConnected (j₂ '' {i₂ 0}ᶜ) := by
    rw [← range_domRestrict, ← image_univ, e₂.isEmbedding.isSimplyConnected_image]
    have : SimplyConnectedSpace ↥({i₂ 0}ᶜ : Set S.carrier) := isSimplyConnected_compl_centre hi₂
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have hsub : ∀ v, v ≠ 0 → i₁ v ≠ i₁ 0 := fun v hv e => hv (hd.left_inj e)
  have hmid : IsPathConnected (j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ) := by
    rw [hd.inter, ← image_comp]
    refine IsPathConnected.image' ?_ fun v hv => ?_
    case refine_2 =>
      exact ((hd.smooth₁ ⟨i₁ v, hsub v hv⟩).contMDiffAt.continuousAt.comp
        (f := i₁) (x := v) hi₁.continuous.continuousAt).continuousWithinAt
    simpa [compl_eq_univ_sdiff] using (convex_univ.isSimplyConnected_diff_singleton
      (E := EuclideanSpace ℝ (Fin 4)) (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ
      (mem_univ 0)).isPathConnected
  exact SimplyConnectedSpace.of_isOpen_union (range_domRestrict j₁ _ ▸ e₁.isOpen_range)
    (range_domRestrict j₂ _ ▸ e₂.isOpen_range) hd.cover s₁ s₂ hmid

/-- A stabilisation of a simply connected bordism is simply connected. -/
theorem simplyConnectedSpace_stabilisation :
    ∀ {n : ℕ} {W V : BordismB A B} [SimplyConnectedSpace W.carrier], IsStabilisation n W V →
      SimplyConnectedSpace V.carrier
  | 0, W, V, _, h => by
    obtain ⟨φ, -⟩ := exists_boundary_fix (show W.Equiv V from h)
    exact φ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  | _ + 1, W, V, _, ⟨X, hX, S, ψ, _, hs⟩ => by
    have := simplyConnectedSpace_stabilisation hX
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace S.carrier :=
      ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    exact simplyConnectedSpace_interiorSum hs

end HandleCalculus
