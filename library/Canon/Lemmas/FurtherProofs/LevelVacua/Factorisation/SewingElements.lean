/-
Sewing elements of the modules of a weight and its dual.
-/
import Canon.Lemmas.ConformalBlock.Sewing.Formal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Energy
import Canon.Lemmas.FurtherProofs.AffineModules.Energy
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Sewing elements

The module of a weight and that of the dual weight are graded duals of each other, and the
identities of the levels are sewing elements for them.  All sewing elements are multiples of these,
by Schur's lemma; so Sugawara's operators move across the two factors.

## Main results

* `LevelVacua.exists_sewingFamily`: sewing elements for all weights.
* `LevelVacua.IsSewingElements.sugawara`: Sugawara's operators on sewing elements.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.AffineLaurent ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {w : D.Label}

/-- A subspace stable under the modes is everything once it contains the highest vector. -/
theorem eq_top_of_modeMap_mem {S : Submodule ℂ (D.module w)} (hv : D.highestVector w ∈ S)
    (hS : ∀ m x, ∀ u ∈ S, modeMap (D.rep w) m x u ∈ S) : S = ⊤ :=
  (D.isIntegrable w).gen S hv fun x _ hu => AffineDatum.apply_mem_of_e_f (D.isSmoothModule_rep w)
    (fun o => by cases o with | none => exact hS 1 _ | some i => exact hS 0 _)
    (fun o => by cases o with | none => exact hS (-1) _ | some i => exact hS 0 _) x hu

/-- Sugawara's operator `L 0` and the modes. -/
theorem sugawaraOperator_zero_modeMap (m : ℤ) (x : D.algebra) (u : D.module w) :
    sugawaraOperator D w 0 (modeMap (D.rep w) m x u) =
      modeMap (D.rep w) m x (sugawaraOperator D w 0 u) - (m : ℂ) • modeMap (D.rep w) m x u :=
  AffineDatum.energy_mono (hρ := D.isSmoothModule_rep w) D.level_add_coxeter_ne_zero m x u

section Grading

variable {G : (currents (D.rep w) (D.isSmoothModule_rep w)).Grading}

/-- Modes commute with the projections on the levels up to the shift. -/
theorem modeMap_proj (m : ℤ) (x : D.algebra) (d : ℤ) (u : D.module w) :
    modeMap (D.rep w) m x (G.proj (d + m) u) = G.proj d (modeMap (D.rep w) m x u) :=
  LinearMap.congr_fun (G.mode_proj m x d) u

/-- The energy of the vectors of a level. -/
theorem sugawaraOperator_zero_proj (h0 : D.highestVector w ∈ G.level 0) (d : ℤ) (u : D.module w) :
    sugawaraOperator D w 0 (G.proj d u) = ((D.conformalWeight w : ℂ) + d) • G.proj d u := by
  let S : Submodule ℂ (D.module w) := ⨅ d : ℤ, LinearMap.eqLocus
    (sugawaraOperator D w 0 ∘ₗ G.proj d) (((D.conformalWeight w : ℂ) + d) • G.proj d)
  have hS : S = ⊤ := eq_top_of_modeMap_mem ((Submodule.mem_iInf _).2 fun d => ?_)
    fun m x u hu => (Submodule.mem_iInf _).2 fun d => ?_
  · exact (Submodule.mem_iInf _).1 (hS ▸ Submodule.mem_top : u ∈ S) d
  · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply]
    rcases eq_or_ne 0 d with rfl | hd
    · rw [G.proj_of_mem h0, Int.cast_zero, add_zero]
      exact D.sugawara_zero_highestVector w
    · rw [G.proj_of_mem_ne h0 hd, map_zero, smul_zero]
  · have h := (Submodule.mem_iInf _).1 hu (d + m)
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply] at h ⊢
    rw [← modeMap_proj, sugawaraOperator_zero_modeMap, h, map_smul, ← sub_smul, Int.cast_add,
      ← add_assoc, add_sub_cancel_right]

/-- Operators which commute with the modes up to the shift of the degree and have the energy of the
levels are multiples of the projections on the levels. -/
theorem exists_eq_smul_proj (h0 : D.highestVector w ∈ G.level 0) {T : ℤ → Module.End ℂ (D.module w)}
    (hT : ∀ m d x u, modeMap (D.rep w) m x (T (d + m) u) = T d (modeMap (D.rep w) m x u))
    (hL : ∀ d u, sugawaraOperator D w 0 (T d u) = ((D.conformalWeight w : ℂ) + d) • T d u) :
    ∃ c : ℂ, ∀ d, T d = c • G.proj d := by
  have hspan : ∀ d, ∃ c : ℂ, c • D.highestVector w = T d (D.highestVector w) := fun d =>
    Submodule.mem_span_singleton.1 <| D.mem_span_highestVector w fun o => by
      have he := (D.isIntegrable w).e_apply o
      cases o with
      | none =>
        have h := hT 1 (d - 1) D.datum.F (D.highestVector w)
        rw [sub_add_cancel] at h
        exact h.trans ((congrArg _ he).trans (map_zero _))
      | some i =>
        have h := hT 0 d (D.datum.gen.e i) (D.highestVector w)
        rw [add_zero] at h
        exact h.trans ((congrArg _ he).trans (map_zero _))
  obtain ⟨c, hc⟩ := hspan 0
  have hS : (⨅ d : ℤ, LinearMap.eqLocus (T d) (c • G.proj d)) = ⊤ :=
    eq_top_of_modeMap_mem ((Submodule.mem_iInf _).2 fun d => ?_)
      fun m x u hu => (Submodule.mem_iInf _).2 fun d => ?_
  · exact ⟨c, fun d => LinearMap.ext fun u =>
      (Submodule.mem_iInf _).1 (hS ▸ Submodule.mem_top : u ∈ _) d⟩
  · rw [LinearMap.mem_eqLocus, LinearMap.smul_apply]
    rcases eq_or_ne 0 d with rfl | hd
    · rw [G.proj_of_mem h0, hc]
    · rw [G.proj_of_mem_ne h0 hd, smul_zero]
      obtain ⟨r, hr⟩ := hspan d
      have h := hL d (D.highestVector w)
      have hv : sugawaraOperator D w 0 (D.highestVector w) = _ := D.sugawara_zero_highestVector w
      rw [← hr, map_smul, hv, smul_comm, add_smul, left_eq_add] at h
      rw [← hr, (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hd.symm)]
  · have h := (Submodule.mem_iInf _).1 hu (d + m)
    rw [LinearMap.mem_eqLocus, LinearMap.smul_apply] at h ⊢
    rw [← modeMap_proj, ← hT, h, map_smul]

end Grading

variable (D w) in
/-- **Sewing elements** on which Sugawara's operators move across the factors, and of which all
sewing elements are multiples. -/
theorem exists_isSewingElements : ∃ γ, IsSewingElements D w (D.dual w) γ ∧
    (∀ n d, (sugawaraOperator D w n).rTensor (D.module (D.dual w)) (γ (d + n)) =
      (sugawaraOperator D (D.dual w) (-n)).lTensor (D.module w) (γ d)) ∧
    ∀ γ', IsSewingElements D w (D.dual w) γ' → ∃ c : ℂ, ∀ d, γ' d = c • γ d := by
  obtain ⟨G, e, h0, hfg, -, -, he⟩ := D.exists_pairing w
  obtain ⟨γ, hγ, hneg, hsew⟩ :=
    G.exists_sewing_of_linearEquiv hfg (modeMap (D.rep (D.dual w))) e he
  have hinj : Function.Injective (e.toLinearMap.lTensor (D.module w)) :=
    (e.lTensor (D.module w)).injective
  have hr : ∀ (f : Module.End ℂ (D.module w)) u,
      e.toLinearMap.lTensor (D.module w) (f.rTensor (D.module (D.dual w)) u) =
        f.rTensor G.boundedDual (e.toLinearMap.lTensor (D.module w) u) := fun f u => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  have hl : ∀ {f : Module.End ℂ (D.module (D.dual w))} {f' : Module.End ℂ G.boundedDual}
      (_ : ∀ u, e (f u) = f' (e u)) u,
      e.toLinearMap.lTensor (D.module w) (f.lTensor (D.module w) u) =
        f'.lTensor (D.module w) (e.toLinearMap.lTensor (D.module w) u) := fun h u => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp]
    exact congrArg (fun q => LinearMap.lTensor (D.module w) q u) (LinearMap.ext h)
  have he' : ∀ m x u, e (modeMap (D.rep (D.dual w)) m x u) = G.contragredient.mode m x (e u) :=
    fun m x u => Subtype.ext (LinearMap.ext fun v => he m x u v)
  refine ⟨γ, ⟨hneg, fun h => (D.isIntegrable w).ne_zero ?_, fun d => hinj ?_, hsew⟩,
    fun n d => hinj ?_, fun γ' hγ' => ?_⟩
  · have h' := LinearMap.congr_fun (hγ 0) (D.highestVector w)
    rwa [h, map_zero, map_zero, G.proj_of_mem h0, LinearMap.zero_apply, eq_comm] at h'
  · rw [hr, map_smul]
    refine G.tensorHom_injective ?_
    rw [G.tensorHom_rTensor, hγ, map_smul, hγ]
    exact LinearMap.ext fun u => sugawaraOperator_zero_proj h0 d u
  · rw [hr, hl (f := sugawaraOperator D (D.dual w) (-n)) fun u => map_sugawara _
      G.contragredient D.form_nondegenerate (Module.finBasis ℂ D.algebra) D.form_symm D.coxeter
      e.toLinearMap he' (-n) u]
    exact G.rTensor_sugawara_eq_lTensor D.form_nondegenerate (Module.finBasis ℂ D.algebra)
      D.form_symm D.coxeter (γ := fun d => e.toLinearMap.lTensor (D.module w) (γ d)) hγ n d
  · have hT : ∀ m d x u, modeMap (D.rep w) m x
        (G.tensorHom (e.toLinearMap.lTensor (D.module w) (γ' (d + m))) u) =
          G.tensorHom (e.toLinearMap.lTensor (D.module w) (γ' d)) (modeMap (D.rep w) m x u) :=
      fun m d x u => by
        have h := congrArg (fun z => G.tensorHom (e.toLinearMap.lTensor (D.module w) z) u)
          (hγ'.2.2.2 m d x)
        rw [map_add, hr, hl (he' (-m) x), map_add, G.tensorHom_rTensor,
          show G.contragredient.mode (-m) x = G.dualMode (-m) x from rfl, G.tensorHom_lTensor,
          neg_neg, map_zero, map_zero, ← sub_eq_add_neg] at h
        exact sub_eq_zero.1 h
    have hL : ∀ d u, sugawaraOperator D w 0
        (G.tensorHom (e.toLinearMap.lTensor (D.module w) (γ' d)) u) =
          ((D.conformalWeight w : ℂ) + d) •
            G.tensorHom (e.toLinearMap.lTensor (D.module w) (γ' d)) u := fun d u => by
      have h := congrArg (fun z => G.tensorHom (e.toLinearMap.lTensor (D.module w) z) u)
        (hγ'.2.2.1 d)
      simp only [hr, G.tensorHom_rTensor, map_smul] at h
      exact h
    obtain ⟨c, hc⟩ := exists_eq_smul_proj h0 hT hL
    refine ⟨c, fun d => hinj (G.tensorHom_injective ?_)⟩
    rw [map_smul, map_smul, hγ, hc]

/-- Sewing elements for all weights. -/
theorem exists_sewingFamily (D : LevelData) :
    ∃ γ : SewingFamily D, ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a) :=
  ⟨fun a => (exists_isSewingElements D a).choose,
    fun a => (exists_isSewingElements D a).choose_spec.1⟩

/-- **Sugawara's operators move across sewing elements**: `L n` on the first factor is `L (-n)` on
the second. -/
theorem IsSewingElements.sugawara {γ : ℤ → D.module w ⊗[ℂ] D.module (LabelSet.dual w)}
    (h : IsSewingElements D w (LabelSet.dual w) γ) (n d : ℤ) :
    (sugawaraOperator D w n).rTensor (D.module (LabelSet.dual w)) (γ (d + n)) =
      (sugawaraOperator D (LabelSet.dual w) (-n)).lTensor (D.module w) (γ d) := by
  obtain ⟨δ, -, hδ, huniq⟩ := exists_isSewingElements D w
  obtain ⟨c, hc⟩ := huniq γ h
  rw [hc, hc, map_smul, map_smul]
  exact congrArg _ (hδ n d)

end LevelVacua

end
