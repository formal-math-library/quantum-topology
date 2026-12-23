/-
The vectors of lowest energy of the modules of one level.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Intertwiner
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.TopLevel
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# The top levels

The vectors of lowest energy of an integrable module are those that the loops vanishing at zero
kill.  They form a simple representation of finite dimension, and its dual has a highest weight
vector of the dual weight.

## Main results

* `LevelVacua.LevelData.finite_topSpace`, `LevelVacua.LevelData.topSpace_eq_top`: the top level is
  simple of finite dimension.
* `LevelVacua.LevelData.exists_dualVector`: the highest weight vector of its dual.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The level zero of an irreducible module is simple** under the zero modes. -/
theorem LieAlgebra.Currents.Grading.eq_level_zero {k g M : Type*} [Field k] [LieRing g]
    [LieAlgebra k g] [AddCommGroup M] [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k}
    {J : Currents κ ℓ M} (G : J.Grading) (h0 : G.level 0 = J.singularVectors)
    (hirr : ∀ S : Submodule k M, (∀ m x, ∀ w ∈ S, J.mode m x w ∈ S) → S = ⊥ ∨ S = ⊤)
    {U : Submodule k M} (hU : U ≤ G.level 0) (hUz : ∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U)
    (hne : U ≠ ⊥) : U = G.level 0 := by
  have hgen := iSup_energyLevel_of_irreducible hirr (h0 ▸ hU) hUz hne
  have hlev : ∀ d : ℕ, J.energyLevel U d ≤ G.level d := fun d => Submodule.span_le.2 fun w hw => by
    induction hw with
    | base hv => exact hU hv
    | step q x _ _ ih =>
      have := G.mode_mem (-(q : ℤ)) x _ _ ih
      rwa [sub_neg_eq_add, ← Nat.cast_add] at this
  refine le_antisymm hU fun w hw => ?_
  rw [← G.proj_of_mem hw]
  clear hw
  induction (hgen ▸ Submodule.mem_top : w ∈ ⨆ d, J.energyLevel U d) using
    Submodule.iSup_induction' with
  | mem d w hw =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [energyLevel_zero] at hw
      rwa [G.proj_of_mem (hU hw)]
    · rw [G.proj_of_mem_ne (hlev d hw) (by omega)]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw

namespace LevelVacua

section Level

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ)

/-- The vectors killed by the loops that vanish at zero are those killed by the positive modes. -/
theorem topSpace_eq_singularVectors : topSpace ρ = (currents ρ hρ).singularVectors := by
  ext u
  rw [mem_topSpace, Currents.mem_singularVectors]
  refine ⟨fun h m hm x => h _ (fun k hk => HahnSeries.coeff_single_of_ne (by omega)) x,
    fun h f hf x => ?_⟩
  obtain ⟨N, hN⟩ := hρ u
  refine (loop_apply_eq_sum ρ (fun d hd => hN d x hd) hf (hi := N) (by omega)).trans
    (Finset.sum_eq_zero fun k hk => ?_)
  rw [show modeMap ρ k x u = 0 from h k (by simp only [Finset.mem_Icc] at hk; omega) x, smul_zero]

variable {ρ} in
/-- The top level of an irreducible module is simple. -/
theorem eq_top_of_topAction_mem (G : (currents ρ hρ).Grading)
    (h0 : G.level 0 = (currents ρ hρ).singularVectors)
    (hirr : ∀ S : Submodule ℂ M, (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊥ ∨ S = ⊤)
    {S : Submodule ℂ (topSpace ρ)} (hne : S ≠ ⊥) (hS : ∀ x, ∀ u ∈ S, topAction ρ x u ∈ S) :
    S = ⊤ := by
  have htop : G.level 0 = topSpace ρ := h0.trans (topSpace_eq_singularVectors ρ hρ).symm
  have key := G.eq_level_zero h0 (fun T hT => hirr T fun u w => apply_mem_of_mode_mem hρ hT u)
    (U := S.map (topSpace ρ).subtype) ((Submodule.map_subtype_le _ _).trans htop.ge) ?_
    fun h => hne ?_
  · exact Submodule.map_injective_of_injective (topSpace ρ).injective_subtype
      (key.trans (htop.trans (Submodule.map_subtype_top _).symm))
  · rintro x _ ⟨u, hu, rfl⟩
    exact ⟨_, hS x u hu, LinearMap.congr_fun (modeMap_zero ρ x).symm u.1⟩
  · exact Submodule.map_injective_of_injective (topSpace ρ).injective_subtype
      (h.trans (Submodule.map_bot _).symm)

end Level

namespace LevelData

variable {D : LevelData} (a : D.Label)

/-- The top level has finite dimension. -/
theorem finite_topSpace : Module.Finite ℂ (topSpace (D.rep a)) := by
  obtain ⟨G, -, -, hfg, h0, -⟩ := D.exists_pairing a
  rw [topSpace_eq_singularVectors _ (D.isSmoothModule_rep a), ← h0]
  exact Module.Finite.iff_fg.2 (hfg 0)

/-- The highest weight vector is in the top level. -/
theorem highestVector_mem_topSpace : D.highestVector a ∈ topSpace (D.rep a) :=
  mem_topSpace.2 fun f hf x => (D.isIntegrable a).pos f x fun k hk => hf k (by omega)

variable (D) in
/-- The highest vector in the top level. -/
def topVector : topSpace (D.rep a) := ⟨D.highestVector a, highestVector_mem_topSpace a⟩

/-- The top level is a simple representation. -/
theorem topSpace_eq_top {S : Submodule ℂ (topSpace (D.rep a))} (h0 : S ≠ ⊥)
    (hS : ∀ x, ∀ u ∈ S, topAction (D.rep a) x u ∈ S) : S = ⊤ := by
  obtain ⟨G, -, -, -, hG, -⟩ := D.exists_pairing a
  exact eq_top_of_topAction_mem _ G hG (D.eq_bot_or_top a) h0 hS

/-- **The lowest form**: a highest weight vector of the dual weight in the dual of the top level. -/
theorem exists_dualVector : ∃ φ : Module.Dual ℂ (topSpace (D.rep a)), φ ≠ 0 ∧
    ∀ i u, φ (topAction (D.rep a) (D.datum.gen.e i) u) = 0 ∧
      φ (topAction (D.rep a) (D.datum.gen.h i) u) = -((D.dual a).1 i * φ u) := by
  obtain ⟨G, E, -, -, hG, hspan, hE⟩ := D.exists_pairing a
  have hI := D.isIntegrable (D.dual a)
  let ψ : Dual ℂ (D.module a) := (E (D.highestVector (D.dual a))).1
  have hmode : ∀ x (u : topSpace (D.rep a)), ψ (topAction (D.rep a) x u) =
      -(E ((D.rep (D.dual a)).toLieHom (D.datum.mono 0 x) (D.highestVector (D.dual a)))).1 u :=
    fun x u => (congrArg ψ (LinearMap.congr_fun (modeMap_zero (D.rep a) x).symm u.1)).trans
      (neg_eq_iff_eq_neg.1 (hE 0 x _ u.1).symm)
  refine ⟨ψ ∘ₗ (topSpace (D.rep a)).subtype, fun h => hI.ne_zero ?_, fun i u => ⟨?_, ?_⟩⟩
  · refine E.map_eq_zero_iff.1 (Subtype.ext (G.ext_level fun d w hw => ?_))
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · rw [G.level_neg d hd, Submodule.mem_bot] at hw
      rw [hw, map_zero, map_zero]
    · rw [hG, ← topSpace_eq_singularVectors] at hw
      exact LinearMap.congr_fun h ⟨w, hw⟩
    · refine ((hspan d hd).trans (iSup₂_le fun k hk => Submodule.map₂_le.2 fun x _ u _ => ?_) hw :
        w ∈ LinearMap.ker ψ)
      have h0 : modeMap (D.rep (D.dual a)) k x (D.highestVector (D.dual a)) = 0 :=
        hI.pos _ x fun j hj => HahnSeries.coeff_single_of_ne (by omega)
      have h1 := hE k x (D.highestVector (D.dual a)) u
      rw [h0, map_zero] at h1
      exact neg_eq_zero.1 h1.symm
  · refine (hmode _ u).trans ?_
    rw [hI.raise, map_zero]
    exact neg_zero
  · refine (hmode _ u).trans ?_
    rw [hI.weight, map_smul]
    rfl

end LevelData

end LevelVacua
