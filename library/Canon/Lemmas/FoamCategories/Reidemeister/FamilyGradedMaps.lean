/-
Graded chain maps of diagrams from maps of local families.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FoamCategories.Reidemeister.FamilyChainMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# Graded chain maps from maps of local families

A natural map of local families that commutes with the local differentials is a chain map that
keeps both degrees, and two of them that are inverse up to natural homotopies are inverse up to
homotopy.  The parts between two resolutions are the components of the maps of the families.

* `FoamCat.componentMap_outerParity_smul_mem`: homotopies keep the degree `j`.
* `FoamCat.exists_gradedChainMap_component`: the chain map.
* `FoamCat.exists_isHomotopyInverse_component`: a pair of inverse ones.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.StateFamily

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {p q q' : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
  (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings) {N : ℕ}

/-- The components of a homotopy with the parities of the outer choices keep the degree `j`. -/
theorem componentMap_outerParity_smul_mem {n : ℤ}
    {u : ∀ o, (∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N ℤ]
      ∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))}
    (hu : IsNaturalMap (localFamily hD e N ℤ) (localFamily hD e N ℤ) n u) (i i' j : ℤ)
    {x : D.Chain N ℤ i} (hx : x ∈ D.chainPart N ℤ i j) :
    componentMap (chainComponent hD e hD e fun o => outerParity o • u o) i i' x ∈
      D.chainPart N ℤ i' j := by
  refine componentMap_mem_chainPart _ (fun r r' m a ha => ?_) i i' j hx
  obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hD e).surjective r
  obtain ⟨⟨o', l'⟩, rfl⟩ := (splitState hD e).surjective r'
  by_cases ho : o' = o
  · subst ho
    have h := chainComponent_mem hD e hD e hu _ (splitState hD e (o', l')) m a ha
    rw [chainComponent_apply] at h
    rw [chainComponent_apply, LinearMap.smul_apply, Pi.smul_apply, smul_comm]
    exact zsmul_mem h _
  · rw [chainComponent_eq_zero hD e hD e ho]
    exact zero_mem _

variable (hsign : ∀ c, D'.IsPositive (e' (.inl c)) ↔ D.IsPositive (e (.inl c)))
  {f : ∀ o, (∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N ℤ]
    ∀ l, StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))}
  (hf : IsNaturalMap (localFamily hD e N ℤ) (localFamily hD' e' N ℤ) 0 f)
  (cf : ∀ o a, f o ((localFamily hD e N ℤ).diff o a) = (localFamily hD' e' N ℤ).diff o (f o a))
include hsign hf cf

open Classical in
/-- **A graded chain map with the components of a map of families**: its map in each homological
degree and its part between two resolutions are given by them. -/
theorem exists_gradedChainMap_component :
    ∃ F : GradedChainMap N D D' 0,
      (∀ i, F.toFun i = componentMap (chainComponent hD e hD' e' f) i i) ∧
        ∀ r r', F.component r r' = chainComponent hD e hD' e' f r r' := by
  refine ⟨⟨fun i => componentMap (chainComponent hD e hD' e' f) i i, fun i i' => ?_,
    fun i j x hx => by simpa using componentMap_chainComponent_mem hD e hD' e' hf i i j hx⟩,
    fun _ => rfl, fun r r' => ?_⟩
  · by_cases hi : i' = i + 1
    · subst hi
      exact LinearMap.ext fun x =>
        (componentMap_chainComponent_differential hD e hD' e' hsign hf cf i _ rfl x).symm
    · rw [D'.differential_eq_zero N ℤ hi, D.differential_eq_zero N ℤ hi, LinearMap.zero_comp,
        LinearMap.comp_zero]
  · unfold GradedChainMap.component
    split_ifs with h
    · refine LinearMap.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
        componentMap_apply]
      rw [Finset.sum_eq_single (⟨r, rfl⟩ : {s : D.State // D.stateDegree s = D.stateDegree r})
        (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    · by_contra hne
      exact h (by simpa using chainComponent_support hD e hD' e' hsign hf r r' (Ne.symm hne))

/-- **Inverse up to homotopy.**  Maps of families in both directions that are inverse up to natural
homotopies give graded chain maps inverse up to homotopy, with their components. -/
theorem exists_isHomotopyInverse_component
    {g : ∀ o, (∀ l, StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))) →ₗ[SymPoly N ℤ]
      ∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))}
    (hg : IsNaturalMap (localFamily hD' e' N ℤ) (localFamily hD e N ℤ) 0 g)
    (cg : ∀ o a, g o ((localFamily hD' e' N ℤ).diff o a) = (localFamily hD e N ℤ).diff o (g o a))
    {u : ∀ o, (∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) →ₗ[SymPoly N ℤ]
      ∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))}
    (hu : IsNaturalMap (localFamily hD e N ℤ) (localFamily hD e N ℤ) (-1) u)
    (hgf : ∀ o a, g o (f o a) = a + (localFamily hD e N ℤ).diff o (u o a) +
      u o ((localFamily hD e N ℤ).diff o a))
    {v : ∀ o, (∀ l, StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))) →ₗ[SymPoly N ℤ]
      ∀ l, StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))}
    (hv : IsNaturalMap (localFamily hD' e' N ℤ) (localFamily hD' e' N ℤ) (-1) v)
    (hfg : ∀ o a, f o (g o a) = a + (localFamily hD' e' N ℤ).diff o (v o a) +
      v o ((localFamily hD' e' N ℤ).diff o a)) :
    ∃ (F : GradedChainMap N D D' 0) (G : GradedChainMap N D' D 0), F.IsHomotopyInverse G ∧
      (∀ r r', F.component r r' = chainComponent hD e hD' e' f r r') ∧
      ∀ r r', G.component r r' = chainComponent hD' e' hD e g r r' := by
  obtain ⟨F, hF, hFc⟩ := exists_gradedChainMap_component hD e hD' e' hsign hf cf
  obtain ⟨G, hG, hGc⟩ :=
    exists_gradedChainMap_component hD' e' hD e (fun c => (hsign c).symm) hg cg
  refine ⟨F, G, ⟨?_, ?_⟩, hFc, hGc⟩
  · refine ⟨fun i i' => if i' + 1 = i then
        componentMap (chainComponent hD e hD e fun o => outerParity o • u o) i i' else 0,
      fun i i' h => if_neg h, fun i i' j x hx => ?_, fun i => LinearMap.ext fun x => ?_⟩
    · dsimp only
      split_ifs
      · exact componentMap_outerParity_smul_mem hD e hu i i' j hx
      · exact zero_mem _
    · have key := componentMap_chainComponent_homotopy hD e hD' e' hsign (g := g) hf hu hgf
        (i - 1) i (i + 1) (sub_add_cancel i 1) rfl x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_coe, id_eq, hF, hG,
        LinearMap.add_apply, if_pos (sub_add_cancel i 1), if_true]
      rw [key]
      abel
  · refine ⟨fun i i' => if i' + 1 = i then
        componentMap (chainComponent hD' e' hD' e' fun o => outerParity o • v o) i i' else 0,
      fun i i' h => if_neg h, fun i i' j x hx => ?_, fun i => LinearMap.ext fun x => ?_⟩
    · dsimp only
      split_ifs
      · exact componentMap_outerParity_smul_mem hD' e' hv i i' j hx
      · exact zero_mem _
    · have key := componentMap_chainComponent_homotopy hD' e' hD e (fun c => (hsign c).symm)
        (g := f) hg hv hfg (i - 1) i (i + 1) (sub_add_cancel i 1) rfl x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_coe, id_eq, hF, hG,
        LinearMap.add_apply, if_pos (sub_add_cancel i 1), if_true]
      rw [key]
      abel

end FoamCat
