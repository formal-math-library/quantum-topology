/-
The steps of the cube of resolutions of two pigments at zero are edge maps up to signs.
-/
import Canon.Lemmas.FoamCategories.KhRTwo.EdgeMaps
import Canon.Lemmas.FoamCategories.KhRTwo.Grading
import Canon.Lemmas.FoamCategories.KhRTwo.Steps
import Canon.Lemmas.FoamCategories.Sl2.EdgeModuleMap

/-!
# Steps of the cube at zero

For two pigments the state space of a resolution at `x₁ = x₂ = 0` has as coordinates the labellings
of its circles by `1` and `x`.  In these coordinates the membranes of a step at a crossing of an
uncoloured diagram are, up to signs, the multiplication and the comultiplication along the edge of
the cube.

## Main definitions

* `FoamCat.KhRTwo.IsReduction`: coordinates of a state space at zero.

## Main results

* `FoamCat.KhRTwo.exists_isReduction`: they exist.
* `FoamCat.KhRTwo.IsReduction.exists_signs`: the membranes are edge maps up to signs.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks.Window KhovanovB.CubeCommutes

noncomputable section

namespace FoamCat.KhRTwo

set_option maxSynthPendingDepth 3

open Sl2

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

omit [Fintype C] in
/-- Two variables of one circle are zero. -/
theorem labelVar_labelVar_self (a : C) (F : (C → Bool) → ℤ) : labelVar a (labelVar a F) = 0 := by
  funext ℓ
  simp [labelVar_apply]

omit [Fintype C] in
/-- Variables commute. -/
theorem labelVar_comm (a b : C) (F : (C → Bool) → ℤ) :
    labelVar a (labelVar b F) = labelVar b (labelVar a F) := by
  by_cases h : a = b
  · rw [h]
  funext ℓ
  simp only [labelVar_apply, Function.update_of_ne (Ne.symm h), Function.update_of_ne h,
    Function.update_comm h]
  split_ifs <;> rfl

/-- Linear maps keep what vanishes at zero. -/
theorem map_mem_nullPart {N : ℕ} {Γ Γ' : PlaneWeb}
    (T : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') {x : StateSpace N ℤ Γ}
    (hx : x ∈ nullPart N Γ) : T x ∈ nullPart N Γ' := by
  have h := Submodule.mem_map_of_mem (f := T) hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

variable {D : DrawnDiagram} {r r' : D.State}

/-- The map `κ` gives the coordinates of the state space of a resolution at zero: it is onto the
labellings of the circles, vanishes on what vanishes at zero, turns the dot on a segment into the
variable of its circle, with a sign, and is graded. -/
structure IsReduction
    (c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C)
    (γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2))
    (κ : StateSpace 2 ℤ (D.resolution r) →+ ((C → Bool) → ℤ)) : Prop where
  surjective : Function.Surjective κ
  apply_eq_zero_iff : ∀ x, κ x = 0 ↔ x ∈ nullPart 2 (D.resolution r)
  dot : ∀ e x, κ (dotMap (D.isDualWeb_resolution 2 r).separate e.1 x) =
    pigmentSign γ₀ e.1 • labelVar (c e) (κ x)
  degree : ∀ j, ∀ x ∈ StateSpace.part 2 ℤ (D.resolution r) j, ∀ ℓ, κ x ℓ ≠ 0 →
    2 * (xCount ℓ : ℤ) - Fintype.card C = j

/-- **Coordinates** of a state space at zero. -/
theorem exists_isReduction
    {c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C}
    (hc : IsCircleMap c) {γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2)}
    (hγ₀ : (D.resolution r).IsColouring γ₀) : ∃ κ, IsReduction c γ₀ κ := by
  obtain ⟨κ, h₁, h₂, h₃, h₄⟩ := exists_gradedReduction D r hc hγ₀
  let S : (C → Bool) → Finset C := fun ℓ => Finset.univ.filter fun a => ℓ a = true
  have hS : Function.Bijective S := by
    refine ⟨fun ℓ ℓ' h => funext fun a => ?_, fun T => ⟨fun a => decide (a ∈ T), ?_⟩⟩
    · have := Finset.ext_iff.1 h a
      simpa [S] using this
    · ext a
      simp [S]
  let κ' : StateSpace 2 ℤ (D.resolution r) →+ ((C → Bool) → ℤ) :=
    ((LinearMap.funLeft ℤ ℤ S).toAddMonoidHom).comp κ
  have e : ∀ x ℓ, κ' x ℓ = κ x (S ℓ) := fun _ _ => rfl
  refine ⟨κ', fun F => ?_, fun x => ?_, fun i x => funext fun ℓ => ?_, fun j x hx ℓ hℓ => ?_⟩
  · obtain ⟨x, hx⟩ := h₁ fun T => F ((Equiv.ofBijective S hS).symm T)
    refine ⟨x, funext fun ℓ => ?_⟩
    rw [e, hx]
    exact congrArg F ((Equiv.ofBijective S hS).symm_apply_apply ℓ)
  · rw [← h₂]
    refine ⟨fun h => funext fun T => ?_, fun h => funext fun ℓ => by rw [e, h]; rfl⟩
    obtain ⟨ℓ, rfl⟩ := hS.2 T
    rw [← e, h]
    rfl
  · rw [e, h₃, Pi.smul_apply, Pi.smul_apply, raise_apply, labelVar_apply, e]
    congr 1
    simp only [Finset.singleton_subset_iff]
    refine if_congr (by simp [S]) (congrArg (κ x) (Finset.ext fun a => ?_)) rfl
    by_cases ha : a = c i <;> simp [S, ha]
  · exact h₄ j x hx (S ℓ) hℓ

namespace IsReduction

variable {c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C}
  {γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2)}
  {κ : StateSpace 2 ℤ (D.resolution r) →+ ((C → Bool) → ℤ)}

/-- **The unit is homogeneous.** -/
theorem exists_unit (h : IsReduction c γ₀ κ) :
    ∃ u ∈ StateSpace.part 2 ℤ (D.resolution r) (-Fintype.card C), κ u = unit C := by
  obtain ⟨u, hu⟩ := h.surjective (unit C)
  obtain ⟨π, hπ⟩ := exists_projection (StateSpace.isInternal_part 2 ℤ (D.resolution r))
    (-Fintype.card C)
  have key : ∀ x, π x ∈ StateSpace.part 2 ℤ (D.resolution r) (-Fintype.card C) ∧
      ∀ ℓ, κ (π x) ℓ = if xCount ℓ = 0 then κ x ℓ else 0 := by
    intro x
    refine Submodule.iSup_induction (StateSpace.part 2 ℤ (D.resolution r))
      (motive := fun x => π x ∈ StateSpace.part 2 ℤ (D.resolution r) (-Fintype.card C) ∧
        ∀ ℓ, κ (π x) ℓ = if xCount ℓ = 0 then κ x ℓ else 0)
      ((StateSpace.iSup_part 2 ℤ (D.resolution r)).ge (Submodule.mem_top (x := x)))
      (fun i x hx => ?_) ?_ fun x y hx hy => ?_
    · rw [hπ i x hx]
      by_cases hi : i = -Fintype.card C
      · subst hi
        refine ⟨by rwa [if_pos rfl], fun ℓ => ?_⟩
        rw [if_pos rfl]
        by_cases h0 : κ x ℓ = 0
        · simp [h0]
        · have := h.degree _ x hx ℓ h0
          rw [if_pos (by omega)]
      · refine ⟨by rw [if_neg hi]; exact zero_mem _, fun ℓ => ?_⟩
        rw [if_neg hi, map_zero, Pi.zero_apply]
        by_cases h0 : κ x ℓ = 0
        · simp [h0]
        · have := h.degree _ x hx ℓ h0
          rw [if_neg (by omega)]
    · simp
    · rw [map_add]
      refine ⟨add_mem hx.1 hy.1, fun ℓ => ?_⟩
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hx.2, hy.2]
      split_ifs <;> simp
  refine ⟨π u, (key u).1, funext fun ℓ => ?_⟩
  rw [(key u).2, hu]
  split_ifs with h0
  · rfl
  · rw [unit, Pi.single_apply, if_neg]
    rintro rfl
    exact h0 (by simp [xCount])

variable {c' : {e : Fin (D.resolution r').numEdges // (D.resolution r').thickness e = 1} → C'}
  {γ₀' : Fin (D.resolution r').numEdges → Finset (Fin 2)}
  {κ' : StateSpace 2 ℤ (D.resolution r') →+ ((C' → Bool) → ℤ)}

/-- **Linear maps descend** to the coordinates at zero. -/
theorem exists_descent (h : IsReduction c γ₀ κ) (h' : IsReduction c' γ₀' κ')
    (T : StateSpace 2 ℤ (D.resolution r) →ₗ[SymPoly 2 ℤ] StateSpace 2 ℤ (D.resolution r')) :
    ∃ t : ((C → Bool) → ℤ) →ₗ[ℤ] ((C' → Bool) → ℤ), ∀ x, t (κ x) = κ' (T x) := by
  have key : ∀ x y, κ x = κ y → κ' (T x) = κ' (T y) := fun x y e => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, h'.apply_eq_zero_iff]
    exact map_mem_nullPart T ((h.apply_eq_zero_iff _).1 (by rw [map_sub, e, sub_self]))
  have hs := Function.surjInv_eq h.surjective
  refine ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun F => κ' (T (Function.surjInv h.surjective F))
      map_zero' := (key _ 0 (by rw [hs, map_zero])).trans (by rw [map_zero, map_zero])
      map_add' := fun F G => (key _ (Function.surjInv h.surjective F +
        Function.surjInv h.surjective G) (by rw [hs, map_add, hs, hs])).trans
          (by rw [map_add, map_add]) }, fun x => key _ _ (hs _)⟩

/-- A dot that slides along a linear map is a variable that commutes with its descent. -/
theorem descent_labelVar (h : IsReduction c γ₀ κ) (h' : IsReduction c' γ₀' κ')
    {T : StateSpace 2 ℤ (D.resolution r) →ₗ[SymPoly 2 ℤ] StateSpace 2 ℤ (D.resolution r')}
    {t : ((C → Bool) → ℤ) →ₗ[ℤ] ((C' → Bool) → ℤ)} (ht : ∀ x, t (κ x) = κ' (T x))
    {e : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1}}
    {e' : {e : Fin (D.resolution r').numEdges // (D.resolution r').thickness e = 1}}
    (hs : pigmentSign γ₀ e.1 = pigmentSign γ₀' e'.1)
    (hdot : ∀ x, dotMap (D.isDualWeb_resolution 2 r').separate e'.1 (T x) =
      T (dotMap (D.isDualWeb_resolution 2 r).separate e.1 x)) (F : (C → Bool) → ℤ) :
    t (labelVar (c e) F) = labelVar (c' e') (t F) := by
  obtain ⟨x, rfl⟩ := h.surjective F
  have k := ht (dotMap (D.isDualWeb_resolution 2 r).separate e.1 x)
  rw [h.dot, ← hdot, h'.dot, ← hs, map_smul] at k
  have hu : pigmentSign γ₀ e.1 * pigmentSign γ₀ e.1 = 1 := by
    unfold pigmentSign
    split_ifs <;> norm_num
  rw [ht, ← one_smul ℤ (t _), ← hu, mul_smul, k, smul_smul, hu, one_smul]

/-- A linear map of degree one has the degree of a saddle. -/
theorem xCount_of_descent_unit (h : IsReduction c γ₀ κ) (h' : IsReduction c' γ₀' κ')
    {T : StateSpace 2 ℤ (D.resolution r) →ₗ[SymPoly 2 ℤ] StateSpace 2 ℤ (D.resolution r')}
    {t : ((C → Bool) → ℤ) →ₗ[ℤ] ((C' → Bool) → ℤ)} (ht : ∀ x, t (κ x) = κ' (T x))
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part 2 ℤ (D.resolution r) j,
      T x ∈ StateSpace.part 2 ℤ (D.resolution r') (j + 1))
    {X : Type*} {f : X → C} {g : X → C'} {p q : X} (hfg : MergeOrSplit f g p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) {ℓ : C' → Bool}
    (hℓ : t (unit C) ℓ ≠ 0) : xCount ℓ = edgeShift f p q := by
  obtain ⟨u, hu, hκ⟩ := h.exists_unit
  rw [← hκ, ht] at hℓ
  have k := h'.degree _ _ (hdeg _ u hu) ℓ hℓ
  have e := edgeShift_eq hfg hf hg
  omega

/-- A round trip that squares to the square of the difference of two dots. -/
theorem descent_sq (h : IsReduction c γ₀ κ)
    {T : Module.End (SymPoly 2 ℤ) (StateSpace 2 ℤ (D.resolution r))}
    {t : ((C → Bool) → ℤ) →ₗ[ℤ] ((C → Bool) → ℤ)} (ht : ∀ x, t (κ x) = κ (T x))
    {e e' : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1}}
    (hT : T ^ 2 = (dotMap (D.isDualWeb_resolution 2 r).separate e.1 -
      dotMap (D.isDualWeb_resolution 2 r).separate e'.1 : Module.End _ _) ^ 2)
    (F : (C → Bool) → ℤ) : ∃ ε : ℤˣ, t (t F) =
      (ε : ℤ) • (2 : ℤ) • labelVar (c e) (labelVar (c e') F) := by
  obtain ⟨x, rfl⟩ := h.surjective F
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, pigmentSign γ₀ e.1 = s := by
    unfold pigmentSign
    split_ifs
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  obtain ⟨s', hs'⟩ : ∃ s : ℤˣ, pigmentSign γ₀ e'.1 = s := by
    unfold pigmentSign
    split_ifs
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  refine ⟨-(s * s'), ?_⟩
  have k := LinearMap.congr_fun hT x
  rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply] at k
  rw [ht, ht, k]
  simp only [LinearMap.sub_apply, map_sub, h.dot, hs, hs', map_smul, labelVar_labelVar_self,
    smul_zero, labelVar_comm (c e') (c e)]
  push_cast
  module

/-- **The steps of the cube** are edge maps up to signs. -/
theorem exists_signs (h : IsReduction c γ₀ κ) (h' : IsReduction c' γ₀' κ') (hD : D.IsUncoloured)
    {d : Fin D.numCrossings} (hne : ∀ i, i ≠ d → r' i = r i) (hd : (r' d : ℕ) = r d + 1)
    {X : Type*} [Fintype X] [DecidableEq X] {f : X → C} {g : X → C'} {p q : X}
    (hfg : MergeOrSplit f g p q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hX : ∀ z, ∃ e e', D.pieceAt r e.1 = D.pieceAt r' e'.1 ∧ c e = f z ∧ c' e' = g z ∧
      pigmentSign γ₀ e.1 = pigmentSign γ₀' e'.1)
    (hc : ∃ e e', D.pieceAt r e.1 = .inr (d, 0) ∧ D.pieceAt r e'.1 = .inr (d, 1) ∧
      (c e = f p ∧ c e' = f q ∨ c e = f q ∧ c e' = f p))
    (hc' : ∃ e e', D.pieceAt r' e.1 = .inr (d, 0) ∧ D.pieceAt r' e'.1 = .inr (d, 6) ∧
      (c' e = g p ∧ c' e' = g q ∨ c' e = g q ∧ c' e' = g p)) :
    ∃ σ σ' : ℤˣ, (∀ x, κ' (riseMap 2 hne hd x) = (σ : ℤ) • edgeLin f g p q (κ x)) ∧
      ∀ x, κ (fallMap 2 hne hd x) = (σ' : ℤ) • edgeLin g f p q (κ' x) := by
  obtain ⟨t, ht⟩ := h.exists_descent h' (riseMap 2 hne hd)
  obtain ⟨t', ht'⟩ := h'.exists_descent h (fallMap 2 hne hd)
  have hsq : f p ≠ f q → ∃ ε : ℤˣ, t' (t (t' (t (unit C)))) =
      (ε : ℤ) • (2 : ℤ) • labelVar (f p) (labelVar (f q) (unit C)) := fun _ => by
    obtain ⟨e, e', he, he', hee⟩ := hc
    obtain ⟨ε, hε⟩ := h.descent_sq (t := t' ∘ₗ t)
      (T := (fallMap 2 hne hd).comp (riseMap 2 hne hd))
      (fun x => by rw [LinearMap.comp_apply, ht, ht', LinearMap.comp_apply])
      (fallMap_mul_riseMap_sq hD hne hd he he') (unit C)
    refine ⟨ε, hε.trans ?_⟩
    rcases hee with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    rw [labelVar_comm]
  have hsq' : g p ≠ g q → ∃ ε : ℤˣ, t (t' (t (t' (unit C')))) =
      (ε : ℤ) • (2 : ℤ) • labelVar (g p) (labelVar (g q) (unit C')) := fun _ => by
    obtain ⟨e, e', he, he', hee⟩ := hc'
    obtain ⟨ε, hε⟩ := h'.descent_sq (t := t ∘ₗ t')
      (T := (riseMap 2 hne hd).comp (fallMap 2 hne hd))
      (fun x => by rw [LinearMap.comp_apply, ht', ht, LinearMap.comp_apply])
      (riseMap_mul_fallMap_sq hD hne hd he he') (unit C')
    refine ⟨ε, hε.trans ?_⟩
    rcases hee with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    rw [labelVar_comm]
  obtain ⟨σ, σ', hσ, hσ'⟩ := exists_signs_of_sq hfg hf hg t t' (fun z F => by
      obtain ⟨e, e', hee, hz, hz', hs⟩ := hX z
      rw [← hz, ← hz']
      exact h.descent_labelVar h' ht hs
        (fun x => dotMap_riseMap hD hne hd hee (e.2.trans e'.2.symm) x) F)
    (fun z F => by
      obtain ⟨e, e', hee, hz, hz', hs⟩ := hX z
      rw [← hz, ← hz']
      exact h'.descent_labelVar h ht' hs.symm
        (fun x => dotMap_fallMap hD hne hd hee (e.2.trans e'.2.symm) x) F)
    (fun ℓ hℓ => h.xCount_of_descent_unit h' ht (fun j x hx => riseMap_mem_part hne hd hx) hfg hf hg
      hℓ)
    (fun ℓ hℓ => h'.xCount_of_descent_unit h ht' (fun j x hx => fallMap_mem_part hne hd hx)
      hfg.symm hg hf hℓ) hsq hsq'
  exact ⟨σ, σ', fun x => by rw [← ht, hσ]; rfl, fun x => by rw [← ht', hσ']; rfl⟩

end IsReduction

end FoamCat.KhRTwo

end
