/-
Changing the pigments of the colouring model.
-/
import Canon.Lemmas.Bicategory.PresentedGraded
import Canon.Lemmas.FoamCategories.SymModel.FoamWeight
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate
import Canon.Lemmas.FoamCategories.SymModel.SplitCost

/-!
# Changing the pigments

The values of foams are natural in the field of the pigments.  When the pigments are multiplied
by `u ^ 2`, a foam of degree `d` between two webs changes by `u` to the power `d` plus the cost
of the splits above minus the cost of those below.

* `FoamCat.SymModel.stateOp_map`: naturality.
* `FoamCat.SymModel.stateOp_scale`: scaling.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ} {K K' : Type*} [Field K] [Field K'] {x : Fin n → K}

/-- Elementary functions of multiples. -/
theorem elemOn_smul (c : K) (x : Fin n → K) (S : Finset (Fin n)) (j : ℕ) :
    elemOn (c • x) S j = c ^ j * elemOn x S j := by
  rw [elemOn_eq_sum_powersetCard, elemOn_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp [Finset.prod_mul_distrib, (Finset.mem_powersetCard.1 hT).2]

/-- Discriminants of multiples. -/
theorem discriminant_smul (c : K) (x : Fin n → K) (A B : Finset (Fin n)) :
    discriminant (c • x) A B = c ^ (A.card * B.card) * discriminant x A B := by
  simp [discriminant, ← mul_sub, Finset.prod_mul_distrib, ← pow_mul, mul_comm B.card]

/-- The weights are natural. -/
theorem map_foamWeight (φ : K →+* K') (x : Fin n → K) (g : FoamGen)
    (t t' : List (List (Finset (Fin n)))) :
    φ (foamWeight x g t t') = foamWeight (φ ∘ x) g t t' := by
  cases h : g.piece <;> simp [foamWeight, h, map_elemOn, discriminant, map_prod]

/-- The sizes of the sets of a colouring. -/
theorem card_getD (c : List (Finset (Fin n))) (i : ℕ) :
    (c.getD i ∅).card = (c.map Finset.card).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c[i]? <;> rfl

/-- **The weight of a generating foam after scaling.** -/
theorem foamWeight_smul {u : K} {g : FoamGen} {c c' : List (Finset (Fin n))}
    {t t' : List (List (Finset (Fin n)))} (hc : webOk g.reg c)
    (ht : IsPath (succStep webSucc) g.dom c c' t) (ht' : IsPath (succStep webSucc) g.cod c c' t') :
    foamWeight (u ^ 2 • x) g t t' =
      u ^ (g.degree + (splitCost n g.cod g.reg - splitCost n g.dom g.reg)) *
        foamWeight x g t t' := by
  obtain ⟨Ld, hd, -⟩ := stepsAllowed_webSucc.ok_of_isPath hc ht
  obtain ⟨Lc, hc', -⟩ := stepsAllowed_webSucc.ok_of_isPath hc ht'
  rw [splitCost_cod_sub_dom g hd hc']
  obtain ⟨L, hL, hcc⟩ := hc
  obtain ⟨P, π, R⟩ := g
  obtain rfl := Option.some.inj hL
  cases π with
  | dot a j =>
    simp only [foamWeight, FoamGen.degree, costGain, add_zero, elemOn_smul]
    rw [← pow_mul, ← zpow_natCast u (2 * _)]
    push_cast
    rfl
  | cap a b =>
    obtain ⟨d, s', ⟨c₁, s'', ⟨rfl, rfl⟩, hd', rfl⟩, -, rfl⟩ := ht
    have hs := apply_of_mem_webSucc hd'
    rw [show c₁.map Finset.card = P ++ [a + b] ++ R from hcc] at hs
    have hm : d.map Finset.card = P ++ [a, b] ++ R :=
      apply_vertex (x := .split a b) (P := P) (by
        simpa [Vertex.step, Vertex.input, WebStep.shift] using hs)
    simp only [foamWeight, FoamGen.degree, costGain, List.tail_cons, List.headI_cons,
      discriminant_smul, card_getD, hm]
    simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right,
      le_refl, Nat.le_add_right, Nat.sub_self, Nat.add_sub_cancel_left, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mul_inv, ← pow_mul, ← zpow_natCast u (2 * _), ← zpow_neg]
    congr 2
    push_cast
    ring
  | zip a b =>
    obtain ⟨-, rfl⟩ := ht
    simp only [foamWeight, FoamGen.degree, costGain, List.headI_cons, discriminant_smul,
      card_getD, show c.map Finset.card = P ++ [a, b] ++ R from hcc]
    simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right,
      le_refl, Nat.le_add_right, Nat.sub_self, Nat.add_sub_cancel_left, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [← pow_mul, ← zpow_natCast u (2 * _)]
    congr 2
    push_cast
    ring
  | _ => simp [foamWeight, FoamGen.degree, costGain]

/-- The change of field on combinations of paths. -/
noncomputable def mapStates (φ : K →+* K') :
    (List (List (Finset (Fin n))) →₀ K) →+ List (List (Finset (Fin n))) →₀ K' :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

/-- The change of field on one path. -/
@[simp]
theorem mapStates_single (φ : K →+* K') (s : List (List (Finset (Fin n)))) (a : K) :
    mapStates φ (Finsupp.single s a) = Finsupp.single s (φ a) :=
  Finsupp.mapRange_single (hf := map_zero φ)

/-- The change of field of a multiple. -/
theorem mapStates_smul (φ : K →+* K') (a : K) (v : List (List (Finset (Fin n))) →₀ K) :
    mapStates φ (a • v) = φ a • mapStates φ v :=
  Finsupp.ext fun _ => by simp [mapStates]

/-- The operators of the layers are natural. -/
theorem labelOp_map (φ : K →+* K') (p q : ℕ) (g : FoamGen)
    (v : List (List (Finset (Fin n))) →₀ K) :
    labelOp (foamLoc (φ ∘ x)) p q g (mapStates φ v) =
      mapStates φ (labelOp (foamLoc x) p q g v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single s a =>
    rw [mapStates_single, ← Finsupp.smul_single_one s (φ a), map_smul,
      ← Finsupp.smul_single_one s a, map_smul, mapStates_smul, labelOp_single, labelOp_single]
    congr 1
    split_ifs
    · cases h : (s.drop p).take (s.length - q - p) with
      | nil => simp [foamLoc, weightLoc]
      | cons c t => simp [foamLoc, weightLoc, map_sum, embed_single, map_foamWeight]
    · simp

variable {k : Type*} [Field k] [Algebra k K] [Algebra k K']

/-- **The operators are natural in the field.** -/
theorem stateOp_map (φ : K →ₐ[k] K') (m : FoamCell k) (v : List (List (Finset (Fin n))) →₀ K) :
    stateOp (foamLoc (φ ∘ x)) (FreeAlgebra.lift k (FreeAlgebra.ι K') m)
        (mapStates (φ : K →+* K') v) =
      mapStates (φ : K →+* K')
        (stateOp (foamLoc x) (FreeAlgebra.lift k (FreeAlgebra.ι K) m) v) := by
  induction m using FreeAlgebra.induction generalizing v with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply k K' (FoamCell K'),
      IsScalarTower.algebraMap_apply k K (FoamCell K), stateOp_algebraMap, stateOp_algebraMap]
    ext s
    simp [mapStates, Algebra.smul_def]
  | grade1 l =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, stateOp_ι, stateOp_ι]
    exact labelOp_map (φ : K →+* K') _ _ _ v
  | mul a b ha hb => simp [stateOp_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

variable {u : K}

/-- A layer after scaling. -/
theorem labelOp_smul {o : Option (List ℕ)} {l : Layer WebStep FoamGen}
    (h1 : l.2.1.reg = wordAct (webAct n) l.2.2 o) {s : List (List (Finset (Fin n)))}
    (hs : IsPathState (succStep webSucc) webOk o (l.1 ++ l.2.1.dom ++ l.2.2) s) :
    labelOp (foamLoc (u ^ 2 • x)) l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) =
      u ^ (l.2.1.degree + (splitCost n l.2.1.cod l.2.1.reg - splitCost n l.2.1.dom l.2.1.reg)) •
        labelOp (foamLoc x) l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) := by
  obtain ⟨c, c₁, c₂, c₃, pre, t, post, rfl, hpre, hpost, hc, hc₁, -, ht, -⟩ :=
    hs.exists_context stepsAllowed_webSucc
  rw [labelOp_single_context _ _ hpre hpost, labelOp_single_context _ _ hpre hpost, foamLoc,
    foamLoc, weightLoc_of_isPath webSucc FoamGen.cod _ _ ht,
    weightLoc_of_isPath webSucc FoamGen.cod _ _ ht, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  rw [embed_single, embed_single, Finsupp.smul_single, smul_eq_mul,
    foamWeight_smul (h1 ▸ hc₁) ht ((mem_pathsBetween webSucc).1 ht')]

variable (hu : u ≠ 0)
include hu

/-- A diagram after scaling. -/
theorem stateOp_prod_smul {o : Option (List ℕ)} {d : List (Layer WebStep FoamGen)}
    {y z : List WebStep}
    (hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o y z d)
    {v : List (List (Finset (Fin n))) →₀ K}
    (hv : v ∈ Finsupp.supported K K {s | IsPathState (succStep webSucc) webOk o y s}) :
    stateOp (foamLoc (u ^ 2 • x)) (d.map (FreeAlgebra.ι K)).prod v =
      u ^ (layersDeg FoamGen.degree d + (splitCost n z o - splitCost n y o)) •
        stateOp (foamLoc x) (d.map (FreeAlgebra.ι K)).prod v := by
  induction d generalizing y v with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    simp
  | cons l d ih =>
    obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
    have e := map_eq_of_forall_single
      (labelOp (foamLoc (u ^ 2 • x)) l.1.length l.2.2.length l.2.1)
      (u ^ (l.2.1.degree + (splitCost n l.2.1.cod l.2.1.reg - splitCost n l.2.1.dom l.2.1.reg)) •
        labelOp (foamLoc x) l.1.length l.2.2.length l.2.1)
      (fun s hs => labelOp_smul h1 hs) hv
    simp only [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, stateOp_ι, e,
      LinearMap.smul_apply, map_smul]
    rw [ih h4 (map_mem_of_forall_single _ (fun s hs => labelOp_mem_pathStates stepsAllowed_webSucc
      (keepsEnds_foamLoc x) h1 hs) hv), smul_smul, ← zpow_add₀ hu]
    congr 2
    simp only [layersDeg_cons, splitCost_append, ← h1, h2]
    ring

/-- **Homogeneous foams after scaling.** -/
theorem stateOp_scale {o : Option (List ℕ)} {y z : List WebStep} {d : ℤ} {m : FoamCell k}
    (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o y z)
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d)
    {v : List (List (Finset (Fin n))) →₀ K}
    (hv : v ∈ Finsupp.supported K K {s | IsPathState (succStep webSucc) webOk o y s}) :
    stateOp (foamLoc (u ^ 2 • x)) (FreeAlgebra.lift k (FreeAlgebra.ι K) m) v =
      u ^ (d + (splitCost n z o - splitCost n y o)) •
        stateOp (foamLoc x) (FreeAlgebra.lift k (FreeAlgebra.ι K) m) v := by
  have e : proj k FoamGen.degree d m = m := by rw [proj_of_mem hdeg, if_pos rfl]
  rw [← e]
  clear e hdeg
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨D, hD, rfl⟩ := hm
    rw [proj_of_mem (prod_mem_homogeneousPart D)]
    split_ifs with h
    · subst h
      rw [map_list_prod, List.map_map,
        show ⇑(FreeAlgebra.lift k (FreeAlgebra.ι K)) ∘ FreeAlgebra.ι k = FreeAlgebra.ι K from
          funext fun l => FreeAlgebra.lift_ι_apply _ _]
      exact stateOp_prod_smul hu hD hv
    · simp
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha =>
    rw [map_smul, map_smul, ← algebraMap_smul K c, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, ha, smul_comm]

end FoamCat.SymModel
