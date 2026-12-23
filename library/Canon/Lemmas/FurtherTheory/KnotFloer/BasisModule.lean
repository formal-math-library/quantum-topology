/-
Modules over `F₂[U]` on a basis that `U` carries to itself or to zero, as homology modules.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology

/-!
# Homology modules with a basis that `U` lowers

The vector space on a set `I` over the field with two elements becomes a module over `F₂[U]` when
`U` carries each basis element to another one or to zero.  The homology of a graded complex over
`F₂[U]` is this module as soon as there are cycles, one for each element of `I`, that `U` lowers in
the same way up to boundaries and that represent a basis of the homology.

## Main definitions

* `FurtherTheory.SurgeryCone.lowering down`: the endomorphism carrying `i` to `down i` or to zero.

## Main results

* `FurtherTheory.SurgeryCone.exists_equiv_congr`: a bijection of bases gives an isomorphism.
* `FurtherTheory.SurgeryCone.exists_equiv_lowering`: the isomorphism, with its degrees.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
open scoped Polynomial

namespace FurtherTheory.SurgeryCone

/-- The endomorphism of the vector space on `I` over the field with two elements that carries the
basis element `i` to `down i`, or to zero where `down i` is nothing. -/
def lowering {I : Type*} (down : I → Option I) : Module.End (ZMod 2) (I →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun i => (down i).elim 0 fun j => single j 1

/-- The value of the lowering endomorphism on a basis element. -/
theorem lowering_single {I : Type*} (down : I → Option I) (i : I) :
    lowering down (single i 1) = (down i).elim 0 fun j => single j 1 := by
  simp [lowering]

/-- A bijection of bases that respects the lowering is an isomorphism of modules. -/
theorem exists_equiv_congr {I J : Type*} (e : I ≃ J) {down : I → Option I} {down' : J → Option J}
    (h : ∀ i, down' (e i) = (down i).map e) :
    ∃ Φ : Module.AEval' (lowering down) ≃ₗ[(ZMod 2)[X]] Module.AEval' (lowering down'),
      ∀ x (T : Set J), (Module.AEval'.of _).symm x ∈ supported (ZMod 2) (ZMod 2) (e ⁻¹' T) ↔
        (Module.AEval'.of _).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2) T := by
  have hU : ∀ v, mapDomain e (lowering down v) = lowering down' (mapDomain e v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, mapDomain_add, hu, hw]
    | single i c =>
      rw [← smul_single_one i c, map_smul, mapDomain_smul, mapDomain_smul, mapDomain_single,
        map_smul, lowering_single, lowering_single, h]
      cases down i <;> simp
  refine ⟨LinearEquiv.ofAEval _ ((Finsupp.domLCongr e).trans (Module.AEval'.of (lowering down')))
    fun v => ?_, fun x T => ?_⟩
  · show Module.AEval'.of (lowering down') (equivMapDomain e (lowering down v)) = _
    rw [equivMapDomain_eq_mapDomain, hU, ← equivMapDomain_eq_mapDomain]
    exact (Module.AEval.X_smul_of _ _).symm
  · show _ ↔ equivMapDomain e ((Module.AEval'.of (lowering down)).symm x) ∈ _
    rw [mem_supported', mem_supported']
    refine ⟨fun hx j hj => ?_, fun hx i hi => ?_⟩
    · rw [equivMapDomain_apply]
      exact hx _ fun h => hj (by simpa using h)
    · simpa using hx (e i) hi
/-- The homology of a complex without differential is the module itself. -/
theorem exists_equiv_of_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (U : Module.End (ZMod 2) M) :
    ∃ E : polynomialHomology U (0 : Module.End (ZMod 2) M) ≃ₗ[(ZMod 2)[X]] Module.AEval' U,
      ∀ v, E (cycleClass (Commute.zero_right U) v rfl) = Module.AEval'.of U v := by
  have h := Commute.zero_right U
  let F : polynomialHomology U (0 : Module.End (ZMod 2) M) →ₗ[(ZMod 2)[X]] Module.AEval' U :=
    Submodule.liftQ _ (stableCycles U 0).subtype fun v hv => by
      obtain ⟨u, hu⟩ := (Module.AEval'.of U).surjective (v : Module.AEval' U)
      have hb : Module.AEval'.of U u ∈ Submodule.span (ZMod 2)[X]
          (Module.AEval'.of U '' (LinearMap.range (0 : Module.End (ZMod 2) M) : Set M)) := hu ▸ hv
      obtain ⟨w, hw⟩ := (mem_span_range h).1 hb
      rw [LinearMap.mem_ker, Submodule.subtype_apply, ← hu, ← hw, LinearMap.zero_apply, map_zero]
  have hF : ∀ v, F (cycleClass h v rfl) = Module.AEval'.of U v := fun v => rfl
  refine ⟨LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun a ha => ?_, fun a => ?_⟩,
    hF⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    have h0 : Module.AEval'.of U v = 0 := ha
    rw [LinearEquiv.map_eq_zero_iff] at h0
    exact (cycleClass_eq_zero h).2 (h0 ▸ zero_mem _)
  · obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    exact ⟨cycleClass h v rfl, rfl⟩

variable {B I : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- **A homology module with a basis that `U` lowers.**  If the cycles `z i` of degree `deg i`
represent a basis of the homology of a graded complex over `F₂[U]` in every degree, and `U` carries
`z i` to `z (down i)`, or to zero, up to a boundary, then the homology is the module on `I` over
`F₂[U]` in which `U` acts in this way, with `i` in degree `deg i`. -/
theorem exists_equiv_lowering (h : Commute U δ) (hδ : IsHomogeneous gr gr (-1) δ)
    (down : I → Option I) (deg : I → ℤ) (z : I → B →₀ ZMod 2) (hz : ∀ i, δ (z i) = 0)
    (hdeg : ∀ i, z i ∈ supported (ZMod 2) (ZMod 2) {b | gr b = deg i})
    (hU : ∀ i, U (z i) - (down i).elim 0 z ∈ LinearMap.range δ)
    (hind : ∀ k, ∀ a ∈ supported (ZMod 2) (ZMod 2) {i | deg i = k},
      linearCombination (ZMod 2) z a ∈ LinearMap.range δ → a = 0)
    (hspan : ∀ k, ∀ v ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k}, δ v = 0 →
      ∃ a ∈ supported (ZMod 2) (ZMod 2) {i | deg i = k},
        v - linearCombination (ZMod 2) z a ∈ LinearMap.range δ) :
    ∃ Φ : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]] Module.AEval' (lowering down),
      (∀ i, Φ (cycleClass h (z i) (hz i)) = Module.AEval'.of _ (single i 1)) ∧
      ∀ k c, c ∈ homologyPiece U δ gr k ↔
        (Module.AEval'.of (lowering down)).symm (Φ c) ∈
          supported (ZMod 2) (ZMod 2) {i | deg i = k} := by
  classical
  set f : (I →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) := linearCombination (ZMod 2) z with hf
  have hfz : ∀ i, f (single i 1) = z i := fun i => by simp [f]
  have hcyc : ∀ a, δ (f a) = 0 := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single i c => rw [← smul_single_one i c, map_smul, map_smul, hfz, hz, smul_zero]
  have hhom : IsHomogeneous deg gr 0 f := fun i b hb => by
    rw [hfz] at hb
    rw [add_zero]
    exact hdeg i hb
  have hfU : ∀ a, f (lowering down a) - U (f a) ∈ LinearMap.range δ := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have := add_mem ha hb
      simp only [map_add] at this ⊢
      convert this using 1
      abel
    | single i c =>
      rw [← smul_single_one i c]
      simp only [map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rw [lowering_single, hfz, ← neg_mem_iff, neg_sub]
      convert hU i using 2
      cases down i with
      | none => simp
      | some j => exact hfz j
  obtain ⟨Ψ, hΨ⟩ := FloerAnalysis.PolynomialHomology.exists_map (Commute.zero_right (lowering down))
    h f (fun a _ => hcyc a) (fun a => by simp) fun a _ => hfU a
  obtain ⟨E, hE⟩ := exists_equiv_of_zero (lowering down)
  have hpart : ∀ a, f a ∈ LinearMap.range δ → a = 0 := fun a ⟨w, hw⟩ => by
    rw [← sum_filter_degree (gr := deg) a]
    refine Finset.sum_eq_zero fun k _ => hind k _ (filter_mem_degree a k)
      ⟨w.filter (gr · = k + 1), ?_⟩
    rw [← filter_apply hδ, hw, add_neg_cancel_right]
    have := filter_apply hhom k a
    rwa [add_zero] at this
  have hfull : ∀ v, δ v = 0 → ∃ a, v - f a ∈ LinearMap.range δ := fun v hv => by
    choose a ha hav using fun k => hspan k _ (filter_mem_degree (gr := gr) v k)
      (by rw [← filter_apply hδ, hv, Finsupp.filter_zero])
    refine ⟨∑ k ∈ v.support.image gr, a k, ?_⟩
    have e := sum_filter_degree (gr := gr) v
    have := sum_mem (t := v.support.image gr) fun k _ => hav k
    rwa [Finset.sum_sub_distrib, e, ← map_sum] at this
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun c hc => by
    obtain ⟨a, ha, rfl⟩ := exists_cycleClass_eq (Commute.zero_right (lowering down)) c
    rw [hΨ] at hc
    obtain rfl := hpart a ((cycleClass_eq_zero h).1 hc)
    exact (cycleClass_eq_zero _).2 (zero_mem _)
  have hsurj : Function.Surjective Ψ := fun c => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    obtain ⟨a, ha⟩ := hfull v hv
    refine ⟨cycleClass (Commute.zero_right (lowering down)) a rfl, (hΨ a rfl).trans
      (cycleClass_eq h ?_)⟩
    rw [← neg_mem_iff, neg_sub]
    exact ha
  set Ψ' := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  have key : ∀ a, (Ψ'.symm.trans E) (cycleClass h (f a) (hcyc a)) = Module.AEval'.of _ a :=
    fun a => by
    rw [LinearEquiv.trans_apply, ← hE a]
    congr 1
    exact Ψ'.injective ((Ψ'.apply_symm_apply _).trans (hΨ a rfl).symm)
  refine ⟨Ψ'.symm.trans E, fun i => ?_, fun k c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · rw [← key (single i 1)]
    congr 1
    exact cycleClass_eq h (by rw [hfz, sub_self]; exact zero_mem _)
  · obtain ⟨v, hv, hvk, rfl⟩ := exists_of_mem_piece h hc
    obtain ⟨a, hak, hav⟩ := hspan k v hvk hv
    rw [show cycleClass h v hv = cycleClass h (f a) (hcyc a) from cycleClass_eq h hav, key,
      LinearEquiv.symm_apply_apply]
    exact hak
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    obtain ⟨a, hav⟩ := hfull v hv
    rw [show cycleClass h v hv = cycleClass h (f a) (hcyc a) from cycleClass_eq h hav] at hc ⊢
    rw [key, LinearEquiv.symm_apply_apply] at hc
    refine cycleClass_mem_piece h ?_
    have := apply_mem_supported hhom hc
    rwa [add_zero] at this

end FurtherTheory.SurgeryCone
