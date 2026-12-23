/-
A flow over the circle whose return map is changed by an isotopy.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.LiftIsotopy
import Canon.Lemmas.FurtherTheorems.FibredClass.NearTorus
import Canon.Lemmas.Topology.MappingTorus.Bundle

/-!
# Changing the return map of a flow over the circle

A compact space with a flow along which a map to the circle turns at unit speed is the mapping torus
of the return map of a fibre.  It is also the mapping torus of every map isotopic to the return map,
and the lifts of its lines to a covering end where the lifted isotopy ends.

## Main results

* `FurtherTheorems.FibredClass.isPresentation_of_flow`
* `FurtherTheorems.FibredClass.exists_isPresentation_of_isotopicThrough`
-/

open Set Function Topology MappingTorusB
open Homeomorph (IsotopicThrough)
open scoped Real unitInterval

namespace FurtherTheorems.FibredClass

variable {N S : Type*} [TopologicalSpace N] [T2Space N] [TopologicalSpace S] [CompactSpace S]
  {f : N → Circle} {Θ : ℝ → N → N} {ι : S → N}

/-- A flow that turns at unit speed over the circle presents the space as the mapping torus of its
return map. -/
theorem isPresentation_of_flow (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) (hι : IsEmbedding ι)
    (hιf : range ι = f ⁻¹' {1}) {ρ : S ≃ₜ S} (hρ : ∀ x, ι (ρ x) = Θ 1 (ι x)) :
    IsPresentation ρ.symm fun a : S × ℝ => Θ a.2 (ι a.1) := by
  have hc : Continuous fun a : S × ℝ => Θ a.2 (ι a.1) :=
    hΘ.comp (continuous_snd.prodMk (hι.continuous.comp continuous_fst))
  have hf1 : ∀ x, f (ι x) = 1 := fun x => (hιf ▸ mem_range_self x : ι x ∈ f ⁻¹' {1})
  have hinj : ∀ t, Injective (Θ t) := fun t x y h => by
    rw [← hΘ0 x, ← hΘ0 y, ← neg_add_cancel t, hΘadd, hΘadd, h]
  have hpow : ∀ (n : ℤ) x, Θ n (ι ((ρ.symm ^ n) x)) = ι x := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun x => by rw [Int.cast_zero, hΘ0, zpow_zero, Homeomorph.one_apply]
    | succ k ih =>
      intro x
      push_cast
      rw [zpow_add_one, Homeomorph.mul_apply, add_comm, hΘadd]
      exact (congrArg (Θ 1) (ih _)).trans (by rw [← hρ, ρ.apply_symm_apply])
    | pred k ih =>
      intro x
      refine hinj 1 ?_
      push_cast
      rw [zpow_sub_one, Homeomorph.mul_apply, ← hΘadd, add_sub_cancel, ← hρ]
      exact_mod_cast ih (ρ x)
  refine ⟨.of_comp (f := fun a : S × I => (a.1, (a.2 : ℝ))) (by fun_prop) hc ?_, ?_⟩
  · refine (Continuous.isClosedMap (hc.comp (by fun_prop))).isQuotientMap (hc.comp (by fun_prop))
      fun y => ?_
    have ht := circleTurn_mem 0 (f y)
    have hy : Θ (-circleTurn 0 (f y)) y ∈ range ι := by
      rw [hιf, mem_preimage, hΘf, mul_neg, Circle.exp_neg, exp_circleTurn, mul_inv_cancel]
      rfl
    obtain ⟨x, hx⟩ := hy
    refine ⟨(x, ⟨circleTurn 0 (f y), ht.1, by linarith [ht.2]⟩), ?_⟩
    show Θ (circleTurn 0 (f y)) (ι x) = y
    rw [hx, ← hΘadd, add_neg_cancel, hΘ0]
  · rintro ⟨x, s⟩ ⟨y, t⟩
    constructor
    · intro (h : Θ s (ι x) = Θ t (ι y))
      have h1 := congrArg f h
      rw [hΘf, hΘf, hf1, hf1, one_mul, one_mul, exp_two_pi_mul_eq_iff] at h1
      obtain ⟨n, rfl⟩ := h1
      rw [hΘadd] at h
      exact ⟨n, Prod.ext (hι.injective (hinj n ((hinj s h).symm.trans (hpow n x).symm))) rfl⟩
    · rintro ⟨n, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
      show Θ s (ι x) = Θ (s + n) (ι ((ρ.symm ^ n) x))
      rw [hΘadd, hpow]

/-- **Lines of a changed return map.**  An isotopy upstairs from the lifted return map to `P` makes
the space a mapping torus whose lines, lifted from a point over the fibre, pass through the orbit of
`P` at the integer times. -/
theorem exists_isPresentation_of_isotopicThrough [T2Space S] {Y E Γ : Type*} [TopologicalSpace Y]
    [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) (hι : IsEmbedding ι)
    (hιf : range ι = f ⁻¹' {1}) {p : Y → N} (hp : IsCoveringMap p) {Φ : Flow ℝ Y}
    (hΦ : ∀ t y, p (Φ t y) = Θ t (p y)) {q : E → S} (hq : IsQuotientCoveringMap q Γ) {i : E → Y}
    (hi : Continuous i) (hqi : ∀ e, ι (q e) = p (i e)) {P₀ P : E ≃ₜ E}
    (hP₀ : ∀ e, i (P₀ e) = Φ 1 (i e)) (hP : IsotopicThrough (equivariantHomeo Γ E) P₀ P) :
    ∃ (ψ : S ≃ₜ S) (r : S × ℝ → N), IsPresentation ψ r ∧ (∀ x, r (x, 0) = ι x) ∧
      ∀ (e : E) (c : C(ℝ, Y)), c 0 = i e → (∀ t, p (c t) = r (q e, t)) →
        ∀ n : ℕ, c n = i (P^[n] e) := by
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hP
  choose g hgΓ hg using hF
  have hFΓ : ∀ s (γ : Γ) e, F (s, γ • e) = γ • F (s, e) := fun s γ e => by
    rw [← hg, ← hg, hgΓ]
  -- the isotopy of the fibre
  have hqo : IsQuotientMap (Prod.map (id : I → I) q) :=
    (IsOpenQuotientMap.id.prodMap ⟨hq.surjective, hq.continuous,
      hq.isCoveringMap.isOpenMap⟩).isQuotientMap
  obtain ⟨G, hG⟩ : ∃ G : C(I × S, S), ∀ s e, G (s, q e) = q (F (s, e)) := by
    have h : ∀ a b, Prod.map (id : I → I) q a = Prod.map id q b → q (F a) = q (F b) := by
      rintro ⟨s, e⟩ ⟨t, e'⟩ h
      obtain ⟨rfl, he⟩ := Prod.mk_inj.1 h
      obtain ⟨γ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 he
      rw [id, hFΓ, hq.map_smul]
    let k : C(I × E, S) := ⟨_, hq.continuous.comp F.continuous⟩
    exact ⟨hqo.lift (f := ⟨_, hqo.continuous⟩) k h, fun s e =>
      DFunLike.congr_fun (hqo.lift_comp (f := ⟨_, hqo.continuous⟩) k h) (s, e)⟩
  have hGb : ∀ s, Bijective fun x => G (s, x) := fun s => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨e, rfl⟩ := hq.surjective x
      obtain ⟨e', rfl⟩ := hq.surjective y
      simp only [hG] at h
      obtain ⟨γ, h⟩ := hq.apply_eq_iff_mem_orbit.1 h
      obtain rfl : γ • e' = e := (g s).injective (by rw [hg, hg, hFΓ]; exact h)
      rw [hq.map_smul]
    · obtain ⟨e, rfl⟩ := hq.surjective y
      exact ⟨q ((g s).symm e), by simp only [hG]; rw [← hg, (g s).apply_symm_apply]⟩
  let ρ : S ≃ₜ S := (isHomeomorph_iff_continuous_bijective.2
    ⟨G.continuous.comp (Continuous.prodMk_right 0), hGb 0⟩).homeomorph
  let ψ : S ≃ₜ S := (isHomeomorph_iff_continuous_bijective.2
    ⟨G.continuous.comp (Continuous.prodMk_right 1), hGb 1⟩).homeomorph
  have hρG : ∀ x, ρ x = G (0, x) := fun _ => rfl
  have hψG : ∀ x, ψ x = G (1, x) := fun _ => rfl
  have hρ : ∀ x, ι (ρ x) = Θ 1 (ι x) := fun x => by
    obtain ⟨e, rfl⟩ := hq.surjective x
    rw [hρG, hG, hF0, hqi, hP₀, hΦ, hqi]
  -- the mapping torus
  obtain ⟨w, hw⟩ := exists_homeomorph_of_isotopies
    (isPresentation_of_flow hΘ hΘ0 hΘadd hΘf hι hιf hρ) (isPresentation_mk ψ.symm)
    (A := (ρ.symm : C(S, S)).comp G) (B := .snd) (fun s => ρ.symm.bijective.comp (hGb s))
    (fun _ => bijective_id) fun x y => by
      show ρ.symm (G (1, y)) = ρ.symm (ρ.symm (G (0, x))) ↔ y = ψ.symm x
      rw [ρ.symm.injective.eq_iff, ← hρG, ρ.symm_apply_apply, ← hψG, ψ.eq_symm_apply]
  have hr := (isPresentation_mk ψ.symm).homeomorph_comp w.symm
  have hrG : ∀ (t : I) x, (w.symm ∘ mk ψ.symm) (x, (t : ℝ)) = Θ (t - 1) (ι (G (t, x))) :=
    fun t x => by
      have h1 : Θ t (ι (ρ.symm (G (t, x)))) = Θ (t - 1) (ι (G (t, x))) := by
        rw [← ρ.apply_symm_apply (G (t, x)), hρ, ← hΘadd, sub_add_cancel, ρ.apply_symm_apply]
      rw [← h1, comp_apply, w.symm_apply_eq]
      exact (hw t x).symm
  refine ⟨ψ.symm, _, hr, fun x => ?_, fun e c hc0 hc n => ?_⟩
  · have h := hrG 0 x
    rw [Icc.coe_zero, ← hρG, hρ, ← hΘadd, zero_sub, neg_add_cancel, hΘ0] at h
    exact h
  · induction n generalizing e c with
    | zero => exact_mod_cast hc0
    | succ n ih =>
      have h1 : c 1 = i (P e) := by
        have h := congrFun (hp.eq_of_comp_eq (g₁ := fun t : I => c t)
          (g₂ := fun t : I => Φ (t - 1) (i (F (t, e)))) (by fun_prop)
          (Φ.continuous (by fun_prop) (hi.comp (by fun_prop))) (funext fun t => by
            rw [comp_apply, comp_apply, hc, hrG, hG, hqi, hΦ]) 0 (by
            rw [Icc.coe_zero, hc0, hF0, hP₀, ← Φ.map_add, zero_sub, neg_add_cancel,
              Φ.map_zero_apply])) 1
        rwa [Icc.coe_one, hF1, sub_self, Φ.map_zero_apply] at h
      have h2 := ih (P e) (c.comp ⟨fun t => t + 1, by fun_prop⟩) (by simpa using h1) fun t => by
        rw [← hF1, ← hG, ← hψG, ← hr.apply_apply_add_one, ψ.symm_apply_apply]
        exact hc (t + 1)
      push_cast
      exact h2

end FurtherTheorems.FibredClass
