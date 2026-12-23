/-
Mirrors cross each other normally.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Transverse
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Principal

/-!
# Mirrors cross each other normally

On a smooth variety with the action of a torus let some elements of order two act as reflections.
Near a point the mirrors are given by some of the coordinates, which have independent differentials.

## Main results

* `FurtherNotions.WeightFiltration.Stage.HasMirrors.exists_isTransverseAt`
-/

open Topology

namespace FurtherNotions.WeightFiltration

section Reflection

variable {A ι : Type*} [CommRing A] [Algebra ℂ A] {σ : A →ₐ[ℂ] A} {φ : A →ₐ[ℂ] ℂ} {z : ι → A}

/-- If an involution changes at most the signs of generators, then the differences of functions and
their images are combinations of the generators with a changed sign. -/
theorem sub_apply_mem_span (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (hσ : ∀ i, σ (z i) = z i ∨ σ (z i) = -z i) (a : A) :
    a - σ a ∈ Ideal.span (z '' {i | σ (z i) = -z i}) := by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range z) := hz ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rcases hσ i with h | h
    · simp [h]
    · rw [h, sub_neg_eq_add]
      exact add_mem (Ideal.subset_span ⟨i, h, rfl⟩) (Ideal.subset_span ⟨i, h, rfl⟩)
  | algebraMap c => simp
  | add a b _ _ ha hb =>
    rw [map_add, add_sub_add_comm]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul, show a * b - σ a * σ b = a * (b - σ b) + σ b * (a - σ a) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ ha)

/-- The points at which the generators with a changed sign vanish are fixed. -/
theorem forall_apply_iff (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (hσ : ∀ i, σ (z i) = z i ∨ σ (z i) = -z i) :
    (∀ a, φ (σ a) = φ a) ↔ ∀ i, σ (z i) = -z i → φ (z i) = 0 := by
  refine ⟨fun h i hi => ?_, fun h a => ?_⟩
  · rw [← self_eq_neg, ← map_neg, ← hi, h]
  · have h1 : Ideal.span (z '' {i | σ (z i) = -z i}) ≤ RingHom.ker φ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      exact h i hi
    have h2 := h1 (sub_apply_mem_span hz hσ a)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
    exact h2.symm

/-- At a fixed point at which an involution is a reflection, one of the generators with a changed
sign has a differential that is not zero. -/
theorem IsReflectionAt.exists_apply_ne_zero (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (hσ : ∀ i, σ (z i) = z i ∨ σ (z i) = -z i) (hφ : ∀ a, φ (σ a) = φ a)
    (h : IsReflectionAt σ φ) :
    ∃ i, σ (z i) = -z i ∧ ∃ D : Derivation ℂ A A, φ (D (z i)) ≠ 0 := by
  obtain ⟨a, ha, ⟨D, hD⟩, -⟩ := h
  by_contra! hcon
  have h1 : ∀ b ∈ Ideal.span (z '' {i | σ (z i) = -z i}), φ b = 0 ∧ φ (D b) = 0 := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, hi, rfl⟩ := hb
      exact ⟨(forall_apply_iff hz hσ).1 hφ i hi, hcon i hi D⟩
    | zero => simp
    | add b c _ _ hb hc => simp [hb, hc]
    | smul r b _ hb =>
      exact ⟨by simp [hb], by rw [smul_eq_mul, eval_derivation_mul D r hb.1, hb.2, mul_zero]⟩
  have h2 := (h1 _ (sub_apply_mem_span hz hσ a)).2
  rw [ha, sub_neg_eq_add, map_add, map_add, ← two_mul] at h2
  exact hD ((mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Near a fixed point at which an involution is a reflection, the mirror is given by each generator
with a changed sign and a differential that is not zero. -/
theorem IsReflectionAt.exists_mirror [Finite ι] (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (hσ : ∀ i, σ (z i) = z i ∨ σ (z i) = -z i) (hφ : ∀ a, φ (σ a) = φ a)
    (h : IsReflectionAt σ φ) {i : ι} (hi : σ (z i) = -z i) {D : Derivation ℂ A A}
    (hD : φ (D (z i)) ≠ 0) :
    ∃ u, φ u ≠ 0 ∧ ∀ ψ : A →ₐ[ℂ] ℂ, ψ u ≠ 0 → ((∀ a, ψ (σ a) = ψ a) ↔ ψ (z i) = 0) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, ha, -, hspan⟩ := h
  have hφa : φ a = 0 := by rw [← self_eq_neg, ← map_neg, ← ha, hφ]
  choose! w hw hwa using fun j (hj : σ (z j) = -z j) => hspan (z j) hj
  choose! c hc using fun j (hj : σ (z j) = -z j) => Ideal.mem_span_singleton'.1 (hwa j hj)
  have hci : φ (c i) ≠ 0 := fun h0 => by
    have h1 := eval_derivation_mul D (w i) ((forall_apply_iff hz hσ).1 hφ i hi)
    rw [← hc i hi, eval_derivation_mul D (c i) hφa, h0, zero_mul] at h1
    exact mul_ne_zero (hw i hi) hD h1.symm
  refine ⟨c i * ∏ j with σ (z j) = -z j, w j, ?_, fun ψ hψ => ?_⟩
  · rw [map_mul, map_prod]
    exact mul_ne_zero hci (Finset.prod_ne_zero_iff.2 fun j hj => hw j (Finset.mem_filter.1 hj).2)
  · rw [map_mul, map_prod] at hψ
    obtain ⟨hψc, hψw⟩ := mul_ne_zero_iff.1 hψ
    rw [forall_apply_iff hz hσ]
    refine ⟨fun H => H i hi, fun H j hj => ?_⟩
    have h1 := congr_arg ψ (hc i hi)
    rw [map_mul, map_mul, H, mul_zero] at h1
    have h2 := congr_arg ψ (hc j hj)
    rw [map_mul, map_mul, (mul_eq_zero.1 h1).resolve_left hψc, mul_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left
      (Finset.prod_ne_zero_iff.1 hψw j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))

/-- A function that is not zero at a point is not zero near it. -/
theorem eventually_apply_ne_zero [Fintype ι] (hz : Algebra.adjoin ℂ (Set.range z) = ⊤) {u : A}
    (hu : φ u ≠ 0) :
    ∀ᶠ x in 𝓝 fun i => φ (z i), ∀ ψ : A →ₐ[ℂ] ℂ, (fun i => ψ (z i)) = x → ψ u ≠ 0 := by
  have hu' : u ∈ Algebra.adjoin ℂ (Set.range z) := hz ▸ Algebra.mem_top
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hu'
  obtain ⟨P, rfl⟩ := hu'
  have heval : ∀ ψ : A →ₐ[ℂ] ℂ,
      ψ (MvPolynomial.aeval z P) = MvPolynomial.eval (fun i => ψ (z i)) P := fun ψ => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.coe_aeval_eq_eval]
    rfl
  rw [heval] at hu
  filter_upwards [(AnalyticOnNhd.eval_mvPolynomial P).continuous.continuousAt.eventually_ne hu]
    with x hx ψ hψ
  rwa [heval, hψ]

end Reflection

namespace Stage

variable {κ : Type} {d : ℕ} {X : Stage κ d} {Z : Set (κ → ℂ)} {R : Set (Fin X.rank → ℂˣ)}

/-- Elements of order two of the torus change at most the signs of the coordinates. -/
theorem act_coord_eq_or_eq_neg {ρ : Fin X.rank → ℂˣ} (hρ : ρ * ρ = 1) (i : X.ι) :
    X.act ρ (X.coord i) = X.coord i ∨ X.act ρ (X.coord i) = -X.coord i := by
  rw [X.act_coord]
  have h : (∏ j, ρ j ^ X.weight i j) * ∏ j, ρ j ^ X.weight i j = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← mul_zpow, ← Pi.mul_apply, hρ, Pi.one_apply, one_zpow]
  rcases mul_self_eq_one_iff.1 (by rw [← Units.val_mul, h, Units.val_one] :
    ((∏ j, ρ j ^ X.weight i j : ℂˣ) : ℂ) * ((∏ j, ρ j ^ X.weight i j : ℂˣ) : ℂ) = 1) with h | h
  · exact .inl (by rw [h, one_smul])
  · exact .inr (by rw [h, neg_smul, one_smul])

/-- **Mirrors cross each other normally.**  If the preimage of `Z` consists of mirrors, then near
each point it is given by coordinates with independent differentials. -/
theorem HasMirrors.exists_isTransverseAt (h : X.HasMirrors Z R) (hX : X.zeros = ∅) :
    ∀ y ∈ X.toTorusVariety.carrier, ∃ I : Set X.toTorusVariety.ι,
      IsTransverseAt X.toTorusVariety.carrier (fun (i : I) x => x i) y ∧
      ∀ᶠ x in 𝓝 y, x ∈ X.toTorusVariety.carrier →
        ((fun k => x (X.toTorusVariety.base k)) ∈ Z ↔ ∃ i ∈ I, x i = 0) := by
  rintro _ ⟨⟨φ, rfl⟩, hφ⟩
  have hsign : ∀ ρ ∈ R, ∀ i, X.act ρ (X.coord i) = X.coord i ∨ X.act ρ (X.coord i) = -X.coord i :=
    fun ρ hρ => act_coord_eq_or_eq_neg (h.mul_self ρ hρ)
  -- the coordinates that give a mirror through the point
  let U : Set X.ι := {i | ∃ ρ ∈ R, (∀ a, φ (X.act ρ a) = φ a) ∧ X.act ρ (X.coord i) = -X.coord i ∧
    ∃ D : Derivation ℂ X.ring X.ring, φ (D (X.coord i)) ≠ 0}
  obtain ⟨I, hIU, -, hspan, hI⟩ := exists_linearIndepOn_extension (K := ℂ)
    (v := fun i (D : Derivation ℂ X.ring X.ring) => φ (D (X.coord i))) (linearIndepOn_empty ℂ _)
    (Set.empty_subset U)
  -- each mirror through the point is given by one of them
  have hmirror : ∀ ρ ∈ R, (∀ a, φ (X.act ρ a) = φ a) →
      ∃ i ∈ I, X.act ρ (X.coord i) = -X.coord i := by
    intro ρ hρ hφρ
    by_contra! hcon
    obtain ⟨j, hj, D, hD⟩ := (h.isReflectionAt ρ hρ φ hφ hφρ).exists_apply_ne_zero X.adjoin_coord
      (hsign ρ hρ) hφρ
    have hσ := X.act_act (h.mul_self ρ hρ)
    let s : (Derivation ℂ X.ring X.ring → ℂ) →ₗ[ℂ] Derivation ℂ X.ring X.ring → ℂ :=
      LinearMap.funLeft ℂ ℂ (conjDerivation hσ)
    have h1 : (fun D : Derivation ℂ X.ring X.ring => φ (D (X.coord j))) ∈
        LinearMap.eqLocus s LinearMap.id := by
      refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.eqLocus s LinearMap.id)
        (hspan ⟨j, ⟨ρ, hρ, hφρ, hj, D, hD⟩, rfl⟩)
      rintro _ ⟨i, hi, rfl⟩
      ext D
      simp [s, LinearMap.funLeft, conjDerivation_apply, hφρ,
        (hsign ρ hρ i).resolve_right (hcon i hi)]
    have h2 := congr_fun h1 D
    simp only [s, LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      conjDerivation_apply, hφρ, hj, map_neg, LinearMap.id_apply] at h2
    exact hD (self_eq_neg.1 h2.symm)
  refine ⟨I, ?_, ?_⟩
  · obtain ⟨n, -, x, hx⟩ := X.exists_isChart φ hφ
    obtain ⟨r, g, hg, hgz, hgI⟩ := hx.exists_equations X.adjoin_coord
    refine ⟨r, g, hg, ?_, fun a b => ?_⟩
    · filter_upwards [hgz, X.isOpen_stable.mem_nhds hφ] with x hx hxs
      exact (and_iff_left hxs).trans hx
    · obtain ⟨w, hw, hw'⟩ := hgI I hI a b
      exact ⟨w, hw, fun i _ =>
        (DFunLike.congr_fun (hasFDerivAt_apply (𝕜 := ℂ) i.1 _).fderiv w).trans (hw' i)⟩
  · have hne : ∀ ρ ∈ R, ¬ (∀ a, φ (X.act ρ a) = φ a) → ∀ᶠ x in 𝓝 fun i => φ (X.coord i),
        ∀ ψ : X.ring →ₐ[ℂ] ℂ, (fun i => ψ (X.coord i)) = x → ¬ ∀ a, ψ (X.act ρ a) = ψ a := by
      intro ρ hρ hφρ
      rw [forall_apply_iff X.adjoin_coord (hsign ρ hρ)] at hφρ
      push Not at hφρ
      obtain ⟨i, hi, hφi⟩ := hφρ
      filter_upwards [eventually_apply_ne_zero X.adjoin_coord hφi] with x hx ψ hψ hψρ
      exact hx ψ hψ ((forall_apply_iff X.adjoin_coord (hsign ρ hρ)).1 hψρ i hi)
    have hiff : ∀ ρ ∈ R, (∀ a, φ (X.act ρ a) = φ a) → ∀ i ∈ I, X.act ρ (X.coord i) = -X.coord i →
        ∀ᶠ x in 𝓝 fun i => φ (X.coord i), ∀ ψ : X.ring →ₐ[ℂ] ℂ, (fun i => ψ (X.coord i)) = x →
          ((∀ a, ψ (X.act ρ a) = ψ a) ↔ ψ (X.coord i) = 0) := by
      intro ρ hρ hφρ i hi hi'
      obtain ⟨-, -, -, -, D, hD⟩ := hIU hi
      obtain ⟨u, hu, hu'⟩ := (h.isReflectionAt ρ hρ φ hφ hφρ).exists_mirror X.adjoin_coord
        (hsign ρ hρ) hφρ hi' hD
      filter_upwards [eventually_apply_ne_zero X.adjoin_coord hu] with x hx ψ hψ
      exact hu' ψ (hx ψ hψ)
    have hev : ∀ᶠ x in 𝓝 fun i => φ (X.coord i), ∀ ρ ∈ R,
        ((¬ ∀ a, φ (X.act ρ a) = φ a) → ∀ ψ : X.ring →ₐ[ℂ] ℂ, (fun i => ψ (X.coord i)) = x →
          ¬ ∀ a, ψ (X.act ρ a) = ψ a) ∧
        ((∀ a, φ (X.act ρ a) = φ a) → ∀ i ∈ I, X.act ρ (X.coord i) = -X.coord i →
          ∀ ψ : X.ring →ₐ[ℂ] ℂ, (fun i => ψ (X.coord i)) = x →
            ((∀ a, ψ (X.act ρ a) = ψ a) ↔ ψ (X.coord i) = 0)) := by
      refine (Filter.eventually_all_finite h.finite).2 fun ρ hρ => Filter.Eventually.and ?_ ?_
      · exact Filter.eventually_imp_distrib_left.2 (hne ρ hρ)
      · refine Filter.eventually_imp_distrib_left.2 fun hφρ =>
          (Filter.eventually_all_finite I.toFinite).2 fun i hi =>
            Filter.eventually_imp_distrib_left.2 (hiff ρ hρ hφρ i hi)
    filter_upwards [hev] with x hx hxX
    obtain ⟨⟨ψ, rfl⟩, hψ⟩ := hxX
    refine (h.mem_iff ψ hψ).trans ?_
    rw [hX, or_iff_right (Set.notMem_empty ψ)]
    constructor
    · rintro ⟨ρ, hρ, hψρ⟩
      have hφρ : ∀ a, φ (X.act ρ a) = φ a := by
        by_contra hcon
        exact (hx ρ hρ).1 hcon ψ rfl hψρ
      obtain ⟨i, hi, hi'⟩ := hmirror ρ hρ hφρ
      exact ⟨i, hi, ((hx ρ hρ).2 hφρ i hi hi' ψ rfl).1 hψρ⟩
    · rintro ⟨i, hi, hψi⟩
      obtain ⟨ρ, hρ, hφρ, hi', -⟩ := hIU hi
      exact ⟨ρ, hρ, ((hx ρ hρ).2 hφρ i hi hi' ψ rfl).2 hψi⟩

end Stage

end FurtherNotions.WeightFiltration
