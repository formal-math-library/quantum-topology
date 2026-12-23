import Canon.Lemmas.Cuntz.IzumiSystem
import Canon.Lemmas.Links2.Proofs.Cuntz.Injective
import Canon.Lemmas.Links2.Proofs.Cuntz.IzumiFormulas
import Canon.Lemmas.Links2.Proofs.Cuntz.IzumiIntertwiners

/-!
# Izumi systems for the group of order three

The proofs construct the Haagerup subfactor from Izumi's data for the group of order three: a Cuntz
family that generates a star-algebra `A`, an endomorphism `ρ`, an action `α` and a functional `ω`,
with the identities that the construction uses. These data are an official Izumi system. The
official systems that occur are those whose isometries generate `A` and for which the direct sum of
the identity and of `ρ` is a Q-system, so that there is a subfactor.

## Main definition

* `Published2.Links.IzumiSystem.official`: the data of the proofs as an official Izumi system.

## Main results

* `Published2.Links.IzumiSystem.official_injective`, `Published2.Links.IzumiSystem.range_official`
-/

noncomputable section

namespace Published2.Links.IzumiSystem

open Cuntz
open scoped ComplexOrder

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (S : IzumiSystem (ZMod 3) A)
  (hS : Submodule.span ℂ (Set.range (wordUnit (family S))) = ⊤)

open _root_.Haagerup (letterWeight)

variable [StarModule ℂ A]

include hS in
/-- The image of `t 0` has degree one. -/
theorem rho_t_mem_graded : S.rho (S.t 0) ∈ graded (family S) letterWeight 1 := by
  have hv := isCuntzFamily S
  have h1 : S.rho (S.t 0) = ∑ i, ∑ j, family S i *
      (star (family S i) * (S.rho (S.t 0) * family S j)) * star (family S j) := by
    calc _ = (∑ i, family S i * star (family S i)) * S.rho (S.t 0) *
          ∑ i, family S i * star (family S i) := by rw [hv.sum_mul_star, one_mul, mul_one]
      _ = _ := by
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, mul_assoc]
  have h2 (i j) : star (family S i) * (S.rho (S.t 0) * family S j) ∈
      graded (family S) letterWeight (1 - letterWeight i + letterWeight j) := by
    rcases i with _ | h <;> rcases j with _ | k
    · exact (star_s_mul_rho_t_mul_s S hS) ▸ zero_mem _
    · obtain ⟨c, hc⟩ := star_s_mul_rho_t_mul_t S hS k
      exact hc ▸ Submodule.smul_mem _ _ one_mem_graded
    · obtain ⟨c, hc, -⟩ := star_t_mul_rho_t_mul_s S hS h
      exact hc ▸ Submodule.smul_mem _ _ (apply_mem_graded none)
    · obtain ⟨c, m, hc⟩ := star_t_mul_rho_t_mul_t S hS h k
      exact hc ▸ Submodule.smul_mem _ _ (apply_mem_graded (some m))
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h3 := hv.mul_mem_graded (hv.mul_mem_graded (apply_mem_graded i) (h2 i j))
    (star_mem_graded (apply_mem_graded j))
  rwa [show (letterWeight i + (1 - letterWeight i + letterWeight j) + -letterWeight j : ℤ) = 1 by
    ring] at h3

/-- The direct sum of the identity and of `ρ` is a Q-system: the multiplication that is given by the
isometries `s` and `t 0` is associative. -/
def HasQSystem : Prop :=
  (√(Izumi.dim (ZMod 3)) : ℂ) • S.rho S.s +
      (Izumi.dim (ZMod 3) - 1 : ℂ) • (S.rho (S.t 0) * S.t 0) =
    (√(Izumi.dim (ZMod 3)) : ℂ) • S.s + (Izumi.dim (ZMod 3) - 1 : ℂ) • (S.t 0 * S.t 0)

omit [StarModule ℂ A] in
/-- The scalar part of the image of `t 0`, if there is a Q-system. -/
theorem star_s_mul_rho_t_mul_t_zero (hq : HasQSystem S) :
    star S.s * (S.rho (S.t 0) * S.t 0) = (√(Izumi.dim (ZMod 3)) : ℂ)⁻¹ • 1 := by
  have h1 := congrArg (star S.s * ·) hq
  simp only [mul_add, mul_smul_comm, star_s_mul_rho_s, star_s_mul_s, ← mul_assoc (star S.s) (S.t 0),
    star_s_mul_t, zero_mul, smul_zero, add_zero] at h1
  have h2 : (Izumi.dim (ZMod 3) - 1 : ℂ) ≠ 0 := Published2.Haagerup.dim_sub_one_ne_zero
  have h3 := Izumi.coe_sqrt_dim_ne_zero (ZMod 3)
  have h4 := Izumi.coe_sqrt_dim_mul_self (ZMod 3)
  refine smul_right_injective A h2 ?_
  dsimp only
  rw [eq_sub_iff_add_eq'.2 h1, smul_smul, smul_smul, ← sub_smul]
  congr 1
  rw [← h4]
  field_simp

include hS in
/-- The image of `t 0` on the range of `s`, if there is a Q-system. -/
theorem rho_t_mul_s [Nontrivial A] (hq : HasQSystem S) : S.rho (S.t 0) * S.s = S.t 0 * S.s := by
  choose c hc hk using star_t_mul_rho_t_mul_s S hS
  have h1 : S.rho (S.t 0) * S.s = c 0 • (S.t 0 * S.s) := by
    rw [eq_sum S (S.rho (S.t 0) * S.s), star_s_mul_rho_t_mul_s S hS, mul_zero, zero_add,
      Finset.sum_eq_single 0, hc, mul_smul_comm]
    · intro h _ hh
      rw [hc, hk h hh, zero_smul, mul_zero]
    · simp
  have h2 : (√(Izumi.dim (ZMod 3)) : ℂ)⁻¹ • (star S.s * (S.rho (S.t 0) * S.t 0)) =
      star (S.rho (S.t 0) * S.s) * S.t 0 * S.rho S.s := by
    have h3 := congrArg S.rho (star_t_mul_rho_s S 0)
    rw [map_mul, map_star, map_smul] at h3
    have h4 := rho_rho_mul_t S 0 S.s
    rw [S.alpha_zero] at h4
    rw [← mul_smul_comm, ← smul_mul_assoc, ← h3, mul_assoc, h4, star_mul]
    simp only [mul_assoc]
  rw [star_s_mul_rho_t_mul_t_zero S hq, h1, star_smul, star_mul, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (star S.s), star_t_mul_t, if_pos rfl, mul_one, star_s_mul_rho_s, smul_smul, smul_smul,
    Izumi.sqrt_dim_inv_mul_self, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
  have h5 := (right_eq_mul₀ (inv_ne_zero (Izumi.coe_dim_ne_zero (ZMod 3)))).1
    (h2.resolve_right one_ne_zero)
  rw [h1, ← star_eq_iff_star_eq.1 h5, star_one, one_smul]

/-! ### The two notions -/

/-- An Izumi system of the proofs as an official one, for the group of order three. -/
def official (T : Haagerup.IzumiSystem A) : IzumiSystem (ZMod 3) A where
  s := T.s
  t := T.t
  isCuntzFamily := by
    convert CuntzAlgebra.isCuntzFamily_iff.1 T.cuntz with i
    cases i <;> rfl
  rho := T.ρ
  alpha := T.α
  alpha_zero := T.α_zero
  alpha_add := T.α_add
  alpha_s := T.α_s
  alpha_t g h := (T.α_t g h).trans (congrArg T.t (by revert g h; decide))
  alpha_rho := T.α_ρ
  rho_rho x := by
    have h := congrArg (T.ρ (T.ρ x) * ·) T.cuntz.sum_mul_star
    simp only [Fintype.sum_option, mul_add, Finset.mul_sum, ← mul_assoc, T.ρ_ρ_mul_s,
      T.ρ_ρ_mul_t, mul_one] at h
    exact h.symm
  rho_s := by
    have h1 (g : ZMod 3) : star (T.t g) * T.ρ T.s = (√Haagerup.d : ℂ)⁻¹ • T.t g := by
      have h := congrArg (T.α (-g)) T.star_t_mul_ρ_s
      rwa [map_mul, map_star, map_smul, T.α_t, T.α_ρ, T.α_s, zero_sub, neg_neg] at h
    have h := congrArg (· * T.ρ T.s) T.cuntz.sum_mul_star
    simp only [Fintype.sum_option, add_mul, Finset.sum_mul, mul_assoc, T.star_s_mul_ρ_s,
      h1, one_mul, mul_smul_comm, mul_one] at h
    rw [← h, Finset.smul_sum, ← IzumiFormulas.d_eq]

omit [StarModule ℂ A] in
/-- The image of `t g` is a translate of that of `t 0`. -/
theorem rho_t (g : ZMod 3) : S.rho (S.t g) = S.alpha g (S.rho (S.t 0)) := by
  have h : ∀ g : ZMod 3, 0 + (-g + -g) = g := by decide
  rw [S.alpha_rho, S.alpha_t, h]

omit [StarModule ℂ A] in
/-- The isometry `s` has degree two. -/
theorem s_mem_graded : S.s ∈ graded (family S) letterWeight 2 :=
  apply_mem_graded (v := family S) (w := letterWeight) none

omit [StarModule ℂ A] in
/-- The isometries `t g` have degree one. -/
theorem t_mem_graded (g : ZMod 3) : S.t g ∈ graded (family S) letterWeight 1 :=
  apply_mem_graded (v := family S) (w := letterWeight) (some g)

omit [StarModule ℂ A] in
/-- The automorphisms of an official system keep degrees. -/
theorem alpha_mem_graded (g : ZMod 3) (i : Option (ZMod 3)) :
    S.alpha g (family S i) ∈ graded (family S) letterWeight (letterWeight i) := by
  rcases i with _ | h
  · exact (S.alpha_s g).symm ▸ s_mem_graded S
  · exact (S.alpha_t g h).symm ▸ t_mem_graded S _

include hS in
/-- The endomorphism of an official system keeps degrees. -/
theorem rho_mem_graded (i : Option (ZMod 3)) :
    S.rho (family S i) ∈ graded (family S) letterWeight (letterWeight i) := by
  rcases i with _ | g
  · change S.rho S.s ∈ graded (family S) letterWeight 2
    rw [S.rho_s]
    have h (g : ZMod 3) := (isCuntzFamily S).mul_mem_graded (t_mem_graded S g) (t_mem_graded S g)
    rw [one_add_one_eq_two] at h
    exact add_mem (Submodule.smul_mem _ _ (s_mem_graded S))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => h g))
  · change S.rho (S.t g) ∈ graded (family S) letterWeight 1
    rw [rho_t]
    exact (isCuntzFamily S).map_mem_graded _ (alpha_mem_graded S g) (rho_t_mem_graded S hS)

include hS in
/-- An official system whose isometries generate the algebra and that has a Q-system is one of the
proofs. -/
theorem exists_official_eq [Nontrivial A] (hq : HasQSystem S) : ∃ T, official T = S := by
  have hv := isCuntzFamily S
  let j : Alg (Option (ZMod 3)) →⋆ₐ[ℂ] A := Alg.lift (family S) hv
  have hj : Function.Bijective j := by
    refine ⟨CuntzAlgebra.lift_injective hv, fun x => ?_⟩
    have h : ⊤ ≤ LinearMap.range j.toAlgHom.toLinearMap := by
      rw [← hS]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨Alg.nf p, CuntzAlgebra.lift_nf hv p⟩
    exact h Submodule.mem_top
  let f : A →⋆ₐ[ℂ] Alg (Option (ZMod 3)) := (StarAlgEquiv.ofBijective j hj).symm
  have hjf (x) : j (f x) = x := (StarAlgEquiv.ofBijective j hj).apply_symm_apply x
  have hf (i) : f (family S i) = Alg.s i := hj.1 ((hjf _).trans (Alg.lift_s _ hv i).symm)
  have hf' (p) : f (wordUnit (family S) p) = Alg.nf p :=
    hj.1 ((hjf _).trans (CuntzAlgebra.lift_nf hv p).symm)
  have hd : ((Haagerup.d⁻¹ : ℝ) : ℂ) = (Haagerup.d : ℂ)⁻¹ := Complex.ofReal_inv _
  have hd' : 0 < Haagerup.d⁻¹ := inv_pos.2 Haagerup.d_pos
  let ω : A →ₗ[ℂ] ℂ := Alg.kms letterWeight Haagerup.d⁻¹ ∘ₗ f.toAlgHom.toLinearMap
  have hmem {k : ℤ} {x : A} (hx : x ∈ graded (family S) letterWeight k) :
      f x ∈ Alg.graded letterWeight k :=
    Alg.isCuntzFamily_s.map_mem_graded f (fun i => by rw [hf]; exact Alg.s_mem_graded _ i) hx
  have hω (σ : A →⋆ₐ[ℂ] A)
      (h : ∀ i, σ (family S i) ∈ graded (family S) letterWeight (letterWeight i)) (x : A) :
      ω (σ x) = ω x := by
    have h0 (i) : σ (j (Alg.s i)) ∈ graded (family S) letterWeight (letterWeight i) := by
      rw [show j (Alg.s i) = family S i from Alg.lift_s _ hv i]
      exact h i
    have h1 := Alg.kms_starAlgHom hd' Haagerup.d_inv_sum
      (fun i => by cases i <;> simp [letterWeight]) (f.comp (σ.comp j)) (fun i => hmem (h0 i)) (f x)
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, hjf] at h1
    exact h1
  have hg : ∀ g h : ZMod 3, h + (g + g) = h - g := by decide
  refine ⟨{
    v := family S
    cuntz := hv
    span_wordUnit := hS
    ω := ω
    ω_wordUnit := fun p => by
      refine (congrArg (Alg.kms _ _) (hf' p)).trans ?_
      rw [Alg.kms_nf Haagerup.d_inv_sum, hd]
    ω_nonneg := fun x => by
      have h := Alg.kms_star_mul_self_nonneg hd' Haagerup.d_inv_sum (f x)
      rwa [← map_star, ← map_mul] at h
    ω_mul_comm := fun k a ha b => by
      have h := Alg.kms_mul_comm hd' Haagerup.d_inv_sum (hmem ha) (f b)
      rwa [← map_mul, ← map_mul, hd] at h
    ρ := S.rho
    α := S.alpha
    α_s := S.alpha_s
    α_t := fun g h => (S.alpha_t g h).trans (congrArg S.t (hg g h))
    α_zero := S.alpha_zero
    α_add := S.alpha_add
    α_mem_graded := fun g k x hx => hv.map_mem_graded _ (alpha_mem_graded S g) hx
    ω_α := fun g => hω _ (alpha_mem_graded S g)
    α_ρ := S.alpha_rho
    ρ_mem_graded := fun k x hx => hv.map_mem_graded _ (rho_mem_graded S hS) hx
    ω_ρ := hω _ (rho_mem_graded S hS)
    star_s_mul_ρ_s := by
      rw [IzumiFormulas.d_eq]
      exact star_s_mul_rho_s S
    star_t_mul_ρ_s := by
      rw [IzumiFormulas.d_eq]
      exact star_t_mul_rho_s S 0
    ρ_ρ_mul_s := rho_rho_mul_s S
    ρ_ρ_mul_t := rho_rho_mul_t S
    ρ_t_mul_s := fun g => by
      have h := congrArg (S.alpha g) (rho_t_mul_s S hS hq)
      rwa [map_mul, map_mul, S.alpha_s, ← rho_t, S.alpha_t, hg, zero_sub] at h
    qsystem := by
      rw [IzumiFormulas.d_eq]
      exact hq }, rfl⟩

/-- The isometries generate the algebra exactly if their products and adjoints span it. -/
theorem adjoin_eq_top_iff : StarAlgebra.adjoin ℂ (Set.range (family S)) = ⊤ ↔
    Submodule.span ℂ (Set.range (wordUnit (family S))) = ⊤ := by
  have hv := isCuntzFamily S
  constructor <;> refine fun h => eq_top_iff.2 fun x _ => ?_
  · have h1 : StarAlgebra.adjoin ℂ (Set.range (family S)) ≤ (Alg.lift (family S) hv).range :=
      StarAlgebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨Alg.s i, Alg.lift_s _ hv i⟩)
    obtain ⟨y, rfl⟩ := h1 (h ▸ StarSubalgebra.mem_top : x ∈ _)
    have hy : y ∈ Submodule.span ℂ (Set.range (Alg.nf (ι := Option (ZMod 3)))) := by
      rw [Alg.span_nf]
      exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (Alg.lift (family S) hv).toAlgHom.toLinearMap) hy
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (CuntzAlgebra.lift_nf hv p).symm⟩
  · have h1 (μ) : wordProd (family S) μ ∈ StarAlgebra.adjoin ℂ (Set.range (family S)) :=
      list_prod_mem fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩
    have h2 : Submodule.span ℂ (Set.range (wordUnit (family S))) ≤
        (StarAlgebra.adjoin ℂ (Set.range (family S))).toSubalgebra.toSubmodule :=
      Submodule.span_le.2 <| by
        rintro _ ⟨p, rfl⟩
        have : wordUnit (family S) p ∈ StarAlgebra.adjoin ℂ (Set.range (family S)) :=
          mul_mem (h1 _) (star_mem (h1 _))
        exact this
    exact h2 (h ▸ Submodule.mem_top)

/-- The official system determines that of the proofs. -/
theorem official_injective : Function.Injective (official (A := A)) := fun T T' h => by
  have hv : T.v = T'.v := funext fun i => by
    cases i
    exacts [congrArg IzumiSystem.s h, congrFun (congrArg IzumiSystem.t h) _]
  have hω : T.ω = T'.ω := LinearMap.ext_on_range T.span_wordUnit fun p => by
    rw [T.ω_wordUnit, hv, T'.ω_wordUnit]
  have hρ : T.ρ = T'.ρ := congrArg IzumiSystem.rho h
  have hα : T.α = T'.α := congrArg IzumiSystem.alpha h
  cases T
  cases T'
  subst hv hω hρ hα
  rfl

/-- **Izumi systems.** The Izumi systems of the proofs in a star-algebra `A` other than zero are the
official Izumi systems of the group of order three in `A` whose isometries generate `A` and for
which the direct sum of the identity and of `ρ` is a Q-system. -/
theorem range_official [Nontrivial A] : Set.range (official (A := A)) =
    {S | StarAlgebra.adjoin ℂ (Set.range (family S)) = ⊤ ∧ HasQSystem S} := by
  ext S
  refine ⟨?_, fun h => exists_official_eq S ((adjoin_eq_top_iff S).1 h.1) h.2⟩
  rintro ⟨T, rfl⟩
  have h : family (official T) = T.v := funext fun i => by cases i <;> rfl
  refine ⟨(adjoin_eq_top_iff _).2 (h ▸ T.span_wordUnit), ?_⟩
  rw [HasQSystem, ← IzumiFormulas.d_eq]
  exact T.qsystem

end Published2.Links.IzumiSystem
