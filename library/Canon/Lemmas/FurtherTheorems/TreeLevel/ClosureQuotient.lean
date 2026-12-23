/-
The nilpotent quotients of the fundamental group of the closure of a homology cylinder.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DeepSubstitution
import Canon.Lemmas.GroupTheory.JohnsonDisplacement
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.HomologyCylinder.ClosureDescent
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.HomologyCylinder.MasseyDetermined
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# Nilpotent quotients of the group of the closure

For a homology cylinder in level `k` the group of the closure has the nilpotent quotient
`π / Γ_{k+1} π` of the group of the surface: the cylinder has it by Stallings' theorem, its two ends
agree there, and so it descends to the closure.  Hence every homomorphism from `π` to the group of
the closure that induces the inclusion on the first homology is bijective on these quotients.

## Main results

* `FurtherTheorems.TreeLevel.injective_map_of_retraction`: injectivity on a nilpotent quotient.
* `FurtherTheorems.TreeLevel.bijective_map_closure`: the nilpotent quotients of the closure.
-/

open AlgebraicTopology

namespace FurtherTheorems.TreeLevel

/-- A homomorphism is injective modulo a term of the lower central series if some homomorphism back
to the quotient is inverse to it modulo commutators. -/
theorem injective_map_of_retraction {G P : Type*} [Group G] [Group P] {p : G →* P} {k : ℕ}
    (r : P →* G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)
    (h : ∀ y, r (p y) * (QuotientGroup.mk y)⁻¹ ∈
      (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)).lowerCentralSeries 1) :
    Function.Injective
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k)) := by
  refine (injective_iff_map_eq_one _).2 fun c hc => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
  rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hc
  have hr : r (p y) = 1 := by
    have h1 := Group.lowerCentralSeries_le_comap r k hc
    rwa [Subgroup.mem_comap, Subgroup.lowerCentralSeries_quotient_eq_bot, Subgroup.mem_bot] at h1
  rw [QuotientGroup.eq_one_iff]
  have key : ∀ j, j ≤ k → y ∈ (⊤ : Subgroup G).lowerCentralSeries j := fun j => by
    induction j with
    | zero => exact fun _ => Subgroup.mem_top y
    | succ j ih =>
      intro hj
      have h1 := Subgroup.map_mul_inv_map_mem_lowerCentralSeries_add (φ := r.comp p)
        (ψ := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries k)) h j y
        (ih (Nat.le_of_succ_le hj))
      rw [MonoidHom.comp_apply, hr, one_mul, inv_mem_iff, add_comm,
        ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
        ← Subgroup.map_lowerCentralSeries] at h1
      obtain ⟨z, hz, hzy⟩ := h1
      have h2 := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) hj (QuotientGroup.eq.1 hzy)
      simpa using Subgroup.mul_mem _ hz h2
  exact key k le_rfl

/-- **The nilpotent quotients of the closure.**  For a cylinder in level `k` a homomorphism from the
group of the surface to the group of the closure that induces the inclusion on the first homology
is bijective modulo the term `k`. -/
theorem bijective_map_closure {g : ℕ} {S : Surface.OneBoundary g} (N : HomologyCylinder S) {k : ℕ}
    (hN : N.InJohnsonTerm (k + 1)) {x : N.Closure}
    {p : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup N.Closure x}
    (hp : ∀ y, Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
      (Additive.ofMul (p y)) = N.closurePlus (S.homologyClass y)) :
    Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k)) := by
  have := N.pathConnectedSpace_carrier
  have := N.pathConnectedSpace_closure
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨b⟩ := S.nonempty_freeGroupBasis
    have hbij := (N.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k).1
    let ψ := (MulEquiv.ofBijective _ hbij).symm.toMonoidHom.comp (QuotientGroup.mk' _)
    have hψ : ∀ y, ψ (N.piPlus y) = QuotientGroup.mk y := fun y =>
      (MulEquiv.ofBijective _ hbij).symm_apply_apply (QuotientGroup.mk y)
    have hψ' : ∀ y, ψ (N.piMinus y) = ψ (N.piPlus y) := fun y =>
      congrArg (MulEquiv.ofBijective _ hbij).symm (DFunLike.congr_fun hN (QuotientGroup.mk y)).symm
    obtain ⟨σ, hσ⟩ := PathTransport.exists_holonomyHom_eq (N.plus S.basepoint) ψ
    have hσ' : ∀ γ, (σ.toFun γ)⁻¹ =
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := fun γ => by
      rw [← hσ, PathTransport.holonomyHom_mk]
    obtain ⟨τ, hτ⟩ := N.exists_pathTransport_closure σ fun γ => by
      rw [← σ.map_cast (γ.map N.minus.continuous) N.plus_basepoint N.plus_basepoint]
      refine inv_injective ((hσ' _).trans (Eq.trans ?_ (hσ' _).symm))
      rw [← N.piMinus_fromPath, hψ']
      rfl
    obtain ⟨δ⟩ : Joined (N.toClosure (N.plus S.basepoint)) x := PathConnectedSpace.joined _ _
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPath δ
    refine injective_map_of_retraction ((τ.holonomyHom _).comp e.symm.toMonoidHom) fun y => ?_
    have h1 : p y * (e (FundamentalGroup.map N.toClosure _ (N.piPlus y)))⁻¹ ∈
        commutator (FundamentalGroup N.Closure x) := by
      rw [← Hurewicz.loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv,
        ofMul_mul, ofMul_inv, map_add, map_neg, hp, N.closurePlus_homologyClass, add_neg_eq_zero]
      exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ δ _).symm
    have h2 : τ.holonomyHom _ (FundamentalGroup.map N.toClosure _ (N.piPlus y)) =
        QuotientGroup.mk y := by
      rw [← hψ]
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
      exact (congrArg Inv.inv (hτ γ)).trans (hσ' _)
    have h3 := Group.lowerCentralSeries_le_comap ((τ.holonomyHom _).comp e.symm.toMonoidHom) 1
      (Subgroup.top_lowerCentralSeries_one (G := FundamentalGroup N.Closure x) ▸ h1)
    rw [Subgroup.mem_comap, map_mul, map_inv] at h3
    rw [← h2]
    simpa using h3
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
    have hrange : p.range ⊔ commutator (FundamentalGroup N.Closure x) = ⊤ := by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨h, hh⟩ := N.closurePlus_surjective
        (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x (Additive.ofMul z))
      obtain ⟨y, rfl⟩ := S.homologyClass_surjective h
      refine Subgroup.mem_sup_of_normal_right.2 ⟨p y, ⟨y, rfl⟩, (p y)⁻¹ * z, ?_,
        mul_inv_cancel_left _ _⟩
      rw [← Hurewicz.loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv,
        ofMul_mul, ofMul_inv, map_add, map_neg, hp, hh, neg_add_cancel]
    obtain ⟨y, hy⟩ := Subgroup.exists_inv_mul_mem_lowerCentralSeries p hrange k z
    exact ⟨QuotientGroup.mk y, QuotientGroup.eq.2 hy⟩

end FurtherTheorems.TreeLevel
