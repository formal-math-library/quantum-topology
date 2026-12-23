/-
The peripheral deck transformations of the torus with one puncture and of the sphere with four.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FurtherNotions.FuchsianComponent.Parabolic
import Canon.Lemmas.FurtherNotions.FuchsianComponent.PeripheralWords
import Canon.Lemmas.FurtherNotions.FuchsianComponent.SphereFuchsian
import Canon.Lemmas.Surface.StandardHalfTurn

/-!
# The torus with one puncture and the sphere with four punctures

The deck group of the universal cover of the torus with one puncture is the commutator subgroup of
the modular group, and that of the sphere with four punctures is free on three loops round
punctures.  The peripheral deck transformations fix cusps.

## Main results

* `Hyperbolic.exists_mulEquiv_torusGroup`: the torus with one puncture.
* `Hyperbolic.exists_mulEquiv_sphereFour`: the sphere with four punctures.
* `Hyperbolic.exists_universalCover`: punctured surfaces with universal covers.
-/

open Topology Set FurtherNotions FurtherNotions.FuchsianComponent FurtherNotions.TorusGroup
open scoped MatrixGroups commutatorElement

namespace Hyperbolic

variable {S E G Sbar : Type*} [TopologicalSpace S] [TopologicalSpace E] [SimplyConnectedSpace E]
  [TopologicalSpace Sbar] {ι : S → Sbar} [Group G] [MulAction G E] {p : E → S}

/-- The deck group of the torus with one puncture is the commutator subgroup of the modular
group, and the peripheral deck transformations fix cusps. -/
theorem exists_mulEquiv_torusGroup (hS : Surface.IsPuncturedSurface ι 1 1)
    (hp : IsQuotientCoveringMap p G) : ∃ e : G ≃* FareySet.Modular.torusGroup,
      (∀ g, IsPeripheralDeck hp g → ∃ c : FareySet.Modular.Cusp, e g • c = c) ∧
      IsPeripheralDeck hp
        (e.symm ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆) := by
  obtain ⟨f, hf⟩ := exists_mulEquiv_isPeripheralDeck (m := 0) hS hp
  let i : (Fin 1 ⊕ Fin 1) ⊕ Fin 0 ≃ Fin 2 := (Equiv.sumEmpty _ _).trans finSumFinEquiv
  let e : G ≃* FareySet.Modular.torusGroup :=
    (f.symm.trans (FreeGroup.freeGroupCongr i)).trans freeGroupEquiv
  have he (k) : e (f (Surface.peripheralWord 1 0 k)) =
      ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆⁻¹ := by
    obtain rfl : k = Fin.last 0 := Fin.fin_one_eq_zero k
    have h0 : i (Sum.inl (Sum.inl 0)) = 0 := rfl
    have h1 : i (Sum.inl (Sum.inr 0)) = 1 := rfl
    rw [Surface.peripheralWord_last]
    simp [e, Surface.surfaceRelator, h0, h1, commutatorElement_def]
  have hc := commutator_smul_infty
  refine ⟨e, fun g hg => ?_, (hf _).2 ⟨0, -1, 1, ?_⟩⟩
  · obtain ⟨k, n, b, rfl⟩ := (hf g).1 hg
    refine ⟨e b • FareySet.Modular.infty, ?_⟩
    rw [map_mul, map_mul, map_zpow, map_inv, he, mul_smul, mul_smul, inv_smul_smul]
    exact congrArg _ (MulAction.mem_stabilizer_iff.1
      (zpow_mem (inv_mem (MulAction.mem_stabilizer_iff.2 hc)) n))
  · rw [MulEquiv.symm_apply_eq, one_mul, inv_one, mul_one, map_zpow, he, zpow_neg_one, inv_inv]

/-- The deck group of the sphere with four punctures is free on three loops round punctures, and
the peripheral deck transformations are those that fix a cusp. -/
theorem exists_mulEquiv_sphereFour (hS : Surface.IsPuncturedSurface ι 0 4)
    (hp : IsQuotientCoveringMap p G) : ∃ e : G ≃* FreeGroup (Fin 3),
      ∀ g, IsPeripheralDeck hp g ↔ ∃ c : SphereFour.Cusp, e g • c = c := by
  obtain ⟨f, hf⟩ := exists_mulEquiv_isPeripheralDeck (m := 3) hS hp
  let i : (Fin 0 ⊕ Fin 0) ⊕ Fin 3 ≃ Fin 3 := Equiv.emptySum _ _
  let e : G ≃* FreeGroup (Fin 3) := f.symm.trans (FreeGroup.freeGroupCongr i)
  have he (k) : ∃ ε : ℤˣ, e (f (Surface.peripheralWord 0 3 k)) =
      SphereFour.puncture k ^ (ε : ℤ) := by
    induction k using Fin.lastCases with
    | last =>
      refine ⟨-1, ?_⟩
      rw [Surface.peripheralWord_last]
      simp [e, i, Surface.surfaceRelator, SphereFour.puncture, mul_assoc]
    | cast k =>
      refine ⟨1, ?_⟩
      rw [Surface.peripheralWord_castSucc]
      fin_cases k <;> simp [e, SphereFour.puncture, i]
  refine ⟨e, fun g => (hf g).trans ⟨?_, ?_⟩⟩
  · rintro ⟨k, n, b, rfl⟩
    obtain ⟨ε, hε⟩ := he k
    refine ⟨⟨k, QuotientGroup.mk (e b)⟩, Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.2 ?_))⟩
    refine ⟨-(ε * n), ?_⟩
    simp [map_mul, hε, zpow_mul, mul_assoc]
  · rintro ⟨⟨k, x⟩, hx⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : e g • (b : FreeGroup (Fin 3) ⧸ Subgroup.zpowers (SphereFour.puncture k)) = b :=
      eq_of_heq (Sigma.mk.inj hx).2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h1.symm)
    obtain ⟨ε, hε⟩ := he k
    have hε1 : (ε : ℤ) * (ε * n) = n := by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    refine ⟨k, ε * n, e.symm b, e.injective ?_⟩
    rw [map_mul, map_mul, map_inv, map_zpow, e.apply_symm_apply, hε, ← zpow_mul, hε1, hn]
    exact (mul_inv_eq_iff_eq_mul.2 (mul_inv_cancel_left b (e g * b))).symm

omit [SimplyConnectedSpace E] in
/-- A homomorphism of groups that sends the elements which fix a cusp to peripheral deck
transformations carries the components of the deck group to those of the cusps. -/
theorem comp_mem_connectedComponentIn {H C : Type*} [Group H] [MulAction H C]
    {hp : IsQuotientCoveringMap p G} {e : H →* G} (he : Function.Injective e)
    (hC : ∀ (h : H) (c : C), h • c = c → IsPeripheralDeck hp (e h))
    {r r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : ⇑r ∈ connectedComponentIn
      {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, Function.Injective s ∧
        (∀ g : G, IsPeripheralDeck hp g → g ≠ 1 → ∀ M : SL(2, ℂ),
          (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = s g →
            (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧ ⇑s = f} ⇑r₁) :
    ⇑(r.comp e) ∈ connectedComponentIn
      {f | ∃ s : H →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, Function.Injective s ∧
        HasParabolicCusps C s ∧ ⇑s = f} ⇑(r₁.comp e) := by
  have h₁ := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  refine ((isPreconnected_connectedComponentIn.image (fun f => f ∘ e)
    (by fun_prop)).subset_connectedComponentIn ⟨_, h₁, rfl⟩ ?_) ⟨_, h, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨s, hs, hpar, rfl⟩ := connectedComponentIn_subset _ _ hf
  exact ⟨s.comp e, hs.comp he, fun c h hc h1 M hM =>
    hpar (e h) (hC h c hc) (fun h2 => h1 (he (h2.trans (map_one e).symm))) M hM, rfl⟩

omit [TopologicalSpace E] [SimplyConnectedSpace E] [MulAction G E] in
/-- A homomorphism read through an isomorphism of groups still has a discrete image. -/
theorem discreteTopology_range_comp {H : Type*} [Group H] (e : G ≃* H)
    {s : H →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hs : DiscreteTopology s.range) :
    DiscreteTopology (s.comp e.toMonoidHom).range := by
  rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]

/-- There are punctured surfaces of every type, with universal covers. -/
theorem exists_universalCover (g n : ℕ) : ∃ (S Sbar E G : Type) (_ : TopologicalSpace S)
    (_ : TopologicalSpace Sbar) (_ : TopologicalSpace E) (_ : SimplyConnectedSpace E)
    (_ : Group G) (_ : MulAction G E) (ι : S → Sbar) (p : E → S),
    Surface.IsPuncturedSurface ι g n ∧ IsQuotientCoveringMap p G := by
  have := Surface.Hyperelliptic.infinite_standard g
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (Surface.standard g) n
  have hS : Surface.IsPuncturedSurface
      (Subtype.val : ((P : Set (Surface.standard g))ᶜ : Set _) → Surface.standard g) g n := by
    refine ⟨Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _),
      P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal, ?_, ?_⟩ <;>
      rw [Subtype.range_coe, compl_compl]
    exacts [P.finite_toSet, (ncard_coe_finset P).trans hP]
  have hty := hS.isOfType
  have := hty.pathConnectedSpace
  have := hty.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ((P : Set (Surface.standard g))ᶜ : Set _))
  obtain ⟨E, tE, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup _ x₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup _ x₀)).toMonoidHom
      hty.semilocallySimplyConnected
  exact ⟨_, _, E, _, inferInstance, inferInstance, tE, hp.simplyConnectedSpace_of_bijective e
    (by rw [he]; exact (MulEquiv.opOp _).bijective), inferInstance, act, _, p, hS, hp⟩

end Hyperbolic
