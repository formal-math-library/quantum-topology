import Canon.Lemmas.GroupTheory.CommutatorValues
import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.SingularHomology.Augmentation

/-!
# Reading the values of a cylinder in a nilpotent quotient of a free group

Let a map of fundamental groups to `F ⧸ Γ_{k+1} F`, `F` free, send the two ends of a cylinder over
an element `x` to `J x ∏ a, l a ^ c₊ x a` and `J x ∏ a, l a ^ c₋ x a`, with `J` an isomorphism and
the `l a` in the term `k ≥ 1`. Then the bottom end is the top end multiplied by the element whose
image is `∏ a, l a ^ (c₋ x a - c₊ x a)`. Also a map detected on abelianised fundamental groups is
an isomorphism in homology when the higher homology groups vanish.

## Main results

* `FundamentalGroup.isIso_map_of_bijective_abelianization`: the criterion in first homology.
* `Group.mk_eq_mk_mul_of_readout`: the values read off.
* `HomologyCylinder.prod_commutator_mem_of_values`: values of a cylinder fix the boundary word.
-/

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped commutatorElement

namespace Subgroup

variable {G A : Type*} [Group G]

/-- For `k ≥ 1` the term `k` of the lower central series lies in the commutator subgroup. -/
theorem lowerCentralSeries_le_commutator {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Subgroup G).lowerCentralSeries k ≤ _root_.commutator G :=
  (Subgroup.lowerCentralSeries_antitone _ hk).trans_eq top_lowerCentralSeries_one

/-- A homomorphism to a commutative group is trivial on the term `k ≥ 1`. -/
theorem map_eq_one_of_mem_lowerCentralSeries [CommGroup A] (f : G →* A) {k : ℕ} (hk : 1 ≤ k)
    {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries k) : f x = 1 :=
  MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker f
    (lowerCentralSeries_le_commutator hk hx))

/-- Dividing by a subgroup of the commutator subgroup does not change the abelianisation. -/
theorem bijective_abelianization_map_mk' {N : Subgroup G} [N.Normal]
    (hN : N ≤ _root_.commutator G) :
    Function.Bijective (Abelianization.map (QuotientGroup.mk' N)) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    have h : QuotientGroup.mk' N x ∈ _root_.commutator (G ⧸ N) :=
      (QuotientGroup.eq_one_iff _).1 ha
    rw [_root_.commutator_def, ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      ← Subgroup.map_commutator] at h
    obtain ⟨y, hy, hyx⟩ := h
    refine (QuotientGroup.eq_one_iff x).2 ?_
    have hyN : y⁻¹ * x ∈ N := QuotientGroup.eq.1 hyx
    have hx := mul_mem hy (hN hyN)
    rwa [mul_inv_cancel_left] at hx
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨Abelianization.of x, rfl⟩

end Subgroup

namespace FundamentalGroup

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
  [PathConnectedSpace Y]

/-- A map that is bijective on abelianised fundamental groups is bijective on first homology. -/
theorem isIso_map_of_bijective_abelianization (f : C(Y, X)) (y : Y)
    (h : Function.Bijective (Abelianization.map (FundamentalGroup.map f y))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  let ψ : (ModuleCat.of ℤ (ULift.{u} ℤ) : ModuleCat.{u} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ y a
    obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective ψ y b
    rw [Hurewicz.loopClass_map, Hurewicz.loopClass_map] at hab
    exact (Hurewicz.loopClass_eq_iff ψ y p.toMul q.toMul).2
      (h.1 ((Hurewicz.loopClass_eq_iff ψ (f y) _ _).1 hab))
  · obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective ψ (f y) c
    obtain ⟨a, ha⟩ := h.2 (Abelianization.of g.toMul)
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨Hurewicz.loopClass ψ y (Additive.ofMul p), ?_⟩
    rw [Hurewicz.loopClass_map]
    exact (Hurewicz.loopClass_eq_iff ψ (f y) _ g.toMul).2 ha

omit [PathConnectedSpace X] [PathConnectedSpace Y] in
/-- A map out of a space, followed by a homomorphism that is injective on abelianisations, is
bijective on abelianised fundamental groups as soon as the composite is. -/
theorem bijective_abelianization_map_of_comp {A : Type*} [Group A] (f : C(Y, X)) (y : Y)
    (ψ : FundamentalGroup X (f y) →* A) (hψ : Function.Injective (Abelianization.map ψ))
    (h : Function.Bijective (Abelianization.map (ψ.comp (FundamentalGroup.map f y)))) :
    Function.Bijective (Abelianization.map (FundamentalGroup.map f y)) := by
  rw [← Abelianization.map_comp] at h
  refine ⟨Function.Injective.of_comp h.1, fun c => ?_⟩
  obtain ⟨a, ha⟩ := h.2 (Abelianization.map ψ c)
  exact ⟨a, hψ ha⟩

end FundamentalGroup

namespace FreeGroup

variable {X : Type*} {m k : ℕ}

/-- Products of powers are additive in the exponents modulo the next term. -/
theorem mk_powProd_add (c c' : Fin m → ℤ)
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (QuotientGroup.mk (powProd (c + c') l).1 :
        _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk ((powProd c l).1 * (powProd c' l).1) := by
  have h : (powProd (c + c') l)⁻¹ * (powProd c l * powProd c' l) ∈ (leadingLie X k).ker := by
    refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
    simp only [_root_.map_mul, _root_.map_inv, toAdd_mul, toAdd_inv, toAdd_one,
      leadingLie_powProd, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  rw [leadingLie_ker] at h
  exact QuotientGroup.eq.2 h

/-- A homomorphism carries a product of powers to the product of powers of the images. -/
theorem map_powProd {Y : Type*} (f : FreeGroup X →* FreeGroup Y) (c : Fin m → ℤ)
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (l' : Fin m → (⊤ : Subgroup (FreeGroup Y)).lowerCentralSeries k)
    (hl : ∀ a, f (l a).1 = (l' a).1) :
    f (powProd c l).1 = (powProd c l').1 := by
  simp only [powProd, Subgroup.val_list_prod, map_list_prod, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun a => ?_)
  simp [hl, map_zpow]

end FreeGroup

namespace Group

variable {π P : Type*} [Group π] [Group P] {m k : ℕ} {X : Type*}

/-- The values read off from a homomorphism to `F ⧸ Γ_{k+1} F` that sends the two images of `x`
to `J x` times products of powers of elements of the term `k`. -/
theorem mk_eq_mk_mul_of_readout (hk : 1 ≤ k) (fp fm : π →* P)
    (hsurj : Function.Surjective (QuotientGroup.map _ _ fp
        (Group.lowerCentralSeries_le_comap _ (k + 1))))
    (J : π ≃* FreeGroup X)
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (cp cm : π →* Multiplicative (Fin m → ℤ))
    (ψ : P →* FreeGroup X ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1))
    (hp : ∀ x, ψ (fp x) = QuotientGroup.mk (J x * (FreeGroup.powProd (cp x).toAdd l).1))
    (hm : ∀ x, ψ (fm x) = QuotientGroup.mk (J x * (FreeGroup.powProd (cm x).toAdd l).1))
    {x z : π}
    (hJz : (J z)⁻¹ * (FreeGroup.powProd ((cm x).toAdd - (cp x).toAdd) l).1 ∈
      (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) :
    (QuotientGroup.mk (fm x) : P ⧸ (⊤ : Subgroup P).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (fp (z * x)) := by
  let π' := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1))
  obtain ⟨w', hw'⟩ := hsurj (QuotientGroup.mk (fm x))
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w'
  rw [QuotientGroup.map_mk, QuotientGroup.eq] at hw'
  have hψ : ψ (fm x) = ψ (fp w) := by
    refine (inv_mul_eq_one.1 ?_).symm
    rw [← map_inv, ← map_mul, ← Subgroup.mem_bot,
      ← Subgroup.lowerCentralSeries_quotient_eq_bot (FreeGroup X) (k + 1)]
    exact Subgroup.map_mem_lowerCentralSeries ψ le_top hw'
  rw [hp, hm] at hψ
  have hcent : ∀ c : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
      π' c.1 ∈ Subgroup.center _ := fun c =>
    lowerCentralPiece_le_center k ⟨_, c.2, rfl⟩
  -- modulo the term `k` the element `w` is `x`
  have hwk : w * x⁻¹ ∈ (⊤ : Subgroup π).lowerCentralSeries k := by
    have h1 := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) (QuotientGroup.eq.1 hψ)
    have h2 : (QuotientGroup.mk (J x) :
        _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) = QuotientGroup.mk (J w) := by
      have h := QuotientGroup.eq.2 h1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (FreeGroup.powProd (cp w).toAdd l).2,
        (QuotientGroup.eq_one_iff _).2 (FreeGroup.powProd (cm x).toAdd l).2, mul_one, mul_one] at h
      exact h
    have h3 : J (w * x⁻¹) ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := by
      rw [← QuotientGroup.eq_one_iff, map_mul, map_inv, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, h2, mul_inv_cancel]
    simpa using Subgroup.map_mem_lowerCentralSeries J.symm.toMonoidHom le_top h3
  have hcw : cp w = cp x := by
    have h := Subgroup.map_eq_one_of_mem_lowerCentralSeries cp hk hwk
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  rw [hcw] at hψ
  have hsplit : π' (FreeGroup.powProd (cm x).toAdd l).1 =
      π' (FreeGroup.powProd ((cm x).toAdd - (cp x).toAdd) l).1 *
        π' (FreeGroup.powProd (cp x).toAdd l).1 := by
    have h := FreeGroup.mk_powProd_add ((cm x).toAdd - (cp x).toAdd) (cp x).toAdd l
    rw [sub_add_cancel] at h
    exact h.trans (map_mul π' _ _)
  have hJw : π' (J w) = π' (J (z * x)) := by
    have h : π' (J x) * π' (FreeGroup.powProd (cm x).toAdd l).1 =
        π' (J w) * π' (FreeGroup.powProd (cp x).toAdd l).1 := by
      rw [← map_mul, ← map_mul]
      exact hψ
    have hz' : π' (J z) = π' (FreeGroup.powProd ((cm x).toAdd - (cp x).toAdd) l).1 :=
      QuotientGroup.eq.2 hJz
    rw [hsplit, ← mul_assoc, mul_left_inj] at h
    rw [← h, map_mul J, map_mul, hz',
      Subgroup.mem_center_iff.1 (hcent (FreeGroup.powProd _ l)) (π' (J x))]
  have hwz : w⁻¹ * (z * x) ∈ (⊤ : Subgroup π).lowerCentralSeries (k + 1) := by
    have h := Subgroup.map_mem_lowerCentralSeries J.symm.toMonoidHom le_top
      (QuotientGroup.eq.1 hJw)
    simpa using h
  refine (QuotientGroup.eq.2 hw').symm.trans (QuotientGroup.eq.2 ?_)
  rw [← map_inv, ← map_mul]
  exact Subgroup.map_mem_lowerCentralSeries fp le_top hwz

end Group

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {X : Type}

/-- Values of a cylinder on a basis fix the product of commutators on which its ends agree,
modulo the term `k + 2`. -/
theorem prod_commutator_mem_of_values (M : HomologyCylinder S)
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2))
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (e : Fin g ⊕ Fin g ≃ X)
    (hw : M.piMinus (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod =
      M.piPlus (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod)
    {k : ℕ} (z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (hM : ∀ x, (QuotientGroup.mk (M.piMinus (b x)) :
        _ ⧸ (⊤ : Subgroup
          (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (M.piPlus ((z x).1 * b x))) :
    (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b (e (.inl i)),
          (z (e (.inr i))).1 * b (e (.inr i))⁆).prod ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2) := by
  rw [List.ofFn_eq_map] at hw
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hP := Subgroup.mk_prod_commutator_eq (List.finRange g)
    (fun i => hM (e (.inl i))) (fun i => hM (e (.inr i)))
  rw [← Subgroup.map_list_prod_commutator M.piMinus, hw,
    ← Subgroup.map_list_prod_commutator M.piPlus] at hP
  exact QuotientGroup.eq.1 ((M.bijective_piPlus_piMinus b.repr.symm h2 (k + 2)).1.1
    (a₁ := QuotientGroup.mk _) (a₂ := QuotientGroup.mk _) hP)

end HomologyCylinder

end
