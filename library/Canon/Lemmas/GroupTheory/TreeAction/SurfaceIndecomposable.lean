/-
Surface groups in free products with free groups.
-/
import Canon.Lemmas.GroupTheory.SurfaceDegree
import Canon.Lemmas.GroupTheory.TreeAction.FreeProductFactor
import Canon.Lemmas.GroupTheory.TreeAction.Hyperbolic
import Canon.Lemmas.GroupTheory.TreeSpelling.SurfaceGroup

/-!
# Surface groups are indecomposable

The group of a closed orientable surface of positive genus is no free product of two nontrivial
groups: the degree of the relator splits over the factors, a factor of nonzero degree has finite
index, and then the other factor is trivial, as there is no torsion.  It is not cyclic either, so
it fixes a vertex in each tree on whose edges it acts freely, and in the free product of a group
with a free group it is conjugate into that group.

## Main results

* `SurfaceDegree.eq_bot_or_eq_bot_of_bijective_lift`: surface groups are no free products.
* `TreeAction.exists_forall_smul_eq_orientableWord`: a common fixed vertex.
* `TreeAction.exists_conj_mem_range_inl_orientableWord`: surface groups in `B * F`.

This file contains lemmas and auxiliary definitions only.
-/

open Subgroup Port.SurfaceWord
open scoped commutatorElement

universe u

namespace SurfaceDegree

variable {g : ℕ} {C : Type*} [Group C] (π : FreeGroup (Fin g × Fin 2) →* C)

/-- A surface group is locally indicable. -/
theorem isLocallyIndicable (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) : TreeSpelling.IsLocallyIndicable C :=
  let e := (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  (TreeSpelling.isLocallyIndicable_orientableWord g).of_injective e.symm.toMonoidHom
    e.symm.injective

/-- **Surface groups are no free products.** -/
theorem eq_bot_or_eq_bot_of_bijective_lift (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) (A B : Subgroup C)
    (hbij : Function.Bijective (Monoid.Coprod.lift A.subtype B.subtype)) : A = ⊥ ∨ B = ⊥ := by
  let e := MulEquiv.ofBijective _ hbij
  set h := Monoid.Coprod.lift A.subtype B.subtype
  obtain ⟨n₁, n₂, hn, ⟨w₁, hw₁, hd₁⟩, w₂, hw₂, hd₂⟩ := exists_degree_split π hg hπ hker h
    (p₁ := FreeGroup.lift id) (p₂ := FreeGroup.lift id)
    (fun a => ⟨FreeGroup.of a, by simp⟩) (fun b => ⟨FreeGroup.of b, by simp⟩)
    (FreeGroup.lift fun a : A => Function.surjInv hπ (a : C))
    (FreeGroup.lift fun b : B => Function.surjInv hπ (b : C))
    (fun u => DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift fun a : A =>
        Function.surjInv hπ (a : C))) ((h.comp Monoid.Coprod.inl).comp (FreeGroup.lift id))
      fun a => by simp [h, Function.surjInv_eq hπ]) u)
    (fun u => DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift fun b : B =>
        Function.surjInv hπ (b : C))) ((h.comp Monoid.Coprod.inr).comp (FreeGroup.lift id))
      fun b => by simp [h, Function.surjInv_eq hπ]) u)
    (e.symm.toMonoidHom.comp π) (MonoidHom.id _)
    (MonoidHom.ext fun u => (e.apply_symm_apply (π u)).symm)
    (s := orientableWord g) (orientableWord_mem_commutator g)
    (show e.symm (π _) = 1 by
      rw [MonoidHom.mem_ker.1 (hker ▸ subset_normalClosure (Set.mem_singleton _)), map_one])
    rfl
  -- a factor of nonzero degree has finite index, and then the other one is torsion
  have key : ∀ (P Q : Subgroup C) (n : ℤ) (w : FreeGroup (Fin g × Fin 2)),
      w ∈ ⁅(FreeGroup.lift fun a : P => Function.surjInv hπ (a : C)).range,
        (FreeGroup.lift fun a : P => Function.surjInv hπ (a : C)).range⁆ →
      (orientableWord g ^ n)⁻¹ * w ∈ ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆ →
      n ≠ 0 → (∀ x ∈ P, x ∈ Q → x = 1) → Q = ⊥ := by
    intro P Q n w hw hd hn0 hPQ
    have hrange : (FreeGroup.lift fun a : P => Function.surjInv hπ (a : C)).range ≤ P.comap π := by
      rw [FreeGroup.range_lift_eq_closure, closure_le]
      rintro _ ⟨a, rfl⟩
      simp [Function.surjInv_eq hπ]
    have hidx : P.index ≠ 0 := fun h0 => hn0 (by
      simpa [h0] using index_dvd π hπ hker P (commutator_mono hrange hrange hw) hd)
    refine (eq_bot_iff_forall Q).2 fun q hq => ?_
    by_contra hq1
    obtain ⟨k, hk, -, hmem⟩ := exists_pow_mem_of_index_ne_zero hidx q
    exact (isLocallyIndicable π hπ hker).not_isOfFinOrder hq1
      (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, hPQ _ hmem (pow_mem hq k)⟩)
  have hdisj : ∀ x ∈ A, x ∈ B → x = 1 := fun x hA hB => by
    have h₁ := congrArg (Monoid.Coprod.fst (M := A) (N := B)) (hbij.1
      (show h (Monoid.Coprod.inl ⟨x, hA⟩) = h (Monoid.Coprod.inr ⟨x, hB⟩) by simp [h]))
    simpa using congrArg Subtype.val h₁
  rcases (show n₁ ≠ 0 ∨ n₂ ≠ 0 by omega) with h0 | h0
  · exact .inr (key A B n₁ w₁ hw₁ hd₁ h0 hdisj)
  · exact .inl (key B A n₂ w₂ hw₂ hd₂ h0 fun x hB hA => hdisj x hA hB)

/-- A surface group of positive genus is not cyclic. -/
theorem not_isCyclic (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) : ¬ IsCyclic C := by
  intro hC
  let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  let f : FreeGroup (Fin g × Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (if x.1 = i₀ then Pi.single x.2 1 else 0)
  have hf : π.ker ≤ f.ker := hker ▸ normalClosure_le_normal (Set.singleton_subset_iff.2
    (Abelianization.commutator_subset_ker f (orientableWord_mem_commutator g)))
  obtain ⟨c, hc⟩ := hC.exists_generator
  let φ := π.liftOfSurjective hπ ⟨f, hf⟩
  have hφ : ∀ b, ∃ n : ℤ, n • (φ c).toAdd = Pi.single b 1 := fun b => by
    obtain ⟨n, hn⟩ := hc (π (.of (i₀, b)))
    refine ⟨n, ?_⟩
    have h := congrArg φ hn
    rw [map_zpow, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hf⟩ _] at h
    simpa [f] using congrArg Multiplicative.toAdd h
  obtain ⟨m, hm⟩ := hφ 0
  obtain ⟨n, hn⟩ := hφ 1
  have h00 := congrFun hm 0
  have h01 := congrFun hm 1
  have h11 := congrFun hn 1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h00 h11
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, one_ne_zero, if_false] at h01
  rcases mul_eq_zero.1 h01 with h | h <;> simp [h] at h00 h11

end SurfaceDegree

namespace TreeAction

/-- **A surface group fixes a vertex in each tree with free edges.** -/
theorem exists_forall_smul_eq_orientableWord {g : ℕ} (hg : g ≠ 0) {C : Type u} [Group C]
    (π : FreeGroup (Fin g × Fin 2) →* C) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g})
    (Y : Type u) [MulAction C Y] (T : SimpleGraph Y) (hT : IsFreeOnEdges C T) :
    ∃ y : Y, ∀ c : C, c • y = y :=
  hT.exists_forall_smul_eq_of_indecomposable (SurfaceDegree.not_isCyclic π hg hπ hker)
    (SurfaceDegree.eq_bot_or_eq_bot_of_bijective_lift π hg hπ hker)

/-- **A surface group in `B * F` is conjugate into `B`.** -/
theorem exists_conj_mem_range_inl_orientableWord {g : ℕ} (hg : g ≠ 0) {B C α : Type u} [Group B]
    [Group C] (π : FreeGroup (Fin g × Fin 2) →* C) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g})
    (f : C →* Monoid.Coprod B (FreeGroup α)) (hf : Function.Injective f) :
    ∃ x, ∀ c, x⁻¹ * f c * x ∈
      (Monoid.Coprod.inl : B →* Monoid.Coprod B (FreeGroup α)).range :=
  exists_conj_mem_range_inl (exists_forall_smul_eq_orientableWord hg π hπ hker) f hf

end TreeAction
