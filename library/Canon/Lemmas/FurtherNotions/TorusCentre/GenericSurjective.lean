/-
Small representations of generically Azumaya algebras are onto.
-/
import Canon.Lemmas.Unicity.Generic

/-!
# Small representations of generically Azumaya algebras

Let `A` be an Azumaya algebra of rank `n ^ 2` over its centre after inverting `z`.  A representation
of dimension at most `n` over a field, in which a multiple of `z` acts by a nonzero scalar, is onto
and has dimension `n`.

## Main results

* `FurtherNotions.TorusCentre.span_range_eq_top`
-/

open Module TensorProduct

namespace FurtherNotions.TorusCentre

universe u v

variable {A : Type*} {K : Type u} [Ring A] {n : ℕ} {z : Subring.center A}

/-- The representation over an algebraically closed field. -/
theorem span_range_eq_top_of_isAlgClosed
    (hA : ∀ (S : Type u) [CommRing S] [Nontrivial S] [Algebra (Subring.center A) S],
      IsUnit (algebraMap (Subring.center A) S z) → IsAzumaya S (S ⊗[Subring.center A] A) ∧
        finrank S (S ⊗[Subring.center A] A) = n ^ 2)
    [Field K] [IsAlgClosed K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (ρ : A →+* Module.End K V) (hρ : ∃ a, ∃ μ : K, μ ≠ 0 ∧ ∀ v, ρ (z * a) v = μ • v)
    (hn : finrank K V ≤ n) :
    Submodule.span K (Set.range ρ) = ⊤ ∧ finrank K V = n := by
  -- a minimal invariant subspace
  let s : Set (Submodule K V) := {W | W ≠ ⊥ ∧ ∀ a, ∀ w ∈ W, ρ a w ∈ W}
  obtain ⟨W, ⟨hW₀, hW⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule K V)) s
    ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  have hnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW₀
  obtain ⟨w₀, hw₀, hw₀'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀
  let σ : A →+* Module.End K W :=
    { toFun := fun a => (ρ a).restrict (hW a)
      map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp)
      map_zero' := LinearMap.ext fun w => Subtype.ext (by simp)
      map_add' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp) }
  have hσ (a : A) (w : W) : (σ a w : V) = ρ a w := rfl
  -- the centre acts by scalars
  have hc (c : Subring.center A) : ∃ μ : K, σ c = algebraMap K _ μ := by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (σ c)
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    refine ⟨μ, LinearMap.ext fun w' => ?_⟩
    have h₁ : W ⊓ LinearMap.ker (ρ c - μ • 1) = W := by
      refine eq_of_le_of_not_lt inf_le_left fun hlt => hmin _ ⟨?_, fun a v hv => ?_⟩ hlt
      · refine (Submodule.ne_bot_iff _).2 ⟨w, ⟨w.2, ?_⟩, fun h => hw.2 (Subtype.ext h)⟩
        have h₂ := congrArg Subtype.val hw.apply_eq_smul
        rw [hσ] at h₂
        simp [h₂]
      · refine ⟨hW a v hv.1, ?_⟩
        have h₂ : ρ c (ρ a v) = ρ a (ρ c v) := by
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
            Subring.mem_center_iff.1 c.2 a]
        have h₃ : ρ c v = μ • v := by simpa [sub_eq_zero] using hv.2
        simp [h₂, h₃]
    have h₂ : ρ c w' = μ • (w' : V) := by simpa [sub_eq_zero] using (h₁.ge w'.2).2
    exact Subtype.ext h₂
  choose ψ hψ using hc
  have hinj : Function.Injective (algebraMap K (Module.End K W)) :=
    FaithfulSMul.algebraMap_injective _ _
  let f : Subring.center A →+* K :=
    { toFun := ψ
      map_one' := hinj (by rw [← hψ]; simp)
      map_mul' := fun a b => hinj (by rw [← hψ]; simp [hψ])
      map_zero' := hinj (by rw [← hψ]; simp)
      map_add' := fun a b => hinj (by rw [← hψ]; simp [hψ]) }
  have hf (c : Subring.center A) : σ c = algebraMap K _ (f c) := hψ c
  have hfz : f z ≠ 0 := fun h0 => by
    obtain ⟨a, μ, hμ, ha⟩ := hρ
    have h₁ := ha w₀
    rw [map_mul, Module.End.mul_apply] at h₁
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun (hf z) ⟨_, hW a w₀ hw₀⟩)
    rw [hσ, h0] at h₂
    rw [h₂] at h₁
    simpa [hw₀', hμ] using h₁.symm
  let _ : Algebra (Subring.center A) K := f.toAlgebra
  let _ : Algebra (Subring.center A) (Module.End K W) := Algebra.compHom _ f
  have : IsScalarTower (Subring.center A) K (Module.End K W) := .of_algebraMap_eq' rfl
  obtain ⟨h₁, h₂⟩ := hA K (IsUnit.mk0 (f z) hfz)
  have := Unicity.isSimpleRing_of_isAzumaya_field K (K ⊗[Subring.center A] A)
  let Φ : K ⊗[Subring.center A] A →ₐ[K] Module.End K W :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) { σ with commutes' := hf }
      fun x y => Algebra.commutes x _
  have hΦ : Function.Injective Φ := RingHom.injective Φ.toRingHom
  have h₃ := LinearMap.finrank_le_finrank_of_injective (f := Φ.toLinearMap) hΦ
  rw [h₂, Module.finrank_linearMap, ← sq] at h₃
  have h₄ : n ≤ finrank K W := (Nat.pow_le_pow_iff_left two_ne_zero).1 h₃
  have h₅ := W.finrank_le
  have hn' : finrank K V = n := le_antisymm hn (h₄.trans h₅)
  have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨eq_top_iff.2 fun g _ => ?_, hn'⟩
  have hsurj : Function.Surjective Φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [h₂, Module.finrank_linearMap, ← sq, hWtop, finrank_top, hn'])).1 hΦ
  obtain ⟨t, ht⟩ := hsurj (g.restrict (p := W) (q := W) fun w _ => hWtop ▸ trivial)
  have key (t : K ⊗[Subring.center A] A) :
      ∃ g ∈ Submodule.span K (Set.range ρ), ∀ w : W, (Φ t w : V) = g w := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | tmul x a =>
      refine ⟨x • ρ a, Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩), fun w => ?_⟩
      have h₇ : Φ (x ⊗ₜ a) = x • σ a :=
        (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def x (σ a)).symm
      rw [h₇]
      rfl
    | add t t' h h' =>
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨g', hg', h'⟩ := h'
      exact ⟨g + g', add_mem hg hg', fun w => by simp [h, h']⟩
  obtain ⟨g', hg', h₆⟩ := key t
  convert hg'
  refine LinearMap.ext fun v => ?_
  rw [← h₆ ⟨v, hWtop ▸ trivial⟩]
  exact congrArg Subtype.val (LinearMap.congr_fun ht ⟨v, hWtop ▸ trivial⟩).symm

/-- **Small representations are onto.** -/
theorem span_range_eq_top
    (hA : ∀ (S : Type u) [CommRing S] [Nontrivial S] [Algebra (Subring.center A) S],
      IsUnit (algebraMap (Subring.center A) S z) → IsAzumaya S (S ⊗[Subring.center A] A) ∧
        finrank S (S ⊗[Subring.center A] A) = n ^ 2)
    [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (ρ : A →+* Module.End K V) (hρ : ∃ a, ∃ μ : K, μ ≠ 0 ∧ ∀ v, ρ (z * a) v = μ • v)
    (hn : finrank K V ≤ n) :
    Submodule.span K (Set.range ρ) = ⊤ ∧ finrank K V = n := by
  let L := AlgebraicClosure K
  let β : Module.End K V →ₐ[K] Module.End L (L ⊗[K] V) := Module.End.baseChangeHom K L V
  have hfin : finrank L (L ⊗[K] V) = finrank K V := finrank_baseChange
  have : Nontrivial (L ⊗[K] V) := nontrivial_of_finrank_pos (R := L) (hfin ▸ finrank_pos)
  obtain ⟨a, μ, hμ, ha⟩ := hρ
  obtain ⟨h₁, h₂⟩ := span_range_eq_top_of_isAlgClosed hA (β.toRingHom.comp ρ)
    ⟨a, algebraMap K L μ, by simpa, fun v => by
      have h₃ : ρ (z * a) = algebraMap K _ μ := LinearMap.ext ha
      change β (ρ (z * a)) v = _
      rw [h₃, AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul]⟩ (hfin.trans_le hn)
  refine ⟨?_, hfin ▸ h₂⟩
  let E := Submodule.span K (Set.range ρ)
  let b := Module.finBasis K E
  have h₄ : Submodule.span L (Set.range fun i => β (b i)) = ⊤ := by
    refine eq_top_iff.2 (h₁.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    have h₅ : (β.toRingHom.comp ρ) a = β (b.equivFun.symm (b.equivFun
        ⟨ρ a, Submodule.subset_span ⟨a, rfl⟩⟩)) := by
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [SetLike.mem_coe, h₅, b.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Submodule.coe_smul, map_smul, ← algebraMap_smul L]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h₅ := finrank_range_le_card (R := L) fun i => β (b i)
  rw [Set.finrank, h₄, finrank_top, Module.finrank_linearMap, Fintype.card_fin, hfin,
    ← Module.finrank_linearMap] at h₅
  exact Submodule.eq_top_of_finrank_eq (le_antisymm E.finrank_le h₅)

end FurtherNotions.TorusCentre
