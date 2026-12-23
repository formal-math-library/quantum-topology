import Canon.Lemmas.Braid.Perm
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# Subrepresentations and the permutation representations of the braid groups

General facts on subrepresentations along equivalences of representations, and the family of
representations of the braid groups `B_n` on `ℂ^n` that permute the coordinates. The vectors
with coordinate sum zero form a subrepresentation, which is irreducible for `n ≥ 2`, has
dimension at least `n - 1` and finite image.

Nothing here mentions density; these are the representation-theoretic inputs of the tests of
braiding universality.
-/

namespace JonesRep

open Representation

section Subrepresentations

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {V' : Type*} [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ G V} {σ : Representation ℂ G V'}

/-- A subrepresentation whose underlying subspace is the whole space is equivalent to the
representation itself. -/
def equivOfToSubmoduleEqTop (W : Subrepresentation ρ) (h : W.toSubmodule = ⊤) :
    W.toRepresentation.Equiv ρ :=
  Representation.Equiv.mk (LinearEquiv.ofTop W.toSubmodule h) fun _ => rfl

/-- The image of a subrepresentation under an equivalence of representations. -/
def mapSubrepresentation (φ : ρ.Equiv σ) (W : Subrepresentation ρ) : Subrepresentation σ where
  toSubmodule := W.toSubmodule.map φ.toLinearEquiv.toLinearMap
  apply_mem_toSubmodule g v := by
    rintro ⟨w, hw, rfl⟩
    refine ⟨ρ g w, W.apply_mem_toSubmodule g hw, ?_⟩
    exact LinearMap.congr_fun (φ.isIntertwining' g) w

/-- An irreducible subrepresentation is not zero. -/
theorem toSubmodule_ne_bot_of_isIrreducible (W : Subrepresentation ρ)
    (hW : W.toRepresentation.IsIrreducible) : W.toSubmodule ≠ ⊥ := by
  intro h
  obtain ⟨S, T, hST⟩ := hW.toNontrivial.exists_pair_ne
  apply hST
  apply Subrepresentation.toSubmodule_injective
  have : Subsingleton ↥W.toSubmodule := by
    rw [h]
    infer_instance
  exact Subsingleton.elim _ _

/-- The correspondence of subrepresentations along an equivalence of representations. -/
def subrepresentationOrderIso (φ : ρ.Equiv σ) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun := mapSubrepresentation φ
  invFun := mapSubrepresentation φ.symm
  left_inv W := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have : φ.symm.toLinearEquiv.toLinearMap (φ.toLinearEquiv.toLinearMap w) = w :=
        φ.symm_apply_apply w
      rw [this]
      exact hw
    · intro hv
      exact ⟨φ v, ⟨v, hv, rfl⟩, φ.symm_apply_apply v⟩
  right_inv W := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have : φ.toLinearEquiv.toLinearMap (φ.symm.toLinearEquiv.toLinearMap w) = w :=
        φ.apply_symm_apply w
      rw [this]
      exact hw
    · intro hv
      exact ⟨φ.symm v, ⟨v, hv, rfl⟩, φ.apply_symm_apply v⟩
  map_rel_iff' := by
    intro W₁ W₂
    exact Submodule.map_le_map_iff_of_injective φ.toLinearEquiv.injective _ _

/-- Irreducibility passes along an equivalence of representations. -/
theorem isIrreducible_of_equiv (φ : ρ.Equiv σ) (h : ρ.IsIrreducible) : σ.IsIrreducible :=
  (OrderIso.isSimpleOrder_iff (subrepresentationOrderIso φ)).mp h

/-- A subrepresentation is equivalent to its image under an equivalence of representations. -/
def equivMapSubrepresentation (φ : ρ.Equiv σ) (W : Subrepresentation ρ) :
    W.toRepresentation.Equiv (mapSubrepresentation φ W).toRepresentation :=
  Representation.Equiv.mk (φ.toLinearEquiv.submoduleMap W.toSubmodule) fun g => by
    ext v
    exact LinearMap.congr_fun (φ.isIntertwining' g) v

/-- An injective intertwining map identifies its source with its range. -/
noncomputable def equivRangeOfInjective (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ρ.Equiv f.range.toRepresentation :=
  Representation.Equiv.mk (LinearEquiv.ofInjective f.toLinearMap hf) fun g => by
    ext v
    exact LinearMap.congr_fun (f.isIntertwining' g) v

/-- An irreducible subrepresentation of a representation on which every element acts as the
identity is a line. -/
theorem finrank_eq_one_of_isIrreducible_of_forall_eq_id (hρ : ∀ g, ρ g = LinearMap.id)
    (W : Subrepresentation ρ) (hW : W.toRepresentation.IsIrreducible) :
    Module.finrank ℂ W.toSubmodule = 1 := by
  have hne := toSubmodule_ne_bot_of_isIrreducible W hW
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
  let S : Subrepresentation W.toRepresentation :=
    { toSubmodule := Submodule.span ℂ {(⟨w, hw⟩ : W.toSubmodule)}
      apply_mem_toSubmodule := fun g v hv => by
        have : W.toRepresentation g v = v := by
          apply Subtype.ext
          change ρ g v = v
          rw [hρ g]
          rfl
        rw [this]
        exact hv }
  have hS : S = ⊤ := by
    rcases hW.eq_bot_or_eq_top S with h | h
    · exfalso
      have h1 : (⟨w, hw⟩ : W.toSubmodule) ∈ S.toSubmodule := Submodule.mem_span_singleton_self _
      rw [h] at h1
      exact hw0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h1))
    · exact h
  have hspan : Submodule.span ℂ {(⟨w, hw⟩ : W.toSubmodule)} = ⊤ :=
    congrArg Subrepresentation.toSubmodule hS
  have hw0' : (⟨w, hw⟩ : W.toSubmodule) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  exact finrank_eq_one _ hw0' fun v => Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top)

end Subrepresentations

section PermRep

open Braid

/-- The braid group `B_n` acting on `ℂ^n` by permuting the coordinates: a braid with
permutation `π` sends a vector `f` to `f ∘ π⁻¹`. -/
noncomputable def permRep (n : ℕ) : Representation ℂ (BraidGroup n) (Fin n → ℂ) where
  toFun b := LinearMap.funLeft ℂ ℂ ⇑(BraidGroup.toPerm n b)⁻¹
  map_one' := by
    ext f i
    simp
  map_mul' b c := by
    ext f i
    simp [mul_inv_rev]

/-- The coordinates of the image of a vector under the permutation representation. -/
theorem permRep_apply (n : ℕ) (b : BraidGroup n) (f : Fin n → ℂ) (i : Fin n) :
    permRep n b f i = f ((BraidGroup.toPerm n b)⁻¹ i) :=
  rfl

/-- The vectors with coordinate sum zero, as a subrepresentation of the permutation
representation. -/
noncomputable def sumZero (n : ℕ) : Subrepresentation (permRep n) where
  toSubmodule :=
    { carrier := {f | ∑ i, f i = 0}
      add_mem' := fun {f g} hf hg => by
        change ∑ i, (f i + g i) = 0
        rw [Finset.sum_add_distrib, show ∑ i, f i = 0 from hf, show ∑ i, g i = 0 from hg,
          add_zero]
      zero_mem' := by simp
      smul_mem' := fun c f hf => by
        change ∑ i, c * f i = 0
        rw [← Finset.mul_sum, show ∑ i, f i = 0 from hf, mul_zero] }
  apply_mem_toSubmodule b f hf := by
    change ∑ i, f ((BraidGroup.toPerm n b)⁻¹ i) = 0
    rw [Equiv.sum_comp (BraidGroup.toPerm n b)⁻¹ f]
    exact hf

/-- Membership in the subrepresentation of vectors with coordinate sum zero. -/
theorem mem_sumZero_iff {n : ℕ} {f : Fin n → ℂ} :
    f ∈ (sumZero n).toSubmodule ↔ ∑ i, f i = 0 :=
  Iff.rfl

/-- The difference of two coordinate vectors has coordinate sum zero. -/
theorem single_sub_single_mem_sumZero {n : ℕ} (k l : Fin n) :
    (Pi.single k 1 - Pi.single l 1 : Fin n → ℂ) ∈ (sumZero n).toSubmodule := by
  rw [mem_sumZero_iff]
  simp [Finset.sum_sub_distrib]

/-- A subspace of `ℂ^n` that is stable under the permutation representation and contains a
vector with two different coordinates contains all differences of two coordinate vectors. -/
theorem single_sub_single_mem_of_invariant {n : ℕ} (U : Submodule ℂ (Fin n → ℂ))
    (hU : ∀ b, ∀ f ∈ U, permRep n b f ∈ U) {v : Fin n → ℂ} (hv : v ∈ U) {i j : Fin n}
    (hij : v i ≠ v j) (k l : Fin n) (hkl : k ≠ l) :
    (Pi.single k 1 - Pi.single l 1 : Fin n → ℂ) ∈ U := by
  have hne : i ≠ j := fun h => hij (h ▸ rfl)
  -- the difference of the coordinate vectors at `i` and `j`
  have h1 : (Pi.single i 1 - Pi.single j 1 : Fin n → ℂ) ∈ U := by
    obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n (Equiv.swap i j)
    have h2 : v - permRep n b v ∈ U := U.sub_mem hv (hU b v hv)
    have h3 : v - permRep n b v = (v i - v j) • (Pi.single i 1 - Pi.single j 1 : Fin n → ℂ) := by
      ext x
      rw [Pi.sub_apply, permRep_apply, hb, Equiv.swap_inv, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      by_cases hxi : x = i
      · subst hxi
        simp [hne]
      · by_cases hxj : x = j
        · subst hxj
          simp [hne.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
          simp [hxi, hxj]
    rw [h3] at h2
    have h4 := U.smul_mem (v i - v j)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hij), one_smul] at h4
  -- move it to `k` and `l` by a permutation
  have hjk : Equiv.swap i k j ≠ k := by
    intro h
    have := (Equiv.swap i k).injective (h.trans (Equiv.swap_apply_left i k).symm)
    exact hne this.symm
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n
    (Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k)
  have h5 := hU b _ h1
  have h6 : permRep n b (Pi.single i 1 - Pi.single j 1 : Fin n → ℂ) =
      Pi.single k 1 - Pi.single l 1 := by
    have hi : BraidGroup.toPerm n b i = k := by
      rw [hb, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hjk.symm hkl]
    have hj : BraidGroup.toPerm n b j = l := by
      rw [hb, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    ext x
    have e1 : ((BraidGroup.toPerm n b)⁻¹ x = i) = (x = k) := by
      rw [Equiv.Perm.inv_eq_iff_eq, hi]
    have e2 : ((BraidGroup.toPerm n b)⁻¹ x = j) = (x = l) := by
      rw [Equiv.Perm.inv_eq_iff_eq, hj]
    rw [permRep_apply, Pi.sub_apply, Pi.sub_apply, Pi.single_apply, Pi.single_apply,
      Pi.single_apply, Pi.single_apply]
    simp only [e1, e2]
  rwa [h6] at h5

/-- The subrepresentation of vectors with coordinate sum zero is irreducible for `n ≥ 2`. -/
theorem isIrreducible_sumZero {n : ℕ} (hn : 2 ≤ n) :
    (sumZero n).toRepresentation.IsIrreducible := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    rw [Ne, Fin.ext_iff]
    simp
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · -- the space is not zero
    have h1 : (⟨_, single_sub_single_mem_sumZero ⟨0, by omega⟩ ⟨1, by omega⟩⟩ :
        (sumZero n).toSubmodule) ∈ (⊤ : Subrepresentation (sumZero n).toRepresentation) :=
      Submodule.mem_top
    rw [← h] at h1
    have h2 := congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h1)
    have h3 := congrFun h2 ⟨0, by omega⟩
    simp [h01] at h3
  · by_cases hbot : U.toSubmodule = ⊥
    · left
      exact Subrepresentation.toSubmodule_injective hbot
    · right
      apply Subrepresentation.toSubmodule_injective
      change U.toSubmodule = ⊤
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hbot
      -- the image of `U` in `ℂ^n`
      have hU' : ∀ b, ∀ f ∈ U.toSubmodule.map (sumZero n).toSubmodule.subtype,
          permRep n b f ∈ U.toSubmodule.map (sumZero n).toSubmodule.subtype := by
        rintro b _ ⟨w, hw, rfl⟩
        exact ⟨_, U.apply_mem_toSubmodule b hw, rfl⟩
      have hv' : (v : Fin n → ℂ) ∈ U.toSubmodule.map (sumZero n).toSubmodule.subtype :=
        ⟨v, hv, rfl⟩
      -- a nonzero vector with coordinate sum zero has two different coordinates
      have hij : ∃ i j, (v : Fin n → ℂ) i ≠ (v : Fin n → ℂ) j := by
        by_contra hcon
        push Not at hcon
        apply hv0
        apply Subtype.ext
        have hsum : ∑ i, (v : Fin n → ℂ) i = 0 := v.2
        have hconst : ∀ i, (v : Fin n → ℂ) i = (v : Fin n → ℂ) ⟨0, by omega⟩ :=
          fun i => hcon i _
        rw [Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
        have hn0 : (n : ℂ) ≠ 0 := by
          exact_mod_cast (by omega : n ≠ 0)
        have h0 := (mul_eq_zero.1 hsum).resolve_left hn0
        funext i
        rw [hconst i, h0]
        rfl
      obtain ⟨i, j, hij⟩ := hij
      have hall := single_sub_single_mem_of_invariant _ hU' hv' hij
      rw [eq_top_iff]
      rintro w -
      -- every vector with coordinate sum zero is a combination of differences
      have hw : (w : Fin n → ℂ) = ∑ k, (w : Fin n → ℂ) k •
          (Pi.single k 1 - Pi.single ⟨0, by omega⟩ 1 : Fin n → ℂ) := by
        have hsum : ∑ i, (w : Fin n → ℂ) i = 0 := w.2
        ext x
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        by_cases hx : x = ⟨0, by omega⟩ <;> simp [hx, hsum]
      have hmem : (w : Fin n → ℂ) ∈ U.toSubmodule.map (sumZero n).toSubmodule.subtype := by
        rw [hw]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        by_cases hk : k = ⟨0, by omega⟩
        · rw [hk, sub_self]
          exact Submodule.zero_mem _
        · exact hall k _ hk
      obtain ⟨w', hw', hww'⟩ := hmem
      have : w' = w := Subtype.ext hww'
      rwa [this] at hw'

/-- The space of vectors of `ℂ^n` with coordinate sum zero has dimension at least `n - 1`. -/
theorem le_finrank_sumZero (n : ℕ) : n - 1 ≤ Module.finrank ℂ (sumZero n).toSubmodule := by
  let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ i, LinearMap.proj i
  have hker : (sumZero n).toSubmodule = LinearMap.ker φ := by
    ext f
    rw [mem_sumZero_iff, LinearMap.mem_ker]
    simp [φ]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  rw [Module.finrank_pi, Fintype.card_fin] at h1
  rw [hker]
  omega

/-- The permutation representation has finite image on the vectors with coordinate sum
zero. -/
theorem finite_range_sumZero (n : ℕ) : (Set.range (sumZero n).toRepresentation).Finite := by
  have hsurj := BraidGroup.toPerm_surjective n
  refine (Set.finite_range fun π : Equiv.Perm (Fin n) =>
    (sumZero n).toRepresentation (Function.surjInv hsurj π)).subset ?_
  rintro _ ⟨b, rfl⟩
  refine ⟨BraidGroup.toPerm n b, ?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext i
  change permRep n _ v i = permRep n b v i
  rw [permRep_apply, permRep_apply, Function.surjInv_eq hsurj]

end PermRep

end JonesRep
