/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.UniversalInclusion
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulExtension

/-!
# The push-forward from a parabolic subgroup, as exterior powers

The entries of `g` below the diagonal blocks are added to the equations one at a time.  In the end a
factorization `M` on the points where they vanish becomes the exterior powers with values in `M`, on
one generator `θ_lk` for each of these entries `g_lk`.

## Main results

* `FurtherTheory.exists_pushForward`: the push-forward of a factorization.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

section Whole

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z₀ S : BorelSpace G R₀ n ℓ}
  {F₀ : Z₀.Point → ℂ} {M : MixedFactorization Z₀ F₀} {ι : Type} [Fintype ι]
  {χ : ι → EquivGroup G n ℓ →* ℂˣ} {F : S.Point → ℂ}

/-- Nothing changes under the identification with the space of all points. -/
def KoszulExtension.whole {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)]
    (hV : ∀ z, z ∈ V) {N : MixedFactorization (S.restrictSpace V) fun z => F z.1}
    {i : Z₀.Point → (S.restrictSpace V).Point} {g : ι → (S.restrictSpace V).Point → ℂ}
    (P : KoszulExtension M i g χ N) :
    KoszulExtension M (fun z => (i z).1) (fun k z => g k ⟨z, hV z⟩) χ
      ((toWhole S hV).pullbackObj N) :=
  have hr : ∀ h, N.rep (restrictHom G n (toWhole S hV).copies h) = N.rep h := fun h =>
    congrArg N.rep (restrictHom_copies (toWhole S hV) h)
  have hd : ∀ T z, (toWhole S hV).comap N.diff T z = N.diff T ⟨z, hV z⟩ :=
    comap_apply (toWhole S hV) N.diff
  have hm : ∀ T z k, ∀ v ∈ degreeLT P.pair k, N.diff T ⟨z, hV z⟩ v - raiseField
      (S := S) P.pair (fun k z => g k ⟨z, hV z⟩) T z v ∈ degreeLT P.pair k := fun T z k v hv => by
    have h := P.diff_mem T ⟨z, hV z⟩ k v hv
    by_cases hT : T = ∅
    · subst hT
      simpa only [raiseField, Forms.single_apply_self] using h
    · simp only [raiseField, Forms.single_apply_ne hT] at h ⊢
      exact h
  { pair := P.pair
    pair_pair := P.pair_pair
    rep_pair := fun h u v => (congrArg (· (P.pair u v)) (hr h)).trans ((P.rep_pair h u v).trans
      (congrArg (fun k : N.carrier →ₗ[ℂ] N.carrier => P.pair _ (k v)) (hr h).symm))
    sign_pair := P.sign_pair
    vac := P.vac
    vac_injective := P.vac_injective
    range_vac := P.range_vac
    rep_vac := fun h v => (congrArg (· (P.vac v)) (hr h)).trans (P.rep_vac h v)
    sign_vac := P.sign_vac
    diff_vac := fun T z v => (congrArg (· (P.vac v)) (hd T (i z).1)).trans (P.diff_vac T z v)
    diff_mem := fun T z k v hv => (congrArg (fun k : N.carrier →ₗ[ℂ] N.carrier => k v -
      raiseField (S := S) P.pair (fun k z => g k ⟨z, hV z⟩) T z v) (hd T z)).symm ▸
        hm T z k v hv
    diff_pair := fun z x k v hv => (congrArg (fun k : N.carrier →ₗ[ℂ] N.carrier =>
      k (P.pair (x, 0) v) + P.pair (x, 0) (k v)) (hd ∅ z)).symm ▸ P.diff_pair ⟨z, hV z⟩ x k v hv }

variable {Z : BorelSpace G R₀ n ℓ}

/-- The push-forward from the zeros of an equation has a universal inclusion. -/
theorem KoszulExtension.exists_push_vac (E : Equation Z S)
    {N : MixedFactorization Z fun z => F (E.toFun z)} {i : Z₀.Point → Z.Point}
    {g : ι → Z.Point → ℂ} (P : KoszulExtension M i g χ N) (hg : ∀ k, g k ∈ Z.ring)
    (hχ : ∀ k, (fun h => (χ k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    ∃ p, (P.push E hg hχ hF hF').vac = p ∘ₗ P.vac ∧ IsUniversalInclusion E.incl N _ p :=
  ⟨_, rfl, isUniversalInclusion_koszulInr E N hF hF'⟩

end Whole

variable {n : ℕ}

/-- The weight of the generator of the Koszul complex for an entry of `g` below the diagonal. -/
def lowerTwist (a : Root n 1) : EquivGroup Unit n 2 →* ℂˣ where
  toFun h := lowerCharacter a h * h.2.2.2⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem lowerTwist_mem (a : Root n 1) :
    (fun h => (lowerTwist a h : ℂ)) ∈ equivGroupRing unitFunctions n 2 := by
  have h : ∀ h, (lowerTwist a h : ℂ) = lowerCharacter a h * ((h.2.2.2⁻¹ : ℂˣ) : ℂ) := fun h => rfl
  simp only [h, Units.val_inv_eq_inv_val]
  exact mul_mem (lowerCharacter_mem a) (Algebra.subset_adjoin (Or.inr (by simp)))

variable {F : (reducedSpace n).Point → ℂ} (hF : F ∈ (reducedSpace n).ring)
  (hF' : ∀ (h : EquivGroup Unit n 2) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
include hF hF'

/-- A factorization where some entries vanish has a universal inclusion in the restriction of its
push-forward, which adds a generator for each of these entries to the exterior powers. -/
theorem exists_universalExtension (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup Unit n 2) (reducedSpace n).Point}
    [Fact ((reducedSpace n).IsClosedLocus V)] (hV : V = lowerLocus A hA)
    {Z₀ : BorelSpace Unit unitFunctions n 2} {F₀ : Z₀.Point → ℂ} {M : MixedFactorization Z₀ F₀}
    {i : Z₀.Point → ((reducedSpace n).restrictSpace V).Point} {ι : Type} [Fintype ι]
    {e : ι → Root n 1} (he : Function.Injective e) (he' : ∀ k, e k ∉ A)
    {N : MixedFactorization ((reducedSpace n).restrictSpace V) fun z => F z.1}
    {g : ι → ((reducedSpace n).restrictSpace V).Point → ℂ}
    (hg : ∀ k, g k = fun z => lowerG (e k) z.1)
    {χ : ι → EquivGroup Unit n 2 →* ℂˣ} (hχ : ∀ k, χ k = lowerTwist (e k))
    (P : KoszulExtension M i g χ N)
    (hind : LinearIndependent ℂ
      fun k (z : ((reducedSpace n).restrictSpace V).Point) => lowerG (e k) z.1) :
    ∃ (K : MixedFactorization (reducedSpace n) F) (κ : Type) (_ : Fintype κ) (d : κ → Root n 1)
      (Q : KoszulExtension M (fun z => (i z).1) (fun k => lowerG (d k))
        (fun k => lowerTwist (d k)) K) (j : N.carrier →ₗ[ℂ] K.carrier),
      Function.Injective d ∧ (∀ b, b ∈ Set.range d ↔ b ∈ Set.range e ∨ b ∈ A) ∧
      Q.vac = j ∘ₗ P.vac ∧ IsUniversalInclusion ((reducedSpace n).inclusion V) N K j := by
  induction A using Finset.strongInduction generalizing V ι with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ lowerLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      obtain rfl : g = fun k z => lowerG (e k) z.1 := funext hg
      obtain rfl : χ = fun k => lowerTwist (e k) := funext hχ
      exact ⟨(toWhole (reducedSpace n) hV).pullbackObj N, ι, _, e, KoszulExtension.whole hV P,
        LinearMap.id, he, fun b => by simp, rfl, isUniversalInclusion_whole hV N⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let S := lowerSpace (A.erase a) hB
      let j := (reducedSpace n).inclusion (lowerLocus (A.erase a) hB)
      have hi : ∀ b ∈ S.ring, (fun z => b (lowerIncl A hA hB z)) ∈ (lowerSpace A hA).ring := by
        rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
      let f : ι → (reducedSpace n).ring := fun k => ⟨lowerG (e k), g_mem_reducedRing _ _⟩
      let f' : ι → S.ring := fun k => ⟨_, j.regular _ (f k).2⟩
      have hind' : LinearIndependent ℂ fun k =>
          (⟨_, hi _ (f' k).2⟩ : (lowerSpace A hA).ring) :=
        LinearIndependent.of_comp (lowerSpace A hA).ring.val.toLinearMap hind
      obtain ⟨lift, h₁, h₂, h₃⟩ := exists_equivariantLift (lowerIncl A hA hB) hi
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) f'
        (fun k => ⟨_, fun s z => hasWeight_lowerG (e k) s z.1⟩) hind'
      let E := lowerStep ha hB lift h₁ h₂
      have hF₁ : (fun z : S.Point => F z.1) ∈ S.ring := ⟨_, hF, rfl⟩
      have hF₂ : ∀ (h : EquivGroup Unit n 2) (z : S.Point),
          F (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * F z.1 := fun h z => hF' h z.1
      have hgr : ∀ k, g k ∈ (lowerSpace A hA).ring := fun k => by
        rw [hg]
        exact ⟨_, g_mem_reducedRing _ _, rfl⟩
      let Q := P.push E hgr (fun k => by
        rw [hχ]
        exact lowerTwist_mem _) hF₁ hF₂
      have hae : ∀ k, e k ≠ a := fun k h => he' k (h ▸ ha)
      obtain ⟨K, κ, hκ, d, R, q, hd, hd', hR, hq⟩ := ih _ (Finset.erase_ssubset ha) hB rfl
        (e := fun k : Option ι => k.elim a e)
        (by
          rintro (_ | k) (_ | l) h
          · rfl
          · exact absurd h.symm (hae l)
          · exact absurd h (hae k)
          · exact congrArg some (he h))
        (by
          rintro (_ | k)
          · exact Finset.notMem_erase a A
          · exact fun h => he' k (Finset.mem_of_mem_erase h))
        (by
          rintro (_ | k)
          · rfl
          · exact (congrArg (fun b => (lift b).1) (Subtype.ext (hg k))).trans
              (congrArg Subtype.val (h₃ k)))
        (by
          rintro (_ | k)
          · rfl
          · exact hχ k) Q
        (by
          convert linearIndependent_lowerG ha hB (f := f) hind using 2 with k
          cases k <;> rfl)
      obtain ⟨p, hp, hc⟩ := P.exists_push_vac E hgr (fun k => by
        rw [hχ]
        exact lowerTwist_mem _) hF₁ hF₂
      have hqp : IsUniversalInclusion (E.incl.comp j) N K (q ∘ₗ p) :=
        IsUniversalInclusion.comp (F := F) hc hq
      refine ⟨K, κ, hκ, d, R, q ∘ₗ p, hd, fun b => ?_, hR.trans (congrArg (q ∘ₗ ·) hp), hqp⟩
      have h : a = b → b ∈ A := fun h => h ▸ ha
      simp only [hd', Set.mem_range, Option.exists, Option.elim, Finset.mem_erase, ne_eq,
        eq_comm (a := b) (b := a)]
      tauto

/-- A factorization on the points with `g` in a parabolic subgroup has a push-forward: the product
of an extension and the Koszul complex of the entries of `g` below the diagonal blocks.  It is
included in the restriction of the push-forward by `v ↦ 1 ⊗ v`.  Every map from it to a restriction
comes from exactly one map from the push-forward, up to homotopy. -/
theorem exists_universalPushForward {b : Fin n → ℕ} (hb : Monotone b)
    (M : MixedFactorization (parabolicSpace b hb) fun z => F ((parabolicInclusion b hb).toFun z)) :
    ∃ (K : MixedFactorization (reducedSpace n) F)
      (gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier),
      IsPushForward (parabolicInclusion b hb).toFun (fun k => lowerG k.1) (fun k => lowerTwist k.1)
        gens ∧
      ∃ u : M ⟶ (parabolicInclusion b hb).pullbackObj K,
        (u.field = Forms.single ∅ fun _ => gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) ∧
        ∀ N : LargeHomotopyCategory (split := false) (reducedSpace n) F,
          Function.Bijective fun f : (CategoryTheory.Quotient.functor _).obj K ⟶ N =>
            (CategoryTheory.Quotient.functor _).map u ≫
              (parabolicInclusion b hb).pullbackHomotopy.map f := by
  obtain ⟨K, κ, _, d, Q, j, hd, hd', hj, hu⟩ := exists_universalExtension hF hF' (outerRoots b)
    (isWideClosed_outerRoots hb) (lowerLocus_outerRoots hb).symm (e := Empty.elim)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (KoszulExtension.refl M (fun k => k.elim) fun k => k.elim) linearIndependent_empty_type
  have hr : ∀ k, k ∈ Set.range d ↔ k ∈ outerRoots b := fun k => by simp [hd']
  let e : outerRoots b ≃ κ :=
    ((Equiv.ofInjective d hd).trans (Equiv.subtypeEquivRight hr)).symm
  have he : ∀ k, d (e k) = k.1 := fun k => congrArg Subtype.val (e.symm_apply_apply k)
  obtain ⟨gens, h₁, h⟩ := (Q.reindex e).exists_exterior
  simp only [he] at h
  obtain ⟨u, hu⟩ := hu
  refine ⟨K, gens, h, u.hom, congrArg (fun j => Forms.single ∅ fun _ => j) ?_, hu⟩
  exact LinearMap.ext fun v => ((h₁ v).trans (LinearMap.congr_fun hj v)).symm

end FurtherTheory
