/-
Resolutions by ideals of idempotents bound projective dimensions.
-/
import Canon.Lemmas.FloerLinks.Homology.IdemResolution
import Canon.Lemmas.FloerLinks.Webster.MinusculeGlobalDimension
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Projective dimension from resolutions by ideals of idempotents

A resolution over the opposite algebra is one by left ideals `T e s`, so the cyclic module it
resolves has projective dimension at most one more than its length. A module split by finitely
many orthogonal projections has the projective dimension of the summands.

## Main results

* `FloerLinks.IdemResolution.hasProjectiveDimensionLT`
* `FloerLinks.hasProjectiveDimensionLT_of_projections`
-/

noncomputable section

open CategoryTheory MulOpposite Matrix

namespace FloerLinks

universe u v w

open FloerLinks.Webster

variable {T : Type v} [Ring T]

/-- A module with orthogonal projections of sum one has the projective dimension of their
images. -/
theorem hasProjectiveDimensionLT_of_projections {ι : Type w} [Fintype ι] {M : Type v}
    [AddCommGroup M] [Module T M] (p : ι → M →ₗ[T] M) (hp : ∀ i x, p i (p i x) = p i x)
    (horth : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0) (hsum : ∀ x, ∑ i, p i x = x) (n : ℕ)
    (h : ∀ i, HasProjectiveDimensionLT (ModuleCat.of T (LinearMap.range (p i))) n) :
    HasProjectiveDimensionLT (ModuleCat.of T M) n := by
  classical
  have key : ∀ s : Finset ι,
      HasProjectiveDimensionLT (ModuleCat.of T (LinearMap.range (∑ i ∈ s, p i))) n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Subsingleton (LinearMap.range (∑ i ∈ (∅ : Finset ι), p i)) := ⟨fun a b => by
        obtain ⟨x, hx⟩ := a.2
        obtain ⟨y, hy⟩ := b.2
        exact Subtype.ext (by rw [← hx, ← hy]; simp)⟩
      exact hasProjectiveDimensionLT_of_subsingleton _ n
    | @insert w s hw ih =>
      set q := ∑ i ∈ insert w s, p i with hq
      have hqw : ∀ x, p w (q x) = p w x := fun x => by
        rw [hq, LinearMap.sum_apply, map_sum, Finset.sum_eq_single w
          (fun j _ hj => horth w j hj.symm x) fun h => absurd (Finset.mem_insert_self w s) h, hp]
      let g : LinearMap.range q →ₗ[T] LinearMap.range (p w) :=
        ((p w).comp (LinearMap.range q).subtype).codRestrict _ fun x => ⟨x.1, rfl⟩
      have hg : Function.Surjective g := fun y => by
        obtain ⟨x, hx⟩ := y.2
        exact ⟨⟨q x, x, rfl⟩, Subtype.ext ((hqw x).trans hx)⟩
      have hs : ∀ x, p w ((∑ i ∈ s, p i) x) = 0 := fun x => by
        rw [LinearMap.sum_apply, map_sum]
        exact Finset.sum_eq_zero fun j hj => horth w j (fun h => hw (h ▸ hj)) x
      have hss : ∀ x, q ((∑ i ∈ s, p i) x) = (∑ i ∈ s, p i) x := fun x => by
        rw [hq, Finset.sum_insert hw, LinearMap.add_apply, hs, zero_add, LinearMap.sum_apply,
          LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm x)
          fun h => absurd hi h, hp]
      have hmem : ∀ y ∈ LinearMap.range (∑ i ∈ s, p i), y ∈ LinearMap.range q := by
        rintro _ ⟨x, rfl⟩
        exact ⟨_, hss x⟩
      have hzero : ∀ y : LinearMap.range (∑ i ∈ s, p i), g ⟨y.1, hmem _ y.2⟩ = 0 := fun y =>
        Subtype.ext (by
          obtain ⟨_, x, rfl⟩ := y
          exact hs x)
      let e₀ : LinearMap.range (∑ i ∈ s, p i) →ₗ[T] LinearMap.ker g :=
        { toFun := fun y => ⟨⟨y.1, hmem _ y.2⟩, hzero y⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let e := LinearEquiv.ofBijective e₀
        ⟨fun a b hab => Subtype.ext (congrArg (fun t => t.1.1) hab), fun t => by
          obtain ⟨⟨_, x, rfl⟩, ht⟩ := t
          have h0 : p w (q x) = 0 := congrArg Subtype.val ht
          rw [hqw] at h0
          refine ⟨⟨q x, x, ?_⟩, Subtype.ext (Subtype.ext rfl)⟩
          rw [hq, Finset.sum_insert hw, LinearMap.add_apply, h0, zero_add]⟩
      have hK : HasProjectiveDimensionLT (ModuleCat.of T (LinearMap.ker g)) n :=
        (Retract.ofIso e.symm.toModuleIso).hasProjectiveDimensionLT n
      exact hasProjectiveDimensionLT_of_submodule (LinearMap.ker g) n hK
        ((Retract.ofIso (g.quotKerEquivOfSurjective hg).toModuleIso).hasProjectiveDimensionLT n)
  have htop : LinearMap.range (∑ i, p i) = ⊤ :=
    LinearMap.range_eq_top.2 fun x => ⟨x, by rw [LinearMap.sum_apply, hsum]⟩
  exact (Retract.ofIso ((LinearEquiv.ofTop _ htop).symm).toModuleIso).hasProjectiveDimensionLT n

variable {k : Type u} [CommRing k] [Algebra k T] {σ : Type w} {e : σ → T}
  {deg : ℤ → Submodule k Tᵐᵒᵖ} {z : σ} {K : Set Tᵐᵒᵖ}

/-- The left ideals of the idempotents of a term, as one module. -/
def idemTerm {ι : Type} (e : σ → T) (s : ι → σ) : Submodule T (ι → T) where
  carrier := {v | ∀ b, v b * e (s b) = v b}
  add_mem' hv hw b := by simp [add_mul, hv b, hw b]
  zero_mem' b := by simp
  smul_mem' r v hv b := by simp [mul_assoc, hv b]

/-- The module of the left ideals of idempotents is projective. -/
theorem projective_idemTerm {ι : Type} [Finite ι] (he : ∀ s, e s * e s = e s) (s : ι → σ) :
    Module.Projective T (idemTerm e s) :=
  let proj : (ι → T) →ₗ[T] idemTerm e s :=
    { toFun := fun v => ⟨fun b => v b * e (s b), fun b => by simp [mul_assoc, he]⟩
      map_add' := fun v w => Subtype.ext (funext fun b => add_mul _ _ _)
      map_smul' := fun r v => Subtype.ext (funext fun b => mul_assoc _ _ _) }
  Module.Projective.of_split (idemTerm e s).subtype proj
    (LinearMap.ext fun v => Subtype.ext (funext fun b => v.2 b))

/-- **Projective dimension of a resolved cyclic module.** -/
theorem IdemResolution.hasProjectiveDimensionLT (R : IdemResolution (fun s => op (e s)) deg z K)
    (he : ∀ s, e s * e s = e s) {M : Type v} [AddCommGroup M] [Module T M] (f : T →ₗ[T] M)
    (hker : ∀ r, r * e z = r → (f r = 0 ↔ op r ∈ K))
    (hsurj : ∀ x, ∃ r, r * e z = r ∧ f r = x) :
    HasProjectiveDimensionLT (ModuleCat.of T M) (R.len + 2) := by
  let Dif : ∀ n, idemTerm e (R.seq (n + 1)) →ₗ[T] idemTerm e (R.seq n) := fun n =>
    { toFun := fun v => ⟨fun a => ∑ b, v.1 b * unop (R.d n a b), fun a => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc]
        exact congrArg (v.1 b * ·) (congrArg unop (R.left_d n a b))⟩
      map_add' := fun v w => Subtype.ext (funext fun a => by
        simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun r v => Subtype.ext (funext fun a => by
        simp [Finset.mul_sum, mul_assoc]) }
  have hop : ∀ {n} (v : idemTerm e (R.seq (n + 1))),
      R.d n *ᵥ (fun b => op (v.1 b)) = fun a => op ((Dif n v).1 a) := fun {n} v =>
    funext fun a => by
    show ∑ b, R.d n a b * op (v.1 b) = op (∑ b, v.1 b * unop (R.d n a b))
    rw [Finset.op_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [op_mul, op_unop]
  -- the images have finite projective dimension, from the last one down
  have key : ∀ j n, R.len ≤ n + j →
      HasProjectiveDimensionLT (ModuleCat.of T (LinearMap.range (Dif n))) (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro n hn
      have : IsEmpty (R.Term (n + 1)) := R.isEmpty (n + 1) (by omega)
      have : Subsingleton (LinearMap.range (Dif n)) := ⟨fun a b => by
        obtain ⟨x, hx⟩ := a.2
        obtain ⟨y, hy⟩ := b.2
        have : x = y := Subtype.ext (funext fun t => isEmptyElim t)
        exact Subtype.ext (by rw [← hx, ← hy, this])⟩
      exact hasProjectiveDimensionLT_of_subsingleton _ 1
    | succ j ih =>
      intro n hn
      have hker' : LinearMap.ker (Dif n).rangeRestrict = LinearMap.range (Dif (n + 1)) := by
        rw [LinearMap.ker_rangeRestrict]
        refine le_antisymm (fun v hv => ?_) ?_
        · have h0 : (Dif n v).1 = 0 := congrArg Subtype.val hv
          obtain ⟨w, hw, hwv⟩ := R.exact n (fun b => op (v.1 b))
            (fun b => by rw [← op_mul, v.2 b]) (by rw [hop, h0]; rfl)
          refine ⟨⟨fun b => unop (w b), fun b => congrArg unop (hw b)⟩,
            Subtype.ext (funext fun a => ?_)⟩
          exact op_injective ((congrFun (hop ⟨fun b => unop (w b), fun b => congrArg unop (hw b)⟩)
            a).symm.trans (congrFun hwv a))
        · rintro _ ⟨v, rfl⟩
          refine LinearMap.mem_ker.2 (Subtype.ext (funext fun a => op_injective ?_))
          rw [← congrFun (hop (Dif (n + 1) v)) a, ← hop, R.d_comp]
          rfl
      have := projective_idemTerm he (R.seq (n + 1))
      exact hasProjectiveDimensionLT_of_surjective (Dif n).rangeRestrict
        (Dif n).surjective_rangeRestrict (j + 1)
        (by rw [hker']; exact ih (n + 1) (by omega))
        (have : HasProjectiveDimensionLT (ModuleCat.of T (idemTerm e (R.seq (n + 1)))) 1 :=
          projective_iff_hasProjectiveDimensionLT_one.1
            ((IsProjective.iff_projective (R := T) _).1 inferInstance)
        hasProjectiveDimensionLT_of_ge _ 1 _ (by omega))
  have huniq : ∀ a : R.Term 0, R.seq 0 a = z := fun a => by rw [R.root_eq a, R.seq_root]
  let q : idemTerm e (R.seq 0) →ₗ[T] M :=
    f.comp ((LinearMap.proj R.root).comp (idemTerm e (R.seq 0)).subtype)
  have hq : Function.Surjective q := fun x => by
    obtain ⟨r, hr, hx⟩ := hsurj x
    exact ⟨⟨fun _ => r, fun a => by rw [huniq, hr]⟩, hx⟩
  have hker₀ : LinearMap.ker q = LinearMap.range (Dif 0) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    show f (v.1 R.root) = 0 ↔ _
    rw [hker _ ((congrArg (fun t => v.1 R.root * e t) (huniq R.root)).symm.trans (v.2 R.root)),
      R.mem_iff]
    constructor
    · rintro ⟨w, hw, hwv⟩
      refine ⟨⟨fun b => unop (w b), fun b => congrArg unop (hw b)⟩,
        Subtype.ext (funext fun a => ?_)⟩
      rw [R.root_eq a]
      exact op_injective ((congrFun (hop ⟨fun b => unop (w b), fun b => congrArg unop (hw b)⟩)
        R.root).symm.trans hwv)
    · rintro ⟨w, rfl⟩
      exact ⟨fun b => op (w.1 b), fun b => by rw [← op_mul, w.2 b], congrFun (hop w) R.root⟩
  have := projective_idemTerm he (R.seq 0)
  exact hasProjectiveDimensionLT_of_surjective q hq (R.len + 1)
    (by rw [hker₀]; exact key R.len 0 (by omega))
    (have : HasProjectiveDimensionLT (ModuleCat.of T (idemTerm e (R.seq 0))) 1 :=
      projective_iff_hasProjectiveDimensionLT_one.1
        ((IsProjective.iff_projective (R := T) _).1 inferInstance)
    hasProjectiveDimensionLT_of_ge _ 1 _ (by omega))

end FloerLinks

end
