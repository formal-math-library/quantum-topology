/-
Lemmas only: the dual of a highest weight module is spanned by words of lowering operators.
-/
import Canon.Lemmas.FloerLinks.Webster.LoweringSpan
import Canon.QuantumGroup.LusztigRepDual
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Nakayama

/-!
# Generation of a dual module by lowering operators

Let a highest weight vector of dominant weight generate a free module of finite rank, and let
the differences `q^n - 1`, `n ≠ 0`, be units in the ring `R`.  A linear form killed by the `E_i`
that takes the value `1` makes everything of the dual after extension of scalars to `R`: at each
residue field the vectors that its translates kill form a proper stable subspace, which is zero.

## Main result

* `FloerLinks.Webster.lowerSpan_dual_eq_top`.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {X : LusztigRep G k q}

/-- A linear form of a dual weight is multiplied by a scalar by the `K_μ` before it. -/
theorem comp_K {x : Λ} {g : Module.Dual k X.V} (hg : g ∈ X.dualWeight x) (μ : Λ →+ ℤ) :
    g ∘ₗ X.ρ (RestrictedUq.K G.latticeDatum k q μ) = ((q ^ (-μ) x : kˣ) : k) • g := by
  rw [← X.contragredient_K_apply (-μ) x g hg]
  refine LinearMap.ext fun v => ?_
  rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_K, MulOpposite.unop_op,
    neg_neg, LinearMap.comp_apply]

/-- `K_μ` and `K_(-μ)` are inverse. -/
theorem K_K_neg (μ : Λ →+ ℤ) :
    X.ρ (RestrictedUq.K G.latticeDatum k q μ) * X.ρ (RestrictedUq.K G.latticeDatum k q (-μ)) =
      1 := by
  rw [← map_mul, RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero, map_one]

variable [Module.Free k X.V] [Module.Finite k X.V] {x y : Λ} {v : X.V} {n : I → ℕ}
  {φ : Module.Dual k X.V} (hx : ∀ i, G.coroot i x = n i) (hv : v ∈ X.weight x)
  (hE : ∀ i, X.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0)
  (hgen : Function.Surjective fun a => X.ρ a v) (hφ : φ ∈ X.dualWeight y)
  (hφE : ∀ i, RestrictedUq.contragredient X.ρ (RestrictedUq.E G.latticeDatum k q i 1) φ = 0)
  (hφ1 : ∃ u, φ u = 1)

include hx hv hE hgen hφ hφE hφ1

/-- Over a field in which `q` is not a root of unity the translates of the form span the dual. -/
theorem span_range_baseChange_lowerWord_eq_top (L : Type*) [Field L] [Algebra k L] {qL : Lˣ}
    (hqL : (qL : L) = algebraMap k L q) (hq : ∀ m : ℕ, m ≠ 0 → qL ^ m ≠ 1) :
    Submodule.span L (Set.range fun w : List I =>
      Module.Dual.baseChange L (show Module.Dual k X.V from lowerWord X.dual w φ)) = ⊤ := by
  classical
  let g : List I → Module.Dual k X.V := fun w => lowerWord X.dual w φ
  have hg : ∀ w, g w ∈ X.dualWeight (y - (w.map G.root).sum) :=
    fun w => lowerWord_mem_weight (X := X.dual) hφ w
  let Z : Submodule L (L ⊗[k] X.V) := ⨅ w, LinearMap.ker (Module.Dual.baseChange L (g w))
  have hZ : ∀ z, z ∈ Z ↔ ∀ w, Module.Dual.baseChange L (g w) z = 0 := fun z => by
    simp [Z, Submodule.mem_iInf]
  have hcomp : ∀ (h : Module.Dual k X.V) (f : Module.End k X.V) (z : L ⊗[k] X.V),
      Module.Dual.baseChange L h (f.baseChange L z) = Module.Dual.baseChange L (h ∘ₗ f) z := by
    intro h f z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a u => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  have hsmul : ∀ (c : k) (h : Module.Dual k X.V) (z : L ⊗[k] X.V),
      Module.Dual.baseChange L (c • h) z = c • Module.Dual.baseChange L h z := fun c h z => by
    rw [map_smul, LinearMap.smul_apply]
  have hK : ∀ μ, ∀ z ∈ Z, (X.ρ (RestrictedUq.K G.latticeDatum k q μ)).baseChange L z ∈ Z := by
    intro μ z hz
    rw [hZ]
    intro w
    rw [hcomp, comp_K (hg w), hsmul, (hZ z).1 hz w, smul_zero]
  have hne : Z ≠ ⊤ := fun h => by
    obtain ⟨u, hu⟩ := hφ1
    have h1 := (hZ ((1 : L) ⊗ₜ[k] u)).1 (h ▸ Submodule.mem_top) []
    have h2 : g [] u = 1 := hu
    rw [Module.Dual.baseChange_apply_tmul, h2, one_smul] at h1
    exact one_ne_zero h1
  have hLR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap k L (((q ^ m : kˣ) : k) - 1)) := fun m hm => by
    rw [isUnit_iff_ne_zero, map_sub, map_one, sub_ne_zero, Units.val_pow_eq_pow_val, map_pow,
      ← hqL, ← Units.val_pow_eq_pow_val]
    exact fun h => hq m hm (Units.ext h)
  let ev : X.dual.V →ₗ[k] Module.Dual L (L ⊗[k] X.V) := Module.Dual.baseChange L
  have hspan : ∀ z ∈ Z, ∀ f ∈ lowerSpan L X.dual φ, LinearMap.liftBaseChange L ev f z = 0 := by
    intro z hz f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      exact (hZ z).1 hz w
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have hbot : Z = ⊥ := eq_bot_of_stable (n := n) hqL hq hx hv hE hgen
    (fun i z hz => by
      rw [hZ]
      intro w
      have h := hspan _ (hK (G.latticeDatum.root i) z hz) _
        (E_mem_lowerSpan (X := X.dual) hφ hφE i (tmul_lowerWord_mem L X.dual w φ))
      rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul] at h
      have hEw : (RestrictedUq.contragredient X.ρ (RestrictedUq.E G.latticeDatum k q i 1)) (g w) ∘ₗ
          X.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) =
          -(g w ∘ₗ X.ρ (RestrictedUq.E G.latticeDatum k q i 1)) := by
        refine LinearMap.ext fun u => ?_
        rw [LinearMap.comp_apply, RestrictedUq.contragredient_apply_apply,
          RestrictedUq.antipodeHom_E, MulOpposite.unop_op, pow_one, pow_one, Nat.sub_self,
          Nat.mul_zero, pow_zero, mul_one, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
          neg_one_mul, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (X.ρ _) (X.ρ _) u,
          show X.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) *
            X.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) = 1 by
            simpa using K_K_neg (X := X) (-G.latticeDatum.root i),
          Module.End.one_apply, LinearMap.neg_apply, LinearMap.comp_apply]
      change Module.Dual.baseChange L ((RestrictedUq.contragredient X.ρ
        (RestrictedUq.E G.latticeDatum k q i 1)) (g w))
        ((X.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i))).baseChange L z) = 0 at h
      rw [hcomp, hEw, map_neg, LinearMap.neg_apply, neg_eq_zero] at h
      rwa [hcomp])
    (fun i z hz => by
      rw [hZ]
      intro w
      have h := (hZ z).1 hz (w ++ [i])
      have h' : g (w ++ [i]) = -(g w ∘ₗ X.ρ (RestrictedUq.K G.latticeDatum k q
          (G.latticeDatum.root i)) ∘ₗ X.ρ (RestrictedUq.F G.latticeDatum k q i 1)) := by
        refine (lowerWord_concat X.dual w i φ).trans (LinearMap.ext fun u => ?_)
        show RestrictedUq.contragredient X.ρ _ (g w) u = _
        rw [RestrictedUq.contragredient_apply_apply, RestrictedUq.antipodeHom_F,
          MulOpposite.unop_op, pow_one, pow_one, Nat.sub_self, Nat.mul_zero, pow_zero, mul_one,
          map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, neg_one_mul, map_mul]
        rfl
      rw [h', map_neg, LinearMap.neg_apply, neg_eq_zero, ← LinearMap.comp_assoc,
        comp_K (hg w), LinearMap.smul_comp, hsmul, ← algebraMap_smul L, smul_eq_mul,
        mul_eq_zero] at h
      rw [hcomp]
      exact h.resolve_left ((Units.isUnit _).map (algebraMap k L)).ne_zero)
    hK hne
  set T := Submodule.span L (Set.range fun w : List I =>
      Module.Dual.baseChange L (show Module.Dual k X.V from lowerWord X.dual w φ))
  have hco : T.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    rw [← Submodule.mem_bot L, ← hbot, hZ]
    exact fun w => (Submodule.mem_dualCoannihilator z).1 hz _ (Submodule.subset_span ⟨w, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), hco,
    Submodule.dualAnnihilator_bot]

/-- **The translates of the form span the dual** over a ring in which the `q^m - 1` are units. -/
theorem lowerSpan_dual_eq_top (R : Type*) [CommRing R] [Algebra k R]
    (hR : ∀ m : ℕ, m ≠ 0 → IsUnit (algebraMap k R (((q ^ m : kˣ) : k) - 1))) :
    lowerSpan R X.dual φ = ⊤ := by
  classical
  let b := Module.Free.chooseBasis k X.V
  let b' : Module.Basis _ k X.dual.V := b.dualBasis
  have : Module.Finite k X.dual.V := Module.Finite.of_basis b'
  have hfin : Module.Finite R (R ⊗[k] X.dual.V) := inferInstance
  set S : Submodule R (R ⊗[k] X.dual.V) := lowerSpan R X.dual φ
  have hmax : ∀ m : Ideal R, m.IsMaximal →
      ∀ z : R ⊗[k] X.dual.V, ∃ s ∈ S, z - s ∈ m • (⊤ : Submodule R _) := by
    intro m hm z
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    let qL : (R ⧸ m)ˣ := Units.map (algebraMap k (R ⧸ m) : k →* R ⧸ m) q
    have hq : ∀ l : ℕ, l ≠ 0 → qL ^ l ≠ 1 := fun l hl h => by
      have h1 : (algebraMap k (R ⧸ m)) (((q ^ l : kˣ) : k) - 1) = 0 := by
        rw [map_sub, map_one, sub_eq_zero, Units.val_pow_eq_pow_val, map_pow]
        exact (Units.val_pow_eq_pow_val qL l).symm.trans (congrArg Units.val h)
      have h2 := (hR l hl).map (Ideal.Quotient.mk m)
      rw [show Ideal.Quotient.mk m (algebraMap k R (((q ^ l : kˣ) : k) - 1)) = 0 from h1] at h2
      exact h2.ne_zero rfl
    have htop := span_range_baseChange_lowerWord_eq_top hx hv hE hgen hφ hφE hφ1 (R ⧸ m)
      (qL := qL) rfl hq
    let ev : X.dual.V →ₗ[k] Module.Dual (R ⧸ m) ((R ⧸ m) ⊗[k] X.V) :=
      Module.Dual.baseChange (R ⧸ m)
    let ψ : R ⊗[k] X.dual.V →ₗ[R] Module.Dual (R ⧸ m) ((R ⧸ m) ⊗[k] X.V) :=
      LinearMap.liftBaseChange R ev
    have hψ : ∀ f, ∃ s ∈ S, ψ s = f := fun f => by
      have hf : f ∈ Submodule.span (R ⧸ m) (Set.range fun w : List I =>
          Module.Dual.baseChange (R ⧸ m) (show Module.Dual k X.V from lowerWord X.dual w φ)) :=
        htop ▸ Submodule.mem_top
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨w, rfl⟩ := hf
        exact ⟨_, tmul_lowerWord_mem R X.dual w φ,
          (LinearMap.liftBaseChange_tmul R ev 1 _).trans (one_smul _ _)⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add a a' _ _ ha ha' =>
        obtain ⟨s, hs, rfl⟩ := ha
        obtain ⟨s', hs', rfl⟩ := ha'
        exact ⟨_, add_mem hs hs', map_add _ _ _⟩
      | smul c a _ ha =>
        obtain ⟨s, hs, rfl⟩ := ha
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨_, Submodule.smul_mem _ c hs, by rw [map_smul]; rfl⟩
    obtain ⟨s, hs, hsz⟩ := hψ (ψ z)
    refine ⟨s, hs, ?_⟩
    let B := b'.baseChange R
    rw [← B.sum_repr (z - s)]
    refine Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul ?_ Submodule.mem_top
    have h0 : ψ (z - s) ((1 : R ⧸ m) ⊗ₜ[k] b j) = 0 := by
      rw [map_sub, hsz, sub_self, LinearMap.zero_apply]
    have hB : ∀ l, ψ (B l) ((1 : R ⧸ m) ⊗ₜ[k] b j) = if j = l then 1 else 0 := fun l => by
      rw [show B l = (1 : R) ⊗ₜ[k] b' l from Module.Basis.baseChange_apply _ _ _,
        show ψ ((1 : R) ⊗ₜ[k] b' l) = ev (b' l) from
          (LinearMap.liftBaseChange_tmul R ev 1 _).trans (one_smul _ _)]
      show Module.Dual.baseChange (R ⧸ m) (b.dualBasis l) ((1 : R ⧸ m) ⊗ₜ[k] b j) = _
      rw [Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply_self]
      split_ifs <;> simp_all
    rw [← B.sum_repr (z - s), map_sum, LinearMap.sum_apply] at h0
    simp only [map_smul, LinearMap.smul_apply, hB, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Algebra.smul_def, mul_one] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal
    (Module.annihilator R ((R ⊗[k] X.dual.V) ⧸ S)) fun h => hne (by
      have h1 : (1 : R) ∈ Module.annihilator R ((R ⊗[k] X.dual.V) ⧸ S) := h ▸ trivial
      refine eq_top_iff.2 fun z _ => (Submodule.Quotient.mk_eq_zero S).1 ?_
      exact (one_smul R _).symm.trans (Module.mem_annihilator.1 h1 _))
  have htop : (⊤ : Submodule R ((R ⊗[k] X.dual.V) ⧸ S)) ≤ m • ⊤ := by
    rintro z -
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective S z
    obtain ⟨s, hs, hzs⟩ := hmax m hm z
    have h := Submodule.mem_map_of_mem (f := S.mkQ) hzs
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ, map_sub] at h
    rwa [show S.mkQ s = 0 from (Submodule.Quotient.mk_eq_zero S).2 hs, sub_zero] at h
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
    Module.Finite.fg_top htop
  have hrm : r ∈ m := hle (Module.mem_annihilator.2 fun z => hr0 z trivial)
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using sub_mem hrm hr))

end FloerLinks.Webster
