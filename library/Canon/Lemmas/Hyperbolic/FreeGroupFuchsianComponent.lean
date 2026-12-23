/-
The injective homomorphisms of a free group of finite rank to `PSL(2, ℂ)` are connected enough.
-/
import Canon.Lemmas.Hyperbolic.DiscreteRealImage
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Injective homomorphisms of free groups and the Fuchsian component

Two homomorphisms of a free group of finite rank to `PSL(2, ℂ)` are joined by a polynomial curve
of homomorphisms, obtained by moving the parameters of four shears for each generator along a
line.  For each word other than `1` the parameters at which it dies form a finite set, unless it
dies at both ends, so the curve has countably many non-injective parameters when one end is
injective, and the injective homomorphisms are in one component.  Shears with integral entries give
an injective homomorphism with discrete real image, so that component is that of a Fuchsian one.

## Main results

* `Hyperbolic.exists_injective_int_freeGroup`: a free Fuchsian group of any finite rank.
* `Hyperbolic.mem_connectedComponentIn_of_freeGroup`: one component.
* `Hyperbolic.exists_fuchsian_of_freeGroup`: the component is that of a Fuchsian homomorphism.
-/

open Matrix Polynomial
open scoped MatrixGroups Pointwise

namespace Hyperbolic

/-- The product of four shears with the parameters `a 0`, `a 1`, `a 2`, `a 3`, alternately upper
and lower, the first one upper. -/
noncomputable def fourShears {R : Type*} [CommRing R] (a : Fin 4 → R) : SL(2, R) :=
  ⟨!![1 + a 0 * a 1 + ((1 + a 0 * a 1) * a 2 + a 0) * a 3, (1 + a 0 * a 1) * a 2 + a 0;
      a 1 + (a 1 * a 2 + 1) * a 3, a 1 * a 2 + 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The entries of a product of four shears. -/
theorem coe_fourShears {R : Type*} [CommRing R] (a : Fin 4 → R) :
    (fourShears a : Matrix (Fin 2) (Fin 2) R) =
      !![1 + a 0 * a 1 + ((1 + a 0 * a 1) * a 2 + a 0) * a 3, (1 + a 0 * a 1) * a 2 + a 0;
        a 1 + (a 1 * a 2 + 1) * a 3, a 1 * a 2 + 1] :=
  rfl

/-- A ring homomorphism carries products of four shears to products of four shears. -/
theorem map_fourShears {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 4 → R) :
    SpecialLinearGroup.map f (fourShears a) = fourShears (f ∘ a) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;> simp [coe_fourShears]

/-- Every matrix of determinant one over a field is a product of four shears. -/
theorem fourShears_surjective {K : Type*} [Field K] (M : SL(2, K)) :
    ∃ a : Fin 4 → K, fourShears a = M := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two, M.2]
  by_cases h : M 1 0 = 0
  · have h11 : M 1 1 ≠ 0 := fun h11 => by simp [h, h11] at hdet
    rw [h, mul_zero, sub_zero] at hdet
    refine ⟨![(M 0 0 + M 0 1 - 1) / M 1 1, M 1 1, (M 1 1 - 1) / M 1 1, -1],
      Subtype.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [coe_fourShears, h] <;> field_simp <;>
      first | linear_combination hdet | linear_combination -hdet |
        linear_combination (0 : K) * hdet
  · refine ⟨![(M 0 0 - 1) / M 1 0, M 1 0, (M 1 1 - 1) / M 1 0, 0],
      Subtype.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j <;> simp [coe_fourShears] <;> field_simp <;>
      first | linear_combination hdet | linear_combination -hdet |
        linear_combination (0 : K) * hdet

/-- The ping-pong half-sector of the centre `4 j` on the side with `u * w ≥ 0`. -/
private def sectorNonneg (j : ℕ) : Set {v : Fin 2 → ℤ // v ≠ 0} :=
  {v | 2 * |v.1 0 - 4 * j * v.1 1| ≤ |v.1 1| ∧ 0 ≤ (v.1 0 - 4 * j * v.1 1) * v.1 1}

/-- The ping-pong half-sector of the centre `4 j` on the side with `u * w < 0`. -/
private def sectorNeg (j : ℕ) : Set {v : Fin 2 → ℤ // v ≠ 0} :=
  {v | 2 * |v.1 0 - 4 * j * v.1 1| ≤ |v.1 1| ∧ (v.1 0 - 4 * j * v.1 1) * v.1 1 < 0}

/-- The parabolic shear fixing `4 j`. -/
private def pingPongShear (j : ℕ) : SL(2, ℤ) :=
  ⟨!![1 + 16 * j, -(64 * j * j); 4, 1 - 16 * j], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The action of `SL(2, ℤ)` on the non-zero integer vectors. -/
@[instance_reducible]
private def pingPongAction : MulAction SL(2, ℤ) {v : Fin 2 → ℤ // v ≠ 0} where
  smul A v := ⟨A.1 *ᵥ v.1, fun h => v.2 (by
    have := congrArg (fun w => (A⁻¹).1 *ᵥ w) h
    rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mulVec, mulVec_zero] at this)⟩
  one_smul v := Subtype.ext (one_mulVec v.1)
  mul_smul A B v := Subtype.ext (Matrix.mulVec_mulVec v.1 A.1 B.1).symm

/-- The lift of the shears is injective. -/
private theorem injective_lift_pingPongShear (m : ℕ) :
    Function.Injective (FreeGroup.lift fun i : Fin (m + 2) => pingPongShear i) := by
  let _ := pingPongAction
  have hcoord : ∀ (i : Fin (m + 2)) (v : {v : Fin 2 → ℤ // v ≠ 0}),
      (pingPongShear i • v).1 1 = v.1 1 + 4 * (v.1 0 - 4 * (i : ℕ) * v.1 1) ∧
      (pingPongShear i • v).1 0 - 4 * (i : ℕ) * (pingPongShear i • v).1 1 =
        v.1 0 - 4 * (i : ℕ) * v.1 1 := fun i v => by
    have e0 : (pingPongShear i • v).1 = (pingPongShear i).1 *ᵥ v.1 := rfl
    rw [e0]
    simp [pingPongShear, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    constructor <;> ring
  have hne : ∀ v : {v : Fin 2 → ℤ // v ≠ 0}, v.1 0 = 0 → v.1 1 = 0 → False := fun v h0 h1 =>
    v.2 (funext fun i => by fin_cases i <;> simpa)
  have hdisj : ∀ (i j : ℕ), i ≠ j → ∀ v : {v : Fin 2 → ℤ // v ≠ 0},
      2 * |v.1 0 - 4 * i * v.1 1| ≤ |v.1 1| → 2 * |v.1 0 - 4 * j * v.1 1| ≤ |v.1 1| →
      False := by
    intro i j hij v h1 h2
    have h4 : (4 : ℤ) ≤ |4 * (i : ℤ) - 4 * j| := by
      rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℤ) < 4 by norm_num)]
      have : (1 : ℤ) ≤ |(i : ℤ) - j| :=
        Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hij))
      linarith
    have h3 : |(4 * (i : ℤ) - 4 * j) * v.1 1| ≤
        |v.1 0 - 4 * i * v.1 1| + |v.1 0 - 4 * j * v.1 1| := by
      refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_sub _ _).trans (le_of_eq (add_comm _ _)))
      ring
    rw [abs_mul] at h3
    have hw : |v.1 1| = 0 := by nlinarith [abs_nonneg (v.1 1)]
    have hw' := abs_eq_zero.1 hw
    refine hne v ?_ hw'
    rw [hw, hw', mul_zero, sub_zero] at h1
    exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  refine FreeGroup.injective_lift_of_ping_pong (fun i : Fin (m + 2) => pingPongShear i)
    (fun i => sectorNonneg i) (fun i => sectorNeg i) (fun i => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_) (fun i j => ?_) (fun i => ?_) (fun i => ?_)
  · exact ⟨⟨![4 * (i : ℕ), 1], fun h => by simpa using congrFun h 1⟩,
      by simp [sectorNonneg]⟩
  · exact Set.disjoint_left.2 fun v h1 h2 => hdisj i j (fun h => hij (Fin.ext h)) v h1.1 h2.1
  · exact Set.disjoint_left.2 fun v h1 h2 => hdisj i j (fun h => hij (Fin.ext h)) v h1.1 h2.1
  · refine Set.disjoint_left.2 fun v h1 h2 => ?_
    rcases eq_or_ne (i : ℕ) j with hij | hij
    · rw [sectorNeg, Set.mem_ofPred_eq, ← hij] at h2
      exact absurd h1.2 (not_le.2 h2.2)
    · exact hdisj i j hij v h1.1 h2.1
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨e1, e2⟩ := hcoord i v
    simp only [sectorNeg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, not_lt] at hv
    simp only [sectorNonneg, Set.mem_ofPred_eq]
    rw [e2, e1]
    generalize v.1 0 - 4 * (i : ℕ) * v.1 1 = u at hv ⊢
    generalize v.1 1 = w at hv ⊢
    rcases abs_cases u with hu | hu <;> rcases abs_cases w with hw | hw <;>
      rcases abs_cases (w + 4 * u) with hz | hz <;> rcases hv with hv | hv <;>
      constructor <;> nlinarith
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v', pingPongShear i • v' = v := ⟨_, smul_inv_smul _ v⟩
    simp only [Pi.inv_apply, inv_smul_smul]
    obtain ⟨e1, e2⟩ := hcoord i v
    simp only [sectorNonneg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hv
    rw [e2, e1] at hv
    simp only [sectorNeg, Set.mem_ofPred_eq]
    generalize v.1 0 - 4 * (i : ℕ) * v.1 1 = u at hv ⊢
    generalize v.1 1 = w at hv ⊢
    rcases abs_cases u with hu | hu <;> rcases abs_cases w with hw | hw <;>
      rcases abs_cases (w + 4 * u) with hz | hz <;> rcases hv with hv | hv <;>
      constructor <;> nlinarith

/-- **A free group of finite rank maps injectively to `PSL(2, ℂ)` by integral matrices.** -/
theorem exists_injective_int_freeGroup (X : Type*) [Finite X] :
    ∃ θ : FreeGroup X →* SL(2, ℤ), Function.Injective
      (((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
        (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp θ) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let j : X → Fin (m + 2) := fun x => Fin.castAdd 2 (e x)
  have hj : Function.Injective (FreeGroup.map j) := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact fun a b _ => Subsingleton.elim a b
    · obtain ⟨l, hl⟩ := ((Fin.castAdd_injective m 2).comp e.injective).hasLeftInverse
      refine Function.LeftInverse.injective (g := FreeGroup.map l) fun w => ?_
      rw [FreeGroup.map.comp, show l ∘ j = id from funext hl, FreeGroup.map.id]
  refine ⟨(FreeGroup.lift fun i : Fin (m + 2) => pingPongShear i).comp (FreeGroup.map j),
    (injective_iff_map_eq_one _).2 fun w hw => ?_⟩
  set θ := (FreeGroup.lift fun i : Fin (m + 2) => pingPongShear i).comp (FreeGroup.map j) with hθ
  have hinj : Function.Injective θ := (injective_lift_pingPongShear m).comp hj
  obtain ⟨r, hr, hM⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    ((QuotientGroup.eq_one_iff _).1 hw)
  have hsq : θ (w ^ 2) = 1 := by
    refine Matrix.SpecialLinearGroup.map_intCast_injective (R := ℂ) ?_
    refine Subtype.ext ?_
    show (SpecialLinearGroup.map (Int.castRingHom ℂ) (θ (w ^ 2)) : SL(2, ℂ)).1 =
      (SpecialLinearGroup.map (Int.castRingHom ℂ) 1 : SL(2, ℂ)).1
    rw [map_pow, map_pow, map_one, Matrix.SpecialLinearGroup.coe_pow, ← hM, ← map_pow,
      show r ^ 2 = 1 by simpa using hr, map_one, Matrix.SpecialLinearGroup.coe_one]
  have h2 : w ^ 2 = 1 := hinj (hsq.trans (map_one θ).symm)
  exact (pow_eq_one_iff_left (by norm_num : 2 ≠ 0)).1 h2

/-- **The injective homomorphisms of a free group of finite rank are in one component** of their
space. -/
theorem mem_connectedComponentIn_of_freeGroup {G X : Type*} [Group G] [Finite X]
    (e : FreeGroup X ≃* G) {r r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hr : Function.Injective r) (hinj₁ : Function.Injective r₁) :
    (⇑r : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
      {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        Function.Injective s ∧ ⇑s = f} ⇑r₁ := by
  classical
  choose A hA using fun x : X => QuotientGroup.mk_surjective (r₁ (e (FreeGroup.of x)))
  choose a ha using fun x : X => fourShears_surjective (A x)
  choose B hB using fun x : X => QuotientGroup.mk_surjective (r (e (FreeGroup.of x)))
  choose b hb using fun x : X => fourShears_surjective (B x)
  let M : FreeGroup X →* SL(2, ℂ[X]) := FreeGroup.lift fun x =>
    fourShears fun i => Polynomial.C (a x i) + Polynomial.X * Polynomial.C (b x i - a x i)
  let R : ℂ → (G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun t =>
    (((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (SpecialLinearGroup.map (evalRingHom t))).comp M).comp e.symm.toMonoidHom
  have hgen : ∀ t x, R t (e (FreeGroup.of x)) = QuotientGroup.mk
      (fourShears fun i => a x i + t * (b x i - a x i)) := fun t x => by
    simp only [R, M, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      FreeGroup.lift_apply_of, map_fourShears, QuotientGroup.mk'_apply]
    congr 2
    funext i
    simp
  have hext : ∀ {s s' : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ},
      (∀ x, s (e (FreeGroup.of x)) = s' (e (FreeGroup.of x))) → s = s' := fun {s s'} h =>
    MonoidHom.ext fun g => by
      have := DFunLike.congr_fun
        (FreeGroup.ext_hom (s.comp e.toMonoidHom) (s'.comp e.toMonoidHom) h) (e.symm g)
      simpa using this
  have hR0 : R 0 = r₁ := hext fun x => by
    rw [hgen, ← hA]
    simp only [zero_mul, add_zero]
    exact congrArg QuotientGroup.mk (ha x)
  have hR1 : R 1 = r := hext fun x => by
    rw [hgen, ← hB]
    simp only [one_mul, add_sub_cancel]
    exact congrArg QuotientGroup.mk (hb x)
  have hcont : Continuous
      fun t => (⇑(R t) : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
    continuous_pi fun g => continuous_quot_mk.comp <| continuous_induced_rng.2 <|
      continuous_pi fun i => continuous_pi fun j =>
        ((M (e.symm g)).1 i j).continuous_eval₂ (RingHom.id ℂ)
  have hbad : ∀ g : G, g ≠ 1 → {t : ℂ | R t g = 1}.Finite := by
    intro g hg
    by_contra hfin
    rw [← Set.Infinite] at hfin
    have hmem : ∀ t ∈ {t : ℂ | R t g = 1}, ((M (e.symm g)).1 0 1).IsRoot t ∧
        ((M (e.symm g)).1 1 0).IsRoot t ∧
        ((M (e.symm g)).1 0 0 - (M (e.symm g)).1 1 1).IsRoot t := by
      intro t ht
      obtain ⟨c, -, hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
        ((QuotientGroup.eq_one_iff _).1 ht)
      have h := fun i j => congrFun (congrFun hc i) j
      have h01 := h 0 1
      have h10 := h 1 0
      have h00 := h 0 0
      have h11 := h 1 1
      simp [Matrix.diagonal] at h01 h10 h00 h11
      refine ⟨h01.symm, h10.symm, ?_⟩
      rw [Polynomial.IsRoot, eval_sub, ← h00, ← h11, sub_self]
    have hzero : ∀ P : ℂ[X], (∀ t ∈ {t : ℂ | R t g = 1}, P.IsRoot t) → P = 0 :=
      fun P hP => P.eq_zero_of_infinite_isRoot (hfin.mono hP)
    have e01 := hzero _ fun t ht => (hmem t ht).1
    have e10 := hzero _ fun t ht => (hmem t ht).2.1
    have edd := sub_eq_zero.1 (hzero _ fun t ht => (hmem t ht).2.2)
    refine hg ((injective_iff_map_eq_one r₁).1 hinj₁ g ?_)
    rw [← hR0]
    refine (QuotientGroup.eq_one_iff _).2 (Matrix.SpecialLinearGroup.mem_center_iff.2
      ⟨((M (e.symm g)).1 0 0).eval 0, ?_, ?_⟩)
    · have hdet := (SpecialLinearGroup.map (evalRingHom (0 : ℂ)) (M (e.symm g))).2
      rw [Matrix.det_fin_two] at hdet
      simp [SpecialLinearGroup.map_apply_coe, e01, edd] at hdet
      simpa [Fintype.card_fin, sq, edd] using hdet
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [e01, e10, edd]
  have : Countable (FreeGroup X) := by
    have : Countable (List (X × Bool)) := inferInstance
    exact Function.Surjective.countable (f := FreeGroup.mk) Quot.mk_surjective
  have : Countable G := e.symm.injective.countable
  let bad : Set ℂ := ⋃ g ∈ {g : G | g ≠ 1}, {t | R t g = 1}
  have hcount : bad.Countable :=
    (Set.to_countable _).biUnion fun g hg => (hbad g hg).countable
  have hgood : ∀ t ∈ badᶜ, Function.Injective (R t) := fun t ht =>
    (injective_iff_map_eq_one _).2 fun g hg => by
      by_contra h1
      exact ht (Set.mem_biUnion h1 hg)
  have hconn : IsPreconnected ((fun t => ⇑(R t)) '' badᶜ) :=
    ((hcount.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected).image _
      hcont.continuousOn
  have hend : ∀ t, Function.Injective (R t) → t ∈ badᶜ := fun t ht hmem => by
    obtain ⟨g, hg, hgt⟩ := Set.mem_iUnion₂.1 hmem
    exact hg (ht (hgt.trans (map_one _).symm))
  refine hconn.subset_connectedComponentIn ⟨0, hend 0 (hR0 ▸ hinj₁), by simp [hR0]⟩ ?_
    ⟨1, hend 1 (hR1 ▸ hr), by simp [hR1]⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨R t, hgood t ht, rfl⟩

/-- **Every injective homomorphism of a free group of finite rank is in the component of a Fuchsian
one**, in the space of all injective homomorphisms. -/
theorem exists_fuchsian_of_freeGroup {G X : Type*} [Group G] [Finite X] (e : FreeGroup X ≃* G)
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hr : Function.Injective r) :
    ∃ r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      Function.Injective r₁ ∧ DiscreteTopology r₁.range ∧
      (∀ g : G, ∃ M : SL(2, ℝ), (SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ g) ∧
      (⇑r : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
        {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
          Function.Injective s ∧ ⇑s = f} ⇑r₁ := by
  obtain ⟨θ, hθ⟩ := exists_injective_int_freeGroup X
  have hinj : Function.Injective (((((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (SpecialLinearGroup.map (Int.castRingHom ℂ))).comp θ)).comp e.symm.toMonoidHom) :=
    hθ.comp e.symm.injective
  refine ⟨_, hinj, discreteTopology_range_of_int fun g => ⟨θ (e.symm g), rfl⟩, fun g =>
    ⟨SpecialLinearGroup.map (Int.castRingHom ℝ) (θ (e.symm g)), congrArg QuotientGroup.mk
      (Subtype.ext (Matrix.ext fun i j => by simp))⟩,
    mem_connectedComponentIn_of_freeGroup e hr hinj⟩

end Hyperbolic
