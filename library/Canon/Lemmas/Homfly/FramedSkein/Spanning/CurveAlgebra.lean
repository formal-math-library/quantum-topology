/-
Generators and relations of the skein algebra of the torus over a ring of coefficients.
-/
import Canon.Lemmas.EllipticHall.OrderedProducts
import Canon.Lemmas.FurtherTheory.Homfly.ExtendScalars
import Canon.Lemmas.Homfly.FramedSkein.Cables.Independence
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveRecursion
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generators and relations over a ring of coefficients

Let `R` be a commutative ring which contains the rational numbers, with units `s` and `v` such that
every `s^k - s^(-k)`, `k ≠ 0`, is a unit: such a ring are the coefficients of Morton and Samuelson.
The skein algebra of the torus over `R` is the algebra with generators `P_x` and the relations
`[P_x, P_y] = (s^D - s^(-D)) P_(x+y)`, `D = det x y`, and the ordered products of the `P_x` are a
basis of it.  They generate because decorated closed braids do.  They are independent over
`ℚ(s, v)`, so over a ring between `ℚ[s, v]` and `ℚ(s, v)`, and from there the scalars extend to `R`.

## Main results

* `Supplements.IsCurveFamily.linearIndependent`: ordered products are independent.
* `Supplements.IsCurveFamily.existsUnique_algHom`: the bracket is the only relation.
-/

noncomputable section

namespace Supplements

open EllipticHall Homfly Homfly.FramedAnnulus Homfly.TorusAlgebra MvPolynomial
open scoped Manifold

/-- The difference of an exponent, times the power, is the next even power less one. -/
theorem pow_two_mul_sub_one {B : Type*} [CommRing B] (t : Bˣ) (k : ℕ) :
    (t : B) ^ (2 * k) - 1 = ((t ^ k : Bˣ) : B) * qDiff t (k : ℤ) := by
  rw [qDiff, mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_add, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, ← Nat.cast_add, ← two_mul, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- **Generic parameters**: units `s`, `v` of an algebra over the rational numbers whose differences
`s^n - s^(-n)` are units are the images of such units of a ring between `ℚ[s, v]` and `ℚ(s, v)`. -/
theorem exists_genericParameters {R : Type*} [CommRing R] [Algebra ℚ R] {s v : Rˣ}
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) :
    ∃ (A : Type) (_ : CommRing A) (f : A →+* R) (g : A →+* FractionRing (MvPolynomial (Fin 2) ℚ))
      (s₀ v₀ : Aˣ), Function.Injective g ∧ Units.map (f : A →* R) s₀ = s ∧
        Units.map (f : A →* R) v₀ = v ∧
        g s₀ = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) ∧
        g v₀ = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) ∧
        (∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s₀ n)) ∧ ∀ k : ℕ, 0 < k → IsUnit (k : A) := by
  let φ : MvPolynomial (Fin 2) ℚ →+* R := (aeval ![(s : R), v]).toRingHom
  have h0 : φ (X 0) = s := by simp [φ]
  have h1 : φ (X 1) = v := by simp [φ]
  let M := nonZeroDivisors (MvPolynomial (Fin 2) ℚ) ⊓ (IsUnit.submonoid R).comap φ
  have hM : ∀ p, p ∈ M ↔ p ≠ 0 ∧ IsUnit (φ p) := fun p => by
    rw [Submonoid.mem_inf, mem_nonZeroDivisors_iff_ne_zero]; rfl
  have hu : ∀ p, p ≠ 0 → IsUnit (φ p) → IsUnit (algebraMap _ (Localization M) p) := fun p hp hp' =>
    IsLocalization.map_units (Localization M) ⟨p, (hM p).2 ⟨hp, hp'⟩⟩
  let f : Localization M →+* R := IsLocalization.lift (M := M) (g := φ) fun y => y.2.2
  let g : Localization M →+* FractionRing (MvPolynomial (Fin 2) ℚ) :=
    IsLocalization.lift (M := M) (g := algebraMap _ _) fun y =>
      IsLocalization.map_units _ (⟨y, y.2.1⟩ : nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
  have hs₀ := hu (X 0) (X_ne_zero 0) (h0 ▸ s.isUnit)
  have hv₀ := hu (X 1) (X_ne_zero 1) (h1 ▸ v.isUnit)
  have hpos : ∀ k : ℕ, 0 < k → IsUnit (qDiff hs₀.unit (k : ℤ)) := fun k hk => by
    have h := hu (X 0 ^ (2 * k) - 1) (fun h => ?_) ?_
    · rw [map_sub, map_pow, map_one] at h
      have h' := pow_two_mul_sub_one hs₀.unit k
      rw [IsUnit.unit_spec] at h'
      rw [h'] at h
      exact isUnit_of_mul_isUnit_right h
    · have := congrArg (eval 0) h
      simp [hk.ne'] at this
    · rw [map_sub, map_pow, map_one, h0, pow_two_mul_sub_one]
      exact (s ^ k).isUnit.mul (hs k (by omega))
  refine ⟨Localization M, inferInstance, f, g, hs₀.unit, hv₀.unit, ?_, ?_, ?_, ?_, ?_,
    fun n hn => ?_, fun k hk => ?_⟩
  · refine (IsLocalization.lift_injective_iff _).2 fun x y => ?_
    rw [(IsLocalization.injective (M := M) (Localization M) inf_le_left).eq_iff,
      (IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) ℚ))).eq_iff]
  · exact Units.ext ((IsLocalization.lift_eq _ _).trans h0)
  · exact Units.ext ((IsLocalization.lift_eq _ _).trans h1)
  · exact IsLocalization.lift_eq _ _
  · exact IsLocalization.lift_eq _ _
  · obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hpos k (by omega)
    · rw [qDiff_neg]
      exact (hpos k (by omega)).neg
  · have h := ((IsUnit.mk0 (k : ℚ) (by exact_mod_cast hk.ne')).map
      (C (σ := Fin 2))).map (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization M))
    rwa [map_natCast, map_natCast] at h

variable {R : Type*} [CommRing R] {a z δ : R} {s : Rˣ}
  {P : ℤ × ℤ → FramedSkeinAlgebra Surface.torusOrientation a z δ}

namespace IsCurveFamily

/-- The family is the only one. -/
theorem eq (h : IsCurveFamily s P) (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n))
    {P' : ℤ × ℤ → FramedSkeinAlgebra Surface.torusOrientation a z δ} (h' : IsCurveFamily s P') :
    P = P' := funext fun x => by
  by_cases hx : x = 0
  · rw [hx, h.zero, h'.zero]
  obtain ⟨γ, k, hk, rfl⟩ := exists_eq_mul_column hx
  exact (isUnit_qInt hs hk).smul_left_cancel.1 ((h.smul γ k hk).trans (h'.smul γ k hk).symm)

/-- The family generates the algebra where the natural numbers are units. -/
theorem adjoin_range (h : IsCurveFamily s P) (ha : IsUnit a)
    (hk : ∀ k : ℕ, 0 < k → IsUnit (k : R)) : Algebra.adjoin R (Set.range P) = ⊤ := by
  refine eq_top_of_decorate_ascending_mem ha fun γ m => ?_
  have hm := closure_crossingWord_mem
    (S := (Algebra.adjoin R (Set.range P)).comap (decorateAlgHom γ)) hk (fun k hk => ?_)
    (m + 1) m (Nat.lt_succ_self m)
  · have e : crossingWord (m + 1) m = Braid.ascendingWord m := by
      simp only [crossingWord, Braid.ascendingWord]
      exact congrArg List.ofFn (funext fun l => Prod.ext rfl (decide_eq_true (by omega)))
    rwa [Subalgebra.mem_comap, e] at hm
  · rw [Subalgebra.mem_comap, decorateAlgHom_apply, ← h.smul γ k hk]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _

/-- A semilinear map which sends every link to itself carries the family to the family. -/
theorem map_links (h : IsCurveFamily s P) {S : Type*} [CommRing S] {f : R →+* S} {a' z' δ' : S}
    {t : Sˣ} (ht : Units.map (f : R →* S) s = t)
    (e : FramedSkeinAlgebra Surface.torusOrientation a z δ →ₛₗ[f]
      FramedSkeinAlgebra Surface.torusOrientation a' z' δ')
    (he : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
      (hb : Skein.IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b),
      e (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _ b hb) :
    IsCurveFamily t fun x => e (P x) where
  zero := by rw [h.zero, map_zero]
  smul γ k hk := by
    have h1 : (QuantumGroup.qInt t (k : ℤ) : S) = f (QuantumGroup.qInt s (k : ℤ)) := by
      rw [QuantumGroup.map_qInt, ← ht]
    rw [h1, ← map_smulₛₗ, h.smul γ k hk, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FramedAnnulus.closure, decorate_mk_bands, FramedAnnulus.closure, decorate_mk_bands]
    exact he _ _ _

end IsCurveFamily

/-- A map which sends one to one and products to products does so for lists. -/
theorem map_prod_of_mul {M N ι : Type*} [Monoid M] [Monoid N] {e : M → N} (h1 : e 1 = 1)
    (hmul : ∀ x y, e (x * y) = e x * e y) (p : ι → M) (l : List ι) :
    e (l.map p).prod = (l.map fun x => e (p x)).prod :=
  (map_list_prod (⟨⟨e, h1⟩, hmul⟩ : M →* N) (l.map p)).trans (congrArg _ List.map_map)

open FurtherTheory.FramedSkein in
/-- A basis of the skein stays independent under extension of scalars. -/
theorem linearIndependent_extendScalars {S : Type*} [CommRing S] (f : R →+* S) {ι : Type*}
    {b : ι → FramedSkeinAlgebra Surface.torusOrientation a z δ} (hb : LinearIndependent R b)
    (hb' : Submodule.span R (Set.range b) = ⊤) :
    LinearIndependent S fun i => extendScalars f _ a z δ (b i) := by
  let β := Module.Basis.mk hb hb'.ge
  let g : FramedSkeinAlgebra Surface.torusOrientation a z δ →ₛₗ[f] ι →₀ S :=
    { toFun := fun x => (β.repr x).mapRange f (map_zero f)
      map_add' := fun x y => by
        rw [map_add, Finsupp.mapRange_add (map_add f)]
      map_smul' := fun r x => by
        ext i
        simp }
  obtain ⟨G, hG, -⟩ := existsUnique_extendScalars g
  refine LinearIndependent.of_comp G ?_
  have e : (G ∘ fun i => extendScalars f _ a z δ (b i)) = fun i => Finsupp.single i (1 : S) :=
    funext fun i => by
      have : β.repr (b i) = Finsupp.single i 1 := by
        rw [← Module.Basis.mk_apply hb hb'.ge i]
        exact β.repr_self i
      rw [Function.comp_apply, hG]
      show (β.repr (b i)).mapRange f (map_zero f) = _
      rw [this, Finsupp.mapRange_single, map_one]
  rw [e]
  exact Finsupp.linearIndependent_single_one S ι

/-- Where the rational numbers are scalars the ordered products of the family are independent. -/
theorem IsCurveFamily.linearIndependent [Algebra ℚ R] {v : Rˣ} (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) (ha : a = ↑v⁻¹) (hz : z = (s : R) - ↑s⁻¹)
    (hδ : z * δ = ↑v⁻¹ - v) (r : ℤ × ℤ → ℤ × ℤ → Prop) [DecidableRel r] [Std.Total r]
    [IsTrans (ℤ × ℤ) r] [Std.Antisymm r] :
    LinearIndependent R fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map P).prod := by
  obtain ⟨A, _, f, g, s₀, v₀, hg, hfs, hfv, hgs, hgv, hs₀, hk₀⟩ :=
    exists_genericParameters (v := v) hs
  have hz₀ : IsUnit ((s₀ : A) - ↑s₀⁻¹) := by simpa [qDiff] using hs₀ 1 one_ne_zero
  set δ₀ : A := ↑hz₀.unit⁻¹ * (↑v₀⁻¹ - v₀) with hδ₀
  have hzδ : ((s₀ : A) - ↑s₀⁻¹) * δ₀ = ↑v₀⁻¹ - v₀ := by
    rw [hδ₀, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  obtain ⟨P₀, hP₀⟩ := exists_isCurveFamily (a := (↑v₀⁻¹ : A)) (z := (s₀ : A) - ↑s₀⁻¹)
    (δ := δ₀) hs₀
  -- over the field of fractions
  have hind : LinearIndependent A fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map P₀).prod := by
    set K := FractionRing (MvPolynomial (Fin 2) ℚ)
    set t : Kˣ := Units.map (g : A →* K) s₀ with ht
    set u : Kˣ := Units.map (g : A →* K) v₀ with hu
    have hgen := fun n (hn : n ≠ 0) => zpow_ne_one_of_isFractionRing (s := t) hgs hn
    have hzK : (t : K) - ↑t⁻¹ = g ((s₀ : A) - ↑s₀⁻¹) := (map_sub g _ _).symm
    obtain ⟨e, he, hmul, -⟩ := FurtherTheory.FramedSkein.exists_extendScalars g
      Surface.torusOrientation (a := (↑v₀⁻¹ : A)) (z := (s₀ : A) - ↑s₀⁻¹) (δ := δ₀)
      (a' := (↑u⁻¹ : K)) (z' := (t : K) - ↑t⁻¹) (δ' := ((↑u⁻¹ : K) - u) / ((t : K) - ↑t⁻¹))
      rfl hzK (by
        rw [hzK, div_eq_iff (hz₀.map g).ne_zero, ← map_mul, mul_comm, hzδ, map_sub]
        rfl)
    obtain ⟨Q, hQ0, hQ⟩ := exists_slopeFamily (v := u) hgen
    have hQe : Q = fun x => e (P₀ x) := (isCurveFamily_slopeFamily hgen hQ0 hQ).eq
      (fun _ hn => (qDiff_ne_zero t hgen hn).isUnit) (hP₀.map_links rfl e he)
    have hli := linearIndependent_prod_slopeFamily (s := t) (v := u) hgs hgv hQ
      (satisfiesBracket_slopeFamily hgen hQ0 hQ) r
    have hprod : ∀ l : List (ℤ × ℤ), e (l.map P₀).prod = (l.map Q).prod := fun l => by
      rw [hQe]
      exact map_prod_of_mul (he 0 Fin.elim0 (Skein.IsBandFamily.of_fin_zero _)) hmul P₀ l
    refine linearIndependent_iff'.2 fun S c hc i hi => hg ?_
    refine (linearIndependent_iff'.1 hli S (fun i => g (c i)) ?_ i hi).trans (map_zero g).symm
    have h := congrArg e hc
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, hprod]
  -- over the given ring
  have hspan := span_pairwise_eq_top (hP₀.satisfiesBracket rfl hs₀) r hP₀.zero
    (hP₀.adjoin_range v₀⁻¹.isUnit hk₀)
  have hfa : f ↑v₀⁻¹ = a := by rw [ha, ← hfv]; rfl
  have hfz : f ((s₀ : A) - ↑s₀⁻¹) = z := by rw [hz, ← hfs, map_sub]; rfl
  have hfδ : f δ₀ = δ := by
    refine (hfz ▸ hz₀.map f : IsUnit z).mul_left_cancel ?_
    rw [hδ, ← hfz, ← map_mul, hzδ, map_sub, ← hfv]
    rfl
  subst hfa hfz hfδ
  have hli := linearIndependent_extendScalars f hind hspan
  rw [h.eq hs (hP₀.map_links hfs _ fun _ b hb =>
    FurtherTheory.FramedSkein.extendScalars_mk f _ _ _ _ b hb)]
  have hprod := map_prod_of_mul
    (M := FramedSkeinAlgebra Surface.torusOrientation (↑v₀⁻¹ : A) ((s₀ : A) - ↑s₀⁻¹) δ₀)
    (N := FramedSkeinAlgebra Surface.torusOrientation (f ↑v₀⁻¹) (f ((s₀ : A) - ↑s₀⁻¹)) (f δ₀))
    (FurtherTheory.FramedSkein.extendScalars_mk f _ _ _ _ Fin.elim0
      (Skein.IsBandFamily.of_fin_zero _)) (FurtherTheory.FramedSkein.extendScalars_mul f _ _ _ _) P₀
  simpa only [hprod] using hli

/-- **The bracket is the only relation between the elements `P_x`**: a family on the lattice with
the same bracket, in any algebra over `R`, is the image of theirs under exactly one homomorphism. -/
theorem IsCurveFamily.existsUnique_algHom [Algebra ℚ R] {v : Rˣ} (h : IsCurveFamily s P)
    (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n)) (ha : a = ↑v⁻¹) (hz : z = (s : R) - ↑s⁻¹)
    (hδ : z * δ = ↑v⁻¹ - v) {B : Type*} [Ring B] [Algebra R B] {w : ℤ × ℤ → B} (h0 : w 0 = 0)
    (hw : ∀ x y, SatisfiesBracket s w x y) :
    ∃! φ : FramedSkeinAlgebra Surface.torusOrientation a z δ →ₐ[R] B, ∀ x, φ (P x) = w x := by
  classical
  let r : ℤ × ℤ → ℤ × ℤ → Prop := fun x y => toLex x ≤ toLex y
  have : Std.Total r := ⟨fun x y => le_total (toLex x) (toLex y)⟩
  have : IsTrans (ℤ × ℤ) r := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ h h' => toLex.injective (le_antisymm h h')⟩
  exact existsUnique_algHom_of_bracket (h.satisfiesBracket hz hs) r h.zero
    (h.adjoin_range (ha ▸ v⁻¹.isUnit) fun k hk => by
      have := (IsUnit.mk0 (k : ℚ) (by exact_mod_cast hk.ne')).map (algebraMap ℚ R)
      rwa [map_natCast] at this)
    (h.linearIndependent hs ha hz hδ r) h0 hw

end Supplements
