/-
Maps that are made inside a neck with at most four classes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Triangle
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Int.Order.Units
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Maps made inside a neck

A differential group has endomorphisms `m θ`, one for each class `θ` on a neck, and two
endomorphisms `T i`; up to homotopy and sign, the products of at most two of the `T i` are
combinations of the `m θ` with given coefficients.  If there are at most four classes and if in one
differential group the products of the `T i` take a cycle to a basis of the homology, then all
combinations of the `m θ` are combinations of these products.  So a combination that is invertible
in one group without differential is invertible up to homotopy in each differential group.

## Main definition

* `FurtherProofs.SkeinTriangle.IsNeckMap v d m T`: the products of the `T i` are combinations of
  the `m θ` with the coefficients `v`.

## Main result

* `FurtherProofs.SkeinTriangle.IsNeckMap.isHomologyIso`: such a combination gives an isomorphism
  of the homology.
-/

open Finset
open FurtherProofs.SingularCube

namespace FurtherProofs.SkeinTriangle

variable {Θ : Type*} [Fintype Θ]

/-- The endomorphisms `m` of a differential group count solutions outside a neck, one for each class
on the neck, and the two endomorphisms `T` are made inside.  The product of `T` along a word `w` in
two letters is the combination of the `m` with the coefficients `v w`, up to homotopy and sign. -/
structure IsNeckMap (v : List Bool → Θ → ℤ) {A : Type*} [AddCommGroup A] (d : AddMonoid.End A)
    (m : Θ → AddMonoid.End A) (T : Bool → AddMonoid.End A) : Prop where
  mul_self : d * d = 0
  commute (θ : Θ) : Commute d (m θ)
  commute_letter (i : Bool) : Commute d (T i)
  exists_sub_eq (w : List Bool) : w.length ≤ 2 → ∃ (s : ℤˣ) (h : AddMonoid.End A),
    ∑ θ, v w θ • m θ - s • (w.map T).prod = d * h + h * d

/-- Endomorphisms that commute with `d` are congruent if they are homotopic. -/
private def homotopyCon {A : Type*} [AddCommGroup A] (d : AddMonoid.End A) :
    RingCon (Subring.centralizer {d}) where
  r x y := ∃ h : AddMonoid.End A, (x - y : AddMonoid.End A) = d * h + h * d
  iseqv := ⟨fun x => ⟨0, by simp⟩, fun ⟨h, e⟩ => ⟨-h, by rw [← neg_sub, e]; noncomm_ring⟩,
    fun ⟨h, e⟩ ⟨k, f⟩ => ⟨h + k, by rw [← sub_add_sub_cancel, e, f]; noncomm_ring⟩⟩
  add' := fun ⟨h, e⟩ ⟨k, f⟩ => ⟨h + k, by
    rw [Subring.coe_add, Subring.coe_add, add_sub_add_comm, e, f]; noncomm_ring⟩
  mul' {w x y z} := fun ⟨h, e⟩ ⟨k, f⟩ => ⟨w * k + h * z, by
    have hw := Subring.mem_centralizer_iff.1 w.2 d rfl
    have hz := Subring.mem_centralizer_iff.1 z.2 d rfl
    calc ((w * y : Subring.centralizer {d}) : AddMonoid.End A) - (x * z : Subring.centralizer {d})
        = w * (y - z : AddMonoid.End A) + (w - x : AddMonoid.End A) * z := by
          simp only [Subring.coe_mul]; noncomm_ring
      _ = (w * d) * k + w * k * d + d * h * z + h * (d * z) := by rw [e, f]; noncomm_ring
      _ = _ := by rw [← hw, hz]; noncomm_ring⟩

/-- A homotopy equivalence gives an isomorphism of the homology. -/
private theorem isHomologyIso_of_sub_eq {A : Type*} [AddCommGroup A] {d N R h k : A →+ A}
    (hR : ∀ x, d (R x) = R (d x)) (hh : ∀ x, N (R x) - x = d (h x) + h (d x))
    (hk : ∀ x, R (N x) - x = d (k x) + k (d x)) : IsHomologyIso d d N := by
  refine ⟨fun a b ha hb => ⟨R b - k a, ?_⟩, fun b hb => ⟨R b, -h b, ?_, ?_⟩⟩
  · rw [map_sub, hR, hb, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, hk, ha, map_zero, add_zero]
  · rw [hR, hb, map_zero]
  · have e := hh b
    rw [hb, map_zero, add_zero] at e
    rw [map_neg, ← e, neg_sub, add_sub_cancel]

/-- An endomorphism that is invertible up to homotopy gives an isomorphism of the homology. -/
private theorem isHomologyIso_of_isUnit {A : Type*} [AddCommGroup A] {d : AddMonoid.End A}
    {N : Subring.centralizer {d}} (hN : IsUnit (N : (homotopyCon d).Quotient)) :
    IsHomologyIso d d (N : AddMonoid.End A) := by
  obtain ⟨R', hR₁, hR₂⟩ := isUnit_iff_exists.1 hN
  obtain ⟨R, rfl⟩ := Quotient.exists_rep R'
  obtain ⟨h, hh⟩ : ∃ h : AddMonoid.End A, (N * R - 1 : AddMonoid.End A) = d * h + h * d :=
    (RingCon.eq (homotopyCon d)).1 hR₁
  obtain ⟨k, hk⟩ : ∃ k : AddMonoid.End A, (R * N - 1 : AddMonoid.End A) = d * k + k * d :=
    (RingCon.eq (homotopyCon d)).1 hR₂
  exact isHomologyIso_of_sub_eq (DFunLike.congr_fun (Subring.mem_centralizer_iff.1 R.2 d rfl))
    (DFunLike.congr_fun hh) (DFunLike.congr_fun hk)

/-- The sum of multiples of `p`, `q` and `p q` has the cube zero, if `p` and `q` have the square
zero and commute up to sign. -/
private theorem pow_three_eq_zero {S : Type*} [Ring S] {p q : S} (hp : p * p = 0) (hq : q * q = 0)
    {ε : ℤˣ} (hε : q * p = ε • (p * q)) (b c e : ℤ) :
    (b • p + c • q + e • (p * q)) ^ 3 = 0 := by
  have hp' (x : S) : p * (p * x) = 0 := by rw [← mul_assoc, hp, zero_mul]
  have hε' (x : S) : q * (p * x) = ε • (p * (q * x)) := by
    rw [← mul_assoc, hε, smul_mul_assoc, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, hp, hq, hp', hε, hε', smul_zero, add_zero, mul_zero, zero_mul]

/-- If the products of two elements `t i` of a ring are combinations of the elements `M θ`, then a
combination `n` of the `M θ` with the coefficient `a` at the empty product is the sum of `a` or `-a`
and an element with the cube zero. -/
private theorem exists_pow_eq_zero {S : Type*} [Ring S] {v : List Bool → Θ → ℤ} {M : Θ → S}
    {t : Bool → S}
    (hM : ∀ w : List Bool, w.length ≤ 2 → ∃ s : ℤˣ, ∑ θ, v w θ • M θ = s • (w.map t).prod)
    (h₂ : ∀ i, v [i, i] = 0) {ε : ℤˣ} (hε : v [true, false] = ε • v [false, true])
    {n : Θ → ℤ} {a b c e : ℤ}
    (hn : n = a • v [] + b • v [false] + c • v [true] + e • v [false, true]) :
    ∃ s : ℤˣ, (∑ θ, n θ • M θ - ((a * s : ℤ) : S)) ^ 3 = 0 := by
  have hsq (i : Bool) : t i * t i = 0 := by
    obtain ⟨s, hs⟩ := hM [i, i] (by simp)
    simpa [h₂, smul_eq_zero_iff_eq] using hs.symm
  obtain ⟨s₀, h₀⟩ := hM [] (by simp)
  obtain ⟨s₁, h₁⟩ := hM [false] (by simp)
  obtain ⟨s₂, h₂⟩ := hM [true] (by simp)
  obtain ⟨s₃, h₃⟩ := hM [false, true] (by simp)
  obtain ⟨s₄, h₄⟩ := hM [true, false] (by simp)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h₀ h₁ h₂ h₃ h₄
  have hqf : t true * t false = (s₄⁻¹ * (ε * s₃)) • (t false * t true) := by
    rw [mul_smul, mul_smul, ← h₃, eq_inv_smul_iff, ← h₄, hε, smul_sum]
    exact sum_congr rfl fun θ _ => by rw [Pi.smul_apply, smul_assoc]
  have hN : ∑ θ, n θ • M θ = a • s₀ • (1 : S) + b • s₁ • t false + c • s₂ • t true +
      e • s₃ • (t false * t true) := by
    rw [← h₀, ← h₁, ← h₂, ← h₃, hn]
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, sum_add_distrib, smul_sum, smul_assoc]
  refine ⟨s₀, (congrArg (· ^ 3) ?_).trans (pow_three_eq_zero (hsq false) (hsq true) hqf (b * s₁)
    (c * s₂) (e * s₃))⟩
  simp only [hN, Units.smul_def, mul_smul, ← zsmul_one (a * s₀ : ℤ)]
  abel

/-- If a linear map takes four vectors with at most four coordinates to the standard basis, up to
sign, then it is injective, and each vector is a combination of these four. -/
private theorem injective_and_eq_sum (hΘ : Fintype.card Θ ≤ 4) {V : Fin 4 → Θ → ℤ}
    {κ : (Θ → ℤ) →ₗ[ℤ] Fin 4 → ℤ} {s : Fin 4 → ℤˣ} (h : ∀ i, κ (V i) = s i • Pi.single i 1) :
    Function.Injective κ ∧ ∀ x, ∑ i, (κ x i * s i) • V i = x := by
  have hy (y : Fin 4 → ℤ) : κ (∑ i, (y i * s i) • V i) = y := by
    simp only [map_sum, map_smul, h]
    ext j
    rcases Int.units_eq_one_or (s j) with h | h <;>
      simp [Finset.sum_apply, Pi.single_apply, h, Units.smul_def]
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le (hΘ.trans_eq (Fintype.card_fin 4).symm)
  have inj := OrzechProperty.injective_of_surjective_of_injective
    (Function.ExtendByZero.linearMap ℤ σ) κ (Function.extend_injective σ.injective 0)
    fun y => ⟨_, hy y⟩
  exact ⟨inj, fun x => inj (hy _)⟩

/-- The value of a combination of endomorphisms is the combination of the values. -/
private theorem sum_smul_apply {A : Type*} [AddCommGroup A] (x : Θ → ℤ) (m : Θ → AddMonoid.End A)
    (a : A) : (∑ θ, x θ • m θ) a = ∑ θ, x θ • m θ a :=
  AddMonoidHom.finsetSum_apply (M := A) (N := A) (fun θ => x θ • (m θ : A →+ A)) univ a

/-- **Maps made inside a neck with at most four classes.**  In one differential group, that of an
unlink, the products of the letters take a cycle `g` to a basis of the homology and the squares to
zero.  In a second one, without differential, the combination `n` of the maps of the classes is
invertible.  Then this combination gives an isomorphism of the homology of each differential
group. -/
theorem IsNeckMap.isHomologyIso (hΘ : Fintype.card Θ ≤ 4) {v : List Bool → Θ → ℤ}
    {U : Type*} [AddCommGroup U] {dU : AddMonoid.End U} {mU : Θ → AddMonoid.End U}
    {TU : Bool → AddMonoid.End U} (hU : IsNeckMap v dU mU TU) {g : U} (hg : dU g = 0)
    (hspan : ∀ x, dU x = 0 → ∃ (a b c e : ℤ) (y : U),
      x = a • g + b • TU false g + c • TU true g + e • TU false (TU true g) + dU y)
    (hind : ∀ (a b c e : ℤ) (y : U),
      a • g + b • TU false g + c • TU true g + e • TU false (TU true g) = dU y →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)
    (hsq : ∀ i, ∃ y, TU i (TU i g) = dU y)
    (hcomm : ∃ (s : ℤˣ) (y : U), TU true (TU false g) = s • TU false (TU true g) + dU y)
    {n : Θ → ℤ} {G : Type*} [Nonempty G] {mG : Θ → AddMonoid.End (G →₀ ℤ)}
    {TG : Bool → AddMonoid.End (G →₀ ℤ)} (hG : IsNeckMap v 0 mG TG)
    (hn : IsUnit (∑ θ, n θ • mG θ))
    {A : Type*} [AddCommGroup A] {d : AddMonoid.End A} {m : Θ → AddMonoid.End A}
    {T : Bool → AddMonoid.End A} (h : IsNeckMap v d m T) :
    IsHomologyIso d d (∑ θ, n θ • m θ : AddMonoid.End A) := by
  let B : (Fin 4 → ℤ) →ₗ[ℤ] U :=
    Fintype.linearCombination ℤ ![g, TU false g, TU true g, TU false (TU true g)]
  have hB (p : Fin 4 → ℤ) : B p =
      p 0 • g + p 1 • TU false g + p 2 • TU true g + p 3 • TU false (TU true g) := by
    simp [B, Fintype.linearCombination_apply, Fin.sum_univ_four]
  have hex (θ : Θ) : ∃ (p : Fin 4 → ℤ) (y : U), mU θ g = B p + dU y := by
    obtain ⟨a, b, c, e, y, h⟩ := hspan (mU θ g)
      ((DFunLike.congr_fun (hU.commute θ) g).trans ((congrArg (mU θ) hg).trans (map_zero _)))
    exact ⟨![a, b, c, e], y, by rw [hB]; exact h⟩
  choose p y hy using hex
  let κ : (Θ → ℤ) →ₗ[ℤ] Fin 4 → ℤ := Fintype.linearCombination ℤ p
  have hκ {w : List Bool} (hw : w.length ≤ 2) {q : Fin 4 → ℤ} {z : U}
      (hq : (w.map TU).prod g = B q + dU z) : ∃ s : ℤˣ, κ (v w) = s • q := by
    obtain ⟨s, h, e⟩ := hU.exists_sub_eq w hw
    have e' : ∑ θ, v w θ • mU θ g - s • (w.map TU).prod g = dU (h g) + h (dU g) := by
      rw [← sum_smul_apply]
      exact DFunLike.congr_fun e g
    rw [hg, map_zero, add_zero, sub_eq_iff_eq_add'] at e'
    simp only [hq, hy, smul_add, sum_add_distrib, Units.smul_def] at e'
    have e₁ : B (κ (v w) - (s : ℤ) • q) = dU (h g + (s : ℤ) • z - ∑ θ, v w θ • y θ) := by
      simp only [κ, Fintype.linearCombination_apply, map_sub, map_add, map_sum, map_smul, map_zsmul]
      rw [sub_eq_sub_iff_add_eq_add, e', add_comm, add_comm (dU (h g)), add_assoc, add_assoc]
      abel
    rw [hB] at e₁
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hind _ _ _ _ _ e₁
    exact ⟨s, sub_eq_zero.1 (funext fun i => by fin_cases i <;> assumption)⟩
  have hs (i : Fin 4) : ∃ s : ℤˣ, κ (v (![[], [false], [true], [false, true]] i)) =
      s • Pi.single i 1 :=
    hκ (by fin_cases i <;> simp) (z := 0) (by rw [hB]; fin_cases i <;> simp)
  choose s hs using hs
  obtain ⟨inj, hsum⟩ := injective_and_eq_sum hΘ hs
  have h₂ (i : Bool) : v [i, i] = 0 := by
    obtain ⟨y, hy⟩ := hsq i
    obtain ⟨s, hs⟩ := hκ (w := [i, i]) (by simp) (q := 0) (z := y) (by simpa using hy)
    exact inj (hs.trans ((smul_zero s).trans (map_zero κ).symm))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, v [true, false] = ε • v [false, true] := by
    obtain ⟨t, y, hy⟩ := hcomm
    obtain ⟨s', hs'⟩ := hκ (w := [true, false]) (by simp) (q := t • Pi.single 3 1) (z := y)
      (by rw [hB]; simpa [Units.smul_def] using hy)
    refine ⟨s' * t * s 3, inj (hs'.trans ?_)⟩
    refine Eq.trans ?_ (map_smul κ ((s' * t * s 3 : ℤˣ) : ℤ) (v [false, true])).symm
    refine Eq.trans ?_ (congrArg _ (hs 3)).symm
    rw [← Units.smul_def, smul_smul, smul_smul, mul_assoc _ (s 3), Int.units_mul_self, mul_one]
  have habc := (hsum n).symm
  rw [Fin.sum_univ_four] at habc
  obtain ⟨s₁, h₁⟩ := exists_pow_eq_zero (M := mG) (t := TG) (fun w hw => by
    obtain ⟨s, k, e⟩ := hG.exists_sub_eq w hw
    exact ⟨s, sub_eq_zero.1 (e.trans (by rw [zero_mul, mul_zero, add_zero]))⟩) h₂ hε habc
  have ha : IsUnit (κ n 0 * s 0) := by
    obtain ⟨x⟩ := ‹Nonempty G›
    generalize κ n 0 * s 0 = a at h₁ ⊢
    have hc : IsUnit ((a * s₁ : ℤ) : AddMonoid.End (G →₀ ℤ)) := by
      have e := IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨3, h₁⟩) hn
        ((Commute.refl _).sub_left (Int.cast_commute _ _)).neg_left
      rwa [neg_sub, add_sub_cancel] at e
    obtain ⟨R, hR⟩ := hc.exists_right_inv
    have e : a * (s₁ * R (Finsupp.single x 1) x) = 1 := by
      simpa using DFunLike.congr_fun (DFunLike.congr_fun hR (Finsupp.single x 1)) x
    exact .of_mul_eq_one _ e
  let m' (θ : Θ) : Subring.centralizer {d} :=
    ⟨m θ, Subring.mem_centralizer_iff.2 fun _ h' => h' ▸ h.commute θ⟩
  let T' (i : Bool) : Subring.centralizer {d} :=
    ⟨T i, Subring.mem_centralizer_iff.2 fun _ h' => h' ▸ h.commute_letter i⟩
  have hm (x : Θ → ℤ) : ((∑ θ, x θ • m' θ : Subring.centralizer {d}) : AddMonoid.End A) =
      ∑ θ, x θ • m θ := map_sum (Subring.subtype _) _ _
  obtain ⟨s₂, h₂⟩ := exists_pow_eq_zero (M := fun θ => (homotopyCon d).mk' (m' θ))
    (t := (homotopyCon d).mk' ∘ T') (fun w hw => by
    obtain ⟨s, k, e⟩ := h.exists_sub_eq w hw
    refine ⟨s, ?_⟩
    have e₁ : (homotopyCon d).mk' (∑ θ, v w θ • m' θ) =
        (homotopyCon d).mk' (s • (w.map T').prod) := by
      refine (RingCon.eq (homotopyCon d)).2 ⟨k, ?_⟩
      rw [← e, hm]
      refine congrArg _ ((map_zsmul (Subring.subtype _) (s : ℤ) _).trans
        (congrArg ((s : ℤ) • ·) ?_))
      exact (map_list_prod (Subring.subtype _) _).trans (by rw [List.map_map]; rfl)
    rw [Units.smul_def, map_sum, map_zsmul, map_list_prod, List.map_map] at e₁
    simpa only [map_zsmul] using! e₁) h₂ hε habc
  have hu : IsUnit ((homotopyCon d).mk' (∑ θ, n θ • m' θ)) := by
    have e := IsNilpotent.isUnit_add_left_of_commute ⟨3, h₂⟩
      ((ha.mul s₂.isUnit).map (Int.castRingHom (homotopyCon d).Quotient)) (Int.commute_cast _ _)
    simpa [map_sum] using! e
  rw [← hm]
  exact isHomologyIso_of_isUnit hu

end FurtherProofs.SkeinTriangle
