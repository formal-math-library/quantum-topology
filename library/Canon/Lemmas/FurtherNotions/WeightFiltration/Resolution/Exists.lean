/-
Near each point of a smooth variety a weighted set of functions has a centre.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Admissible
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Order
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule

/-!
# Existence of centres

Let a weighted set `E` of functions vanish at a point of a variety where there are coordinates. The
largest weight `w` for which each member of `E` of weight `c` vanishes at the point at least to the
order `c / w` is attained, so one of the derivatives `y` of the members of `E`, with the cost `w`
for each derivative, is a coordinate of weight `w`. It is the first member of a centre, and the
others are found in the same way on the hypersurface `y = 0`.

## Main definitions

* `FurtherNotions.WeightFiltration.orderIdeal`: the functions that vanish at a point to a given order.
* `FurtherNotions.WeightFiltration.IsCoordinateSystem`: coordinates at a point over given functions.

## Main results

* `FurtherNotions.WeightFiltration.exists_derivation_extension`: derivations extend to formally étale
  algebras.
* `FurtherNotions.WeightFiltration.exists_isCentre`: near the point, `E` has a centre.
-/

universe u

open IsLocalRing

namespace FurtherNotions.WeightFiltration

/-- Derivations with values in a module extend to formally étale algebras. -/
theorem exists_derivation_extension_module {A R N : Type*} [CommRing A] [Algebra ℚ A] [CommRing R]
    [Algebra ℚ R] [Algebra A R] [IsScalarTower ℚ A R] [Algebra.FormallyEtale A R] [AddCommGroup N]
    [Module ℚ N] [Module A N] [Module R N] [IsScalarTower A R N] [IsScalarTower ℚ A N]
    [IsScalarTower ℚ R N] (D : Derivation ℚ A N) :
    ∃ D' : Derivation ℚ R N, ∀ a, D' (algebraMap A R a) = D a := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ A R
  refine ⟨(h.lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D ℚ R), fun a ↦ ?_⟩
  have := h.lift_eq D.liftKaehlerDifferential (KaehlerDifferential.D ℚ A a)
  simpa using this

/-- Derivations extend to formally étale algebras, for instance to localisations. -/
theorem exists_derivation_extension {A R : Type*} [CommRing A] [Algebra ℚ A] [CommRing R]
    [Algebra ℚ R] [Algebra A R] [IsScalarTower ℚ A R] [Algebra.FormallyEtale A R]
    (D : Derivation ℚ A A) :
    ∃ D' : Derivation ℚ R R, ∀ a, D' (algebraMap A R a) = algebraMap A R (D a) :=
  exists_derivation_extension_module ((Algebra.linearMap A R).compDer D)

/-- **Euler's formula.** Let `E` be a derivation of a local ring that multiplies by `u` the
generators `x` of the maximal ideal modulo functions that it kills. Then it multiplies by `k u` the
elements of the `k`-th power of the maximal ideal, up to elements of the next power. -/
theorem euler_formula {B : Type*} [CommRing B] [IsLocalRing B] [Algebra ℚ B] {I : Ideal B}
    {X : Set B} {u : B} {E : Derivation ℚ B B} (hI : ∀ b ∈ I, E b ∈ I)
    (hE : ∀ b, E b ∈ maximalIdeal B) (hX : ∀ x ∈ X, E x = u * x)
    (hm : maximalIdeal B = I ⊔ Ideal.span X) (k : ℕ) {h : B} (hh : h ∈ maximalIdeal B ^ k) :
    E h - k * u * h ∈ I ⊔ maximalIdeal B ^ (k + 1) := by
  have h₁ {a : B} (ha : a ∈ maximalIdeal B) : E a - u * a ∈ I ⊔ maximalIdeal B ^ 2 := by
    rw [hm] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    clear ha
    have h₂ : E (b + c) - u * (b + c) = (E b - u * b) + (E c - u * c) := by
      rw [map_add]
      ring
    rw [h₂]
    refine add_mem (Ideal.mem_sup_left (sub_mem (hI b hb) (Ideal.mul_mem_left _ _ hb)))
      (Ideal.mem_sup_right ?_)
    clear h₂
    induction hc using Submodule.span_induction with
    | mem x hx => simp [hX x hx]
    | zero => simp
    | add x y _ _ hx hy =>
      have : E (x + y) - u * (x + y) = (E x - u * x) + (E y - u * y) := by
        rw [map_add]
        ring
      rw [this]
      exact add_mem hx hy
    | smul r x hx h =>
      have : E (r • x) - u * (r • x) = r * (E x - u * x) + x * E r := by
        rw [smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [this, pow_two]
      refine add_mem (Ideal.mul_mem_left _ _ (by rwa [← pow_two])) (Ideal.mul_mem_mul ?_ (hE r))
      rw [hm]
      exact Ideal.mem_sup_right hx
  have h₂ (i j : ℕ) {a b : B} (ha : a ∈ I ⊔ maximalIdeal B ^ i) (hb : b ∈ maximalIdeal B ^ j) :
      b * a ∈ I ⊔ maximalIdeal B ^ (i + j) := by
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 ha
    rw [mul_add, add_comm i j, pow_add]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hc))
      (Ideal.mem_sup_right (Ideal.mul_mem_mul hb hd))
  induction k generalizing h with
  | zero => simpa using Ideal.mem_sup_right (hE h)
  | succ k ih =>
    rw [pow_succ] at hh
    induction hh using Submodule.mul_induction_on' with
    | mem_mul_mem b hb a ha =>
      have : E (b * a) - (k + 1 : ℕ) * u * (b * a) =
          a * (E b - k * u * b) + b * (E a - u * a) := by
        rw [E.leibniz, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      rw [this]
      refine add_mem (h₂ (k + 1) 1 (ih hb) (by simpa using ha)) ?_
      convert h₂ 2 k (h₁ ha) hb using 3
      ring
    | add x _ y _ hx hy =>
      have : E (x + y) - (k + 1 : ℕ) * u * (x + y) =
          (E x - (k + 1 : ℕ) * u * x) + (E y - (k + 1 : ℕ) * u * y) := by
        rw [map_add]
        ring
      rw [this]
      exact add_mem hx hy

/-- Let `x i`, for `i ∈ s`, be coordinates at the point over the functions `P`, with derivations
`D i`. Functions all of whose iterated derivatives vanish at the point are combinations of the
members of `P`. -/
theorem subset_span_of_derivations {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra ℚ B] {κ : Type*} {s : Finset κ} {x : κ → B} {D : κ → Derivation ℚ B B} {P : List B}
    {u : B} (hu : IsUnit u) (hDP : ∀ i ∈ s, ∀ y ∈ P, D i y = 0) (hxx : ∀ i ∈ s, D i (x i) = u)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D i (x j) = 0)
    (hm : maximalIdeal B = Ideal.span {y | y ∈ P} ⊔ Ideal.span (x '' s)) {S : Set B}
    (hS : S ⊆ maximalIdeal B) (hDS : ∀ i ∈ s, ∀ h ∈ S, D i h ∈ S) :
    S ⊆ Ideal.span {y | y ∈ P} := by
  set I := Ideal.span {y | y ∈ P} with hIdef
  have hx (i : κ) (hi : i ∈ s) : x i ∈ maximalIdeal B := by
    rw [hm]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi, rfl⟩)
  let E : Derivation ℚ B B := ∑ i ∈ s, x i • D i
  have hE (b : B) : E b = ∑ i ∈ s, x i * D i b := by
    have := congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i ↦ x i • D i) s) b
    rw [Finset.sum_apply] at this
    exact this
  have hEP (y : B) (hy : y ∈ P) : E y = 0 := by
    rw [hE]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hDP i hi y hy, mul_zero]
  have hEI (b : B) (hb : b ∈ I) : E b ∈ I := by
    induction hb using Submodule.span_induction with
    | mem y hy => simp [hEP y hy]
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r y hy h =>
      rw [smul_eq_mul, E.leibniz]
      exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hy)
  have key := euler_formula (I := I) (X := x '' s) (u := u) (E := E) hEI
    (fun b ↦ by
      rw [hE]
      exact Ideal.sum_mem _ fun i hi ↦ Ideal.mul_mem_right _ _ (hx i hi))
    (by
      rintro _ ⟨j, hj, rfl⟩
      rw [hE, Finset.sum_eq_single_of_mem j hj fun i hi hij ↦ by rw [hxy i hi j hj hij, mul_zero],
        hxx j hj, mul_comm]) hm
  have hSk (k : ℕ) : S ⊆ (I ⊔ maximalIdeal B ^ (k + 1) : Ideal B) := by
    induction k with
    | zero => exact fun h hh ↦ Ideal.mem_sup_right (by simpa using hS hh)
    | succ k ih =>
      intro h hh
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (ih hh)
      refine add_mem (Ideal.mem_sup_left hb) ?_
      have h₁ : E (b + c) ∈ I ⊔ maximalIdeal B ^ (k + 1 + 1) := by
        rw [hE]
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.1 (ih (hDS i hi _ hh))
        rw [← had, mul_add, pow_succ']
        exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
          (Ideal.mem_sup_right (Ideal.mul_mem_mul (hx i hi) hd))
      have h₂ : ((k + 1 : ℕ) : B) * u * c ∈ I ⊔ maximalIdeal B ^ (k + 1 + 1) := by
        have : ((k + 1 : ℕ) : B) * u * c =
            E (b + c) - E b - (E c - ((k + 1 : ℕ) : B) * u * c) := by
          rw [map_add]
          ring
        rw [this]
        exact sub_mem (sub_mem h₁ (Ideal.mem_sup_left (hEI b hb))) (key (k + 1) hc)
      have h₃ : IsUnit (((k + 1 : ℕ) : B) * u) := by
        refine IsUnit.mul ?_ hu
        have : IsUnit (algebraMap ℚ B ((k + 1 : ℕ) : ℚ)) :=
          (IsUnit.mk0 _ (by exact_mod_cast k.succ_ne_zero)).map _
        rwa [map_natCast] at this
      exact (Ideal.unit_mul_mem_iff_mem _ h₃).1 h₂
  intro h hh
  rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
  have h₁ := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ I) (maximalIdeal B)
    (maximalIdeal.isMaximal B).ne_top
  rw [← Submodule.mem_bot (R := B), ← h₁, Submodule.mem_iInf]
  intro k
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (hSk k hh)
  have h₂ : Ideal.Quotient.mk I (b + c) = c • 1 := by
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_add, Algebra.smul_def, mul_one]
    rfl
  rw [h₂]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right k.le_succ hc) Submodule.mem_top

/-! ### Order of vanishing at a point -/

section Order

variable {A κ : Type*} [CommRing A] [Algebra ℚ A]

/-- The functions whose iterated derivatives by the `D i`, `i ∈ s`, vanish at `p` as long as fewer
than `k` derivatives are taken. -/
def orderIdeal (D : κ → Derivation ℚ A A) (s : Finset κ) (p : Ideal A) : ℕ → Ideal A
  | 0 => ⊤
  | k + 1 =>
    { carrier := {h | h ∈ p ∧ h ∈ orderIdeal D s p k ∧ ∀ i ∈ s, D i h ∈ orderIdeal D s p k}
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, fun i hi ↦ by
        rw [map_add]
        exact add_mem (ha.2.2 i hi) (hb.2.2 i hi)⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, fun i _ ↦ by simp⟩
      smul_mem' := fun c a ha ↦ ⟨Ideal.mul_mem_left _ _ ha.1, Ideal.mul_mem_left _ _ ha.2.1,
        fun i hi ↦ by
          rw [smul_eq_mul, (D i).leibniz]
          exact add_mem (Ideal.mul_mem_left _ _ (ha.2.2 i hi)) (Ideal.mul_mem_right _ _ ha.2.1)⟩ }

variable {D : κ → Derivation ℚ A A} {s : Finset κ} {p : Ideal A}

/-- The definition of `orderIdeal`, written out. -/
theorem mem_orderIdeal_succ {k : ℕ} {h : A} : h ∈ orderIdeal D s p (k + 1) ↔
    h ∈ p ∧ h ∈ orderIdeal D s p k ∧ ∀ i ∈ s, D i h ∈ orderIdeal D s p k :=
  Iff.rfl

/-- Combinations of the derivations see no smaller order of vanishing. -/
theorem orderIdeal_le {D' : κ → Derivation ℚ A A} {s' : Finset κ}
    (h : ∀ i ∈ s', ∃ j ∈ s, ∃ k ∈ s, ∃ a b : A, D' i = a • D j - b • D k) (n : ℕ) :
    orderIdeal D s p n ≤ orderIdeal D' s' p n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro g hg
    rw [mem_orderIdeal_succ] at hg
    refine ⟨hg.1, ih hg.2.1, fun i hi ↦ ih ?_⟩
    obtain ⟨j, hj, k, hk, a, b, h⟩ := h i hi
    rw [h]
    exact sub_mem (Ideal.mul_mem_left _ _ (hg.2.2 j hj)) (Ideal.mul_mem_left _ _ (hg.2.2 k hk))

/-- A function that vanishes at `p` exactly to the order `k + 1` has an iterated derivative that
vanishes there exactly to the order `1`. -/
theorem exists_apply_notMem {w : ℚ} (hw : 0 < w) {F : Set (ℚ × A)}
    (hF : ∀ i ∈ s, ∀ q ∈ F, w < q.1 → (q.1 - w, D i q.2) ∈ F) {k : ℕ} {g : A}
    (hg : (((k + 1 : ℕ) : ℚ) * w, g) ∈ F) (h₁ : g ∈ orderIdeal D s p (k + 1))
    (h₂ : g ∉ orderIdeal D s p (k + 2)) : ∃ y ∈ p, (w, y) ∈ F ∧ ∃ i ∈ s, D i y ∉ p := by
  induction k generalizing g with
  | zero =>
    have : ∃ i ∈ s, D i g ∉ orderIdeal D s p 1 := by
      by_contra! h
      exact h₂ ⟨h₁.1, h₁, h⟩
    obtain ⟨i, hi, h⟩ := this
    refine ⟨g, h₁.1, by simpa using hg, i, hi, fun h' ↦ h ⟨h', ?_, fun _ _ ↦ ?_⟩⟩ <;>
    exact Submodule.mem_top
  | succ k ih =>
    have : ∃ i ∈ s, D i g ∉ orderIdeal D s p (k + 2) := by
      by_contra! h
      exact h₂ ⟨h₁.1, h₁, h⟩
    obtain ⟨i, hi, h⟩ := this
    refine ih ?_ (h₁.2.2 i hi) h
    convert hF i hi _ hg ?_ using 2
    · push_cast
      ring
    · push_cast
      nlinarith

end Order

/-! ### Existence -/

/-- The functions `x i`, `i ∈ s`, are **coordinates** at the prime `p` over the functions `P`: they
and `P` generate `p` near the point, and the derivations `D i`, which kill `P`, are multiples of the
partial derivatives by a function `u` that does not vanish at the point. -/
structure IsCoordinateSystem {A κ : Type*} [CommRing A] [Algebra ℚ A] (p : Ideal A) (x : κ → A)
    (s : Finset κ) (D : κ → Derivation ℚ A A) (u : A) (P : List A) : Prop where
  notMem : u ∉ p
  mem : ∀ i ∈ s, x i ∈ p
  mem_of_mem : ∀ y ∈ P, y ∈ p
  apply_eq_zero : ∀ i ∈ s, ∀ y ∈ P, D i y = 0
  apply_self : ∀ i ∈ s, D i (x i) = u
  apply_ne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → D i (x j) = 0
  exists_mul_mem : ∀ g ∈ p, ∃ t ∉ p, t * g ∈ Ideal.span {y | y ∈ P} ⊔ Ideal.span (x '' s)

section Exists

variable {A κ : Type*} [CommRing A] [Algebra ℚ A] {p : Ideal A} {x : κ → A} {s : Finset κ}
  {D : κ → Derivation ℚ A A} {u : A} {P : List A}

/-- The image of a list spans the image of the ideal that the list spans. -/
theorem span_mem_map {A R : Type*} [CommRing A] [CommRing R] (φ : A →+* R) (P : List A) :
    Ideal.span {y | y ∈ P.map φ} = (Ideal.span {y | y ∈ P}).map φ := by
  rw [Ideal.map_span]
  congr 1
  ext y
  simp

/-- A derivation that maps the generators of an ideal into a larger ideal maps the ideal into it. -/
theorem apply_mem_of_mem_span {X : Set A} (hX : X ⊆ p) {δ : Derivation ℚ A A}
    (hδ : ∀ z ∈ X, δ z ∈ p) {h : A} (hh : h ∈ Ideal.span X) : δ h ∈ p := by
  induction hh using Submodule.span_induction with
  | mem z hz => exact hδ z hz
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul r z hz h =>
    rw [smul_eq_mul, δ.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (Ideal.span_le.2 hX hz))

/-- Near the point, the functions that vanish there to all orders are combinations of the members
of `P`. -/
theorem IsCoordinateSystem.exists_mul_mem_span [IsNoetherianRing A] [p.IsPrime]
    (h : IsCoordinateSystem p x s D u P) :
    ∃ f ∉ p, ∀ g, (∀ n, g ∈ orderIdeal D s p n) → f * g ∈ Ideal.span {y | y ∈ P} := by
  classical
  let B := Localization.AtPrime p
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing p.primeCompl B inferInstance
  choose D' hD' using fun i ↦ exists_derivation_extension (R := B) (D i)
  have hmap := span_mem_map (algebraMap A B) P
  have hunit {t : A} (ht : t ∉ p) : IsUnit (algebraMap A B t) :=
    IsLocalization.map_units B (⟨t, ht⟩ : p.primeCompl)
  have hmem {t : A} (ht : t ∈ p) : algebraMap A B t ∈ maximalIdeal B := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ ht
  have key := subset_span_of_derivations (B := B) (s := s) (x := fun i ↦ algebraMap A B (x i))
    (D := D') (P := P.map (algebraMap A B)) (u := algebraMap A B u)
    (S := algebraMap A B '' {g | ∀ n, g ∈ orderIdeal D s p n}) (hunit h.notMem) ?_ ?_ ?_ ?_ ?_ ?_
  · have hloc (g : A) (hg : ∀ n, g ∈ orderIdeal D s p n) :
        ∃ t ∉ p, t * g ∈ Ideal.span {y | y ∈ P} := by
      have := key ⟨g, hg, rfl⟩
      rwa [hmap, SetLike.mem_coe,
        IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl] at this
    obtain ⟨T, hT⟩ := IsNoetherian.noetherian (⨅ n, orderIdeal D s p n)
    have hTK (g : A) (hg : g ∈ T) (n : ℕ) : g ∈ orderIdeal D s p n := by
      have := Submodule.subset_span (R := A) (Finset.mem_coe.2 hg)
      rw [hT] at this
      exact (Submodule.mem_iInf _).1 this n
    choose! t ht htg using fun g hg ↦ hloc g (hTK g hg)
    refine ⟨∏ g ∈ T, t g, fun h' ↦ ?_, fun g hg ↦ ?_⟩
    · obtain ⟨g, hg, hg'⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).1 h'
      exact ht g hg hg'
    · refine (Submodule.span_le.2 fun g hg ↦ ?_ : Submodule.span A (T : Set A) ≤
        Submodule.comap (LinearMap.mulLeft A (∏ g ∈ T, t g)) (Ideal.span {y | y ∈ P}))
        (hT.ge ((Submodule.mem_iInf _).2 hg))
      change (∏ g ∈ T, t g) * g ∈ Ideal.span {y | y ∈ P}
      rw [← Finset.prod_erase_mul T t hg, mul_assoc]
      exact Ideal.mul_mem_left _ _ (htg g hg)
  · intro i hi y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [hD', h.apply_eq_zero i hi z hz, map_zero]
  · intro i hi
    rw [hD', h.apply_self i hi]
  · intro i hi j hj hij
    rw [hD', h.apply_ne i hi j hj hij, map_zero]
  · refine le_antisymm ?_ (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro g hg
      obtain ⟨t, ht, htg⟩ := h.exists_mul_mem g hg
      have := Ideal.mem_map_of_mem (algebraMap A B) htg
      rw [Ideal.map_sup, ← hmap, Ideal.map_span, map_mul, ← Set.image_comp] at this
      exact (Ideal.unit_mul_mem_iff_mem _ (hunit ht)).1 this
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hmem (h.mem_of_mem z hz)
    · rintro _ ⟨i, hi, rfl⟩
      exact hmem (h.mem i hi)
  · rintro _ ⟨g, hg, rfl⟩
    exact hmem (hg 1).1
  · rintro i hi _ ⟨g, hg, rfl⟩
    exact ⟨D i g, fun n ↦ (hg (n + 1)).2.2 i hi, (hD' i g).symm⟩

/-- A coordinate `y` over `P` takes the place of one of the coordinates. -/
theorem IsCoordinateSystem.erase [DecidableEq κ] [p.IsPrime] (h : IsCoordinateSystem p x s D u P)
    {y : A} (hy : y ∈ p) {j : κ} (hj : j ∈ s) (hjy : D j y ∉ p) :
    IsCoordinateSystem p x (s.erase j) (fun i ↦ D j y • D i - D i y • D j) (D j y * u)
      (y :: P) where
  notMem h' := (Ideal.IsPrime.mem_or_mem ‹_› h').elim hjy h.notMem
  mem i hi := h.mem i (Finset.mem_of_mem_erase hi)
  mem_of_mem z hz := by
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [hy, h.mem_of_mem z hz]
  apply_eq_zero i hi z hz := by
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [mul_comm]
    · simp [h.apply_eq_zero i (Finset.mem_of_mem_erase hi) z hz, h.apply_eq_zero j hj z hz]
  apply_self i hi := by
    simp [h.apply_self i (Finset.mem_of_mem_erase hi),
      h.apply_ne j hj i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm]
  apply_ne i hi k hk hik := by
    simp [h.apply_ne i (Finset.mem_of_mem_erase hi) k (Finset.mem_of_mem_erase hk) hik,
      h.apply_ne j hj k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm]
  exists_mul_mem g hg := by
    have hs : Ideal.span (x '' s) = Ideal.span {x j} ⊔ Ideal.span (x '' s.erase j) := by
      rw [← Ideal.span_union, ← Set.image_singleton, ← Set.image_union, ← Finset.coe_singleton,
        ← Finset.coe_union, ← Finset.insert_eq, Finset.insert_erase hj]
    have hsplit (g : A) (hg : g ∈ p) : ∃ t ∉ p, ∃ c, ∃ r ∈ Ideal.span {z | z ∈ P} ⊔
        Ideal.span (x '' s.erase j), t * g = r + x j * c := by
      obtain ⟨t, ht, htg⟩ := h.exists_mul_mem g hg
      rw [hs, sup_left_comm, sup_comm] at htg
      obtain ⟨r, hr, c, hc, hrc⟩ := Submodule.mem_sup.1 htg
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hc
      exact ⟨t, ht, c, r, hr, hrc.symm⟩
    obtain ⟨t, ht, c, r, hr, hrc⟩ := hsplit y hy
    have hc : c ∉ p := by
      intro hc
      have h₁ : D j r ∈ p := by
        rw [← Ideal.span_union] at hr
        refine apply_mem_of_mem_span (X := {z | z ∈ P} ∪ x '' s.erase j) ?_ ?_ hr
        · rintro _ (hz | ⟨i, hi, rfl⟩)
          exacts [h.mem_of_mem _ hz, h.mem i (Finset.mem_of_mem_erase hi)]
        · rintro _ (hz | ⟨i, hi, rfl⟩)
          · simp [h.apply_eq_zero j hj _ hz]
          · simp [h.apply_ne j hj i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm]
      have h₂ : t * D j y = D j r + (c * u + x j * D j c) - y * D j t := by
        have := congrArg (D j) hrc
        simp only [map_add, Derivation.leibniz, smul_eq_mul, h.apply_self j hj] at this
        linear_combination this
      have h₃ : t * D j y ∈ p := by
        rw [h₂]
        exact sub_mem (add_mem h₁ (add_mem (Ideal.mul_mem_right _ _ hc)
          (Ideal.mul_mem_right _ _ (h.mem j hj)))) (Ideal.mul_mem_right _ _ hy)
      exact (Ideal.IsPrime.mem_or_mem ‹_› h₃).elim ht hjy
    obtain ⟨t', ht', c', r', hr', hrc'⟩ := hsplit g hg
    refine ⟨c * t', fun h' ↦ (Ideal.IsPrime.mem_or_mem ‹_› h').elim hc ht', ?_⟩
    have h₁ : c * t' * g = c * r' + c' * (t * y - r) := by
      linear_combination c * hrc' - c' * hrc
    rw [h₁, span_mem_cons, sup_assoc]
    refine add_mem (Ideal.mul_mem_left _ _ (le_sup_right (α := Ideal A) hr'))
      (Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left
        (Ideal.mem_span_singleton_self y))) (le_sup_right (α := Ideal A) hr)))

/-- Derivatives stay derivatives in formally étale algebras. -/
theorem derived.map {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra A R] [IsScalarTower ℚ A R]
    [Algebra.FormallyEtale A R] {w : ℚ} {E : Set (ℚ × A)} {c : ℚ} {g : A}
    (h : derived P w E c g) : derived (P.map (algebraMap A R)) w
      (Prod.map id (algebraMap A R) '' E) c (algebraMap A R g) := by
  induction h with
  | of h => exact .of ⟨_, h, rfl⟩
  | deriv D hD hc _ ih =>
    obtain ⟨D', hD'⟩ := exists_derivation_extension (R := R) D
    rw [← hD']
    refine .deriv D' (fun y hy ↦ ?_) hc ih
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [hD', hD z hz, map_zero]

/-- The weights of derivatives are differences of old weights and multiples of `w`. -/
theorem derived.weight_mem {w : ℚ} {E : Set (ℚ × A)} {C : Set ℚ} (hE : ∀ q ∈ E, 0 < q.1 ∧ q.1 ∈ C)
    {c : ℚ} {g : A} (h : derived P w E c g) : 0 < c ∧ ∃ b ∈ C, ∃ n : ℕ, c = b - n * w := by
  induction h with
  | @of c g h => exact ⟨(hE _ h).1, c, (hE _ h).2, 0, by simp⟩
  | deriv D _ hc _ ih =>
    obtain ⟨-, b, hb, n, rfl⟩ := ih
    exact ⟨sub_pos.2 hc, b, hb, n + 1, by push_cast; ring⟩

end Exists

/-- **Existence of centres**, over the functions `P`. -/
theorem IsCoordinateSystem.exists_isCentre {A : Type u} {κ : Type*} [CommRing A] [Algebra ℚ A]
    [IsNoetherianRing A] {p : Ideal A} [p.IsPrime] {x : κ → A} {s : Finset κ}
    {D : κ → Derivation ℚ A A} {u : A} {P : List A} (h : IsCoordinateSystem p x s D u P) {C : Set ℚ}
    (hC : C.Finite) {E : Set (ℚ × A)} (hE : ∀ q ∈ E, 0 < q.1 ∧ q.1 ∈ C) {w₀ : ℚ} (hw₀ : 0 < w₀)
    (hord : ∀ q ∈ E, ∀ k : ℕ, k * w₀ < q.1 → q.2 ∈ orderIdeal D s p (k + 1)) :
    ∃ f ∉ p, ∃ l : List (A × ℚ), l.length ≤ s.card ∧ (l.Pairwise fun q r ↦ r.2 ≤ q.2) ∧
      (∀ q ∈ l, q.1 ∈ p ∧ 0 < q.2 ∧ q.2 ≤ w₀) ∧
      ∀ (R : Type u) [CommRing R] [Algebra ℚ R] [Algebra A R] [IsScalarTower ℚ A R]
        [Algebra.FormallyEtale A R], IsUnit (algebraMap A R f) →
        IsCentre (P.map (algebraMap A R)) (Prod.map id (algebraMap A R) '' E)
          (l.map (Prod.map (algebraMap A R) id)) := by
  classical
  induction s using Finset.strongInduction generalizing D u P C E w₀ with
  | H s ih =>
  let T : Set ℚ :=
    {w | 0 < w ∧ ∃ q ∈ E, ∃ k : ℕ, q.1 = (k + 1) * w ∧ q.2 ∉ orderIdeal D s p (k + 2)}
  have hT (w : ℚ) (hw : 0 < w) (hwT : ∀ x ∈ T, x ≤ w) (q) (hq : q ∈ E) (k : ℕ) (hk : k * w < q.1) :
      q.2 ∈ orderIdeal D s p (k + 1) := by
    rcases k with _ | k
    · exact hord q hq 0 (by simpa using (hE q hq).1)
    · by_contra hk'
      have hk₀ : (0 : ℚ) < k + 1 := by positivity
      have := hwT (q.1 / (k + 1)) ⟨div_pos (hE q hq).1 hk₀, q, hq, k, by field_simp, hk'⟩
      rw [div_le_iff₀ hk₀] at this
      push_cast at hk
      linarith
  rcases T.eq_empty_or_nonempty with hT₀ | ⟨w₁, hw₁⟩
  · obtain ⟨f, hf, hfE⟩ := h.exists_mul_mem_span
    refine ⟨f, hf, [], Nat.zero_le _, .nil, by simp, fun R _ _ _ _ _ hfR ↦ .nil ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have := hfE q.2 fun n ↦ ?_
    · have hq' := Ideal.mem_map_of_mem (algebraMap A R) this
      rw [map_mul, ← span_mem_map] at hq'
      exact (Ideal.unit_mul_mem_iff_mem _ hfR).1 hq'
    · rcases n with _ | n
      · exact Submodule.mem_top
      · have hn : (0 : ℚ) < n + 1 := by positivity
        refine hT (q.1 / (n + 1)) (div_pos (hE q hq).1 hn) (by simp [hT₀]) q hq n ?_
        rw [mul_div_assoc', div_lt_iff₀ hn]
        linarith [(hE q hq).1]
  · -- the largest weight
    obtain ⟨w, ⟨hw, q, hq, k, hk, hqk⟩, hwT⟩ : ∃ w ∈ T, ∀ x ∈ T, x ≤ w := by
      have hfin : {x ∈ T | w₁ ≤ x}.Finite := by
        refine (hC.biUnion fun c _ ↦ (Set.finite_le_nat ⌈c / w₁⌉₊).image
          fun n : ℕ ↦ c / (n + 1)).subset ?_
        rintro x ⟨⟨hx, q, hq, n, hn, -⟩, hwx⟩
        refine Set.mem_biUnion (hE q hq).2 ⟨n, ?_, ?_⟩
        · have : (n : ℚ) ≤ ⌈q.1 / w₁⌉₊ := by
            refine le_trans ?_ (Nat.le_ceil _)
            rw [le_div_iff₀ hw₁.1, hn]
            nlinarith [hw₁.1]
          exact_mod_cast this
        · rw [hn]
          field_simp
      obtain ⟨w, hw, hwmax⟩ := Set.exists_max_image _ id hfin ⟨w₁, hw₁, le_rfl⟩
      refine ⟨w, hw.1, fun x hx ↦ ?_⟩
      rcases le_total w₁ x with h | h
      exacts [hwmax x ⟨hx, h⟩, h.trans hw.2]
    have hww₀ : w ≤ w₀ := by
      by_contra! h
      refine hqk (hord q hq (k + 1) ?_)
      rw [hk]
      push_cast
      exact mul_lt_mul_of_pos_left h (by positivity)
    -- the derivatives
    let F : Set (ℚ × A) := {q | derived P w E q.1 q.2 ∧
      ∀ k : ℕ, k * w < q.1 → q.2 ∈ orderIdeal D s p (k + 1)}
    have hEF : E ⊆ F := fun q hq ↦ ⟨.of hq, hT w hw hwT q hq⟩
    have hF (i) (hi : i ∈ s) (q) (hq : q ∈ F) (hwq : w < q.1) : (q.1 - w, D i q.2) ∈ F := by
      refine ⟨.deriv _ (h.apply_eq_zero i hi) hwq hq.1, fun k hk ↦ (hq.2 (k + 1) ?_).2.2 i hi⟩
      push_cast
      linarith
    obtain ⟨y, hy, hyF, j, hj, hjy⟩ := exists_apply_notMem hw hF (k := k) (g := q.2) (by
      rw [Nat.cast_succ, ← hk]
      exact hEF hq) (hT w hw hwT q hq k (by rw [hk]; linarith)) hqk
    have hord' (q) (hq : q ∈ F) (k : ℕ) (hk : k * w < q.1) : q.2 ∈ orderIdeal
        (fun i ↦ D j y • D i - D i y • D j) (s.erase j) p (k + 1) :=
      orderIdeal_le (fun i hi ↦ ⟨i, Finset.mem_of_mem_erase hi, j, hj, _, _, rfl⟩) _ (hq.2 k hk)
    obtain ⟨f, hf, l, hls, hl, hlw, hlR⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
      (h.erase hy hj hjy) (finite_sub_mul hC hw) (E := F) (fun q hq ↦ (hq.1.weight_mem hE).imp_right
        fun h ↦ ⟨(hq.1.weight_mem hE).1, h⟩) hw hord'
    refine ⟨f * D j y, fun h' ↦ (Ideal.IsPrime.mem_or_mem ‹_› h').elim hf hjy, (y, w) :: l,
      ?_, List.pairwise_cons.2 ⟨fun q hq ↦ (hlw q hq).2.2, hl⟩, fun q hq ↦ ?_, ?_⟩
    · rw [List.length_cons, ← Finset.card_erase_add_one hj]
      exact Nat.succ_le_succ hls
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [⟨hy, hw, hww₀⟩, ⟨(hlw q hq).1, (hlw q hq).2.1, (hlw q hq).2.2.trans hww₀⟩]
    intro R _ _ _ _ _ hR
    rw [map_mul, IsUnit.mul_iff] at hR
    specialize hlR R hR.1
    obtain ⟨δ, hδ⟩ := exists_derivation_extension (R := R) (D j)
    obtain ⟨v, hv⟩ := hR.2.exists_left_inv
    have hδP : ∀ z ∈ P.map (algebraMap A R), (v • δ) z = 0 := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      rw [Derivation.smul_apply, hδ, h.apply_eq_zero j hj a ha, map_zero, smul_zero]
    have hδy : (v • δ) (algebraMap A R y) = 1 := by
      rw [Derivation.smul_apply, hδ, smul_eq_mul, hv]
    have hlw' : ∀ q ∈ l.map (Prod.map (algebraMap A R) id), q.2 ≤ w := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      exact (hlw a ha).2.2
    have hFE : Prod.map id (algebraMap A R) '' F ⊆
        {q | derived (P.map (algebraMap A R)) w (Prod.map id (algebraMap A R) '' E) q.1 q.2} := by
      rintro _ ⟨q, hq, rfl⟩
      exact hq.1.map
    have hadm : ∀ q ∈ Prod.map id (algebraMap A R) '' F,
        q.2 ∈ weightIdeal ((algebraMap A R y, w) :: l.map (Prod.map (algebraMap A R) id)) q.1 ⊔
          Ideal.span {z | z ∈ P.map (algebraMap A R)} := by
      intro q hq
      refine mem_weightIdeal_cons_sup hw hδP hδy hlw' ?_ (fun q hq ↦ hlR.mem_weightIdeal hq) hq
      rintro _ ⟨q, hq, rfl⟩ hwq
      refine ⟨_, hR.2, _, hF j hj q hq hwq, Prod.ext rfl ?_⟩
      change algebraMap A R (D j q.2) = algebraMap A R (D j y) * (v • δ) (algebraMap A R q.2)
      rw [Derivation.smul_apply, hδ, smul_eq_mul, ← mul_assoc, mul_comm _ v, hv, one_mul]
    refine .cons hw hyF.1.map ⟨_, hδP, hδy⟩ hlw' (hlR.mono hFE fun q hq ↦ ⟨?_, ?_⟩)
    · refine derived.pos ?_ hq
      rintro _ ⟨q, hq, rfl⟩
      exact (hE q hq).1
    · refine weightIdeal_cons_sup_le _ w _ _ q.1 (derived.mem_weightIdeal hw.le (fun r hr ↦ ?_)
        (fun r hr ↦ hadm r (Set.image_mono hEF hr)) hq)
      rcases List.mem_cons.1 hr with rfl | hr
      exacts [le_rfl, hlw' r hr]

/-- **Existence of centres.** Let `x i` be coordinates at the prime `p` of a noetherian ring `A`,
and let `E` be a weighted set of functions that vanish at `p`, with finitely many positive weights.
Then there are a list `l` of functions that vanish at `p`, ordered by decreasing weight, and a
function `f` that does not vanish at `p`, such that `l` is a centre of `E` wherever `f` is a unit:
in every localisation, and in every formally étale algebra, in which `f` is invertible. -/
theorem exists_isCentre {A : Type u} {κ : Type*} [CommRing A] [Algebra ℚ A] [IsNoetherianRing A]
    {p : Ideal A} [p.IsPrime] {x : κ → A} {s : Finset κ} {D : κ → Derivation ℚ A A} {u : A}
    (h : IsCoordinateSystem p x s D u []) {E : Set (ℚ × A)} (hE : (Prod.fst '' E).Finite)
    (hEp : ∀ q ∈ E, 0 < q.1 ∧ q.2 ∈ p) :
    ∃ f ∉ p, ∃ l : List (A × ℚ), l.length ≤ s.card ∧ (l.Pairwise fun q r ↦ r.2 ≤ q.2) ∧
      (∀ q ∈ l, q.1 ∈ p ∧ 0 < q.2) ∧
      ∀ (R : Type u) [CommRing R] [Algebra ℚ R] [Algebra A R] [IsScalarTower ℚ A R]
        [Algebra.FormallyEtale A R], IsUnit (algebraMap A R f) →
        IsCentre [] (Prod.map id (algebraMap A R) '' E)
          (l.map (Prod.map (algebraMap A R) id)) := by
  obtain ⟨b, hb⟩ := hE.bddAbove
  have hb₁ : 0 < max b 1 := by positivity
  have hord (q) (hq : q ∈ E) (k : ℕ) (hk : k * max b 1 < q.1) :
      q.2 ∈ orderIdeal D s p (k + 1) := by
    have hq' : q.1 ≤ max b 1 := (hb ⟨q, hq, rfl⟩).trans (le_max_left b 1)
    obtain rfl : k = 0 := by
      by_contra hk₀
      have : (1 : ℚ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk₀
      nlinarith
    exact ⟨(hEp q hq).2, Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩
  obtain ⟨f, hf, l, hls, hl, hlp, hlR⟩ := h.exists_isCentre hE
    (fun q hq ↦ ⟨(hEp q hq).1, q, hq, rfl⟩) hb₁ hord
  exact ⟨f, hf, l, hls, hl, fun q hq ↦ ⟨(hlp q hq).1, (hlp q hq).2.1⟩, hlR⟩

end FurtherNotions.WeightFiltration
