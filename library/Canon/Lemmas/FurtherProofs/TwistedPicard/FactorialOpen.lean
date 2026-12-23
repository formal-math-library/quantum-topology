/-
Line bundles on the open subsets of a factorial affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Mathlib.RingTheory.Prime
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Line bundles on open parts of a factorial affine scheme

Line bundles on an open part of the spectrum of a factorial ring are trivial: a generator off a
prime divisor becomes one at the generic point of the divisor after multiplication by a power of the
equation, and then it is one at all its points.

## Main results

* `TwistedPicard.exists_isGenerator_of_factorial`
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme.Modules PrimeSpectrum Set

noncomputable section

namespace TwistedPicard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (j : Y ⟶ Spec R)

/-- The elements of the ring as functions on an open set. -/
def functionOn (V : Y.Opens) : R →+* Γ(Y, V) :=
  ((Scheme.ΓSpecIso R).inv ≫ j.appLE ⊤ V le_top).hom

theorem res_functionOn {V W : Y.Opens} (h : W ≤ V) (r : R) :
    Y.presheaf.map (homOfLE h).op (functionOn j V r) = functionOn j W r :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map j (U := ⊤) (V := V) le_top (homOfLE h).op)
    ((Scheme.ΓSpecIso R).inv r)

theorem appLE_algebraMap {U : (Spec R).Opens} {V : Y.Opens} (h : V ≤ j ⁻¹ᵁ U) (r : R) :
    j.appLE U V h (algebraMap R Γ(Spec R, U) r) = functionOn j V r :=
  ConcreteCategory.congr_hom (Scheme.Hom.map_appLE j h (homOfLE (le_top : U ≤ ⊤)).op)
    ((Scheme.ΓSpecIso R).inv r)

/-- The points where an element of the ring has no zero. -/
theorem basicOpen_functionOn (V : Y.Opens) (f : R) :
    Y.basicOpen (functionOn j V f) = V ⊓ j ⁻¹ᵁ basicOpen f := by
  rw [← basicOpen_eq_of_affine f]
  exact Scheme.basicOpen_appLE j V ⊤ le_top _

theorem isUnit_functionOn {V : Y.Opens} {f : R} (h : V ≤ j ⁻¹ᵁ basicOpen f) :
    IsUnit (functionOn j V f) := by
  rw [← appLE_algebraMap j h]
  exact (IsLocalization.Away.algebraMap_isUnit f).map (j.appLE _ V h).hom

/-- Where an element of the ring is invertible as a function it has no zero. -/
theorem le_of_isUnit_functionOn {V : Y.Opens} {f : R} (h : IsUnit (functionOn j V f)) :
    V ≤ j ⁻¹ᵁ basicOpen f := by
  rw [← inf_eq_left, ← basicOpen_functionOn, Scheme.basicOpen_of_isUnit _ h]

variable [IsOpenImmersion j]

theorem functionOn_injective [IsDomain R] (V : Y.Opens) [hV : Nonempty V] :
    Function.Injective (functionOn j V) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
  by_contra h
  obtain ⟨x⟩ := hV
  obtain ⟨_, hr', ⟨y, hy, rfl⟩⟩ := nonempty_preirreducible_inter (basicOpen r).2 (j ''ᵁ V).2
    ⟨⊥, show (r : R) ∉ (⊥ : Ideal R) from h⟩ ⟨j x.1, x.1, x.2, rfl⟩
  have h1 := basicOpen_functionOn j V r
  rw [hr, Scheme.basicOpen_zero] at h1
  exact h1.ge ⟨hy, hr'⟩

/-- Functions near a principal open set are fractions on it. -/
theorem exists_fraction {V : Y.Opens} (a : Γ(Y, V)) {f : R} (hV : j ⁻¹ᵁ basicOpen f ≤ V)
    (hf : basicOpen f ≤ j ''ᵁ V) : ∃ (n : ℕ) (r : R), functionOn j (j ⁻¹ᵁ basicOpen f) f ^ n *
      Y.presheaf.map (homOfLE hV).op a = functionOn j _ r := by
  let b : Γ(Spec R, basicOpen f) := (Spec R).presheaf.map (homOfLE hf).op ((j.appIso V).inv a)
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f b
  refine ⟨n, r, ?_⟩
  have h1 := congrArg (j.appLE _ (j ⁻¹ᵁ basicOpen f) le_rfl) hr
  rw [map_mul, map_pow, appLE_algebraMap, appLE_algebraMap] at h1
  rw [← h1, mul_comm]
  congr 1
  have h2 := Scheme.Hom.map_appLE j (le_refl (j ⁻¹ᵁ basicOpen f)) (homOfLE hf).op
  have h3 := Scheme.Hom.appIso_inv_appLE j (U := V) (V := j ⁻¹ᵁ basicOpen f) (j.preimage_mono hf)
  rw [← h2] at h3
  exact (ConcreteCategory.congr_hom h3 a).symm

/-- The principal open sets form a basis. -/
theorem exists_basicOpen_le {W : Y.Opens} {x : Y} (hx : x ∈ W) : ∃ f : R,
    x ∈ j ⁻¹ᵁ basicOpen f ∧ j ⁻¹ᵁ basicOpen f ≤ W ∧ basicOpen f ≤ j ''ᵁ W := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hf⟩ := isBasis_basic_opens.exists_subset_of_mem_open
    (show j x ∈ (j ''ᵁ W : Set (Spec R)) from ⟨x, hx, rfl⟩) (j ''ᵁ W).2
  replace hf : basicOpen f ≤ j ''ᵁ W := hf
  exact ⟨f, hxf, (j.preimage_mono hf).trans (j.preimage_image_eq W).le, hf⟩

/-- A function without zeros off a prime divisor is a power of its equation, up to a function
without zeros. -/
theorem exists_isUnit_mul_pow [IsDomain R] {p f : R} (hp : Prime p)
    (hf : basicOpen f ≤ j.opensRange) {a : Γ(Y, j ⁻¹ᵁ basicOpen (f * p))} (ha : IsUnit a)
    [Nonempty (j ⁻¹ᵁ basicOpen (f * p))] (h : j ⁻¹ᵁ basicOpen (f * p) ≤ j ⁻¹ᵁ basicOpen f) :
    ∃ (u : Γ(Y, j ⁻¹ᵁ basicOpen f)) (n i : ℕ), IsUnit u ∧ functionOn j _ p ^ n * a =
      functionOn j _ p ^ i * Y.presheaf.map (homOfLE h).op u := by
  have h1 : basicOpen (f * p) ≤ j ''ᵁ (j ⁻¹ᵁ basicOpen (f * p)) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact le_inf ((basicOpen_mul_le_left f p).trans hf) le_rfl
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨n, r, hr⟩ := exists_fraction j (a : Γ(Y, j ⁻¹ᵁ basicOpen (f * p))) le_rfl h1
  obtain ⟨m, s, hs⟩ := exists_fraction j (↑a⁻¹ : Γ(Y, j ⁻¹ᵁ basicOpen (f * p))) le_rfl h1
  simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply] at hr hs
  have h2 : r * s = f ^ (n + m) * p ^ (n + m) := by
    refine functionOn_injective j (j ⁻¹ᵁ basicOpen (f * p)) ?_
    rw [map_mul, ← hr, ← hs, ← mul_pow, map_pow, mul_mul_mul_comm, a.mul_inv, mul_one, pow_add]
  obtain ⟨i, l, b, c, hil, hbc, rfl, rfl⟩ := mul_eq_mul_prime_pow hp h2
  obtain ⟨v, hv⟩ := isUnit_functionOn j (le_refl (j ⁻¹ᵁ basicOpen f))
  have hb : IsUnit (functionOn j (j ⁻¹ᵁ basicOpen f) b) := isUnit_of_dvd_unit
    (Dvd.intro (functionOn j _ c) (by rw [← map_mul, ← hbc, map_pow, ← hv]))
    (v.isUnit.pow (n + m))
  refine ⟨functionOn j _ b * ↑(v⁻¹ ^ n), n, i, hb.mul (v⁻¹ ^ n).isUnit, ?_⟩
  refine (isUnit_functionOn j h).pow n |>.mul_left_cancel ?_
  rw [← mul_assoc, ← mul_pow, ← map_mul, hr, map_mul, map_pow, map_mul, res_functionOn,
    ← res_functionOn j h f, ← hv]
  have h3 := congrArg (Y.presheaf.map (homOfLE h).op)
    (show (v : Γ(Y, j ⁻¹ᵁ basicOpen f)) ^ n * ↑(v⁻¹ ^ n) = 1 by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
        Units.val_one])
  rw [map_mul, map_pow, map_one] at h3
  linear_combination (-functionOn j (j ⁻¹ᵁ basicOpen (f * p)) b * functionOn j _ p ^ i) * h3

variable {A : Y.Modules}

/-- Near a point a generator off a prime divisor differs from a generator by a power of the equation
of the divisor. -/
theorem exists_isGenerator_smul [IsDomain R] (hA : A.IsInvertible) {p : R} (hp : Prime p)
    {V : Y.Opens} {s : Γ(A, V ⊓ j ⁻¹ᵁ basicOpen p)} (hs : IsGenerator A s) {x : Y} (hx : x ∈ V) :
    ∃ (W : Y.Opens) (h : W ≤ V) (e : Γ(A, W)) (n i : ℕ), x ∈ W ∧ IsGenerator A e ∧
      functionOn j (W ⊓ j ⁻¹ᵁ basicOpen p) p ^ n • A.res (inf_le_inf_right _ h) s =
        functionOn j (W ⊓ j ⁻¹ᵁ basicOpen p) p ^ i • A.res inf_le_left e := by
  obtain ⟨W, hxW, e, he⟩ := hA.exists_isGenerator x
  obtain ⟨f, hxf, hfW, hf⟩ := exists_basicOpen_le j (W := W ⊓ V) ⟨hxW, hx⟩
  have h1 : j ⁻¹ᵁ basicOpen (f * p) = j ⁻¹ᵁ basicOpen f ⊓ j ⁻¹ᵁ basicOpen p := by
    rw [basicOpen_mul]
    rfl
  have h2 : j ⁻¹ᵁ basicOpen (f * p) ≤ V ⊓ j ⁻¹ᵁ basicOpen p :=
    h1.le.trans (inf_le_inf_right _ (hfW.trans inf_le_right))
  have h3 : j ⁻¹ᵁ basicOpen (f * p) ≤ W := h1.le.trans (inf_le_left.trans (hfW.trans inf_le_left))
  obtain ⟨a, ha, hae⟩ := (he.res h3).exists_isUnit_smul (hs.res h2)
  have hfj : basicOpen f ≤ j.opensRange := hf.trans (j.image_le_opensRange _)
  have : Nonempty (j ⁻¹ᵁ basicOpen (f * p)) := by
    obtain ⟨z, hz, hzp⟩ := nonempty_preirreducible_inter (basicOpen f).2 (basicOpen p).2
      ⟨j x, hxf⟩ ⟨⊥, show (p : R) ∉ (⊥ : Ideal R) from hp.ne_zero⟩
    obtain ⟨y, rfl⟩ := hfj hz
    exact ⟨⟨y, h1.ge ⟨hz, hzp⟩⟩⟩
  obtain ⟨u, n, i, hu, hau⟩ := exists_isUnit_mul_pow j hp hfj ha (h1.le.trans inf_le_left)
  refine ⟨_, hfW.trans inf_le_right, u • A.res (hfW.trans inf_le_left) e, n, i, hxf,
    (he.res _).smul hu, ?_⟩
  have h4 := congrArg (· • A.res h3 e) hau
  dsimp only at h4
  rw [mul_smul, hae, mul_smul] at h4
  have h5 := congrArg (A.res h1.ge) h4
  simp only [res_smul, res_res, map_pow, res_functionOn] at h5 ⊢
  rw [h5]
  congr 2
  exact ConcreteCategory.congr_hom (Y.presheaf.map_comp _ _).symm u

/-- A generator off a prime divisor gives a generator. -/
theorem exists_isGenerator_of_prime [IsDomain R] [IsIntegral Y] (hA : A.IsInvertible) {p : R}
    (hp : Prime p) {V : Y.Opens} {s : Γ(A, V ⊓ j ⁻¹ᵁ basicOpen p)} (hs : IsGenerator A s) :
    ∃ t : Γ(A, V), IsGenerator A t := by
  by_cases hV : V ≤ j ⁻¹ᵁ basicOpen p
  · exact ⟨A.res (le_inf le_rfl hV) s, hs.res _⟩
  obtain ⟨x₁, hx₁, hx₁p⟩ := Set.not_subset.1 hV
  -- the generic point of the divisor
  obtain ⟨η, hηp, hη⟩ : ∃ η : Y, η ∉ j ⁻¹ᵁ basicOpen p ∧ ∀ (W : Y.Opens) (x : Y), x ∈ W →
      x ∉ j ⁻¹ᵁ basicOpen p → η ∈ W := by
    let P : PrimeSpectrum R := ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp⟩
    have h (W : Y.Opens) (x : Y) (hx : x ∈ W) (hxp : x ∉ j ⁻¹ᵁ basicOpen p) : ∃ η ∈ W, j η = P :=
      ((le_iff_specializes P (j x)).1 ((Ideal.span_singleton_le_iff_mem _).2
        (not_not.1 hxp))).mem_open (j ''ᵁ W).2 ⟨x, hx, rfl⟩
    obtain ⟨η, -, hη⟩ := h V x₁ hx₁ hx₁p
    refine ⟨η, fun h1 => ?_, fun W x hx hxp => ?_⟩
    · have h2 : p ∉ (j η).asIdeal := h1
      rw [hη] at h2
      exact h2 (Ideal.mem_span_singleton_self p)
    · obtain ⟨η', hη', h1⟩ := h W x hx hxp
      rwa [← j.isOpenEmbedding.injective (h1.trans hη.symm)]
  have hE : (j ⁻¹ᵁ basicOpen p : Set Y).Nonempty := by
    have : Nonempty V := ⟨⟨x₁, hx₁⟩⟩
    have h := (AlgebraicGeometry.basicOpen_eq_bot_iff _).not.2
      ((map_ne_zero_iff _ (functionOn_injective j V)).2 hp.ne_zero)
    rw [basicOpen_functionOn, ← ne_eq, TopologicalSpace.Opens.ne_bot_iff_nonempty] at h
    exact h.mono inter_subset_right
  -- the corrected generator
  obtain ⟨W₁, hW₁, e₁, n₁, i₁, hx₁W, he₁, hse₁⟩ := exists_isGenerator_smul j hA hp hs hx₁
  obtain ⟨π, hπ⟩ := isUnit_functionOn j (inf_le_right : V ⊓ j ⁻¹ᵁ basicOpen p ≤ _)
  let s₁ := (π ^ n₁ * π⁻¹ ^ i₁).1 • s
  have hs₁ : IsGenerator A s₁ := hs.smul (π ^ n₁ * π⁻¹ ^ i₁).isUnit
  have h1 (x : Y) (hx : x ∈ V) : ∃ (W : Y.Opens) (h : W ≤ V) (e : Γ(A, W)), x ∈ W ∧
      IsGenerator A e ∧ A.res (inf_le_inf_right (j ⁻¹ᵁ basicOpen p) h) s₁ =
        A.res inf_le_left e := by
    by_cases hxp : x ∈ j ⁻¹ᵁ basicOpen p
    · exact ⟨_, inf_le_left, s₁, ⟨hx, hxp⟩, hs₁, rfl⟩
    obtain ⟨W, hW, e, n, i, hxW, he, hse⟩ := exists_isGenerator_smul j hA hp hs hx
    refine ⟨W, hW, e, hxW, he, ?_⟩
    have hηW := hη W x hxW hxp
    have hηW₁ := hη W₁ x₁ hx₁W hx₁p
    obtain ⟨v, hv, hve⟩ := (he.res (inf_le_left : W ⊓ W₁ ≤ W)).exists_isUnit_smul
      (he₁.res inf_le_right)
    let T := (W ⊓ W₁) ⊓ j ⁻¹ᵁ basicOpen p
    have hTW : T ≤ W ⊓ j ⁻¹ᵁ basicOpen p := inf_le_inf_right _ inf_le_left
    have hTW₁ : T ≤ W₁ ⊓ j ⁻¹ᵁ basicOpen p := inf_le_inf_right _ inf_le_right
    have h2 := congrArg (A.res hTW) hse
    have h3 := congrArg (A.res hTW₁) hse₁
    have h4 := congrArg (A.res (inf_le_left : T ≤ _)) hve
    simp only [res_smul, res_res, map_pow, res_functionOn] at h2 h3 h4
    have : Nonempty T := ((nonempty_preirreducible_inter (W ⊓ W₁).2 (j ⁻¹ᵁ basicOpen p).2
      ⟨η, hηW, hηW₁⟩ hE)).to_subtype
    have : Nonempty (W ⊓ W₁ : Y.Opens) := ⟨⟨η, hηW, hηW₁⟩⟩
    have h5 : functionOn j (W ⊓ W₁) p ^ (n + i₁) * v = functionOn j (W ⊓ W₁) p ^ (n₁ + i) := by
      refine map_injective_of_isIntegral Y (homOfLE (inf_le_left : T ≤ W ⊓ W₁)) ?_
      refine (he T (inf_le_left.trans inf_le_left)).1 ?_
      dsimp only
      rw [map_mul, map_pow, map_pow, res_functionOn, mul_smul, h4, pow_add, mul_smul, ← h3,
        smul_smul, ← pow_add, add_comm, pow_add, mul_smul, h2, smul_smul, ← pow_add]
    have h6 : n + i₁ = n₁ + i := by
      have hq : functionOn j (W ⊓ W₁) p ≠ 0 :=
        (map_ne_zero_iff _ (functionOn_injective j _)).2 hp.ne_zero
      have hq' : ¬ IsUnit (functionOn j (W ⊓ W₁) p) := fun h =>
        hηp (le_of_isUnit_functionOn j h ⟨hηW, hηW₁⟩)
      exact le_antisymm ((pow_dvd_pow_iff hq hq').1 (Dvd.intro _ h5))
        ((pow_dvd_pow_iff hq hq').1 (hv.dvd_mul_right.1 h5.symm.dvd))
    have h7 := congrArg (A.res (inf_le_inf_right (j ⁻¹ᵁ basicOpen p) hW))
      (show functionOn j _ p ^ i₁ • s₁ = functionOn j (V ⊓ j ⁻¹ᵁ basicOpen p) p ^ n₁ • s by
        rw [smul_smul, ← hπ, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← Units.val_mul, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one])
    simp only [res_smul, map_pow, res_functionOn] at h7
    refine ((isUnit_functionOn j (inf_le_right : W ⊓ j ⁻¹ᵁ basicOpen p ≤ _)).pow
      (n + i₁)).smul_left_cancel.1 ?_
    rw [pow_add, mul_smul, h7, smul_smul, ← pow_add, add_comm, pow_add, mul_smul, hse, smul_smul,
      ← pow_add, ← pow_add, h6]
  choose! W hW e hxW he hse using h1
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨A.presheaf, A.isSheaf⟩ :
    TopCat.Sheaf Ab Y) (fun x : V => W x) V (fun x => homOfLE (hW x x.2))
      (fun x hx => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩) (fun x => e x)
        fun x y => by
    change A.res inf_le_left (e x) = A.res inf_le_right (e y)
    obtain ⟨u, hu⟩ := (he x x.2 (W x ⊓ W y) inf_le_left).2 (A.res inf_le_right (e y))
    dsimp only at hu
    have hxy : ((W x ⊓ W y : Y.Opens) : Set Y).Nonempty := nonempty_preirreducible_inter (W x).2
      (W y).2 ⟨x, hxW x x.2⟩ ⟨y, hxW y y.2⟩
    let T := (W x ⊓ W y) ⊓ j ⁻¹ᵁ basicOpen p
    have : Nonempty T := (nonempty_preirreducible_inter (W x ⊓ W y).2 (j ⁻¹ᵁ basicOpen p).2 hxy
      hE).to_subtype
    have h2 (z : V) (h : W x ⊓ W y ≤ W z) : A.res (inf_le_left.trans h : T ≤ W z) (e z) =
        A.res (inf_le_inf_right _ (h.trans (hW z z.2))) s₁ := by
      have := congrArg (A.res (inf_le_inf_right (j ⁻¹ᵁ basicOpen p) h)) (hse z z.2)
      rw [res_res, res_res] at this
      exact this.symm
    have h3 := congrArg (A.res (inf_le_left : T ≤ _)) hu
    rw [res_smul, res_res, res_res, h2 x inf_le_left, h2 y inf_le_right] at h3
    have h4 : u = 1 := map_injective_of_isIntegral Y (homOfLE (inf_le_left : T ≤ _))
      ((hs₁ T _).1 (by
        dsimp only
        rw [h3, map_one, one_smul]))
    rw [← hu, h4, one_smul]
  exact ⟨t, isGenerator_of_forall_mem fun x hx => ⟨W x, hW x hx, hxW x hx, by
    rw [show A.res (hW x hx) t = e x from ht ⟨x, hx⟩]
    exact he x hx⟩⟩

include j in
/-- **Line bundles are trivial** on an open part of the spectrum of a factorial ring. -/
theorem exists_isGenerator_of_factorial [IsDomain R] [UniqueFactorizationMonoid R]
    (hA : A.IsInvertible) : ∃ t : Γ(A, ⊤), IsGenerator A t := by
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, isGenerator_of_locally fun x => isEmptyElim x⟩
  | inr h =>
    have := isIntegral_of_isOpenImmersion j
    obtain ⟨W, hxW, e, he⟩ := hA.exists_isGenerator h.some
    obtain ⟨f, hxf, hfW, -⟩ := exists_basicOpen_le j hxW
    have hf : f ≠ 0 := by
      rintro rfl
      exact hxf (zero_mem _)
    replace he := he.res hfW
    generalize A.res hfW e = e at he
    clear hxf hfW
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf rfl).elim
    | h₂ f hu =>
      exact ⟨_, he.res fun x _ => fun h => (j x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)⟩
    | h₃ f p hf' hp ih =>
      obtain ⟨t, ht⟩ := exists_isGenerator_of_prime j hA hp (V := j ⁻¹ᵁ basicOpen f)
        (he.res (show j ⁻¹ᵁ basicOpen f ⊓ j ⁻¹ᵁ basicOpen p ≤ j ⁻¹ᵁ basicOpen (p * f) by
          rw [basicOpen_mul, inf_comm]
          exact le_rfl))
      exact ih hf' t ht

end TwistedPicard
