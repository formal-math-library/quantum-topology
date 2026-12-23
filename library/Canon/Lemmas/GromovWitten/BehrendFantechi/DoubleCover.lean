/-
A family of curves near a node is a double cover.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.NodeFrame
import Canon.Lemmas.RingTheory.DoubleCover
import Canon.Lemmas.RingTheory.FibrewiseBasis
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# A family of curves near a node is a double cover

Let `R` be flat and of finite type over `A`, with coordinates `s` and `w` at a node of a fibre.
Then near the node the family is finite over an étale neighbourhood of the line with coordinate `s`
over the base, with the basis `1` and `w`, so it is the double cover `w² = d`, after a change of
`w`.  On the fibre `d` is `s²` times a function without zeros.

Route: the family is quasi-finite over the line at the node, so finite after an étale base change
(Zariski's main theorem).  The functions `1` and `w` generate by Nakayama's lemma; they are
independent on the fibre, where `s` is no zero divisor, and so everywhere by flatness.

## Main results

* `GromovWitten.IsNodeFrame.exists_mul_sq_sub_mem`: the equation of the node on the fibre.
* `GromovWitten.IsNodeFrame.quasiFiniteAt`: the family is quasi-finite over the line.
* `GromovWitten.IsNodeFrame.exists_doubleCover`: the double cover.
-/

namespace GromovWitten.IsNodeFrame

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra ℂ R] {x : R →ₐ[ℂ] ℂ}
  {s w : R}

/-- The functions that vanish on a fibre vanish at its points. -/
theorem _root_.GromovWitten.fibreIdeal_le (x : R →ₐ[ℂ] ℂ) : fibreIdeal A x ≤ RingHom.ker x := by
  rw [fibreIdeal, Ideal.map_le_iff_le_comap]
  exact fun a ha => ha

/-- Up to multiples of `s` a function on the fibre is near the node a combination of `1` and `w`. -/
theorem exists_mul_sub_mem [IsNoetherianRing R] (h : IsNodeFrame A x s w) :
    ∃ u, x u = 1 ∧ (∀ r ∈ RingHom.ker x ^ 2, u * r ∈ Ideal.span {s} ⊔ fibreIdeal A x) ∧
      ∀ r : R, ∃ b : ℂ, u * (r - algebraMap ℂ R (x r) - b • w) ∈
        Ideal.span {s} ⊔ fibreIdeal A x := by
  have hq : RingHom.ker x ^ 2 ≤
      (Ideal.span {s} ⊔ fibreIdeal A x) ⊔ RingHom.ker x • RingHom.ker x ^ 2 := by
    have h1 : ∀ m ∈ RingHom.ker x, ∀ e ∈ RingHom.ker x ^ 2 ⊔ fibreIdeal A x, m * e ∈
        (Ideal.span {s} ⊔ fibreIdeal A x) ⊔ RingHom.ker x • RingHom.ker x ^ 2 := fun m hm e he => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 he
      rw [mul_add]
      exact add_mem (Ideal.mem_sup_right (Submodule.smul_mem_smul hm hc))
        (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.mem_sup_right hd)))
    have hs : ∀ r, s * r ∈
        (Ideal.span {s} ⊔ fibreIdeal A x) ⊔ RingHom.ker x • RingHom.ker x ^ 2 := fun r =>
      Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_sup_left
        (Ideal.mem_span_singleton_self s)))
    have hw : w * w ∈ (Ideal.span {s} ⊔ fibreIdeal A x) ⊔ RingHom.ker x • RingHom.ker x ^ 2 := by
      have e : w * w = w ^ 2 - s ^ 2 + s * s := by ring
      rw [e]
      refine add_mem ?_ (hs s)
      obtain ⟨c, hc, d, hd, e⟩ := Submodule.mem_sup.1 h.sq_sub_sq_mem
      rw [← e]
      exact add_mem (Ideal.mem_sup_right (by rwa [smul_eq_mul, ← pow_succ']))
        (Ideal.mem_sup_left (Ideal.mem_sup_right hd))
    refine (pow_two _).le.trans (Ideal.mul_le.2 fun m hm m' hm' => ?_)
    obtain ⟨a, b, he⟩ := h.exists_sub_mem m
    obtain ⟨a', b', he'⟩ := h.exists_sub_mem m'
    rw [RingHom.mem_ker.1 hm, map_zero, sub_zero] at he
    rw [RingHom.mem_ker.1 hm', map_zero, sub_zero] at he'
    have e : m * m' = s * (a • m' + b • (a' • w)) + (b * b') • (w * w) +
        b • (w * (m' - a' • s - b' • w)) + m' * (m - a • s - b • w) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [e]
    exact add_mem (add_mem (add_mem (hs _) (Submodule.smul_of_tower_mem _ _ hw))
      (Submodule.smul_of_tower_mem _ _ (h1 _ h.apply_snd _ he'))) (h1 _ hm' _ he)
  obtain ⟨u, hu, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian _) le_rfl hq
  have hu' : ∀ r ∈ RingHom.ker x ^ 2 ⊔ fibreIdeal A x, u * r ∈ Ideal.span {s} ⊔ fibreIdeal A x := by
    intro r hr
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hr
    rw [mul_add]
    exact add_mem (hle (Submodule.smul_mem_pointwise_smul _ _ _ hc))
      (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right hd))
  refine ⟨u, by simpa [sub_eq_zero] using hu, fun r hr => hu' r (Ideal.mem_sup_left hr),
    fun r => ?_⟩
  obtain ⟨a, b, hab⟩ := h.exists_sub_mem r
  refine ⟨b, ?_⟩
  have e : u * (r - algebraMap ℂ R (x r) - b • w) =
      u * (r - algebraMap ℂ R (x r) - a • s - b • w) + u * (a • s) := by ring
  rw [e]
  exact add_mem (hu' _ hab) (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left
    (Submodule.smul_of_tower_mem _ a (Ideal.mem_span_singleton_self s))))

/-- At a node the functions `1` and `w` are independent up to multiples of `s`. -/
theorem eq_zero_of_mul_mem (h : IsNodeFrame A x s w) {u : R} (hu : x u ≠ 0) {a b : ℂ}
    (hab : (algebraMap ℂ R a + b • w) * u ∈ Ideal.span {s} ⊔ fibreIdeal A x) : a = 0 ∧ b = 0 := by
  have hle : Ideal.span {s} ⊔ fibreIdeal A x ≤ RingHom.ker x :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 h.apply_fst) (fibreIdeal_le x)
  have ha : a = 0 := by
    have := hle hab
    rw [RingHom.mem_ker, map_mul, map_add, map_smul, h.apply_snd, x.commutes, smul_zero,
      add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hu
  refine ⟨ha, ?_⟩
  obtain ⟨r, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 hab
  have := h.eq_zero_of_mem (-x r) (b * x u) ?_
  · exact (mul_eq_zero.1 this.2).resolve_right hu
  · have e' : -x r • s + (b * x u) • w = (r - algebraMap ℂ R (x r)) * s -
        (b • w) * (u - algebraMap ℂ R (x u)) + j := by
      have : j = b • w * u - r * s := by rw [eq_sub_iff_add_eq', e, ha, map_zero, zero_add]
      rw [this]
      simp only [Algebra.smul_def, map_mul, map_neg]
      ring
    have hm (r : R) : r - algebraMap ℂ R (x r) ∈ RingHom.ker x := by
      rw [RingHom.mem_ker, map_sub, x.commutes]
      exact sub_self _
    rw [e', pow_two]
    exact add_mem (Ideal.mem_sup_left (sub_mem (Ideal.mul_mem_mul (hm r) h.apply_fst)
      (Ideal.mul_mem_mul (Submodule.smul_of_tower_mem _ b h.apply_snd) (hm u))))
      (Ideal.mem_sup_right hj)

/-- **The equation of the node** on the fibre: near the node `w²` is `s²` times a function with
value `1`. -/
theorem exists_mul_sq_sub_mem [IsNoetherianRing R] (h : IsNodeFrame A x s w) :
    ∃ u v, x u = 1 ∧ x v = 1 ∧ u * w ^ 2 - v * s ^ 2 ∈ fibreIdeal A x := by
  obtain ⟨u, hu, hu2, -⟩ := h.exists_mul_sub_mem
  have h2 (r : R) (hr : r ∈ RingHom.ker x ^ 2) :
      ∃ a ∈ RingHom.ker x, u * r - a * s ∈ fibreIdeal A x := by
    obtain ⟨a, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 (hu2 r hr)
    refine ⟨a, ?_, by rwa [← e, add_sub_cancel_left]⟩
    refine (h.eq_zero_of_mem (x a) 0 ?_).1
    have e' : x a • s + (0 : ℂ) • w = u * r - j - (a - algebraMap ℂ R (x a)) * s := by
      rw [← e, Algebra.smul_def, zero_smul]
      ring
    rw [e', sub_right_comm, pow_two]
    refine sub_mem (Ideal.mem_sup_left (sub_mem (Ideal.mul_mem_left _ _
      (pow_two (RingHom.ker x) ▸ hr)) (Ideal.mul_mem_mul ?_ h.apply_fst))) (Ideal.mem_sup_right hj)
    rw [RingHom.mem_ker, map_sub, x.commutes]
    exact sub_self _
  have h3 (r : R) (hr : r ∈ RingHom.ker x * RingHom.ker x ^ 2) :
      ∃ a ∈ RingHom.ker x, u ^ 2 * r - a * s ^ 2 ∈ fibreIdeal A x := by
    induction hr using Submodule.mul_induction_on' with
    | mem_mul_mem m hm r hr =>
      obtain ⟨a, ha, hr⟩ := h2 r hr
      obtain ⟨b, hb, hm⟩ := h2 (m * a) (pow_two (RingHom.ker x) ▸ Ideal.mul_mem_mul hm ha)
      refine ⟨b, hb, ?_⟩
      have e : u ^ 2 * (m * r) - b * s ^ 2 =
          u * m * (u * r - a * s) + s * (u * (m * a) - b * s) := by ring
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_left _ _ hm)
    | add r _ r' _ hr hr' =>
      obtain ⟨a, ha, hr⟩ := hr
      obtain ⟨a', ha', hr'⟩ := hr'
      refine ⟨a + a', add_mem ha ha', ?_⟩
      rw [mul_add, add_mul, add_sub_add_comm]
      exact add_mem hr hr'
  obtain ⟨c, hc, d, hd, e⟩ := Submodule.mem_sup.1 h.sq_sub_sq_mem
  obtain ⟨a, ha, hc⟩ := h3 c (pow_succ' (RingHom.ker x) 2 ▸ hc)
  refine ⟨u ^ 2, u ^ 2 + a, by rw [map_pow, hu, one_pow], ?_, ?_⟩
  · rw [map_add, map_pow, hu, one_pow, RingHom.mem_ker.1 ha, add_zero]
  · have e' : u ^ 2 * w ^ 2 - (u ^ 2 + a) * s ^ 2 = u ^ 2 * c - a * s ^ 2 + u ^ 2 * d := by
      rw [eq_sub_of_add_eq e]
      ring
    rw [e']
    exact add_mem hc (Ideal.mul_mem_left _ _ hd)

open Polynomial

attribute [local instance] RingHom.ker_isPrime

section Line

variable [Algebra A[X] R] [IsScalarTower A A[X] R]

/-- The functions that vanish on the fibre of the family over the line. -/
theorem span_sup_fibreIdeal_le (x : R →ₐ[ℂ] ℂ) (hs : x (algebraMap A[X] R X) = 0) :
    Ideal.span {algebraMap A[X] R X} ⊔ fibreIdeal A x ≤
      ((RingHom.ker x).under A[X]).map (algebraMap A[X] R) := by
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hs)) ?_
  rw [fibreIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A A[X] R]
  refine Ideal.mem_map_of_mem _ ?_
  rwa [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply A A[X] R]

/-- The family is quasi-finite over the line at a node. -/
theorem quasiFiniteAt [IsNoetherianRing R] [Algebra.FiniteType A R]
    (h : IsNodeFrame A x (algebraMap A[X] R X) w) :
    Algebra.QuasiFiniteAt A[X] (RingHom.ker x) := by
  have : Algebra.FiniteType A[X] R := .of_restrictScalars_finiteType A A[X] R
  obtain ⟨u, hu, hu2, -⟩ := h.exists_mul_sub_mem
  refine Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber ⟨RingHom.ker x, inferInstance⟩
    (isOpen_induced_iff.2 ⟨PrimeSpectrum.basicOpen u, (PrimeSpectrum.basicOpen u).2, ?_⟩)
  ext ⟨q, hq⟩
  refine ⟨fun hqu => Subtype.ext (PrimeSpectrum.ext ?_), ?_⟩
  · have hle : RingHom.ker x ≤ q.asIdeal := by
      refine Ideal.IsPrime.le_of_pow_le (n := 2) fun r hr => ?_
      have h1 := span_sup_fibreIdeal_le x h.apply_fst (hu2 r hr)
      have h2 : ((RingHom.ker x).under A[X]).map (algebraMap A[X] R) ≤ q.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        exact (congrArg PrimeSpectrum.asIdeal hq).ge
      exact (q.2.mem_or_mem (h2 h1)).resolve_left hqu
    have hx : Function.Surjective x := fun c => ⟨algebraMap ℂ R c, x.commutes c⟩
    exact ((RingHom.ker_isMaximal_of_surjective x hx).eq_of_le q.2.ne_top hle).symm
  · intro e
    obtain rfl : q = ⟨RingHom.ker x, inferInstance⟩ := congrArg Subtype.val e
    simp [RingHom.mem_ker, hu]

end Line

section Cover

variable [Algebra ℂ A] [IsScalarTower ℂ A R] [Algebra A[X] R] [IsScalarTower A A[X] R] {T F : Type}
  [CommRing T] [CommRing F] [Algebra A[X] T] [Algebra A T] [IsScalarTower A A[X] T] [Algebra T F]
  [Algebra R F] [Algebra A F] [IsScalarTower A T F] [IsScalarTower A R F] [Algebra A[X] F]
  [IsScalarTower A[X] T F] [IsScalarTower A[X] R F] {y : F →+* ℂ}

/-- **The functions `1` and `w` are independent near a node**, over an étale neighbourhood of the
line. -/
theorem exists_mul_eq_zero [IsNoetherianRing T] [Module.Flat A R]
    [Algebra.Etale A[X] T] [Algebra.Etale R F] (h : IsNodeFrame A x (algebraMap A[X] R X) w)
    (hy : ∀ r, y (algebraMap R F r) = x r)
    (hdvd : ∀ f : F, y f ≠ 0 → ∃ h : T, y (algebraMap T F h) = 1 ∧ f ∣ algebraMap T F h)
    {g : T} (hg : y (algebraMap T F g) = 1)
    (hgen : ∀ f : F, ∃ α β : T, algebraMap T F g * f =
      algebraMap T F α + algebraMap T F β * algebraMap R F w) :
    ∃ g' : T, y (algebraMap T F g') ≠ 0 ∧ ∀ α β : T,
      algebraMap T F α + algebraMap T F β * algebraMap R F w = 0 → g' * α = 0 ∧ g' * β = 0 := by
  let P : Ideal T := RingHom.ker (y.comp (algebraMap T F))
  let S := Localization.AtPrime P
  let V := Localization (Algebra.algebraMapSubmonoid F P.primeCompl)
  have hTS (t : T) : algebraMap S V (algebraMap T S t) = algebraMap F V (algebraMap T F t) := by
    rw [← IsScalarTower.algebraMap_apply T S V, ← IsScalarTower.algebraMap_apply T F V]
  have : IsScalarTower A S V := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A T S, hTS, ← IsScalarTower.algebraMap_apply A T F,
      ← IsScalarTower.algebraMap_apply A F V]
  let Y : V →+* ℂ := IsLocalization.lift (M := Algebra.algebraMapSubmonoid F P.primeCompl) (g := y)
    (by
      rintro ⟨-, t, ht, rfl⟩
      exact isUnit_iff_ne_zero.2 ht)
  have hY (f : F) : Y (algebraMap F V f) = y f := IsLocalization.lift_eq _ f
  have hunit (f : F) (hf : y f ≠ 0) : IsUnit (algebraMap F V f) := by
    obtain ⟨t, ht, hd⟩ := hdvd f hf
    refine isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.map_units V
      (⟨_, t, ?_, rfl⟩ : Algebra.algebraMapSubmonoid F P.primeCompl))
    exact fun h => one_ne_zero (ht.symm.trans h)
  have hA (a : A) : y (algebraMap T F (algebraMap A T a)) = x (algebraMap A R a) := by
    rw [← hy, ← IsScalarTower.algebraMap_apply A T F, ← IsScalarTower.algebraMap_apply A R F]
  have hσ (t : T) : Y (algebraMap S V (algebraMap T S t)) = y (algebraMap T F t) := by
    rw [hTS, hY]
  have hmax : IsLocalRing.maximalIdeal S = RingHom.ker (Y.comp (algebraMap S V)) := by
    refine (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun c => ?_)).symm
    refine ⟨algebraMap T S (algebraMap A T (algebraMap ℂ A c)), ?_⟩
    rw [RingHom.comp_apply, hσ, hA, ← IsScalarTower.algebraMap_apply, x.commutes]
    rfl
  have hX : algebraMap A[X] S X ∈ IsLocalRing.maximalIdeal S := by
    rw [hmax, RingHom.mem_ker, IsScalarTower.algebraMap_apply A[X] T S, RingHom.comp_apply, hσ,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A[X] R F, hy, h.apply_fst]
  have hXV : algebraMap S V (algebraMap A[X] S X) = algebraMap R V (algebraMap A[X] R X) := by
    rw [IsScalarTower.algebraMap_apply A[X] T S, hTS, ← IsScalarTower.algebraMap_apply A[X] T F,
      IsScalarTower.algebraMap_apply A[X] R F, ← IsScalarTower.algebraMap_apply R F V]
  let I : Ideal A := RingHom.ker (x.toRingHom.comp (algebraMap A R))
  have ht : IsLocalRing.maximalIdeal S =
      Ideal.span {algebraMap A[X] S X} ⊔ I.map (algebraMap A S) := by
    let p : Ideal A[X] := P.under A[X]
    let : Algebra (Localization.AtPrime p) S := Localization.AtPrime.algebraOfLiesOver p P
    have hp := ((Algebra.isUnramifiedAt_iff_map_eq A[X] p P).1 inferInstance).2
    refine le_antisymm (hp.ge.trans (Ideal.map_le_iff_le_comap.2 fun f hf => ?_)) (sup_le
      ((Ideal.span_singleton_le_iff_mem _).2 hX) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_))
    · have h0 : f.coeff 0 ∈ I := by
        have : y (algebraMap T F (algebraMap A[X] T f)) = 0 := hf
        rw [← IsScalarTower.algebraMap_apply A[X] T F, IsScalarTower.algebraMap_apply A[X] R F, hy,
          ← X_mul_divX_add f, map_add, map_mul, map_add, map_mul, h.apply_fst, zero_mul, zero_add,
          ← algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
        exact this
      rw [Ideal.mem_comap, ← X_mul_divX_add f, map_add, map_mul]
      refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_right ?_)
      rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ h0
    · rw [Ideal.mem_comap, hmax, RingHom.mem_ker, IsScalarTower.algebraMap_apply A T S,
        RingHom.comp_apply, hσ, hA]
      exact ha
  have hJ : (fibreIdeal A x).map (algebraMap R V) = I.map (algebraMap A V) := by
    rw [fibreIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have key (α β : T) (hαβ : algebraMap T F α + algebraMap T F β * algebraMap R F w = 0) :
      algebraMap T S α = 0 ∧ algebraMap T S β = 0 := by
    have : Module.Flat R V := .trans R F V
    have : Module.Flat A V := .trans A R V
    refine RingTheory.FibrewiseBasis.eq_zero_of_add_mul_eq_zero (A := A) (V := V)
      (w := algebraMap R V w) ht (fun v hv => ?_) ?_ ?_ ?_
    · rw [hXV, ← hJ] at hv
      obtain ⟨n, a, z, rfl, ha⟩ := Module.Flat.exists_eq_sum_of_mul_mem_map hv
      refine sum_mem fun j _ => ?_
      obtain ⟨u, hu, hua⟩ := h.exists_mul_mem _ (ha j)
      have := Ideal.mem_map_of_mem (algebraMap R V) hua
      rw [map_mul, IsScalarTower.algebraMap_apply R F V u, hJ] at this
      rw [Algebra.smul_def]
      refine Ideal.mul_mem_right _ _ ((Ideal.unit_mul_mem_iff_mem _ (hunit _ ?_)).1 this)
      rwa [hy]
    · intro a b hab
      have e : (IsLocalRing.maximalIdeal S).map (algebraMap S V) =
          (Ideal.span {algebraMap A[X] R X} ⊔ fibreIdeal A x).map (algebraMap R V) := by
        rw [ht, Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
          Set.image_singleton, hXV, hJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
      have hconst (a : S) : algebraMap S V a -
          algebraMap R V (algebraMap ℂ R (Y (algebraMap S V a))) ∈
          (IsLocalRing.maximalIdeal S).map (algebraMap S V) := by
        rw [IsScalarTower.algebraMap_apply ℂ A R, ← IsScalarTower.algebraMap_apply A R V,
          IsScalarTower.algebraMap_apply A S V, ← map_sub]
        refine Ideal.mem_map_of_mem _ ?_
        rw [hmax, RingHom.mem_ker, map_sub, RingHom.comp_apply, RingHom.comp_apply, sub_eq_zero,
          IsScalarTower.algebraMap_apply A T S, hσ, hA, ← IsScalarTower.algebraMap_apply,
          x.commutes]
        rfl
      have hz : algebraMap R V (algebraMap ℂ R (Y (algebraMap S V a)) +
          Y (algebraMap S V b) • w) * 1 ∈
          (Ideal.span {algebraMap A[X] R X} ⊔ fibreIdeal A x).map (algebraMap R V) := by
        rw [← e]
        have := sub_mem (sub_mem hab (hconst a))
          (Ideal.mul_mem_right (algebraMap R V w) _ (hconst b))
        convert this using 1
        rw [mul_one, map_add, Algebra.smul_def, map_mul]
        ring
      obtain ⟨n, u, z, hu, hz⟩ := Module.Flat.exists_eq_sum_of_mul_mem_map hz
      obtain ⟨j, hj⟩ : ∃ j, x (u j) ≠ 0 := by
        by_contra! h0
        have := congrArg Y hu
        rw [map_one, map_sum] at this
        refine one_ne_zero (this.trans (Finset.sum_eq_zero fun j _ => ?_))
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R F V, hY, hy, h0, zero_mul]
      obtain ⟨ha, hb⟩ := h.eq_zero_of_mul_mem hj (hz j)
      rw [hmax]
      exact ⟨ha, hb⟩
    · intro v
      obtain ⟨⟨f, -, t, ht, rfl⟩, hv⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid F P.primeCompl) v
      obtain ⟨α, β, e⟩ := hgen f
      let u : P.primeCompl := ⟨t * g, mul_mem ht fun h => one_ne_zero (hg.symm.trans h)⟩
      have hu : IsUnit (algebraMap F V (algebraMap T F u)) :=
        IsLocalization.map_units V (⟨_, u, u.2, rfl⟩ : Algebra.algebraMapSubmonoid F P.primeCompl)
      have hS (γ : T) : algebraMap F V (algebraMap T F u) *
          algebraMap S V (IsLocalization.mk' S γ u) = algebraMap F V (algebraMap T F γ) := by
        rw [← hTS, ← map_mul, IsLocalization.mk'_spec', hTS]
      refine ⟨IsLocalization.mk' S α u, IsLocalization.mk' S β u, hu.mul_left_cancel ?_⟩
      rw [mul_add, ← mul_assoc, hS, hS, IsScalarTower.algebraMap_apply R F V, ← map_mul, ← map_add,
        ← e, map_mul, ← hv]
      simp only [u, map_mul]
      ring
    · rw [hTS, hTS, IsScalarTower.algebraMap_apply R F V, ← map_mul, ← map_add, hαβ, map_zero]
  let K : Submodule T (T × T) := LinearMap.ker ((Algebra.linearMap T F).coprod
    ((LinearMap.mulRight T (algebraMap R F w)).comp (Algebra.linearMap T F)))
  have hK : (⟨P, inferInstance⟩ : PrimeSpectrum T) ∉ Module.support T K := by
    refine Module.notMem_support_iff'.2 fun z => ?_
    obtain ⟨h1, h2⟩ := key z.1.1 z.1.2 z.2
    obtain ⟨⟨a, ha⟩, h1⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S _).1 h1
    obtain ⟨⟨b, hb⟩, h2⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S _).1 h2
    refine ⟨a * b, P.primeCompl.mul_mem ha hb, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (mul_right_comm a b z.1.1).trans (by rw [h1, zero_mul]; rfl)
    · exact (mul_assoc a b z.1.2).trans (by rw [h2, mul_zero]; rfl)
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hK
  obtain ⟨g', hg', hg'P⟩ := hK
  refine ⟨g', hg'P, fun α β hαβ => ?_⟩
  have := Module.mem_annihilator.1 hg' ⟨(α, β), hαβ⟩
  exact ⟨congrArg (fun z : K => z.1.1) this, congrArg (fun z : K => z.1.2) this⟩

end Cover

/-- **A family of curves is étale locally a double cover** near a node of a fibre. -/
theorem exists_doubleCover [Algebra ℂ A] [IsScalarTower ℂ A R] [IsNoetherianRing A]
    [Algebra.FiniteType A R] [Module.Flat A R] (h : IsNodeFrame A x s w) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A[X] T) (m d u v : T)
      (φ : R →+* AdjoinRoot (X ^ 2 - C d)) (y : AdjoinRoot (X ^ 2 - C d) →+* ℂ),
      Algebra.Etale A[X] T ∧ φ.Etale ∧ (∀ r, y (φ r) = x r) ∧
      (∀ f : A[X], φ (aeval s f) = AdjoinRoot.of _ (algebraMap A[X] T f)) ∧
      φ w = AdjoinRoot.root _ + AdjoinRoot.of _ m ∧
      y (AdjoinRoot.of _ u) ≠ 0 ∧ y (AdjoinRoot.of _ v) ≠ 0 ∧
      u * d - v * algebraMap A[X] T X ^ 2 ∈
        (RingHom.ker (x.toRingHom.comp (algebraMap A R))).map ((algebraMap A[X] T).comp C) := by
  let : Algebra A[X] R := (aeval s).toAlgebra
  have : IsScalarTower A A[X] R := .of_algebraMap_eq' (aeval s).comp_algebraMap.symm
  have hX : algebraMap A[X] R X = s := aeval_X s
  rw [← hX] at h
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  have : Algebra.FiniteType A[X] R := .of_restrictScalars_finiteType A A[X] R
  have : Algebra.QuasiFiniteAt A[X] (RingHom.ker x.toRingHom) := h.quasiFiniteAt
  have hconst (c : ℂ) : x (algebraMap A[X] R (C (algebraMap ℂ A c))) = c := by
    rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply A A[X] R,
      ← IsScalarTower.algebraMap_apply, x.commutes]
    rfl
  have hx : Function.Surjective (x.toRingHom.comp (algebraMap A[X] R)) := fun c => ⟨_, hconst c⟩
  obtain ⟨T, F, _, _, _, _, _, y, _, _, _, hcomp, hyx, huniq, hsurj⟩ :=
    RingTheory.exists_etale_finite x.toRingHom hx
  replace hyx (r : R) : y (algebraMap R F r) = x r := DFunLike.congr_fun hyx r
  replace hcomp (f : A[X]) : algebraMap T F (algebraMap A[X] T f) =
    algebraMap R F (algebraMap A[X] R f) := DFunLike.congr_fun hcomp f
  have hdvd (f : F) (hf : y f ≠ 0) : ∃ h : T, y (algebraMap T F h) = 1 ∧ f ∣ algebraMap T F h :=
    RingTheory.exists_dvd_algebraMap (fun c => ⟨algebraMap A[X] T (C (algebraMap ℂ A c)), by
      rw [RingHom.comp_apply, hcomp, hyx, hconst]⟩) huniq hf
  obtain ⟨g, hg, hgen⟩ := RingTheory.exists_mul_eq_add_mul hdvd (w := algebraMap R F w)
    (fun f => by
      obtain ⟨r, hr⟩ := hsurj f
      obtain ⟨u, hu, -, hb⟩ := h.exists_mul_sub_mem
      obtain ⟨b, hb⟩ := hb r
      refine ⟨algebraMap R F u, by rw [hyx, hu]; exact one_ne_zero,
        algebraMap A[X] T (C (algebraMap ℂ A (x r))), algebraMap A[X] T (C (algebraMap ℂ A b)), ?_⟩
      have hC (c : ℂ) : algebraMap A[X] R (C (algebraMap ℂ A c)) = algebraMap ℂ R c := by
        rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply A A[X] R,
          ← IsScalarTower.algebraMap_apply]
      have e : algebraMap R F u *
          (f - (algebraMap T F (algebraMap A[X] T (C (algebraMap ℂ A (x r)))) +
            algebraMap T F (algebraMap A[X] T (C (algebraMap ℂ A b))) * algebraMap R F w)) =
          algebraMap R F u * (f - algebraMap R F r) +
            algebraMap R F (u * (r - algebraMap ℂ R (x r) - b • w)) := by
        rw [hcomp, hcomp, hC, hC, Algebra.smul_def]
        simp only [map_mul, map_sub]
        ring
      rw [e]
      refine add_mem (Ideal.mul_mem_left _ _ hr) ?_
      have := Ideal.mem_map_of_mem (algebraMap R F) (span_sup_fibreIdeal_le x h.apply_fst hb)
      rw [Ideal.map_map] at this
      refine (Ideal.map_le_iff_le_comap.2 fun p hp => ?_) this
      rw [Ideal.mem_comap, RingHom.comp_apply, ← hcomp]
      refine Ideal.mem_map_of_mem _ ?_
      change y (algebraMap T F (algebraMap A[X] T p)) = 0
      rw [hcomp, hyx]
      exact hp)
  let : Algebra A T := ((algebraMap A[X] T).comp C).toAlgebra
  have : IsScalarTower A A[X] T := .of_algebraMap_eq' rfl
  let : Algebra A[X] F := ((algebraMap T F).comp (algebraMap A[X] T)).toAlgebra
  have : IsScalarTower A[X] T F := .of_algebraMap_eq' rfl
  have : IsScalarTower A[X] R F := .of_algebraMap_eq hcomp
  let : Algebra A F := ((algebraMap T F).comp (algebraMap A T)).toAlgebra
  have : IsScalarTower A T F := .of_algebraMap_eq' rfl
  have : IsScalarTower A R F := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A A[X] R, ← hcomp]
    rfl
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing A[X] T
  obtain ⟨g', hg', hind⟩ := h.exists_mul_eq_zero hyx hdvd hg hgen
  obtain ⟨u, v, hu, hv, huv⟩ := h.exists_mul_sq_sub_mem
  obtain ⟨t, ht, c, hc⟩ := hdvd (algebraMap R F u) (by rw [hyx, hu]; exact one_ne_zero)
  let T' := Localization.Away (g * g')
  let F' := Localization (Algebra.algebraMapSubmonoid F (Submonoid.powers (g * g')))
  have : IsLocalization.Away (algebraMap T F (g * g')) F' := by
    rw [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  obtain ⟨hgen', hind'⟩ := RingTheory.localization_basis (g := g * g') (w := algebraMap R F w)
    (T' := T') (F' := F') (fun f => by
      obtain ⟨a, b, e⟩ := hgen f
      refine ⟨g' * a, g' * b, ?_⟩
      simp only [map_mul]
      linear_combination algebraMap T F g' * e) (fun a b e => by
      obtain ⟨h1, h2⟩ := hind a b e
      exact ⟨by rw [mul_assoc, h1, mul_zero], by rw [mul_assoc, h2, mul_zero]⟩)
  obtain ⟨a, b, hab⟩ := hgen' (algebraMap F F' (algebraMap R F w) ^ 2)
  obtain ⟨m, rfl⟩ : (2 : T') ∣ b := IsUnit.dvd (by
    have := (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℂ))).map
      ((algebraMap A[X] T').comp (C.comp (algebraMap ℂ A)))
    rwa [map_ofNat] at this)
  obtain ⟨e, he⟩ := RingTheory.exists_algEquiv_adjoinRoot hgen' hind' hab
  let Y : F' →+* ℂ := IsLocalization.Away.lift (algebraMap T F (g * g')) (g := y) (by
    rw [map_mul, map_mul, hg, one_mul]
    exact isUnit_iff_ne_zero.2 hg')
  have hY (f : F) : Y (algebraMap F F' f) = y f := IsLocalization.Away.lift_eq _ _ f
  have hT (t : T) : algebraMap T' F' (algebraMap T T' t) = algebraMap F F' (algebraMap T F t) := by
    rw [← IsScalarTower.algebraMap_apply T T' F', ← IsScalarTower.algebraMap_apply T F F']
  have hB (f : A[X]) : algebraMap T' F' (algebraMap A[X] T' f) =
      algebraMap F F' (algebraMap R F (algebraMap A[X] R f)) := by
    rw [IsScalarTower.algebraMap_apply A[X] T T', hT, hcomp]
  obtain ⟨γ, δ, hγ⟩ := hgen' (algebraMap F F' (c * algebraMap R F v))
  let I : Ideal T' :=
    (RingHom.ker (x.toRingHom.comp (algebraMap A R))).map ((algebraMap A[X] T').comp C)
  have hI : (fibreIdeal A x).map ((algebraMap F F').comp (algebraMap R F)) =
      I.map (algebraMap T' F') := by
    rw [fibreIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hB,
      ← algebraMap_eq, ← IsScalarTower.algebraMap_apply A A[X] R]
  have hmem := Ideal.mul_mem_left _ (algebraMap F F' c) (hI ▸ Ideal.mem_map_of_mem _ huv)
  obtain ⟨h1, h2⟩ := RingTheory.mem_of_add_mul_mem_map hgen' hind' (I := I)
    (a := algebraMap T T' t * a - γ * algebraMap A[X] T' X ^ 2)
    (b := algebraMap T T' t * (2 * m) - δ * algebraMap A[X] T' X ^ 2) (by
      convert hmem using 1
      have hc' := congrArg (algebraMap F F') hc
      simp only [map_mul, map_sub, map_pow, RingHom.comp_apply, hT, hB] at hγ hc' hab ⊢
      linear_combination algebraMap F F' (algebraMap T F t) * hab -
        algebraMap F F' (algebraMap R F (algebraMap A[X] R X)) ^ 2 * hγ +
          algebraMap F F' (algebraMap R F w) ^ 2 * hc')
  have hYE (t : T') : Y (e.symm (AdjoinRoot.of _ t)) = Y (algebraMap T' F' t) :=
    congrArg Y (e.symm.commutes t)
  have hYt : Y (algebraMap T' F' (algebraMap T T' t)) = 1 := by rw [hT, hY, ht]
  have hYX : Y (algebraMap T' F' (algebraMap A[X] T' X)) = 0 := by rw [hB, hY, hyx, h.apply_fst]
  have hYγ : Y (algebraMap T' F' γ) = 1 := by
    have h1 := congrArg Y hγ
    rw [map_add, map_mul, hY, hY, hyx, h.apply_snd, mul_zero, add_zero, map_mul, hyx, hv,
      mul_one] at h1
    have h2 := congrArg y hc
    rw [ht, map_mul, hyx, hu, one_mul] at h2
    rw [h1, h2]
  refine ⟨T', inferInstance, inferInstance, m, a + m ^ 2, 4 * algebraMap T T' t ^ 2,
    4 * algebraMap T T' t * γ + δ ^ 2 * algebraMap A[X] T' X ^ 2,
    e.toRingHom.comp ((algebraMap F F').comp (algebraMap R F)), Y.comp e.symm.toRingHom,
    inferInstance, ?_, fun r => ?_, fun f => ?_, he, ?_, ?_, ?_⟩
  · have : Algebra.Etale F F' := .of_isLocalizationAway (algebraMap T F (g * g'))
    refine RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _
      (RingHom.etale_algebraMap.2 inferInstance) (RingHom.etale_algebraMap.2 inferInstance))
      (.of_bijective e.bijective)
  · exact (congrArg Y (e.symm_apply_apply _)).trans ((hY _).trans (hyx r))
  · exact (congrArg e (hB f).symm).trans (e.commutes _)
  · refine ne_of_eq_of_ne (hYE _) ?_
    rw [map_mul, map_mul, map_pow, map_pow, hYt, map_ofNat, map_ofNat]
    norm_num
  · refine ne_of_eq_of_ne (hYE _) ?_
    simp only [map_add, map_mul, map_pow, hYt, hYγ, hYX, map_ofNat]
    norm_num
  · have e' : 4 * algebraMap T T' t ^ 2 * (a + m ^ 2) - (4 * algebraMap T T' t * γ +
        δ ^ 2 * algebraMap A[X] T' X ^ 2) * algebraMap A[X] T' X ^ 2 =
        4 * algebraMap T T' t * (algebraMap T T' t * a - γ * algebraMap A[X] T' X ^ 2) +
          (algebraMap T T' t * (2 * m) + δ * algebraMap A[X] T' X ^ 2) *
            (algebraMap T T' t * (2 * m) - δ * algebraMap A[X] T' X ^ 2) := by
      ring
    rw [e']
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

end GromovWitten.IsNodeFrame
