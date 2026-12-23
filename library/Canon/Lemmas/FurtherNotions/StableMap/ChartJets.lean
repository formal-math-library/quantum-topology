import Canon.Lemmas.FurtherNotions.StableMap.AxesChart
import Canon.Lemmas.FurtherNotions.StableMap.SquareRoot
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Smooth.Basic

/-!
# Curves without étale charts to the union of the axes

A tangent vector of the union of the axes is the sum of two tangent vectors that extend to jets of
higher order. This is inherited along étale maps and fails for a cusp.

## Main definitions

* `FurtherNotions.StableMap.jetPairs`: the pairs of jets with the same value.
* `FurtherNotions.StableMap.jetSum`: the sum of their tangent vectors.

## Main results

* `FurtherNotions.StableMap.exists_etale_of_chart`: an algebra that is étale over both sides of a chart.
* `FurtherNotions.StableMap.exists_lift_of_chart`: a lifting property of points with étale charts.
* `FurtherNotions.StableMap.not_hasAxesChart_sqrt`: the double cover of a line has no chart over a zero
  of order at least three of the polynomial over which it branches.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped DualNumber QuadraticAlgebra

namespace FurtherNotions.StableMap

/-- A lift along a smooth map of rings. -/
theorem exists_lift_of_formallySmooth {A B S T : Type} [CommRing A] [CommRing B] [CommRing S]
    [CommRing T] {f : A →+* B} (hf : f.FormallySmooth) {g : S →+* T} (hg : Function.Surjective g)
    (hn : ∀ x y z w, g x = 0 → g y = 0 → g z = 0 → g w = 0 → x * y * (z * w) = 0) {u : A →+* S}
    {v : B →+* T} (h : g.comp u = v.comp f) : ∃ w : B →+* S, w.comp f = u ∧ g.comp w = v := by
  algebraize [f, u, g.comp u]
  let g' : S →ₐ[A] T := { g with commutes' := fun _ => rfl }
  let v' : B →ₐ[A] T := { v with commutes' := fun a => (DFunLike.congr_fun h a).symm }
  have hK : RingHom.ker g ^ 4 = 0 := by
    have h4 : RingHom.ker g ^ 4 =
        RingHom.ker g * RingHom.ker g * (RingHom.ker g * RingHom.ker g) := by ring
    refine h4.trans (le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_))
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun a a' h h' => by
      rw [add_mul]
      exact add_mem h h'
    refine Submodule.mul_induction_on hb (fun z hz w hw => hn x y z w hx hy hz hw)
      fun b b' h h' => by
      rw [mul_add]
      exact add_mem h h'
  let w := Algebra.FormallySmooth.liftOfSurjective v' g' hg ⟨4, hK⟩
  exact ⟨w, w.comp_algebraMap,
    RingHom.ext fun b => Algebra.FormallySmooth.liftOfSurjective_apply v' g' hg ⟨4, hK⟩ b⟩

variable (κ : Type) [Field κ]

/-- Jets of order three of a curve. -/
abbrev Jet : Type := SqrtAlgebra κ[ε] ε

variable {κ} in
/-- A jet whose square is the multiple of a cube has no tangent vector. -/
theorem fst_im_eq_zero_of_mul_self {z u v : Jet κ} (hz : z.re.fst = 0) (hu : u.re.fst = 0)
    (h : z * z = u ^ 3 * v) : z.im.fst = 0 := by
  simpa [pow_succ, hz, hu] using congrArg (fun y => y.re.snd) h

/-- The pairs of jets with the same value. -/
def jetPairs : Subalgebra κ (Jet κ × Jet κ) where
  carrier := {z | z.1.re.fst = z.2.re.fst}
  mul_mem' {y z} hy hz := by
    simp_all
  add_mem' {y z} hy hz := by
    simp_all
  algebraMap_mem' r := rfl

variable {κ}

/-- The sum of the tangent vectors of two jets with the same value. -/
def jetSum : jetPairs κ →ₐ[κ] κ[ε] where
  toFun z := .inl z.1.1.re.fst + .inr (z.1.1.im.fst + z.1.2.im.fst)
  map_one' := by ext <;> simp
  map_mul' y z := by
    have hy : y.1.1.re.fst = y.1.2.re.fst := y.2
    have hz : z.1.1.re.fst = z.1.2.re.fst := z.2
    ext
    · simp
    · simp [hy, hz]
      ring
  map_zero' := by ext <;> simp
  map_add' y z := by
    ext
    · simp
    · simp
      ring
  commutes' r := by
    ext
    · simp
      rfl
    · simp
      exact add_zero 0

/-- The sum of a pair of jets has their common value, and the sum of their tangent vectors as
tangent vector. -/
theorem jetSum_apply (z : jetPairs κ) :
    jetSum z = .inl z.1.1.re.fst + .inr (z.1.1.im.fst + z.1.2.im.fst) := rfl

/-- Every tangent vector is the sum of the tangent vectors of a pair of jets. -/
theorem jetSum_surjective : Function.Surjective (jetSum (κ := κ)).toRingHom := fun z =>
  ⟨⟨(⟨.inl z.fst, .inl z.snd⟩, ⟨.inl z.fst, 0⟩), rfl⟩,
    (jetSum_apply _).trans (by ext <;> simp)⟩

/-- The product of four pairs of jets on which `jetSum` vanishes is zero. -/
theorem mul_eq_zero_of_jetSum {w x y z : jetPairs κ} (hw : jetSum w = 0) (hx : jetSum x = 0)
    (hy : jetSum y = 0) (hz : jetSum z = 0) : w * x * (y * z) = 0 := by
  have hK (z : jetPairs κ) (hz : jetSum z = 0) : z.1.1.re.fst = 0 ∧ z.1.2.re.fst = 0 := by
    have h1 : z.1.1.re.fst = 0 := by simpa [jetSum_apply] using congrArg TrivSqZeroExt.fst hz
    exact ⟨h1, z.2.symm.trans h1⟩
  obtain ⟨h1, h2⟩ := hK w hw
  obtain ⟨h3, h4⟩ := hK x hx
  obtain ⟨h5, h6⟩ := hK y hy
  obtain ⟨h7, h8⟩ := hK z hz
  refine Subtype.ext (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_)) <;>
    ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- A tangent vector of the union of the axes is the sum of the tangent vectors of two jets. -/
theorem exists_jetSum_eq_of_mul_eq_zero {v w : κ[ε]} (h : v * w = 0) :
    ∃ y z : jetPairs κ, y * z = 0 ∧ jetSum y = v ∧ jetSum z = w := by
  have h1 : v.fst * w.fst = 0 := congrArg TrivSqZeroExt.fst h
  have h2 : v.fst * w.snd + v.snd * w.fst = 0 := congrArg TrivSqZeroExt.snd h
  have h3 : v.fst * w.snd = 0 := by
    obtain h1 | h1 := mul_eq_zero.1 h1
    · rw [h1, zero_mul]
    · rwa [h1, mul_zero, add_zero] at h2
  have h4 : v.snd * w.fst = 0 := by linear_combination h2 - h3
  refine ⟨⟨(⟨.inl v.fst, .inl v.snd⟩, ⟨.inl v.fst, 0⟩), rfl⟩,
    ⟨(⟨.inl w.fst, 0⟩, ⟨.inl w.fst, .inl w.snd⟩), rfl⟩, ?_, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_)) <;>
      ext <;> simp [h1, h3, h4]
  · ext <;> simp [jetSum_apply]
  · ext <;> simp [jetSum_apply]

/-- Every tangent vector of the union of the axes is a sum of two that extend to jets. -/
theorem exists_jetSum_comp_eq [Algebra ℂ κ] (v : AxesRing →ₐ[ℂ] κ[ε]) :
    ∃ u : AxesRing →ₐ[ℂ] jetPairs κ, (jetSum.restrictScalars ℂ).comp u = v := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_jetSum_eq_of_mul_eq_zero (v := v (axesCoord 0))
    (w := v (axesCoord 1)) (by rw [← map_mul, axesCoord_mul, map_zero])
  exact ⟨axesPoint a b hab, axesHom_ext (Fin.forall_fin_two.2
    ⟨(congrArg jetSum (axesPoint_zero a b hab)).trans ha,
      (congrArg jetSum (axesPoint_one a b hab)).trans hb⟩)⟩

/-- A pair of jets whose square is the multiple of a cube has no tangent vector. -/
theorem jetSum_ne_eps {u v z : jetPairs κ} (hu : jetSum u = 0) (h : z * z = u ^ 3 * v) :
    jetSum z ≠ ε := by
  intro hz
  have h1 : z.1.1.re.fst = 0 := by simpa [jetSum_apply] using congrArg TrivSqZeroExt.fst hz
  have h2 : z.1.1.im.fst + z.1.2.im.fst = 1 := by
    simpa [jetSum_apply] using congrArg TrivSqZeroExt.snd hz
  have h3 : u.1.1.re.fst = 0 := by simpa [jetSum_apply] using congrArg TrivSqZeroExt.fst hu
  rw [fst_im_eq_zero_of_mul_self h1 h3 (congrArg (·.1.1) h), fst_im_eq_zero_of_mul_self
    (z.2.symm.trans h1) (u.2.symm.trans h3) (congrArg (·.1.2) h), add_zero] at h2
  exact zero_ne_one h2

/-- **A point with an étale chart to an affine scheme** has an algebra that is étale over both. -/
theorem exists_etale_of_chart {P R : Type} [CommRing P] [Algebra ℂ P] [CommRing R] [Algebra ℂ R]
    {x : Spec (.of R)} (h : ∃ (U : Scheme.{0}) (i : U ⟶ Spec (.of R)) (j : U ⟶ Spec (.of P)),
      Etale i ∧ Etale j ∧ x ∈ Set.range i ∧ i ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
        j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ P))) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (f : R →ₐ[ℂ] B) (g : P →ₐ[ℂ] B) (y : Ideal B),
      f.toRingHom.Etale ∧ g.toRingHom.Etale ∧ y.IsPrime ∧ y.comap f = x.asIdeal := by
  obtain ⟨U, i, j, hi, hj, ⟨u, rfl⟩, hw⟩ := h
  obtain ⟨B, l, _, y, rfl⟩ := U.exists_Spec_apply_eq u
  obtain ⟨f, hf⟩ := Spec.map_surjective (l ≫ i)
  obtain ⟨g, hg⟩ := Spec.map_surjective (l ≫ j)
  have etale {A C : CommRingCat.{0}} {f : A ⟶ C} (h : Etale (Spec.map f)) : f.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).1 h
  have hfE := etale (f := f) (hf ▸ inferInstance)
  have hgE := etale (f := g) (hg ▸ inferInstance)
  have hfg : f.hom.comp (algebraMap ℂ R) = g.hom.comp (algebraMap ℂ P) := by
    have := congrArg (l ≫ ·) hw
    simp only [← Category.assoc, ← hf, ← hg, ← Spec.map_comp] at this
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  let := (f.hom.comp (algebraMap ℂ R)).toAlgebra
  refine ⟨B, inferInstance, inferInstance, { f.hom with commutes' := fun _ => rfl },
    { g.hom with commutes' := fun c => (DFunLike.congr_fun hfg c).symm }, y.asIdeal, hfE, hgE,
    y.isPrime, ?_⟩
  have hx : i (l y) = Spec.map f y := by rw [hf]; rfl
  rw [hx]
  rfl

/-- **Lifting at a point with an étale chart to an affine scheme.** -/
theorem exists_lift_of_chart {P R : Type} [CommRing P] [Algebra ℂ P] [CommRing R] [Algebra ℂ R]
    {x : Spec (.of R)} (h : ∃ (U : Scheme.{0}) (i : U ⟶ Spec (.of R)) (j : U ⟶ Spec (.of P)),
      Etale i ∧ Etale j ∧ x ∈ Set.range i ∧ i ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
        j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ P))) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra ℂ κ) (e : R →ₐ[ℂ] κ), RingHom.ker e = x.asIdeal ∧
      ∀ (S T : Type) [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T] (q : S →ₐ[ℂ] T)
        (p : T →ₐ[ℂ] κ), Function.Surjective q → Function.Surjective p →
        (∀ x y z w, q x = 0 → q y = 0 → q z = 0 → q w = 0 → x * y * (z * w) = 0) →
        (∀ x y, p x = 0 → p y = 0 → x * y = 0) →
        (∀ v : P →ₐ[ℂ] T, ∃ u : P →ₐ[ℂ] S, q.comp u = v) →
        ∀ τ : R →ₐ[ℂ] T, p.comp τ = e → ∃ σ : R →+* S, ∀ r, q (σ r) = τ r := by
  obtain ⟨B, _, _, f, g, y, hf, hg, hy, hx⟩ := exists_etale_of_chart h
  have smooth {A C : Type} [CommRing A] [CommRing C] {f : A →+* C} (h : f.Etale) :
      f.FormallySmooth := ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 h).2.1
  let π : B →ₐ[ℂ] y.ResidueField := IsScalarTower.toAlgHom ℂ B _
  refine ⟨_, inferInstance, inferInstance, π.comp f, ?_,
    fun S T _ _ _ _ q p hq hp hS hT hqp τ hτ => ?_⟩
  · rw [← hx]
    exact Ideal.ext fun r => Ideal.ext_iff.1 (Ideal.ker_algebraMap_residueField y) (f r)
  obtain ⟨τB, hτB, -⟩ := exists_lift_of_formallySmooth (smooth hf) (g := p.toRingHom) hp
    (fun x y z w hx hy _ _ => by rw [hT x y hx hy, zero_mul]) (congrArg AlgHom.toRingHom hτ)
  let τ' : B →ₐ[ℂ] T := { τB with
    commutes' := fun c => (congrArg τB (f.commutes c)).symm.trans
      ((DFunLike.congr_fun hτB (algebraMap ℂ R c)).trans (τ.commutes c)) }
  obtain ⟨u, hu⟩ := hqp (τ'.comp g)
  obtain ⟨σ, hσ, hσ'⟩ := exists_lift_of_formallySmooth (smooth hg) (g := q.toRingHom) hq hS
    (congrArg AlgHom.toRingHom hu)
  exact ⟨σ.comp f.toRingHom,
    fun r => (DFunLike.congr_fun hσ' (f r)).trans (DFunLike.congr_fun hτB r)⟩

/-- **The double cover of a line has no chart to the union of the axes over a zero of order at least
three of the polynomial over which it branches.** -/
theorem not_hasAxesChart_sqrt {b : ℂ[X]} {a : ℂ} (hb : (X - C a) ^ 3 ∣ b)
    {x : Spec (.of (SqrtAlgebra ℂ[X] b))}
    (hx : algebraMap ℂ[X] (SqrtAlgebra ℂ[X] b) (X - C a) ∈ x.asIdeal) :
    ¬HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ (SqrtAlgebra ℂ[X] b)))) x := by
  intro h
  obtain ⟨κ, _, _, e, he, h⟩ := exists_lift_of_chart h
  obtain ⟨c, rfl⟩ := hb
  have hX : e (algebraMap ℂ[X] _ (X - C a)) = 0 := he.ge hx
  have hω : e ω = 0 := by
    rw [← mul_self_eq_zero, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero,
      zero_mul, add_zero, map_mul, map_mul, map_pow, map_pow, hX, zero_pow three_ne_zero, zero_mul]
  let τ : SqrtAlgebra ℂ[X] ((X - C a) ^ 3 * c) →ₐ[ℂ] κ[ε] :=
    SqrtAlgebra.lift (aeval (algebraMap ℂ κ[ε] a)) ε (by simp)
  have hτω : τ ω = ε := SqrtAlgebra.lift_omega ..
  have hτp (p) : τ (algebraMap ℂ[X] _ p) = aeval (algebraMap ℂ κ[ε] a) p :=
    SqrtAlgebra.lift_algebraMap ..
  have hτ : (TrivSqZeroExt.fstHom ℂ κ κ).comp τ = e := by
    refine SqrtAlgebra.hom_ext (fun p => ?_) ?_
    · have : ((TrivSqZeroExt.fstHom ℂ κ κ).comp τ).comp (IsScalarTower.toAlgHom ℂ ℂ[X] _) =
          e.comp (IsScalarTower.toAlgHom ℂ ℂ[X] _) := by
        refine Polynomial.algHom_ext ?_
        change (τ (algebraMap ℂ[X] _ X)).fst = e (algebraMap ℂ[X] _ X)
        rw [map_sub, map_sub, sub_eq_zero] at hX
        rw [hτp, aeval_X, hX]
        exact (e.commutes a).symm
      exact DFunLike.congr_fun this p
    · rw [AlgHom.comp_apply, hτω, hω]
      rfl
  obtain ⟨σ, hσ⟩ := h (jetPairs κ) κ[ε] (jetSum.restrictScalars ℂ) (TrivSqZeroExt.fstHom ℂ κ κ)
    jetSum_surjective (fun z => ⟨.inl z, rfl⟩) (fun _ _ _ _ => mul_eq_zero_of_jetSum)
    (fun x y hx hy => by
      have hx : x.fst = 0 := hx
      have hy : y.fst = 0 := hy
      ext <;> simp [hx, hy]) exists_jetSum_comp_eq τ hτ
  have h1 : jetSum (σ ω) = ε := (hσ _).trans hτω
  have h2 : jetSum (σ (algebraMap ℂ[X] _ (X - C a))) = 0 := (hσ _).trans ((hτp _).trans (by simp))
  have h3 : σ ω * σ ω = σ (algebraMap ℂ[X] _ (X - C a)) ^ 3 * σ (algebraMap ℂ[X] _ c) := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero,
      map_mul, map_mul, map_pow, map_pow]
  exact jetSum_ne_eps h2 h3 h1

end FurtherNotions.StableMap
