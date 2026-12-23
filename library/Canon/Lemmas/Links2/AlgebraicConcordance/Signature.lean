import Canon.Lemmas.Links2.AlgebraicConcordance.QuadraticForm
import Canon.Knot.AlgebraicConcordance
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Lemmas on Milnor signatures

The signature of a bilinear form on a primary component of an operator that is skew for its
symmetric part: invariance under isometries, orthogonal sums, and vanishing for metabolic forms.
-/

open Polynomial TensorProduct Module

noncomputable section

namespace Published2.AlgebraicConcordance

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The primary component of the operator `x` for the eigenvalues `z` and `conj z`. -/
def component (x : End ℝ V) (z : ℂ) : Submodule ℝ V := (aeval x (minpoly ℝ z)).maxGenEigenspace 0

/-- The signature of the form `b` on the primary component of the operator `x` at `z`. -/
def componentSignature (b : LinearMap.BilinForm ℝ V) (x : End ℝ V) (z : ℂ) : ℤ :=
  let Q : QuadraticForm ℝ (component x z) :=
    (LinearMap.BilinMap.toQuadraticMap b).restrict (component x z)
  (sigPos (M := component x z) Q : ℤ) - sigNeg (M := component x z) Q

theorem mem_component {x : End ℝ V} {z : ℂ} {u : V} :
    u ∈ component x z ↔ ∃ k : ℕ, (aeval x (minpoly ℝ z ^ k)) u = 0 := by
  rw [component, End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero, map_pow]

/-- The signature vanishes at `z` if a polynomial prime to the minimal polynomial of `z` annihilates
the operator. -/
theorem componentSignature_eq_zero_of_isCoprime {b : LinearMap.BilinForm ℝ V} {x : End ℝ V} {z : ℂ}
    {p q : ℝ[X]} (hp : aeval z p = 0) (hq : aeval x q = 0) (h : IsCoprime p q) :
    componentSignature b x z = 0 := by
  have h0 (u : component x z) : u = 0 := by
    obtain ⟨k, hk⟩ := mem_component.1 u.2
    obtain ⟨r, s, hrs⟩ := (h.of_isCoprime_of_dvd_left (minpoly.dvd ℝ z hp)).pow_left (m := k)
    have h1 := congrArg (fun f => aeval x f (u : V)) hrs
    rw [map_add, map_mul, map_mul, hq, mul_zero, add_zero, map_one, End.mul_apply, hk,
      map_zero] at h1
    exact Subtype.ext h1.symm
  have : Subsingleton (component x z) := ⟨fun u v => (h0 u).trans (h0 v).symm⟩
  let Q : QuadraticForm ℝ (component x z) :=
    (LinearMap.BilinMap.toQuadraticMap b).restrict (component x z)
  have h1 : QuadraticMap.PosDef Q := fun u hu => (hu (h0 u)).elim
  have h2 := sigPos_of_posDef (M := component x z) h1
  rw [finrank_zero_of_subsingleton] at h2
  rw [componentSignature, h2.1, h2.2]
  rfl

/-- Operators that correspond under a linear map have corresponding polynomials. -/
theorem aeval_apply_of_comm {x : End ℝ V} {x' : End ℝ V'} {e : V →ₗ[ℝ] V'}
    (h : ∀ u, x' (e u) = e (x u)) (q : ℝ[X]) (u : V) : aeval x' q (e u) = e (aeval x q u) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have hn : (x' ^ n) (e u) = e ((x ^ n) u) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih, h]
    rw [aeval_monomial, aeval_monomial, End.mul_apply, End.mul_apply, hn]
    simp [algebraMap_end_apply]

/-- Isometric forms with operators have the same signatures. -/
theorem componentSignature_congr {b : LinearMap.BilinForm ℝ V} {b' : LinearMap.BilinForm ℝ V'}
    {x : End ℝ V} {x' : End ℝ V'} (e : V ≃ₗ[ℝ] V') (hb : ∀ u, b' (e u) (e u) = b u u)
    (hx : ∀ u, x' (e u) = e (x u)) (z : ℂ) :
    componentSignature b' x' z = componentSignature b x z := by
  have h : (component x z).map (e : V →ₗ[ℝ] V') = component x' z := by
    ext u
    obtain ⟨v, rfl⟩ := e.surjective u
    rw [Submodule.mem_map_equiv, e.symm_apply_apply, mem_component, mem_component]
    refine exists_congr fun k => ?_
    rw [← LinearEquiv.coe_coe, aeval_apply_of_comm hx, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff]
  let E : ((LinearMap.BilinMap.toQuadraticMap b).restrict (component x z)).IsometryEquiv
      ((LinearMap.BilinMap.toQuadraticMap b').restrict (component x' z)) :=
    { e.ofSubmodules _ _ h with map_app' := fun u => hb u }
  have h1 := QuadraticMap.Equivalent.sigPos_eq (M := component x z) (M' := component x' z) ⟨E⟩
  have h2 := QuadraticMap.Equivalent.sigNeg_eq (M := component x z) (M' := component x' z) ⟨E⟩
  rw [componentSignature, componentSignature, h1, h2]

/-- The signature of the negative of a form. -/
theorem componentSignature_neg (b : LinearMap.BilinForm ℝ V) (x : End ℝ V) (z : ℂ) :
    componentSignature (-b) x z = -componentSignature b x z := by
  have h : (LinearMap.BilinMap.toQuadraticMap (-b)).restrict (component x z) =
      -(LinearMap.BilinMap.toQuadraticMap b).restrict (component x z) := rfl
  rw [componentSignature, componentSignature, h, sigPos_neg (M := component x z),
    sigNeg_neg (M := component x z), neg_sub]

/-- The components of an operator on a product. -/
theorem component_prodMap (x : End ℝ V) (x' : End ℝ V') (z : ℂ) :
    component (x.prodMap x') z = (component x z).prod (component x' z) := by
  have h1 (q : ℝ[X]) (u : V × V') : (aeval (x.prodMap x') q u).1 = aeval x q u.1 :=
    (aeval_apply_of_comm (e := LinearMap.fst ℝ V V') (fun _ => rfl) q u).symm
  have h2 (q : ℝ[X]) (u : V × V') : (aeval (x.prodMap x') q u).2 = aeval x' q u.2 :=
    (aeval_apply_of_comm (e := LinearMap.snd ℝ V V') (fun _ => rfl) q u).symm
  ext u
  simp only [Submodule.mem_prod, mem_component, Prod.ext_iff, h1, h2, Prod.fst_zero, Prod.snd_zero]
  refine ⟨fun ⟨k, hk⟩ => ⟨⟨k, hk.1⟩, k, hk.2⟩, fun ⟨⟨k, hk⟩, l, hl⟩ => ⟨k + l, ?_, ?_⟩⟩
  · rw [add_comm, pow_add, map_mul, End.mul_apply, hk, map_zero]
  · rw [pow_add, map_mul, End.mul_apply, hl, map_zero]

/-- The signature of an orthogonal sum. -/
theorem componentSignature_orthogonalSum [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (b : LinearMap.BilinForm ℝ V) (b' : LinearMap.BilinForm ℝ V') (x : End ℝ V) (x' : End ℝ V')
    (z : ℂ) : componentSignature (b.orthogonalSum b') (x.prodMap x') z =
      componentSignature b x z + componentSignature b' x' z := by
  let Q : QuadraticForm ℝ (component x z) :=
    (LinearMap.BilinMap.toQuadraticMap b).restrict (component x z)
  let Q' : QuadraticForm ℝ (component x' z) :=
    (LinearMap.BilinMap.toQuadraticMap b').restrict (component x' z)
  let E : ((LinearMap.BilinMap.toQuadraticMap (b.orthogonalSum b')).restrict
      (component (x.prodMap x') z)).IsometryEquiv (Q.prod Q') :=
    { toFun := fun u => (⟨u.1.1, ((component_prodMap x x' z).le u.2).1⟩,
        ⟨u.1.2, ((component_prodMap x x' z).le u.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨(u.1.1, u.2.1), (component_prodMap x x' z).ge ⟨u.1.2, u.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_app' := fun _ => rfl }
  have h1 := QuadraticMap.Equivalent.sigPos_eq (M := component (x.prodMap x') z)
    (M' := component x z × component x' z) ⟨E⟩
  have h2 := QuadraticMap.Equivalent.sigNeg_eq (M := component (x.prodMap x') z)
    (M' := component x z × component x' z) ⟨E⟩
  have h3 := sigPos_prod (M := component x z) (N := component x' z) Q Q'
  have h4 := sigNeg_prod (M := component x z) (N := component x' z) Q Q'
  rw [componentSignature, componentSignature, componentSignature, h1, h2]
  change ((sigPos (M := component x z × component x' z) (Q.prod Q') : ℕ) : ℤ) -
    (sigNeg (M := component x z × component x' z) (Q.prod Q') : ℕ) = _
  rw [h3, h4]
  push_cast
  ring

/-- A polynomial of a skew operator has the polynomial of its negative as its adjoint. -/
theorem apply_aeval_left {S : LinearMap.BilinForm ℝ V} {x : End ℝ V}
    (hx : ∀ u v, S (x u) v = S u ((-x) v)) (q : ℝ[X]) (u v : V) :
    S (aeval x q u) v = S u (aeval x (q.comp (-X)) v) := by
  rw [aeval_comp, map_neg, aeval_X]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have hn : S ((x ^ n) u) v = S u (((-x) ^ n) v) := by
      induction n generalizing v with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ, End.mul_apply, End.mul_apply, hx, ih]
    rw [aeval_monomial, aeval_monomial, End.mul_apply, End.mul_apply, algebraMap_end_apply,
      algebraMap_end_apply, map_smul, map_smul, LinearMap.smul_apply, hn]

/-- Off the imaginary axis the symmetric part vanishes on the primary components. -/
theorem apply_eq_zero_of_re_ne_zero {S : LinearMap.BilinForm ℝ V} {x : End ℝ V}
    (hx : ∀ u v, S (x u) v = S u ((-x) v)) {z : ℂ} (hz : z.re ≠ 0) {u v : V}
    (hu : u ∈ component x z) (hv : v ∈ component x z) : S u v = 0 := by
  have hi : IsIntegral ℝ z := Algebra.IsIntegral.isIntegral z
  have hc : IsCoprime (minpoly ℝ z) ((minpoly ℝ z).comp (-X)) := by
    refine (minpoly.irreducible hi).coprime_iff_not_dvd.2 fun h => ?_
    have h0 : aeval (-z) (minpoly ℝ z) = 0 := by
      have := (minpoly.dvd_iff).1 h
      rwa [aeval_comp, map_neg, aeval_X] at this
    have h1 : minpoly ℝ z ∣ X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) := by
      refine minpoly.dvd ℝ z ?_
      apply Complex.ext <;> simp [Complex.normSq_apply, pow_two] <;> ring
    have h2 : aeval (-z) (X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)) = 0 :=
      Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero h1 h0
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp [Complex.normSq_apply, pow_two] at h3 h4
    have h5 : z.im = 0 := by
      have : 4 * z.re * z.im = 0 := by linarith
      simpa [hz] using this
    rw [h5] at h3
    exact hz (by nlinarith)
  obtain ⟨k, hk⟩ := mem_component.1 hu
  obtain ⟨l, hl⟩ := mem_component.1 hv
  obtain ⟨a, b, hab⟩ := (hc.pow (m := l) (n := k))
  have h : v = aeval x (((minpoly ℝ z) ^ k).comp (-X)) (aeval x b v) := by
    have := congrArg (fun q => aeval x q v) hab
    simp only [map_add, map_mul, LinearMap.add_apply, End.mul_apply, hl, map_zero, zero_add,
      map_one, End.one_apply] at this
    rw [← End.mul_apply, ← map_mul, mul_comm, map_mul, End.mul_apply, pow_comp]
    exact this.symm
  rw [h, ← apply_aeval_left hx, hk, map_zero, LinearMap.zero_apply]

/-- Off the imaginary axis the signatures vanish. -/
theorem componentSignature_eq_zero_of_re_ne_zero {b : LinearMap.BilinForm ℝ V} {x : End ℝ V}
    (hx : ∀ u v, (b + b.flip) (x u) v = (b + b.flip) u ((-x) v)) {z : ℂ} (hz : z.re ≠ 0) :
    componentSignature b x z = 0 := by
  have h (u : V) (hu : u ∈ component x z) : b u u = 0 := by
    have : b u u + b u u = 0 := apply_eq_zero_of_re_ne_zero hx hz hu hu
    linarith
  have h' : -(LinearMap.BilinMap.toQuadraticMap b).restrict (component x z) =
      (LinearMap.BilinMap.toQuadraticMap b).restrict (component x z) := by
    ext u
    exact (neg_eq_zero.2 (h _ u.2)).trans (h _ u.2).symm
  have h'' := sigPos_neg (M := component x z)
    (Q := (LinearMap.BilinMap.toQuadraticMap b).restrict (component x z))
  rw [h'] at h''
  rw [componentSignature, h'', sub_self]

/-- On the imaginary axis the component is orthogonal to its complement. -/
theorem apply_eq_zero_of_re_eq_zero {S : LinearMap.BilinForm ℝ V} {x : End ℝ V}
    (hx : ∀ u v, S (x u) v = S u ((-x) v)) {z : ℂ} (hz : z.re = 0) {u : V} {k : ℕ}
    (hu : aeval x (minpoly ℝ z ^ k) u = 0) (v : V) : S u (aeval x (minpoly ℝ z ^ k) v) = 0 := by
  have h : (minpoly ℝ z).comp (-X) ∣ minpoly ℝ z := by
    rw [← dvd_comp_neg_X_iff]
    refine minpoly.dvd ℝ z ?_
    have h1 : -z = Complex.conjAe z := Complex.ext (by simp [hz]) (by simp)
    rw [aeval_comp, map_neg, aeval_X, h1]
    exact (aeval_algHom_apply Complex.conjAe z _).trans (by rw [minpoly.aeval, map_zero])
  obtain ⟨g, hg⟩ := pow_dvd_pow_of_dvd h k
  rw [hg, map_mul, End.mul_apply, ← pow_comp, ← apply_aeval_left hx, hu, map_zero,
    LinearMap.zero_apply]

/-- A nondegenerate form is nondegenerate on each of two orthogonal complements. -/
theorem radical_restrict_eq_bot {b : LinearMap.BilinForm ℝ V} (hb : (b + b.flip).Nondegenerate)
    {W W' : Submodule ℝ V} (h : Codisjoint W W') (h0 : ∀ u ∈ W, ∀ v ∈ W', (b + b.flip) u v = 0) :
    ((LinearMap.BilinMap.toQuadraticMap b).restrict W).radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext (hb.1 u fun v => ?_)
  obtain ⟨w, w', hw, hw', rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h v
  rw [map_add, h0 _ u.2 _ hw', add_zero]
  have h1 := LinearMap.congr_fun hu.2 ⟨w, hw⟩
  have h2 : b (u + w) (u + w) - b u u - b w w = 0 := h1
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at h2
  change b u w + b w u = 0
  linarith

/-- **Metabolic forms** have signature zero: the form vanishes on an invariant subspace of half the
dimension. -/
theorem componentSignature_eq_zero_of_isotropic [FiniteDimensional ℝ V]
    {b : LinearMap.BilinForm ℝ V} {x : End ℝ V} (hb : (b + b.flip).Nondegenerate)
    (hx : ∀ u v, (b + b.flip) (x u) v = (b + b.flip) u ((-x) v)) {P : Submodule ℝ V}
    (hP : ∀ u ∈ P, x u ∈ P) (h0 : ∀ u ∈ P, b u u = 0) (hd : 2 * finrank ℝ P = finrank ℝ V) (z : ℂ) :
    componentSignature b x z = 0 := by
  by_cases hz : z.re = 0
  swap
  · exact componentSignature_eq_zero_of_re_ne_zero hx hz
  set f : End ℝ V := aeval x (minpoly ℝ z) with hf
  have hfP : ∀ u ∈ P, f u ∈ P := fun u hu => by
    have := aeval_apply_of_comm (x := x.restrict hP) (e := P.subtype) (fun _ => rfl)
      (minpoly ℝ z) ⟨u, hu⟩
    exact this ▸ (aeval (x.restrict hP) (minpoly ℝ z) ⟨u, hu⟩).2
  obtain ⟨k, ⟨hk, hk'⟩, hk''⟩ := ((f.eventually_isCompl_ker_pow_range_pow.and
    (f.restrict hfP).eventually_isCompl_ker_pow_range_pow).and
    (Filter.eventually_ge_atTop (finrank ℝ V))).exists
  have hc : component x z = LinearMap.ker (f ^ k) := by
    rw [component, End.maxGenEigenspace_eq_genEigenspace_finrank,
      ← End.genEigenspace_eq_genEigenspace_finrank_of_le f 0 hk'', End.genEigenspace_nat, zero_smul,
      sub_zero]
  rw [← hc] at hk
  have hfk (u : P) : ((f.restrict hfP ^ k) u : V) = (f ^ k) u := by
    rw [End.pow_restrict k]
    rfl
  have hS (u : V) (hu : u ∈ component x z) (v : V) (hv : v ∈ LinearMap.range (f ^ k)) :
      (b + b.flip) u v = 0 := by
    obtain ⟨v, rfl⟩ := hv
    rw [hc, LinearMap.mem_ker] at hu
    rw [hf, ← map_pow] at hu ⊢
    exact apply_eq_zero_of_re_eq_zero hx hz hu v
  have hr := radical_restrict_eq_bot hb hk.codisjoint hS
  have hr' := radical_restrict_eq_bot hb hk.codisjoint.symm fun u hu v hv =>
    (add_comm _ _).trans (hS v hv u hu)
  have e := Submodule.finrank_add_eq_of_isCompl hk
  have e' := Submodule.finrank_add_eq_of_isCompl hk'
  -- the two parts of the isotropic subspace
  let K : Submodule ℝ (component x z) :=
    ((LinearMap.ker (f.restrict hfP ^ k)).map P.subtype).submoduleOf (component x z)
  let R : Submodule ℝ (LinearMap.range (f ^ k)) :=
    ((LinearMap.range (f.restrict hfP ^ k)).map P.subtype).submoduleOf (LinearMap.range (f ^ k))
  have hK : finrank ℝ K = finrank ℝ (LinearMap.ker (f.restrict hfP ^ k)) := by
    have h : (LinearMap.ker (f.restrict hfP ^ k)).map P.subtype ≤ component x z := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hc, LinearMap.mem_ker]
      exact (hfk u).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.1 hu))
    exact (Submodule.submoduleOfEquivOfLe h).finrank_eq.trans
      (Submodule.equivMapOfInjective P.subtype P.injective_subtype _).finrank_eq.symm
  have hR : finrank ℝ R = finrank ℝ (LinearMap.range (f.restrict hfP ^ k)) := by
    have h : (LinearMap.range (f.restrict hfP ^ k)).map P.subtype ≤ LinearMap.range (f ^ k) := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hfk u).symm⟩
    exact (Submodule.submoduleOfEquivOfLe h).finrank_eq.trans
      (Submodule.equivMapOfInjective P.subtype P.injective_subtype _).finrank_eq.symm
  have h1 := two_mul_finrank_le_of_isotropic (M := component x z) hr (P := K) fun u hu => by
    obtain ⟨v, -, hv : (v : V) = u⟩ := hu
    exact h0 _ (hv ▸ v.2)
  have h2 := two_mul_finrank_le_of_isotropic (M := LinearMap.range (f ^ k)) hr' (P := R)
    fun u hu => by
      obtain ⟨v, -, hv : (v : V) = u⟩ := hu
      exact h0 _ (hv ▸ v.2)
  rw [componentSignature, h1.2 (by omega), sub_self]

end Published2.AlgebraicConcordance
