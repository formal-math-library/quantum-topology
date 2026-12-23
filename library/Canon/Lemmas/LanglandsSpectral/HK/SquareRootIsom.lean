import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The isomorphisms between two square roots of a line form a finite scheme

In coordinates an isomorphism of two square roots is a matrix whose products of entries are
given, so it is a point of a finite algebra.  Hence morphisms out of two points of the gerbe over
a common point have a pushout that is finite over one of them when the other is finite.

## Main results

* `LanglandsSpectral.exists_finite_pushout_squareRootPoint`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement MvPolynomial

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- Morphisms of square roots factor uniquely along a given factorisation of algebra maps. -/
theorem existsUnique_squareRootPoint_factor {P Q Y : SquareRootPoint L} (g : P ⟶ Q) (g' : P ⟶ Y)
    (w : X.p.obj Q.point ⟶ X.p.obj Y.point) (h : X.p.map g.point ≫ w = X.p.map g'.point) :
    ∃! χ : Q ⟶ Y, X.p.map χ.point = w ∧ g ≫ χ = g' :=
  ClassicalPrestack.existsUnique_factor (squareRootGerbe L) g g' w h

/-- **Isomorphisms of square roots form a finite scheme**: two roots over a morphism of points
have a finite point that is universal among those over which they are compared. -/
theorem exists_finite_comparison {Qc Qw : SquareRootPoint L} (ν : Qc.point ⟶ Qw.point) :
    ∃ (Y : SquareRootPoint L) (f : Qc ⟶ Y) (g : Qw ⟶ Y), f.point = ν ≫ g.point ∧
      (X.p.map g.point).hom.toRingHom.Finite ∧
      ∀ (Y' : SquareRootPoint L) (f' : Qc ⟶ Y') (g' : Qw ⟶ Y'), f'.point = ν ≫ g'.point →
        ∃! χ : Y ⟶ Y', f ≫ χ = f' ∧ g ≫ χ = g' := by
  classical
  obtain ⟨m, e, ψ, hψ⟩ :=
    exists_invertible_coordinates (R := X.p.obj Qc.point) (M := Qc.root)
  obtain ⟨n, f, c, hc⟩ :=
    exists_invertible_coordinates (R := X.p.obj Qw.point) (M := Qw.root)
  have hψ' := sum_apply_smul_eq hψ
  have hc' := sum_apply_smul_eq hc
  let σ : X.p.obj Qc.point →+* X.p.obj Qw.point := (X.p.map ν).hom.toRingHom
  let sq : (Qw.root ⊗[X.p.obj Qw.point] Qw.root) ≃ₗ[X.p.obj Qw.point] L.module Qw.point :=
    LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective Qw.square_surjective)
  let Ψ : Fin n → Fin n → Module.Dual (X.p.obj Qw.point) (L.module Qw.point) := fun i p =>
    TensorProduct.lift ((c i).smulRight (c p)) ∘ₗ sq.symm.toLinearMap
  have hΨ : ∀ i p a b, Ψ i p (Qw.square a b) = c i a * c p b := fun i p a b => by
    have h : sq.symm (Qw.square a b) = a ⊗ₜ b := (LinearEquiv.symm_apply_eq _).2
      (lift.tmul a b).symm
    simp [Ψ, h]
  have hΨsum : ∀ z, ∑ i, ∑ p, Ψ i p z • Qw.square (f i) (f p) = z := fun z => by
    obtain ⟨t, rfl⟩ := Qw.square_surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      conv_rhs => rw [lift.tmul, ← hc' a, ← hc' b]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        lift.tmul, hΨ, smul_smul, Finset.smul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun p _ => ?_)
      rw [mul_comm]
    | add a b ha hb => simp [add_smul, Finset.sum_add_distrib, ha, hb]
  let K : Fin n → Fin m → Fin n → Fin m → X.p.obj Qw.point := fun i j p q =>
    Ψ i p (L.map ν (Qc.square (e j) (e q)))
  let A := MvPolynomial (Fin n × Fin m) (X.p.obj Qw.point)
  let x : Fin n → Fin m → A := fun i j => MvPolynomial.X (i, j)
  let T : Set A :=
    Set.range (fun q : Fin n × Fin m => x q.1 q.2 - ∑ p, C (c q.1 (f p)) * x p q.2) ∪
    Set.range (fun q : Fin n × Fin m => x q.1 q.2 - ∑ p, C (σ (ψ p (e q.2))) * x q.1 p) ∪
    Set.range (fun q : (Fin n × Fin m) × Fin n × Fin m =>
      x q.1.1 q.1.2 * x q.2.1 q.2.2 - C (K q.1.1 q.1.2 q.2.1 q.2.2))
  let B := A ⧸ Ideal.span T
  let β : Fin n → Fin m → B := fun i j => Ideal.Quotient.mk _ (x i j)
  have hT : ∀ p ∈ T, Ideal.Quotient.mk (Ideal.span T) p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp)
  have e₁ : ∀ i j, β i j = ∑ p, algebraMap (X.p.obj Qw.point) B (c i (f p)) * β p j :=
    fun i j => by
    have h := hT _ (Or.inl (Or.inl ⟨(i, j), rfl⟩))
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [map_mul] at h
    exact h
  have e₂ : ∀ i j, β i j = ∑ p, algebraMap (X.p.obj Qw.point) B (σ (ψ p (e j))) * β i p :=
    fun i j => by
    have h := hT _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
    rw [map_sub, sub_eq_zero, map_sum] at h
    simp only [map_mul] at h
    exact h
  have e₃ : ∀ i j p q, β i j * β p q = algebraMap (X.p.obj Qw.point) B (K i j p q) :=
    fun i j p q => by
    have h := hT _ (Or.inr ⟨((i, j), p, q), rfl⟩)
    rw [map_sub, sub_eq_zero, map_mul] at h
    exact h
  have : Module.Finite (X.p.obj Qw.point) B := by
    refine ⟨?_⟩
    have hgen : Algebra.adjoin (X.p.obj Qw.point)
        (Set.range fun q : Fin n × Fin m => β q.1 q.2) = ⊤ := by
      refine top_unique fun y _ => ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction p using MvPolynomial.induction_on with
      | C a => exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
      | mul_X p q hp =>
        rw [map_mul]
        exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨q, rfl⟩)
    rw [← Algebra.top_toSubmodule, ← hgen]
    refine fg_adjoin_of_finite (Set.finite_range _) ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine IsIntegral.of_pow (two_pos) ?_
    rw [pow_two, e₃]
    exact isIntegral_algebraMap
  obtain ⟨Y, g, ε, hε⟩ := ClassicalPrestack.exists_lift_iso (squareRootGerbe L) Qw
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj Qw.point) B) :
      X.p.obj Qw.point ⟶ CommAlgCat.of k B)
  change SquareRootPoint L at Y
  change SquareRootPoint.Hom Qw Y at g
  change CommAlgCat.of k B ≅ X.p.obj Y.point at ε
  change X.p.map g.point = _ at hε
  let τ : X.p.obj Qw.point →+* X.p.obj Y.point := (X.p.map g.point).hom.toRingHom
  let t : Fin n → Fin m → X.p.obj Y.point := fun i j => ε.hom.hom (β i j)
  have hτ : ∀ a, τ a = ε.hom.hom (algebraMap (X.p.obj Qw.point) B a) := fun a => by
    change (X.p.map g.point).hom a = _
    rw [hε]; rfl
  have t₁ : ∀ i j, ∑ p, τ (c i (f p)) * t p j = t i j := fun i j => by
    simp only [t, hτ]
    conv_rhs => rw [e₁, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_mul _ _ _).symm
  have t₂ : ∀ i j, ∑ p, τ (σ (ψ p (e j))) * t i p = t i j := fun i j => by
    simp only [t, hτ]
    conv_rhs => rw [e₂, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_mul _ _ _).symm
  have t₃ : ∀ i j p q, t i j * t p q = τ (K i j p q) := fun i j p q => by
    rw [hτ, ← e₃]
    exact (map_mul _ _ _).symm
  let ρ : Qc.root →+ Y.root :=
    { toFun := fun a => ∑ j, ∑ i, (τ (σ (ψ j a)) * t i j) • g.root (f i)
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, add_smul, Finset.sum_add_distrib] }
  have hρ : ∀ r a, ρ (r • a) = (X.p.map (ν ≫ g.point)).hom r • ρ a := fun r a => by
    rw [X.p.map_comp, show (X.p.map ν ≫ X.p.map g.point).hom r = τ (σ r) from rfl]
    simp [ρ, Finset.smul_sum, smul_smul, mul_assoc]
  have hsq : ∀ a b, L.map (ν ≫ g.point) (Qc.square a b) = Y.square (ρ a) (ρ b) := fun a b => by
    have h : ∀ j q, ∑ i, ∑ p, (t i j * t p q) • Y.square (g.root (f i)) (g.root (f p)) =
        L.map g.point (L.map ν (Qc.square (e j) (e q))) := fun j q => by
      conv_rhs => rw [← hΨsum (L.map ν (Qc.square (e j) (e q)))]
      simp only [map_sum, L.map_smul, t₃, ← g.map_square]
      rfl
    conv_lhs => rw [← hψ' a, ← hψ' b]
    simp only [ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_smul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, L.map_smul, L.map_comp, ← h, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]; enter [2, q]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [map_mul, map_mul]
    change τ (σ _) * τ (σ _) * _ = _
    ring
  obtain ⟨F, hFp, hFr⟩ := exists_squareRootPoint_hom (ν ≫ g.point) ρ hρ hsq
  have hFe : ∀ j, F.root (e j) = ∑ i, t i j • g.root (f i) := fun j => by
    rw [hFr]
    change ∑ p, ∑ i, (τ (σ (ψ p (e j))) * t i p) • g.root (f i) = _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, t₂]
  refine ⟨Y, F, g, hFp, ?_, fun Y' f' g' hfg => ?_⟩
  · rw [hε]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso ε.hom).2) (RingHom.finite_algebraMap.2 ‹_›)
  let τ' : X.p.obj Qw.point →+* X.p.obj Y'.point := (X.p.map g'.point).hom.toRingHom
  obtain ⟨Ξ, hΞ, -, hΞ'⟩ := exists_coordinates_extension (σ := τ') g'.root g'.root_smul
    g'.span_range_root hc
  let t' : Fin n → Fin m → X.p.obj Y'.point := fun i j => Ξ i (f'.root (e j))
  have hσ' : ∀ r, (X.p.map f'.point).hom r = τ' (σ r) := fun r => by
    rw [hfg, X.p.map_comp]; rfl
  have s₁ : ∀ i j, ∑ p, τ' (c i (f p)) * t' p j = t' i j := fun i j => by
    conv_rhs => rw [show t' i j = Ξ i (f'.root (e j)) from rfl, ← hΞ' (f'.root (e j)), map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, hΞ, mul_comm]
  have s₂ : ∀ i j, ∑ p, τ' (σ (ψ p (e j))) * t' i p = t' i j := fun i j => by
    conv_rhs => rw [show t' i j = Ξ i (f'.root (e j)) from rfl, ← hψ' (e j), map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [f'.root_smul, map_smul, smul_eq_mul, hσ']
  have s₃ : ∀ i j p q, t' i j * t' p q = τ' (K i j p q) := fun i j p q => by
    obtain ⟨Θ, hΘ⟩ := exists_dual_extension (σ := τ') (L.map g'.point) (L.map_smul g'.point)
      (L.span_range_map g'.point) (Ψ i p)
    have key : ∀ u u', Θ (Y'.square u u') = Ξ i u * Ξ p u' := fun u u' => by
      conv_lhs => rw [← hΞ' u, ← hΞ' u']
      conv_rhs => rw [← hΞ' u, ← hΞ' u']
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, ← g'.map_square, hΘ, hΨ, hΞ, map_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [show t' i j * t' p q = Θ (Y'.square (f'.root (e j)) (f'.root (e q))) from (key _ _).symm,
      ← f'.map_square, hfg, L.map_comp, hΘ]
  let _ : Algebra (X.p.obj Qw.point) (X.p.obj Y'.point) := τ'.toAlgebra
  have : IsScalarTower k (X.p.obj Qw.point) (X.p.obj Y'.point) :=
    .of_algebraMap_eq fun a => ((X.p.map g'.point).hom.commutes a).symm
  let val : Fin n × Fin m → X.p.obj Y'.point := fun q => t' q.1 q.2
  have hX : ∀ i j, eval₂Hom τ' val (x i j) = t' i j := fun i j => eval₂_X _ _ _
  have hC : ∀ a, eval₂Hom τ' val (C a) = τ' a := fun a => eval₂_C _ _ a
  have hker : Ideal.span T ≤ RingHom.ker (eval₂Hom τ' val) := by
    rw [Ideal.span_le]
    rintro p ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨⟨i, j⟩, p, q⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_mul, hX, hC, sub_eq_zero]
    exacts [(s₁ i j).symm, (s₂ i j).symm, s₃ i j p q]
  let π : B →ₐ[X.p.obj Qw.point] X.p.obj Y'.point :=
    { Ideal.Quotient.lift _ (eval₂Hom τ' val) fun p hp => hker hp with
      commutes' := fun a => eval₂_C _ _ a }
  let w : X.p.obj Y.point ⟶ X.p.obj Y'.point :=
    ε.inv ≫ CommAlgCat.ofHom (π.restrictScalars k)
  have hwε : ∀ y, w.hom (ε.hom.hom y) = π y := fun y =>
    congrArg π (congrArg (fun h : CommAlgCat.of k B ⟶ _ => h.hom y) ε.hom_inv_id)
  have hgw : X.p.map g.point ≫ w = X.p.map g'.point := by
    ext a
    change w.hom ((X.p.map g.point).hom a) = _
    rw [show (X.p.map g.point).hom a = _ from hτ a, hwε]
    exact π.commutes a
  have hwt : ∀ i j, w.hom (t i j) = t' i j := fun i j => (hwε _).trans (hX i j)
  obtain ⟨χ, ⟨hχp, hχg⟩, hχu⟩ := existsUnique_squareRootPoint_factor g g' w hgw
  have hgroot : ∀ a, χ.root (g.root a) = g'.root a := fun a =>
    DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root hχg) a
  refine ⟨χ, ⟨SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun a => ?_), hχg⟩, fun χ' ⟨hf, hg⟩ =>
    hχu χ' ⟨?_, hg⟩⟩
  · change F.point ≫ χ.point = _
    rw [hFp, Category.assoc, hfg]
    exact congrArg (ν ≫ ·) (congrArg SquareRootPoint.Hom.point hχg)
  · change χ.root (F.root a) = f'.root a
    rw [hFr]
    conv_rhs => rw [← hψ' a, map_sum]
    simp only [ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, f'.root_smul, ← hΞ' (f'.root (e j)), Finset.smul_sum, hσ']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [χ.root_smul, hgroot, hχp, map_mul, hwt, smul_smul]
    congr 2
    exact (hwε _ ▸ (congrArg w.hom (hτ _))).trans (π.commutes _)
  · have hg' : ∀ a, (X.p.map χ'.point).hom (τ a) = τ' a := fun a => by
      have h : X.p.map g'.point = X.p.map g.point ≫ X.p.map χ'.point :=
        (congrArg X.p.map (congrArg SquareRootPoint.Hom.point hg).symm).trans (X.p.map_comp _ _)
      change _ = (X.p.map g'.point).hom a
      rw [h]; rfl
    have ht : ∀ i j, (X.p.map χ'.point).hom (t i j) = t' i j := fun i j => by
      have hr : f'.root (e j) = χ'.root (F.root (e j)) :=
        (DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root hf) (e j)).symm
      conv_rhs => rw [show t' i j = Ξ i (f'.root (e j)) from rfl, hr, hFe, map_sum, map_sum]
      conv_lhs => rw [← t₁, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, hg', χ'.root_smul, map_smul, smul_eq_mul,
        show χ'.root (g.root (f p)) = g'.root (f p) from
          DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root hg) (f p), hΞ, mul_comm]
    refine (cancel_epi ε.hom).1 ?_
    ext y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Eq.trans ?_ (hwε _).symm
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact ((congrArg _ (hτ a)).symm.trans (hg' a)).trans (π.commutes a).symm
    | add p q hp hq =>
      exact (congrArg (ε.hom ≫ X.p.map χ'.point).hom (map_add _ p q)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hp hq).trans ((map_add π _ _).symm.trans
          (congrArg π (map_add _ p q).symm))))
    | mul_X p q hp =>
      exact (congrArg (ε.hom ≫ X.p.map χ'.point).hom (map_mul _ p _)).trans ((map_mul _ _ _).trans
        ((congrArg₂ (· * ·) hp ((ht q.1 q.2).trans (hX q.1 q.2).symm)).trans
          ((map_mul π _ _).symm.trans (congrArg π (map_mul _ p _).symm))))

/-- **A finite pushout**: two points of the gerbe out of one point of the prestack have a pushout,
finite over the second when the first is finite over the point below. -/
theorem exists_finite_pushout_squareRootPoint {v : X.obj} {Qc Q : SquareRootPoint L}
    (mc : v ⟶ Qc.point) (m : v ⟶ Q.point) (hfin : (X.p.map mc).hom.toRingHom.Finite) :
    ∃ (Y : SquareRootPoint L) (f : Qc ⟶ Y) (g : Q ⟶ Y), mc ≫ f.point = m ≫ g.point ∧
      (X.p.map g.point).hom.toRingHom.Finite ∧
      ∀ (Y' : SquareRootPoint L) (f' : Qc ⟶ Y') (g' : Q ⟶ Y'),
        mc ≫ f'.point = m ≫ g'.point → ∃! χ : Y ⟶ Y', f ≫ χ = f' ∧ g ≫ χ = g' := by
  let _ : Algebra (X.p.obj v) (X.p.obj Q.point) := (X.p.map m).hom.toRingHom.toAlgebra
  let _ : Algebra (X.p.obj v) (X.p.obj Qc.point) := (X.p.map mc).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj v) (X.p.obj Q.point) :=
    .of_algebraMap_eq fun a => ((X.p.map m).hom.commutes a).symm
  have : IsScalarTower k (X.p.obj v) (X.p.obj Qc.point) :=
    .of_algebraMap_eq fun a => ((X.p.map mc).hom.commutes a).symm
  have : Module.Finite (X.p.obj v) (X.p.obj Qc.point) := hfin
  let P := X.p.obj Q.point ⊗[X.p.obj v] X.p.obj Qc.point
  obtain ⟨Qw, μ, ε, hε⟩ := ClassicalPrestack.exists_lift_iso (squareRootGerbe L) Q
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := X.p.obj v) (S := k)
      (A := X.p.obj Q.point) (B := X.p.obj Qc.point)) : X.p.obj Q.point ⟶ CommAlgCat.of k P)
  change SquareRootPoint L at Qw
  change SquareRootPoint.Hom Q Qw at μ
  change CommAlgCat.of k P ≅ X.p.obj Qw.point at ε
  let incl : X.p.obj Q.point ⟶ CommAlgCat.of k P :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (R := X.p.obj v) (S := k)
      (A := X.p.obj Q.point) (B := X.p.obj Qc.point))
  replace hε : X.p.map μ.point = incl ≫ ε.hom := hε
  let incr : X.p.obj Qc.point ⟶ CommAlgCat.of k P :=
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight (R := X.p.obj v)
      (A := X.p.obj Q.point) (B := X.p.obj Qc.point)).restrictScalars k)
  obtain ⟨ν, ⟨hνp, hν⟩, -⟩ := ClassicalPrestack.existsUnique_factor X mc (m ≫ μ.point)
    (incr ≫ ε.hom) (by
      rw [X.p.map_comp, hε, ← Category.assoc, ← Category.assoc]
      congr 1
      ext a
      exact (Algebra.TensorProduct.includeRight (A := X.p.obj Q.point)).commutes a)
  obtain ⟨Y, f, g, hfg, hg, hY⟩ := exists_finite_comparison ν
  refine ⟨Y, f, μ ≫ g, ?_, ?_, fun Y' f' g' h => ?_⟩
  · rw [hfg, ← Category.assoc, hν, Category.assoc, SquareRootPoint.comp_point]
  · rw [SquareRootPoint.comp_point, X.p.map_comp, hε]
    exact hg.comp ((RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso ε.hom).2).comp
        (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite (X.p.obj Q.point) P)))
  let _ : Algebra (X.p.obj v) (X.p.obj Y'.point) :=
    (X.p.map (mc ≫ f'.point)).hom.toRingHom.toAlgebra
  let π : P →ₐ[X.p.obj v] X.p.obj Y'.point := Algebra.TensorProduct.lift
    { (X.p.map g'.point).hom.toRingHom with
      commutes' := fun a => by
        change (X.p.map g'.point).hom ((X.p.map m).hom a) = (X.p.map (mc ≫ f'.point)).hom a
        rw [h, X.p.map_comp]; rfl }
    { (X.p.map f'.point).hom.toRingHom with
      commutes' := fun a => by
        change (X.p.map f'.point).hom ((X.p.map mc).hom a) = (X.p.map (mc ≫ f'.point)).hom a
        rw [X.p.map_comp]; rfl }
    fun _ _ => Commute.all _ _
  have : IsScalarTower k (X.p.obj v) (X.p.obj Y'.point) :=
    .of_algebraMap_eq fun a => ((X.p.map (mc ≫ f'.point)).hom.commutes a).symm
  have hl : ∀ a, π (a ⊗ₜ[X.p.obj v] 1) = (X.p.map g'.point).hom a := fun a => by
    refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) a 1).trans ?_
    rw [map_one]
    exact mul_one _
  have hr : ∀ b, π (1 ⊗ₜ[X.p.obj v] b) = (X.p.map f'.point).hom b := fun b => by
    refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) 1 b).trans ?_
    rw [map_one]
    exact one_mul _
  obtain ⟨g₁, ⟨hg₁p, hg₁⟩, hg₁u⟩ := existsUnique_squareRootPoint_factor μ g'
    (ε.inv ≫ CommAlgCat.ofHom (π.restrictScalars k)) (by
      rw [hε, Category.assoc, Iso.hom_inv_id_assoc]
      ext a
      exact hl a)
  have hf₁ : f'.point = ν ≫ g₁.point := by
    refine (ClassicalPrestack.existsUnique_factor X mc (mc ≫ f'.point) (X.p.map f'.point)
      (X.p.map_comp _ _).symm).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
    · rw [X.p.map_comp, hνp, hg₁p, Category.assoc, Iso.hom_inv_id_assoc]
      ext a
      exact hr a
    · rw [← Category.assoc, hν, Category.assoc, h, ← hg₁]
      rfl
  obtain ⟨χ, ⟨hχf, hχg⟩, hχu⟩ := hY Y' f' g₁ hf₁
  refine ⟨χ, ⟨hχf, by rw [Category.assoc, hχg, hg₁]⟩, fun χ' ⟨hf, hg'⟩ => hχu χ' ⟨hf, ?_⟩⟩
  have hp : X.p.map (g ≫ χ').point = X.p.map g₁.point := by
    rw [hg₁p]
    refine (cancel_epi ε.hom).1 ?_
    rw [Iso.hom_inv_id_assoc]
    ext y
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero (ε.hom ≫ X.p.map (g ≫ χ').point).hom).trans (map_zero π).symm
    | add a b ha hb =>
      exact (map_add (ε.hom ≫ X.p.map (g ≫ χ').point).hom a b).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add π a b).symm)
    | tmul a b =>
      have ha : X.p.map μ.point ≫ X.p.map (g ≫ χ').point = X.p.map g'.point := by
        rw [← X.p.map_comp, ← SquareRootPoint.comp_point, ← Category.assoc, hg']
      have hb : X.p.map ν ≫ X.p.map (g ≫ χ').point = X.p.map f'.point := by
        rw [← X.p.map_comp, SquareRootPoint.comp_point, ← Category.assoc, ← hfg,
          ← SquareRootPoint.comp_point, hf]
      rw [hε] at ha
      rw [hνp] at hb
      have e : (a ⊗ₜ[X.p.obj v] b : P) = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by simp
      rw [e]
      refine (map_mul (ε.hom ≫ X.p.map (g ≫ χ').point).hom _ _).trans
        ((congrArg₂ (· * ·) ?_ ?_).trans (map_mul π _ _).symm)
      · refine (congrArg (fun φ : X.p.obj Q.point ⟶ _ => φ.hom a) ha).trans ?_
        exact (hl a).symm
      · refine (congrArg (fun φ : X.p.obj Qc.point ⟶ _ => φ.hom b) hb).trans ?_
        exact (hr b).symm
  exact hg₁u _ ⟨hp.trans hg₁p, by rw [← Category.assoc, hg']⟩

end LanglandsSpectral
