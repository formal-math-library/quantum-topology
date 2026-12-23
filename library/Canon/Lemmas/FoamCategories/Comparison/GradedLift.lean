/-
Homogeneous lifts of maps of the modules of webs.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows

/-!
# Homogeneous lifts

A map of the modules of two marked webs over the ring of their boundary that sends classes of
homogeneous polynomials to classes of homogeneous polynomials, with the degree moved by `d` once
the shifts are counted, lifts to a morphism of factorizations of degree `d` that does not lower
sizes.  So the map it gives on homology has degree `d`.

* `FoamCat.MarkedWeb.exists_isLift_isMorphism`: the lift.
-/

noncomputable section

namespace FoamCat.MarkedWeb

open MvPolynomial

variable {B : Type} {col : B → ℕ} {k : Type}

/-- The exponents of a monomial are those of its boundary part and of its inner part. -/
theorem mapDomain_boundary_add_inner (W : MarkedWeb B col) (ν : W.Var →₀ ℕ)
    {b : W.BoundaryVar → W.Var} {i : W.InnerVar → W.Var} (hb : b = fun v => ⟨Sum.inl v.1, v.2⟩)
    (hi : i = fun v => ⟨Sum.inr v.1, v.2⟩) (hb' : Function.Injective b)
    (hi' : Function.Injective i) :
    (ν.comapDomain b hb'.injOn).mapDomain b + (ν.comapDomain i hi'.injOn).mapDomain i = ν := by
  ext ⟨s | s, j⟩
  · have hn : (⟨Sum.inl s, j⟩ : W.Var) ∉ Set.range i := by
      rintro ⟨v, hv⟩
      rw [hi] at hv
      exact Sum.inr_ne_inl (congrArg Sigma.fst hv)
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hn, add_zero,
      show (⟨Sum.inl s, j⟩ : W.Var) = b ⟨s, j⟩ by rw [hb], Finsupp.mapDomain_apply hb',
      Finsupp.comapDomain_apply]
  · have hn : (⟨Sum.inr s, j⟩ : W.Var) ∉ Set.range b := by
      rintro ⟨v, hv⟩
      rw [hb] at hv
      exact Sum.inl_ne_inr (congrArg Sigma.fst hv)
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hn, zero_add,
      show (⟨Sum.inr s, j⟩ : W.Var) = i ⟨s, j⟩ by rw [hi], Finsupp.mapDomain_apply hi',
      Finsupp.comapDomain_apply]

variable [Field k] {W W' : MarkedWeb B col}

/-- A map of the modules that keeps homogeneity is that of a homogeneous map of the rings. -/
theorem exists_homogeneous_polyMap {N : ℕ} {w : MvPolynomial W.BoundaryVar k}
    {hexact : Koszul.IsExact (W.rowRight k)}
    {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
    {hexact' : Koszul.IsExact (W'.rowRight k)}
    {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}
    (φ : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot) (d : ℤ)
    (hφ : ∀ (P : MvPolynomial W.Var k) (j : ℤ),
      IsWeightedHomogeneous varDegree P (j - W.shift) →
        ∃ Q : MvPolynomial W'.Var k, IsWeightedHomogeneous varDegree Q (j + d - W'.shift) ∧
          φ (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from P)) =
            Submodule.Quotient.mk (show (W'.stabilisation N w hexact' hW').P from Q)) :
    ∃ f₀ : MvPolynomial W.Var k →ₗ[k] MvPolynomial W'.Var k,
      (∀ q p, f₀ (W.boundaryInclusion k q * p) = W'.boundaryInclusion k q * f₀ p) ∧
      (∀ p e, IsWeightedHomogeneous varDegree p e →
        IsWeightedHomogeneous varDegree (f₀ p) (e + d + W.shift - W'.shift)) ∧
      ∀ p, φ (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from p)) =
        Submodule.Quotient.mk (show (W'.stabilisation N w hexact' hW').P from f₀ p) := by
  let b : W.BoundaryVar → W.Var := fun v => ⟨Sum.inl v.1, v.2⟩
  let i : W.InnerVar → W.Var := fun v => ⟨Sum.inr v.1, v.2⟩
  have hb : Function.Injective b := fun u v e => by
    obtain ⟨s, a⟩ := u
    obtain ⟨t, c⟩ := v
    cases e
    rfl
  have hi : Function.Injective i := fun u v e => by
    obtain ⟨s, a⟩ := u
    obtain ⟨t, c⟩ := v
    cases e
    rfl
  have hex : ∀ μ : W.InnerVar →₀ ℕ, ∃ Q : MvPolynomial W'.Var k,
      IsWeightedHomogeneous varDegree Q
        (Finsupp.weight varDegree (μ.mapDomain i) + d + W.shift - W'.shift) ∧
      φ (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from
        monomial (μ.mapDomain i) (1 : k))) =
        Submodule.Quotient.mk (show (W'.stabilisation N w hexact' hW').P from Q) := fun μ => by
    obtain ⟨Q, hQ, e⟩ := hφ (monomial (μ.mapDomain i) 1)
      (Finsupp.weight varDegree (μ.mapDomain i) + W.shift)
      (isWeightedHomogeneous_monomial _ _ _ (by ring))
    exact ⟨Q, by convert hQ using 1; ring, e⟩
  choose Q hQdeg hQ using hex
  let f₀ : MvPolynomial W.Var k →ₗ[k] MvPolynomial W'.Var k :=
    (basisMonomials W.Var k).constr k fun ν =>
      W'.boundaryInclusion k (monomial (ν.comapDomain b hb.injOn) 1) *
        Q (ν.comapDomain i hi.injOn)
  have hf₀ : ∀ ν c, f₀ (monomial ν c) =
      W'.boundaryInclusion k (monomial (ν.comapDomain b hb.injOn) c) *
        Q (ν.comapDomain i hi.injOn) := fun ν c => by
    rw [show monomial ν c = c • basisMonomials W.Var k ν by
        rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one], map_smul,
      Module.Basis.constr_basis, ← smul_mul_assoc, ← map_smul, smul_monomial, smul_eq_mul,
      mul_one]
  have hsplit : ∀ (ν : W.Var →₀ ℕ) (c : k), monomial ν c =
      W.boundaryInclusion k (monomial (ν.comapDomain b hb.injOn) c) *
        monomial ((ν.comapDomain i hi.injOn).mapDomain i) 1 := fun ν c => by
    rw [boundaryInclusion, rename_monomial, monomial_mul, mul_one,
      mapDomain_boundary_add_inner W ν rfl rfl hb hi]
  refine ⟨f₀, fun q p => ?_, fun p e hp => ?_, fun p => ?_⟩
  · induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => simp only [map_add, add_mul, hq, hq']
    | monomial μ a =>
      induction p using MvPolynomial.induction_on' with
      | add p p' hp hp' => simp only [mul_add, map_add, hp, hp']
      | monomial ν c =>
        rw [show W.boundaryInclusion k (monomial μ a) * monomial ν c =
            monomial (μ.mapDomain b + ν) (a * c) by
          rw [boundaryInclusion, rename_monomial, monomial_mul], hf₀, hf₀, ← mul_assoc,
          ← map_mul, monomial_mul]
        have h₁ : (μ.mapDomain b + ν).comapDomain b hb.injOn = μ + ν.comapDomain b hb.injOn := by
          ext v
          simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply hb]
        have h₂ : (μ.mapDomain b + ν).comapDomain i hi.injOn = ν.comapDomain i hi.injOn := by
          ext v
          have hn : i v ∉ Set.range b := by
            rintro ⟨u, hu⟩
            exact Sum.inl_ne_inr (congrArg Sigma.fst hu)
          simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ hn]
        rw [h₁, h₂]
  · rw [p.as_sum, map_sum]
    refine (weightedHomogeneousSubmodule k varDegree _).sum_mem fun ν hν => ?_
    rw [hf₀]
    have e₁ : e = Finsupp.weight varDegree ((ν.comapDomain b hb.injOn).mapDomain b) +
        Finsupp.weight varDegree ((ν.comapDomain i hi.injOn).mapDomain i) := by
      rw [← map_add, mapDomain_boundary_add_inner W ν rfl rfl hb hi, hp (mem_support_iff.1 hν)]
    rw [e₁, show ∀ u v : ℤ, u + v + d + W.shift - W'.shift = u + (v + d + W.shift - W'.shift) from
      fun u v => by ring]
    refine IsWeightedHomogeneous.mul ?_ (hQdeg _)
    rw [boundaryInclusion, rename_monomial]
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
      (fun _ _ _ => by simp [add_mul]), Finsupp.sum_mapDomain_index (by simp)
      (fun _ _ _ => by simp [add_mul])]
    rfl
  · induction p using MvPolynomial.induction_on' with
    | add p p' hp hp' =>
      exact (map_add φ _ _).trans
        ((congrArg₂ (· + ·) hp hp').trans (congrArg Submodule.Quotient.mk (map_add f₀ p p').symm))
    | monomial ν c =>
      rw [hf₀, hsplit ν c]
      exact (map_smul φ (monomial (ν.comapDomain b hb.injOn) c) _).trans
        (congrArg (monomial (ν.comapDomain b hb.injOn) c • ·) (hQ _))

/-- **Homogeneous lifts.** -/
theorem exists_isLift_isMorphism {N : ℕ} {w : MvPolynomial W.BoundaryVar k}
    {hexact : Koszul.IsExact (W.rowRight k)}
    {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
    {hexact' : Koszul.IsExact (W'.rowRight k)}
    {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}
    (φ : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Quot) (d : ℤ)
    (hφ : ∀ (P : MvPolynomial W.Var k) (j : ℤ),
      IsWeightedHomogeneous varDegree P (j - W.shift) →
        ∃ Q : MvPolynomial W'.Var k, IsWeightedHomogeneous varDegree Q (j + d - W'.shift) ∧
          φ (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from P)) =
            Submodule.Quotient.mk (show (W'.stabilisation N w hexact' hW').P from Q)) :
    ∃ (f : W.Space k →ₗ[k] W'.Space k) (F : (W.stabilisation N w hexact hW).Space
      →ₗ[MvPolynomial W.BoundaryVar k] (W'.stabilisation N w hexact' hW').Space),
      IsMorphism N f d ∧ Koszul.Stabilisation.IsLift φ F ∧ ∀ x, F x = f x := by
  obtain ⟨f₀, hlin, hdeg, hmk⟩ := exists_homogeneous_polyMap φ d hφ
  obtain ⟨f, hf, hat, h0⟩ := exists_isMorphism_of_map hexact' hW hW' d f₀ hlin hdeg fun p hp =>
    (Submodule.Quotient.mk_eq_zero _).1 ((hmk p).symm.trans
      ((congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 hp)).trans (map_zero φ)))
  let F : (W.stabilisation N w hexact hW).Space →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N w hexact' hW').Space :=
    { toFun := fun x => (show (W'.stabilisation N w hexact' hW').Space from f x)
      map_add' := fun x y => f.map_add x y
      map_smul' := fun q x => by
        refine (congrArg f ?_).trans ((hf.1 q x).trans ?_)
        · exact Finsupp.ext fun S => rfl
        · exact Finsupp.ext fun S => rfl }
  refine ⟨f, F, hf, ⟨fun x => LinearMap.congr_fun hf.2.2 x, hat,
    fun x => ?_⟩, fun _ => rfl⟩
  refine Eq.trans ?_ (hmk ((show W.Space k from x) ∅)).symm
  exact congrArg (fun p : (W'.stabilisation N w hexact' hW').P =>
    (Submodule.Quotient.mk p : (W'.stabilisation N w hexact' hW').Quot)) (h0 x)

end FoamCat.MarkedWeb

end
