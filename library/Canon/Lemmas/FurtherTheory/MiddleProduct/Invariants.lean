/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MiddleProduct.Fibre
import Mathlib.RepresentationTheory.Invariants

/-!
# The middle cluster algebra of `X` as an invariant part

The torus `T_(N°)` acts on the middle cluster algebra of `A_prin`: the theta function of the point
`(m, n)` of `M° ⊕ N` has the weight `m - p*(n)`.  Gross, Hacking, Keel and Kontsevich define the
middle cluster algebra of `X` as the invariant part of this action.

## Main definitions

* `FurtherTheory.MiddleProduct.torusRep`: the action of the torus.

## Main statements

* `FurtherTheory.MiddleProduct.isMiddleProductX_iff_invariants`: the product of `mid(X)` is that of
  the invariant part of `mid(A_prin)`.
-/

noncomputable section

namespace FurtherTheory.MiddleProduct

open Cluster Cluster.ScatteringDiagram Matrix

variable {ι : Type*} [Fintype ι] {k : Type*} [Field k]

/-- The weight `m - p*(n)` of the point `(m, n)` of `M° ⊕ N`, for the matrix `P` of `p*`. -/
def weight (P : Matrix ι ι ℤ) (g : ι ⊕ ι → ℤ) : ι → ℤ :=
  g ∘ Sum.inl - P *ᵥ (g ∘ Sum.inr)

theorem weight_add (P : Matrix ι ι ℤ) (g g' : ι ⊕ ι → ℤ) :
    weight P (g + g') = weight P g + weight P g' := by
  rw [weight, weight, weight, Pi.add_comp, Pi.add_comp, mulVec_add, add_sub_add_comm]

/-- **The action of the torus `T_(N°)`** on the vector space with the basis `ϑ_g`, `g ∈ Θ`: a point
of the torus is a homomorphism from its group of characters `M°` to the units of `k`, and it
multiplies `ϑ_g` by its value at the weight of `g`. -/
def torusRep (P : Matrix ι ι ℤ) (Θ : Set (ι ⊕ ι → ℤ)) :
    Representation k (Multiplicative (ι → ℤ) →* kˣ) (Θ →₀ k) where
  toFun t := Finsupp.lsum k fun g => (t (.ofAdd (weight P g)) : k) • Finsupp.lsingle g
  map_one' := Finsupp.lhom_ext' fun g => LinearMap.ext_ring (by simp)
  map_mul' a b := Finsupp.lhom_ext' fun g => LinearMap.ext_ring (by simp [mul_comm])

theorem torusRep_apply (P : Matrix ι ι ℤ) (Θ : Set (ι ⊕ ι → ℤ))
    (t : Multiplicative (ι → ℤ) →* kˣ) (u : Θ →₀ k) (g : Θ) :
    torusRep P Θ t u g = t (.ofAdd (weight P g)) * u g := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single a c =>
    classical
    simp only [torusRep, MonoidHom.coe_mk, OneHom.coe_mk, Finsupp.lsum_single, LinearMap.smul_apply,
      Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
    split_ifs with e
    · rw [e]
    · rw [mul_zero]

/-- The invariant vectors are the combinations of the theta functions of weight zero. -/
theorem mem_invariants_torusRep [CharZero k] (P : Matrix ι ι ℤ) (Θ : Set (ι ⊕ ι → ℤ))
    (u : Θ →₀ k) : u ∈ (torusRep P Θ).invariants ↔ ∀ g, u g ≠ 0 → weight P g = 0 := by
  rw [Representation.mem_invariants]
  refine ⟨fun hu g hg => funext fun i => ?_, fun hu t => Finsupp.ext fun g => ?_⟩
  · have h2 : (2 : k) ≠ 0 := two_ne_zero
    have e := DFunLike.congr_fun (hu ((zpowersHom kˣ (Units.mk0 2 h2)).comp
      (Pi.evalAddMonoidHom (fun _ => ℤ) i).toMultiplicative)) g
    rw [torusRep_apply, mul_eq_right₀ hg] at e
    have e' : ((2 : ℚ) ^ weight P g i : ℚ) = 1 := by
      refine Rat.cast_injective (α := k) ?_
      simpa using e
    rwa [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at e'
  · rw [torusRep_apply]
    by_cases hg : u g = 0
    · rw [hg, mul_zero]
    · rw [hu g hg, ofAdd_zero, map_one, Units.val_one, one_mul]

section Product

variable [DecidableEq ι] [CharZero k] {ex : Finset ι} {d : ι → ℕ+} {s : CoordinateSeed ι}
  {hd : ∀ i, s.d i = (d i : ℕ)} {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen} {P : Matrix ι ι ℤ}
  {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix
    (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
  {h : 𝔇.IsClusterDiagram (Sum.elim d d)}

variable (s hd P hP h) in
/-- The set `Θ` of `X`. -/
abbrev xSet : Set (ι → ℤ) :=
  {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h}

variable (s hd P hP h) in
/-- The point `(-p*(n), -n)` of weight zero of a point `n` of `X`. -/
def weightZeroPoint (n : xSet s hd P hP h) : prinSet h :=
  ⟨Sum.elim (-(P *ᵥ n)) (-n), n.2⟩

theorem weightZeroPoint_injective : Function.Injective (weightZeroPoint s hd P hP h) :=
  fun _ _ e => Subtype.ext (neg_injective (Sum.elim_eq_iff.1 (congrArg Subtype.val e)).2)

variable (s hd hP) in
/-- The points of weight zero in `Θ` are those of `X`. -/
theorem mem_range_weightZeroPoint (g : prinSet h) :
    g ∈ Set.range (weightZeroPoint s hd P hP h) ↔ weight P g = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    simp [weight, weightZeroPoint, mulVec_neg]
  · intro hg
    have e : Sum.elim (-(P *ᵥ -(g.1 ∘ Sum.inr))) (- -(g.1 ∘ Sum.inr)) = g.1 := by
      rw [mulVec_neg, neg_neg, neg_neg, ← sub_eq_zero.1 hg, Sum.elim_comp_inl_inr]
    exact ⟨⟨-(g.1 ∘ Sum.inr), by
      change _ ∈ prinSet h
      rw [e]
      exact g.2⟩, Subtype.ext e⟩

variable (s hd P hP h) in
/-- The inclusion of the vector space with the basis `ϑ_n`, `n ∈ Θ(X)`, into that of `A_prin`. -/
def inclusion : (xSet s hd P hP h →₀ k) →ₗ[k] (prinSet h →₀ k) :=
  Finsupp.lmapDomain k k (weightZeroPoint s hd P hP h)

theorem inclusion_single (n : xSet s hd P hP h) (c : k) :
    inclusion s hd P hP h (.single n c) = .single (weightZeroPoint s hd P hP h n) c :=
  Finsupp.mapDomain_single

theorem inclusion_apply (u : xSet s hd P hP h →₀ k) (n : xSet s hd P hP h) :
    inclusion s hd P hP h u (weightZeroPoint s hd P hP h n) = u n :=
  Finsupp.mapDomain_apply weightZeroPoint_injective u n

variable (s hd P hP h) in
theorem range_inclusion :
    LinearMap.range (inclusion (k := k) s hd P hP h) = (torusRep P (prinSet h)).invariants := by
  ext u
  rw [mem_invariants_torusRep]
  constructor
  · rintro ⟨v, rfl⟩ g hg
    refine (mem_range_weightZeroPoint s hd hP g).1 (by_contra fun e => hg ?_)
    exact Finsupp.mapDomain_of_notMem_range v g e
  · exact fun hu => ⟨Finsupp.comapDomain _ u weightZeroPoint_injective.injOn,
      Finsupp.mapDomain_comapDomain _ weightZeroPoint_injective u fun g hg =>
        (mem_range_weightZeroPoint s hd hP g).2 (hu g (Finsupp.mem_support_iff.1 hg))⟩

variable {m : (prinSet h →₀ k) →ₗ[k] (prinSet h →₀ k) →ₗ[k] (prinSet h →₀ k)}

/-- The weight is additive under the product of `mid(A_prin)`. -/
theorem weight_eq_add (hm : 𝔇.IsMiddleProductPrin h m) {a b g : prinSet h}
    (hg : m (.single a 1) (.single b 1) g ≠ 0) : weight P g = weight P a + weight P b := by
  rcases (hasStructureConstant_iff h (wallExponent_principal_injective _ d)
    (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)).1
      (hm.2.2 a b g) with ⟨ν, hν, -⟩ | ⟨-, hc⟩
  · rw [wallExponent_principalCoefficientMatrix (Matrix.of fun i (j : ex) =>
      dualBasisPoint d (fun a => P a j) i) d P fun _ _ => rfl] at hν
    have e := dualBasisHom_injective (Sum.elim d d) (hν.trans ((congrArg (· + _)
      (map_add (dualBasisHom (Sum.elim d d)) _ _).symm).trans
        (map_add (dualBasisHom (Sum.elim d d)) _ _).symm))
    rw [e, weight_add, weight_add, add_eq_left]
    exact sub_self _
  · exact (hg hc).elim

/-- The torus acts by automorphisms of the product of `mid(A_prin)`. -/
theorem torusRep_mul (hm : 𝔇.IsMiddleProductPrin h m) (t : Multiplicative (ι → ℤ) →* kˣ)
    (u v : prinSet h →₀ k) : torusRep P (prinSet h) t (m u v) =
      m (torusRep P (prinSet h) t u) (torusRep P (prinSet h) t v) := by
  refine LinearMap.congr_fun₂ (f := m.compr₂ (torusRep P (prinSet h) t))
    (g := m.compl₁₂ (torusRep P (prinSet h) t) (torusRep P (prinSet h) t))
    (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.lhom_ext' fun b =>
      LinearMap.ext_ring (Finsupp.ext fun g => ?_))) u v
  have hs (a : prinSet h) : torusRep P (prinSet h) t (.single a 1) =
      (t (.ofAdd (weight P a)) : k) • Finsupp.single a (1 : k) := by simp [torusRep]
  change torusRep P (prinSet h) t (m (.single a 1) (.single b 1)) g =
    m (torusRep P (prinSet h) t (.single a 1)) (torusRep P (prinSet h) t (.single b 1)) g
  rw [torusRep_apply, hs, hs, map_smul, map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  by_cases hg : m (.single a 1) (.single b 1) g = 0
  · rw [hg, mul_zero, mul_zero]
  · rw [weight_eq_add hm hg, ofAdd_add, map_mul, Units.val_mul, mul_comm (t _ : k)]

/-- The product of the middle cluster algebra of `X` is the one that the inclusion into that of
`A_prin` respects. -/
theorem isMiddleProductX_iff_inclusion (hm : 𝔇.IsMiddleProductPrin h m)
    (mul : (xSet s hd P hP h →₀ k) →ₗ[k] (xSet s hd P hP h →₀ k) →ₗ[k] (xSet s hd P hP h →₀ k)) :
    IsMiddleProductX s hd hex P hP 𝔇 h mul ↔ ∀ u v, inclusion s hd P hP h (mul u v) =
      m (inclusion s hd P hP h u) (inclusion s hd P hP h v) := by
  constructor
  · intro hM
    refine LinearMap.congr_fun₂ (f := mul.compr₂ (inclusion s hd P hP h))
      (g := m.compl₁₂ (inclusion s hd P hP h) (inclusion s hd P hP h))
      (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.lhom_ext' fun b =>
        LinearMap.ext_ring (Finsupp.ext fun g => ?_)))
    change inclusion s hd P hP h (mul (.single a 1) (.single b 1)) g =
      m (inclusion s hd P hP h (.single a 1)) (inclusion s hd P hP h (.single b 1)) g
    rw [inclusion_single, inclusion_single]
    by_cases h0 : weight P g = 0
    · obtain ⟨n, rfl⟩ := (mem_range_weightZeroPoint s hd hP g).2 h0
      rw [inclusion_apply]
      exact (hM.2.2 a b n).unique
        (hm.2.2 (weightZeroPoint s hd P hP h a) (weightZeroPoint s hd P hP h b)
          (weightZeroPoint s hd P hP h n))
    · refine (Finsupp.mapDomain_of_notMem_range _ g fun e =>
        h0 ((mem_range_weightZeroPoint s hd hP g).1 e)).trans (not_not.1 fun hg => h0 ?_)
      rw [weight_eq_add hm (Ne.symm hg), (mem_range_weightZeroPoint s hd hP _).1 ⟨a, rfl⟩,
        (mem_range_weightZeroPoint s hd hP _).1 ⟨b, rfl⟩, zero_add]
  · intro e
    have key (a b n : xSet s hd P hP h) :
        mul (.single a 1) (.single b 1) n = m (.single (weightZeroPoint s hd P hP h a) 1)
          (.single (weightZeroPoint s hd P hP h b) 1) (weightZeroPoint s hd P hP h n) := by
      rw [← inclusion_apply, e, inclusion_single, inclusion_single]
    exact ⟨subset_rfl, fun a b n hn => hm.2.1 (weightZeroPoint s hd P hP h a)
      (weightZeroPoint s hd P hP h b) _ hn, fun a b n => (key a b n).symm ▸
        hm.2.2 (weightZeroPoint s hd P hP h a) (weightZeroPoint s hd P hP h b)
          (weightZeroPoint s hd P hP h n)⟩

/-- **The middle cluster algebra of `X`** is the part of that of `A_prin` which is invariant under
the torus `T_(N°)`: `mul` is its product exactly when it is that of the invariant part, in the
basis of the theta functions of weight zero. -/
theorem isMiddleProductX_iff_invariants (hm : 𝔇.IsMiddleProductPrin h m)
    (mul : (xSet s hd P hP h →₀ k) →ₗ[k] (xSet s hd P hP h →₀ k) →ₗ[k] (xSet s hd P hP h →₀ k)) :
    IsMiddleProductX s hd hex P hP 𝔇 h mul ↔
      ∃ e : (xSet s hd P hP h →₀ k) ≃ₗ[k] (torusRep P (prinSet h)).invariants,
        (∀ n, (e (.single n 1)).1 = .single (weightZeroPoint s hd P hP h n) 1) ∧
          ∀ u v, (e (mul u v)).1 = m (e u).1 (e v).1 := by
  rw [isMiddleProductX_iff_inclusion hm]
  constructor
  · intro hM
    obtain ⟨e, he⟩ : ∃ e : (xSet s hd P hP h →₀ k) ≃ₗ[k] (torusRep P (prinSet h)).invariants,
        ∀ u, (e u).1 = inclusion s hd P hP h u :=
      ⟨(LinearEquiv.ofInjective (inclusion s hd P hP h) (Finsupp.mapDomain_injective
        weightZeroPoint_injective)).trans (LinearEquiv.ofEq _ _ (range_inclusion s hd P hP h)),
          fun _ => rfl⟩
    exact ⟨e, fun n => by rw [he, inclusion_single], fun u v => by rw [he, he, he, hM]⟩
  · rintro ⟨e, he, hM⟩ u v
    have e1 (u : xSet s hd P hP h →₀ k) : (e u).1 = inclusion s hd P hP h u := by
      induction u using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, Submodule.coe_zero]
      | add u v hu hv => rw [map_add, map_add, Submodule.coe_add, hu, hv]
      | single n c =>
        rw [← Finsupp.smul_single_one, map_smul, map_smul, Submodule.coe_smul, he, inclusion_single]
    rw [← e1, ← e1, ← e1, hM]

end Product

end FurtherTheory.MiddleProduct

end
