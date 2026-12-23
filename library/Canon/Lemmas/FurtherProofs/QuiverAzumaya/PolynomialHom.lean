import Canon.Lemmas.FurtherProofs.QuiverAzumaya.HighestPolynomial
import Canon.Lemmas.RootDatum.HighestWeight.Classification
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Representations of `∏ GL_(d v)` as quotients of polynomials

A locally finite representation of the product of the groups `GL_(d v)` is spanned by the images of
equivariant maps from the polynomials in a generic matrix, twisted by powers of the determinants:
each singular vector is the image of a product of leading minors.

## Main definitions and results

* `FurtherProofs.QuiverAzumaya.PolynomialHom`: these maps.
* `FurtherProofs.QuiverAzumaya.mem_span_polynomialHom`: their images span.
-/

noncomputable section

open MvPolynomial FurtherNotions.QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open RootPairing.Base (WeightRep)

namespace FurtherProofs.QuiverAzumaya

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- An equivariant map from the polynomials of degree `n` in a generic matrix, twisted by
`∏ det ^ (-N v)`. -/
structure PolynomialHom {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : WeightRep ℂ (base (vertexDatum d)) M) where
  /-- The powers of the determinants. -/
  N : V → ℕ
  /-- The degree. -/
  n : ℕ
  /-- The map. -/
  ν : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ →ₗ[ℂ] M
  map_e : ∀ p ψ, ν (rowDerivation (highSlot d p) (lowSlot d p) ψ) =
    ρ.e (simpleEquiv (vertexDatum d) p) (ν ψ)
  map_f : ∀ p ψ, ν (rowDerivation (lowSlot d p) (highSlot d p) ψ) =
    ρ.f (simpleEquiv (vertexDatum d) p) (ν ψ)
  mem_wt : ∀ (κ : (Σ v, Fin (d v)) → ℤ) ψ,
    IsWeightedHomogeneous (fun x : (Σ v, Fin (d v)) × (Σ v, Fin (d v)) => Pi.single x.1 (1 : ℤ))
      ψ κ → ν ψ ∈ ρ.wt fun s => κ s - N s.1
  eq_zero : ∀ ψ k, k ≠ n → ψ.IsHomogeneous k → ν ψ = 0

/-- The homogeneous part of a weight vector. -/
theorem homogeneousComponent_of_weight (n : ℕ)
    {ψ : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ} {κ : (Σ v, Fin (d v)) → ℤ}
    (h : IsWeightedHomogeneous rowWeight ψ κ) :
    homogeneousComponent n ψ = if ∑ s, κ s = n then ψ else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : coeff m ψ = 0
  · split_ifs <;> simp [hm]
  · have hd : ∑ s, κ s = m.degree := by
      simp only [eq_sum_of_weight (h hm), ← Fintype.sum_prod_type', Finsupp.degree_eq_sum]
      push_cast
      rfl
    rw [hd]
    simp only [Nat.cast_inj]
    split_ifs <;> rfl

/-- The simple roots have total zero. -/
theorem sum_root (i : (base (vertexDatum d)).support) :
    ∑ s, (rootDatum (vertexDatum d)).root i s = 0 := by
  obtain ⟨p, rfl⟩ := (simpleEquiv (vertexDatum d)).surjective i
  rw [root_simpleEquiv]
  change ∑ s, vertexRoot d p s = 0
  simp [vertexRoot, Pi.single_apply]

/-- The homogeneous part is a map of representations. -/
theorem isHom_homogeneousComponent (N : V → ℕ) (n : ℕ) :
    (polynomialRep d N).IsHom (polynomialRep d N) (homogeneousComponent n) := by
  let ρ := polynomialRep d N
  have hwt {μ y} (hy : y ∈ ρ.wt μ) :
      homogeneousComponent n y = if ∑ s, (μ s + (N s.1 : ℤ)) = n then y else 0 :=
    homogeneousComponent_of_weight n hy
  have key (φ : Module.End ℂ _) (α : (Σ v, Fin (d v)) → ℤ) (hα : ∑ s, α s = 0)
      (hφ : ∀ μ, ∀ y ∈ ρ.wt μ, φ y ∈ ρ.wt (μ + α)) (x) :
      homogeneousComponent n (φ x) = φ (homogeneousComponent n x) := by
    refine LinearMap.congr_fun (f := homogeneousComponent n ∘ₗ φ)
      (g := φ ∘ₗ homogeneousComponent n) (ρ.hom_ext fun μ y hy => ?_) x
    have h : ∑ s, ((μ + α) s + (N s.1 : ℤ)) = ∑ s, (μ s + (N s.1 : ℤ)) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hα, add_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hwt (hφ μ y hy), hwt hy, h]
    split_ifs <;> simp
  refine ⟨fun μ x hx => ?_, fun i x => key (ρ.e i) _ (sum_root i) (ρ.e_mem i) x,
    fun i x => key (ρ.f i) (-(rootDatum (vertexDatum d)).root i) (by simp [sum_root])
      (fun μ y hy => ?_) x⟩
  · rw [hwt hx]
    split_ifs
    exacts [hx, Submodule.zero_mem _]
  · rw [← sub_eq_add_neg]
    exact ρ.f_mem i μ y hy

/-- Each singular vector is the image of a polynomial under a map of representations. -/
theorem exists_isHom_apply_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : WeightRep ℂ (base (vertexDatum d)) W} {μ : (Σ v, Fin (d v)) → ℤ} {l : W}
    (hl : σ.IsSingular μ l) (hl0 : l ≠ 0) :
    ∃ (N : V → ℕ) (n : ℕ)
      (g : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ →ₗ[ℂ] W) (ψ : _),
      (n : ℤ) = ∑ s, (μ s + (N s.1 : ℤ)) ∧ (polynomialRep d N).IsHom σ g ∧ g ψ = l ∧
        ∀ φ, g (homogeneousComponent n φ) = g φ := by
  have : Finite (vertexDatum d).cartan.roots := (vertexDatum d).isFiniteType.finite_roots
  have := Fintype.ofFinite (vertexDatum d).cartan.roots
  -- a product of leading minors of the same weight, after a twist
  let N : ℕ := ∑ s, (μ s).natAbs
  have hN (s) : 0 ≤ μ s + N := by
    have := Finset.single_le_sum (f := fun s => (μ s).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
    omega
  let a (v : V) (i : ℕ) : ℕ := if h : i < d v then (μ ⟨v, i, h⟩ + N).toNat else 0
  have ha (s : Σ v, Fin (d v)) : (a s.1 s.2 : ℤ) = μ s + N := by
    simp only [a, dif_pos s.2.2]
    exact Int.toNat_of_nonneg (hN s)
  obtain ⟨ψ, hψ0, hψe, hψ⟩ := exists_highestPolynomial (d := d) a
    (fun v => antitone_nat_of_succ_le fun i => by
      by_cases h : i + 1 < d v
      · have h1 := hl.coroot'_nonneg hl0 (simpleEquiv (vertexDatum d) ⟨v, i, by omega⟩).2
        rw [coroot'_simpleEquiv] at h1
        have h2 : μ ⟨v, i + 1, h⟩ ≤ μ ⟨v, i, i.lt_succ_self.trans h⟩ := sub_nonneg.1 h1
        simp only [a, dif_pos h, dif_pos (i.lt_succ_self.trans h)]
        exact Int.toNat_le_toNat (by omega)
      · simp only [a, dif_neg h, Nat.zero_le])
    (fun v => dif_neg (lt_irrefl _))
  simp only [ha] at hψ
  let n : ℕ := (∑ s, (μ s + N)).toNat
  have hn : (n : ℤ) = ∑ s, (μ s + N) := Int.toNat_of_nonneg (Finset.sum_nonneg fun s _ => hN s)
  -- it generates an irreducible representation in the polynomials of its degree
  let R := polynomialRep d fun _ => N
  let c : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ →ₗ[ℂ] _ := homogeneousComponent n
  have hc : R.IsHom R c := isHom_homogeneousComponent _ n
  have hcψ : c ψ = ψ := (homogeneousComponent_of_weight n hψ).trans (if_pos hn.symm)
  have : FiniteDimensional ℂ (LinearMap.range c) := by
    have := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (R := ℂ)
      (σ := (Σ v, Fin (d v)) × (Σ v, Fin (d v))) n)
    refine Submodule.finiteDimensional_of_le (S₂ := homogeneousSubmodule _ ℂ n) ?_
    rintro _ ⟨φ, rfl⟩
    exact homogeneousComponent_mem n φ
  let ψ' : LinearMap.range c := ⟨ψ, ψ, hcψ⟩
  have hs : (WeightRep.restrict hc.isStable_range).IsSingular μ ψ' := by
    refine ⟨hψ, fun i => Subtype.ext ?_⟩
    obtain ⟨p, rfl⟩ := (simpleEquiv (vertexDatum d)).surjective i
    exact (polynomialRep_e (fun _ => N) p ψ).trans (hψe p)
  have hψ'0 : ψ' ≠ 0 := fun h => hψ0 (congrArg Subtype.val h)
  -- which is isomorphic to that of the singular vector
  let y : (WeightRep.restrict hc.isStable_range).lowerSpan ψ' :=
    ⟨ψ', WeightRep.self_mem_lowerSpan _ _⟩
  let x : σ.lowerSpan l := ⟨l, σ.self_mem_lowerSpan l⟩
  have hy0 : y ≠ 0 := fun h => hψ'0 (congrArg Subtype.val h)
  have hx0 : x ≠ 0 := fun h => hl0 (congrArg Subtype.val h)
  have hy : (WeightRep.restrict hs.isStable_lowerSpan).IsSingular μ y :=
    ⟨hs.mem, fun i => Subtype.ext (hs.e_eq_zero i)⟩
  have hx : (WeightRep.restrict hl.isStable_lowerSpan).IsSingular μ x :=
    ⟨hl.mem, fun i => Subtype.ext (hl.e_eq_zero i)⟩
  obtain ⟨p, hp, hp'⟩ := hs.isStable_lowerSpan.exists_proj
  obtain ⟨g, hg⟩ := (hs.isSimple_lowerSpan hψ'0).exists_equiv (hl.isSimple_lowerSpan hl0) hy hy0
    hx hx0
  obtain ⟨-, t, ht⟩ := (hl.isSimple_lowerSpan hl0).exists_smul_eq hx hx0
    (x := g y) ⟨hg.wt_mem μ y hy.mem, fun i => (hg.map_e i y).symm.trans
      ((congrArg g (hy.e_eq_zero i)).trans (map_zero g))⟩
    (g.map_ne_zero_iff.2 hy0)
  have ht0 : t ≠ 0 := fun h => g.map_ne_zero_iff.2 hy0 (by rw [← ht, h, zero_smul])
  have hc' : R.IsHom (WeightRep.restrict hc.isStable_range) c.rangeRestrict :=
    ⟨fun μ φ h => hc.wt_mem μ φ h, fun i φ => Subtype.ext (hc.map_e i φ),
      fun i φ => Subtype.ext (hc.map_f i φ)⟩
  have hG := WeightRep.IsHom.comp _ hg (WeightRep.IsHom.comp _ hp hc')
  refine ⟨fun _ => N, n, t⁻¹ • (σ.lowerSpan l).subtype ∘ₗ g.toLinearMap ∘ₗ p ∘ₗ c.rangeRestrict, ψ,
    hn, ⟨fun ν φ h => Submodule.smul_mem _ _ (hG.wt_mem ν φ h), fun i φ => ?_, fun i φ => ?_⟩, ?_,
    fun φ => ?_⟩
  · refine (congrArg (t⁻¹ • ·) (congrArg Subtype.val (hG.map_e i φ))).trans ?_
    exact (map_smul (σ.e i) t⁻¹ _).symm
  · refine (congrArg (t⁻¹ • ·) (congrArg Subtype.val (hG.map_f i φ))).trans ?_
    exact (map_smul (σ.f i) t⁻¹ _).symm
  · have h : c.rangeRestrict ψ = ψ' := Subtype.ext hcψ
    have h' : g (p (c.rangeRestrict ψ)) = t • x := by rw [h, ht, ← hp' y]
    refine (congrArg (t⁻¹ • ·) (congrArg Subtype.val h')).trans ?_
    exact inv_smul_smul₀ ht0 l
  · have h : c.rangeRestrict (homogeneousComponent n φ) = c.rangeRestrict φ :=
      Subtype.ext (homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous n φ))
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, h]

/-- **A locally finite representation whose weights have total zero** is spanned by the images of
polynomials. -/
theorem mem_span_polynomialHom {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : WeightRep ℂ (base (vertexDatum d)) M)
    (hfin : ∀ m : M, ∃ W : Submodule ℂ M, m ∈ W ∧ Module.Finite ℂ W ∧ ρ.IsStable W)
    (h0 : ∀ μ, ρ.wt μ ≠ ⊥ → ∑ s, μ s = 0) (m : M) :
    m ∈ Submodule.span ℂ
      {x | ∃ (h : PolynomialHom ρ) (ψ : _), h.n = ∑ v, h.N v * d v ∧ h.ν ψ = x} := by
  have : Finite (vertexDatum d).cartan.roots := (vertexDatum d).isFiniteType.finite_roots
  have := Fintype.ofFinite (vertexDatum d).cartan.roots
  obtain ⟨W, hmW, hW, hWs⟩ := hfin m
  set K := Submodule.span ℂ
    {x | ∃ (h : PolynomialHom ρ) (ψ : _), h.n = ∑ v, h.N v * d v ∧ h.ν ψ = x}
  suffices h : K.comap W.subtype = ⊤ from
    (h ▸ Submodule.mem_top : (⟨m, hmW⟩ : W) ∈ K.comap W.subtype)
  refine WeightRep.eq_top_of_forall_lowerVec_mem (ρ := WeightRep.restrict hWs) fun μ l hl w => ?_
  by_cases hl0 : l = 0
  · have h : (WeightRep.restrict hWs).lowerVec 0 w = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => exact (congrArg _ ih).trans (map_zero _)
    rw [hl0, h]
    exact Submodule.zero_mem _
  obtain ⟨N, n, g, ψ, hn, hg, rfl, hc⟩ := exists_isHom_apply_eq hl hl0
  have hμ : ∑ s, μ s = 0 := h0 μ ((Submodule.ne_bot_iff _).2
    ⟨g ψ, hl.mem, fun h => hl0 (Subtype.ext h)⟩)
  have hw : g ((polynomialRep d N).lowerVec ψ w) = (WeightRep.restrict hWs).lowerVec (g ψ) w := by
    induction w with
    | nil => rfl
    | cons i w ih => exact (hg.map_f i _).trans (congrArg _ ih)
  refine Submodule.subset_span ⟨⟨N, n, W.subtype ∘ₗ g, fun p φ => ?_, fun p φ => ?_,
    fun κ φ hφ => ?_, fun φ k hk hφ => ?_⟩, (polynomialRep d N).lowerVec ψ w, ?_,
      congrArg Subtype.val hw⟩
  · rw [← polynomialRep_e N]
    exact congrArg Subtype.val (hg.map_e _ φ)
  · rw [← polynomialRep_f N]
    exact congrArg Subtype.val (hg.map_f _ φ)
  · refine hg.wt_mem (fun s => κ s - N s.1) φ ((congrArg (IsWeightedHomogeneous rowWeight φ)
      (funext fun s => ?_)).mpr hφ)
    exact sub_add_cancel _ _
  · have h := hc φ
    rw [homogeneousComponent_of_mem hφ, if_neg hk.symm, map_zero] at h
    exact congrArg Subtype.val h.symm
  · have h : (n : ℤ) = ∑ v, (N v * d v : ℕ) := by
      rw [hn, Finset.sum_add_distrib, hμ, zero_add, Fintype.sum_sigma]
      simp [mul_comm]
    exact_mod_cast h

end FurtherProofs.QuiverAzumaya

end
