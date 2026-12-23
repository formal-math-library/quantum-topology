/-
The string decompositions of the negative part of a quantum group and of its integrable modules.
-/
import Canon.Crystal.KashiwaraOperator
import Canon.Published3.CrystalBase.StringDecomposition
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.Crystal.UqStringSum
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces

/-!
# String decompositions are direct sum decompositions

* `Published3.CrystalBase.negStringMap_bijective`: every element of the negative part `f` of a
  quantum group is in exactly one way a finite sum `∑ θ_i^(n) u_n` with `e'_i (u_n) = 0`.
* `Published3.CrystalBase.stringMap_bijective`: let `V` be a module of type 1 over `U_q(𝔤)`, `q` not
  a root of unity, on which `E_i` and `F_i` are locally nilpotent.  Every vector of `V` is in
  exactly one way a finite sum `∑ F_i^(n) u_(n, ν)` over the pairs of a number `n` and a weight `ν`
  with `n ≤ ⟨h_i, ν⟩`, where `u_(n, ν)` has weight `ν` and is killed by `E_i`.  The library has this
  with the terms of one `n` put together (`QuantumGroup.Uq.stringSum_bijective`); here they are
  separated by weight.
-/

namespace Published3.CrystalBase

open QuantumGroup

/-- If the sum map of a family of linear maps into `N` is bijective, then `N` is the direct sum of
their images. -/
theorem isInternal_range_of_bijective_toModule {S ι N : Type*} [Semiring S] [DecidableEq ι]
    {M : ι → Type*} [∀ j, AddCommMonoid (M j)] [∀ j, Module S (M j)] [AddCommMonoid N] [Module S N]
    (φ : ∀ j, M j →ₗ[S] N) (h : Function.Bijective (DirectSum.toModule S ι N φ)) :
    DirectSum.IsInternal fun j => LinearMap.range (φ j) := by
  let g : (DirectSum ι M) →ₗ[S] DirectSum ι fun j => LinearMap.range (φ j) :=
    DirectSum.lmap fun j => (φ j).rangeRestrict
  have hg : Function.Surjective g :=
    (DirectSum.lmap_surjective _).mpr fun j => (φ j).surjective_rangeRestrict
  have hcomp : ∀ x, DirectSum.coeLinearMap (fun j => LinearMap.range (φ j)) (g x) =
      DirectSum.toModule S ι N φ x := LinearMap.congr_fun (DirectSum.linearMap_ext S fun j =>
    LinearMap.ext fun u => by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
      rw [← LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lmap_lof,
        DirectSum.coeLinearMap_lof]
      rfl : DirectSum.coeLinearMap (fun j => LinearMap.range (φ j)) ∘ₗ g =
      DirectSum.toModule S ι N φ)
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := hg x
    obtain ⟨y, rfl⟩ := hg y
    exact congrArg g (h.1 ((hcomp x).symm.trans (Eq.trans hxy (hcomp y))))
  · obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨g x, hcomp x⟩

open DirectSum in
/-- The sum map of a family over a product is injective if the terms over each first index inject
into a module, and the sum map of these modules is injective. -/
theorem injective_toModule_prod {S ι κ N : Type*} [Semiring S] [DecidableEq ι] [DecidableEq κ]
    {M : ι × κ → Type*} [∀ p, AddCommMonoid (M p)] [∀ p, Module S (M p)] [AddCommMonoid N]
    [Module S N] {H : ι → Type*} [∀ a, AddCommMonoid (H a)] [∀ a, Module S (H a)]
    (φ : ∀ p, M p →ₗ[S] N) (c : ∀ a, (DirectSum κ fun b => M (a, b)) →ₗ[S] H a)
    (ψ : (DirectSum ι H) →ₗ[S] N) (hc : ∀ a, Function.Injective (c a)) (hψ : Function.Injective ψ)
    (h : ∀ p u, φ p u = ψ (lof S ι H p.1 (c p.1 (lof S κ (fun b => M (p.1, b)) p.2 u)))) :
    Function.Injective (toModule S (ι × κ) N φ) := by
  let T : (DirectSum (ι × κ) M) →ₗ[S] DirectSum ι fun a => DirectSum κ fun b => M (a, b) :=
    toModule S (ι × κ) _ fun p => lof S ι (fun a => DirectSum κ fun b => M (a, b)) p.1 ∘ₗ
      lof S κ (fun b => M (p.1, b)) p.2
  have hT (x : DirectSum (ι × κ) M) (a : ι) (b : κ) : T x a b = x (a, b) := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; rfl
    | of p u =>
      obtain ⟨a', b'⟩ := p
      have h1 : T (of M (a', b') u) = of (fun a => DirectSum κ fun b => M (a, b)) a'
          (of (fun b => M (a', b)) b' u) := toModule_lof S (a', b') u
      rw [h1]
      rcases eq_or_ne a a' with rfl | ha
      · rw [of_eq_same]
        rcases eq_or_ne b b' with rfl | hb
        · rw [of_eq_same, of_eq_same]
        · rw [of_eq_of_ne _ _ _ hb, of_eq_of_ne _ _ _ (fun h => hb (congrArg Prod.snd h))]
      · rw [of_eq_of_ne _ _ _ ha, of_eq_of_ne _ _ _ (fun h => ha (congrArg Prod.fst h))]
        rfl
    | add x y hx hy =>
      rw [map_add, DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply, hx, hy]
  have hfac : toModule S (ι × κ) N φ = ψ ∘ₗ lmap c ∘ₗ T := by
    refine linearMap_ext S fun p => LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, toModule_lof, h]
    have h1 : T (lof S (ι × κ) M p u) = lof S ι (fun a => DirectSum κ fun b => M (a, b)) p.1
        (lof S κ (fun b => M (p.1, b)) p.2 u) := toModule_lof S p u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, lmap_lof]
  intro x y hxy
  rw [hfac] at hxy
  have h1 := (lmap_injective c).mpr hc (hψ hxy)
  refine DFinsupp.ext fun p => ?_
  rw [← hT x p.1 p.2, h1, hT]

section Negative

variable {I : Type*} (C : CartanDatum I) (i : I)

/-- The string map of the negative part is the auxiliary map of the library from which Kashiwara's
operators are defined. -/
theorem negStringMap_eq_stringSum : negStringMap C i = LusztigAlgebraB.stringSum C i 0 := by
  refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, negStringMap, DirectSum.toModule_lof,
    LusztigAlgebraB.stringSum, DirectSum.toModule_lof, add_zero]
  exact (LinearMap.congr_fun (Crystal.dividedPowerInt_mulLeft _ (LusztigAlgebraB.theta C i) n)
    (u : LusztigAlgebraB C)).symm

/-- **The string decomposition of the negative part.**  Every element of Lusztig's algebra `f` is in
exactly one way a finite sum `∑ θ_i^(n) u_n` with `e'_i (u_n) = 0`. -/
theorem negStringMap_bijective : Function.Bijective (negStringMap C i) := by
  rw [negStringMap_eq_stringSum]
  exact LusztigAlgebraB.stringSum_bijective C i

/-- The term `u` in degree `n` goes to `θ_i^(n) u`. -/
theorem negStringMap_lof (n : ℕ) (u : LinearMap.ker (LusztigAlgebraB.der C i)) :
    negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i))
      n u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n * u := by
  rw [negStringMap, DirectSum.toModule_lof]
  rfl

end Negative

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- For `n ≤ ⟨h_i, ν⟩` the terms of `(n, ν)` are the vectors of `Ker E_i ∩ V_ν`. -/
theorem stringTerm_of_le {i : I} {p : ℕ × (Λ →+ ℤ)} (h : (C.d i : ℤ) * p.1 ≤ p.2 (R.root i)) :
    stringTerm q R V i p =
      LinearMap.ker (Algebra.lsmul k k V (Uq.E k q R i)) ⊓ weightSpace q R V p.2 :=
  iSup_pos h

/-- For `n > ⟨h_i, ν⟩` the only term of `(n, ν)` is `0`. -/
theorem stringTerm_of_lt {i : I} {p : ℕ × (Λ →+ ℤ)} (h : p.2 (R.root i) < (C.d i : ℤ) * p.1) :
    stringTerm q R V i p = ⊥ :=
  iSup_neg h.not_ge

/-- The terms of `(n, ν)` lie in `Ker E_i ∩ V_ν`. -/
theorem stringTerm_le (i : I) (p : ℕ × (Λ →+ ℤ)) :
    stringTerm q R V i p ≤
      LinearMap.ker (Algebra.lsmul k k V (Uq.E k q R i)) ⊓ weightSpace q R V p.2 :=
  iSup_le fun _ => le_rfl

/-- The action of the divided power `F_i^(n)` on a module is the operator of the library. -/
theorem dividedPower_F_smul (i : I) (n : ℕ) (u : V) :
    dividedPowerB (q ^ C.d i) (Uq.F k q R i) n • u = Uq.dividedF q R V i n u := by
  rw [Uq.dividedF_natCast_apply, dividedPowerB, Ring.inverse_eq_inv', smul_assoc]

open scoped Classical in
/-- The term `u` of the pair `(n, ν)` goes to `F_i^(n) u`. -/
theorem stringMap_lof (i : I) (p : ℕ × (Λ →+ ℤ)) (u : stringTerm q R V i p) :
    stringMap q R V i (DirectSum.lof k (ℕ × (Λ →+ ℤ)) (fun p => stringTerm q R V i p) p u) =
      dividedPowerB (q ^ C.d i) (Uq.F k q R i) p.1 • (u : V) := by
  rw [stringMap, DirectSum.toModule_lof]
  rfl

/-- On a module on which `E_i` and `F_i` are locally nilpotent, the terms of `(n, ν)` are heads of
`i`-strings of length at least `n`. -/
theorem stringTerm_le_stringHead (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) (p : ℕ × (Λ →+ ℤ)) :
    stringTerm q R V i p ≤ Uq.stringHead q R V i p.1 := by
  refine iSup_le fun hp => ?_
  rintro u ⟨hE, hu⟩
  rcases eq_or_ne u 0 with rfl | h0
  · exact zero_mem _
  · obtain ⟨l, hnl, hK⟩ := Uq.exists_K_root_smul_of_mem_weightSpace hq i hnE hnF hu h0 hp
    exact Uq.mem_stringHead i hnl hE hK

/-- **The string decomposition of an integrable module.**  On a module of type 1 over `U_q(𝔤)`, `q`
not a root of unity, on which `E_i` and `F_i` are locally nilpotent, every vector is in exactly one
way a finite sum `∑ F_i^(n) u_(n, ν)` with `u_(n, ν)` of weight `ν`, killed by `E_i`,
`n ≤ ⟨h_i, ν⟩`. -/
theorem stringMap_bijective (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, Uq.E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, Uq.F k q R i ^ N • v = 0) :
    Function.Bijective (stringMap q R V i) := by
  classical
  have hqn : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq n (by exact_mod_cast hn) (by rw [zpow_natCast, h])
  constructor
  · -- the terms of one `n` together are the heads of the library's decomposition
    let c : (n : ℕ) → (DirectSum (Λ →+ ℤ) fun ν => stringTerm q R V i (n, ν)) →ₗ[k]
        Uq.stringHead q R V i n := fun n =>
      DirectSum.toModule k _ _ fun ν =>
        Submodule.inclusion (stringTerm_le_stringHead hq i hnE hnF (n, ν))
    have hc : ∀ n, Function.Injective (c n) := by
      intro n
      have hind : iSupIndep fun ν : Λ →+ ℤ => stringTerm q R V i (n, ν) :=
        (iSupIndep_weightSpace (q := q) (R := R) (V := V) hqn).mono fun ν =>
          (stringTerm_le i (n, ν)).trans inf_le_right
      have h2 : DirectSum.coeLinearMap (fun ν : Λ →+ ℤ => stringTerm q R V i (n, ν)) =
          (Uq.stringHead q R V i n).subtype ∘ₗ c n := by
        refine DirectSum.linearMap_ext k fun ν => LinearMap.ext fun u => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          DirectSum.toModule_lof, DirectSum.coeLinearMap_lof]
        rfl
      have h1 : Function.Injective
          (DirectSum.coeLinearMap (fun ν : Λ →+ ℤ => stringTerm q R V i (n, ν))) :=
        hind.dfinsupp_lsum_injective
      rw [h2, LinearMap.coe_comp] at h1
      exact h1.of_comp
    refine injective_toModule_prod _ c (Uq.stringSum q R V i 0) hc
      (Uq.stringSum_bijective i (Uq.zpow_ne_one_of_not_root hq i) hV hnE hnF).1 fun p u => ?_
    rw [DirectSum.toModule_lof, Uq.stringSum, DirectSum.toModule_lof, add_zero]
    exact dividedPower_F_smul i p.1 (u : V)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hV]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨wt, -, hx⟩
    obtain ⟨N, u, rfl, hu⟩ := Uq.exists_string_of_stable hq i hV hnE hnF ⊤ (fun _ _ => trivial)
      (fun _ _ => trivial) (x := x) trivial hx
    refine Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨-, hw, hE, hl, -⟩ := hu m
    rcases eq_or_ne (u m) 0 with h0 | h0
    · rw [h0, map_zero]
      exact zero_mem _
    · obtain ⟨l, hml, hl⟩ := hl h0
      have hle : (C.d i : ℤ) * m ≤ (wt + m • R.pairing i) (R.root i) := by
        rw [hl]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hml) (Int.natCast_nonneg _)
      refine ⟨DirectSum.lof k _ _ (m, wt + m • R.pairing i)
        ⟨u m, (stringTerm_of_le hle).ge ⟨hE, hw⟩⟩, ?_⟩
      rw [stringMap_lof]
      exact dividedPower_F_smul i m (u m)

end Module

end Published3.CrystalBase
