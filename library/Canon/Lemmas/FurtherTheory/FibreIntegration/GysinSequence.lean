/-
The Gysin sequence of a global angular cochain of degree two.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.GysinCone

/-!
# Coefficients along a global angular cochain

Over a sphere atlas with a global angular cochain `ψ`, every class of degree `n + 2` of the total
space is the class of `p^* b + p^* c ⌣ ψ` for a cochain `b` and a cocycle `c` of degree `n` of the
base, and the class of `c` is unique.  Two angular cochains differ by a pulled back cochain and a
coboundary, so this class does not depend on `ψ`.

## Main results

* `FurtherTheory.SphereAtlas.IsAngular.exists_decomposition`: existence.
* `FurtherTheory.SphereAtlas.IsAngular.coefficient_unique`: uniqueness.
* `FurtherTheory.SphereAtlas.IsAngular.exists_decomposition_of_isAngular`: independence of `ψ`.
-/

open AlgebraicTopology Set OpenCochains

noncomputable section

namespace FurtherTheory

variable {B E S : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace S]

/-- A cochain vanishes on the small simplices of a family when it vanishes on each member. -/
theorem isVanishingOnSmall_range {X : Type} [TopologicalSpace X] {n : ℕ} {U : ℕ → Set X}
    {φ : singularCochain X ℤ n} (h : ∀ i, IsVanishingOn φ (U i)) :
    IsVanishingOnSmall (Set.range U) φ := by
  rintro σ ⟨_, ⟨i, rfl⟩, hσ⟩
  exact h i σ fun t => hσ ⟨t, rfl⟩

/-- A cochain that vanishes on the small simplices vanishes on each member. -/
theorem IsVanishingOnSmall.isVanishingOn {X : Type} [TopologicalSpace X] {n : ℕ} {U : ℕ → Set X}
    {φ : singularCochain X ℤ n} (h : IsVanishingOnSmall (Set.range U) φ) (i : ℕ) :
    IsVanishingOn φ (U i) :=
  fun σ hσ => h σ ⟨U i, ⟨i, rfl⟩, Set.range_subset_iff.2 hσ⟩

/-- The square of a sign is one. -/
theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]
  simp

/-- Interiors of an open cover cover. -/
theorem biUnion_interior_range {X : Type} [TopologicalSpace X] {U : ℕ → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) :
    ⋃ V ∈ Set.range U, interior V = univ := by
  rw [biUnion_range, ← hcover]
  exact iUnion_congr fun i => (hU i).interior_eq

namespace SphereAtlas

variable {p : C(E, B)} {A : SphereAtlas p S} {w : singularCohomologyB ℤ S ℤ 2} {e₀ : S}
  {ψ : singularCochain E ℤ 2} {ε : singularCochain B ℤ 3}

/-- **The Gysin sequence**: the cone of an angular cochain is exact. -/
theorem IsAngular.isExactAt_gysinHom (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε)
    (n : ℕ) : (CochainSystem.cone (gysinHom hψ.coboundary hψ.closed)).IsExactAt univ n :=
  CochainSystem.isExactAt_univ A.isOpen A.cover
    (fun _ _ _ hW m _ => hψ.isExactAt_gysinHom_part A hW hw m) n le_rfl

/-- Every class is the class of some `p^* b + p^* c ⌣ ψ`. -/
theorem IsAngular.exists_decomposition (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε)
    (n : ℕ) (x : singularCohomologyB ℤ E ℤ (n + 2)) :
    ∃ (b : singularCochain B ℤ (n + 2)) (c : singularCocyclesB ℤ B ℤ n)
      (h : singularCochainMap ℤ ℤ (n + 2) p b + cochainCup (LinearMap.mul ℤ ℤ) n 2
        (singularCochainMap ℤ ℤ n p c.1) ψ ∈ singularCocyclesB ℤ E ℤ (n + 2)),
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ E ℤ (n + 2)) = x := by
  obtain ⟨γ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  let g : (pullCone p).M (n + 3) := (0, toBase γ.1)
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone _
    (hψ.isExactAt_gysinHom hw (n + 3)) (c := g) (by
      refine ⟨mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_),
        mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_)⟩
      · exact map_zero (singularCoboundary ℤ B ℤ (n + 3))
      · change singularCochainMap ℤ ℤ (n + 3) p 0 - singularCoboundary ℤ E ℤ (n + 2) γ.1 = 0
        rw [map_zero, mem_singularCocycles_iff.1 γ.2, sub_zero])
  let a₀ : singularCochain B ℤ n := a.1
  let e₁ : singularCochain B ℤ (n + 2) := e.1.1
  let e₂ : singularCochain E ℤ (n + 1) := e.2.1
  have ha₀ : singularCoboundary ℤ B ℤ n a₀ = 0 :=
    isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 ha)
  have h2 : γ.1 - cochainCup (LinearMap.mul ℤ ℤ) n 2 (singularCochainMap ℤ ℤ n p a₀)
      ((-1 : ℤ) ^ n • ψ) - (singularCochainMap ℤ ℤ (n + 2) p e₁ -
        singularCoboundary ℤ E ℤ (n + 1) e₂) = 0 :=
    isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he.2)
  have hsum : singularCochainMap ℤ ℤ (n + 2) p e₁ + cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n p ((-1 : ℤ) ^ n • a₀)) ψ =
      γ.1 + singularCoboundary ℤ E ℤ (n + 1) e₂ := by
    rw [map_zsmul, cochainCup_zsmul_left, ← sub_eq_zero]
    rw [map_zsmul] at h2
    rw [← neg_eq_zero.2 h2]
    abel
  refine ⟨e₁, ⟨(-1 : ℤ) ^ n • a₀, by rw [mem_singularCocycles_iff, map_zsmul, ha₀, zsmul_zero]⟩,
    ?_, ?_⟩
  · rw [hsum, mem_singularCocycles_iff, map_add, mem_singularCocycles_iff.1 γ.2,
      singularCoboundary_sq_apply, add_zero]
  · refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨e₂, ?_⟩)
    change _ = singularCochainMap ℤ ℤ (n + 2) p e₁ + cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n p ((-1 : ℤ) ^ n • a₀)) ψ - γ.1
    rw [hsum, add_sub_cancel_left]

/-- A cochain whose pull-back is zero vanishes over each chart domain. -/
theorem isVanishingOn_of_pullback_eq_zero (A : SphereAtlas p S) (e₀ : S) {n : ℕ}
    {z : singularCochain B ℤ n} (hz : singularCochainMap ℤ ℤ n p z = 0) (i : ℕ) :
    IsVanishingOn z (A.U i) := by
  refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
  have h : singularCochainMap ℤ ℤ n (subsetInclusion (A.U i)) z = 0 := by
    rw [show subsetInclusion (A.U i) =
        p.comp ((A.chartMap (V := A.U i) subset_rfl).comp (prodSection ↥(A.U i) e₀)) from
      ContinuousMap.ext fun v => (A.proj_chart i (v, e₀)).symm, ← cochainMap_map, hz, map_zero]
  exact congrFun h τ

/-- The coefficient of a class that is zero is zero. -/
theorem IsAngular.coefficient_eq_zero (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε)
    {n : ℕ} {b : singularCochain B ℤ (n + 2)} (c : singularCocyclesB ℤ B ℤ n)
    (h : singularCochainMap ℤ ℤ (n + 2) p b + cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n p c.1) ψ ∈ singularCoboundariesB ℤ E ℤ (n + 2)) :
    (Submodule.Quotient.mk c : singularCohomologyB ℤ B ℤ n) = 0 := by
  obtain ⟨t, ht⟩ := mem_singularCoboundaries_succ_iff.1 h
  have hc : singularCoboundary ℤ B ℤ n c.1 = 0 := mem_singularCocycles_iff.1 c.2
  set b₁ := -((-1 : ℤ) ^ n • b) with hb₁
  set z := cochainCup (LinearMap.mul ℤ ℤ) n 3 c.1 ε - singularCoboundary ℤ B ℤ (n + 2) b₁ with hz
  have hpz : singularCochainMap ℤ ℤ (n + 3) p z = 0 := by
    have h0 := congrArg (singularCoboundary ℤ E ℤ (n + 2)) ht
    rw [singularCoboundary_sq_apply, map_add, coboundary_cup,
      ← singularCochainMap_singularCoboundary ℤ ℤ n p, hc, map_zero, map_zero,
          LinearMap.zero_apply, zero_add, hψ.coboundary,
      ← singularCochainMap_singularCoboundary] at h0
    rw [hz, map_sub, singularCochainMap_cochainCup, hb₁, map_neg, map_zsmul, map_neg, map_zsmul,
      eq_neg_of_add_eq_zero_left h0.symm, zsmul_neg, smul_smul, neg_one_pow_mul_self, one_zsmul,
      neg_neg]
    exact sub_self _
  have hdz : singularCoboundary ℤ B ℤ (n + 3) z = 0 := by
    rw [hz, map_sub, singularCoboundary_sq_apply, coboundary_cup, hc, hψ.closed, map_zero,
      map_zero, LinearMap.zero_apply, smul_zero, zero_add, sub_zero]
  obtain ⟨y, hy, hdy⟩ := (exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (biUnion_interior_range A.isOpen A.cover)).2.2 (n + 2) z
      (isVanishingOnSmall_range fun i => A.isVanishingOn_of_pullback_eq_zero e₀ hpz i) hdz
  obtain ⟨t', -, ht'⟩ := (exists_small_cochain_operators (R := ℤ) (A := ℤ)
    (biUnion_interior_range (fun i => (A.isOpen i).preimage p.continuous)
      (by rw [← preimage_iUnion, A.cover, preimage_univ]))).2.2 (n + 1)
      (singularCochainMap ℤ ℤ (n + 2) p y)
      (isVanishingOnSmall_range fun i =>
        (IsVanishingOnSmall.isVanishingOn hy i).singularCochainMap ℤ p)
      (by rw [← singularCochainMap_singularCoboundary, hdy, hpz])
  let a : (base ℤ B).shift.shift.M (n + 2) := toBase c.1
  let e : (pullCone p).M (n + 2) :=
    (toBase (b₁ + y), toBase (-((-1 : ℤ) ^ n • t) + t'))
  obtain ⟨g, hg⟩ := CochainSystem.injective_of_isExactAt_cone _
    (hψ.isExactAt_gysinHom hw (n + 2)) (a := a) (b := e)
    (mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 hc)) (by
      refine ⟨mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_),
        mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_)⟩
      · change cochainCup (LinearMap.mul ℤ ℤ) n 3 c.1 ε -
          singularCoboundary ℤ B ℤ (n + 2) (b₁ + y) = 0
        rw [map_add, hdy, hz, add_sub_cancel, sub_self]
      · change cochainCup (LinearMap.mul ℤ ℤ) n 2 (singularCochainMap ℤ ℤ n p c.1)
            ((-1 : ℤ) ^ n • ψ) - (singularCochainMap ℤ ℤ (n + 2) p (b₁ + y) -
              singularCoboundary ℤ E ℤ (n + 1) (-((-1 : ℤ) ^ n • t) + t')) = 0
        rw [hb₁, map_zsmul, map_add, map_add, map_neg, map_neg, map_zsmul, map_zsmul, ht, ← ht',
          zsmul_add]
        abel)
  cases n with
  | zero =>
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_zero_iff.2 ?_)
    have h' : c.1 - 0 = 0 := isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 hg)
    rwa [sub_zero] at h'
  | succ j =>
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ?_)
    let g₀ : singularCochain B ℤ j := g.1
    have h' : c.1 - singularCoboundary ℤ B ℤ j g₀ = 0 :=
      isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 hg)
    exact ⟨g₀, (sub_eq_zero.1 h').symm⟩

/-- The coefficient of a class is unique. -/
theorem IsAngular.coefficient_unique (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε)
    {n : ℕ} {b b' : singularCochain B ℤ (n + 2)} {c c' : singularCocyclesB ℤ B ℤ n}
    (h : singularCochainMap ℤ ℤ (n + 2) p b + cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n p c.1) ψ ∈ singularCocyclesB ℤ E ℤ (n + 2))
    (h' : singularCochainMap ℤ ℤ (n + 2) p b' + cochainCup (LinearMap.mul ℤ ℤ) n 2
      (singularCochainMap ℤ ℤ n p c'.1) ψ ∈ singularCocyclesB ℤ E ℤ (n + 2))
    (heq : (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ E ℤ (n + 2)) =
      Submodule.Quotient.mk ⟨_, h'⟩) :
    (Submodule.Quotient.mk c : singularCohomologyB ℤ B ℤ n) = Submodule.Quotient.mk c' := by
  refine sub_eq_zero.1 (hψ.coefficient_eq_zero hw (b := b - b') (c - c') ?_)
  have e := singularCohomologyB.mk_eq_mk_iff.1 heq
  rw [map_sub, Submodule.coe_sub, map_sub, map_sub, LinearMap.sub_apply, ← add_sub_add_comm]
  exact e

/-- The product with a cochain of degree zero that is constant is a multiple. -/
theorem cochainCup_const_left {X : Type} [TopologicalSpace X] {k : ℤ} {φ : singularCochain X ℤ 0}
    (hφ : ∀ σ, φ σ = k) {d : ℕ} (χ : singularCochain X ℤ d) (σ) :
    cochainCupAux (LinearMap.mul ℤ ℤ) 0 d d φ χ σ = k * χ σ := by
  have e : backFace d d = CategoryTheory.CategoryStruct.id _ := by
    ext i : 3
    refine Fin.ext ?_
    have := i.isLt
    simp only [backFace_val, SimplexCategory.len_mk] at this ⊢
    change d - (d - i.val) = i.val
    omega
  rw [cochainCupAux_apply, hφ, e]
  simp

/-- A multiple of an angular cochain that is, up to a pulled back cochain and a coboundary, a
difference of two angular cochains is zero. -/
theorem eq_zero_of_fibre (A : SphereAtlas p S) (hw : IsSphereClass ℤ 2 w e₀)
    (hψ : A.IsAngular w ψ ε) {ψ' : singularCochain E ℤ 2} {ε' : singularCochain B ℤ 3}
    (hψ' : A.IsAngular w ψ' ε') {a₀ : singularCochain B ℤ 0} {e₁ : singularCochain B ℤ 2}
    {e₂ : singularCochain E ℤ 1} (i : ℕ) (x : ↥(A.U i))
    (h2 : ψ' - ψ - cochainCup (LinearMap.mul ℤ ℤ) 0 2 (singularCochainMap ℤ ℤ 0 p a₀) ψ -
      (singularCochainMap ℤ ℤ 2 p e₁ - singularCoboundary ℤ E ℤ 1 e₂) = 0) :
    a₀ (SingularSimplex.vertexAt x.1) = 0 := by
  set k := a₀ (SingularSimplex.vertexAt x.1)
  obtain ⟨hc', hw'⟩ := hψ'.restrict i x
  obtain ⟨hc, hcl⟩ := hψ.restrict i x
  have hp : p.comp (A.fibre i x) = ContinuousMap.const S x.1 :=
    ContinuousMap.ext fun s => A.proj_chart i (x, s)
  have hk : cochainCup (LinearMap.mul ℤ ℤ) 0 2
      (singularCochainMap ℤ ℤ 0 (A.fibre i x) (singularCochainMap ℤ ℤ 0 p a₀))
        (singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ) =
      k • singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ := funext fun σ => by
    rw [cochainCup_eq_cochainCupAux]
    exact cochainCup_const_left (fun τ => by
      rw [cochainMap_map, hp]
      obtain ⟨s, rfl⟩ := SingularSimplex.exists_vertexAt τ
      rfl) _ σ
  have h := congrArg (singularCochainMap ℤ ℤ 2 (A.fibre i x)) h2
  rw [map_zero, map_sub, map_sub, map_sub, map_sub,
    show ∀ u : singularCochain E ℤ 0, singularCochainMap ℤ ℤ 2 (A.fibre i x)
        (cochainCup (LinearMap.mul ℤ ℤ) 0 2 u ψ) = cochainCup (LinearMap.mul ℤ ℤ) 0 2
          (singularCochainMap ℤ ℤ 0 (A.fibre i x) u) (singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ)
      from fun u => singularCochainMap_cochainCup (A.fibre i x) _ 0 2 u ψ, hk,
    cochainMap_map, hp, singularCochainMap_singularCoboundary, sub_eq_zero] at h
  set d := singularCoboundary ℤ S ℤ 1 (singularCochainMap ℤ ℤ 1 (A.fibre i x) e₂)
  set c := singularCochainMap ℤ ℤ 2 (ContinuousMap.const S x.1) e₁
  have hcc : c = singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ' -
      singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ - k • singularCochainMap ℤ ℤ 2 (A.fibre i x) ψ +
          d := by
    rw [h, sub_add_cancel]
  have hd : d ∈ singularCocyclesB ℤ S ℤ 2 :=
    mem_singularCocycles_iff.2 (singularCoboundary_sq_apply _ _ _ _ _)
  have hcz : c ∈ singularCocyclesB ℤ S ℤ 2 := by
    rw [hcc]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hc' hc)
      (zsmul_mem hc k)) hd
  let X : singularCohomologyB ℤ S ℤ 2 := Submodule.Quotient.mk ⟨c, hcz⟩
  have hX : X = -(k • w) := by
    have e : X = Submodule.Quotient.mk ⟨_, hc'⟩ - Submodule.Quotient.mk ⟨_, hc⟩ -
        k • (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB ℤ S ℤ 2) :=
      singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2
        ⟨singularCochainMap ℤ ℤ 1 (A.fibre i x) e₂, (sub_eq_of_eq_add' hcc).symm⟩)
    rw [e, hw', hcl]
    exact (congrArg (fun u => u - k • w) (sub_self w)).trans (zero_sub _)
  have hX0 : singularCohomologyB.map ℤ ℤ 2 (ContinuousMap.const S e₀) X = X :=
    map_classOf _ hcz (cochainMap_map _ _ _ _) _
  have hkw : k • w = 0 := by
    rw [hX, map_neg, map_zsmul, hw.map_point S, zsmul_zero] at hX0
    exact neg_eq_zero.1 ((neg_zero.symm.trans hX0).symm)
  have h1 := eq_one_of_smul_eq_self hw (k := k + 1) (by rw [add_zsmul, hkw, one_zsmul, zero_add])
  rw [add_zsmul, one_zsmul, add_eq_right] at h1
  have hval := congrFun (mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (show (Submodule.Quotient.mk (k • constantCocycle ℤ PUnit.{1} (1 : ℤ)) :
      singularCohomologyB ℤ PUnit.{1} ℤ 0) = 0 from h1))) (SingularSimplex.vertexAt PUnit.unit)
  exact (mul_one k).symm.trans hval

/-- Two angular cochains differ by a pulled back cochain and a coboundary. -/
theorem IsAngular.exists_eq_add (hw : IsSphereClass ℤ 2 w e₀) (hψ : A.IsAngular w ψ ε)
    {ψ' : singularCochain E ℤ 2} {ε' : singularCochain B ℤ 3} (hψ' : A.IsAngular w ψ' ε') :
    ∃ (e₁ : singularCochain B ℤ 2) (e₂ : singularCochain E ℤ 1),
      ψ' = ψ + singularCochainMap ℤ ℤ 2 p e₁ - singularCoboundary ℤ E ℤ 1 e₂ := by
  let g : (pullCone p).M 3 := (toBase (ε' - ε), toBase (ψ' - ψ))
  obtain ⟨a, e, ha, he⟩ := CochainSystem.surjective_of_isExactAt_cone _
    (hψ.isExactAt_gysinHom hw 3) (c := g) (by
      refine ⟨mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_),
        mem_pairVanish_iff.2 (isVanishingOn_univ_iff.2 ?_)⟩
      · change singularCoboundary ℤ B ℤ 3 (ε' - ε) = 0
        rw [map_sub, hψ.closed, hψ'.closed, sub_zero]
      · change singularCochainMap ℤ ℤ 3 p (ε' - ε) - singularCoboundary ℤ E ℤ 2 (ψ' - ψ) = 0
        rw [map_sub, map_sub, hψ.coboundary, hψ'.coboundary, sub_self])
  let a₀ : singularCochain B ℤ 0 := a.1
  let e₁ : singularCochain B ℤ 2 := e.1.1
  let e₂ : singularCochain E ℤ 1 := e.2.1
  have h1 : ε' - ε - cochainCup (LinearMap.mul ℤ ℤ) 0 3 a₀ ε -
      singularCoboundary ℤ B ℤ 2 e₁ = 0 :=
    isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he.1)
  have h2 : ψ' - ψ - cochainCup (LinearMap.mul ℤ ℤ) 0 2 (singularCochainMap ℤ ℤ 0 p a₀)
      ((-1 : ℤ) ^ 0 • ψ) - (singularCochainMap ℤ ℤ 2 p e₁ -
        singularCoboundary ℤ E ℤ 1 e₂) = 0 :=
    isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 he.2)
  rw [pow_zero, one_zsmul] at h2
  suffices ha0 : a₀ = 0 by
    refine ⟨e₁, e₂, ?_⟩
    rw [ha0, map_zero, map_zero, LinearMap.zero_apply, sub_zero, sub_eq_zero,
      sub_eq_iff_eq_add] at h2
    rw [h2]
    abel
  funext σ
  obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.cover.symm ▸ mem_univ x : x ∈ ⋃ i, A.U i)
  exact A.eq_zero_of_fibre hw hψ hψ' i ⟨x, hi⟩ h2

/-- A decomposition along one angular cochain gives one along another, with the same coefficient:
the coefficient does not depend on the angular cochain. -/
theorem IsAngular.exists_decomposition_of_isAngular (hw : IsSphereClass ℤ 2 w e₀)
    (hψ : A.IsAngular w ψ ε) {ψ' : singularCochain E ℤ 2} {ε' : singularCochain B ℤ 3}
    (hψ' : A.IsAngular w ψ' ε') {n : ℕ} {b : singularCochain B ℤ (n + 2)}
    (c : singularCocyclesB ℤ B ℤ n) (h : singularCochainMap ℤ ℤ (n + 2) p b +
      cochainCup (LinearMap.mul ℤ ℤ) n 2 (singularCochainMap ℤ ℤ n p c.1) ψ' ∈
        singularCocyclesB ℤ E ℤ (n + 2)) :
    ∃ (b' : singularCochain B ℤ (n + 2))
      (h' : singularCochainMap ℤ ℤ (n + 2) p b' + cochainCup (LinearMap.mul ℤ ℤ) n 2
        (singularCochainMap ℤ ℤ n p c.1) ψ ∈ singularCocyclesB ℤ E ℤ (n + 2)),
      (Submodule.Quotient.mk ⟨_, h'⟩ : singularCohomologyB ℤ E ℤ (n + 2)) =
        Submodule.Quotient.mk ⟨_, h⟩ := by
  obtain ⟨e₁, e₂, rfl⟩ := hψ.exists_eq_add hw hψ'
  set pc := singularCochainMap ℤ ℤ n p c.1 with hpc
  set d := cochainCup (LinearMap.mul ℤ ℤ) n 1 pc e₂ with hd
  have hdd : singularCoboundary ℤ E ℤ (n + 1) d = (-1 : ℤ) ^ n •
      cochainCup (LinearMap.mul ℤ ℤ) n 2 pc (singularCoboundary ℤ E ℤ 1 e₂) := by
    rw [hd, coboundary_cup, hpc, ← singularCochainMap_singularCoboundary,
      mem_singularCocycles_iff.1 c.2, map_zero, map_zero, LinearMap.zero_apply, zero_add]
  have e : singularCochainMap ℤ ℤ (n + 2) p (b + cochainCup (LinearMap.mul ℤ ℤ) n 2 c.1 e₁) +
      cochainCup (LinearMap.mul ℤ ℤ) n 2 pc ψ =
      singularCochainMap ℤ ℤ (n + 2) p b + cochainCup (LinearMap.mul ℤ ℤ) n 2 pc
        (ψ + singularCochainMap ℤ ℤ 2 p e₁ - singularCoboundary ℤ E ℤ 1 e₂) +
      singularCoboundary ℤ E ℤ (n + 1) ((-1 : ℤ) ^ n • d) := by
    rw [map_zsmul, hdd, smul_smul, neg_one_pow_mul_self, one_zsmul, map_sub, map_add, map_add,
      singularCochainMap_cochainCup]
    abel
  refine ⟨b + cochainCup (LinearMap.mul ℤ ℤ) n 2 c.1 e₁, ?_, ?_⟩
  · rw [e]
    exact Submodule.add_mem _ h
      (mem_singularCocycles_iff.2 (singularCoboundary_sq_apply _ _ _ _ _))
  · refine singularCohomologyB.mk_eq_mk_iff.2
      (mem_singularCoboundaries_succ_iff.2 ⟨(-1 : ℤ) ^ n • d, ?_⟩)
    exact (sub_eq_of_eq_add' e).symm

end SphereAtlas

end FurtherTheory

end
