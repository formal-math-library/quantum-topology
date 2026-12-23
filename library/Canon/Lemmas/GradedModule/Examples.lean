import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.GradedModule.IdemModule

/-!
# Examples and first properties of graded modules

* General consequences of the definition: the homogeneous components of a graded module are
  independent and generate the module.
* `GradedModuleCatB.regular 𝒜`: the ring itself, as a graded module.
* `GradedModuleCatB.concentrated V d`: a module over a ring with the trivial grading, placed
  in degree `d`.
* Projective objects: a surjective morphism is surjective in each degree
  (`exists_mem_deg_of_surjective`); morphisms out of a finitely generated projective graded
  module lift along surjective morphisms (`exists_lift_of_isFGProjective`); a finitely
  generated graded module onto which every surjective morphism from a finitely generated
  graded module has a section is projective (`isFGProjective_of_exists_section`).
* Homogeneous parts of linear maps: a linear map out of a finitely generated graded module is
  a finite sum of maps lowering the degree by fixed amounts (`exists_linearMap_sum_eq`), and
  such maps for different amounts are independent (`eq_zero_of_sum_linearMap_eq_zero`).
-/

universe u w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Components

/-- An element of a graded module that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_deg_of_mem_deg (M : GradedModuleCatB 𝒜) {i j : ℤ} (h : i ≠ j) {x : M}
    (hi : x ∈ M.deg i) (hj : x ∈ M.deg j) : x = 0 :=
  (AddSubgroup.disjoint_def.1
    (((GradedModule.isInternal_addSubgroup_iff M.deg).1 M.isInternal).1.pairwiseDisjoint h))
    hi hj

/-- The homogeneous components of a graded module generate it. -/
theorem iSup_deg (M : GradedModuleCatB 𝒜) : ⨆ n, M.deg n = ⊤ :=
  ((GradedModule.isInternal_addSubgroup_iff M.deg).1 M.isInternal).2

/-- Two morphisms of graded modules that agree on the homogeneous elements are equal. -/
theorem hom_ext_of_deg {M N : GradedModuleCatB 𝒜} {f g : M ⟶ N}
    (h : ∀ (n : ℤ) (x : M), x ∈ M.deg n → f.1 x = g.1 x) : f = g := by
  classical
  let _ : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  refine hom_ext_apply fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn M.deg with
  | zero => rw [map_zero, map_zero]
  | @homogeneous n x => exact h n x x.2
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end Components

section Regular

/-- The regular module: the ring itself as a graded module, with the grading of the ring. -/
def regular (𝒜 : ℤ → σ) [GradedRing 𝒜] : GradedModuleCatB 𝒜 where
  carrier := A
  deg n := AddSubgroup.ofClass (𝒜 n)
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl)
    (DirectSum.Decomposition.isInternal 𝒜)
  smul_mem ha hm := SetLike.mul_mem_graded ha hm

/-- The component of degree `n` of the regular module is the component of degree `n` of the
ring. -/
theorem mem_regular_deg {n : ℤ} {x : A} : x ∈ (regular 𝒜).deg n ↔ x ∈ 𝒜 n :=
  Iff.rfl

/-- The regular module is finitely generated projective. -/
theorem isFGProjective_regular : isFGProjective 𝒜 (regular 𝒜) :=
  ⟨(inferInstance : Module.Finite A A), (inferInstance : Module.Projective A A)⟩

end Regular

section Concentrated

variable {K : Type u} [Ring K]

/-- A module over a ring with the trivial grading, as a graded module placed in degree `d`:
its component of degree `d` is the whole module, the other components are zero. -/
def concentrated (V : Type u) [AddCommGroup V] [Module K V] (d : ℤ) :
    GradedModuleCatB (GradedModule.trivialGrading K) where
  carrier := V
  deg := GradedModule.concentratedAt V d
  isInternal := GradedModule.isInternal_concentratedAt d
  smul_mem ha hm := GradedModule.smul_mem_concentratedAt d ha hm

variable {V : Type u} [AddCommGroup V] [Module K V]

/-- Every element of a module placed in degree `d` has degree `d`. -/
theorem mem_concentrated_deg_self (d : ℤ) (x : V) : x ∈ (concentrated (K := K) V d).deg d :=
  GradedModule.mem_concentratedAt_self d x

/-- In a module placed in degree `d`, only zero has a degree other than `d`. -/
theorem mem_concentrated_deg_of_ne {d n : ℤ} (h : n ≠ d) {x : V} :
    x ∈ (concentrated (K := K) V d).deg n ↔ x = 0 :=
  GradedModule.mem_concentratedAt_of_ne h

/-- There is no nonzero morphism between modules placed in different degrees. -/
theorem hom_concentrated_eq_zero {W : Type u} [AddCommGroup W] [Module K W] {d e : ℤ}
    (h : d ≠ e) (f : concentrated (K := K) V d ⟶ concentrated W e) : f = 0 :=
  hom_ext_apply fun x =>
    (mem_concentrated_deg_of_ne h).1 (hom_mem_deg f (mem_concentrated_deg_self d x))

end Concentrated

section Projective

open DirectSum

/-- A surjective morphism of graded modules is surjective in each degree. -/
theorem exists_mem_deg_of_surjective {M N : GradedModuleCatB 𝒜} (g : M ⟶ N)
    (hg : Function.Surjective g.1) {n : ℤ} {y : N} (hy : y ∈ N.deg n) :
    ∃ x ∈ M.deg n, g.1 x = y := by
  classical
  let _ : Decomposition M.deg := M.isInternal.chooseDecomposition
  let _ : Decomposition N.deg := N.isInternal.chooseDecomposition
  have key : ∀ z : M, g.1 (decompose M.deg z n : M) = (decompose N.deg (g.1 z) n : N) := by
    intro z
    induction z using DirectSum.Decomposition.inductionOn M.deg with
    | zero => simp
    | @homogeneous l z =>
      by_cases h : n = l
      · subst h
        rw [decompose_of_mem_same M.deg z.2, decompose_of_mem_same N.deg (hom_mem_deg g z.2)]
      · rw [decompose_of_mem_ne M.deg z.2 (Ne.symm h),
          decompose_of_mem_ne N.deg (hom_mem_deg g z.2) (Ne.symm h), map_zero]
    | add a b ha hb =>
      rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add, map_add, ha, hb, map_add,
        decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
  obtain ⟨z, rfl⟩ := hg y
  exact ⟨decompose M.deg z n, (decompose M.deg z n).2,
    (key z).trans (decompose_of_mem_same N.deg hy)⟩

/-- A finitely generated projective graded module is a projective object for the surjective
morphisms of graded modules: every morphism out of it lifts along a surjective morphism. -/
theorem exists_lift_of_isFGProjective {P M N : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P)
    (g : M ⟶ N) (f : P ⟶ N) (hg : Function.Surjective g.1) : ∃ h : P ⟶ M, h ≫ g = f := by
  classical
  obtain ⟨hfin, hproj⟩ := hP
  let _ : Decomposition P.deg := P.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 P.deg := ⟨fun _ _ _ _ ha hm => P.smul_mem ha hm⟩
  obtain ⟨n, d, p, hp, hh, e, he⟩ := IdemModule.exists_linearEquiv_carrier 𝒜 P.deg
  have hr : ∀ i, e.symm (IdemModule.row hp i) ∈ P.deg (d i) := fun i =>
    (he _ _).2 (by simpa using IdemModule.row_mem_piece 𝒜 hp hh i)
  choose y hy hgy using fun i => exists_mem_deg_of_surjective g hg (hom_mem_deg f (hr i))
  let h₀ : P →ₗ[A] M := (Fintype.linearCombination A y).comp
    ((IdemModule.carrier p).subtype.comp e.toLinearMap)
  have hh₀ : ∀ x : P, h₀ x = ∑ i, (e x : Fin n → A) i • y i := fun x =>
    Fintype.linearCombination_apply A y _
  refine ⟨ofLinearMap h₀ fun m x hx => ?_, hom_ext_apply fun x => ?_⟩
  · rw [hh₀]
    refine sum_mem fun i _ => ?_
    have h1 := M.smul_mem ((IdemModule.mem_piece 𝒜).1 ((he m x).1 hx) i) (hy i)
    rwa [sub_add_cancel] at h1
  · change g.1 (h₀ x) = f.1 x
    rw [hh₀, map_sum]
    have h2 : ∀ i, g.1 ((e x : Fin n → A) i • y i) =
        f.1 (e.symm ((e x : Fin n → A) i • IdemModule.row hp i)) := fun i => by
      rw [map_smul, hgy, map_smul, map_smul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← map_sum, ← map_sum, IdemModule.sum_smul_row,
      LinearEquiv.symm_apply_apply]

/-- A finitely generated graded module onto which every surjective morphism from a finitely
generated graded module has a section is projective: it is a direct summand of a graded free
module of finite rank. -/
theorem isFGProjective_of_exists_section (P : GradedModuleCatB 𝒜) [Module.Finite A P]
    (h : ∀ M : GradedModuleCatB 𝒜, Module.Finite A M → ∀ g : M ⟶ P, Function.Surjective g.1 →
      ∃ s : P ⟶ M, s ≫ g = 𝟙 P) : isFGProjective 𝒜 P := by
  classical
  let _ : Decomposition P.deg := P.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 P.deg := ⟨fun _ _ _ _ ha hm => P.smul_mem ha hm⟩
  obtain ⟨n, g, d, hg, hspan⟩ := IdemModule.exists_homogeneous_generators (A := A) P.deg
  have h1 : IdemModule.IsHomog 𝒜 d d (1 : Matrix (Fin n) (Fin n) A) := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, sub_self]
      exact SetLike.GradedOne.one_mem
    · rw [Matrix.one_apply_ne hij]
      exact zero_mem _
  have hone : (1 : Matrix (Fin n) (Fin n) A) * 1 = 1 := mul_one 1
  let F : GradedModuleCatB 𝒜 :=
    { carrier := IdemModule.carrier (1 : Matrix (Fin n) (Fin n) A)
      deg := IdemModule.piece 𝒜 d 1
      isInternal := IdemModule.isInternal h1
      smul_mem := fun ha hm => (IdemModule.gradedSMul d 1).smul_mem ha hm }
  have hF : Module.Finite A F := IdemModule.finite hone
  let π₀ : F →ₗ[A] P := (Fintype.linearCombination A g).comp
    (IdemModule.carrier (1 : Matrix (Fin n) (Fin n) A)).subtype
  have hπ₀ : ∀ v : F, π₀ v = ∑ i, (v : Fin n → A) i • g i := fun v =>
    Fintype.linearCombination_apply A g _
  have hπdeg : ∀ (m : ℤ) (v : F), v ∈ F.deg m → π₀ v ∈ P.deg m := fun m v hv => by
    rw [hπ₀]
    refine sum_mem fun i _ => ?_
    have h2 := P.smul_mem ((IdemModule.mem_piece 𝒜).1 hv i) (hg i)
    rwa [sub_add_cancel] at h2
  have hπsurj : Function.Surjective π₀ := fun x => by
    obtain ⟨w, hw⟩ := (span_range_eq_top_iff_surjective_fintypeLinearCombination A g).1 hspan x
    exact ⟨⟨w, IdemModule.mem_carrier.2 (Matrix.vecMul_one w)⟩, hw⟩
  obtain ⟨s, hs⟩ := h F hF (ofLinearMap π₀ hπdeg) hπsurj
  have hFproj : Module.Projective A F := IdemModule.projective hone
  exact ⟨inferInstance, Module.Projective.of_split s.1 π₀
    (LinearMap.ext fun x => congrArg (fun t : P ⟶ P => t.1 x) hs)⟩

end Projective

section HomogeneousParts

open DirectSum

/-- Every linear map out of a finitely generated graded module is a finite sum of linear maps
that lower the degree by a fixed amount: there are a finite set `s` of integers and linear
maps `g a` sending the component of degree `n` into the component of degree `n - a`, with
`f = ∑ a ∈ s, g a`. -/
theorem exists_linearMap_sum_eq (M N : GradedModuleCatB 𝒜) [Module.Finite A M]
    (f : M →ₗ[A] N) :
    ∃ (s : Finset ℤ) (g : ℤ → M →ₗ[A] N),
      (∀ (a n : ℤ) (x : M), x ∈ M.deg n → g a x ∈ N.deg (n - a)) ∧ f = ∑ a ∈ s, g a := by
  classical
  let _ : Decomposition M.deg := M.isInternal.chooseDecomposition
  let _ : Decomposition N.deg := N.isInternal.chooseDecomposition
  have : SetLike.GradedSMul 𝒜 M.deg := ⟨fun _ _ _ _ ha hm => M.smul_mem ha hm⟩
  -- the component of degree `i + k` of `r • y`, for `r` of degree `i`
  have hproj : ∀ {i : ℤ} {r : A}, r ∈ 𝒜 i → ∀ (y : N) (k : ℤ),
      (decompose N.deg (r • y) (i + k) : N) = r • (decompose N.deg y k : N) := by
    intro i r hr y k
    induction y using DirectSum.Decomposition.inductionOn N.deg with
    | zero => simp
    | @homogeneous m y =>
      have hry : r • (y : N) ∈ N.deg (i + m) := N.smul_mem hr y.2
      by_cases h : m = k
      · subst h
        rw [decompose_of_mem_same N.deg hry, decompose_of_mem_same N.deg y.2]
      · rw [decompose_of_mem_ne N.deg hry (by omega), decompose_of_mem_ne N.deg y.2 h,
          smul_zero]
    | add a b ha hb =>
      rw [smul_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, ha, hb,
        decompose_add, DirectSum.add_apply, AddMemClass.coe_add, smul_add]
  -- the part of `f` that lowers the degree by `a`, as an additive map
  let φ : ℤ → M →+ N := fun a =>
    (DirectSum.toAddMonoid fun n : ℤ =>
      ((N.deg (n - a)).subtype.comp ((DFinsupp.evalAddMonoidHom (n - a)).comp
        (decomposeAddEquiv N.deg).toAddMonoidHom)).comp
          (f.toAddMonoidHom.comp (M.deg n).subtype)).comp
      (decomposeAddEquiv M.deg).toAddMonoidHom
  have hφ : ∀ (a : ℤ) {n : ℤ} {x : M}, x ∈ M.deg n →
      φ a x = (decompose N.deg (f x) (n - a) : N) := by
    intro a n x hx
    change DirectSum.toAddMonoid _ (decompose M.deg x) = _
    rw [decompose_of_mem M.deg hx, DirectSum.toAddMonoid_of]
    rfl
  have hlin : ∀ (a : ℤ) (r : A) (x : M), φ a (r • x) = r • φ a x := by
    intro a r x
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [zero_smul, map_zero, zero_smul]
    | @homogeneous i r =>
      induction x using DirectSum.Decomposition.inductionOn M.deg with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | @homogeneous n x =>
        have hrx : (r : A) • (x : M) ∈ M.deg (i + n) := M.smul_mem r.2 x.2
        rw [hφ a hrx, hφ a x.2, map_smul, add_sub_assoc, hproj r.2]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | add r r' hr hr' => rw [add_smul, map_add, hr, hr', add_smul]
  let ψ : ℤ → M →ₗ[A] N := fun a =>
    { toFun := φ a
      map_add' := map_add (φ a)
      map_smul' := hlin a }
  have hψ : ∀ (a : ℤ) {n : ℤ} {x : M}, x ∈ M.deg n →
      ψ a x = (decompose N.deg (f x) (n - a) : N) := fun a _ _ hx => hφ a hx
  obtain ⟨m, γ, d, hγ, hspan⟩ := IdemModule.exists_homogeneous_generators (A := A) M.deg
  let S : Fin m → Finset ℤ := fun j => (decompose N.deg (f (γ j))).support
  let s : Finset ℤ := Finset.univ.biUnion fun j => (S j).image fun k => d j - k
  refine ⟨s, ψ, fun a n x hx => ?_, ?_⟩
  · rw [hψ a hx]
    exact (decompose N.deg (f x) (n - a)).2
  · refine LinearMap.ext_on_range hspan fun j => ?_
    rw [LinearMap.sum_apply]
    have h1 : ∀ a ∈ s, ψ a (γ j) = (decompose N.deg (f (γ j)) (d j - a) : N) :=
      fun a _ => hψ a (hγ j)
    rw [Finset.sum_congr rfl h1]
    have hsub : (S j).image (fun k => d j - k) ⊆ s := fun a ha =>
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, ha⟩
    rw [← Finset.sum_subset hsub fun a _ ha => by
      have hns : d j - a ∉ S j := fun hmem =>
        ha (Finset.mem_image.2 ⟨d j - a, hmem, by omega⟩)
      have h0 : decompose N.deg (f (γ j)) (d j - a) = 0 := DFinsupp.notMem_support_iff.1 hns
      rw [h0]
      rfl]
    rw [Finset.sum_image fun k _ k' _ h => by omega]
    have h2 : ∀ k ∈ S j, (decompose N.deg (f (γ j)) (d j - (d j - k)) : N) =
        (decompose N.deg (f (γ j)) k : N) := fun k _ => by rw [sub_sub_cancel]
    rw [Finset.sum_congr rfl h2]
    exact (DirectSum.sum_support_decompose N.deg (f (γ j))).symm

/-- Linear maps that lower the degree by different amounts are independent: if a finite sum
of such maps is zero, each of them is zero. -/
theorem eq_zero_of_sum_linearMap_eq_zero (M N : GradedModuleCatB 𝒜) (s : Finset ℤ)
    (g : ℤ → M →ₗ[A] N) (hg : ∀ (a n : ℤ) (x : M), x ∈ M.deg n → g a x ∈ N.deg (n - a))
    (h : ∑ a ∈ s, g a = 0) {a : ℤ} (ha : a ∈ s) : g a = 0 := by
  classical
  let _ : Decomposition M.deg := M.isInternal.chooseDecomposition
  let _ : Decomposition N.deg := N.isInternal.chooseDecomposition
  refine LinearMap.ext fun x => ?_
  induction x using DirectSum.Decomposition.inductionOn M.deg with
  | zero => rw [map_zero, map_zero]
  | @homogeneous n x =>
    rw [LinearMap.zero_apply]
    have h1 : ∑ b ∈ s, g b (x : M) = 0 := by
      rw [← LinearMap.sum_apply, h, LinearMap.zero_apply]
    have h2 : (decompose N.deg (∑ b ∈ s, g b (x : M)) (n - a) : N) = g a (x : M) := by
      rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_eq_single_of_mem a ha fun b _ hb =>
          decompose_of_mem_ne N.deg (hg b n x x.2) (by omega)]
      exact decompose_of_mem_same N.deg (hg a n x x.2)
    rw [h1, decompose_zero] at h2
    exact h2.symm
  | add x y hx hy => rw [map_add, hx, hy, map_add]

end HomogeneousParts

end GradedModuleCatB
