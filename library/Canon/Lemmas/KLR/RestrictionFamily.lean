import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.RestrictionTwoStrands

/-!
# A restriction decomposition from a family of generators

For idempotents `e` of `R(ν' + ν'')`, `e'_a` of `R(ν')` and `e''_a` of `R(ν'')` of degree `0`
and homogeneous elements `g_a = g_a e` of `R(ν' + ν'')`, the maps
`(r, s) ↦ ι_{ν',ν''}(r ⊗ s) g_a` exhibit the restriction of `R(ν' + ν'') e` as the direct sum of
the outer tensor products `R(ν') e'_a ⊠ R(ν'') e''_a`, with the degrees shifted by those of the
`g_a`, as soon as there are families spanning `R(ν') e'_a` and `R(ν'') e''_a` whose products
`ι(b'_a i ⊗ b''_a j) g_a` are linearly independent and span `1_{ν',ν''} R(ν' + ν'') e`
(`KLRAlgebra.isRestrictionDecomposition_of_family`). This is the family version of
`KLRAlgebra.exists_restriction_decomposition_of_generator`.
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open GradedModuleCatB IdemModule

variable {I : Type u} {k : Type v}

section CutModule

variable [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)]

attribute [local instance] moduleBase isScalarTower_base

variable {ν : Multiset I} (e : KLRAlgebra Q ν) (he : e ∈ grading c Q ν 0) (m : ℤ)

/-- The module `R(ν) e {m}` is the left ideal `R(ν) e` as a vector space: the entry of a row
vector of length one. -/
noncomputable def cutEntry : cutModule c Q e he m →ₗ[k] KLRAlgebra Q ν where
  toFun v := v.1 ()
  map_add' _ _ := rfl
  map_smul' ρ _ := (Algebra.smul_def ρ _).symm

/-- An element of `R(ν) e {m}` is determined by its entry. -/
theorem cutEntry_injective : Function.Injective (cutEntry c Q e he m) := fun _ _ h =>
  Subtype.ext (funext fun _ => h)

/-- The entry of an element of `R(ν) e {m}` is fixed by the right multiplication by `e`. -/
theorem cutEntry_mul (v : cutModule c Q e he m) :
    cutEntry c Q e he m v * e = cutEntry c Q e he m v := by
  have h := v.2
  rw [mem_carrier] at h
  have h' := congrFun h ()
  change v.1 () * e = v.1 ()
  simpa [Matrix.vecMul, dotProduct] using h'

/-- The ring `R(ν)` acts on the entries of `R(ν) e {m}` by left multiplication. -/
theorem cutEntry_smul (r : KLRAlgebra Q ν) (v : cutModule c Q e he m) :
    cutEntry c Q e he m (r • v) = r * cutEntry c Q e he m v :=
  rfl

/-- An element of `R(ν) e {m}` has degree `d` when its entry has degree `d - m`. -/
theorem mem_deg_cutModule_iff (v : cutModule c Q e he m) (d : ℤ) :
    v ∈ (cutModule c Q e he m).deg d ↔ cutEntry c Q e he m v ∈ grading c Q ν (d - m) :=
  ⟨fun h => h (), fun h _ => h⟩

variable {e}

/-- The element of `R(ν) e {m}` with entry `x = x e`. -/
def cutMk (x : KLRAlgebra Q ν) (hx : x * e = x) : cutModule c Q e he m :=
  ⟨fun _ => x, by
    rw [mem_carrier]
    funext _
    simp [Matrix.vecMul, dotProduct, hx]⟩

/-- A family spanning the left ideal `R(ν) e` spans the module `R(ν) e {m}`. -/
theorem mem_span_range_cutMk {ι : Type*} (b : ι → KLRAlgebra Q ν) (hb : ∀ i, b i * e = b i)
    (hspan : ∀ x : KLRAlgebra Q ν, x * e = x → x ∈ Submodule.span k (Set.range b))
    (v : cutModule c Q e he m) :
    v ∈ Submodule.span k (Set.range fun i => cutMk c Q he m (b i) (hb i)) := by
  have h1 := hspan _ (cutEntry_mul c Q e he m v)
  have h2 : Set.range b =
      cutEntry c Q e he m '' Set.range fun i => cutMk c Q he m (b i) (hb i) := by
    rw [← Set.range_comp]
    rfl
  rw [h2, ← Submodule.map_span] at h1
  obtain ⟨w, hw, h⟩ := h1
  rwa [cutEntry_injective c Q e he m h] at hw

end CutModule

section Plumb

variable [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] {ν' ν'' : Multiset I}

attribute [local instance] moduleBase isScalarTower_base

/-- The restriction of `R(ν' + ν'') e {m}` is the direct sum of the outer tensor products
`R(ν') e'_a {m + d_a} ⊠ R(ν'') e''_a`, through the maps `(r, s) ↦ ι_{ν',ν''}(r ⊗ s) g_a`, when
`g_a = g_a e` is homogeneous of degree `d_a` and there are families `b'_a`, `b''_a` spanning
`R(ν') e'_a`, `R(ν'') e''_a` over `k` for which the products `ι(b'_a i ⊗ b''_a j) g_a` are
linearly independent and span `1_{ν',ν''} R(ν' + ν'') e`. Family version of
`exists_restriction_decomposition_of_generator`. -/
theorem isRestrictionDecomposition_of_family
    {e : KLRAlgebra Q (ν' + ν'')} (he : e ∈ grading c Q (ν' + ν'') 0) (m : ℤ) {n : ℕ}
    {e' : Fin n → KLRAlgebra Q ν'} (he' : ∀ a, e' a ∈ grading c Q ν' 0)
    {e'' : Fin n → KLRAlgebra Q ν''} (he'' : ∀ a, e'' a ∈ grading c Q ν'' 0)
    (g : Fin n → KLRAlgebra Q (ν' + ν'')) (d : Fin n → ℤ)
    (hge : ∀ a, g a * e = g a) (hg : ∀ a, g a ∈ grading c Q (ν' + ν'') (d a))
    {ι κ : Fin n → Type*} (b' : ∀ a, ι a → KLRAlgebra Q ν') (b'' : ∀ a, κ a → KLRAlgebra Q ν'')
    (hb'mem : ∀ a i, b' a i * e' a = b' a i) (hb''mem : ∀ a j, b'' a j * e'' a = b'' a j)
    (hb' : ∀ a (x : KLRAlgebra Q ν'), x * e' a = x → x ∈ Submodule.span k (Set.range (b' a)))
    (hb'' : ∀ a (x : KLRAlgebra Q ν''), x * e'' a = x →
      x ∈ Submodule.span k (Set.range (b'' a)))
    (hli : LinearIndependent k fun p : (a : Fin n) × ι a × κ a =>
      juxt Q ν' ν'' (b' p.1 p.2.1 ⊗ₜ[k] b'' p.1 p.2.2) * g p.1)
    (hspan : ∀ y : KLRAlgebra Q (ν' + ν''), y * e = y → splitIdem Q ν' ν'' * y = y →
      y ∈ Submodule.span k (Set.range fun p : (a : Fin n) × ι a × κ a =>
        juxt Q ν' ν'' (b' p.1 p.2.1 ⊗ₜ[k] b'' p.1 p.2.2) * g p.1)) :
    IsRestrictionDecomposition c Q (cutModule c Q e he m)
      (fun a => cutModule c Q (e' a) (he' a) (m + d a))
      (fun a => cutModule c Q (e'' a) (he'' a) 0) := by
  classical
  -- the maps `z ↦ ι(z) g_a` into `R(ν' + ν'') e {m}`
  let β : ∀ a : Fin n, KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'' →ₗ[k] cutModule c Q e he m :=
    fun a =>
      { toFun := fun z => cutMk c Q he m (juxt Q ν' ν'' z * g a) (by rw [mul_assoc, hge])
        map_add' := fun z z' => Subtype.ext (funext fun _ => by
          change juxt Q ν' ν'' (z + z') * g a = juxt Q ν' ν'' z * g a + juxt Q ν' ν'' z' * g a
          rw [map_add, add_mul])
        map_smul' := fun ρ z => Subtype.ext (funext fun _ => by
          change juxt Q ν' ν'' (ρ • z) * g a =
            algebraMap k (KLRAlgebra Q (ν' + ν'')) ρ * (juxt Q ν' ν'' z * g a)
          rw [map_smul, smul_mul_assoc, Algebra.smul_def]) }
  have hβ : ∀ a z, cutEntry c Q e he m (β a z) = juxt Q ν' ν'' z * g a := fun a z => rfl
  let φ : ∀ a : Fin n, cutModule c Q (e' a) (he' a) (m + d a) →ₗ[k]
      cutModule c Q (e'' a) (he'' a) 0 →ₗ[k] cutModule c Q e he m := fun a =>
    ((TensorProduct.mk k (KLRAlgebra Q ν') (KLRAlgebra Q ν'')).compr₂ (β a)).compl₁₂
      (cutEntry c Q (e' a) (he' a) (m + d a)) (cutEntry c Q (e'' a) (he'' a) 0)
  have hφ : ∀ a x y, cutEntry c Q e he m (φ a x y) =
      juxt Q ν' ν'' (cutEntry c Q (e' a) (he' a) (m + d a) x ⊗ₜ[k]
        cutEntry c Q (e'' a) (he'' a) 0 y) * g a := fun a x y => rfl
  -- the induced map on the direct sum
  let Φ := DirectSum.toModule k (Fin n) (cutModule c Q e he m) fun a => TensorProduct.lift (φ a)
  have hΦ : ∀ a x y, Φ (DirectSum.lof k (Fin n)
      (fun a => cutModule c Q (e' a) (he' a) (m + d a) ⊗[k] cutModule c Q (e'' a) (he'' a) 0) a
      (x ⊗ₜ[k] y)) = φ a x y := fun a x y => by
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  -- the spanning family of the direct sum
  let T : ((a : Fin n) × ι a × κ a) →
      ⨁ a, cutModule c Q (e' a) (he' a) (m + d a) ⊗[k] cutModule c Q (e'' a) (he'' a) 0 :=
    fun p => DirectSum.lof k (Fin n)
      (fun a => cutModule c Q (e' a) (he' a) (m + d a) ⊗[k] cutModule c Q (e'' a) (he'' a) 0) p.1
      (cutMk c Q (he' p.1) (m + d p.1) (b' p.1 p.2.1) (hb'mem p.1 p.2.1) ⊗ₜ[k]
        cutMk c Q (he'' p.1) 0 (b'' p.1 p.2.2) (hb''mem p.1 p.2.2))
  have hT : ∀ t, t ∈ Submodule.span k (Set.range T) := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of a w =>
      induction w using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | tmul x y =>
        have hx := mem_span_range_cutMk c Q (he' a) (m + d a) (b' a) (hb'mem a) (hb' a) x
        have hy := mem_span_range_cutMk c Q (he'' a) 0 (b'' a) (hb''mem a) (hb'' a) y
        refine Submodule.span_induction₂ (p := fun x y _ _ =>
          DirectSum.of (fun a => cutModule c Q (e' a) (he' a) (m + d a) ⊗[k]
            cutModule c Q (e'' a) (he'' a) 0) a (x ⊗ₜ[k] y) ∈ Submodule.span k (Set.range T))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
        · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨⟨a, i, j⟩, rfl⟩
        · intro y _
          rw [TensorProduct.zero_tmul, map_zero]
          exact zero_mem _
        · intro x _
          rw [TensorProduct.tmul_zero, map_zero]
          exact zero_mem _
        · intro x x' y _ _ _ h h'
          rw [TensorProduct.add_tmul, map_add]
          exact add_mem h h'
        · intro x y y' _ _ _ h h'
          rw [TensorProduct.tmul_add, map_add]
          exact add_mem h h'
        · intro ρ x y _ _ h
          rw [← TensorProduct.smul_tmul', ← DirectSum.lof_eq_of k, map_smul]
          exact Submodule.smul_mem _ ρ h
        · intro ρ x y _ _ h
          rw [TensorProduct.tmul_smul, ← DirectSum.lof_eq_of k, map_smul]
          exact Submodule.smul_mem _ ρ h
      | add w w' hw hw' =>
        rw [map_add]
        exact add_mem hw hw'
    | add t t' ht ht' => exact add_mem ht ht'
  have hF : ∀ t, ∃ s, Finsupp.linearCombination k T s = t := fun t => by
    have h := hT t
    rwa [← Finsupp.range_linearCombination] at h
  have hcomp : ∀ s, cutEntry c Q e he m (Φ (Finsupp.linearCombination k T s)) =
      Finsupp.linearCombination k (fun p : (a : Fin n) × ι a × κ a =>
        juxt Q ν' ν'' (b' p.1 p.2.1 ⊗ₜ[k] b'' p.1 p.2.2) * g p.1) s := by
    intro s
    rw [LinearMap.map_finsupp_linearCombination, LinearMap.map_finsupp_linearCombination]
    congr 2
    funext p
    exact (congrArg (cutEntry c Q e he m) (hΦ p.1 _ _)).trans (hφ p.1 _ _)
  have hsplit : ∀ t, splitIdem Q ν' ν'' • Φ t = Φ t := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => rw [map_zero, smul_zero]
    | of a w =>
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, smul_zero]
      | tmul x y =>
        rw [← DirectSum.lof_eq_of k, hΦ]
        refine cutEntry_injective c Q e he m ?_
        rw [cutEntry_smul, hφ, ← mul_assoc, ← juxt_one, ← map_mul, one_mul]
      | add w w' hw hw' => rw [map_add, map_add, smul_add, hw, hw']
    | add t t' ht ht' => rw [map_add, smul_add, ht, ht']
  refine ⟨φ, fun a r s x y => ?_, fun a δ δ' x y hx hy => ?_, fun t t' h => ?_,
    fun x => ⟨?_, fun hx => ?_⟩⟩
  · refine cutEntry_injective c Q e he m ?_
    rw [cutEntry_smul, hφ, hφ, cutEntry_smul, cutEntry_smul, ← mul_assoc, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul]
  · rw [mem_deg_cutModule_iff] at hx hy ⊢
    rw [hφ]
    have h1 := juxt_mem_grading Q c hx hy
    have h2 := mul_mem_grading c Q (ν' + ν'') h1 (hg a)
    have h3 : δ - (m + d a) + (δ' - 0) + d a = δ + δ' - m := by ring
    rw [h3] at h2
    exact h2
  · obtain ⟨s, rfl⟩ := hF t
    obtain ⟨s', rfl⟩ := hF t'
    have h1 := congrArg (cutEntry c Q e he m) h
    rw [hcomp, hcomp] at h1
    rw [hli h1]
  · rintro ⟨t, rfl⟩
    exact hsplit t
  · have h1 := cutEntry_mul c Q e he m x
    have h2 : splitIdem Q ν' ν'' * cutEntry c Q e he m x = cutEntry c Q e he m x :=
      congrArg (cutEntry c Q e he m) hx
    have h3 := hspan _ h1 h2
    rw [← Finsupp.range_linearCombination] at h3
    obtain ⟨s, hs⟩ := h3
    refine ⟨Finsupp.linearCombination k T s, cutEntry_injective c Q e he m ?_⟩
    rw [← hs]
    exact hcomp s

end Plumb

end KLRAlgebra
