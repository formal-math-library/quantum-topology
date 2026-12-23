import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.Checks.SectionDivisor
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.LanglandsStatement.Whittaker.LineFrames

/-!
# Degrees of tensor products on integral schemes

The order of a tensor product of rational sections of line bundles is the sum of the orders, so on
an integral Noetherian scheme over a field the degree of line bundles is additive.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsInvertible.orderAt_tmul`.
* `AlgebraicGeometry.Scheme.Modules.HasLineDegree.tensorObj`.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

section Order

variable [IsIntegral Y] [IsLocallyNoetherian Y]

/-- The order of a tensor product of rational sections is the sum of the orders. -/
theorem IsInvertible.orderAt_tmul (hL : L.IsInvertible) (hM : M.IsInvertible) {U : Y.Opens}
    {s : Γ(L, U)} {t : Γ(M, U)} (hs : s ≠ 0) (ht : t ≠ 0) (x : Y) :
    (Scheme.Modules.tensorObj L M).orderAt (tmul s t) x = L.orderAt s x + M.orderAt t x := by
  obtain ⟨m, hm⟩ := hL.exists_hasOrderAt hs x
  obtain ⟨n, hn⟩ := hM.exists_hasOrderAt ht x
  rw [orderAt_eq L hm, orderAt_eq M hn]
  obtain ⟨V, e, hxV, he, W, hU, hV, hW, a, ha, hsa, rfl⟩ := hm
  obtain ⟨V', e', hxV', he', W', hU', hV', hW', a', ha', hta, rfl⟩ := hn
  have : Nonempty (W ⊓ W' : Y.Opens) := by
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter W.2 W'.2 (Set.nonempty_coe_sort.1 hW)
      (Set.nonempty_coe_sort.1 hW')
    exact ⟨⟨y, hy⟩⟩
  have hinj {O O' : Y.Opens} [Nonempty O'] (h : O' ≤ O) {b : Γ(Y, O)} (hb : b ≠ 0) :
      Y.presheaf.map (homOfLE h).op b ≠ 0 := fun h0 ↦
    hb (map_injective_of_isIntegral Y _ (h0.trans (map_zero _).symm))
  have h₁ := hinj (inf_le_left : W ⊓ W' ≤ W) ha
  have h₂ := hinj (inf_le_right : W ⊓ W' ≤ W') ha'
  refine orderAt_eq _ ⟨V ⊓ V', tmul (L.res inf_le_left e) (M.res inf_le_right e'), ⟨hxV, hxV'⟩,
    LanglandsStatement.isTrivializingSection_tmul (IsGenerator.res he inf_le_left)
      (IsGenerator.res he' inf_le_right), W ⊓ W', inf_le_left.trans hU, inf_le_inf hV hV',
      inferInstance, _, mul_ne_zero h₁ h₂, ?_, ?_⟩
  · refine (res_tmul _ _ _).trans (Eq.trans ?_ (congrArg _ (res_tmul _ _ _).symm))
    have e₁ := congrArg (L.res (inf_le_left : W ⊓ W' ≤ W)) hsa
    have e₂ := congrArg (M.res (inf_le_right : W ⊓ W' ≤ W')) hta
    simp only [res, map_smul, map_map_apply] at e₁ e₂ ⊢
    rw [e₁, e₂, smul_tmul_left, tmul_smul_right, smul_smul]
  · rw [map_mul, ord_mul ((map_ne_zero_iff _ (germToFunctionField_injective Y _)).2 h₁)
      ((map_ne_zero_iff _ (germToFunctionField_injective Y _)).2 h₂), germToFunctionField_map,
      germToFunctionField_map]

end Order

/-- On an integral Noetherian scheme over a field the degree is additive in tensor products. -/
theorem HasLineDegree.tensorObj [CompactSpace Y] {K : Type u} [Field K] {f : Y ⟶ Spec (.of K)}
    {d e : ℤ} (hL : L.HasLineDegree f d) (hM : M.HasLineDegree f e) :
    (Scheme.Modules.tensorObj L M).HasLineDegree f (d + e) := by
  obtain ⟨_, _, iL, hd⟩ := hL
  obtain ⟨_, _, iM, he⟩ := hM
  refine ⟨‹_›, ‹_›, iL.tensorObj iM, fun U s hs ↦ ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_ne_zero hs
  obtain ⟨V, hVU, hxV, l, hl⟩ := iL.exists_isTrivializingSection hx
  obtain ⟨W, hWV, hxW, m, hm⟩ := iM.exists_isTrivializingSection hxV
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hs' := (iL.tensorObj iM).map_ne_zero (hWV.trans hVU) hs
  obtain ⟨a, ha⟩ := (LanglandsStatement.isTrivializingSection_tmul (IsGenerator.res hl hWV) hm
    W le_rfl).2 ((Scheme.Modules.tensorObj L M).presheaf.map (homOfLE (hWV.trans hVU)).op s)
  replace ha : tmul (a • L.res hWV l) m =
      (Scheme.Modules.tensorObj L M).presheaf.map (homOfLE (hWV.trans hVU)).op s := by
    rw [← ha, smul_tmul_left]
    exact congrArg (a • ·) (res_self _).symm
  have hal : a • L.res hWV l ≠ 0 := fun h0 ↦ hs' (by
    rw [← ha, h0, tmul, TensorProduct.zero_tmul, map_zero])
  have hm₀ : m ≠ 0 := fun h0 ↦ hs' (by rw [← ha, h0, tmul, TensorProduct.tmul_zero, map_zero])
  have hfin := Checks.SectionDivisor.finite_support_orderAt iL hal
  have hfin' := Checks.SectionDivisor.finite_support_orderAt iM hm₀
  rw [← hd W _ hal, ← he W m hm₀, sectionDegree, sectionDegree, sectionDegree,
    ← finsum_add_distrib (hfin.subset (Function.support_mul_subset_left _ _))
      (hfin'.subset (Function.support_mul_subset_left _ _))]
  refine finsum_congr fun y ↦ ?_
  rw [← add_mul, ← iL.orderAt_tmul iM hal hm₀, ha, (iL.tensorObj iM).orderAt_map _ hs]

end AlgebraicGeometry.Scheme.Modules
