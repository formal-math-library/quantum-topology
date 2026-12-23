/-
Relative classes of one piece of a gluing, extended over the glued manifold.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCocycle
import Canon.Lemmas.Duality.CupPairing

/-!
# Classes of a gluing from relative classes of a piece

An integral cocycle of the second piece of a gluing which vanishes on the boundary is the
restriction of a cocycle of the glued manifold whose cup products with cocycles are evaluated
in that piece.

## Main results

* `Knot.CassonGordon.SeamGluing.exists_cocycle_extending`.
-/

open scoped Manifold
open Set Function Topology AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon.SeamGluing

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace N]
  {g : Fin 1 → C(N, W)} {g' : Fin 1 → C(N, W')} {X : Type} [TopologicalSpace X]
  (S : SeamGluing g g' X)

/-- **Extending a relative cocycle of a piece.**  On the glued chain the products with the
extension are those in the piece, with the opposite sign. -/
theorem exists_cocycle_extending [CompactSpace W] [CompactSpace W'] [T2Space X]
    (hgr : range (fun x : Fin 1 × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin 1 × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    {zN : singularChain N 3} {z b : singularChain W 4} {z' b' : singularChain W' 4}
    (hzb : singularChainBoundary W 4 z =
      singularChainPush 3 (g 0) zN + singularChainBoundary W 4 b)
    (hb' : b' ∈ singularChainsIn W' ((𝓡∂ 4).boundary W') 4)
    {α : singularCochain W' ℤ (1 + 1)} (hα : α ∈ singularCocyclesB ℤ W' ℤ (1 + 1))
    (hαS : IsVanishingOn α ((𝓡∂ 4).boundary W')) :
    ∃ E ∈ singularCocyclesB ℤ X ℤ (1 + 1),
      singularCochainMap ℤ ℤ (1 + 1) (S.rightCopy 0) E = α ∧
      ∀ φ ∈ singularCocyclesB ℤ X ℤ (1 + 1),
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ E)
          (singularChainPush 4 (S.leftCopy 0) (z - b) -
            singularChainPush 4 (S.rightCopy 0) (z' - b')) =
        -Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4
          (singularCochainMap ℤ ℤ (1 + 1) (S.rightCopy 0) φ) α) z' := by
  classical
  let flip : C(ℝ × (Fin 1 × Fin 1 × N), X) := S.collar.comp ⟨fun p => (-p.1, p.2), by fun_prop⟩
  let gB : C(Fin 1 × Fin 1 × N, W') := (g' 0).comp ⟨fun v => v.2.2, by fun_prop⟩
  have hflip : range flip = range S.collar := by
    refine Subset.antisymm (fun x ⟨p, hp⟩ => ⟨_, hp⟩) fun x ⟨p, hp⟩ => ⟨(-p.1, p.2), ?_⟩
    show S.collar (- -p.1, p.2) = x
    rw [neg_neg]
    exact hp
  set A : Set X := range S.right ∪ range flip with hAdef
  set B : Set X := (range S.right)ᶜ
  obtain ⟨ρ, hρ, hρc⟩ := exists_retraction_of_collar_forall_nonneg S.injective_right (β := flip)
    (S.isOpenEmbedding_collar.isEmbedding.comp
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl _)).isEmbedding)
    (q := (⟨fun v => v.2.1, by fun_prop⟩ : C(Fin 1 × Fin 1 × N, Fin 1)).prodMk gB)
    (fun v => by
      show S.collar (-0, v) = _
      rw [neg_zero, S.collar_zero_right v, Subsingleton.elim v.1 0]
      rfl)
    (isCompact_range S.left.continuous).isClosed
    (fun p ⟨q', hq⟩ => by
      obtain ⟨w, -, hw⟩ := (S.left_eq_right_iff _ _ _ _).1 hq
      refine ⟨(q'.1, p.1, w), ?_⟩
      show _ = S.collar (-0, _)
      rw [neg_zero, S.collar_zero_right]
      exact congrArg S.right (Prod.ext rfl hw))
    (fun t v => (S.collar_mem_range_left_iff hgr' (-t) v).trans neg_nonpos)
    (fun t ht v => (S.collar_mem_range_right_iff hgr (-t) v).2 (neg_nonneg.2 ht.le))
  let π : C(A, W') := (⟨Prod.snd, continuous_snd⟩ : C(Fin 1 × W', W')).comp ρ
  -- outside the piece the retraction goes to the boundary
  have hout : ∀ x : A, (x : X) ∈ range S.left → π x ∈ (𝓡∂ 4).boundary W' := by
    rintro ⟨x, hx | ⟨⟨t, v⟩, rfl⟩⟩ hl
    · obtain ⟨⟨j, y⟩, rfl⟩ := hx
      obtain ⟨⟨i, w⟩, hw⟩ := hl
      obtain ⟨u, -, rfl⟩ := (S.left_eq_right_iff _ _ _ _).1 hw
      show (ρ _).2 ∈ _
      rw [hρ (j, g' i u)]
      exact hgr' ▸ mem_range_self (i, u)
    · show (ρ _).2 ∈ _
      rw [hρc t (neg_nonpos.1 ((S.collar_mem_range_left_iff hgr' (-t) v).1 hl)) v]
      exact hgr' ▸ mem_range_self (0, v.2.2)
  have hBl : B ⊆ range S.left := fun x hx =>
    (S.range_union.ge (mem_univ x)).resolve_right hx
  set αA : singularCochain X ℤ (1 + 1) :=
    extendByZero A (singularCocycleMap ℤ ℤ (1 + 1) π ⟨α, hα⟩).1 with hαA
  have hdA : IsVanishingOn (singularCoboundary ℤ X ℤ (1 + 1) αA) A := by
    rw [isVanishingOn_iff_comp_singularSimplexMap]
    intro τ
    have h1 : singularCochainMap ℤ ℤ (1 + 1) (subsetInclusion A) αA =
        (singularCocycleMap ℤ ℤ (1 + 1) π ⟨α, hα⟩).1 := funext fun e => by
      rw [singularCochainMap_apply]
      exact extendByZero_singularSimplexMap _ e
    have h2 := congrFun (singularCochainMap_singularCoboundary ℤ ℤ (1 + 1) (subsetInclusion A)
      αA) τ
    simp only [h1, LinearMap.mem_ker.1 (singularCocycleMap ℤ ℤ (1 + 1) π ⟨α, hα⟩).2,
      singularCochainMap_apply] at h2
    exact h2
  have hαv : ∀ {T : Set X}, T ⊆ range S.left → T ⊆ A → IsVanishingOn αA T := fun hT hTA σ hσ => by
    rw [hαA, extendByZero_apply_of_mem _ _ fun t => hTA (hσ t), coe_singularCocycleMap,
      singularCochainMap_apply]
    refine hαS _ fun t => ?_
    rw [toMap_singularSimplexMap]
    exact hout _ (by rw [toMap_restrictSimplex]; exact hT (hσ t))
  have hAB : A ∪ B = univ :=
    eq_univ_of_forall fun x => (em (x ∈ range S.right)).imp Or.inl id
  have hAo : IsOpen A := by
    rw [hAdef, hflip]
    exact S.isOpen_right_union_collar
  have hBo : IsOpen B := (isCompact_range S.right.continuous).isClosed.isOpen_compl
  obtain ⟨E, hE, hEA, hEB⟩ := exists_cocycle_of_isOpen_union hAo hBo hAB (β := 0) hdA
    (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (by rw [sub_zero]; exact hαv (inter_subset_right.trans hBl) inter_subset_left)
  rw [sub_zero] at hEB
  -- on the piece the extension is the given cocycle
  have hR : singularCochainMap ℤ ℤ (1 + 1) (S.rightCopy 0) E = α := funext fun e => by
    have hm : ∀ t, toMap (singularSimplexMap (1 + 1) (S.rightCopy 0) e) t ∈ A := fun t => by
      rw [toMap_singularSimplexMap]
      exact Or.inl ⟨(0, toMap e t), rfl⟩
    rw [singularCochainMap_apply, sub_eq_zero.1 (hEA _ hm), hαA,
      extendByZero_apply_of_mem _ _ hm, coe_singularCocycleMap, singularCochainMap_apply]
    refine congrArg α (ext_toMap fun s => ?_)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
    refine (congrArg (fun x => (ρ x).2) (Subtype.ext ?_)).trans
      (congrArg Prod.snd (hρ (0, toMap e s)))
    rw [toMap_restrictSimplex, toMap_singularSimplexMap]
    rfl
  -- on the other piece it is exact relative to the boundary
  set a := S.leftCopy 0
  set D := singularCochainMap ℤ ℤ (1 + 1) a E
  have hDd : singularCoboundary ℤ W ℤ (1 + 1) D = 0 := by
    rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hE, map_zero]
  have hDB : IsVanishingOn D (a ⁻¹' B) := hEB.singularCochainMap ℤ a
  have hDA : IsVanishingOn D (a ⁻¹' A) := fun σ hσ => by
    have hm : ∀ t, toMap (singularSimplexMap (1 + 1) a σ) t ∈ range S.left ∩ A := fun t => by
      rw [toMap_singularSimplexMap]
      exact ⟨⟨(0, toMap σ t), rfl⟩, hσ t⟩
    show E _ = 0
    rw [sub_eq_zero.1 (hEA _ fun t => (hm t).2)]
    exact hαv inter_subset_left inter_subset_right _ hm
  obtain ⟨ζ, hζA, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℤ)
    (hAo.preimage a.continuous) (hBo.preimage a.continuous) D hDA hDB
    (by rw [hDd]; exact isVanishingOn_zero _ _)
  rw [← preimage_union, hAB, preimage_univ, isVanishingOn_univ_iff, sub_eq_zero] at hζ
  refine ⟨E, hE, hR, fun φ hφ => ?_⟩
  have hbA : singularChainBoundary W 4 (z - b) ∈ singularChainsIn W (a ⁻¹' A) 3 := by
    rw [map_sub, hzb, add_sub_cancel_right]
    have hseam : ∀ v, g 0 v ∈ a ⁻¹' A := fun v => Or.inl
      ⟨((0 : Fin 1), g' 0 v), ((S.left_eq_right_iff 0 _ 0 _).2 ⟨v, rfl, rfl⟩).symm⟩
    exact singularChainPush_mem_singularChainsIn_of_forall 3 (g 0) (T := a ⁻¹' A) hseam zN
  have h0 := linearCombination_cochainCupAux_boundary (R := ℤ) (LinearMap.mul ℤ ℤ)
    (p := 1 + 1) (q := 1) (N := 4) rfl (singularCochainMap ℤ ℤ (1 + 1) a φ) ζ (z - b)
  rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hφ, map_zero, ← hζ,
    map_zero, LinearMap.zero_apply, linearCombination_zero_cochain, zero_add,
    (hζA.cochainCupAux_right (LinearMap.mul ℤ ℤ) (1 + 1) _ _).linearCombination_eq_zero hbA] at h0
  rw [map_sub, ← linearCombination_singularCochainMap_eq (R := ℤ),
    ← linearCombination_singularCochainMap_eq (R := ℤ), singularCochainMap_cochainCupAux,
    singularCochainMap_cochainCupAux, hR, map_sub (Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4
        (singularCochainMap ℤ ℤ (1 + 1) (S.rightCopy 0) φ) α)) z' b',
    (hαS.cochainCupAux_right (LinearMap.mul ℤ ℤ) (1 + 1) _ _).linearCombination_eq_zero hb',
    sub_zero, sub_eq_neg_self]
  exact (smul_eq_zero.1 h0.symm).resolve_left (by norm_num)

end Knot.CassonGordon.SeamGluing
