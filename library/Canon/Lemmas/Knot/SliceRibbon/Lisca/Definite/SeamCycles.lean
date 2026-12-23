/-
The two-cycles of two four-manifolds glued along a seam with finite first homology.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.CutCover
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.Duality.RelativeRationalClasses

/-!
# The two-cycles of a gluing

A manifold glued from two pieces along a seam in which every one-cycle has a multiple that bounds
has, rationally, no two-cycles other than those of the pieces: an integral cocycle of degree two
which is zero on the cycles of both pieces is zero on all cycles.

## Main results

* `AlgebraicTopology.mem_coboundariesOn_union_of_forall_cycle`.
* `Knot.CassonGordon.SeamGluing.linearCombination_eq_zero_of_forall_copy`.
-/

open scoped Manifold unitInterval
open Set Function Topology AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A cocycle of degree two which is exact on two open sets is exact on their union if the
cocycles of degree one of the intersection vanish on its cycles. -/
theorem mem_coboundariesOn_union_of_forall_cycle {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    {φ : singularCochain X ℚ (1 + 1)} (hφ : φ ∈ cocyclesOn (A ∪ B) (1 + 1))
    (hφA : φ ∈ coboundariesOn A (1 + 1)) (hφB : φ ∈ coboundariesOn B (1 + 1))
    (h : ∀ θ ∈ cocyclesOn (A ∩ B) 1, ∀ c ∈ singularChainsIn X (A ∩ B) 1,
      singularChainBoundary X 1 c = 0 → Finsupp.linearCombination ℤ θ c = 0) :
    φ ∈ coboundariesOn (A ∪ B) (1 + 1) := by
  obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 hφA
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hφB
  refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hA hB hφ hα hβ
    (mem_coboundariesOn_of_forall_linearCombination_eq_zero (h _ (mem_cocyclesOn.2 ?_)))
  have h1 := (hβ.mono (S := B) inter_subset_right).sub (hα.mono (T := A ∩ B) inter_subset_left)
  rwa [sub_sub_sub_cancel_left, ← map_sub] at h1

/-- A cocycle of a band `β (T ×ˢ univ)` vanishes on its cycles when every cycle of the middle
space has a multiple which bounds. -/
theorem linearCombination_eq_zero_of_band {P : Type} [TopologicalSpace P] {β : C(ℝ × P, X)}
    (hβ : IsEmbedding β) {T : Set ℝ} (hT : Convex ℝ T) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {n : ℕ}
    (hP : ∀ c : singularChain P n, singularChainBoundary P n c = 0 →
      ∃ (k : ℤ) (d : singularChain P (n + 1)), k ≠ 0 ∧ singularChainBoundary P (n + 1) d = k • c)
    {θ : singularCochain X ℚ n} (hθ : θ ∈ cocyclesOn (β '' (T ×ˢ univ)) n) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X (β '' (T ×ˢ univ)) n) (hdc : singularChainBoundary X n c = 0) :
    Finsupp.linearCombination ℤ θ c = 0 := by
  have hc' : c ∈ singularChainsIn X
      (range (β.comp (subsetInclusion (T ×ˢ (univ : Set P))))) n := by
    rw [show range (β.comp (subsetInclusion (T ×ˢ (univ : Set P)))) = β '' (T ×ˢ univ) from
      (range_comp β Subtype.val).trans (by rw [Subtype.range_coe])]
    exact hc
  obtain ⟨c₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := β.comp (subsetInclusion (T ×ˢ (univ : Set P))))
    (hβ.comp IsEmbedding.subtypeVal) hc'
  have hc₀ : singularChainBoundary _ n c₀ = 0 := by
    refine singularChainPush_injective _
      (f := β.comp (subsetInclusion (T ×ˢ (univ : Set P)))) (hβ.comp IsEmbedding.subtypeVal).injective ?_
    rw [← singularChainBoundary_singularChainPush, hdc, map_zero]
  let p : C((T ×ˢ (univ : Set P) : Set (ℝ × P)), P) :=
    ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩
  let s : C(P, X) := β.comp ⟨fun v => (t₀, v), by fun_prop⟩
  let H : C(I × (T ×ˢ (univ : Set P) : Set (ℝ × P)), X) := β.comp
    ⟨fun q => ((1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ) * t₀, q.2.1.2), by fun_prop⟩
  have hH : ∀ q, H q ∈ β '' (T ×ˢ univ) := fun q => by
    refine ⟨((1 - (q.1 : ℝ)) * q.2.1.1 + (q.1 : ℝ) * t₀, q.2.1.2), ⟨?_, trivial⟩, rfl⟩
    exact hT q.2.2.1 ht₀ (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  have e1 : homotopySlice H 1 = s.comp p := ContinuousMap.ext fun x => congrArg β
    (Prod.ext (by show (1 - ((1 : I) : ℝ)) * x.1.1 + ((1 : I) : ℝ) * t₀ = t₀; simp) rfl)
  have e0 : homotopySlice H 0 = β.comp (subsetInclusion (T ×ˢ (univ : Set P))) :=
    ContinuousMap.ext fun x => congrArg β (Prod.ext
      (by show (1 - ((0 : I) : ℝ)) * x.1.1 + ((0 : I) : ℝ) * t₀ = x.1.1; simp) rfl)
  rw [← e0, ← linearCombination_singularChainPush_eq_of_homotopy H hH hθ hc₀, e1,
    singularChainPush_comp]
  obtain ⟨k, d, hk, hd⟩ := hP (singularChainPush n p c₀)
    (by rw [singularChainBoundary_singularChainPush, hc₀, map_zero])
  have hs : singularChainPush (n + 1) s d ∈ singularChainsIn X (β '' (T ×ˢ univ)) (n + 1) :=
    singularChainPush_mem_singularChainsIn_of_forall _ s (T := β '' (T ×ˢ univ))
      (fun v => ⟨(t₀, v), ⟨ht₀, trivial⟩, rfl⟩) d
  have h0 := (mem_cocyclesOn.1 hθ).linearCombination_eq_zero hs
  rw [linearCombination_singularCoboundary_eq, singularChainBoundary_singularChainPush, hd,
    map_zsmul, map_zsmul, zsmul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 hk)

end AlgebraicTopology

namespace Knot.CassonGordon.SeamGluing

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace N]
  {g : Fin 1 → C(N, W)} {g' : Fin 1 → C(N, W')} {X : Type} [TopologicalSpace X]
  (S : SeamGluing g g' X)

/-- **Two-cycles of a gluing.**  An integral cocycle which is zero on the cycles of the two pieces
is zero on all cycles, when the one-cycles of the seam have multiples which bound. -/
theorem linearCombination_eq_zero_of_forall_copy [CompactSpace W] [CompactSpace W'] [T2Space X]
    (hgr : range (fun x : Fin 1 × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin 1 × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      ∃ (k : ℤ) (d : singularChain N 2), k ≠ 0 ∧ singularChainBoundary N 2 d = k • c)
    {φ : singularCochain X ℤ (1 + 1)} (hφ : φ ∈ singularCocyclesB ℤ X ℤ (1 + 1))
    (hl : ∀ c : singularChain W (1 + 1), singularChainBoundary W (1 + 1) c = 0 →
      Finsupp.linearCombination ℤ φ (singularChainPush (1 + 1) (S.leftCopy 0) c) = 0)
    (hr : ∀ c : singularChain W' (1 + 1), singularChainBoundary W' (1 + 1) c = 0 →
      Finsupp.linearCombination ℤ φ (singularChainPush (1 + 1) (S.rightCopy 0) c) = 0)
    {c : singularChain X (1 + 1)} (hc : singularChainBoundary X (1 + 1) c = 0) :
    Finsupp.linearCombination ℤ φ c = 0 := by
  set ψ : singularCochain X ℚ (1 + 1) := (Int.castRingHom ℚ).toAddMonoidHom ∘ φ with hψdef
  have hval : ∀ d : singularChain X (1 + 1), Finsupp.linearCombination ℤ ψ d =
      (Finsupp.linearCombination ℤ φ d : ℚ) := fun d => linearCombination_comp_addMonoidHom _ φ d
  have hψ : ∀ T : Set X, ψ ∈ cocyclesOn T (1 + 1) := fun T => by
    rw [mem_cocyclesOn, hψdef, singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ,
      LinearMap.mem_ker.1 hφ]
    intro τ _
    simp
  -- the three open sets
  let ι : C(ℝ × N, ℝ × (Fin 1 × Fin 1 × N)) := ⟨fun p => (p.1, 0, 0, p.2), by fun_prop⟩
  let β : C(ℝ × N, X) := S.collar.comp ι
  have hι : IsEmbedding ι := IsEmbedding.of_leftInverse (f := fun p => (p.1, p.2.2.2))
    (fun _ => rfl) (by fun_prop) ι.continuous
  have hβ : IsEmbedding β := S.isOpenEmbedding_collar.isEmbedding.comp hι
  have hιs : ∀ p, ι (p.1, p.2.2.2) = p := fun p =>
    Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl))
  have himg : ∀ T : Set ℝ, β '' (T ×ˢ univ) = S.collar '' (T ×ˢ univ) := fun T => by
    refine Subset.antisymm (fun x ⟨p, hp, hx⟩ => ⟨ι p, ⟨hp.1, trivial⟩, hx⟩) ?_
    rintro x ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2.2.2), ⟨hp.1, trivial⟩, congrArg S.collar (hιs p)⟩
  set A : Set X := (range S.right)ᶜ
  set B : Set X := (range S.left)ᶜ
  set M : Set X := S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ)
  have hA : IsOpen A := (isCompact_range S.right.continuous).isClosed.isOpen_compl
  have hB : IsOpen B := (isCompact_range S.left.continuous).isClosed.isOpen_compl
  have hM : IsOpen M := S.isOpenEmbedding_collar.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  have hAl : A ⊆ range (S.leftCopy 0) := fun x hx => by
    obtain ⟨⟨i, w⟩, rfl⟩ := (S.range_union.ge (mem_univ x)).resolve_right hx
    exact ⟨w, congrArg S.left (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  have hBr : B ⊆ range (S.rightCopy 0) := fun x hx => by
    obtain ⟨⟨j, w⟩, rfl⟩ := (S.range_union.ge (mem_univ x)).resolve_left hx
    exact ⟨w, congrArg S.right (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  -- cycles in the range of a piece
  have hpiece : ∀ {V : Type} [TopologicalSpace V] {j : C(V, X)}, IsEmbedding j →
      (∀ d : singularChain V (1 + 1), singularChainBoundary V (1 + 1) d = 0 →
        Finsupp.linearCombination ℤ φ (singularChainPush (1 + 1) j d) = 0) →
      ∀ z ∈ singularChainsIn X (range j) (1 + 1), singularChainBoundary X (1 + 1) z = 0 →
        Finsupp.linearCombination ℤ ψ z = 0 := fun {V} _ {j} hj h z hz hdz => by
    obtain ⟨d, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hj hz
    rw [hval, h d (singularChainPush_injective _ hj.injective
      (by rw [← singularChainBoundary_singularChainPush, hdz, map_zero])), Int.cast_zero]
  have hψA : ψ ∈ coboundariesOn A (1 + 1) :=
    mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hdz =>
      hpiece (S.isEmbedding_leftCopy 0) hl z (singularChainsIn_mono hAl _ hz) hdz
  have hψB : ψ ∈ coboundariesOn B (1 + 1) :=
    mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hdz =>
      hpiece (S.isEmbedding_rightCopy 0) hr z (singularChainsIn_mono hBr _ hz) hdz
  -- the band slides into the first piece
  have hψM : ψ ∈ coboundariesOn M (1 + 1) := by
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hdz => ?_
    obtain ⟨H, hH0, hH1⟩ := S.exists_homotopy_collar_slide
    obtain ⟨z₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
      (f := subsetInclusion M) IsEmbedding.subtypeVal (by
        rw [show range (subsetInclusion M) = M from Subtype.range_coe]; exact hz)
    have hz₀ : singularChainBoundary _ (1 + 1) z₀ = 0 := singularChainPush_injective _
      (f := subsetInclusion M) Subtype.val_injective
      (by rw [← singularChainBoundary_singularChainPush, hdz, map_zero])
    let H' : C(I × M, X) := H.comp ((ContinuousMap.id I).prodMap (subsetInclusion M))
    rw [← show homotopySlice H' 0 = subsetInclusion M from ContinuousMap.ext fun x => hH0 x,
      ← linearCombination_singularChainPush_eq_of_homotopy H' (fun _ => mem_univ _) (hψ univ) hz₀]
    refine hpiece (S.isEmbedding_leftCopy 0) hl _
      (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) z₀)
      (by rw [singularChainBoundary_singularChainPush, hz₀, map_zero])
    obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 (hH1 _ x.2)
    exact ⟨w, by rw [Subsingleton.elim (0 : Fin 1) i]; exact hw⟩
  -- the two intersections
  have hAM : A ∩ M = β '' (Ioo (-1 : ℝ) 0 ×ˢ univ) := by
    rw [himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨⟨hp.1.1, not_le.1 fun h => hx ((S.collar_mem_range_right_iff hgr p.1 p.2).2 h)⟩,
        trivial⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨fun h => (not_le.2 hp.1.2) ((S.collar_mem_range_right_iff hgr p.1 p.2).1 h),
        p, ⟨⟨hp.1.1, hp.1.2.trans one_pos⟩, trivial⟩, rfl⟩
  have hABM : (A ∪ M) ∩ B = β '' (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    rw [himg]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx | ⟨p, hp, rfl⟩, hxB⟩
      · exact absurd (S.range_union.ge (mem_univ x)) (fun h => h.elim hxB hx)
      · exact ⟨p, ⟨⟨not_le.1 fun h => hxB ((S.collar_mem_range_left_iff hgr' p.1 p.2).2 h),
          hp.1.2⟩, trivial⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨Or.inr ⟨p, ⟨⟨neg_one_lt_zero.trans hp.1.1, hp.1.2⟩, trivial⟩, rfl⟩,
        fun h => (not_le.2 hp.1.1) ((S.collar_mem_range_left_iff hgr' p.1 p.2).1 h)⟩
  have hcov : A ∪ M ∪ B = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hr' : x ∈ range S.right
    · by_cases hl' : x ∈ range S.left
      · obtain ⟨⟨i, w⟩, rfl⟩ := hl'
        obtain ⟨⟨j, y⟩, hy⟩ := hr'
        obtain ⟨v, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hy.symm
        exact Or.inl (Or.inr ⟨(0, (i, j, v)), ⟨⟨by norm_num, by norm_num⟩, trivial⟩,
          S.collar_zero _⟩)
      · exact Or.inr hl'
    · exact Or.inl (Or.inl hr')
  have hband : ∀ {T : Set ℝ} {t₀ : ℝ}, Convex ℝ T → t₀ ∈ T →
      ∀ θ ∈ cocyclesOn (β '' (T ×ˢ univ)) 1,
        ∀ d ∈ singularChainsIn X (β '' (T ×ˢ univ)) 1, singularChainBoundary X 1 d = 0 →
          Finsupp.linearCombination ℤ θ d = 0 :=
    fun hT ht θ hθ d hd hdd => linearCombination_eq_zero_of_band hβ hT ht hN hθ hd hdd
  have hAM' : ψ ∈ coboundariesOn (A ∪ M) (1 + 1) :=
    mem_coboundariesOn_union_of_forall_cycle hA hM (hψ _) hψA hψM (by
      rw [hAM]
      exact hband (t₀ := -(1 / 2)) (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩)
  have hall : ψ ∈ coboundariesOn (A ∪ M ∪ B) (1 + 1) :=
    mem_coboundariesOn_union_of_forall_cycle (hA.union hM) hB (hψ _) hAM' hψB (by
      rw [hABM]
      exact hband (t₀ := 1 / 2) (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩)
  rw [hcov] at hall
  exact Int.cast_eq_zero.1 ((hval c).symm.trans (linearCombination_eq_zero_of_mem_coboundariesOn
    hall ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc))

end Knot.CassonGordon.SeamGluing
