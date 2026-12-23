/-
Isotopies keeping the sutures, replaced by isotopies fixing the boundary.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Germ
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Pushed

/-!
# Diffeomorphic diagrams give corresponding crossings one class

An isotopy of the manifold that keeps the sutures need not fix the boundary.  Near the boundary
the surface of a diagram is, after an isotopy fixing the boundary, the product of the sutures with
the depth, so the motion of the boundary can be undone there without moving the surface.  The
result fixes the boundary and carries the surface and the circles to the same places, so the
class of crossings follows diffeomorphisms of diagrams as soon as it depends on the curves only.

## Main results

* `FarFloer.Sutured.exists_isotopy_fixing_boundary`: the replaced isotopy.
* `FarFloer.Sutured.hasClassAt_image`: diffeomorphic diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured _root_.Sutured.Moves Manifold3
open Manifold (halfLineMk halfLineCoord halfLineMk_coord halfLineCoord_nonneg
  halfLineCoord_mk_of_nonneg contMDiff_halfLineCoord)

noncomputable section

namespace FarFloer.Sutured

attribute [local instance] _root_.Sutured.boundaryCharts _root_.Sutured.isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The coordinate of a side collar vanishes on the sutures only. -/
theorem coordinate_eq_zero_iff (C : SideCollar γ) (hT : γ.tori = ∅)
    (y : (𝓡∂ 3).boundary M) : C.coordinate y = 0 ↔ ∃ i, (y : M) ∈ range (γ.suture i) := by
  refine ⟨fun h => ?_, fun ⟨i, z, hz⟩ => ?_⟩
  · rcases C.coord_cases hT y with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨i, z, t, -, rfl, hct⟩
    · linarith
    · linarith
    · obtain rfl : t = 0 := hct.symm.trans h
      exact ⟨i, z, rfl⟩
  · rw [show y = γ.collarToBoundary i (z, 0) from Subtype.ext hz.symm, C.coordinate_collar,
      Profile.saturate_of_abs_le (by norm_num)]

/-- **An isotopy fixing the boundary.**  An isotopy that keeps the sutures can be changed to one
that fixes the boundary pointwise, carries the surface of a given diagram to the same sets and
moves the circles in the same way. -/
theorem exists_isotopy_fixing_boundary (D : BalancedDiagram γ)
    (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q)
    (hsut : ∀ τ i, H τ '' range (γ.suture i) = range (γ.suture i)) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => G a.1 a.2) ∧
      (∀ q, G 0 q = q) ∧ (∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, G τ q = q) ∧
      (∀ τ, G τ '' range D.inclusion = H τ '' range D.inclusion) ∧
      ∀ τ, ∀ z ∈ circleSet D.lower ∪ circleSet D.upper,
        G τ (D.inclusion z) = H τ (D.inclusion z) := by
  have hT := D.tori_eq_empty
  obtain ⟨C⟩ := exists_sideCollar hT
  have := SideCollar.compactSpace_boundary (M := M)
  rcases isEmpty_or_nonempty ((𝓡∂ 3).boundary M) with hB | hB
  · exact ⟨H, hH, h0, fun _ q hq => isEmptyElim (⟨q, hq⟩ : (𝓡∂ 3).boundary M), fun _ => rfl,
      fun _ _ _ => rfl⟩
  obtain ⟨A, ⟨K, -, -, hKb, σ, τ, hKS, -⟩, -, hev⟩ := exists_straightened_diagram C D
  -- a strip off the moved circles in which the surface is the middle of the collar
  set Ω : Set M := K 1 ∘ D.inclusion '' (circleSet D.lower ∪ circleSet D.upper) with hΩ
  have hΩc : IsCompact Ω :=
    (((isCompact_iUnion fun i => isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous)
      ).union (isCompact_iUnion fun i =>
        isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous)).image
      ((K 1).continuous.comp D.contMDiff.continuous)
  have hΩi : ∀ q ∈ Ω, q ∈ (𝓡∂ 3).interior M := by
    rintro _ ⟨z, -, rfl⟩
    exact apply_mem_interior (K 1) (hKb 1) (D.range_inclusion.subset (mem_range_self z)).1
  have hoff : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), q ∉ Ω :=
    hΩc.isClosed.isOpen_compl.mem_nhdsSet.2 fun q hq hqΩ =>
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint q).1 hq (hΩi q hqΩ)
  obtain ⟨δ, hδ, hstrip⟩ := C.exists_strip ((hev.mono fun q h => h.2).and hoff)
  set ε : ℝ := min δ 1 with hεdef
  have hε : 0 < ε := lt_min hδ one_pos
  -- the motion of the boundary and its inverses
  have hbd : ∀ (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (y : (𝓡∂ 3).boundary M),
      φ y ∈ (𝓡∂ 3).boundary M :=
    fun φ y => (Set.ext_iff.1 (φ.preimage_boundary (n := ∞) (by simp)) y.1).2 y.2
  have hres : ∀ φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, ContMDiff (𝓡 2) (𝓡 2) ∞
      fun y : (𝓡∂ 3).boundary M => (⟨φ y, hbd φ y⟩ : (𝓡∂ 3).boundary M) := fun φ y =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
      ((φ.contMDiff.comp contMDiff_boundary_subtypeVal) y)
  let g : ℝ → (𝓡∂ 3).boundary M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (𝓡∂ 3).boundary M := fun t =>
    { toFun := fun y => ⟨H t y, hbd (H t) y⟩
      invFun := fun y => ⟨(H t).symm y, hbd (H t).symm y⟩
      left_inv := fun y => Subtype.ext ((H t).symm_apply_apply y)
      right_inv := fun y => Subtype.ext ((H t).apply_symm_apply y)
      contMDiff_toFun := hres (H t)
      contMDiff_invFun := hres (H t).symm }
  have hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × (𝓡∂ 3).boundary M => g p.1 p.2 := fun p =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2
      ((hH.comp (contMDiff_fst.prodMk (contMDiff_boundary_subtypeVal.comp contMDiff_snd))) p)
  have hgi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × (𝓡∂ 3).boundary M => (g p.1).symm p.2 := fun p =>
    Manifold.contMDiffAt_symm_family hgs BoundarylessManifold.isInteriorPoint
  have hg0 : ∀ y, g 0 y = y := fun y => Subtype.ext (h0 y)
  have hg0' : ∀ y, (g 0).symm y = y := fun y => by
    conv_lhs => rw [← hg0 y]
    exact (g 0).symm_apply_apply y
  have hgz : ∀ t y, C.coordinate (g t y) = 0 ↔ C.coordinate y = 0 := fun t y => by
    rw [coordinate_eq_zero_iff C hT, coordinate_eq_zero_iff C hT]
    refine exists_congr fun i => ?_
    show H t y ∈ range (γ.suture i) ↔ _
    conv_lhs => rw [← hsut t i]
    exact (injective_diffeo_coe (H t)).mem_set_image
  -- the motion undone in the strip
  set ρ : EuclideanHalfSpace 1 → ℝ :=
    fun r => Real.smoothTransition (2 - 3 / ε * halfLineCoord r) with hρ
  have hρs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_halfLineCoord)
  have hρ0 : ρ (halfLineMk 0) = 1 := by
    simp only [hρ, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, sub_zero]
    exact Real.smoothTransition.one_of_one_le one_le_two
  have hρout : ∀ r, 2 * ε / 3 ≤ halfLineCoord r → ρ r = 0 := fun r hr => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  set Z : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
    (halfLineMk '' Icc 0 (2 * ε / 3)) ×ˢ univ with hZ
  have hZr : ∀ a ∈ Z, halfLineCoord a.1 < ε := by
    rintro ⟨r, y⟩ ⟨⟨t, ht, rfl⟩, -⟩
    show halfLineCoord (halfLineMk t) < ε
    rw [halfLineCoord_mk_of_nonneg ht.1]
    linarith [ht.2]
  have hsm : ∀ h : ℝ → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × (𝓡∂ 3).boundary M => h p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 2))) ((𝓡∂ 1).prod (𝓡 2)) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) =>
          (p.2.1, h (ρ p.2.1 * p.1) p.2.2) := fun h hh =>
    (contMDiff_fst.comp contMDiff_snd).prodMk (hh.comp
      (((hρs.comp (contMDiff_fst.comp contMDiff_snd)).mul contMDiff_fst).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 2)))
      (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) := prodChartedSpace _ _ _ _
  obtain ⟨N, hN, hN0, hNc, hNfix⟩ := Manifold.exists_diffeomorph_family_implant
    C.isOpenEmbedding.injective C.isLocalDiffeomorph (C := Z) (SideCollar.isCompact_slab _)
    (k := fun s a => (a.1, (g (ρ a.1 * s)).symm a.2))
    (l := fun s a => (a.1, g (ρ a.1 * s) a.2))
    (hsm (fun t x => (g t).symm x) hgi) (hsm (fun t x => g t x) hgs)
    (fun s a => Prod.ext rfl ((g _).symm_apply_apply _))
    (fun s a => Prod.ext rfl ((g _).apply_symm_apply _))
    (fun a => Prod.ext rfl (by rw [mul_zero, hg0']))
    (fun s a ha => Prod.ext rfl (by
      rw [hρout a.1 (le_of_not_gt fun hlt => ha
        (SideCollar.mem_slab hlt.le)), zero_mul, hg0']))
  have hNy : ∀ s (y : (𝓡∂ 3).boundary M), N s y = (H s).symm y := fun s y => by
    conv_lhs => rw [← C.apply_zero y, hNc]
    simp only [hρ0, one_mul]
    rw [C.apply_zero]
    rfl
  -- it keeps the straightened surface
  have hA : ∀ a ∈ Z, C.collar a ∈ range A.inclusion ↔
      0 < halfLineCoord a.1 ∧ C.coordinate a.2 = 0 := fun a ha => by
    have hr := hZr a ha
    have h2 : halfLineCoord a.1 ≤ 2 := by linarith [min_le_right δ 1]
    have hh := (hstrip _ ⟨a, hr.trans_le (min_le_left δ 1), rfl⟩).1
    rw [A.range_inclusion, mem_ofPred_eq, hh, C.coord_apply h2]
    refine and_congr_left fun _ => ⟨fun hi => ?_, fun hp => C.mem_interior a.1 a.2 hp⟩
    refine (halfLineCoord_nonneg _).lt_of_ne' fun he => ?_
    have hb := (C.depth_eq_zero_iff h2).1 (by rw [C.depth_apply h2, he])
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hi
  have hkeep : ∀ s q, N s q ∈ range A.inclusion ↔ q ∈ range A.inclusion := fun s q => by
    by_cases hq : q ∈ C.collar '' Z
    · obtain ⟨a, ha, rfl⟩ := hq
      rw [hNc, hA (a.1, (g (ρ a.1 * s)).symm a.2) ⟨ha.1, mem_univ _⟩, hA a ha]
      refine and_congr_right fun _ => ?_
      conv_rhs => rw [← (g (ρ a.1 * s)).apply_symm_apply a.2, hgz]
    · rw [hNfix s q hq]
  have hΩZ : ∀ q ∈ Ω, q ∉ C.collar '' Z := by
    rintro q hq ⟨a, ha, rfl⟩
    exact (hstrip _ ⟨a, (hZr a ha).trans_le (min_le_left δ 1), rfl⟩).2 hq
  refine ⟨fun t => (((K 1).trans (N t)).trans (K 1).symm).trans (H t), ?_,
    fun q => ?_, fun t q hq => ?_, fun t => ?_, fun t z hz => ?_⟩
  · exact hH.comp (contMDiff_fst.prodMk ((K 1).symm.contMDiff.comp
      (hN.comp (contMDiff_fst.prodMk ((K 1).contMDiff.comp contMDiff_snd)))))
  · show H 0 ((K 1).symm (N 0 (K 1 q))) = q
    rw [h0, hN0, (K 1).symm_apply_apply]
  · show H t ((K 1).symm (N t (K 1 q))) = q
    rw [hKb 1 q hq, hNy t ⟨q, hq⟩,
      symm_apply_of_mem_boundary (K 1) (hKb 1) (hbd (H t).symm ⟨q, hq⟩)]
    exact (H t).apply_symm_apply q
  · have hS : N t '' range A.inclusion = range A.inclusion := by
      refine Subset.antisymm (image_subset_iff.2 fun q hq => (hkeep t q).2 hq) fun q hq => ?_
      obtain ⟨p, rfl⟩ := surjective_diffeo_coe (N t) q
      exact mem_image_of_mem _ ((hkeep t p).1 hq)
    show (fun q => H t ((K 1).symm (N t (K 1 q)))) '' range D.inclusion = _
    rw [show (fun q => H t ((K 1).symm (N t (K 1 q)))) =
      H t ∘ (K 1).symm ∘ N t ∘ K 1 from rfl, image_comp, image_comp, image_comp, ← hKS, hS, hKS,
      ← image_comp (K 1).symm,
      show ((K 1).symm ∘ K 1 : M → M) = id from funext (K 1).symm_apply_apply, image_id]
  · show H t ((K 1).symm (N t (K 1 (D.inclusion z)))) = H t (D.inclusion z)
    rw [hNfix t _ (hΩZ (K 1 (D.inclusion z)) ⟨z, hz, rfl⟩), (K 1).symm_apply_apply]

/-- **Diffeomorphic diagrams give corresponding crossings one class**, once the class depends on
the curves only. -/
theorem hasClassAt_image {D D' : BalancedDiagram γ}
    (hR : ∀ E E' : BalancedDiagram γ, E.SameCurves E' → ∀ (P : Set M) (s : γ.Spinc),
      E.HasClassAt P s → E'.HasClassAt P s)
    (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q)
    (hsut : ∀ τ i, H τ '' range (γ.suture i) = range (γ.suture i))
    (hS : H 1 '' range D.inclusion = range D'.inclusion) (h : D'.size = D.size)
    (σ τ : Fin D.size ≃ Fin D.size)
    (hc : ∀ i, H 1 '' range (D.lowerInM i) = range (D'.lowerInM (Fin.cast h.symm (σ i))) ∧
      H 1 '' range (D.upperInM i) = range (D'.upperInM (Fin.cast h.symm (τ i))))
    {P : Set M} {s : γ.Spinc} (hs : D.HasClassAt P s) : D'.HasClassAt (H 1 '' P) s := by
  obtain ⟨G, hG, hG0, hGb, hGS, hGc⟩ := exists_isotopy_fixing_boundary D H hH h0 hsut
  have hsub : ∀ A ⊆ D.inclusion '' (circleSet D.lower ∪ circleSet D.upper),
      G 1 '' A = H 1 '' A := fun A hA => image_congr fun q hq => by
    obtain ⟨z, hz, rfl⟩ := hA hq
    exact hGc 1 z hz
  have hP : P ⊆ D.inclusion '' (circleSet D.lower ∪ circleSet D.upper) := by
    obtain ⟨x, p, hp, rfl, -⟩ := hs
    obtain ⟨π, -, hπ, -⟩ := D.exists_perm_mem_circles hp
    rintro _ ⟨k, rfl⟩
    exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨π k, hπ k⟩))
  have hcirc : ∀ (n : ℕ) (c : Fin n → Circle → D.Surface) (c' : Fin n → Circle → D'.Surface)
      (π : Fin n ≃ Fin n), (∀ i, range (c i) ⊆ circleSet D.lower ∪ circleSet D.upper) →
      (∀ i, H 1 '' range (D.inclusion ∘ c i) = range (D'.inclusion ∘ c' (π i))) →
      D'.inclusion '' circleSet c' = (G 1 ∘ D.inclusion) '' circleSet c := by
    intro n c c' π hsubc hcc
    simp only [circleSet, image_iUnion, ← range_comp]
    refine π.surjective.iUnion_comp (fun i => range (D'.inclusion ∘ c' i)) ▸ iUnion_congr
      fun i => ?_
    rw [← hcc i, comp_assoc, range_comp (G 1), hsub _ ?_]
    rw [range_comp]
    exact image_mono (hsubc i)
  have hsame : (D.pushforward (G 1) (hGb 1)
      (BalancedDiagram.preserves_of_isotopy G hG hG0)).SameCurves D' := by
    refine ⟨?_, ?_, ?_⟩
    · show range D'.inclusion = range (G 1 ∘ D.inclusion)
      rw [range_comp, hGS, hS]
    · refine Eq.trans ?_ (hcirc D.size D.lower (fun i => D'.lower (Fin.cast h.symm i)) σ
        (fun i => (subset_iUnion (fun i => range (D.lower i)) i).trans subset_union_left)
        fun i => (hc i).1)
      exact congrArg (D'.inclusion '' ·)
        ((Fin.castOrderIso h.symm).surjective.iUnion_comp fun i => range (D'.lower i)).symm
    · refine Eq.trans ?_ (hcirc D.size D.upper (fun i => D'.upper (Fin.cast h.symm i)) τ
        (fun i => (subset_iUnion (fun i => range (D.upper i)) i).trans subset_union_right)
        fun i => (hc i).2)
      exact congrArg (D'.inclusion '' ·)
        ((Fin.castOrderIso h.symm).surjective.iUnion_comp fun i => range (D'.upper i)).symm
  rw [← hsub P hP]
  exact hR _ _ hsame _ _ (hasClassAt_pushforward G hG hG0 hGb hs)

end FarFloer.Sutured

end
