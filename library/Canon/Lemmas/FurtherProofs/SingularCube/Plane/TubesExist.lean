/-
Columns over marked points of curves in a plane give tubes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes

/-!
# Tubes from columns

If tubes to a circle act on the groups of links, then columns from a plane to this circle give tubes
from the marked points of curves in the plane.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.HasTubes.exists_planeTubes`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [T2Space Y] {U L₀ K c : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {o : ℂ → ℝ}
  {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}

omit [T2Space Y] in
/-- The band in a column joins a curve in the plane with the link over it. -/
theorem IsColumn.isBand {V S : Set ℂ} {l : ℂ × ℝ → Y} (h : IsColumn U K κ V S l)
    (hκ : IsChartOff U κ) {Z : Set ℂ} (hZ : Z ∩ V = S) :
    IsBand U (planeLink κ K Z) (columnBand l) where
  toIsChartOff := by
    let g : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
      { toFun p := (p.1, p.1.re + p.2)
        invFun p := (p.1, p.2 - p.1.re)
        left_inv p := by simp
        right_inv p := by simp
        contMDiff_toFun := (contDiff_fst.prodMk
          ((Complex.reCLM.contDiff.comp contDiff_fst).add contDiff_snd)).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_snd.sub (Complex.reCLM.contDiff.comp contDiff_fst))).contMDiff }
    exact h.toIsChartOff.comp g.isLocalDiffeomorph g.injective
  mem_iff _ _ := h.columnBand_mem_iff hκ hZ

omit [T2Space Y] in
/-- The maps of a tube only depend on the link near it. -/
theorem LinkGroups.IsTubeAction.congr {β : ℂ × ℝ → Y} {O M M' : Set Y}
    {θ : ∀ L, T.Group L →+ T.Group L} (h : T.IsTubeAction part β O M θ)
    (hM : ∀ y ∈ O, y ∈ M ↔ y ∈ M') : T.IsTubeAction part β O M' θ where
  exists_isMap hL hLM := h.exists_isMap hL fun y hy => (hLM y hy).trans (hM y hy).symm
  map_apply hm hD := h.map_apply hm fun t ht y hy => (hD t ht y hy).trans (hM y hy).symm
  apply_mem_or := h.apply_mem_or.imp
    (fun h L hL hLM => h L hL fun y hy => (hLM y hy).trans (hM y hy).symm)
    fun ⟨k, h⟩ => ⟨k, fun L hL hLM => h L hL fun y hy => (hLM y hy).trans (hM y hy).symm⟩

/-- **Columns give tubes**, if tubes to the circle `c` act. -/
theorem LinkGroups.HasTubes.exists_planeTubes (hT : T.HasTubes part c) (hκ : IsChartOff U κ)
    (hK : IsLink U L₀ K) (hKκ : Disjoint K (range κ)) (hcK : c ⊆ K)
    {l : X → ℂ × ℝ → Y} (hl : ∀ x, IsColumn U K κ (V x) (S x) (l x))
    (hlc : ∀ x p, l x p ∈ K → l x p ∈ c)
    (hd : Pairwise fun x y => Disjoint (range (l x)) (range (l y))) {W : Set Y} (hW : IsOpen W)
    (hcW : c ⊆ W) (hWκ : ∀ p, κ p ∈ W → 0 < p.2) (hlW : ∀ x p, 0 < p.2 → l x p ∈ W)
    (hlκ : ∀ x p, p.2 ≤ 0 → ∃ v, ∃ h > -1, l x p = κ (v, h) ∧ l x (p.1, 0) = κ (v, 0))
    (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hS : ∀ x, ∃ f, IsPicture o f ∧ f ⁻¹' {0} ∩ V x = S x)
    (hN : ∀ {o f : ℂ → ℝ}, (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
      Nonempty (T.Group (planeLink κ K (f ⁻¹' {0})) ≃+
        (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) :
    ∃ 𝒯 : PlaneTubes T part K κ V S, 𝒯.column = l := by
  let place (x : X) : Set Y := W ∪ l x '' ((Ioo (-1) 1 ×ℂ Ioo (-5) 5) ×ˢ univ)
  have hp (x : X) {z : ℂ} {h : ℝ} (hz : κ (z, h) ∈ place x) (hh : h ≤ 0) : -1 < h ∧
      ∃ w ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5, l x (w, 0) = κ (z, 0) := by
    rcases hz with hz | ⟨p, ⟨hp, -⟩, hpz⟩
    · exact (hh.not_gt (hWκ _ hz)).elim
    · have h1 : p.2 ≤ 0 := not_lt.1 fun h1 => hh.not_gt (hWκ _ (hpz ▸ hlW x p h1))
      obtain ⟨v, h', hh', h2, h3⟩ := hlκ x p h1
      have h4 := hκ.injective (h2.symm.trans hpz)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h4
      exact ⟨hh', p.1, hp, h3⟩
  have hθ (x : X) :
      ∃ θ, T.IsTubeAction part (columnBand (l x)) (place x) (planeLink κ K (S x)) θ := by
    obtain ⟨f, hf, hfS⟩ := hS x
    have hO (y : Y) (hy : y ∈ place x) :
        y ∈ planeLink κ K (f ⁻¹' {0}) ↔ y ∈ planeLink κ K (S x) := by
      refine or_congr_right ⟨?_, fun ⟨z, hz, h⟩ => ⟨z, (hfS.superset hz).1, h⟩⟩
      rintro ⟨z, hz, rfl⟩
      obtain ⟨-, w, -, h1⟩ := hp x hy le_rfl
      obtain ⟨e, he, -, he'⟩ := (hl x).exists_eq
      have h2 := Prod.ext_iff.1 (hκ.injective ((he' w).symm.trans h1))
      exact ⟨z, hfS.subset ⟨hz, he.subset ⟨w, h2.1⟩⟩, rfl⟩
    have hB : columnBand (l x) '' (closure bandRegion ×ˢ Icc (-1 / 2) (1 / 2)) ⊆ place x := by
      rintro _ ⟨⟨z, n⟩, ⟨hz, hn⟩, rfl⟩
      rw [bandRegion, Complex.closure_reProdIm, closure_Ioo (by norm_num),
        closure_Ioo (by norm_num), Complex.mem_reProdIm] at hz
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
      rcases lt_or_ge 0 (z.re + n) with h5 | h5
      · exact .inl (hlW x _ h5)
      · refine .inr ⟨_, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, mem_univ _⟩, rfl⟩
        all_goals linarith [hn.1, hn.2]
    obtain ⟨e⟩ := hN ho hf
    obtain ⟨θ, h⟩ := hT _ (place x) _ (hκ.isLink_planeLink hK hKκ ho hf) (fun k hk => by
        obtain ⟨y, hy⟩ := hk (e.symm 1)
        have h1 := congrFun (congrArg e hy) fun _ => true
        rw [map_zsmul, e.apply_symm_apply] at h1
        exact .of_mul_eq_one _ h1)
      (hcK.trans subset_union_left) (hW.union ((hl x).isLocalDiffeomorph.isOpenMap _
        ((isOpen_Ioo.reProdIm isOpen_Ioo).prod isOpen_univ))) (hcW.trans subset_union_left) hB
        ((hl x).isBand hκ hfS) fun z _ =>
          ⟨fun h => (((hl x).mem_iff _).1 (hcK h)).1, fun h => hlc x _ (((hl x).mem_iff _).2
            ⟨h, (add_zero _).trans h⟩)⟩
    exact ⟨θ, h.congr hO⟩
  choose θ hθ using hθ
  exact ⟨{ isChartOff := hκ
           isLink := hK
           disjoint := hKκ
           column := l
           isColumn := hl
           disjoint_column := hd
           place := place
           mem_place := fun {x _ _} => hp x
           tube := θ
           isTubeAction := hθ
           nonempty_equiv := hN }, rfl⟩

end FurtherProofs.SingularCube
