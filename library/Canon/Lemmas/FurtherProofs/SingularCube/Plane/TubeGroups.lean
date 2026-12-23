/-
Tubes from marked points of curves in a plane act on the groups of the links over these curves.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.AroundCircle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Birth
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.FirstCircle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.LocalTubes

/-!
# The groups of links over curves, with tubes

Tubes from the marked points of curves in a plane to a link over the plane act on the groups of the
links over these curves.

## Main definition

* `FurtherProofs.SingularCube.PlaneTubes.planeGroups`
-/

open Set Filter Function Manifold Metric Jordan
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube.PlaneTubes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {U L₀ K : Set Y} {T : LinkGroups U L₀}
  {κ : ℂ × ℝ → Y} {o : ℂ → ℝ} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*}
  {V S : X → Set ℂ} (𝒯 : PlaneTubes T part K κ V S) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)

open Classical in
/-- **The groups of links over curves in a plane**, with the tubes from their marked points. -/
def planeGroups [Finite X] (hp : T.IsGrading part) : PlaneGroups o V S where
  Group Z := T.Group (planeLink κ K Z)
  IsMap Z Z' m := AreInOrder o Z Z Z' ∧ T.IsGrowth κ (planeLink κ K Z) (planeLink κ K Z') m
  areInOrder h := h.1
  exists_isMap h := (𝒯.exists_isGrowth ho h).imp fun m hm => ⟨h, hm⟩
  exists_eq_smul h := h.2.exists_eq_smul_self
  exists_apply_eq h h₁ h₂ h₃ := by
    obtain ⟨f₁, f₂, f₃, h₁', h₂', h₃', rfl, rfl, rfl, h⟩ := h
    have hκ := 𝒯.isChartOff
    exact LinkGroups.IsGrowth.exists_apply_eq hκ (isChange_planeLink hκ.injective 𝒯.disjoint h₁' h₂')
      (isChange_planeLink hκ.injective 𝒯.disjoint h₂' h₃') h h₁.2 h₂.2 h₃.2
  exists_comm h h₁ h₁' h₂ h₂' := 𝒯.exists_growth_comm ho h h₁.2 h₁'.2 h₂.2 h₂'.2
  point x Z := if (∃ f, IsPicture o f ∧ f ⁻¹' {0} = Z) ∧ Z ∩ V x = S x then 𝒯.tube x _ else 0
  map_point {x Z Z' m} h hx hx' a := by
    obtain ⟨⟨f₁, -, f₃, h₁, -, h₃, h₁', -, h₃', -⟩, hm⟩ := id h
    rw [if_pos ⟨⟨f₁, h₁, h₁'⟩, hx⟩, if_pos ⟨⟨f₃, h₃, h₃'⟩, hx'⟩]
    exact 𝒯.map_tube ho h.1 hm hx hx' a
  exists_point_comm x y Z := by
    by_cases hx : (∃ f, IsPicture o f ∧ f ⁻¹' {0} = Z) ∧ Z ∩ V x = S x
    · by_cases hy : (∃ f, IsPicture o f ∧ f ⁻¹' {0} = Z) ∧ Z ∩ V y = S y
      · rw [if_pos hx, if_pos hy]
        obtain ⟨⟨f, hf, hfZ⟩, hx⟩ := hx
        exact 𝒯.exists_tube_comm ho hf hfZ hx hy.2
      · exact ⟨1, fun a => by simp [if_neg hy]⟩
    · exact ⟨1, fun a => by simp [if_neg hx]⟩
  exists_death_point_birth {Z C b d x} hC hCZ hb hd hx hxV := by
    obtain ⟨⟨_, -, f, -, -, hf, -, -, hf', -⟩, hb'⟩ := id hb
    rw [if_pos ⟨⟨f, hf, hf'⟩, hxV⟩]
    exact (𝒯.exists_death_tube_birth ho hC hCZ hb.1 hb' hd.2 hx hxV).1
  death_birth {f C b d x y} hf h0 hC hCf hb hd hx hxV hy hyV a := by
    obtain ⟨⟨_, -, g, -, -, hg, -, -, hg', -⟩, hb'⟩ := id hb
    rw [if_pos ⟨⟨g, hg, hg'⟩, hxV⟩, if_pos ⟨⟨g, hg, hg'⟩, hyV⟩]
    exact 𝒯.death_birth ho hp hf h0 hC hCf hb.1 hb' hd.2 hx hxV hy hyV a
  exists_around {Z C C' b'} hC hC' hCC' hZ hb' h := by
    obtain ⟨m, h1, h2, h3⟩ := 𝒯.exists_around ho hC hC' hCC' hZ h hb'.1 hb'.2
    refine ⟨m, fun b b₁ hb hb₁ => h1 b b₁ hb.2 hb₁.2, fun d d₁ hd hd₁ => h2 d d₁ hd.2 hd₁.2,
      fun x hx hxV a => ?_⟩
    obtain ⟨k, -, f, hk, -, hf, rfl, -, hfZ, -⟩ := h
    obtain ⟨_, -, f', -, -, hf', -, -, hfZ', -⟩ := hb'.1
    have hx' : (k ⁻¹' {0} ∪ C) ∩ V x = S x :=
      subset_antisymm (fun y hy => hxV.subset ⟨hy.1.imp_left .inl, hy.2⟩)
        fun y hy => ⟨.inr (hx hy), (hxV.superset hy).2⟩
    -- the three circles are zeros of one function
    obtain ⟨y, hy⟩ := hC.nonempty
    have hCi : cell C ⊆ inside C' := hC'.cell_subset_inside_of_mem hC
      ((disjoint_inside C').mono_left hCC') hy (.inl (hCC' hy))
    have hCk : Disjoint (cell C) (k ⁻¹' {0}) := hZ.mono_left (hCi.trans (inside_subset_cell C'))
    obtain ⟨g, hg, hgZ, -⟩ := hf'.exists_birth hf (C := C)
      ⟨hC, hfZ ▸ subset_union_right, by
        rw [hfZ, union_sdiff_right, (hCk.mono_left (subset_cell C)).symm.sdiff_eq_left]
        exact isClosed_singleton.preimage hk.contDiff.continuous⟩
      (by
        rw [hfZ, disjoint_union_right]
        exact ⟨hCk.mono_left (inside_subset_cell C), disjoint_inside C⟩)
      (by
        rw [hfZ', disjoint_union_right]
        exact ⟨hCk, (disjoint_inside C').mono_left hCi⟩)
    rw [if_pos ⟨⟨f, hf, hfZ⟩, hx'⟩, if_pos ⟨⟨g, hg, hgZ.trans (by rw [hfZ'])⟩, hxV⟩]
    exact h3 x hx hxV a
  nonempty_equiv {f} hf h0 := by
    obtain ⟨e⟩ := 𝒯.nonempty_equiv ho hf
    have : IsEmpty {C // IsCircleOf (f ⁻¹' {0}) C} := ⟨fun C => h0 C C.2⟩
    exact ⟨e.trans (AddEquiv.funUnique _ _)⟩
  exists_closure_eq_top {f} hf := by
    obtain ⟨e⟩ := 𝒯.nonempty_equiv ho hf
    have := hf.finite
    have : Fintype {C // IsCircleOf (f ⁻¹' {0}) C} := Set.Finite.fintype hf.finite
    refine ⟨Finset.univ.image fun l => e.symm (Pi.single l 1), ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card,
        ← Nat.card_coe_set_eq]
      exact le_rfl
    · rw [eq_top_iff]
      intro a _
      obtain ⟨b, rfl⟩ := e.symm.surjective a
      rw [← Finset.univ_sum_single b, map_sum]
      refine sum_mem fun l _ => ?_
      rw [← mul_one (b l), ← smul_eq_mul, Pi.single_smul, map_zsmul]
      exact zsmul_mem (AddSubgroup.subset_closure (by simp)) _

end FurtherProofs.SingularCube.PlaneTubes
