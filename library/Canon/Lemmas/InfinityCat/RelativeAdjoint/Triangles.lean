import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalArrows

/-!
# Adjunctions over a base from relatively final vertical arrows

Let `q : N ⟶ S` be an inner fibration and `F : M ⟶ N`.  A section of the vertical arrows
`F m ⟶ n` over the objects `n` whose values are final over `N` gives a right adjoint of `F`
relative to `S`: the section is the right adjoint with its counit, and finality gives the unit
and both triangle identities, by homotopies over `S` (Lurie, *Higher algebra*, Proposition
7.3.2.6).  Dually, a section of the vertical arrows `n ⟶ G m` with initial values gives a left
adjoint of `G` relative to `S`.  The data are those from which an adjunction of sections is
obtained.

## Main results

* `InfinityCat.vertArrows.exists_unit_of_isFinalOver`: the relative right adjoint.
* `InfinityCat.vertArrows.exists_counit_of_isInitialOver`: the relative left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {M N S T : SSet.{u}}

/-- The interchange is natural in the base. -/
theorem whiskerRight_intervalSwap (f : M ⟶ N) :
    f ▷ Δ[1] ≫ intervalSwap N = intervalSwap M ≫ (Δ[1] : SSet.{u}) ◁ f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- An end of a cylinder on intervals, followed by the interchange on them. -/
theorem endIncl_whiskerLeft_intervalSwap (ε : Fin 2) (M : SSet.{u}) :
    endIncl ε (M ⊗ Δ[1]) ≫ (Δ[1] : SSet.{u}) ◁ intervalSwap M =
      intervalSwap M ≫ endIncl ε (Δ[1] ⊗ M) :=
  (endIncl_naturality ε (intervalSwap M)).symm

/-- A path in a square, as a map from a family of simplices. -/
noncomputable abbrev pathMap (M : SSet.{u}) (f g : T ⟶ Δ[1]) : M ⊗ T ⟶ Δ[1] ⊗ (M ⊗ Δ[1]) :=
  lift (snd M T ≫ f) (M ◁ g)

/-- Restriction of a path in a square. -/
theorem whiskerLeft_pathMap {T' : SSet.{u}} (d : T' ⟶ T) (f g : T ⟶ Δ[1]) :
    M ◁ d ≫ pathMap M f g = pathMap M (d ≫ f) (d ≫ g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp

/-- A path on a side at a constant first coordinate. -/
theorem pathMap_const_left (ε : Fin 2) :
    pathMap M (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 Δ[1]) = endIncl ε (M ⊗ Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [SSet.comp_const]

/-- A path on a side at a constant second coordinate. -/
theorem pathMap_const_zero :
    pathMap M (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      intervalSwap M ≫ (Δ[1] : SSet.{u}) ◁ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [SSet.comp_const]

/-- A path on a side at a constant second coordinate. -/
theorem pathMap_const_one :
    pathMap M (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
      intervalSwap M ≫ (Δ[1] : SSet.{u}) ◁ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [SSet.comp_const]

namespace vertArrows

variable {q : N ⟶ S}

section Final

variable {F : M ⟶ N}

/-- The counit of a section of vertical arrows. -/
noncomputable def counit (s : N ⟶ vertArrows q F (𝟙 N)) : N ⊗ Δ[1] ⟶ N :=
  intervalSwap N ≫ arrow s

/-- The counit starts at the composite with the source. -/
theorem ι₀_counit (s : N ⟶ vertArrows q F (𝟙 N)) :
    ι₀ ≫ counit s = (s ≫ π₀ q F (𝟙 N)) ≫ F := by
  rw [counit, ← Category.assoc, ι₀_intervalSwap, endIncl_zero_arrow, Category.assoc]

/-- The counit ends at the identity. -/
theorem ι₁_counit {s : N ⟶ vertArrows q F (𝟙 N)} (hs : s ≫ π₁ q F (𝟙 N) = 𝟙 N) :
    ι₁ ≫ counit s = 𝟙 N := by
  rw [counit, ← Category.assoc, ι₁_intervalSwap, endIncl_one_arrow, ← Category.assoc, hs,
    Category.id_comp]

/-- The source of a section of vertical arrows lies over the base. -/
theorem source_comp_proj {s : N ⟶ vertArrows q F (𝟙 N)} (hs : s ≫ π₁ q F (𝟙 N) = 𝟙 N) :
    (s ≫ π₀ q F (𝟙 N)) ≫ F ≫ q = q := by
  rw [Category.assoc, ← π₁_comp_proj, Category.id_comp, ← Category.assoc, hs, Category.id_comp]

/-- The counit lies over the base. -/
theorem counit_comp_proj {s : N ⟶ vertArrows q F (𝟙 N)} (hs : s ≫ π₁ q F (𝟙 N) = 𝟙 N) :
    counit s ≫ q = fst _ _ ≫ q := by
  rw [counit, Category.assoc, arrow_comp_proj, ← Category.assoc s, source_comp_proj hs,
    lift_snd_assoc]

/-- **The relative right adjoint.**  For a section of the vertical arrows `F m ⟶ n` with final
values, the source of the section is right adjoint to `F` over the base: there are a unit and
the prisms of both triangle identities, all over the base. -/
theorem exists_unit_of_isFinalOver [InnerFibration q] (s : N ⟶ vertArrows q F (𝟙 N))
    (hs : s ≫ π₁ q F (𝟙 N) = 𝟙 N)
    (hfin : ∀ n, IsFinalOver (π₁ q F (𝟙 N)) (s.app _ n)) :
    ∃ η : M ⊗ Δ[1] ⟶ M, ι₀ ≫ η = 𝟙 M ∧ ι₁ ≫ η = F ≫ s ≫ π₀ q F (𝟙 N) ∧
      η ≫ F ≫ q = fst _ _ ≫ F ≫ q ∧
      (∃ σ : M ⊗ Δ[2] ⟶ N, σ ≫ q = fst _ _ ≫ F ≫ q ∧ M ◁ stdSimplex.δ 2 ≫ σ = η ≫ F ∧
        M ◁ stdSimplex.δ 0 ≫ σ = F ▷ Δ[1] ≫ counit s ∧
        M ◁ stdSimplex.δ 1 ≫ σ = fst _ _ ≫ F) ∧
      ∃ τ : N ⊗ Δ[2] ⟶ M, τ ≫ F ≫ q = fst _ _ ≫ q ∧
        N ◁ stdSimplex.δ 2 ≫ τ = (s ≫ π₀ q F (𝟙 N)) ▷ Δ[1] ≫ η ∧
        N ◁ stdSimplex.δ 0 ≫ τ = counit s ≫ s ≫ π₀ q F (𝟙 N) ∧
        N ◁ stdSimplex.δ 1 ≫ τ = fst _ _ ≫ s ≫ π₀ q F (𝟙 N) := by
  obtain ⟨a₁, a₀, b₁, b₀, d₁, d₀⟩ := δ_σ_comp.{u}
  let G := s ≫ π₀ q F (𝟙 N)
  obtain ⟨j, hj₀, hj₁, hja⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) (𝟙 M) F (snd _ _ ≫ F)
    (by simp) (by simp) (by simp)
  obtain ⟨h, hh₀, hh₁, hhπ⟩ := exists_homotopy_of_isFinalOver (π := π₁ q F (𝟙 N)) j (F ≫ s)
    (fst _ _ ≫ F) (by rw [hj₁, ι₀_fst_assoc])
    (by rw [Category.assoc, hs, ι₁_fst_assoc, Category.comp_id])
    (fun k => by rw [NatTrans.comp_app_apply]; exact hfin _)
  have hhq : h ≫ π₀ q F (𝟙 N) ≫ F ≫ q = fst _ _ ≫ F ≫ q := by
    rw [← π₁_comp_proj, Category.id_comp, reassoc_of% hhπ]
  refine ⟨h ≫ π₀ q F (𝟙 N), by rw [reassoc_of% hh₀, hj₀], by rw [reassoc_of% hh₁],
    by rw [Category.assoc, hhq], ?_, ?_⟩
  · -- the square of the unit, cut along its diagonal
    have hP : ∀ (f g : (Δ[2] : SSet.{u}) ⟶ Δ[1]),
        (pathMap M f g ≫ arrow h) ≫ q = fst _ _ ≫ F ≫ q := fun f g => by
      rw [Category.assoc, arrow_comp_proj, hhq, lift_snd_assoc, whiskerLeft_fst_assoc]
    refine Exists.elim (exists_triangle_of_homotopic (q := q) (x := F)
      (c := F ≫ q) (u := (h ≫ π₀ q F (𝟙 N)) ≫ F) (v := F ▷ Δ[1] ≫ counit s)
      (t := pathMap M (𝟙 _) (𝟙 _) ≫ arrow h)
      (by rw [ι₁_comp_assoc, ι₁_counit hs, Category.comp_id]) rfl
      (by rw [Category.assoc, counit_comp_proj hs, whiskerRight_fst_assoc])
      (pathMap M (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ arrow h)
      (pathMap M (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ arrow h) (hP _ _) (hP _ _) ?_ ?_ ?_ ?_ ?_ ?_)
      fun σ ⟨σ₂, σ₀, σ₁, hσ⟩ => ⟨σ, hσ, σ₂, σ₀, σ₁⟩
    · rw [← Category.assoc, whiskerLeft_pathMap, a₁, a₀, pathMap_const_left, endIncl_zero_arrow,
        Category.assoc]
    · rw [← Category.assoc, whiskerLeft_pathMap, b₁, b₀, pathMap_const_one, Category.assoc,
        ← arrow_comp, hh₁, arrow_comp, counit, ← Category.assoc, ← whiskerRight_intervalSwap,
        Category.assoc]
    · rw [← Category.assoc, whiskerLeft_pathMap, d₁, d₀]
    · rw [← Category.assoc, whiskerLeft_pathMap, a₁, a₀, pathMap_const_zero, Category.assoc,
        ← arrow_comp, hh₀, hja, lift_snd_assoc]
    · rw [← Category.assoc, whiskerLeft_pathMap, b₁, b₀, pathMap_const_left, endIncl_one_arrow,
        Category.comp_id, hhπ]
    · rw [← Category.assoc, whiskerLeft_pathMap, d₁, d₀]
  · -- the composite arrow, from the identity of `G` to the counit
    obtain ⟨E, hE₀, hE₁, hEa⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
      (fst _ _ ≫ G) (counit s)
      ((Δ[1] : SSet.{u}) ◁ intervalSwap N ≫ minCylinder N ≫ arrow s)
      (by
        rw [← Category.assoc, endIncl_whiskerLeft_intervalSwap, Category.assoc,
          reassoc_of% endIncl_zero_minCylinder, endIncl_zero_arrow, lift_snd_assoc]
        simp only [G, Category.assoc])
      (by
        rw [← Category.assoc, endIncl_whiskerLeft_intervalSwap, Category.assoc,
          reassoc_of% endIncl_one_minCylinder, Category.comp_id, counit])
      (by
        rw [Category.assoc (fst _ _), source_comp_proj hs]
        simp only [Category.assoc]
        rw [arrow_comp_proj, ← Category.assoc s, source_comp_proj hs,
          reassoc_of% minCylinder_snd, whiskerLeft_snd_assoc, lift_snd_assoc])
    have E₀ : ι₀ ≫ E = G ≫ j := by
      refine hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hE₀, ι₀_fst_assoc, Category.assoc, hj₀, Category.comp_id]
      · rw [Category.assoc, hE₁, ι₀_counit, Category.assoc G, hj₁]
      · rw [arrow_comp, arrow_comp, hEa, hja, whiskerLeft_snd_assoc, ← whiskerLeft_comp_assoc,
          ι₀_intervalSwap, reassoc_of% whiskerLeft_endIncl_zero_minCylinder, endIncl_zero_arrow]
        simp only [G, Category.assoc]
    have E₁ : ι₁ ≫ E = s := by
      refine hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hE₀, ι₁_fst_assoc]
      · rw [Category.assoc, hE₁, ι₁_counit hs, hs]
      · rw [arrow_comp, hEa, ← whiskerLeft_comp_assoc, ι₁_intervalSwap,
          reassoc_of% whiskerLeft_endIncl_one_minCylinder]
    refine Exists.elim (exists_prism_of_isFinalOver (π := π₁ q F (𝟙 N))
      (counit s ≫ s) E (G ▷ Δ[1] ≫ h) (N ◁ stdSimplex.σ 0 ≫ counit s) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      fun σ ⟨σ₂, σ₀, σ₁, hσ⟩ => ⟨σ ≫ π₀ q F (𝟙 N), ?_, ?_, ?_, ?_⟩
    · rw [E₁, reassoc_of% ι₁_counit hs]
    · simp only [reassoc_of% ι₀_counit s, ι₁_comp_assoc, hh₁, G, Category.assoc]
    · rw [E₀, ι₀_comp_assoc, hh₀]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, b₀, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.assoc, hs, Category.comp_id]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, d₀, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, hE₁]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, a₀, whiskerLeft_const_zero, Category.assoc,
        ι₀_counit, Category.assoc _ h, hhπ, whiskerRight_fst_assoc]
    · intro n
      rw [reassoc_of% ι₁_counit hs]
      exact hfin n
    · rw [Category.assoc, ← π₁_comp_proj, Category.id_comp, reassoc_of% hσ, counit_comp_proj hs,
        whiskerLeft_fst_assoc]
    · rw [reassoc_of% σ₂]
    · rw [reassoc_of% σ₀]
    · rw [reassoc_of% σ₁, hE₀]

end Final

section Initial

variable {G : M ⟶ N}

/-- The unit of a section of vertical arrows. -/
noncomputable def unit (s : N ⟶ vertArrows q (𝟙 N) G) : N ⊗ Δ[1] ⟶ N :=
  intervalSwap N ≫ arrow s

/-- The unit starts at the identity. -/
theorem ι₀_unit {s : N ⟶ vertArrows q (𝟙 N) G} (hs : s ≫ π₀ q (𝟙 N) G = 𝟙 N) :
    ι₀ ≫ unit s = 𝟙 N := by
  rw [unit, ← Category.assoc, ι₀_intervalSwap, endIncl_zero_arrow, ← Category.assoc, hs,
    Category.id_comp]

/-- The unit ends at the composite with the target. -/
theorem ι₁_unit (s : N ⟶ vertArrows q (𝟙 N) G) :
    ι₁ ≫ unit s = (s ≫ π₁ q (𝟙 N) G) ≫ G := by
  rw [unit, ← Category.assoc, ι₁_intervalSwap, endIncl_one_arrow, Category.assoc]

/-- The target of a section of vertical arrows lies over the base. -/
theorem target_comp_proj {s : N ⟶ vertArrows q (𝟙 N) G} (hs : s ≫ π₀ q (𝟙 N) G = 𝟙 N) :
    (s ≫ π₁ q (𝟙 N) G) ≫ G ≫ q = q := by
  rw [Category.assoc, π₁_comp_proj, Category.id_comp, ← Category.assoc, hs, Category.id_comp]

/-- The unit lies over the base. -/
theorem unit_comp_proj {s : N ⟶ vertArrows q (𝟙 N) G} (hs : s ≫ π₀ q (𝟙 N) G = 𝟙 N) :
    unit s ≫ q = fst _ _ ≫ q := by
  rw [unit, Category.assoc, arrow_comp_proj, ← Category.assoc s, hs, Category.id_comp,
    Category.id_comp, lift_snd_assoc]

/-- **The relative left adjoint.**  For a section of the vertical arrows `n ⟶ G m` with initial
values, the target of the section is left adjoint to `G` over the base: there are a counit and
the prisms of both triangle identities, all over the base. -/
theorem exists_counit_of_isInitialOver [InnerFibration q] (s : N ⟶ vertArrows q (𝟙 N) G)
    (hs : s ≫ π₀ q (𝟙 N) G = 𝟙 N)
    (hinit : ∀ n, IsInitialOver (π₀ q (𝟙 N) G) (s.app _ n)) :
    ∃ ε : M ⊗ Δ[1] ⟶ M, ι₀ ≫ ε = G ≫ s ≫ π₁ q (𝟙 N) G ∧ ι₁ ≫ ε = 𝟙 M ∧
      ε ≫ G ≫ q = fst _ _ ≫ G ≫ q ∧
      (∃ σ : N ⊗ Δ[2] ⟶ M, σ ≫ G ≫ q = fst _ _ ≫ q ∧
        N ◁ stdSimplex.δ 2 ≫ σ = unit s ≫ s ≫ π₁ q (𝟙 N) G ∧
        N ◁ stdSimplex.δ 0 ≫ σ = (s ≫ π₁ q (𝟙 N) G) ▷ Δ[1] ≫ ε ∧
        N ◁ stdSimplex.δ 1 ≫ σ = fst _ _ ≫ s ≫ π₁ q (𝟙 N) G) ∧
      ∃ τ : M ⊗ Δ[2] ⟶ N, τ ≫ q = fst _ _ ≫ G ≫ q ∧
        M ◁ stdSimplex.δ 2 ≫ τ = G ▷ Δ[1] ≫ unit s ∧
        M ◁ stdSimplex.δ 0 ≫ τ = ε ≫ G ∧
        M ◁ stdSimplex.δ 1 ≫ τ = fst _ _ ≫ G := by
  obtain ⟨a₁, a₀, b₁, b₀, d₁, d₀⟩ := δ_σ_comp.{u}
  let L := s ≫ π₁ q (𝟙 N) G
  obtain ⟨j, hj₀, hj₁, hja⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := G) G (𝟙 M) (snd _ _ ≫ G)
    (by simp) (by simp) (by simp)
  obtain ⟨H, hH, hHπ⟩ := exists_cylinder_of_isInitialOver (π := π₀ q (𝟙 N) G) ![G ≫ s, j]
    (snd _ _ ≫ G) (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      fin_cases ε
      · change G = (G ≫ s) ≫ _
        rw [Category.assoc, hs, Category.comp_id]
      · change G = j ≫ _
        rw [hj₀])
    (fun k => by
      change IsInitialOver _ ((G ≫ s).app _ k)
      rw [NatTrans.comp_app_apply]
      exact hinit _)
  let h := intervalSwap M ≫ H
  have hh₀ : ι₀ ≫ h = G ≫ s := by rw [← Category.assoc, ι₀_intervalSwap, hH]; rfl
  have hh₁ : ι₁ ≫ h = j := by rw [← Category.assoc, ι₁_intervalSwap, hH]; rfl
  have hhπ : h ≫ π₀ q (𝟙 N) G = fst _ _ ≫ G := by rw [Category.assoc, hHπ, lift_snd_assoc]
  have hhq : h ≫ π₀ q (𝟙 N) G ≫ 𝟙 N ≫ q = fst _ _ ≫ G ≫ q := by
    rw [Category.id_comp, reassoc_of% hhπ]
  refine ⟨h ≫ π₁ q (𝟙 N) G, by rw [reassoc_of% hh₀], by rw [reassoc_of% hh₁, hj₁],
    by rw [Category.assoc, π₁_comp_proj, hhq], ?_, ?_⟩
  · -- the composite arrow, from the unit to the identity of `L`
    obtain ⟨E, hE₀, hE₁, hEa⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := G)
      (unit s) (fst _ _ ≫ L)
      ((Δ[1] : SSet.{u}) ◁ intervalSwap N ≫ maxCylinder N ≫ arrow s)
      (by
        rw [← Category.assoc, endIncl_whiskerLeft_intervalSwap, Category.assoc,
          reassoc_of% endIncl_zero_maxCylinder, Category.comp_id, unit])
      (by
        rw [← Category.assoc, endIncl_whiskerLeft_intervalSwap, Category.assoc,
          reassoc_of% endIncl_one_maxCylinder, endIncl_one_arrow, lift_snd_assoc]
        simp only [L, Category.assoc])
      (by
        rw [Category.id_comp, unit_comp_proj hs]
        simp only [Category.assoc]
        rw [arrow_comp_proj, ← Category.assoc s, hs, Category.id_comp, Category.id_comp,
          reassoc_of% (show maxCylinder N ≫ snd _ _ = snd _ _ ≫ snd _ _ from rfl), whiskerLeft_snd_assoc, lift_snd_assoc])
    have E₀ : ι₀ ≫ E = s := by
      refine hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hE₀, ι₀_unit hs, hs]
      · rw [Category.assoc, hE₁, ι₀_fst_assoc]
      · rw [arrow_comp, hEa, ← whiskerLeft_comp_assoc, ι₀_intervalSwap,
          reassoc_of% whiskerLeft_endIncl_zero_maxCylinder]
    have E₁ : ι₁ ≫ E = L ≫ j := by
      refine hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hE₀, ι₁_unit, Category.assoc L, hj₀]
      · rw [Category.assoc, hE₁, ι₁_fst_assoc, Category.assoc, hj₁, Category.comp_id]
      · rw [arrow_comp, arrow_comp, hEa, hja, whiskerLeft_snd_assoc, ← whiskerLeft_comp_assoc,
          ι₁_intervalSwap, reassoc_of% whiskerLeft_endIncl_one_maxCylinder, endIncl_one_arrow]
        simp only [L, Category.assoc]
    refine Exists.elim (exists_prism_of_isInitialOver (π := π₀ q (𝟙 N) G)
      (L ▷ Δ[1] ≫ h) E (unit s ≫ s) (N ◁ stdSimplex.σ 1 ≫ unit s) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      fun σ ⟨σ₂, σ₀, σ₁, hσ⟩ => ⟨σ ≫ π₁ q (𝟙 N) G, ?_, ?_, ?_, ?_⟩
    · rw [E₁, ι₁_comp_assoc, hh₁]
    · simp only [reassoc_of% ι₁_unit s, ι₀_comp_assoc, hh₀, L, Category.assoc]
    · rw [E₀, reassoc_of% ι₀_unit hs]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, b₁, whiskerLeft_const_one, Category.assoc,
        ι₁_unit, Category.assoc _ h, hhπ, whiskerRight_fst_assoc]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, d₁, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, hE₀]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, a₁, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.assoc, hs, Category.comp_id]
    · intro n
      rw [reassoc_of% ι₀_unit hs]
      exact hinit n
    · rw [Category.assoc, π₁_comp_proj, Category.id_comp, reassoc_of% hσ, unit_comp_proj hs,
        whiskerLeft_fst_assoc]
    · rw [reassoc_of% σ₂]
    · rw [reassoc_of% σ₀]
    · rw [reassoc_of% σ₁, hE₁]
  · -- the square of the counit, cut along its diagonal
    have hP : ∀ (f g : (Δ[2] : SSet.{u}) ⟶ Δ[1]),
        (pathMap M f g ≫ arrow h) ≫ q = fst _ _ ≫ G ≫ q := fun f g => by
      rw [Category.assoc, arrow_comp_proj, hhq, lift_snd_assoc, whiskerLeft_fst_assoc]
    refine Exists.elim (exists_triangle_of_homotopic (q := q) (x := G)
      (c := G ≫ q) (u := G ▷ Δ[1] ≫ unit s) (v := (h ≫ π₁ q (𝟙 N) G) ≫ G)
      (t := pathMap M (𝟙 _) (𝟙 _) ≫ arrow h)
      (by rw [Category.assoc, reassoc_of% hh₁, reassoc_of% hj₁]) rfl
      (by rw [Category.assoc, Category.assoc, π₁_comp_proj, hhq])
      (pathMap M (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ arrow h)
      (pathMap M (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ arrow h) (hP _ _) (hP _ _) ?_ ?_ ?_ ?_ ?_ ?_)
      fun σ ⟨σ₂, σ₀, σ₁, hσ⟩ => ⟨σ, hσ, σ₂, σ₀, σ₁⟩
    · rw [← Category.assoc, whiskerLeft_pathMap, a₁, a₀, pathMap_const_zero, Category.assoc,
        ← arrow_comp, hh₀, arrow_comp, unit, ← Category.assoc, ← whiskerRight_intervalSwap,
        Category.assoc]
    · rw [← Category.assoc, whiskerLeft_pathMap, b₁, b₀, pathMap_const_left, endIncl_one_arrow,
        Category.assoc h]
    · rw [← Category.assoc, whiskerLeft_pathMap, d₁, d₀]
    · rw [← Category.assoc, whiskerLeft_pathMap, a₁, a₀, pathMap_const_left, endIncl_zero_arrow,
        Category.comp_id, hhπ]
    · rw [← Category.assoc, whiskerLeft_pathMap, b₁, b₀, pathMap_const_one, Category.assoc,
        ← arrow_comp, hh₁, hja, lift_snd_assoc]
    · rw [← Category.assoc, whiskerLeft_pathMap, d₁, d₀]

end Initial

end vertArrows

end InfinityCat
