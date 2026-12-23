/-
Direct sums of coherent sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Subsheaves

/-!
# Direct sums of coherent sheaves

## Main definitions and results

* `Supplements.HilbertKTheory.directSum F G`: the direct sum.
* `Supplements.HilbertKTheory.IsCoherent.directSum`: it is coherent.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- The direct sum of two sheaves. -/
def directSum (F G : Site s ⥤ ModuleCat.{0} ℂ) : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (F.obj A × G.obj A)
  map f := ModuleCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext
    (by show F.map (𝟙 A) x.1 = x.1; rw [F.map_id]; rfl)
    (by show G.map (𝟙 A) x.2 = x.2; rw [G.map_id]; rfl)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext
    (by show F.map (f ≫ g) x.1 = F.map g (F.map f x.1); rw [map_map])
    (by show G.map (f ≫ g) x.2 = G.map g (G.map f x.2); rw [map_map])

/-- The projection to the first summand. -/
def directSumFst (F G : Site s ⥤ ModuleCat.{0} ℂ) : directSum F G ⟶ F where
  app A := ModuleCat.ofHom (LinearMap.fst ℂ (F.obj A) (G.obj A))

/-- The projection to the second summand. -/
def directSumSnd (F G : Site s ⥤ ModuleCat.{0} ℂ) : directSum F G ⟶ G where
  app A := ModuleCat.ofHom (LinearMap.snd ℂ (F.obj A) (G.obj A))

/-- A section of a direct sum. -/
def directSumMk (x : F.obj A) (y : G.obj A) : (directSum F G).obj A := (x, y)

@[simp]
theorem fst_directSumMk (x : F.obj A) (y : G.obj A) :
    (directSumFst F G).app A (directSumMk x y) = x := rfl

@[simp]
theorem snd_directSumMk (x : F.obj A) (y : G.obj A) :
    (directSumSnd F G).app A (directSumMk x y) = y := rfl

theorem directSum_ext {x y : (directSum F G).obj A}
    (h : (directSumFst F G).app A x = (directSumFst F G).app A y)
    (h' : (directSumSnd F G).app A x = (directSumSnd F G).app A y) : x = y :=
  Prod.ext h h'

/-- The direct sum of two coherent sheaves is coherent. -/
protected theorem IsCoherent.directSum (hF : IsCoherent F) (hG : IsCoherent G) :
    IsCoherent (directSum F G) := by
  refine isCoherent_of (fun c f g h hfg => ?_) (fun {A B} ρ hρ y => ?_) (fun {A B} ρ hρ x hx => ?_)
    fun A => ?_
  · refine ModuleCat.hom_ext <| LinearMap.ext fun x => Prod.ext ?_ ?_
    · show F.map h x.1 = c • F.map f x.1 + F.map g x.1
      rw [hF.linear c f g h hfg]
      rfl
    · show G.map h x.2 = c • G.map f x.2 + G.map g x.2
      rw [hG.linear c f g h hfg]
      rfl
  · obtain ⟨A₁, k₁, x₁, hk₁, h₁⟩ := hF.exists_eq hρ ((directSumFst F G).app B y)
    obtain ⟨A₂, k₂, x₂, hk₂, h₂⟩ := hG.exists_eq hρ ((directSumSnd F G).app B y)
    obtain ⟨C, l₁, l₂, h, hl₁, hl₂⟩ := hk₁.exists_common hk₂
    refine ⟨C, k₁ ≫ l₁, directSumMk (F.map l₁ x₁) (G.map l₂ x₂), hk₁.comp hl₁, fun f g hfg => ?_⟩
    refine directSum_ext ?_ ?_
    · rw [app_map, app_map, fst_directSumMk, map_map]
      exact h₁ _ _ (by rw [← hfg, Category.assoc])
    · rw [app_map, app_map, snd_directSumMk, map_map]
      exact h₂ _ _ (by rw [← hfg, h, Category.assoc])
  · obtain ⟨A₁, k₁, hk₁, h₁⟩ := hF.exists_map_eq_zero hρ (x := (directSumFst F G).app A x)
      (by rw [← app_map, hx, map_zero])
    obtain ⟨A₂, k₂, hk₂, h₂⟩ := hG.exists_map_eq_zero hρ (x := (directSumSnd F G).app A x)
      (by rw [← app_map, hx, map_zero])
    obtain ⟨C, l₁, l₂, h, hl₁, hl₂⟩ := hk₁.exists_common hk₂
    refine ⟨C, k₁ ≫ l₁, hk₁.comp hl₁, directSum_ext ?_ ?_⟩
    · rw [app_map, ← map_map, h₁, map_zero, map_zero]
    · rw [app_map, h, ← map_map, h₂, map_zero, map_zero]
  · obtain ⟨n, w, x, hx⟩ := hF.finite A
    obtain ⟨m, w', x', hx'⟩ := hG.finite A
    refine ⟨Fin n ⊕ Fin m, inferInstance, Sum.elim w w',
      Sum.rec (fun i => directSumMk (x i) 0) fun j => directSumMk 0 (x' j), fun v y => ?_⟩
    obtain ⟨f, hf⟩ := hx v ((directSumFst F G).app _ y)
    obtain ⟨g, hg⟩ := hx' v ((directSumSnd F G).app _ y)
    refine ⟨Sum.rec f g, directSum_ext ?_ ?_⟩
    · rw [map_sum, Fintype.sum_sum_type, hf]
      refine (add_zero _).symm.trans (congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_eq_zero fun j _ => ?_).symm)
      · exact (app_map (f := directSumFst F G) (f i) (directSumMk (x i) 0)).symm
      · exact (app_map (f := directSumFst F G) (g j) (directSumMk 0 (x' j))).trans (map_zero _)
    · rw [map_sum, Fintype.sum_sum_type, hg]
      refine (zero_add _).symm.trans (congrArg₂ _ (Finset.sum_eq_zero fun i _ => ?_).symm
        (Finset.sum_congr rfl fun j _ => ?_))
      · exact (app_map (f := directSumSnd F G) (f i) (directSumMk (x i) 0)).trans (map_zero _)
      · exact (app_map (f := directSumSnd F G) (g j) (directSumMk 0 (x' j))).symm

end Supplements.HilbertKTheory

end
