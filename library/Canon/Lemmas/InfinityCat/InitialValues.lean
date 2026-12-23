import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ConstantInitialColimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# Maps with initial values and maps with final values

A map all of whose values are initial objects of a quasicategory has a transformation to every
map, and a map all of whose values are strongly final receives one from every map.  A map that
preserves small colimits carries initial objects to initial objects, as colimits of the empty
diagram, and the constant map at an initial object preserves small colimits.

## Main results

* `InfinityCat.exists_transformation_of_isHomInitial`
* `InfinityCat.exists_transformation_of_isStronglyFinal`
* `InfinityCat.isHomInitial_app_of_preservesSmallColimits`
* `InfinityCat.preservesSmallColimits_const_of_isHomInitial`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- The two ends of the cylinder on `K`, as a subcomplex with all the vertices. -/
private theorem mem_ends (v : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    v ∈ ((⊥ : K.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))

/-- A simplex of the cylinder outside the two ends starts in the end `0` and stops in the
end `1`. -/
private theorem snd_of_not_mem_ends {m : ℕ} {b : (K ⊗ Δ[1] : SSet.{u}) _⦋m⦌}
    (hb : b ∉ ((⊥ : K.Subcomplex).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋m⦌)) :
    b.2 0 = 0 ∧ b.2 (Fin.last m) = 1 := by
  have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := fun h ↦
    hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
  obtain ⟨i, hi⟩ := not_not.1 hb' 0
  obtain ⟨j, hj⟩ := not_not.1 hb' 1
  exact ⟨le_antisymm (hi ▸ stdSimplex.monotone_apply b.2 (Fin.zero_le i)) (Fin.zero_le _),
    le_antisymm (Fin.le_last _) (hj ▸ stdSimplex.monotone_apply b.2 (Fin.le_last j))⟩

/-- Two maps joined by a map that fills every boundary over the cylinder. -/
private theorem exists_transformation_of_fillers (f g : K ⟶ X)
    (hfill : ∀ (n : ℕ) (b : (K ⊗ Δ[1] : SSet.{u}) _⦋n + 1⦌)
      (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
      a.app _ (boundaryVertex n 0) =
          f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b.1) →
      a.app _ (boundaryVertex n (Fin.last (n + 1))) =
          g.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1) →
        ∃ τ : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ τ = a) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g := by
  obtain ⟨φ, hφ₀, hφ₁, -⟩ := exists_glueEnds (⊥ : K.Subcomplex)
    (fst _ _ ≫ (SSet.Subcomplex.isInitialBot (X := K)).to X) f g
    ((SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _)
    ((SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _)
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from X) mem_ends φ (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b _ hb a _ ha ↦ by
      obtain ⟨h₀, h₁⟩ := snd_of_not_mem_ends hb
      obtain ⟨τ, hτ⟩ := hfill n b a
        ((ha 0).trans (hφ₀ _ _ (by
          refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
          fin_cases i
          exact h₀)))
        ((ha _).trans (hφ₁ _ _ (by
          refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
          fin_cases i
          exact h₁)))
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨F, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun ψ ↦ ψ.app d
      ⟨(x, endSimplex d 0), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))⟩)
      hF).trans (hφ₀ d _ rfl)
  · ext d x
    exact (congrArg (fun ψ ↦ ψ.app d
      ⟨(x, endSimplex d 1), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))⟩)
      hF).trans (hφ₁ d _ rfl)

/-- A map with initial values has a transformation to every map. -/
theorem exists_transformation_of_isHomInitial [Quasicategory X] (f g : K ⟶ X)
    (hf : ∀ k, IsHomInitial X (f.app _ k)) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g :=
  exists_transformation_of_fillers f g fun n _ a h₀ _ ↦
    isStronglyInitial_of_isHomInitial (hf _) n a h₀

/-- A map with strongly final values receives a transformation from every map. -/
theorem exists_transformation_of_isStronglyFinal (f g : K ⟶ X)
    (hg : ∀ k, IsStronglyFinal (g.app _ k)) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g :=
  exists_transformation_of_fillers f g fun n _ a _ h₁ ↦ hg _ n a h₁

/-- A map that preserves small colimits carries initial objects to initial objects. -/
theorem isHomInitial_app_of_preservesSmallColimits {F : X ⟶ Y}
    (hF : SSet.PreservesSmallColimits.{w} F) {z : X _⦋0⦌} (hz : IsHomInitial X z) :
    IsHomInitial Y (F.app _ z) := by
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have hE : Limits.IsInitial E := SSet.Subcomplex.isInitialBot
  obtain ⟨c, hc⟩ := (coconeApex_bijective_of_isInitial hE (hE.to X)).2 z
  obtain ⟨c', hc', -, hcol⟩ := hF E (fun n => by
      have : IsEmpty (E.obj n) := ⟨fun x => x.2⟩
      infer_instance) (hE.to X) c
    ((isColimitCocone_iff_isHomInitial_of_isInitial hE _ c).2 (hc.symm ▸ hz))
  rw [← hc, ← hc']
  exact (isColimitCocone_iff_isHomInitial_of_isInitial hE _ c').1 hcol

/-- The constant map at an initial object preserves small colimits. -/
theorem preservesSmallColimits_const_of_isHomInitial [Quasicategory Y] {z : Y _⦋0⦌}
    (hz : IsHomInitial Y z) : SSet.PreservesSmallColimits.{w} (SSet.const z : X ⟶ Y) := by
  intro K _ p c _
  refine ⟨(coconeSpaceMap (SSet.const z : X ⟶ Y) p).app _ c, coconeApex_coconeSpaceMap _ _ _,
    coconeLegs_coconeSpaceMap _ _ _, ?_⟩
  exact isColimitCocone_of_eq_const_isHomInitial hz (comp_const _ _) _
    ((coconeApex_coconeSpaceMap _ _ _).trans (SSet.const_app_vertex _ _))

end InfinityCat
