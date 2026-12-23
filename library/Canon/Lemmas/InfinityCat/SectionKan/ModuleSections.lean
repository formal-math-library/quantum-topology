import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Modules over an algebra as sections with a condition

The left modules over an algebra `a` are the sections of `r` over the section of `a` that send
the inclusions of intervals keeping the last vertex to coCartesian edges.

## Main results

* `InfinityCat.SectionKan.exists_iso_leftModulesOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- The condition on a section to be a module. -/
def moduleCondition : Set (((ihom (NDelta.{u} 1)).obj M) _⦋0⦌) :=
  {s | ∀ e, NDelta.IsLastVertexEdge e →
    IsCoCartesianEdge (r ≫ p) (((homVertexEquiv (NDelta.{u} 1) M).symm s).app _ e)}

variable {p}

/-- The modules over an algebra are the sections over it that are modules; evaluation at `[0]`
is the forgetful map. -/
theorem exists_iso_leftModulesOver (a : (algebraObjects p) _⦋0⦌) :
    ∃ e : (fullSections r ((homVertexEquiv (NDelta.{u} 1) A).symm a.1) (moduleCondition p r) :
        SSet.{u}) ≅ leftModulesOver p r a,
      e.hom ≫ (fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι =
          (fullSections r ((homVertexEquiv (NDelta.{u} 1) A).symm a.1) (moduleCondition p r)).ι ∧
        (e.hom ≫ leftModulesForget p r a) ≫ (tensoredUnderlying p r).ι =
          (fullSections r ((homVertexEquiv (NDelta.{u} 1) A).symm a.1) (moduleCondition p r)).ι ≫
            evalVertex M (NDelta.pt fun _ : Fin 1 => ⦋0⦌) := by
  let K : SSet.{u} := NDelta.{u} 1
  let α : K ⟶ A := (homVertexEquiv K A).symm a.1
  let Sec : ((ihom K).obj M).Subcomplex := fullSections r α (moduleCondition p r)
  let one : ((ihom K).obj K) _⦋0⦌ := homVertexEquiv K K (𝟙 _)
  have hα : homVertexEquiv K A α = a.1 := (homVertexEquiv K A).apply_symm_apply a.1
  have ha : ((ihom K).map p).app _ a.1 = one := (vertex_mem_fibre_iff _ _ _).1 a.2.1
  have hr : Sec.ι ≫ (ihom K).map r = SSet.const a.1 := by
    rw [← Subcomplex.homOfLE_ι (inf_le_left : Sec ≤ sections r α), Category.assoc, fibre_ι_comp,
      comp_const, hα]
  have hle : Sec ≤ leftModules p r := by
    rintro d x ⟨hx₁, hx₂⟩
    refine ⟨?_, fun v => ⟨?_, (hx₂ v)⟩⟩
    · have hle' : Subcomplex.range Sec.ι ≤ fibre ((ihom K).map (r ≫ p)) one :=
        range_le_fibre _ _ _ (by rw [Functor.map_comp, reassoc_of% hr, const_comp, ha])
      exact hle' _ ⟨⟨x, hx₁, hx₂⟩, rfl⟩
    · have hv := congrArg (fun φ : (Sec : SSet.{u}) ⟶ (ihom K).obj A => φ.app _
        ((Sec : SSet.{u}).map v.op ⟨x, hx₁, hx₂⟩)) hr
      rw [← homVertexEquiv_symm_map r]
      refine (congrArg (fun y => IsDeltaAlg (𝟙 K) p ((homVertexEquiv K A).symm y))
        (hv.trans ?_)).mpr ((vertex_mem_fullSubcomplex_iff _).1 a.2.2)
      exact SSet.const_app_vertex _ _
  let toMod : (Sec : SSet.{u}) ⟶ leftModules p r := Subcomplex.homOfLE hle
  have hfib : Subcomplex.range toMod ≤ fibre (leftModulesToAlgebras p r) a := by
    refine range_le_fibre _ _ _ ?_
    rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, leftModulesToAlgebras]
    erw [Subcomplex.lift_ι, ← Category.assoc, Subcomplex.homOfLE_ι, hr, const_comp]
    rfl
  have hsec : Subcomplex.range ((fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι) ≤
      Sec := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
    · rw [Category.assoc, hα]
      refine ((congrArg ((fibre (leftModulesToAlgebras p r) a).ι ≫ ·)
        (Subcomplex.lift_ι _ (range_leftModules_le p r))).symm.trans ?_)
      rw [← leftModulesToAlgebras, ← Category.assoc, fibre_ι_comp]
      ext e x
      rfl
    · exact ((vertex_mem_fullSubcomplex_iff _).1 y.1.2.2).isCoCartesianEdge
  have h₁ : Subcomplex.lift toMod hfib ≫ (fibre (leftModulesToAlgebras p r) a).ι ≫
      (leftModules p r).ι = Sec.ι := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.homOfLE_ι]
  refine ⟨⟨Subcomplex.lift toMod hfib, Subcomplex.lift _ hsec, ?_, ?_⟩, h₁, ?_⟩
  · rw [← cancel_mono Sec.ι, Category.assoc, Subcomplex.lift_ι, h₁, Category.id_comp]
  · rw [← cancel_mono (fibre (leftModulesToAlgebras p r) a).ι, ← cancel_mono (leftModules p r).ι]
    simp only [Category.assoc]
    rw [h₁, Subcomplex.lift_ι, Category.id_comp]
  · rw [leftModulesForget, leftModulesUnderlyingMap]
    simp only [Category.assoc]
    erw [Subcomplex.lift_ι, reassoc_of% h₁]

end InfinityCat.SectionKan
