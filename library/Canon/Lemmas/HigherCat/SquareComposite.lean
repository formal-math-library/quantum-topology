/-
Squares in Kan complexes composed in one direction.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Composites of squares

Two squares in a Kan complex of which the first ends where the second starts, the second with
constant sides, have a composite with the start and the sides of the first and the end of the
second.  A square with equal sides and constant end gives one with the same start whose other
edges are constant: a loop which is freely null homotopic is null homotopic relative to its ends.

## Main results

* `HigherCat.exists_square_composite`: **the composite.**
* `HigherCat.exists_square_of_equal_sides`: **squares with equal sides and constant end.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- An end in the first direction is a side after exchanging the directions. -/
theorem incl_comp_braiding (v : Fin 2) :
    pathSpace.incl (Δ[1] : SSet.{u}) v ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        (Δ[1] : SSet.{u}) ◁ intervalVertex v := by
  ext n t <;> rfl

/-- A side is an end in the first direction after exchanging the directions. -/
theorem whiskerLeft_intervalVertex_comp_braiding (v : Fin 2) :
    (Δ[1] : SSet.{u}) ◁ intervalVertex v ≫ (β_ _ _).hom =
      fst _ Δ[0] ≫ pathSpace.incl (Δ[1] : SSet.{u}) v := by
  ext n t <;> rfl

variable {K : SSet.{u}}

/-- A square as an edge of paths. -/
def squareEdge (G : Δ[1] ⊗ Δ[1] ⟶ K) : (pathSpace K) _⦋1⦌ :=
  SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ G))

/-- The ends of the edge of a square are its sides. -/
theorem ev_squareEdge (G : Δ[1] ⊗ Δ[1] ⟶ K) (j : Fin 2) :
    (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge G) = SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ intervalVertex j ≫ G) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (by
    rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc, incl_comp_braiding, Category.assoc]))

/-- The faces of the edge of a square are its ends. -/
theorem δ_squareEdge (G : Δ[1] ⊗ Δ[1] ⟶ K) :
    (pathSpace K).δ 1 (squareEdge G) =
        SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ pathSpace.incl Δ[1] 0 ≫ G)) ∧
      (pathSpace K).δ 0 (squareEdge G) =
        SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ pathSpace.incl Δ[1] 1 ≫ G)) := by
  have hend : ∀ v, intervalVertex v ≫ curry ((β_ _ _).hom ≫ G) =
      curry (fst _ _ ≫ pathSpace.incl Δ[1] v ≫ G) := fun v ↦ by
    rw [← curry_natural_left, ← Category.assoc, whiskerLeft_intervalVertex_comp_braiding,
      Category.assoc]
  refine ⟨(SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_),
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)⟩
  · rw [SSet.stdSimplex.δ_one_eq_const]
    exact hend 0
  · rw [SSet.stdSimplex.δ_zero_eq_const]
    exact hend 1

/-- Every edge of paths is the edge of a square. -/
theorem exists_squareEdge_eq (e : (pathSpace K) _⦋1⦌) :
    ∃ T : Δ[1] ⊗ Δ[1] ⟶ K, squareEdge T = e :=
  ⟨(β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm e), (congrArg SSet.yonedaEquiv (by
    rw [SymmetricCategory.symmetry_assoc, curry_uncurry])).trans (Equiv.apply_symm_apply _ _)⟩

/-- An end of a square is determined by the face of its edge. -/
theorem incl_comp_eq_of_curry_eq {G G' : Δ[1] ⊗ Δ[1] ⟶ K} {v v' : Fin 2}
    (h : SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ pathSpace.incl Δ[1] v ≫ G)) =
      SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ pathSpace.incl Δ[1] v' ≫ G'))) :
    pathSpace.incl Δ[1] v ≫ G = pathSpace.incl Δ[1] v' ≫ G' := by
  have := congrArg (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (curry_injective (SSet.yonedaEquiv.injective h))
  simpa using this

/-- The sides of a square are determined by the ends of its edge. -/
theorem whiskerLeft_comp_eq_of_ev_eq {G G' : Δ[1] ⊗ Δ[1] ⟶ K} {j : Fin 2}
    (h : (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge G) =
      (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge G')) :
    Δ[1] ◁ intervalVertex j ≫ G = Δ[1] ◁ intervalVertex j ≫ G' := by
  rw [ev_squareEdge, ev_squareEdge] at h
  have e : fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) =
      𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h' := congrArg (fst (Δ[1] : SSet.{u}) Δ[0] ≫ ·) (SSet.yonedaEquiv.injective h)
  simpa only [reassoc_of% e, Category.id_comp] using h'

/-- **Squares compose.** -/
theorem exists_square_composite [SSet.KanComplex K] (S H : Δ[1] ⊗ Δ[1] ⟶ K)
    (hjoin : pathSpace.incl Δ[1] 1 ≫ S = pathSpace.incl Δ[1] 0 ≫ H)
    (hH : ∀ j : Fin 2, ∃ w, Δ[1] ◁ intervalVertex j ≫ H = SSet.const w) :
    ∃ T : Δ[1] ⊗ Δ[1] ⟶ K, pathSpace.incl Δ[1] 0 ≫ T = pathSpace.incl Δ[1] 0 ≫ S ∧
      pathSpace.incl Δ[1] 1 ≫ T = pathSpace.incl Δ[1] 1 ≫ H ∧
      ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ T = Δ[1] ◁ intervalVertex j ≫ S := by
  have := fibration_lift_pathSpace_ev K
  let p := lift (pathSpace.ev K 0) (pathSpace.ev K 1)
  let g := p.app _ (squareEdge S)
  have hHS : (pathSpace K).δ 1 (squareEdge H) = (pathSpace K).δ 0 (squareEdge S) := by
    rw [(δ_squareEdge H).1, (δ_squareEdge S).2, hjoin]
  have hconst : p.app _ (squareEdge H) = (K ⊗ K).σ 0 ((K ⊗ K).δ 0 g) := by
    have hc : ∀ j : Fin 2, (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge H) =
        K.σ 0 (K.δ 0 ((pathSpace.ev K j).app (op ⦋1⦌) (squareEdge S))) := fun j ↦ by
      obtain ⟨w, hw⟩ := hH j
      have e : (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge H) = K.σ 0 w := by
        rw [ev_squareEdge, hw, SSet.comp_const]
        exact ((congrArg SSet.yonedaEquiv (FusionFieldTheory.yonedaEquiv_symm_σ w)).symm.trans
          (Equiv.apply_symm_apply _ _))
      refine e.trans (congrArg (K.σ 0) ?_)
      refine Eq.trans ?_ (SSet.δ_naturality_apply (pathSpace.ev K j) 0 (squareEdge S))
      rw [← hHS]
      refine ((SSet.δ_comp_σ_succ_apply 0 w).symm.trans (congrArg (K.δ 1) e.symm)).trans ?_
      exact (SSet.δ_naturality_apply (pathSpace.ev K j) 1 (squareEdge H)).symm
    exact Prod.ext (hc 0) (hc 1)
  obtain ⟨x, hx, hxg⟩ := FusionFieldTheory.exists_horn_filler_over (n := 0) p 1 ((K ⊗ K).σ 1 g)
    ![squareEdge H, squareEdge H, squareEdge S]
    (fun j hj => by
      fin_cases j
      · exact hconst.trans (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl g).symm
      · exact absurd rfl hj
      · exact (SSet.δ_comp_σ_succ_apply 1 g).symm)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact hHS)
  obtain ⟨T, hT⟩ := exists_squareEdge_eq ((pathSpace K).δ 1 x)
  refine ⟨T, incl_comp_eq_of_curry_eq ?_, incl_comp_eq_of_curry_eq ?_,
    fun j ↦ whiskerLeft_comp_eq_of_ev_eq ?_⟩
  · rw [← (δ_squareEdge T).1, ← (δ_squareEdge S).1, hT]
    exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl x).symm.trans
      (congrArg ((pathSpace K).δ 1) (hx 2 (by decide)))
  · rw [← (δ_squareEdge T).2, ← (δ_squareEdge H).2, hT]
    exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl x).trans
      (congrArg ((pathSpace K).δ 0) (hx 0 (by decide)))
  · have hp : p.app _ (squareEdge T) = g := by
      rw [hT]
      exact (SSet.δ_naturality_apply p 1 x).trans
        ((congrArg ((K ⊗ K).δ 1) hxg).trans (SSet.δ_comp_σ_self_apply 1 g))
    fin_cases j
    exacts [congrArg Prod.fst hp, congrArg Prod.snd hp]

/-- **Squares with equal sides and constant end** give squares with the same start whose other
edges are constant. -/
theorem exists_square_of_equal_sides [SSet.KanComplex K] (S : Δ[1] ⊗ Δ[1] ⟶ K) (t : Δ[1] ⟶ K)
    {u : K _⦋0⦌} (hS : ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ S = fst _ _ ≫ t)
    (hu : pathSpace.incl Δ[1] 1 ≫ S = SSet.const u) :
    ∃ (T : Δ[1] ⊗ Δ[1] ⟶ K) (w : K _⦋0⦌),
      pathSpace.incl Δ[1] 0 ≫ T = pathSpace.incl Δ[1] 0 ≫ S ∧
      pathSpace.incl Δ[1] 1 ≫ T = SSet.const w ∧
      ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ T = SSet.const w := by
  have := fibration_lift_pathSpace_ev K
  let p := lift (pathSpace.ev K 0) (pathSpace.ev K 1)
  let C : Δ[1] ⊗ Δ[1] ⟶ K := fst Δ[1] Δ[1] ≫ t
  let w : K _⦋0⦌ := t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hC : ∀ v : Fin 2, pathSpace.incl Δ[1] v ≫ C =
      SSet.const (t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)) := fun v ↦ by
    rw [← Category.assoc, show pathSpace.incl (Δ[1] : SSet.{u}) v ≫ fst _ _ =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) from lift_fst _ _, SSet.const_comp]
  have hside : ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ C = fst _ _ ≫ t := fun j ↦ by
    rw [← Category.assoc, whiskerLeft_fst]
  have htu : t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = u := by
    have h := congrArg (pathSpace.incl (Δ[0] : SSet.{u}) 1 ≫ ·) (hS 0)
    have e : pathSpace.incl (Δ[0] : SSet.{u}) 1 ≫ Δ[1] ◁ intervalVertex 0 =
        intervalVertex 0 ≫ pathSpace.incl (Δ[1] : SSet.{u}) 1 := by
      ext n z <;> rfl
    rw [reassoc_of% e, hu, SSet.comp_const, ← Category.assoc,
      show pathSpace.incl (Δ[0] : SSet.{u}) 1 ≫ fst _ _ =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) from lift_fst _ _, SSet.const_comp] at h
    exact (by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h : u = _).symm
  have hev : ∀ j, (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge C) =
      (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge S) := fun j ↦ by
    rw [ev_squareEdge, ev_squareEdge, hside, hS]
  have hp : p.app _ (squareEdge C) = p.app _ (squareEdge S) := Prod.ext (hev 0) (hev 1)
  let g := p.app _ (squareEdge S)
  obtain ⟨x, hx, hxg⟩ := FusionFieldTheory.exists_horn_filler_over (n := 0) p 2 ((K ⊗ K).σ 0 g)
    ![squareEdge C, squareEdge S, squareEdge S]
    (fun j hj => by
      fin_cases j
      · exact hp.trans (SSet.δ_comp_σ_self_apply 0 g).symm
      · exact (SSet.δ_comp_σ_succ_apply 0 g).symm
      · exact absurd rfl hj)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      change (pathSpace K).δ 0 (squareEdge C) = (pathSpace K).δ 0 (squareEdge S)
      rw [(δ_squareEdge C).2, (δ_squareEdge S).2, hC, hu, htu])
  obtain ⟨T, hT⟩ := exists_squareEdge_eq ((pathSpace K).δ 2 x)
  have hstart : pathSpace.incl Δ[1] 0 ≫ T = pathSpace.incl Δ[1] 0 ≫ S := by
    refine incl_comp_eq_of_curry_eq ?_
    rw [← (δ_squareEdge T).1, ← (δ_squareEdge S).1, hT]
    exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl x).trans
      (congrArg ((pathSpace K).δ 1) (hx 1 (by decide)))
  refine ⟨T, w, hstart, ?_, fun j ↦ ?_⟩
  · refine Eq.trans (incl_comp_eq_of_curry_eq (v' := 0) (G' := C) ?_) (hC 0)
    rw [← (δ_squareEdge T).2, ← (δ_squareEdge C).1, hT]
    exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) x).trans
      (congrArg ((pathSpace K).δ 1) (hx 0 (by decide)))
  · have hpT : p.app _ (squareEdge T) = (K ⊗ K).σ 0 ((K ⊗ K).δ 1 g) := by
      rw [hT]
      exact (SSet.δ_naturality_apply p 2 x).trans ((congrArg ((K ⊗ K).δ 2) hxg).trans
        (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) g))
    have he : (pathSpace.ev K j).app (op ⦋1⦌) (squareEdge T) =
        K.σ 0 (K.δ 1 ((pathSpace.ev K j).app (op ⦋1⦌) (squareEdge S))) := by
      fin_cases j
      exacts [congrArg Prod.fst hpT, congrArg Prod.snd hpT]
    refine (whiskerLeft_comp_eq_of_ev_eq (G' := SSet.const w) (he.trans ?_)).trans
      (SSet.comp_const _ _)
    rw [ev_squareEdge, ev_squareEdge, hS, SSet.comp_const, SSet.comp_const,
      lift_fst_assoc, Category.id_comp, ← FusionFieldTheory.yonedaEquiv_symm_σ,
      Equiv.apply_symm_apply, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]

end HigherCat
