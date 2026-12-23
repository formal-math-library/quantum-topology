import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.AdjunctionTranspose

/-!
# The counit on the objects over a fixed object

For an adjunction `F ⊣ G` and an object `d` of `D`, an arrow `φ : x ⟶ d` gives a square whose
sides are `F (G φ)` and the counits at `x` and at `d`.  Its diagonal is an object `Ψ φ` over `d`
with two arrows out of it: one to `φ`, lying over the counit at `x`, and one to the counit at
`d`, lying over `F (G φ)`.  Both are natural in `φ`: the square is the counit evaluated at the
tautological cylinder, and the two arrows are cut out of it by the maximum of two parameters.

## Main results

* `InfinityCat.Adjunction.exists_counit_cylinders`: the endomorphism `Ψ` and the two cylinders.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- Every object `φ` over `d` receives, naturally, an arrow over the counit from an object `Ψ φ`
that also maps over `F (G φ)` to the counit at `d`. -/
theorem exists_counit_cylinders (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    ∃ (top : (overObjects (𝟙 D.obj) d) _⦋0⦌)
      (Ψ : overObjects (𝟙 D.obj) d ⟶ overObjects (𝟙 D.obj) d)
      (α β : overObjects (𝟙 D.obj) d ⊗ Δ[1] ⟶ overObjects (𝟙 D.obj) d),
      (overObjects.base (𝟙 D.obj) d).app _ top = F.hom.app _ (G.hom.app _ d) ∧
      overObjects.homotopy (SSet.yonedaEquiv.symm top) =
        ((SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj) ▷ Δ[1]) ≫ adj.counit ∧
      Ψ ≫ overObjects.base _ d = (overObjects.base _ d ≫ G.hom) ≫ F.hom ∧
      ι₀ ≫ α = Ψ ∧ ι₁ ≫ α = 𝟙 _ ∧
      α ≫ overObjects.base _ d = (overObjects.base _ d ▷ Δ[1]) ≫ adj.counit ∧
      ι₀ ≫ β = Ψ ∧ ι₁ ≫ β = SSet.const top ∧
      β ≫ overObjects.base _ d = (overObjects.homotopy (𝟙 _) ≫ G.hom) ≫ F.hom := by
  let E := overObjects (𝟙 D.obj) d
  let base : E ⟶ D.obj := overObjects.base _ d
  let φ : E ⊗ Δ[1] ⟶ D.obj := overObjects.homotopy (𝟙 E)
  have φ₀ : ι₀ ≫ φ = base := by
    simp only [φ, overObjects.ι₀_homotopy, Category.id_comp, Category.comp_id, base]
  have φ₁ : ι₁ ≫ φ = SSet.const d := overObjects.ι₁_homotopy _
  let mx : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    mapOfPair ⟨fun x ↦ max x.1 x.2, fun _ _ h ↦ max_le_max h.1 h.2⟩
  have mx₀ : ∀ m (t : (Δ[1] : SSet.{u}).obj m), mx.app m (t, endSimplex m 0) = t := fun m t =>
    stdSimplex.ext _ _ fun l => max_eq_left (Fin.zero_le _)
  have mx₀' : ∀ m (t : (Δ[1] : SSet.{u}).obj m), mx.app m (endSimplex m 0, t) = t := fun m t =>
    stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)
  have mx₁ : ∀ m (t : (Δ[1] : SSet.{u}).obj m),
      mx.app m (t, endSimplex m 1) = endSimplex m 1 := fun m t =>
    stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  have mx₁' : ∀ m (t : (Δ[1] : SSet.{u}).obj m),
      mx.app m (endSimplex m 1, t) = endSimplex m 1 := fun m t =>
    stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _)
  have hφ₀ : ∀ m (e : E.obj m), φ.app m (e, endSimplex m 0) = base.app m e := fun m e =>
    congrArg (fun f : E ⟶ D.obj => f.app m e) φ₀
  have hφ₁ : ∀ m (e : E.obj m), φ.app m (e, endSimplex m 1) =
      (SSet.const d : E ⟶ D.obj).app m e := fun m e =>
    congrArg (fun f : E ⟶ D.obj => f.app m e) φ₁
  have hc₀ : ∀ m (x : D.obj.obj m), adj.counit.app m (x, endSimplex m 0) =
      F.hom.app m (G.hom.app m x) := fun m x =>
    congrArg (fun f : D.obj ⟶ D.obj => f.app m x) adj.ι₀_counit
  have hc₁ : ∀ m (x : D.obj.obj m), adj.counit.app m (x, endSimplex m 1) = x := fun m x =>
    congrArg (fun f : D.obj ⟶ D.obj => f.app m x) adj.ι₁_counit
  let Q : (E ⊗ Δ[1]) ⊗ Δ[1] ⟶ D.obj := (φ ▷ Δ[1]) ≫ adj.counit
  let diag : E ⊗ Δ[1] ⟶ D.obj := lift (𝟙 _) (snd E Δ[1]) ≫ Q
  let A : (E ⊗ Δ[1]) ⊗ Δ[1] ⟶ D.obj :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mx) ≫ Q
  let B : (E ⊗ Δ[1]) ⊗ Δ[1] ⟶ D.obj :=
    lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mx)) (snd _ _) ≫ Q
  have diag₀ : ι₀ ≫ diag = ((base ≫ G.hom) ≫ F.hom) ≫ 𝟙 _ := by
    ext m e
    exact (hc₀ m _).trans (congrArg (fun x => F.hom.app m (G.hom.app m x)) (hφ₀ m e))
  have diag₁ : ι₁ ≫ diag = SSet.const d := by
    ext m e
    exact (hc₁ m _).trans (hφ₁ m e)
  have A₀ : ι₀ ≫ A = ((base ▷ Δ[1]) ≫ adj.counit) ≫ 𝟙 _ := by
    ext m ⟨e, s⟩
    refine (congrArg (fun t => adj.counit.app m (φ.app m (e, endSimplex m 0), t)) (mx₀ m s)).trans ?_
    exact congrArg (fun x => adj.counit.app m (x, s)) (hφ₀ m e)
  have A₁ : ι₁ ≫ A = SSet.const d := by
    ext m ⟨e, s⟩
    refine (congrArg (fun t => adj.counit.app m (φ.app m (e, endSimplex m 1), t)) (mx₁ m s)).trans ?_
    exact (hc₁ m _).trans (hφ₁ m e)
  have B₀ : ι₀ ≫ B = ((φ ≫ G.hom) ≫ F.hom) ≫ 𝟙 _ := by
    ext m ⟨e, s⟩
    refine (congrArg (fun t => adj.counit.app m (φ.app m (e, t), endSimplex m 0)) (mx₀ m s)).trans ?_
    exact hc₀ m _
  have B₁ : ι₁ ≫ B = SSet.const d := by
    ext m ⟨e, s⟩
    refine (congrArg (fun t => adj.counit.app m (φ.app m (e, t), endSimplex m 1)) (mx₁ m s)).trans ?_
    exact (hc₁ m _).trans (hφ₁ m e)
  let pd : (Δ[0] : SSet.{u}) ⟶ D.obj := SSet.const d
  let topMap : (Δ[0] : SSet.{u}) ⟶ E := overObjects.mk ((pd ≫ G.hom) ≫ F.hom)
    ((pd ▷ Δ[1]) ≫ adj.counit) ((adj.ι₀_whisker_counit pd).trans (Category.comp_id _).symm)
    (adj.ι₁_whisker_counit pd)
  let Ψ : E ⟶ E := overObjects.mk _ diag diag₀ diag₁
  let α : E ⊗ Δ[1] ⟶ E := overObjects.mk _ A A₀ A₁
  let β : E ⊗ Δ[1] ⟶ E := overObjects.mk _ B B₀ B₁
  refine ⟨SSet.yonedaEquiv topMap, Ψ, α, β, ?_, ?_, overObjects.mk_base _ _ _ _, ?_, ?_,
    overObjects.mk_base _ _ _ _, ?_, ?_, overObjects.mk_base _ _ _ _⟩
  · rw [← SSet.yonedaEquiv_comp]
    dsimp only [topMap]
    rw [overObjects.mk_base, const_comp, const_comp,
      SSet.yonedaEquiv_const]
  · rw [Equiv.symm_apply_apply]
    exact overObjects.homotopy_mk _ _ _ _
  · refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, adj.ι₀_whisker_counit]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk]
      ext m ⟨e, t⟩
      exact congrArg (fun s => adj.counit.app m (φ.app m (e, t), s)) (mx₀' m t)
  · refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, adj.ι₁_whisker_counit, Category.id_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      ext m ⟨e, t⟩
      exact (congrArg (fun s => adj.counit.app m (φ.app m (e, t), s)) (mx₁' m t)).trans (hc₁ m _)
  · refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, ← Category.assoc,
        ← Category.assoc, φ₀]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk]
      ext m ⟨e, t⟩
      exact congrArg (fun s => adj.counit.app m (φ.app m (e, s), t)) (mx₀' m t)
  · have hc : (SSet.const (SSet.yonedaEquiv topMap) : E ⟶ E) =
        stdSimplex.isTerminalObj₀.from E ≫ topMap := by
      rw [← SSet.yonedaEquiv.symm_apply_apply topMap, SSet.yonedaEquiv_symm_zero, comp_const,
        SSet.yonedaEquiv_const]
    rw [hc]
    refine overObjects.hom_ext ?_ ?_
    · simp only [Category.assoc, topMap, β, overObjects.mk_base]
      rw [← Category.assoc ι₁, φ₁, ← Category.assoc (stdSimplex.isTerminalObj₀.from E), comp_const]
    · dsimp only [topMap]
      rw [overObjects.homotopy_comp, overObjects.homotopy_comp, overObjects.homotopy_mk,
        overObjects.homotopy_mk, ← comp_whiskerRight_assoc, comp_const]
      ext m ⟨e, t⟩
      refine (congrArg (fun s => adj.counit.app m (φ.app m (e, s), t)) (mx₁' m t)).trans ?_
      exact congrArg (fun x => adj.counit.app m (x, t)) (hφ₁ m e)

end Adjunction

end InfinityCat
