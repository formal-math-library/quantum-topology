import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathReplacementFibration

/-!
# Contractible fibres of fibre products by paths along a contractible space of points

Let `b : L ⟶ W` and `π : U ⟶ W` be maps of left fibrations over a base, and `s` a vertex over
which `U` is weakly contractible and `b` is a Kan fibration.  The fibre over `s` of their fibre
product by paths is then the homotopy fibre of `b` over the image of a point of `U`: it is weakly
contractible as soon as the strict fibre of `b` there is.

## Main results

* `InfinityCat.pathFibreProduct.exists_isWeakEquivalence_fibre`
* `InfinityCat.pathFibreProduct.isWeakEquivalence_toUnit_fibre`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {L U W : Over B} (b : L ⟶ W) (π : U ⟶ W)

/-- Fibres over a vertex of a pullback square over the base form a pullback square. -/
theorem isPullback_pullbackFibreMap {X Y Z P : Over B} {a : P ⟶ X} {c : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : IsPullback a.left c.left f.left g.left) {T : SSet.{u}} (v : T ⟶ B) :
    IsPullback (pullbackFibreMap a.left (Over.w a) v) (pullbackFibreMap c.left (Over.w c) v)
      (pullbackFibreMap f.left (Over.w f) v) (pullbackFibreMap g.left (Over.w g) v) := by
  have e : ∀ {M N : Over B} (φ : M ⟶ N),
      IsPullback (pullbackFibreMap φ.left (Over.w φ) v) (pullback.fst M.hom v)
        (pullback.fst N.hom v) φ.left := fun {M N} φ ↦ by
    refine IsPullback.of_right ?_ (pullbackFibreMap_fst φ.left (Over.w φ) v)
      (IsPullback.of_hasPullback N.hom v).flip
    rw [pullbackFibreMap_snd, Over.w φ]
    exact (IsPullback.of_hasPullback M.hom v).flip
  have h₁ := (e a).paste_vert sq
  rw [← pullbackFibreMap_fst c.left (Over.w c) v] at h₁
  have w : pullbackFibreMap a.left (Over.w a) v ≫ pullbackFibreMap f.left (Over.w f) v =
      pullbackFibreMap c.left (Over.w c) v ≫ pullbackFibreMap g.left (Over.w g) v := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullbackFibreMap_fst, pullbackFibreMap_fst_assoc, sq.w]
    · simp only [Category.assoc, pullbackFibreMap_snd]
  refine IsPullback.of_bot ?_ w (e g)
  rw [pullbackFibreMap_fst f.left (Over.w f) v]
  exact h₁

/-- **Fibres of rigidified objects are strict fibres.** If `U` is weakly contractible over `s`
and `b` is a Kan fibration there, the strict fibre of `b` over the image of a point of `U` maps
to the fibre over `s` of the fibre product by paths by a weak equivalence over `L`. -/
theorem exists_isWeakEquivalence_fibre (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (s : B _⦋0⦌)
    [Fibration (pullbackFibreMap b.left (Over.w b) (SSet.const (X := Δ[0]) s))]
    (hUs : HigherCat.IsWeakEquivalence (toUnit (pullback U.hom (SSet.const (X := Δ[0]) s))))
    (u₀ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) s)) :
    ∃ G : pullback (pullbackFibreMap b.left (Over.w b) (SSet.const (X := Δ[0]) s))
        (u₀ ≫ pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s)) ⟶
        pullback (pathFibreProduct b π).hom (SSet.const (X := Δ[0]) s),
      HigherCat.IsWeakEquivalence G ∧
        G ≫ pullbackFibreMap (fst b π).left (Over.w _) (SSet.const (X := Δ[0]) s) =
          pullback.fst _ _ := by
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const s
  let P := pathFibreProduct (𝟙 W) π
  have hP : leftFibrations P.hom := leftFibrations_hom _ _ hW hU hW
  have hF : leftFibrations (pathFibreProduct b π).hom := leftFibrations_hom _ _ hL hU hW
  have hkan : ∀ {X : Over B}, leftFibrations X.hom → KanComplex (pullback X.hom v) := fun hX ↦ by
    have : leftFibrations (pullback.snd _ v) := MorphismProperty.pullback_snd
      (P := leftHornInclusions.{u}.rlp) _ _ hX
    have := this.fibration_of_kanComplex
    exact CobordismProgram.kanComplex_of_fibration (pullback.snd _ v)
  have := hkan hL; have := hkan hU; have := hkan hW; have := hkan hP
  -- the path replacement is contractible there and has a point over that of `U`
  let σ := pullbackFibreMap (snd (𝟙 W) π).left (Over.w _) v
  have hσ : HigherCat.IsWeakEquivalence σ := by
    refine CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦ ?_
    have hsq : IsPullback σ (pullback.fst P.hom v) (pullback.fst U.hom v)
        (snd (𝟙 W) π).left := by
      refine IsPullback.of_right ?_ (pullbackFibreMap_fst _ _ v)
        (IsPullback.of_hasPullback U.hom v).flip
      rw [pullbackFibreMap_snd, Over.w (snd (𝟙 W) π)]
      exact (IsPullback.of_hasPullback P.hom v).flip
    exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      hsq.flip (trivialFibrations_snd_id π hW) i (MorphismProperty.monomorphisms.infer_property i)
  have hPs : HigherCat.IsWeakEquivalence (toUnit (pullback P.hom v)) :=
    (HigherCat.isWeakEquivalence_toUnit_iff hσ).2 hUs
  let T : Over B := Over.mk v
  let a : T ⟶ U := Over.homMk (u₀ ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition]
    exact (congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext (u₀ ≫ pullback.snd U.hom v) (𝟙 _))).trans
      (Category.id_comp v))
  let l : T ⟶ P := lift (a ≫ π) a (Category.comp_id _)
  let e : Δ[0] ⟶ pullback P.hom v := pullback.lift l.left (𝟙 _)
    ((Over.w l).trans (Category.id_comp v).symm)
  have he : e ≫ pullbackFibreMap (fst (𝟙 W) π).left (Over.w _) v =
      u₀ ≫ pullbackFibreMap π.left (Over.w π) v := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullbackFibreMap_fst]
    rw [pullback.lift_fst_assoc]
    exact ((lift_projections (f := 𝟙 W) (g := π) (a ≫ π) a (Category.comp_id _)).1).trans
      (Category.assoc _ _ _)
  have hwe : HigherCat.IsWeakEquivalence e := HigherCat.IsWeakEquivalence.of_comp_right hPs
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)
  -- the fibre of the fibre product is the base change of the replacement along `b`
  have sq := isPullback_pullbackFibreMap (X := P) (Y := L) (a := mapFirst b π) (c := fst b π)
    (f := fst (𝟙 W) π) (g := b) (isPullback_mapFirst b π) v
  let G := sq.flip.lift (pullback.fst (pullbackFibreMap b.left (Over.w b) v)
    (u₀ ≫ pullbackFibreMap π.left (Over.w π) v))
    (pullback.snd _ _ ≫ e) (by rw [Category.assoc, he, pullback.condition])
  refine ⟨G, ?_, IsPullback.lift_fst _ _ _ _⟩
  exact Export.isWeakEquivalence_of_isPullback_cospan (HigherCat.isWeakEquivalence_id _) hwe
    (HigherCat.isWeakEquivalence_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans he.symm)
    (IsPullback.of_hasPullback _ _) sq.flip (by rw [IsPullback.lift_fst, Category.comp_id])
    (IsPullback.lift_snd _ _ _ _)

/-- **Fibres of rigidified objects.** If `U` is weakly contractible over `s`, `b` is a Kan
fibration there and its strict fibre over the image of a point of `U` is weakly contractible, then
so is the fibre over `s` of the fibre product by paths. -/
theorem isWeakEquivalence_toUnit_fibre (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (s : B _⦋0⦌)
    [Fibration (pullbackFibreMap b.left (Over.w b) (SSet.const (X := Δ[0]) s))]
    (hUs : HigherCat.IsWeakEquivalence (toUnit (pullback U.hom (SSet.const (X := Δ[0]) s))))
    (u₀ : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) s))
    (h : HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullbackFibreMap b.left (Over.w b) (SSet.const (X := Δ[0]) s))
      (u₀ ≫ pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) s))))) :
    HigherCat.IsWeakEquivalence
      (toUnit (pullback (pathFibreProduct b π).hom (SSet.const (X := Δ[0]) s))) := by
  obtain ⟨G, hG, -⟩ := exists_isWeakEquivalence_fibre b π hL hU hW s hUs u₀
  exact (HigherCat.isWeakEquivalence_toUnit_iff hG).1 h

end InfinityCat.pathFibreProduct

end
