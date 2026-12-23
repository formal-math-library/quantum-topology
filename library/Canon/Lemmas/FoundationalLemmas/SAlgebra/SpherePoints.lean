import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeMonoid

/-!
# The points of the unit of a suspension spectrum of the zero sphere

A point `p` of `U` gives a map of the spheres into the cofree spectrum on `ℕ` by translates of the
indicator of `p`. These maps tell the points of the unit of every suspension spectrum of `S⁰` apart
and from the base points, so no such spectrum is a point.

## Main results

* `FoundationalLemmas.SAlgebra.unit_injective`: distinct vectors give distinct points.
* `FoundationalLemmas.SAlgebra.unit_ne_base`: none is the base point.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open FoundationalLemmas.SphereLSpectrum (allLevels)
open CoordinateFree.IndexingSet (zeroLevel)

noncomputable section

namespace FoundationalLemmas.SAlgebra

open CofreeMonoid (Level)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

open Classical in
/-- The indicator of `p`, at level zero. -/
def delta (p : U) : Level ℕ (zeroLevel : allLevels U) where
  val x := if x = p then 1 else 0
  eq_zero x hx := absurd (by simp [zeroLevel]) hx

/-- The maps `(v, 1) ↦ (z ↦ [v + z = p])` of the spheres. -/
def pointFamily (p : U) : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))
    (CofreeMonoid.spectrum ℕ).obj (A := allLevels U) where
  map V := ⟨fun q => q.2.elim (Level.zero V) fun _ =>
    q.1.elim (Level.zero V) fun v => (delta p).shift V v, continuous_top⟩
  map_infty V x := by induction x using OnePoint.rec <;> rfl
  map_base _ _ := rfl
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty => exact ((CofreeMonoid.prespectrum ℕ).structureMap_base V W h _).symm
    | coe x =>
      refine Level.ext (funext fun z => ?_)
      change ((delta p).shift W ((v : U) + a)).val z = (((delta p).shift V v).shift W a.1).val z
      by_cases hz : z ∈ W.1ᗮ
      · rw [Level.shift_val_of_mem _ hz, Level.shift_val_of_mem _ hz,
          Level.shift_val_of_mem _ (add_mem a.2.2 (Submodule.orthogonal_le h hz)), add_assoc]
      · rw [Level.shift_val_of_notMem _ hz, Level.shift_val_of_notMem _ hz]

variable (E : SuspensionSpectrum.{u, 0, u} (allLevels U)
  (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))))

/-- Some map of spectra has the values of `pointFamily` on the unit. -/
theorem exists_separate (p : U) (V : allLevels U) :
    ∃ F : E.spectrum.obj.space V → U → ℕ, (∀ z, F (E.spectrum.obj.base V) z = 0) ∧
      ∀ v : V.1, F (E.unit.map V (OnePoint.some v, OnePoint.some 0)) 0 = (delta p).val v := by
  obtain ⟨φ, hφ, -⟩ := E.universal (CofreeMonoid.spectrum ℕ) (pointFamily p)
  refine ⟨fun x => (φ.hom.map V x).val, fun z => congrArg (fun f => Level.val f z)
    (φ.hom.map_base V), fun v => ?_⟩
  refine (congrArg (fun f => Level.val f 0)
    (DFunLike.congr_fun (hφ V) (OnePoint.some v, OnePoint.some 0))).trans ?_
  exact ((delta p).shift_val_of_mem (zero_mem _)).trans (congrArg _ (add_zero (v : U)))

/-- Distinct vectors of a level give distinct points of the unit. -/
theorem unit_injective (V : allLevels U) :
    Function.Injective fun v : V.1 => E.unit.map V (OnePoint.some v, OnePoint.some 0) := by
  intro v w hvw
  obtain ⟨F, -, hF⟩ := exists_separate E (v : U) V
  have h := (hF v).symm.trans ((congrArg (fun x => F x 0) hvw).trans (hF w))
  by_contra hne
  have hne' : (w : U) ≠ v := fun e => hne (Subtype.ext e.symm)
  simp [delta, hne'] at h

/-- No finite point of the unit is the base point. -/
theorem unit_ne_base (V : allLevels U) (v : V.1) :
    E.unit.map V (OnePoint.some v, OnePoint.some 0) ≠ E.spectrum.obj.base V := by
  intro hv
  obtain ⟨F, hF₀, hF⟩ := exists_separate E (v : U) V
  have h := (hF v).symm.trans ((congrArg (fun x => F x 0) hv).trans (hF₀ 0))
  simp [delta] at h

end FoundationalLemmas.SAlgebra
