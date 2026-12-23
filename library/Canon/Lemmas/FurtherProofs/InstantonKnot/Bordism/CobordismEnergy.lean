/-
Energy and dimension on a bordism from a three-manifold to itself.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.DimensionEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.CommonTerm

/-!
# Energy and dimension on a bordism

On a cobordism from a three-manifold to itself the energy of a solution from the generator `x` to
the generator `y` is given by its dimension and by a function `e x - e y` of the generators.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_limitEnergy_ofCobordism`: **the energy
  of the solutions of dimension zero** on paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

open Bordism

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {K : FloerSlice}
  {W : F.Cobordism (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum}

/-- **The ends of a cobordism** in the order of a bordism. -/
theorem isReindexed_ofCobordism : (ofCobordism W).IsReindexed W
    (.sumCongr (.ofUnique Unit (Fin 1)) (.ofUnique Unit (Fin 1))) where
  slice_eq := by rintro (_ | _) <;> rfl
  sign_eq := by rintro (_ | _) <;> rfl
  time_eq := rfl
  endAt_heq := by rintro (_ | _) <;> exact .rfl

theorem limits_ofCobordism (x y : Unit → K.Generator) :
    (isReindexed_ofCobordism (W := W)).limits (Bordism.limits x y) =
      SliceDatum.limits (K.classEquiv.symm (x ())) (K.classEquiv.symm (y ())) :=
  isReindexed_ofCobordism.limits_eq (by rintro (_ | _) <;> exact .rfl)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **The energy of the solutions of dimension zero** on paths of equations. -/
theorem exists_limitEnergy_ofCobordism {Q : Perturbation F} {R : ℝ}
    (hQ : (ofCobordism W).IsLateTerm Q R) :
    ∃ (c : ℝ) (e : K.Generator → ℝ), ∀ {P : Family F (Unit × ℝ)} {z} {x y : Unit → K.Generator},
      P.IsOver (ofCobordism W) Q →
        z ∈ (P.problem fun _ _ => ()).solutions
            {z | z.2 ∈ (ofCobordism W).withLimits (limits x y)} →
          (P.problem fun _ _ => ()).HasDimension z 0 →
            (ofCobordism W).limitEnergy (limits x y) (F.charge z.2) =
              c + (e (x ()) - e (y ())) := by
  have hV := isReindexed_ofCobordism (W := W)
  have : Nonempty M := ⟨(W.endAt (.inr 0)).map (1, Classical.arbitrary K.datum.Slice)⟩
  obtain ⟨R', hQ⟩ := hQ.exists_isSliceTermAfter
  obtain ⟨c, e, h⟩ := QuaternionBundle.Cobordism.exists_limitEnergy_eq.{0, 0} T.finrank_eq
    finrank_euclideanSpace_fin W K.isRegular (Q := Q) ⟨R', fun k => by
      rcases k with k | k <;> obtain rfl := Subsingleton.elim 0 k
      exacts [hQ (.inl ()), hQ (.inr ())]⟩
  refine ⟨c - Real.pi ^ 2 / 4, fun s => e (K.classEquiv.symm s), fun {P z x y} hP hz hd => ?_⟩
  have hz' : z.2 ∈ (ofCobordism W).withLimits (limits x y) := hz.2
  rw [hV.withLimits_eq (hV.heq_limits _)] at hz'
  rw [hV.limitEnergy_eq]
  rw [limits_ofCobordism] at hz' ⊢
  have h2 : z.2 ∈ W.between (fun _ => K.classEquiv.symm (x ()))
      fun _ => K.classEquiv.symm (y ()) := by
    convert hz' using 1
    refine congrArg (withLimits W) (funext fun k => ?_)
    rcases k with k | k <;> rfl
  have h3 := h hP.fixedTerm_eq (hP.posDef z.1) (F.theory.isCondition_of_subsingleton fun _ _ => ())
    hz.1.isField hz.1.equation_eq_zero h2 hd
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => K.datum) (fun _ => K.datum) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact K.isRegular
  have hS (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ => K.datum) (fun _ => K.datum) k : SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace K.datum.Slice)
  have hs := (hV.isOver_iff.1 hP).isAdapted.exists_isSolutionAfter hz.1.isField.1
    hz.1.equation_eq_zero
  refine (tendsto_nhds_unique (W.tendsto_energy hz.1.isField.1 hz' hs
    (integrable_chargeDensity hN' hz.1.isField.1 hz' hs)) h3).trans ?_
  rw [finrank_prod, finrank_zero_of_subsingleton, finrank_self]
  push_cast
  ring

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
