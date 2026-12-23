/-
The numbers of solutions for any equations with unique continuation on four-orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates

/-!
# Numbers for equations with unique continuation

The numbers of solutions on a bordism can be computed from any data with unique continuation, up to
homotopy and sign.  So can the map of homology which a bordism between two slices induces.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.isHomotopic_number`: the numbers.
* `FurtherProofs.Orbifold.Bordism.Model.IsCount.matrix_mul`: they commute with the differentials.
* `FurtherProofs.Orbifold.Bordism.Model.IsCount.isMap`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.isMap_number`: the map.
-/

open Function Manifold Matrix Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism
open FurtherProofs.InstantonKnot (basisSign_of_subsingleton)

section Numbers

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {M : Type} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ}

/-- Numbers for sliced data are numbers for data with unique continuation. -/
theorem Bordism.Model.IsCount.of_slicedData {X : Bordism N N'} {m : X.Model} {c : Entries N N'}
    (h : m.IsCount m.ends.slicedData r r' c) : m.IsCount m.ends.continuationData r r' c :=
  let ⟨P, o, h1, ⟨R, h2⟩, h3⟩ := h
  ⟨P, o, h1, ⟨R, fun l => QuaternionBundle.Ends.slicedData_subset
    (fun _ h => m.exists_time_pos (isClopenOnStrata h)) (h2 l)⟩, h3⟩

/-- The numbers of solutions for data with unique continuation are homotopic to those of the
bordism. -/
private theorem Bordism.Model.IsCount.isHomotopic_of_isCount [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'} {m : X.Model} {c c' : Entries N N'}
    (h : m.IsCount m.ends.continuationData r r' c') (hc : X.IsCount r r' c) :
    Entries.IsHomotopic r r' c c' := by
  obtain ⟨m', hm'⟩ := hc.exists_model
  obtain ⟨c₀, h1, h2⟩ := X.isIsomorphism_refl.exists_isCount m' m hc.1 hc.2.1
  have hM (U : Set X.Space) (hU : IsClopen U) := m.exists_time_pos (isClopenOnStrata hU)
  exact (X.isIsomorphism_refl.isHomotopic_of_model hc.1 hc.2.1 hm' h1).trans
    (Model.IsCount.isHomotopic (c := Bool.rec c₀ c') (Bool.rec h2.of_slicedData h)
      (fun _ _ => QuaternionBundle.Ends.continuationData_mono)
      QuaternionBundle.Ends.mem_continuationData_congr hc.1 hc.2.1 fun hQ σ =>
        comparisonLaws_of_isContinuationClass σ X.isLocallyDouble.hasIndexStep (by norm_num)
          (fun _ => m.exists_time_pos)
          QuaternionBundle.Ends.isContinuationClass_continuationData
            (QuaternionBundle.Ends.isPathClosed_continuationData hM hQ))

/-- The numbers of solutions for data with unique continuation are counts on the bordism. -/
theorem QuaternionBundle.Ends.SignSystem.isCount_number (σ : Bordism.SignSystem W Q r r')
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) {R : ℝ}
    (hPR : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) :
    (W.toModel hM h).IsCount (W.toModel hM h).ends.continuationData r r' fun x y =>
      σ.number hP univ (limits x y) := by
  obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
  let _ := borel M
  let e : Unit ≃L[ℝ] Λ := .equivOfInverse 0 0 (fun _ => rfl) fun _ => Subsingleton.elim _ _
  have h1 (x : ∀ k, (slice N N' k).CriticalClass) :
      ((P.comp e.contDiff).problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ univ}
        ((σ.signs hP x).change e).sgn = σ.number hP univ x := by
    refine (((σ.isCoherent hP).isInvariant x).number_change e (.refl ℝ Unit)
      (F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const) univ).trans ?_
    rw [basisSign_of_subsingleton, basisSign_of_subsingleton, one_mul, one_mul]
    rfl
  exact ⟨P.comp e.contDiff, fun x => (σ.signs hP x).change e, hP.toIsCylindrical.comp e.contDiff,
    ⟨R, fun l => hPR (e l)⟩, fun x => (hr x).change e (.refl ℝ Unit), (σ.isCoherent hP).change e,
      funext₂ fun x y => (h1 _).symm⟩

/-- **The numbers of solutions for any data with unique continuation** on an orbifold with ends are
homotopic to those of the bordism. -/
theorem QuaternionBundle.Ends.SignSystem.isHomotopic_number [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (σ : Bordism.SignSystem W Q r r')
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) {R : ℝ}
    (hPR : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {c : Entries N N'} (hc : IsCount (W.toBordism hM h) r r' c) :
    Entries.IsHomotopic r r' c fun x y => σ.number hP univ (limits x y) :=
  (σ.isCount_number hM h hP hPR hr).isHomotopic_of_isCount hc

end Numbers

variable {N K : FloerSlice}

/-- The numbers of solutions differ from those for regular data by a homotopy. -/
private theorem Bordism.Model.IsCount.exists_isCount
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => K}
    {m : X.Model} {c : Entries (fun _ : Unit => N) fun _ : Unit => K}
    (h : m.IsCount m.ends.continuationData (fun _ => 0) (fun _ => 0) c) :
    ∃ (c' : Entries (fun _ : Unit => N) fun _ : Unit => K) (e : ℤˣ)
      (b : Matrix N.Generator K.Generator ℤ), X.IsCount (fun _ => 0) (fun _ => 0) c' ∧
        c.matrix = e • c'.matrix + (N.differential * b + b * K.differential) := by
  obtain ⟨c', hc'⟩ := X.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨e, b, hb⟩ := (h.isHomotopic_of_isCount hc').exists_matrix
  exact ⟨c', e, b, hc', hb⟩

/-- **The numbers of solutions for any data with unique continuation** commute with the
differentials. -/
theorem Bordism.Model.IsCount.matrix_mul {X : Bordism (fun _ : Unit => N) fun _ : Unit => K}
    {m : X.Model} {c : Entries (fun _ : Unit => N) fun _ : Unit => K}
    (h : m.IsCount m.ends.continuationData (fun _ => 0) (fun _ => 0) c) :
    N.differential * c.matrix = c.matrix * K.differential := by
  obtain ⟨c', e, b, hc', hb⟩ := h.exists_isCount
  have hN := N.differential_mul_self
  have hK := K.differential_mul_self
  have h3 : N.differential * c.matrix = e • (N.differential * c'.matrix) +
      N.differential * b * K.differential := by
    rw [hb, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, hN, Matrix.zero_mul, zero_add,
      Matrix.mul_smul, Matrix.mul_assoc]
  have h4 : c.matrix * K.differential = e • (c'.matrix * K.differential) +
      N.differential * b * K.differential := by
    rw [hb, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc b, hK, Matrix.mul_zero, add_zero,
      Matrix.smul_mul]
  rw [h3, h4, hc'.matrix_mul]

/-- The numbers of solutions for any data with unique continuation induce the map. -/
theorem Bordism.Model.IsCount.isMap {X : Bordism (fun _ : Unit => N) fun _ : Unit => K}
    {m : X.Model} {c : Entries (fun _ : Unit => N) fun _ : Unit => K}
    (h : m.IsCount m.ends.continuationData (fun _ => 0) (fun _ => 0) c) :
    X.IsMap (FloerSlice.homologyMap c.matrix) := by
  obtain ⟨c', e, b, hc', hb⟩ := h.exists_isCount
  exact ⟨c', e, hc', FloerSlice.homologyMap_eq_smul hc'.matrix_mul h.matrix_mul hb⟩

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => K)
    (endSign Unit Unit)} {Q : Perturbation F}

/-- **The numbers of solutions on an orbifold with two ends** induce the map of the bordism. -/
theorem QuaternionBundle.Ends.SignSystem.isMap_number
    (σ : Bordism.SignSystem W Q (fun _ => 0) fun _ => 0)
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (h : ∀ U : Set M, IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    {P : Family F Λ} (hP : P.IsOver W Q) {R : ℝ}
    (hPR : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0) :
    (W.toBordism hM h).IsMap (FloerSlice.homologyMap fun x y =>
      σ.number hP univ (limits (fun _ => x) fun _ => y)) :=
  (σ.isCount_number hM h hP hPR hr).isMap

end FurtherProofs.Orbifold
