/-
The numbers of solutions over a cobordism between two slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EndsMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ProductEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndTerm

/-!
# Numbers of solutions over a cobordism

A cobordism between two slices is a bordism between one slice and one slice.  The numbers of regular
solutions over it, with coherent signs, commute with the differentials.  Over the product of a slice
with the line they induce the identity of the homology, or its negative.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_isCoherent_differential_mul`: **maps
  of complexes**.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.exists_isCoherent_homologyMap`: **products**.
-/

open Function Manifold Matrix Module Set
open scoped ContDiff
open FurtherProofs.InstantonKnot (productSign_mul_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism
open QuaternionBundle.Ends (isReindexed_ofCobordism ofCobordism)

variable {K₁ K₀ : FloerSlice} {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] [T2Space M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {W : F.Cobordism (fun _ : Fin 1 => K₁.datum) fun _ : Fin 1 => K₀.datum}
  {P : Family F Unit} {R : ℝ}

/-- Coherent signs over a cobordism between two slices are those of a bordism. -/
private theorem exists_isCoherent_entries (hP : P.IsCylindrical W) :
    ∃ (o : ∀ x, P.Signs ((ofCobordism (K := K₁) (K' := K₀) W).withLimits x))
      (o' : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)),
      IsCoherent (fun _ => 0) (fun _ => 0) P o ∧
      QuaternionBundle.Ends.IsCoherent W (fun _ => 0)
        (fun | .inl _ => K₁.degree | .inr _ => K₀.degree)
        (fun | .inl _ => K₁.signs | .inr _ => K₀.signs) P o' ∧
      entries o (P.problem fun _ _ => ()) univ = fun x y => (P.problem fun _ _ => ()).number
        {z | z.2 ∈ W.between (fun _ => x ()) fun _ => y ()}
          (o' (fun | .inl _ => x () | .inr _ => y ())).sgn := by
  have h1 := isReindexed_ofCobordism (K := K₁) (K' := K₀) W
  obtain ⟨o, ho⟩ : ∃ o : ∀ x, P.Signs ((ofCobordism (K := K₁) (K' := K₀) W).withLimits x),
      IsCoherent (fun _ => 0) (fun _ => 0) P o :=
    Bordism.exists_isCoherent
      (injective_of_subsingleton _) (injective_of_subsingleton _) (h1.isCylindrical hP)
  refine ⟨o, h1.symm.signs o, ho, h1.symm.isCoherent (fun k => ?_) (fun k => ?_) (fun k => ?_) ho,
    funext₂ fun x y => ?_⟩
  · rcases k with k | k <;> rfl
  · rcases k with k | k <;> rfl
  · rcases k with k | k <;> rfl
  · have h2 := h1.symm.number_signs (o := o) (c := fun _ _ => ()) (U := univ) (x := limits x y)
      (x' := fun | .inl _ => x () | .inr _ => y ()) fun k => by rcases k with k | k <;> rfl
    have h3 : W.between (fun _ => x ()) (fun _ => y ()) = QuaternionBundle.Ends.withLimits W
        (fun | .inl _ => x () | .inr _ => y ()) :=
      congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => by rcases k with k | k <;> rfl)
    exact h2.symm.trans (congrArg ((P.problem fun _ _ => ()).number · _) (ext fun z =>
      (and_iff_left trivial).trans (h3 ▸ Iff.rfl : _ ↔ _)))

omit [MeasurableSpace M] [BorelSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] in
/-- **The numbers of solutions over a cobordism** between two slices commute with the differentials,
if the solutions are regular and those of small dimension have limits without bubbles. -/
theorem QuaternionBundle.Cobordism.exists_isCoherent_differential_mul
    {I : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))}
    [I.Boundaryless] (hI : I = 𝓘(ℝ, ℝ).prod (𝓡 3)) [OrbifoldSpace I M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {W : F.Cobordism (fun _ : Fin 1 => K₁.datum) fun _ : Fin 1 => K₀.datum} {P : Family F Unit}
    {ν : ℕ} (hν : 1 < ν) (hL : P.HasInnerLimits W univ ν)
    (h : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hP : P.IsCylindrical W)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} 1) :
    ∃ o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x),
      QuaternionBundle.Ends.IsCoherent W (fun _ => 0)
        (fun | .inl _ => K₁.degree | .inr _ => K₀.degree)
        (fun | .inl _ => K₁.signs | .inr _ => K₀.signs) P o ∧
      let n : Matrix K₁.Generator K₀.Generator ℤ := fun s t => (P.problem fun _ _ => ()).number
        {z | z.2 ∈ W.between (fun _ => s) fun _ => t} (o (fun | .inl _ => s | .inr _ => t)).sgn
      K₁.differential * n = n * K₀.differential := by
  subst hI
  have h1 := isReindexed_ofCobordism (K := K₁) (K' := K₀) W
  obtain ⟨o, o', ho, ho', hn⟩ := exists_isCoherent_entries hP
  refine ⟨o', ho', ?_⟩
  have h2 : {_l : Unit | (-1 : ℝ) ≤ 1} = univ := eq_univ_of_forall fun _ => by norm_num
  have h3 : {_l : Unit | (-1 : ℝ) < 0} = univ := eq_univ_of_forall fun _ => by norm_num
  let c : Entries (fun _ : Unit => K₁) fun _ : Unit => K₀ :=
    entries o (P.problem fun _ _ => ()) univ
  have h4 : c.differentialRight (fun _ => 0) = c.differentialLeft fun _ => 0 := by
    funext x y
    have h5 := (ho.number_level_eq_of_hasInnerLimits (φ := fun _ => -1) (c := 1)
      (h1.isCylindrical hP) hν (h2 ▸ hL.of_isReindexed h1) h contDiff_const one_pos
      (h2 ▸ isCompact_univ) (fun x => (hr (h1.limits x)).mono fun z hz =>
        (h1.withLimits_eq (h1.heq_limits x)).subset hz.1) (fun x z hz =>
          absurd (Problem.mem_solutions_level.1 hz).2 (by norm_num)) x y).2
    have h6 : boundarySign Unit * (c.differentialRight (fun _ => 0) x y +
        (-1) ^ (finrank ℝ Unit + 1) * c.differentialLeft (fun _ => 0) x y) = 0 := by
      rw [h3] at h5
      exact h5.symm.trans (finsum_eq_zero_of_forall_eq_zero fun z =>
        absurd (Problem.mem_solutions_level.1 z.out.2).2 (by norm_num))
    rw [boundarySign, finrank_zero_of_subsingleton, pow_zero, mul_one, zero_add, pow_one,
      neg_one_mul, ← sub_eq_add_neg, mul_eq_zero,
      or_iff_right (left_ne_zero_of_mul_eq_one productSign_mul_self), sub_eq_zero] at h6
    exact h6
  have h6 := congrArg Entries.matrix h4
  rw [Entries.matrix_differentialRight, Entries.matrix_differentialLeft, show c = _ from hn] at h6
  exact h6

omit [MeasurableSpace M] [BorelSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] in
/-- **The numbers of solutions over the product** of the line with a slice induce the identity or
its negative. -/
theorem QuaternionBundle.Cobordism.exists_isCoherent_homologyMap {K : FloerSlice}
    {I : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))}
    [I.Boundaryless] (hI : I = 𝓘(ℝ, ℝ).prod (𝓡 3)) [OrbifoldSpace I M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {W : F.Cobordism (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum} {P : Family F Unit}
    {R : ℝ} (hM : HasIndexStep 4 I M)
    (h : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsCylindrical W) (hR : 0 < R) (hs : P.IsSlicedAfter W 0 R)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x} 0)
    {j : OpenPartialHomeomorph (ℝ × K.datum.Slice) M} (hjs : j.source = univ)
    (hjt : j.target = univ) (hj : K.datum.bundle.cylinder.AgreesAlong F.toMetricBundle j) {b : ℝ}
    (hb : 0 ≤ b) (hi : ∀ p, p.1 < 0 → (W.endAt (.inl 0)).map p = j p)
    (hout : ∀ p, 0 < p.1 → (W.endAt (.inr 0)).map p = j (b + p.1, p.2)) :
    ∃ o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x),
      QuaternionBundle.Ends.IsCoherent W (fun _ => 0)
        (fun | .inl _ => K.degree | .inr _ => K.degree)
        (fun | .inl _ => K.signs | .inr _ => K.signs) P o ∧
      let n : Matrix K.Generator K.Generator ℤ := fun s t => (P.problem fun _ _ => ()).number
        {z | z.2 ∈ W.between (fun _ => s) fun _ => t} (o (fun | .inl _ => s | .inr _ => t)).sgn
      K.differential * n = n * K.differential ∧
        ∃ e : ℤˣ, FloerSlice.homologyMap n = (e : ℤ) • .id _ := by
  subst hI
  have h1 := isReindexed_ofCobordism (K := K) (K' := K) W
  obtain ⟨o, o', ho, ho', hn⟩ := exists_isCoherent_entries hP
  have hc : ((ofCobordism (K := K) (K' := K) W).toModel hM h).IsCount
      ((ofCobordism (K := K) (K' := K) W).toModel hM h).ends.slicedData (fun _ => 0) (fun _ => 0)
        (entries o (P.problem fun _ _ => ()) univ) := by
    obtain rfl : ‹MeasurableSpace M› = borel M := BorelSpace.measurable_eq
    let _ := borel M
    have : BorelSpace M := ⟨rfl⟩
    exact ⟨P, o, h1.isCylindrical hP, ⟨R, ((h1.isSlicedAfter hs).isSliced hR hR).mem_slicedData⟩,
      fun x => (h1.withLimits_eq (h1.heq_limits x)).symm ▸ hr (h1.limits x), ho, rfl⟩
  rw [hn] at hc
  obtain ⟨X, hX⟩ := K.exists_isCylinder
  obtain ⟨a, ha⟩ := hX.exists_isIsomorphism_toBordism (W := ofCobordism (K := K) (K' := K) W) hM h
    hjs hjt hj hb hi hout
  exact ⟨o', ho', hc.of_slicedData.matrix_mul, ha.exists_eq_smul hX.isMap hc.of_slicedData.isMap⟩

end FurtherProofs.Orbifold
