/-
Sliced equations on bundles which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Products

/-!
# Sliced equations on related bundles

Let two bundles over an orbifold with ends be the same near a closed set, which contains the ends.
If the terms of a family lie in this set, and on one bundle they depend on the slices of products
only, then so they do on the other bundle.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.mem_slicedData`: **sliced equations**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isSliceTermAfter`: the terms far out.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Systems of products for two frames with the same metric. -/
theorem MetricFrame.IsIdentification.isProductSystem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n} (h : T'.IsIdentification T (.refl X))
    {κ : Type*} {Ω : Set X} {t : κ → X → ℝ} {N : κ → Set X} {J : κ → Set ℝ}
    (hT : T.IsProductSystem Ω t N J) : T'.IsProductSystem Ω t N J :=
  { hT with
    isProduct := fun k => by
      have h1 := (hT.isProduct k).image h.symm (subset_univ _)
      rwa [show (OpenPartialHomeomorph.refl X).symm '' N k = N k from image_id _] at h1 }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M} {W : F.Ends N ε} {R : ℝ}

namespace QuaternionBundle.IsRelative

variable (h : F'.IsRelative F C) (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C)

/-- **Sliced equations** are sliced on the other bundle. -/
theorem mem_slicedData {P : Family F Λ} (hP : P.IsWithin C) {l : Λ}
    (hl : (P.metric l, P.term l) ∈ W.slicedData R) :
    ((h.carryFamily hC hP).metric l, (h.carryFamily hC hP).term l) ∈
      (h.ends W hW).slicedData R := by
  obtain ⟨r, r', h0, hrr', hr', η, Ω, t, N', J', h1, h2⟩ := hl
  obtain ⟨χ, hχ1, hχ⟩ := h.exists_cutoff hC
  have h3 {A : M → FormSpace} (hA : F'.IsConnection A) :
      (h.carryFamily hC hP).term l A = P.term l fun x => χ x • A x :=
    h.term_carryFamily hC hP (hχ A hA) hA (fun x hx => by simp [hχ1 x hx]) l
  refine ⟨r, r', h0, hrr', hr', η, Ω, t, N', J', ⟨?_, h1.eq_one, h1.mem, h1.exists_eq⟩,
    fun hA hx => ?_, fun k A B x hA hB hx hAB => ?_⟩
  · exact (MetricFrame.isProductSystem_stretch _).2 (h.isIdentification_frame.isProductSystem
      ((MetricFrame.isProductSystem_stretch _).1 h1.toIsProductSystem))
  · exact (congrFun (h3 hA) _).trans (h2.eq_zero (hχ _ hA) hx)
  · refine (congrFun (h3 hA) _).trans (Eq.trans ?_ (congrFun (h3 hB) _).symm)
    exact h2.eq_of_slice k (hχ _ hA) (hχ _ hB) hx fun y hy hyx => by rw [hAB y hy hyx]

/-- **Far out** the terms are those of the slices on both bundles. -/
theorem isSliceTermAfter {P : Perturbation F} (hP : P.IsWithin C) {k : κ} (hR : 0 ≤ R)
    (hl : (W.toEnd k).IsSliceTermAfter P.toFun R) :
    ((h.ends W hW).toEnd k).IsSliceTermAfter (h.carryTerm hC hP).toFun R := by
  obtain ⟨χ, hχ1, hχ⟩ := h.exists_cutoff hC
  intro A hA t y ht
  rw [h.carryTerm_eq hC hP (hχ A hA) hA fun x hx => by simp [hχ1 x hx]]
  refine (hl _ (hχ A hA) t y ht).trans (congrArg (fun a => liftForm ((N k).term.toFun a y))
    (funext fun z => PiLp.ext fun i => ?_))
  have hz := ((W.endAt k).mem_source_map (t, z)).2 (hR.trans_lt ht)
  have h1 : 0 < W.time ((W.endAt k).map (t, z)) :=
    (hR.trans_lt ht).trans_eq (W.isEndSystem.apply_map k _ hz).symm
  show (χ ((W.endAt k).map (t, z)) • A ((W.endAt k).map (t, z))) i.succ = _
  rw [hχ1 _ (hW _ h1), one_smul]
  rfl

end QuaternionBundle.IsRelative

end FurtherProofs.Orbifold
