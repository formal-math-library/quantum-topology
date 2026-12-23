/-
Null-homotopies from reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.ChainMaps

/-!
# Null-homotopies from reflections

A reflection of a bordism changes the signs of the numbers of solutions.  So a path between data and
their image under the reflection gives a homotopy between twice these numbers and zero.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_isRegularIn`: regular data exist.
* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.exists_nullHomotopy`: **the homotopy**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  {σ : SignSystem W Q o₀ r r'}

/-- The sign of the boundary of a homotopy is one or minus one. -/
theorem homotopySign_mul_self (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] : homotopySign Λ * homotopySign Λ = 1 := by
  have h1 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
      lastSign V * lastSign V = 1 := by
    rcases lastSign_eq V with h | h <;> rw [h] <;> rfl
  have h2 (n : ℕ) : ((-1) ^ n * (-1) ^ n : ℤ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc _ = lastSign Λ * lastSign Λ * (lastSign Unit * lastSign Unit) *
        (productSign Unit ℝ * productSign Unit ℝ * ((-1) ^ Module.finrank ℝ (Λ × ℝ) *
          (-1) ^ Module.finrank ℝ (Λ × ℝ))) := by rw [homotopySign, boundarySign]; ring
    _ = 1 := by rw [h1, h1, productSign_mul_self, h2]; rfl

/-- **Regular data exist** in sets which contain the given metric with the term `Q`. -/
theorem ComparisonLaws.exists_isRegularIn (h : ComparisonLaws σ 𝒟) {P : Family F Unit}
    (hP : P.IsOver W Q) (hQ : (1, Q.toFun) ∈ 𝒟) : ∃ p : Family F Unit, p.IsRegularIn W Q 𝒟 0 := by
  have h1 : (Q.family Unit).IsIn W Q 𝒟 := by
    refine ⟨⟨⟨fun _ _ => Matrix.PosDef.one, ?_, ?_⟩, rfl, fun _ _ _ => .of_forall fun _ => rfl⟩,
      fun l => (Q.family_term l).symm ▸ hQ⟩
    · exact hP.fixedTerm_eq ▸ hP.isAdapted
    · obtain ⟨R, h1, -⟩ := hP.exists_isLocalOver
      exact ⟨R, hP.fixedTerm_eq ▸ h1, Empty.rec⟩
  obtain ⟨p, hp, -, hr⟩ := h.exists_isRegularTo h1 (k := 0) isOpen_univ (toFinite _).isCompact
    isOpen_empty frontier_univ.subset zero_le_one fun x z hz => hz.2.2.elim
  exact ⟨p, hp, fun x => (hr x).mono fun z hz => ⟨hz, subset_closure trivial⟩⟩

end

variable {N N' : FloerSlice} {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N')
  (endSign Unit Unit)} {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
  {σ : SignSystem W Q o₀ r r'} {p : Family F Unit}

open Entries in
/-- **Twice the numbers of solutions are homotopic to zero** on a bordism with a reflection.  The
homotopy is a path to data off the support of the reflection, there and back, and a path between
these and their image. -/
theorem ComparisonLaws.exists_nullHomotopy (h : ComparisonLaws σ 𝒟) (h' : ComparisonLaws σ 𝒟')
    {C K : Set M} (hQ : (1, Q.toFun) ∈ 𝒟') (hQK : Disjoint Q.support K) (hC : IsCompact C)
    (hCK : C ⊆ interior K) {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C) (hs : (hi.isEquivalence 0 hC).HasSign (-1))
    (h𝒟 : ∀ z ∈ 𝒟', z ∈ 𝒟 ∧ F.IsTermOff K z.2 ∧ hi.image z ∈ 𝒟) (hp : p.IsRegularIn W Q 𝒟 0) :
    ∃ (q q' : Family F Unit) (u v : Entries (fun _ : Unit => N) fun _ : Unit => N'),
      q.IsRegularIn W Q 𝒟' 0 ∧ q'.IsRegularIn W Q 𝒟 0 ∧
        (q'.metric (), q'.term ()) = hi.image (q.metric (), q.term ()) ∧
          IsPathNumber σ 𝒟 p q u ∧ IsPathNumber σ 𝒟 q q' v ∧
            N'.orientation.differential ∘ₗ (v + 2 • u).chainMap +
                (v + 2 • u).chainMap ∘ₗ N.orientation.differential =
              (-2 * homotopySign Unit : ℂ) • chainMap fun x y =>
                (σ.number hp.toIsOver univ (limits x y) : ℂ) := by
  obtain ⟨q, hq⟩ := h'.exists_isRegularIn hp.toIsOver hQ
  have hq1 : q.IsRegularIn W Q 𝒟 0 := ⟨⟨hq.toIsOver, fun l => (h𝒟 _ (hq.mem l)).1⟩, hq.isRegularTo⟩
  obtain ⟨q', hq', h1⟩ := hq.exists_image hC hCK hQK hi fun z hz => (h𝒟 z hz).2
  obtain ⟨u, hu⟩ := h.exists_isPathNumber hp hq1
  obtain ⟨v, hv⟩ := h.exists_isPathNumber hq1 hq'
  refine ⟨q, q', u, v, hq, hq', h1 (), hu, hv, ?_⟩
  rw [← chainMap_differentialLeft _ r', ← chainMap_differentialRight _ r]
  refine Finsupp.lhom_ext fun s z => Finsupp.ext fun t => ?_
  have h2 := h.number_sub_eq hp.toIsOver hq1.toIsOver hu (fun _ => s) fun _ => t
  have h3 := h.number_sub_eq hq1.toIsOver hq'.toIsOver hv (fun _ => s) fun _ => t
  have h4 := congrArg (Int.cast (R := ℂ)) <| σ.number_eq_mul hq1.toIsOver hq'.toIsOver
    (fun e => (Sum.elim (fun _ => N) (fun _ => N') e).isRegular) hC hCK hQK
      (fun l => (h𝒟 _ (hq.mem l)).2.1) hi hs h1 univ (limits (fun _ => s) fun _ => t)
  rw [Int.cast_mul, Int.cast_neg, Int.cast_one] at h4
  have h5 : (homotopySign Unit : ℂ) * homotopySign Unit = 1 := by
    exact_mod_cast homotopySign_mul_self Unit
  have h6 : (v + 2 • u).differentialLeft r' (fun _ => s) (fun _ => t) =
      v.differentialLeft r' (fun _ => s) (fun _ => t) +
        2 * u.differentialLeft r' (fun _ => s) fun _ => t := by
    simp [differentialLeft, signedSum, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm]
  have h7 : (v + 2 • u).differentialRight r (fun _ => s) (fun _ => t) =
      v.differentialRight r (fun _ => s) (fun _ => t) +
        2 * u.differentialRight r (fun _ => s) fun _ => t := by
    simp [differentialRight, signedSum, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm]
  simp only [chainMap, AdmissibleFloer.mapOfMatrix_single_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h6, h7]
  linear_combination (-z * (v.differentialRight r (fun _ => s) (fun _ => t) +
    v.differentialLeft r' (fun _ => s) (fun _ => t) + 2 * (u.differentialRight r (fun _ => s)
      (fun _ => t) + u.differentialLeft r' (fun _ => s) fun _ => t))) * h5 +
        z * homotopySign Unit * (h4 - h3 - 2 * h2)

end FurtherProofs.InstantonKnot.Bordism
