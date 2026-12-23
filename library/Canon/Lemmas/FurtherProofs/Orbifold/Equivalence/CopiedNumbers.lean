/-
The signs and numbers of solutions of copies of families over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueFamilySigns

/-!
# The numbers of solutions of copies

A copy of a family of equations on a four-orbifold with ends has the same solutions.  Their signs
are the same up to one common sign, for any systems of signs, and so are their numbers.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.turn_eq_of_isCopyAt`: the frames of the
  metrics.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.exists_isCarried`: **the signs**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_number_eq`: **the numbers**.
-/

open scoped Quaternion Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {N : Type*} [TopologicalSpace N] [T2Space N] [OrbifoldSpace I' N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {C : Set M} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {P' : Family F' Λ} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Finite κ] {S : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {Q : Perturbation F} {Q' : Perturbation F'}
  {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2} {o₀ : ∀ k, (S k).Signs} {R : ℝ}

namespace QuaternionBundle.IsEquivalence

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ Λ] in
/-- The frames of the metrics of a copy correspond to those of the given metrics. -/
theorem turn_eq_of_isCopyAt (h : F'.IsEquivalence F j U K) {G : T'.Stretch}
    (hGK : ∀ x ∉ K, G.toFun x = 1) {l : Λ} (hG₁ : ∀ x ∈ K, (P.metric l).toFun (j x) = 1)
    (hPP : P'.IsCopyAt l P l j C G.toFun) (x : N) :
    h.turn (P'.metric l) (P.metric l) x = G.toFun x * h.matrix x := by
  rw [turn, hPP.metric_eq]
  by_cases hx : x ∈ K
  · rw [hG₁ x hx, one_mul, inv_one, mul_one]
  · rw [hGK x hx, mul_one, h.matrix_eq_one hx, mul_one, mul_one,
      Matrix.mul_nonsing_inv _ ((P.metric l).det_pos _).ne'.isUnit]

/-- **The signs of the image** of a family are those of the family, up to one common sign. -/
theorem IsImage.exists_isCarried {h : F'.IsEquivalence F j U K}
    (hI : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hl : ∀ l l' x, h.turn (P'.metric l) (P.metric l) x = h.turn (P'.metric l') (P.metric l') x)
    (hS : ∀ k, (S k).term.IsRegular) (σ : W.SignSystem Q r d o₀) (σ' : W'.SignSystem Q' r d o₀)
    (hP : P.IsOver W Q) (hP' : P'.IsOver W' Q') :
    ∃ e : ℤˣ, (∀ V B, (W'.nearSigns (σ'.signs hP') V B).IsCarried
      (e • W.nearSigns (σ.signs hP) V B) hI.ofFamilies.jets.symm (hI.ofFamilies.values 0).symm) ∧
        ∀ (V : Set Λ) x, σ'.number hP' V x = e * σ.number hP V x := by
  have h1 := hI.isMatching_symm (W := W) (W' := W') hj (fun l l' x _ => hl l l' x) 0
  obtain ⟨e, he⟩ := (h1.isCoherent_signs (σ.isCoherent hP)).exists_isMultiple_family
    (σ'.isCoherent hP') hP'.toIsCylindrical hS
  have h2 : (P'.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
    ⟨rfl, rfl, fun _ _ _ => rfl⟩
  exact ⟨e, fun V B z => ⟨⟨(z.1.1, h.carry.symm z.1.2), z.2.1, h1.mem_near z.2.2⟩,
    fun u => h1.fieldOperator_apply z.1 u, fun p q L hL hi =>
      he _ ⟨z.1, W'.near_subset B z.2.2⟩ hL hi⟩, fun V x => (h2.number_eq_mul (he x)).trans
        (congrArg ((e : ℤ) * ·) (hI.number_signs hj (fun l l' x _ => hl l l' x)
          (σ.isCoherent hP) 0 x V))⟩

/-- **The numbers of solutions of a copy** are those of the family, up to one sign. -/
theorem exists_number_eq (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    {G : T'.Stretch} (hG : (T'.stretch G).IsIsometry T j) (hGK : ∀ x ∉ K, G.toFun x = 1)
    (hG₁ : ∀ x ∈ K, ∀ᶠ y in 𝓝 (j x), ∀ l, (P.metric l).toFun y = 1) (hK : ∀ x ∈ K, j x ∉ C)
    (hPP : ∀ l, P'.IsCopyAt l P l j C G.toFun) (hS : ∀ k, (S k).term.IsRegular)
    (σ : W.SignSystem Q r d o₀) (σ' : W'.SignSystem Q' r d o₀) (hP : P.IsOver W Q)
    (hP' : P'.IsOver W' Q') :
    ∃ e : ℤˣ, ∀ (V : Set Λ) x, σ'.number hP' V x = e * σ.number hP V x := by
  have h1 (l) := h.turn_eq_of_isCopyAt hGK (fun x hx => (hG₁ x hx).self_of_nhds l) (hPP l)
  exact ((h.isImage_of_isCopyAt hG hGK hG₁ hPP hK).exists_isCarried hj
    (fun l l' x => (h1 l x).trans (h1 l' x).symm) hS σ σ' hP hP').imp fun _ h => h.2

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
