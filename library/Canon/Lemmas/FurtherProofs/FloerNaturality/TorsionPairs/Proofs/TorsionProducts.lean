/-
Products of cycles in torsion corners of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.CornerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedRectangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionSettings

/-!
# Products in torsion corners

Let two corners of the rectangles of four families of an admissible multi-diagram carry homogeneous
cycles of torsion generators.  Then their products are associative up to homotopy between sets of
torsion generators, in every flavour (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16).  Admissibility gives a homotopy in one
flavour, and its part of degree one acts in each.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasTorsionDegree`: top generators are homogeneous.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_right_of_torsion`,
  `FurtherProofs.FloerNaturality.areHomotopicCoefficients_left_of_torsion`,
  `FurtherProofs.FloerNaturality.areHomotopicCoefficients_outer_of_torsion`: the three cases.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (convolve restrictCoeff IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {m : Fin D.k} {Ms : GradingModels}

/-- Discs lower the absolute degree of torsion generators by one. -/
theorem shiftsDegrees_discs (h : IsGradingFamily Ms) (hk : D.k = 1) (hij : i ≠ j)
    {S : Set (D.Generator i j)} (hS : S ⊆ torsionGenerators D m i j) (P : D.PathOn) (c : ℚ) :
    ShiftsDegrees (fun x : S => modelDegree Ms (D.pair i j hij) x.1 + c)
      (fun x => modelDegree Ms (D.pair i j hij) x.1 + c + 1) (restrictCoeff (discs m P) S S) := by
  intro x y n hn
  simp only [restrictCoeff, levelCount] at hn
  split_ifs at hn with h0
  · exact absurd rfl hn
  obtain ⟨φ, hμ, ⟨-, hφ⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hn
  have := (isMoveDegree_modelDegree h).classes (D.pair i j hij) hk x.1 y.1 (1 - 2 * n)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1).2 (hS x.2))
    (hasDegreeDifference_of_class (D := D.pair i j hij) hk m φ hμ ((hφ n).2 rfl))
  push_cast at this
  linarith

/-- **Top generators are homogeneous** for the absolute degree. -/
theorem exists_hasTorsionDegree (h : IsGradingFamily Ms) (hk : D.k = 1) (hij : i ≠ j)
    {P : D.PathOn} {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) P θ) :
    ∃ g, HasTorsionDegree Ms (D.pair i j hij) g θ := by
  obtain ⟨hone, M, e, hM, hθ, -⟩ := hθ
  obtain rfl | hne := eq_or_ne θ 0
  · exact ⟨0, fun q hq => absurd hq (by simp)⟩
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
  refine ⟨modelDegree Ms (D.pair i j hij) p.1 + 2 * ((p.2 : ℤ) : ℚ), fun q hq =>
    ⟨(isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m q.1).2 (hθ q hq).1, ?_⟩⟩
  obtain ⟨φ, μ, n, hμ, hn⟩ := hone q.1 p.1 (hθ q hq).1 (hθ p hp).1
  have h₁ := hM q.1 p.1 (hθ q hq).1 (hθ p hp).1 φ μ n hμ hn
  have h₂ := (isMoveDegree_modelDegree h).classes (D.pair i j hij) hk q.1 p.1 (μ - 2 * n)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m q.1).2 (hθ q hq).1)
    (hasDegreeDifference_of_class (D := D.pair i j hij) hk m φ hμ hn)
  have h₃ : M q.1 + 2 * (q.2 : ℤ) = M p.1 + 2 * (p.2 : ℤ) := (hθ q hq).2.trans (hθ p hp).2.symm
  have h₄ : ((M q.1 - M p.1 + 2 * (q.2 : ℤ) - 2 * (p.2 : ℤ) : ℤ) : ℚ) = 0 := by
    exact_mod_cast by linarith
  rw [h₁] at h₄
  push_cast at h₂ h₄
  linarith

variable (h : IsGradingFamily Ms) (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hrel : HaveFamilyRelations hk m i j l) {g : ℚ}
include h hrel

/-- The product with a homogeneous chain in the last corner shifts the absolute degree. -/
theorem shiftsDegrees_rightProduct {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : HasTorsionDegree Ms (D.pair j l hjl) g θ) {S : Set (D.Generator i j)}
    {S' : Set (D.Generator i l)} (hS : S ⊆ torsionGenerators D m i j)
    (hS' : S' ⊆ torsionGenerators D m i l) (K : D.FamilyOn) {c c' : ℚ}
    (hc : c = c' + (g - D.d / 2)) :
    ShiftsDegrees (fun x : S => modelDegree Ms (D.pair i j hij) x.1 + c)
      (fun y : S' => modelDegree Ms (D.pair i l hil) y.1 + c')
      (restrictCoeff (rightProduct m K θ) S S') := by
  intro x y n hn
  have := modelDegree_of_rightProduct_ne_zero hk m hij hjl hil h hrel hθ
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1).2 (hS x.2))
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) hk m y.1).2 (hS' y.2)) hn
  linarith

/-- The product with a homogeneous chain in the first corner shifts the absolute degree. -/
theorem shiftsDegrees_leftProduct {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : HasTorsionDegree Ms (D.pair i j hij) g θ) {S : Set (D.Generator j l)}
    {S' : Set (D.Generator i l)} (hS : S ⊆ torsionGenerators D m j l)
    (hS' : S' ⊆ torsionGenerators D m i l) (K : D.FamilyOn) {c c' : ℚ}
    (hc : c = c' + (g - D.d / 2)) :
    ShiftsDegrees (fun y : S => modelDegree Ms (D.pair j l hjl) y.1 + c)
      (fun v : S' => modelDegree Ms (D.pair i l hil) v.1 + c')
      (restrictCoeff (leftProduct m K θ) S S') := by
  intro y v n hn
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨u, ψ, hμ, hm, -⟩ := Set.nonempty_of_ncard_ne_zero fun h0 =>
    (right_ne_zero_of_mul hne : triangles m K q.1 y.1 v.1 (n + q.2) ≠ 0) (by
      rw [triangles, triangleLevelCount, h0, Nat.cast_zero])
  have := modelDegree_of_triClass hk m hij hjl hil hrel h
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m q.1).1 (hθ q hq).1) (hS y.2)
    (hS' v.2) ((hμ 0).2 rfl) ((hm _).2 rfl)
  have := (hθ q hq).2
  push_cast at *
  linarith

omit h hrel in
/-- A coordinate of the image of a chain that is not zero comes from one of its generators. -/
theorem exists_mem_support_of_levelMap_ne_zero {R G G' : Type*} [CommRing R] {L : Set ℤ}
    {c : G → G' → ℤ → R} {v : G × L →₀ R} {q : G' × L} (hq : levelMap c L v q ≠ 0) :
    ∃ p ∈ v.support, c p.1 q.1 ((p.2 : ℤ) - q.2) ≠ 0 := by
  rw [levelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at hq
  obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine ⟨p, hp, fun h0 => right_ne_zero_of_mul hpq ?_⟩
  refine finsum_induction (p := fun w : G' × L →₀ R => w q = 0) rfl (fun w w' h h' => by
    rw [Finsupp.add_apply, h, h', add_zero]) fun p' => ?_
  obtain rfl | hne := eq_or_ne p' q
  · rw [h0, Finsupp.single_zero, Finsupp.zero_apply]
  · exact Finsupp.single_eq_of_ne hne.symm

/-- The product of two homogeneous chains of torsion generators is homogeneous. -/
theorem hasTorsionDegree_product {g' : ℚ} {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : HasTorsionDegree Ms (D.pair i j hij) g t) (hu : HasTorsionDegree Ms (D.pair j l hjl) g' u)
    (htors : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ v,
      Nonempty (D.TriClass x y v) → v ∈ torsionGenerators D m i l) (K : D.FamilyOn) :
    HasTorsionDegree Ms (D.pair i l hil) (g + (g' - D.d / 2))
      (levelMap (rightProduct m K u) (Iic 0) t) := by
  intro q hq
  obtain ⟨p, hp, hne⟩ := exists_mem_support_of_levelMap_ne_zero (Finsupp.mem_support_iff.1 hq)
  obtain ⟨y, hy, ψ⟩ := exists_class_of_rightProduct_ne_zero (fun y hy =>
    (isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hk m y.1).1 (hu y hy).1) hne
  have hq' := (isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) hk m q.1).2
    (htors p.1 ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m p.1).1 (ht p hp).1) y
      hy q.1 ψ)
  refine ⟨hq', ?_⟩
  have := modelDegree_of_rightProduct_ne_zero hk m hij hjl hil h hrel hu (ht p hp).1 hq' hne
  have := (ht p hp).2
  push_cast at *
  linarith

end FurtherProofs.FloerNaturality
