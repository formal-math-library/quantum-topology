/-
The numbers of rigid triangles of generic families with the vertices permuted.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassFinite
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.GenericCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.ReversedPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedLevels
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedRegular

/-!
# Cyclic symmetry of triangle counts

A family over the triangle for three tori, changed deep in its ends and read through the
automorphism that permutes the vertices, is one for the tori permuted.  Where the change keeps the
rigid triangles and their regularity, every generic property of the families for the permuted tori
holds for one that has as many rigid triangles of each multiplicity as the given family.

## Main results

* `FurtherProofs.FloerNaturality.exists_generic_turned`: the generic families.
-/

open Complex Filter Function Metric Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold Topology ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D Jab A) (hB : HasPositiveIndexOn D Jbc B)
  (hC : HasPositiveIndexOn D Jac C)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R T : ℝ}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R) (hRT : R < T) {M : ℕ}
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
  (hT : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p (moveEnds T (vertexPaths Jab Jbc Jac) K)
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u)) ∧
    (IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ).ncard =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).ncard))
  {q : D.Surface} {Λ : Set ℤ}
  (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
    ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
include hij hjl hil hab hbc hac m₀ hp hp' hA hB hC hK hR hRT h0 hT hM

/-- **Cyclic symmetry of triangle counts.** -/
theorem exists_generic_turned
    {Q : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve l) (range ∘ D.curve i)
      (range ∘ D.curve j) Δ.marked Δ.nearDiagonal Δ.metric (fun s => Jac (1 - s)) Jab
      (fun s => Jbc (1 - s)) Q) :
    ∃ L, Q L ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ n ∈ Λ,
      triangleLevelCount (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) q L
          v.1 x.1 y.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          x.1 y.1 v.1 n := by
  set F := moveEnds T (vertexPaths Jab Jbc Jac) K with hF
  have hfam := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F z q (F z q w) = -w := fun z hz =>
    (isNearlySymmetric_moveEnds Δ hK hR hRT.le (mem_puncturedTriangle_of_mem_ball hz)).1.1 0
      (left_mem_Icc.2 zero_le_one)
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hxab := D.transverse i j hij
  have hxac := D.transverse i l hil
  have hxbc := D.transverse j l hjl
  -- the classes for the permuted tori
  have hcls : ∀ {v' : D.Generator l i} {x : D.Generator i j} {y' : D.Generator l j}
      (ψ' : D.TriClass v' x y'), ∃ ψ : D.TriClass x (⟨y'.1, y'.2.2, y'.2.1⟩ : D.Generator j l)
        (⟨v'.1, v'.2.2, v'.2.1⟩ : D.Generator i l), rotateClass ψ = ψ' := fun ψ' =>
    bijective_rotateClass.2 ψ'
  have hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      ((![fun s => Jac (1 - s), Jab, fun s => Jbc (1 - s)] : Fin 3 → _) k) := by
    simp [Fin.forall_fin_succ, hab, isNearlySymmetricPathFor_reverse Δ hac,
      isNearlySymmetricPathFor_reverse Δ hbc]
  have h0' : ∀ v' ∈ {q : D.Generator l i | (⟨q.1, q.2.2, q.2.1⟩ : D.Generator i l) ∈ C}, ∀ x ∈ A,
      ∀ y' ∈ {q : D.Generator l j | (⟨q.1, q.2.2, q.2.1⟩ : D.Generator j l) ∈ B},
      ∀ ψ' : D.TriClass v' x y',
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ' k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (rotateFamily F) ψ', ∀ μ,
      IsTriangleIndex (range ∘ D.curve l) (range ∘ D.curve i) (range ∘ D.curve j) ψ' μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p (rotateFamily F) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) v'.1 x.1 y'.1 u) := by
    intro v' hv' x hx y' hy' ψ' hψ' u hu μ hμ
    obtain ⟨ψ, rfl⟩ := hcls ψ'
    obtain ⟨w, rfl⟩ := rotateTriangle.surjective u
    have hw := (rotateTriangle_mem_triangleModuli_iff hsq).1 hu
    obtain ⟨hnn, hreg⟩ := (hT x hx _ hy' _ hv' ψ fun z hz k hk => hψ' z hz k
      (isTriangleMultiplicity_rotateClass_iff.2 hk)).1 w hw μ
        ((isTriangleIndex_rotateClass_iff ha hb hc hxab hxac hxbc).1 hμ)
    exact ⟨hnn, fun h => isRegularTriangle_rotate_moveEnds Δ hij hjl hil hab hbc hac hK hR hRT hp
      hp' hw (hreg h)⟩
  obtain ⟨L, hL, hcount⟩ := exists_generic_triangleLevelCount_eq Δ hil.symm hij hjl.symm hJ₀ m₀ hp
    hp' (hasPositiveIndexOn_reverse hil hC) hA (hasPositiveIndexOn_reverse hjl hB) hfam h0'
    (by linarith) (q := q) (Λ := Λ) (fun v' hv' x hx y' hy' ψ' hμ hn hnn z hz k hk => by
      obtain ⟨ψ, rfl⟩ := hcls ψ'
      obtain ⟨n, hnΛ, hn⟩ := hn
      exact hM x hx _ hy' _ hv' ψ ((isTriangleIndex_rotateClass_iff ha hb hc hxab hxac hxbc).1 hμ)
        ⟨n, hnΛ, isTriangleMultiplicity_rotateClass_iff.1 hn⟩
        (fun z hz k hk => hnn z hz k (isTriangleMultiplicity_rotateClass_iff.2 hk)) z hz k
        (isTriangleMultiplicity_rotateClass_iff.1 hk)) hQ
  refine ⟨L, hL, fun x hx y hy v hv n hn => (hcount ⟨v.1, v.2.2, v.2.1⟩ hv x hx
    ⟨y.1, y.2.2, y.2.1⟩ hy n hn).trans ((triangleLevelCount_rotateFamily ha hb hc hxab hxac hxbc hsq
      q n).trans ?_)⟩
  have hdisj : ∀ (L : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (ψ ψ' : D.TriClass x y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ,
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ' → ψ = ψ' := fun L ψ ψ' u hu hu' =>
    hu.2.1.symm.trans hu'.2.1
  simp only [triangleLevelCount, ← and_assoc]
  refine congrArg (Nat.cast (R := ZMod 2))
    (ncard_setOf_exists_eq (hdisj _) (hdisj _) fun ψ hψ => ?_)
  have hψ0 := (hψ.1 0).2 rfl
  by_cases hψM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · refine ⟨?_, finite_triangleModuli_of_le Δ hij hjl hil (J₀ := ![Jab, Jbc, Jac])
      (by simp [Fin.forall_fin_succ, hab, hbc, hac]) m₀ hp hp' hA hB hC hK h0 hx hy hv hψM hψ0,
      (hT x hx y hy v hv ψ hψM).2 hψ0⟩
    have hfin := finite_triangleModuli_of_le Δ hil.symm hij hjl.symm hJ₀ m₀ hp hp'
      (hasPositiveIndexOn_reverse hil hC) hA (hasPositiveIndexOn_reverse hjl hB) hfam h0'
      (x := ⟨v.1, v.2.2, v.2.1⟩) hv hx (v := ⟨y.1, y.2.2, y.2.1⟩) hy (ψ := rotateClass ψ)
      (fun z hz k hk => hψM z hz k (isTriangleMultiplicity_rotateClass_iff.1 hk))
      ((isTriangleIndex_rotateClass_iff ha hb hc hxab hxac hxbc).2 hψ0)
    exact (hfin.preimage rotateTriangle.injective.injOn).subset fun u hu =>
      rotateTriangle_mem_triangleModuli hsq hu
  · have hbd := hM x hx y hy v hv ψ hψ0 ⟨n, hn, (hψ.2 n).2 rfl⟩
    have h₁ : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ = ∅ := eq_empty_iff_forall_notMem.2 fun u hu =>
      hψM (hbd fun z hz k hk => Δ.multiplicity_nonneg_of_trianglePoint hfam
        (x := ⟨v.1, v.2.2, v.2.1⟩) (y := x) (v := ⟨y.1, y.2.2, y.2.1⟩) (rotateClass ψ)
        ⟨⟨_, rotateTriangle_mem_triangleModuli hsq hu⟩⟩ z hz k
        (isTriangleMultiplicity_rotateClass_iff.2 hk))
    have h₂ : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ = ∅ := eq_empty_iff_forall_notMem.2 fun u hu =>
      hψM (hbd (Δ.multiplicity_nonneg_of_trianglePoint hK ψ ⟨⟨u, hu⟩⟩))
    rw [h₁, h₂]
    exact ⟨finite_empty, finite_empty, rfl⟩

end FurtherProofs.FloerNaturality
