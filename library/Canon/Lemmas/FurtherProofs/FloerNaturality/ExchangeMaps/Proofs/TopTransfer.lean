/-
Lemmas only: homotopy equivalences that shift the degree take top generators to top generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.TranslateMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TopProduct

/-!
# Homotopy equivalences and top generators

Let the torsion generators of two pairs of circle families lie in one `Spin^c` structure each.  A
map between them that shifts the absolute degree by a constant and is a homotopy equivalence takes
top generators to top generators.

## Main definitions

* `FurtherProofs.FloerNaturality.HasOneTorsionClass`: one structure with torsion generators.

## Main results

* `FurtherProofs.FloerNaturality.isTopGenerator_of_hasHomotopyInverse`.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct leftProduct)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree hasDegreeDifference_of_class)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {a b a' b' : Fin N}

/-- The torsion generators of a pair of families are in one `Spin^c` structure. -/
def HasOneTorsionClass (D : MultiDiagram N) (m : Fin D.k) (a b : Fin N) : Prop :=
  ∀ x y : D.Generator a b, x ∈ torsionGenerators D m a b → y ∈ torsionGenerators D m a b →
    AreInOneSpinClass (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) x y

section Degree

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) (hk : D.k = 1) (hab : a ≠ b)
include hδ hk

/-- A lift of the relative degree of torsion generators has the differences of the degree. -/
theorem sub_eq_of_isTorsionDegree (h : HasOneTorsionClass D m a b) {M : D.Generator a b → ℤ}
    (hM : IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M)
    (x y : torsionGenerators D m a b) :
    δ (D.pair a b hab) x.1 - δ (D.pair a b hab) y.1 = (M x.1 - M y.1 : ℤ) := by
  obtain ⟨φ, μ, n, hμ, hn⟩ := h x.1 y.1 x.2 y.2
  rw [hM x.1 y.1 x.2 y.2 φ μ n hμ hn]
  exact hδ.classes (D.pair a b hab) hk x.1 y.1 _
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m x.1).2 x.2)
    (hasDegreeDifference_of_class (D := D.pair a b hab) hk m φ hμ hn)

/-- **A lift of the relative degree** of torsion generators in one structure, shifted from that of
another pair by given values. -/
theorem exists_isTorsionDegree (hab' : a' ≠ b') (h : HasOneTorsionClass D m a b)
    (h' : HasOneTorsionClass D m a' b') {M : D.Generator a b → ℤ}
    (hM : IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M)
    {F : torsionGenerators D m a b → torsionGenerators D m a' b' → ℤ → Prop} {κ : ℚ}
    (hF : ∀ x v n, F x v n → δ (D.pair a' b' hab') v.1 = δ (D.pair a b hab) x.1 + κ + 2 * n) :
    ∃ M' : D.Generator a' b' → ℤ,
      IsTorsionDegree (range ∘ D.curve a') (range ∘ D.curve b') (D.w m) M' ∧
        ∀ x v n, F x v n → M' v.1 = M x.1 + 2 * n := by
  classical
  by_cases he : Nonempty (torsionGenerators D m a' b')
  swap
  · exact ⟨0, fun y _ hy => (he ⟨⟨y, hy⟩⟩).elim, fun _ v => (he ⟨v⟩).elim⟩
  obtain ⟨v₀, k, hk₀⟩ : ∃ (v₀ : torsionGenerators D m a' b') (k : ℤ), ∀ x v n, F x v n →
      δ (D.pair a' b' hab') v.1 - δ (D.pair a' b' hab') v₀.1 + k = (M x.1 + 2 * n : ℤ) := by
    by_cases hF' : ∃ x v n, F x v n
    · obtain ⟨x₀, v₀, n₀, h₀⟩ := hF'
      refine ⟨v₀, M x₀.1 + 2 * n₀, fun x v n hn => ?_⟩
      have e := sub_eq_of_isTorsionDegree hδ hk hab h hM x x₀
      rw [hF x v n hn, hF x₀ v₀ n₀ h₀]
      push_cast at e ⊢
      linarith
    · push Not at hF'
      exact ⟨he.some, 0, fun x v n hn => absurd hn (hF' x v n)⟩
  have hex : ∀ v : torsionGenerators D m a' b', ∃ d : ℤ,
      δ (D.pair a' b' hab') v.1 - δ (D.pair a' b' hab') v₀.1 = d := fun v => by
    obtain ⟨φ, μ, n, hμ, hn⟩ := h' v.1 v₀.1 v.2 v₀.2
    exact ⟨_, hδ.classes (D.pair a' b' hab') hk v.1 v₀.1 _
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair a' b' hab') hk m v.1).2 v.2)
      (hasDegreeDifference_of_class (D := D.pair a' b' hab') hk m φ hμ hn)⟩
  choose d hd using hex
  obtain ⟨M', hM'⟩ : ∃ M' : D.Generator a' b' → ℤ, ∀ v : torsionGenerators D m a' b',
      M' v.1 = d v + k :=
    ⟨fun v => if hv : v ∈ torsionGenerators D m a' b' then d ⟨v, hv⟩ + k else 0,
      fun v => dif_pos v.2⟩
  refine ⟨M', fun y y' hy hy' φ μ n hμ hn => ?_, fun x v n hn => ?_⟩
  · have e := hδ.classes (D.pair a' b' hab') hk y y' _
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair a' b' hab') hk m y).2 hy)
      (hasDegreeDifference_of_class (D := D.pair a' b' hab') hk m φ hμ hn)
    have : ((d ⟨y, hy⟩ - d ⟨y', hy'⟩ : ℤ) : ℚ) = (μ - 2 * n : ℤ) := by
      rw [Int.cast_sub, ← hd, ← hd, ← e]
      ring
    rw [hM' ⟨y, hy⟩, hM' ⟨y', hy'⟩, ← Int.cast_inj.1 this]
    ring
  · have e := hk₀ x v n hn
    rw [hd] at e
    rw [hM']
    exact_mod_cast e

/-- **Homotopy equivalences that shift the degree** take top generators to top generators. -/
theorem isTopGenerator_of_hasHomotopyInverse (hab' : a' ≠ b') (h' : HasOneTorsionClass D m a' b')
    {P R : D.PathOn} {F : torsionGenerators D m a b → torsionGenerators D m a' b' → ℤ → ZMod 2}
    {κ : ℚ} (hneg : ∀ x v n, n < 0 → F x v n = 0)
    (hdeg : ∀ x v n, F x v n ≠ 0 →
      δ (D.pair a' b' hab') v.1 = δ (D.pair a b hab) x.1 + κ + 2 * n)
    (hF : HasInverseAt (f := .minus) m P R (levelMap F Flavour.minus.levels))
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    IsTopGenerator (range ∘ D.curve a') (range ∘ D.curve b') (D.w m) R
      (ofBlock _ _ (levelMap F (Iic 0) (torsionPart m θ))) := by
  have := (D.pair a b hab).finite_generator
  have := (D.pair a' b' hab').finite_generator
  obtain ⟨-, M, e, hM, hu⟩ := exists_isTopCycle_torsionPart hab hθ
  obtain ⟨M', hM', hMM⟩ := exists_isTorsionDegree hδ hk hab hab' hθ.1 h' hM hdeg
  have hgr : ∀ {i j : Fin N} (hij : i ≠ j) {M : D.Generator i j → ℤ} (P : D.PathOn),
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M →
        GradedTower.IsGradedBy (restrictCoeff (discs m P) (torsionGenerators D m i j)
          (torsionGenerators D m i j)) fun x => M x.1 := fun {i j} hij {M} P hM =>
    isGradedBy_setCount (D := D.pair i j hij) hk m (J := P)
      (M := fun x : torsionGenerators D m i j => M x.1) fun x y d hd => by
        obtain ⟨φ, μ, w, hμ, hw, rfl⟩ := hd
        have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
        have e : ∑ i, w i = w m := Finset.sum_eq_single m
          (fun i _ h => absurd (Subsingleton.elim i m) h) (by simp)
        rw [hM x.1 y.1 x.2 y.2 φ μ _ hμ (hw m), maslovDifference, e]
  exact (isTopGenerator_iff (respectsBlock_discs hab' (isClassClosed_torsionGenerators m hab') m
    R)).2 ⟨h', M', e, _, hM', IsTopCycle.map_of_hasHomotopyInverse (hgr hab P hM) (hgr hab' R hM')
      hMM hneg hF hu, rfl⟩

end Degree

end FurtherProofs.FloerNaturality
