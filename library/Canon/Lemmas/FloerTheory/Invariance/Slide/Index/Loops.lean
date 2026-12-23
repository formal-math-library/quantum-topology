/-
Lemmas only: the loops of index zero at the generators of a thin slide.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Band
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Pants
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HS.SlidePeriodicClasses

/-!
# The loops of a thin slide

The null domains of the bands and of the pants have jumps that are triangular with entries of
absolute value one.  So at every common point of the tori of the circles before a slide and a
thin family, every vector of jumps along either family is that of a class from the point to itself
of index zero, whose domain vanishes at given points off the narrow bands where the domains of
the pants vanish.  This is what carries the classes of triangles through the top generator of the
pair to classes of discs, as in Ozsváth and Szabó's proof of the invariance under handleslides.

## Main results

* `FloerTheory.Slide.exists_isNullDomain_thin_all`: every vector of jumps.
* `FloerTheory.Slide.exists_loop_thin`: the classes.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

/-- A vector that is at each place a multiple of a unit vector up to sign is one. -/
theorem eq_single_of_or_neg {d : ℕ} {n : Fin d → ℤ} {i : Fin d} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hn : ∀ k, n k = (Pi.single i c : Fin d → ℤ) k ∨ n k = -(Pi.single i c : Fin d → ℤ) k) :
    ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ n = Pi.single i a := by
  refine ⟨n i, ?_, funext fun k => ?_⟩
  · have := hn i
    rw [Pi.single_eq_same] at this
    omega
  · by_cases hk : k = i
    · subst hk; simp
    · simpa [Pi.single_eq_of_ne hk] using hn k

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ}
  (P : IsThinParam B ν η) (hcore : IsDiagramFamily D B.coreCurve)
  (hthin : IsDiagramFamily D (thinFamily B ν η))
  {θ : SymmetricProductSpace D.Surface D.d} (hθb : θ ∈ torus (range ∘ B.coreCurve))
  (hθc : θ ∈ torus (range ∘ thinFamily B ν η)) {O : Set D.Surface}
  (hO : O ⊆ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η))
  (hOpants : ∀ y ∈ O, thinDomain B ν η B.slid y = 0 ∧ thinDomain B ν η B.kept y = 0)
  (hOband : ∀ l, l ≠ B.slid → l ≠ B.kept → ∀ y ∈ O, ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y)
include P hcore hthin hθb hθc hO hOpants hOband

/-- **Every vector of jumps** along either family is that of a null domain. -/
theorem exists_isNullDomain_thin_all (n : Fin D.d → ℤ) :
    (∃ f m, IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n m) ∧
      ∃ f n', IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n' n := by
  classical
  have hx := crosses_core_thinFamily P
  have hb : IsCurveFamily B.coreCurve := (withCircles hcore hthin hx).isCurveFamily_lower
  have hc : IsCurveFamily (thinFamily B ν η) := (withCircles hcore hthin hx).isCurveFamily_upper
  have hcomb : ∀ {f g : D.Surface → ℤ} {n m n' m' : Fin D.d → ℤ},
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n m →
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ g n' m' → ∀ u v : ℤ,
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ (u • f + v • g) (u • n + v • n')
        (u • m + v • m') :=
    fun hf hg => hf.combination hb hc hx (withCircles hcore hthin hx).contMDiff_lower
      (withCircles hcore hthin hx).contMDiff_upper hg
  obtain ⟨nK, mK, hnK, hmK, hK⟩ := exists_isNullDomain_thinKept P hc hb
    (fun y hy => (hOpants y hy).2) (x := θ) ⟨hθb, hθc⟩
  obtain ⟨nS, mS, hnS, hmS, hS⟩ := exists_isNullDomain_thinSlid P hc hb
    (fun y hy => (hOpants y hy).1) (x := θ) ⟨hθb, hθc⟩
  obtain ⟨aK, haK, rfl⟩ := eq_single_of_or_neg (Or.inr rfl) hnK
  obtain ⟨bK, hbK, rfl⟩ := eq_single_of_or_neg (Or.inl rfl) hmK
  obtain ⟨bS, hbS, rfl⟩ := eq_single_of_or_neg (Or.inl rfl) hmS
  have hnSk : nS B.kept = 1 ∨ nS B.kept = -1 := by
    simpa [B.kept_ne, or_comm] using hnS B.kept
  have hnSs : nS B.slid = 1 ∨ nS B.slid = -1 := by
    simpa [B.kept_ne.symm, or_comm] using hnS B.slid
  have hnS0 : ∀ k, k ≠ B.kept → k ≠ B.slid → nS k = 0 := fun k h1 h2 => by
    simpa [h1, h2] using hnS k
  have hsq : ∀ {a : ℤ}, a = 1 ∨ a = -1 → a * a = 1 := by
    rintro a (rfl | rfl) <;> rfl
  have hunit : ∀ {i : Fin D.d} {a : ℤ} (c : ℤ), a = 1 ∨ a = -1 →
      (c * a) • (Pi.single i a : Fin D.d → ℤ) + (0 : ℤ) • (Pi.single i a : Fin D.d → ℤ) =
        Pi.single i c := fun {i a} c ha => by
    rw [zero_smul, add_zero, ← Pi.single_smul', smul_eq_mul, mul_assoc, hsq ha, mul_one]
  constructor
  · refine forall_of_single (P := fun n => ∃ f m,
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n m)
      ⟨_, _, by simpa using hcomb hK hK 0 0⟩
      (fun ⟨f, m, hf⟩ ⟨g, m', hg⟩ u v => ⟨_, _, hcomb hf hg u v⟩) (fun i c => ?_) n
    by_cases hik : i = B.kept
    · subst hik
      have e := hcomb hK hK (c * aK) 0
      rw [hunit c haK] at e
      exact ⟨_, _, e⟩
    by_cases his : i = B.slid
    · subst his
      have e := hcomb hS hK (c * nS B.slid) (-(c * nS B.slid * nS B.kept * aK))
      have he : (c * nS B.slid) • nS + (-(c * nS B.slid * nS B.kept * aK)) •
          (Pi.single B.kept aK : Fin D.d → ℤ) = Pi.single B.slid c := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = B.kept
        · subst hk
          simp [B.kept_ne, mul_assoc, hsq haK]
        by_cases hk' : k = B.slid
        · subst hk'
          simp [hk, mul_assoc, hsq hnSs]
        · simp [hk, hk', hnS0 k hk hk']
      rw [he] at e
      exact ⟨_, _, e⟩
    obtain ⟨f, a, ha, hf⟩ := exists_isNullDomain_thinBand P hcore hthin
      (not_or.2 ⟨his, hik⟩) hθb hθc hO (hOband i his hik)
    have e := hcomb hf hf (c * a) 0
    rw [hunit c ha] at e
    exact ⟨_, _, e⟩
  · refine forall_of_single (P := fun n => ∃ f n',
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n' n)
      ⟨_, _, by simpa using hcomb hK hK 0 0⟩
      (fun ⟨f, m, hf⟩ ⟨g, m', hg⟩ u v => ⟨_, _, hcomb hf hg u v⟩) (fun i c => ?_) n
    by_cases hik : i = B.kept
    · subst hik
      have e := hcomb hK hK (c * bK) 0
      rw [hunit c hbK] at e
      exact ⟨_, _, e⟩
    by_cases his : i = B.slid
    · subst his
      have e := hcomb hS hS (c * bS) 0
      rw [hunit c hbS] at e
      exact ⟨_, _, e⟩
    obtain ⟨f, a, -, hf⟩ := exists_isNullDomain_thinBand P hcore hthin
      (not_or.2 ⟨his, hik⟩) hθb hθc hO (hOband i his hik)
    have e := hcomb hf hf (c * (-1)) 0
    rw [hunit c (Or.inr rfl)] at e
    exact ⟨_, _, e⟩

/-- **The loops of index zero** with prescribed jumps along either family. -/
theorem exists_loop_thin (n : Fin D.d → ℤ) :
    (∃ (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η)) θ θ)
      (f : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ f ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ 0 ∧
        (∀ y ∈ O, f y = 0) ∧
        ∀ k t, (∀ j, B.coreCurve k (Circle.exp t) ∉ range (thinFamily B ν η j)) →
          HasJump f (B.coreCurve k) t (n k)) ∧
    ∃ (φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η)) θ θ)
      (f : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ f ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ 0 ∧
        (∀ y ∈ O, f y = 0) ∧
        ∀ k t, (∀ j, thinFamily B ν η k (Circle.exp t) ∉ range (B.coreCurve j)) →
          HasJump f (thinFamily B ν η k) t (n k) := by
  have hx := crosses_core_thinFamily P
  have hb : IsCurveFamily B.coreCurve := (withCircles hcore hthin hx).isCurveFamily_lower
  have hc : IsCurveFamily (thinFamily B ν η) := (withCircles hcore hthin hx).isCurveFamily_upper
  have hd : 2 ≤ D.d := by
    have : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at this
  have key : ∀ {f : D.Surface → ℤ} {n m : Fin D.d → ℤ},
      IsNullDomain B.coreCurve (thinFamily B ν η) O θ f n m →
      ∃ φ : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η)) θ θ,
        IsDomain (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ f ∧
          IsMaslovIndex (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) φ 0 := by
    intro f n m hf
    obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain
      (D := withCircles hcore hthin hx) hd ⟨θ, hθb, hθc⟩ hf.isPeriodicDomain
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hx φ
    have e := PointedDiagram.maslovIndex_eq_measures (D := withCircles hcore hthin hx)
      ⟨θ, hθb, hθc⟩ ⟨θ, hθb, hθc⟩ hμ hφ
    have h0 : μ = 0 := by
      have : (μ : ℚ) = 0 := by
        rw [e, add_assoc, ← two_mul]
        exact hf.index_eq_zero
      exact_mod_cast this
    exact ⟨φ, hφ, h0 ▸ hμ⟩
  obtain ⟨⟨f, m, hf⟩, g, n', hg⟩ :=
    exists_isNullDomain_thin_all P hcore hthin hθb hθc hO hOpants hOband n
  obtain ⟨φ, h1, h2⟩ := key hf
  obtain ⟨ψ, h3, h4⟩ := key hg
  exact ⟨⟨φ, f, h1, h2, hf.isPeriodicDomain.2.1, hf.jump_first⟩,
    ψ, g, h3, h4, hg.isPeriodicDomain.2.1, hg.jump_second⟩

end FloerTheory.Slide

end
