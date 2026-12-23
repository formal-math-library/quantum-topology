/-
Lemmas only: a signed hat cycle of top degree is a signed cycle of every multiplicity.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.LoopIndex

/-!
# Signed cycles of top degree

Let a generator of a diagram with one basepoint have periodic classes with all jumps and be of
top degree: classes off the basepoint and of index at least zero lead from it to every generator.
Then no class of index one from it has positive multiplicity at the basepoint, so for any coherent
system it is a cycle of every multiplicity as soon as it is one of the signed hat complex.  This
is how the top generators of translates and slides enter the signed Leibniz rule in every flavour
(Ozsváth and Szabó, Proposition 9.4 and Lemma 9.11, with signs).

## Main results

* `FloerTheory.Theta.multiplicity_nonpos_of_top`: no index one class of positive multiplicity.
* `FloerTheory.Theta.weightCount_zero_eq_signedCount`: the count of multiplicity zero.
* `FloerTheory.Theta.weightCount_eq_zero_of_top`: the signed cycle of every multiplicity.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Theta

section Pair

variable {D : PointedDiagram} [Subsingleton (Fin D.k)]

/-- From a generator with all periodic classes and classes of non-negative index off the
basepoint to every generator, a class of index one has multiplicity at most zero. -/
theorem multiplicity_nonpos_of_top {θ : D.Generator}
    (hjumps : ∀ n : Fin D.d → ℤ, ∃ (π : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 θ.1) (g : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) π g ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) π 0 ∧ (∀ i, g (D.w i) = 0) ∧
      ∀ k t, (∀ j, D.lower k (Circle.exp t) ∉ range (D.upper j)) →
        HasJump g (D.lower k) t (n k))
    (htop : ∀ y : D.Generator, ∃ (ψ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ ∧ 0 ≤ μ)
    (m : Fin D.k) {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1} {n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n) : n ≤ 0 := by
  obtain ⟨ψ, ν, hν, hfree, hν0⟩ := htop y
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have hw := D.w_notMem m
  obtain ⟨χ, -, -, hdom, hχ⟩ := exists_inverse_class ha hb D.crosses θ.2 y.2 ψ
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  have hf0 : (-f) (D.w m) = 0 := by
    rw [Pi.neg_apply, ← (hf _ hw 0).1 ((hfree m 0).2 rfl), neg_zero]
  have h := D.maslovIndex_loop_of_jumps hjumps m
    ((isMaslovIndex_juxtapose ha hb D.crosses θ.2 y.2 θ.2 hμ (hχ _ hν) _).2 rfl)
    (isClassMultiplicity_juxtapose hw θ.2 y.2 θ.2 hn ((hdom f hf _ hw 0).2 hf0.symm))
  omega

/-- The signed count of multiplicity zero is that of the hat classes. -/
theorem weightCount_zero_eq_signedCount {A : AnalyticData D}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (m : Fin D.k) (θ y : D.Generator)
    [Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)] :
    DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun x y (t : Disc D.lower D.upper J x y) => o.diskSign J t.1.1 t.2.1) (D.w m) θ y 0 =
        o.signedCount J θ y
          (FarFloer.Based.IsHatClass (FarFloer.Signs.toBasedDiagram D) θ y) := by
  classical
  have hiff : ∀ φ : Cls D.lower D.upper θ y,
      FarFloer.Based.IsHatClass (FarFloer.Signs.toBasedDiagram D) θ y φ ↔
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ 0 := fun φ =>
    ⟨fun h => ⟨(h.1 1).2 rfl, (h.2 m 0).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (TR.existsUnique_isMaslovIndex φ).unique h' h.1, fun e => e ▸ h.1⟩,
        fun i k => Subsingleton.elim m i ▸
          ⟨fun h' => (existsUnique_mult φ (D.w_notMem m)).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  have := Fintype.ofFinite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)
  unfold DiscLevels.weightCount CoherentOrientation.signedCount
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ :
      Finset (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)).image fun t => t.1.1.1)
      (g := fun t => t.1.1.1) fun t ht => Finset.mem_image_of_mem _ ht,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos ((hiff _).2 ⟨t.1.1.2, t.2⟩), ← finsum_set_coe_eq_finsum_mem,
      Finset.sum_subtype (p := fun t' => t'.1.1.1 = t.1.1.1) _ (by simp),
      ← finsum_eq_sum_of_fintype]
    let e : ↥(Orbits D.lower D.upper J t.1.1.1) ≃
        {t' : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0 // t'.1.1.1 = t.1.1.1} :=
      Equiv.ofBijective (fun O => ⟨⟨⟨t.1.1, O⟩, t.2⟩, rfl⟩) ⟨fun O O' h => eq_of_heq
        (Sigma.mk.inj_iff.1 (congrArg Subtype.val (congrArg Subtype.val h))).2, by
        obtain ⟨⟨⟨φ', hφ'⟩, O'⟩, hk'⟩ := t
        rintro ⟨⟨⟨⟨φ, hφ⟩, O⟩, hk⟩, h⟩
        obtain rfl : φ = φ' := h
        exact ⟨O, rfl⟩⟩
    rw [← finsum_comp_equiv e]
    exact finsum_congr fun O => rfl
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with hφ
    · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨⟨⟨⟨φ, ((hiff φ).1 hφ).1⟩, O, hO⟩, ((hiff φ).1 hφ).2⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

/-- **A signed cycle of every multiplicity.**  A generator of top degree of a pair with one
basepoint that is a cycle of the signed hat complex has signed count zero in every multiplicity. -/
theorem weightCount_eq_zero_of_top {A : AnalyticData D}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (m : Fin D.k) {θ : D.Generator}
    (hpos : ∀ (y : D.Generator) (t : Disc D.lower D.upper J θ y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → n ≤ 0)
    (hnn : ∀ (y : D.Generator) (t : Disc D.lower D.upper J θ y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n)
    (hfin : ∀ y : D.Generator,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0))
    (hhat : ∀ y : D.Generator, o.signedCount J θ y
      (FarFloer.Based.IsHatClass (FarFloer.Signs.toBasedDiagram D) θ y) = 0)
    (y : D.Generator) (n : ℤ) :
    DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun x y (t : Disc D.lower D.upper J x y) => o.diskSign J t.1.1 t.2.1) (D.w m) θ y n = 0 := by
  classical
  by_cases hn : n = 0
  swap
  · have : IsEmpty (DiscLevels.Counted (fun _ _ t : _ => t.1.1) (D.w m) θ y n
        (A := Disc D.lower D.upper J)) :=
      ⟨fun t => hn (le_antisymm (hpos y t.1 n t.2) (hnn y t.1 n t.2))⟩
    exact finsum_of_isEmpty _
  subst hn
  have := hfin y
  exact (weightCount_zero_eq_signedCount o m θ y).trans (hhat y)

end Pair

end FloerTheory.Theta

end
