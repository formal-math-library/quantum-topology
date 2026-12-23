import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.MiddleExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.MiddleClasses

/-!
# The folded rank of a large surgery

The winding diagram with `a + b + 1` turns splits by the surgery label into as many classes.  With
bounds that do not depend on the turns, each label near the middle has one generator over each
generator of the cores, hence their folded homology.  So the folded rank of the diagram is at
least that of the cores times the number of turns, less a number that does not depend on them
(Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Theorem 4.4).  The manifold of the
cores need not be an integral homology sphere.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_middle_class`: the classes near the
  middle, for every lift.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_le_total_folded`: the bound. -/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Set Function Filter Finsupp Module HeegaardFloer Manifold3 FloerAnalysis

open FloerAnalysis.GradedTower FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open FurtherProofs.DInvariant

/-- Two families of lifts along the same circles give labels that differ by a constant. -/
theorem exists_surgeryLabel_eq_add {S : Type*} [TopologicalSpace S] {d N : ℕ} {f : C(S, Circle)}
    {c : Fin d → Circle → S} {H H' : Fin d → ℝ → ℝ} (hH : ∀ j, IsCircleLift f (c j) (H j))
    (hH' : ∀ j, IsCircleLift f (c j) (H' j)) :
    ∃ K : ZMod N, ∀ x, surgeryLabel N c H' x = surgeryLabel N c H x + K := by
  choose k hk using fun j => Circle.exp_eq_exp.1 (((hH' j).2 0).trans ((hH j).2 0).symm)
  refine ⟨∑ j, (k j : ZMod N), surgeryLabel_add_turns fun j θ => ?_⟩
  have := (hH' j).sub_eq_sub (hH j) 0 θ
  linarith [hk j]

/-- A function of finitely many crossing tuples is bounded. -/
theorem exists_bound_crossingTuples {S : Type*} [TopologicalSpace S] {d : ℕ} {A : Fin d → Set S}
    {c : Fin d → Circle → S} (hfin : ∀ j, {u | ∃ i, c j u ∈ A i}.Finite)
    (g : (Fin d → Circle) → ℤ) :
    ∃ B : ℤ, ∀ σ, IsCrossingTuple A c σ → |g σ| ≤ B := by
  have hσ : {σ : Fin d → Circle | IsCrossingTuple A c σ}.Finite :=
    (Set.Finite.pi hfin).subset fun σ hσ j _ => ⟨hσ.choose j, hσ.choose_spec j⟩
  obtain ⟨B, hB⟩ := (hσ.image fun σ => |g σ|).bddAbove
  exact ⟨B, fun σ h => hB (mem_image_of_mem _ h)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

omit [Nonempty S] in
/-- **The classes near the middle for every lift**, with no hypothesis on the number of
generators: the label of the class of `t` is `-t` up to a constant. -/
theorem exists_middle_class
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) :
    ∃ B : ℤ, ∀ a b : ℕ, B < a → B ≤ b → ∀ Hw : Fin d → ℝ → ℝ,
      (∀ j, IsCircleLift F.map (F.winding a b j) (Hw j)) →
      let lab := fun x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      ∃ l₀ : ZMod (a + b + 1), ∀ t : ℤ, B - t < a → B + t ≤ b →
        ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
          {x // lab x ∈ ({l₀ - t} : Set (ZMod (a + b + 1)))},
        ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
          v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
          t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
          (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
            (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  obtain ⟨C, hC⟩ := hW.exists_label isMiddle (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨B₁, hB₁⟩ := exists_bound_crossingTuples F.finite_core_lower (baseTurns F.s₀ F.μ Hb)
  obtain ⟨B₂, hB₂⟩ := exists_bound_crossingTuples F.finite_longFamily_lower (longTurns H)
  refine ⟨|C| + max B₁ B₂, fun a b ha hb Hw hHw => ?_⟩
  obtain ⟨Hμ, hHμ, h0⟩ :=
    exists_windingLift_init hW.isRadius hW.isBand a b isMiddle (by norm_num) (hW.isLift F.μ)
  obtain ⟨hband, hout⟩ := hC a b hHμ h0
  obtain ⟨K, hK⟩ := exists_surgeryLabel_eq_add (N := a + b + 1) (fun j => by
      rcases eq_or_ne j F.μ with rfl | hj
      · simpa [winding, windingFamily] using hHμ
      · simpa [winding, windingFamily, hj] using hW.isLift j :
      ∀ j, IsCircleLift F.map (F.winding a b j) (update H F.μ Hμ j)) hHw
  refine ⟨((C - a : ℤ) : ZMod (a + b + 1)) + K, fun t hta htb => ?_⟩
  obtain ⟨E, hE⟩ := hW.exists_classEquiv isMiddle (by norm_num) F.isCurveFamily_core
    (F.isCurveFamily_winding a b) hband hout
    (fun σ hσ => (hB₁ σ hσ).trans (le_max_left _ B₂))
    (fun τ hτ => (hB₂ τ hτ).trans (le_max_right B₁ _)) (t := t) hta htb
  refine ⟨E.trans (Equiv.subtypeEquivRight fun x => ?_), fun v => ?_⟩
  · rw [mem_singleton_iff]
    dsimp only
    rw [hK x.1, Int.cast_sub (C - a) t, sub_eq_add_neg _ ((t : ℤ) : ZMod (a + b + 1)),
      sub_eq_add_neg _ ((t : ℤ) : ZMod (a + b + 1)), add_right_comm _ K]
    exact ⟨fun h => congrArg (· + K) h, fun h => add_right_cancel h⟩
  have hσ : IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core v.1) :=
    (generatorEquiv F.isCurveFamily_core _ v).2
  have hle := abs_le.1 ((hB₁ _ hσ).trans (le_max_left _ B₂))
  have hC0 := abs_nonneg C
  refine ⟨_, ((a : ℤ) + baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) + t).toNat, hσ,
    (mk_torusParam v.2.2).symm, by omega, by omega, ?_⟩
  rw [← hE v]
  exact (mk_torusParam (E v).1.2.2).symm

/-- The folded differential of a label class is the part of the folded differential. -/
theorem levelComponent_foldedDifferential {G L : Type*} [Finite G] (lab : G → L) (l : L)
    (c : G → G → ℤ → ZMod 2) :
    levelComponent lab lab {l} (foldedDifferential c) =
      foldedDifferential (fun x y : {x // lab x ∈ ({l} : Set L)} => c x.1 y.1) :=
  Counts.ext_entries fun x y => by
    rw [levelComponent_single, foldedDifferential_single_apply, foldedDifferential_single_apply]

/-- **The folded rank of a winding diagram.**  At paths with any generic properties it is at
least the rank of the cores times the number of turns less a constant. -/
theorem exists_le_total_folded
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H) :
    ∃ B : ℕ, ∀ a b : ℕ, B < a → B ≤ b →
      (∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
        (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
          ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0) →
      (∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
        (range fun _ : Fin 1 => F.wPoint) f →
          ∀ q ∉ circleSet F.lower ∪ circleSet F.core, f q = 0) →
      ∀ Hw : Fin d → ℝ → ℝ, F.IsWindingLifts a b M Hw →
      ∀ (Δ : MultiAnalyticData (F.tripleW a b)), F.zPoint ∈ Δ.marked →
      ∀ P₁ P₂ : (F.tripleW a b).PathOn → Prop,
      (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).HoldsForGenericPath P₁ →
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).HoldsForGenericPath P₂ →
      ∃ J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x, P₁ J₁ ∧ P₂ J₂ ∧
        (a + b - 2 * B) * finrank (ZMod 2) (differentialHomology (foldedDifferential
          fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
            levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
              J₂ v.1 v'.1)) ≤
        finrank (ZMod 2) (differentialHomology (foldedDifferential
          fun x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) =>
            levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
              F.wPoint J₁ x.1 y.1)) := by
  obtain ⟨B, hB⟩ := exists_middle_class hW
  refine ⟨B.toNat, fun a b ha hb hnullY hnullK Hw hHw Δ hz P₁ P₂ hP₁ hP₂ => ?_⟩
  obtain ⟨l₀, hl₀⟩ := hB a b (by omega) (by omega) Hw hHw.isLift
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hmid⟩ := exists_middle_folded hfd hW hnullY hnullK hHw Δ hz hP₁ hP₂
  refine ⟨J₁, J₂, hJ₁, hJ₂, ?_⟩
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) :=
    ((F.tripleW a b).pair 0 1 (by decide)).finite_generator
  rw [finrank_differentialHomology_eq_sum_classes
    (lab := fun x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) =>
      surgeryLabel (a + b + 1) (F.winding a b) Hw x.1) fun x y hxy => ?_]
  · -- the labels of the window are distinct
    set T := Finset.Ioc ((B.toNat : ℤ) - a) ((b : ℤ) - B.toNat)
    let g : ℤ → ZMod (a + b + 1) := fun t => l₀ - t
    have hg : InjOn g T := fun t ht t' ht' he => by
      simp only [T, Finset.coe_Ioc, mem_Ioc] at ht ht'
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub t t' _).1 (sub_right_injective he)
      push_cast at hc
      have : c = 0 := by nlinarith
      subst this
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (T.image g)))
    rw [Finset.sum_image hg]
    refine le_trans ?_ (Finset.sum_le_sum (f := fun _ => finrank (ZMod 2) (differentialHomology
      (foldedDifferential fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
        levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
          J₂ v.1 v'.1))) fun t ht => ?_)
    · rw [Finset.sum_const, smul_eq_mul, Int.card_Ioc]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [T, Finset.mem_Ioc] at ht
      obtain ⟨E, hE⟩ := hl₀ t (by omega) (by omega)
      rw [levelComponent_foldedDifferential]
      exact (hmid t _ E hE).some.finrank_eq.ge
  rw [foldedDifferential_single_apply, one_mul] at hxy
  obtain ⟨n, hn⟩ : ∃ n : ℤ, levelCount SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) F.wPoint J₁ x.1 y.1 n ≠ 0 := by
    by_contra! h
    exact hxy (finsum_eq_zero_of_forall_eq_zero h)
  simp only [levelCount] at hn
  split_ifs at hn with h
  · exact absurd rfl hn
  obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hn
  refine surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
    hW.apply_one hHw.isLift hHw.add_two_pi (fun j => ?_) φ
  simp only [windingDegree]
  split_ifs
  · rw [Int.cast_neg, neg_eq_zero]
    exact_mod_cast ZMod.natCast_self (a + b + 1)
  · exact Int.cast_zero

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
