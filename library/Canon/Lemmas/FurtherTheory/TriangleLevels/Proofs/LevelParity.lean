/-
Lemmas only: the Leibniz rule modulo two at three corners with finitely many levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.SignedConfigurations
import Canon.Lemmas.FurtherTheory.TriangleLevels.WeightedLeibniz
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Flavours.SignedPairCounts

/-!
# The Leibniz rule modulo two between sets with antichains

The configurations over a class of index one are evenly many, so where the levels about three
corners are finite the numbers of discs and of rigid triangles of each multiplicity at the
basepoint obey the Leibniz rule modulo two: the rule of weights with all weights one (Ozsváth and
Szabó, Theorem 8.12).

## Main results

* `FurtherTheory.TriangleEdges.convolve_triangleLevelCount`: the rule.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FurtherTheory.TriangleLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.TriangleEdges

open FloerTheory
variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {z : S}

/-- Weights one count points. -/
theorem finsum_one_eq_natCard {A R : Type*} [Finite A] [CommSemiring R] :
    ∑ᶠ _ : A, (1 : R) = (Nat.card A : R) := by
  have := Fintype.ofFinite A
  simp [finsum_eq_sum_of_fintype]

/-- The counts of discs are those with weights one, where they are finite and not negative. -/
theorem weightCount_one_eq_count {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hz : ∀ k, z ∉ range (α k) ∧ z ∉ range (β k))
    (h0 : ∀ (x y : Gen α β) (t : Disc α β J x y) (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n → 0 ≤ n)
    (x y : Gen α β) (n : ℤ) (hfin : Finite (DiscLevels.LevelDisc α β z J x y n)) :
    DiscLevels.weightCount' (fun _ _ t : _ => t.1.1)
        (fun x y (_ : Disc α β J x y) => (1 : ZMod 2)) z x y n =
      DiscLevels.count α β z J x y n := by
  have hoff : z ∈ offCurves (range ∘ α) (range ∘ β) := by
    simpa [offCurves, curveUnion, forall_and] using hz
  by_cases hn : n < 0
  · have : IsEmpty (DiscLevels.LevelDisc α β z J x y n) :=
      ⟨fun t => hn.not_ge (h0 x y t.1 n t.2)⟩
    rw [DiscLevels.count_of_neg _ _ hn]
    exact finsum_of_isEmpty _
  · rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ hoff (not_lt.1 hn) hfin]
    exact finsum_one_eq_natCard

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)

include hij hjl hil hp hp' hJij hJjl hJil hK hk

/-- **The Leibniz rule modulo two** at three corners with finitely many levels. -/
theorem convolve_triangleLevelCount {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (hat : LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K x y v)
    (n : ℤ) :
    let c := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) =>
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) K
        x.1 y.1 v.1
    FlavourLevels.convolve (DiscLevels.count (D.curve i) (D.curve j) (D.w m) (J i j))
        (fun x' v => c x' y v) x v n +
      FlavourLevels.convolve (DiscLevels.count (D.curve j) (D.curve l) (D.w m) (J j l))
        (fun y' v => c x y' v) y v n =
      FlavourLevels.convolve (fun x v' => c x y v')
        (DiscLevels.count (D.curve i) (D.curve l) (D.w m) (J i l)) x v n := by
  classical
  intro c
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨-, T, -, hfam⟩ := id hK
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  have hl := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  have h := convolve_weightCounts (R := ZMod 2)
    (a := fun _ _ (_ : Disc (D.curve i) (D.curve j) (J i j) _ _) => 1)
    (b := fun _ _ (_ : Disc (D.curve j) (D.curve l) (J j l) _ _) => 1)
    (c := fun _ _ (_ : Disc (D.curve i) (D.curve l) (J i l) _ _) => 1)
    (s := fun _ _ _ _ => 1) (κ := fun _ => 1) hi hj hl hab hbc hac hat n fun ψ hψ hn hfin => by
      obtain ⟨C, hC⟩ :=
        Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
      have hb : ∀ m' r, IsTriangleMultiplicity (D.w m') ψ r → r ≤ (n.toNat : ℤ) := fun m' r hr => by
        obtain rfl := Subsingleton.elim m' m
        exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i)
          (D.w_notMem_circle' _ j) (D.w_notMem_circle' _ l) ψ).unique hr hn).trans_le
            (Int.self_le_toNat n)
      refine (finsum_congr fun t => ?_).trans (finsum_one_eq_natCard.trans
        (Δ.natCast_card_glue_eq_zero hij hjl hil hp hp' hJij hJjl
          hJil hfred hindex hK he hψ fun u hu =>
            hcharts x y v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
              fun a => hC (u a) (hu a)))
      rcases t.1 with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> simp [FarFloer.Signs.configurationSign]
  have hc : ∀ x' y' v', (∀ k, Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x' y' v' k)) → ∀ k,
      triangleWeightCount (K := K) (fun _ _ _ _ => (1 : ZMod 2)) (D.w m) x' y' v' k =
        c x' y' v' k := fun x' y' v' hf k => by
    have := hf k
    exact finsum_one_eq_natCard.trans
      (MinusTriangle.triangleLevelCount_eq_natCard hi hj hl hab hbc hac hat.off x' y' v' k).symm
  have hdab := fun x' k => weightCount_one_eq_count hi hj hab
    (fun k => ⟨(hat.off k).1, (hat.off k).2.1⟩) hat.nonneg_ab x x' k (hat.finite_ab x' k)
  have hdbc := fun y' k => weightCount_one_eq_count hj hl hbc
    (fun k => ⟨(hat.off k).2.1, (hat.off k).2.2⟩) hat.nonneg_bc y y' k (hat.finite_bc y' k)
  have hdac := fun v' k => weightCount_one_eq_count hi hl hac
    (fun k => ⟨(hat.off k).1, (hat.off k).2.2⟩) hat.nonneg_ac v' v k (hat.finite_ac v' k)
  rw [one_mul] at h
  simp only [FlavourLevels.convolve, hdab, hdbc, hdac] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (· + ·) (finsum_congr fun x' => Finset.sum_congr rfl fun k _ => ?_)
      (finsum_congr fun y' => Finset.sum_congr rfl fun k _ => ?_)
    · rcases eq_or_ne (DiscLevels.count (D.curve i) (D.curve j) (D.w m) (J i j) x x' k) 0 with
        h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · rw [hc x' y v fun k => hat.finite_first x' ?_ k]
        rw [← hdab] at h0
        exact (DiscLevels.nonempty_of_weightCount_ne_zero' h0).map Subtype.val
    · rcases eq_or_ne (DiscLevels.count (D.curve j) (D.curve l) (D.w m) (J j l) y y' k) 0 with
        h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · rw [hc x y' v fun k => hat.finite_second y' ?_ k]
        rw [← hdbc] at h0
        exact (DiscLevels.nonempty_of_weightCount_ne_zero' h0).map Subtype.val
  · refine finsum_congr fun v' => Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (DiscLevels.count (D.curve i) (D.curve l) (D.w m) (J i l) v' v (n - k)) 0 with
      h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · rw [hc x y v' fun k => hat.finite_third v' ?_ k]
      rw [← hdac] at h0
      exact (DiscLevels.nonempty_of_weightCount_ne_zero' h0).map Subtype.val

end FurtherTheory.TriangleEdges
end
