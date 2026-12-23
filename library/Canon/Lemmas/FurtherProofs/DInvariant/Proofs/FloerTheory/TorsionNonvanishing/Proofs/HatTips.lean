import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Admissibility
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.HatVanishing

/-!
# The tips of the last levels

A torsion generator at the base point has, seen from the tip of level `l` in a direction, the
self degrees `2 l e` for the exponents `e` in this direction of the periodic domains, and every
exponent occurs.  So for the two levels next to the last and many turns they are not all zero and
lie beyond the bound of hat vanishing.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.exists_eq_mul_of_hasDegreeDifference_tip`,
  `hasDegreeDifference_tip`: the self degrees at a tip.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_hatTips`: the hat
  complexes at the two tips. -/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

namespace IsWinding

variable (hw : F.IsWinding n h) {hd : 0 < d} {i : Fin k} (hi : i ∈ A) {l : ℤ} (hl : |l| ≤ |n|)

include hw hi hl

/-- **The self degrees at a tip** of a torsion generator are twice the multiples of the level. -/
theorem exists_eq_mul_of_hasDegreeDifference_tip
    {x : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hx : IsTorsionAt _ x) {m : ℤ}
    (hm : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
      (hw.tipPoint_notMem A i l hl (Or.inl hi))).HasDegreeDifference x x m) :
    ∃ e : ℤ, m = 2 * (l * e) := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := hm
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  let T := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
    (hw.tipPoint_notMem A i l hl (Or.inl hi))
  let ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
    (x.1 : SymmetricProductSpace X d) x.1 := φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hnw : ∀ j, nw j = g (F.tipPoint n l i) := fun j =>
    (hg _ (T.w_notMem j) _).1 (hn j)
  have h0 : μ - 2 * ∑ _ : Fin 1, g F.z = 0 :=
    hx _ ⟨φ, μ, fun _ => g F.z, hμ, fun j => (hg _ (D.w_notMem j) _).2 rfl, rfl⟩
  have hper := hg.isPeriodicDomain_sub_const (B := {F.z}) (n := g F.z)
    (fun j => (isCompact_range (F.lower_isSmoothEmbedding j).contMDiff.continuous).isClosed)
    (hw.isSmallTranslate.isCurveFamily A).isClosed_range
    fun p hp => by rw [mem_singleton_iff.1 hp]
  refine ⟨F.exponent (fun p => g p - g F.z) i, ?_⟩
  have ht : g (F.tipPoint n l i) - g F.z = -(l * F.exponent (fun p => g p - g F.z) i) :=
    hw.apply_tipPoint hper hi hl
  have hsum : ∑ j, nw j = g (F.tipPoint n l i) :=
    (Finset.sum_congr rfl fun j _ => hnw j).trans
      (Fin.sum_univ_one fun _ => g (F.tipPoint n l i))
  rw [maslovDifference, hsum]
  rw [Fin.sum_univ_one] at h0
  linarith

omit [Nonempty X] in
/-- **Twice the level is a self degree at a tip** of every torsion generator. -/
theorem hasDegreeDifference_tip
    {x : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hx : IsTorsionAt _ x) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
      (hw.tipPoint_notMem A i l hl (Or.inl hi))).HasDegreeDifference x x (2 * l) := by
  let D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)
  obtain ⟨P, -, -, hP, hPe, -⟩ := hw.exists_periodicBasis A
  have hreg : ∀ u ∈ (circleSet D.lower ∪ circleSet D.upper)ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ u, P i v = P i u :=
    fun u hu v hv => (hP i hi).1 u ⟨mem_univ u, hu⟩ v (by rwa [← compl_eq_univ_sdiff])
  have hK := DomainBoundary.hasCorners_of_isPeriodicDomain D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (hP i hi) x.1
  obtain ⟨φ, e, hφ⟩ : ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 x.1) (e : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => P i p - e) := by
    rcases (show 2 ≤ D.d ∨ D.d = 1 by have := D.d_pos; omega) with h2 | h1
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners h2 x x
        hreg hK
      exact ⟨φ, 0, hφ.congr fun p _ => (sub_zero _).symm⟩
    · obtain ⟨φ, e, hφ⟩ := PointedDiagram.exists_isDomain_add_of_hasCorners h1 x.2 x.2
        hreg hK
      exact ⟨φ, -e, hφ.congr fun p _ => (sub_neg_eq_add _ _).symm⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  have hT := hw.apply_tipPoint (hP i hi) hi hl
  rw [hPe i hi i hi, if_pos rfl, mul_one] at hT
  have hz : P i F.z = 0 := (hP i hi).2.1 _ rfl
  refine ⟨φ, μ, fun _ => P i (F.tipPoint n l i) - e, hμ,
    fun j => (hφ _ ((hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
      (hw.tipPoint_notMem A i l hl (Or.inl hi))).w_notMem j) _).2 rfl, ?_⟩
  have h0 : μ - 2 * ∑ _ : Fin 1, (P i F.z - e) = 0 :=
    hx _ ⟨φ, μ, fun _ => P i F.z - e, hμ, fun j => (hφ _ (D.w_notMem j) _).2 rfl, rfl⟩
  show 2 * l = μ - 2 * ∑ j : Fin 1, (P i (F.tipPoint n l i) - e)
  rw [Fin.sum_univ_one] at h0 ⊢
  linarith

end IsWinding

/-- **Hat vanishing at the two high tips**: for many turns, at generic paths, the hat complexes at
the tips of the levels next to the last are exact on the parts of torsion generators. -/
theorem exists_hatTips (F : WindFrame X d k) (hd : 0 < d) {s : ℕ} (hs : s + 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ Δ : AnalyticData (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)),
        Δ.HoldsForGenericPath fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
          ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
            let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
              part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
                (hw.isPreconnected _) F.z (hw.z_notMem _)) x
            ∀ [Fintype G], ∀ l : ℤ, l = (N : ℤ) - 1 ∨ l = -((N : ℤ) - 1) →
              IsExact (Matrix.of fun b a : G => DiscLevels.count F.lower
                (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
                (F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩) J a.1 b.1 0) := by
  obtain ⟨L, hL⟩ := F.exists_hatVanishing hd (firstIndices k (s + 1))
  have hi : (⟨s, hs⟩ : Fin k) ∈ firstIndices k (s + 1) := mem_firstIndices.2 (Nat.lt_succ_self s)
  refine ⟨L.toNat + 2, fun N hN => ⟨1, one_pos, fun h _ hw Δ => ?_⟩⟩
  have key : ∀ l : ℤ, |l| = (N : ℤ) - 1 →
      Δ.HoldsForGenericPath fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
            (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
          let G : Set (Gen F.lower (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)) :=
            part (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)) x
          ∀ [Fintype G], IsExact (Matrix.of fun b a : G => DiscLevels.count F.lower
            (F.family (firstIndices k (s + 1)) (-(N : ℤ)) h)
            (F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩) J a.1 b.1 0) := by
    intro l hl
    have hlt : |l| < |(-(N : ℤ))| := by
      rw [hl, abs_neg, Nat.abs_cast]
      omega
    obtain ⟨U, hU, hUd, hUP⟩ := hL (-(N : ℤ)) h hw.isSmallTranslate (hw.isPreconnected _)
      (hw.z_notMem _) (F.tipPoint (-(N : ℤ)) l ⟨s, hs⟩)
      (hw.tipPoint_notMem _ _ _ hlt.le (Or.inl hi)) (hw.isAdmissible_tipPoint hd _ hi hlt) Δ
    refine ⟨U, hU, hUd, fun J hJ x hx => hUP J hJ x
      ⟨_, ?_, hw.hasDegreeDifference_tip hi hlt.le hx⟩ fun m hm0 hm => ?_⟩
    · have : l ≠ 0 := by rintro rfl; simp only [abs_zero] at hl; omega
      omega
    · obtain ⟨e, rfl⟩ := hw.exists_eq_mul_of_hasDegreeDifference_tip hi hlt.le hx hm
      have he : 1 ≤ |e| := Int.one_le_abs fun e0 => hm0 (by rw [e0, mul_zero, mul_zero])
      rw [abs_mul, abs_mul, hl, abs_two]
      have := mul_le_mul_of_nonneg_left he (show (0 : ℤ) ≤ (N : ℤ) - 1 by omega)
      omega
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_both
    (key ((N : ℤ) - 1) (abs_of_nonneg (by omega)))
    (key (-((N : ℤ) - 1)) (by rw [abs_neg]; exact abs_of_nonneg (by omega)))
  refine ⟨U, hU, hUd, fun J hJ x hx => ?_⟩
  intro G _ l hl
  obtain rfl | rfl := hl
  exacts [(hUP J hJ).1 x hx, (hUP J hJ).2 x hx]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
