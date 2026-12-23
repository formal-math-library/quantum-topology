import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TriangleReduction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TwistedTriangleDiagram

/-!
# The twisted triangle map of taking one index out

Two classes of triangles through the distinguished point with the same other corners differ by a
class of discs from a generator to itself.  At a torsion generator that has degree zero, so the
index less twice the multiplicity at the basepoint is one number and the triangles of index zero
have bounded multiplicity.  So at a regular family all of them make a twisted triangle map, and
when the distinguished point is a cycle this is a chain map between torsion parts.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.index_sub_two_mul_eq`:
  one number.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.triangleInputs_parts`:
  the inputs. -/

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration

open FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

namespace WindFrame.IsThetaShift

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ}
  {η ψ : ℝ} (hs : F.IsThetaShift A j n h η ψ) (hd : 0 < d)
  (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
  (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)
  (hb : ∀ q s, |h q s| + 2 * |η| < 1)

include hb in
/-- **One degree of triangles**: at a torsion first corner the index less twice the multiplicity
at the basepoint does not depend on the class. -/
theorem index_sub_two_mul_eq {x : ((hs.triple hd hA hA').pair 0 1 (by decide)).Generator}
    (hx : IsTorsionAt _ x) (v : (hs.triple hd hA hA').Generator 0 2)
    {y : SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d}
    (hy : y = F.thetaPoint A j n h ψ)
    {e e₀ : TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
      (torus (range ∘ (hs.triple hd hA hA').curve 1))
      (torus (range ∘ (hs.triple hd hA hA').curve 2)) x.1 y v.1} {μ μ₀ m m₀ : ℤ}
    (hμ : IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
      (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e μ)
    (hμ₀ : IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
      (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) e₀ μ₀)
    (hm : IsTriangleMultiplicity ((hs.triple hd hA hA').w ⟨0, Nat.one_pos⟩) e m)
    (hm₀ : IsTriangleMultiplicity ((hs.triple hd hA hA').w ⟨0, Nat.one_pos⟩) e₀ m₀) :
    μ - 2 * m = μ₀ - 2 * m₀ := by
  have : Nonempty X := ⟨F.z⟩
  subst hy
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities e
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities e₀
  obtain ⟨φ, hφ, hmult⟩ := hs.exists_class_of_triangles (fun q s => (hb q s).le) x.2.1 x.2.2 x.2.1
    x.2.2 v.2.1 v.2.2 ((WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
    hμ hμ₀ hf hf₀
  have ha := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 0 l
  have hB := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 1 l
  have hc := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 2 l
  have hz := hmult F.z ha hB hc fun q _ s r hr => F.windBand_ne_z A n q (p := (s, r)) (by
    show |r| < 1
    linarith [hb q s, abs_sub_abs_le_abs_sub r (h q s)])
  obtain rfl : f F.z = m :=
    (existsUnique_isTriangleMultiplicity ha hB hc e).unique (hf F.z ha hB hc) hm
  obtain rfl : f₀ F.z = m₀ :=
    (existsUnique_isTriangleMultiplicity ha hB hc e₀).unique (hf₀ F.z ha hB hc) hm₀
  have := hx ((μ - μ₀) - 2 * (f F.z - f₀ F.z))
    ⟨φ, μ - μ₀, fun _ => f F.z - f₀ F.z, hφ, fun _ => hz, by
      show _ = maslovDifference (μ - μ₀) fun _ : Fin 1 => f F.z - f₀ F.z
      simp [maslovDifference]⟩
  omega

include hb in
/-- **The inputs of the twisted triangle map** on two torsion parts, with all classes. -/
theorem triangleInputs_parts [Fact (1 ≤ (3 : ℝ≥0∞))] (hw : F.IsWinding n h)
    (hw' : F.IsWinding n (F.shiftHeights j h η ψ)) (hn : n ≠ 0)
    (Δ : MultiAnalyticData (hs.triple hd hA hA')) (hadm : (hs.triple hd hA hA').IsAdmissible)
    {J : Fin 3 → Fin 3 → (hs.triple hd hA hA').PathOn} {K : (hs.triple hd hA hA').FamilyOn}
    (h₀₁ : Δ.IsGoodPath 3 0 1 (by decide) (J 0 1)) (h₁₂ : Δ.IsGoodPath 3 1 2 (by decide) (J 1 2))
    (h₀₂ : Δ.IsGoodPath 3 0 2 (by decide) (J 0 2)) (hK : Δ.IsRegularFamily 3 J 0 1 2 K)
    {θ : (hs.triple hd hA hA').Generator 1 2} (hθ : θ.1 = F.thetaPoint A j n h ψ)
    (hfin : ∀ y, Finite (Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2)
      (J 1 2) θ y))
    {x₀ : ((hs.triple hd hA hA').pair 0 1 (by decide)).Generator} (hx₀ : IsTorsionAt _ x₀)
    {v₀ : ((hs.triple hd hA hA').pair 0 2 (by decide)).Generator} (hv₀ : IsTorsionAt _ v₀)
    {s : ℕ} (hk : s ≤ k) :
    FloerTheory.TorsionNonvanishing.TriangleInputs ((hs.triple hd hA hA').curve
        0) ((hs.triple hd hA hA').curve 1)
      ((hs.triple hd hA hA').curve 2) (F.twistPoints hk) (J 0 1) (J 1 2) (J 0 2) K
      (fun _ _ _ _ => True) (part ((hs.triple hd hA hA').pair 0 1 (by decide)) x₀) θ
      (part ((hs.triple hd hA hA').pair 0 2 (by decide)) v₀) := by
  have : Nonempty X := ⟨F.z⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin (hs.triple hd hA hA').k) := inferInstanceAs (Subsingleton (Fin 1))
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex h01 h12 h02 h₀₁.path h₁₂.path h₀₂.path hp hp' T
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  have : CompactSpace (SymmetricProductSpace (hs.triple hd hA hA').Surface
      (hs.triple hd hA hA').d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric
    (M := SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d)
    (E := Fin (hs.triple hd hA hA').d → ℂ)
  have hends := Δ.levelEnds_of_charts h01 h12 h02 hp hp' h₀₁ h₁₂ h₀₂
    (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 h₀₁.path h₁₂.path h₀₂.path hp hp' T) hindex hK
    rfl ⟨0, Nat.one_pos⟩ hadm g he (Δ.hasBoundedCharts_of_isRegularFamily ⟨0, Nat.one_pos⟩
      h01 h12 h02 hp hp' h₀₁.toIsRegularPath h₁₂.toIsRegularPath h₀₂.toIsRegularPath hindex hK
      g he le_rfl)
  have hq₀ := fun a => hw.twistPoints_notMem F hn A hk a
  have hq₂ := fun a => hw'.twistPoints_notMem F hn (A.erase j) hk a
  refine triangleInputs Δ h12 h02 h₁₂ hK ⟨0, Nat.one_pos⟩ hends (fun a hm => ?_)
    (twistedInputs_part (Δ.pairData 0 1 h01) rfl (hadm.pair h01) h₀₁.path h₀₁.isMinusRegular hx₀
      hq₀)
    (twistedInputs_part (Δ.pairData 0 2 h02) rfl (hadm.pair h02) h₀₂.path h₀₂.isMinusRegular hv₀
      hq₂)
    hfin ?_ (fun _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
    fun _ _ _ _ _ _ _ => Iff.rfl
  · obtain ⟨b, hb'⟩ := mem_iUnion.1 hm
    fin_cases b
    exacts [hq₀ a (Or.inl hb'), hq₀ a (Or.inr hb'), hq₂ a (Or.inr hb')]
  intro x hx y hy v _
  have hxt : IsTorsionAt _ x := (isGradedSet_part hx₀).isTorsionAt hx
  have ha := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 0 l
  have hB := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 1 l
  have hc := fun l => (hs.triple hd hA hA').w_notMem_circle' ⟨0, Nat.one_pos⟩ 2 l
  -- each triangle gives a class at the distinguished point
  have hclass : ∀ t : Selected ((hs.triple hd hA hA').curve 0) ((hs.triple hd hA hA').curve 1)
      ((hs.triple hd hA hA').curve 2) K (fun _ _ _ _ => True) x y v,
      ∀ m, IsTriangleMultiplicity ((hs.triple hd hA hA').w ⟨0, Nat.one_pos⟩) t.1.1.1 m →
      ∃ (c : TriangleClass (torus (range ∘ (hs.triple hd hA hA').curve 0))
        (torus (range ∘ (hs.triple hd hA hA').curve 1))
        (torus (range ∘ (hs.triple hd hA hA').curve 2)) x.1 θ.1 v.1) (μ m' : ℤ),
        IsTriangleIndex (range ∘ (hs.triple hd hA hA').curve 0)
          (range ∘ (hs.triple hd hA hA').curve 1) (range ∘ (hs.triple hd hA hA').curve 2) c μ ∧
        IsTriangleMultiplicity ((hs.triple hd hA hA').w ⟨0, Nat.one_pos⟩) c m' ∧ μ ≤ 1 ∧
          m ≤ m' := fun t m hm => by
    rcases hy with rfl | ⟨⟨o⟩⟩
    · exact ⟨t.1.1.1, 0, m, t.1.1.2, hm, zero_le_one, le_rfl⟩
    obtain ⟨a, ha', -⟩ := CLS.existsUnique_hasClassMultiplicity hB hc o.1.1
    exact ⟨spliceSecond o.1.1 t.1.1.1, 1 + 0, a + m,
      Polygon.isTriangleIndex_spliceSecond ((hs.triple hd hA hA').isCurveFamily_curve 0)
        ((hs.triple hd hA hA').isCurveFamily_curve 1) ((hs.triple hd hA hA').isCurveFamily_curve 2)
        ((hs.triple hd hA hA').pair 0 1 h01).crosses ((hs.triple hd hA hA').pair 1 2 h12).crosses
        ((hs.triple hd hA hA').pair 0 2 h02).crosses o.1.2 t.1.1.2,
      isTriangleMultiplicity_spliceSecond ha hB hc ha' hm, by norm_num,
      by linarith [Δ.disc_nonneg_basepoint ⟨0, Nat.one_pos⟩ h12 h₁₂.path _ _ o a ha']⟩
  by_cases hne : Nonempty (Selected ((hs.triple hd hA hA').curve 0)
      ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) K
      (fun _ _ _ _ => True) x y v)
  · obtain ⟨t₀⟩ := hne
    obtain ⟨n₀, hn₀, -⟩ := existsUnique_isTriangleMultiplicity ha hB hc t₀.1.1.1
    obtain ⟨c₀, μ₀, m₀, hμ₀, hm₀, -⟩ := hclass t₀ n₀ hn₀
    refine ⟨m₀ + |μ₀| + 1, fun t m hm => ?_⟩
    obtain ⟨c, μ, m', hμ, hm', hμ1, hle⟩ := hclass t m hm
    have := index_sub_two_mul_eq hs hd hA hA' hb hxt v hθ hμ hμ₀ hm' hm₀
    have := le_abs_self μ₀
    have := neg_abs_le μ₀
    omega
  · exact ⟨0, fun t => absurd ⟨t⟩ hne⟩

end WindFrame.IsThetaShift

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
