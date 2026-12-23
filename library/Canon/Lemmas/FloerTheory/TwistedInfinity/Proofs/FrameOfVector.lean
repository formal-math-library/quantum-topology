/-
A frame on which a functional has one value other than zero.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlidDiagram
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems

/-!
# Even frames adapted to a functional

The surface of a diagram whose intersection numbers are not all zero carries a frame for winding all
periodic domains over its lower circles, with cores that bound discs in the upper handlebody, such
that a given combination of the jumps across the lower circles is zero on all periodic domains of
the frame but one.  Slides over one more circle make the upper boundaries of the periodic domains
even.

## Main result

* `FloerTheory.TwistedInfinity.exists_evenFrame_of_vector`
-/

open scoped Manifold ContDiff Matrix
open Set HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.TorsionNonvanishing FloerTheory.GradingAgreement FloerAnalysis.GenusDetection
open FloerAnalysis.MOV (BoundsDiscIn)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Even frames adapted to a functional.**  If the intersection numbers of a diagram are not all
zero, and the lower coefficients of each null combination have an even sum, then its surface has an
even frame over its lower circles, with cores that bound discs in the upper handlebody, such that
the combination `v` of the jumps across the lower circles is zero on all periodic domains of the
frame but one. -/
theorem exists_evenFrame_of_vector (D : AnalyticDiagram o)
    (hM : intersectionMatrix D.lower D.upper ≠ 0)
    (hD : ∀ (ha : ∀ i, Continuous (D.lower i)) (hb : ∀ i, Continuous (D.upper i)) x y,
      IsNullCombination ha hb x y → Even (∑ i, x i)) (v : Fin (D.genus + 1 - 1) → ℤ) :
    ∃ (k : ℕ) (F : WindFrame D.Surface (D.genus + 1 - 1) k) (c : Fin k → ℤ), F.lower = D.lower ∧
      IsEvenPair F.lower F.core ∧ (∀ j, BoundsDiscIn D.upperBody (D.inclusion ∘ F.core j)) ∧
      (∀ i j, c i ≠ 0 → c j ≠ 0 → i = j) ∧
      ∀ b x, (∀ i θ, D.lower i (Circle.exp θ) ∉ circleSet F.core →
        HasJump (F.periodic b) (D.lower i) θ (x i)) → x ⬝ᵥ v = c b := by
  classical
  obtain ⟨hS, ha, hb, hab₀⟩ := isAttachingFamily_diagram D
  have := hS.connectedSpace
  have := hS.compactSpace
  obtain ⟨w, hw⟩ := exists_degree_eq hS ha v
  obtain ⟨k, idx, b, hb', x, y, hj, hab, hxy, hyi, hbasis, hev, hx, hone⟩ :=
    exists_evenSystem hS ha hb hab₀ hM w
  obtain ⟨P, hP, hPj, hspan⟩ := exists_periodicBasis_of_null hS ha hb' hab hxy hyi hbasis
  obtain ⟨F, hl, hz, rfl, hcore⟩ := exists_windFrame hS ha hb' hab idx hP hPj hspan
  have hc := F.isAttachingFamily_core
  choose s hs hsd using fun j => exists_sign_degree_comp
    (γ := ⟨b j, (hb'.1 j).isEmbedding.continuous⟩)
    (δ := ⟨F.core j, (hc.1.1 j).isEmbedding.continuous⟩)
    (hb'.1 j).isEmbedding.injective (hc.1.1 j).isEmbedding.injective (hcore j)
  -- the null combinations of the frame
  have hnull {n m : Fin (D.genus + 1 - 1) → ℤ} {h₁ : ∀ i, Continuous (F.lower i)}
      {h₂ : ∀ i, Continuous (F.core i)} (h : IsNullCombination h₁ h₂ n m) :
      n = ∑ q, (s (F.idx q) * m (F.idx q)) • x q ∧
        (fun j => s j * m j) = ∑ q, (s (F.idx q) * m (F.idx q)) • y q := by
    refine hbasis n (fun j => s j * m j) fun u => ?_
    have e := h u
    simp only [hl, hsd] at e
    exact (congrArg _ (Finset.sum_congr rfl fun j _ => by ring)).trans e
  obtain ⟨x', y', hxy', hxj, -, hyi'⟩ := F.exists_frame_jumps
  have hx' (q : Fin k) : x' q = -s (F.idx q) • x q := by
    refine (hnull (hxy' q)).1.trans ((Finset.sum_eq_single q (fun p _ hp => ?_) (by simp)).trans ?_)
    · rw [hyi', if_neg hp, mul_zero, zero_smul]
    · rw [hyi', if_pos rfl, mul_neg_one]
  refine ⟨k, F, fun q => x' q ⬝ᵥ v, hl, fun h₁ h₂ n m h => ?_, fun j => ?_, fun p q hp hq => ?_,
    fun q n hn => ?_⟩
  · obtain ⟨hn, hm⟩ := hnull h
    have hsum (t : Fin k → Fin (D.genus + 1 - 1) → ℤ) (ht : ∀ q, Even (∑ i, t q i))
        (r : Fin k → ℤ) : Even (∑ i, (∑ q, r q • t q) i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.even_sum _ fun q _ => by
        rw [← Finset.mul_sum]
        exact (ht q).mul_left _
    refine ⟨hn ▸ hsum x (fun q => (hx q).elim fun m hm => hD _ _ _ _ hm) _, ?_⟩
    have h1 : Even (∑ j, s j * m j) := (congrArg (fun t => Even (∑ j, t j)) hm).mpr (hsum y hev _)
    have h2 : Even (∑ j, (s j * m j - m j)) := Finset.even_sum _ fun j _ => by
      obtain h | h := mul_self_eq_one_iff.1 (hs j) <;> rw [h]
      · simp
      · exact ⟨-m j, by ring⟩
    rw [Finset.sum_sub_distrib] at h2
    exact (Int.even_sub.1 h2).1 h1
  · have hι := D.isDiagram.complexStructure.isEmbedding
    have hdisc := exists_disc_of_systemsJoined (o := o) hι (T := D.upperBody)
      (fun x => (D.isDiagram.complexStructure.range_eq.le (mem_range_self x)).2) hj fun i =>
        let ⟨G, hG, hGs, _, hGu⟩ := D.isDiagram.isPointed.upper_bounds i
        ⟨⟨G, hG.continuous⟩, hGs, hGu⟩
    refine MOV.exists_disc_of_range_eq (hι.comp (hb'.1 j).isEmbedding)
      (g := fun u => D.inclusion (F.core j u))
      (hι.continuous.comp (hc.1.1 j).isEmbedding.continuous) ?_ (hdisc j)
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := (hcore j).subset ⟨u, rfl⟩
    exact ⟨t, congrArg D.inclusion ht⟩
  · have h (q) (hq : x' q ⬝ᵥ v ≠ 0) :
        ∑ i, x q i * Circle.degree (w.comp ⟨D.lower i, ha.isCurveFamily.continuous i⟩) ≠ 0 := by
      rw [hx', smul_dotProduct] at hq
      rw [Finset.sum_congr rfl fun i _ => congrArg (x q i * ·) (hw i)]
      exact right_ne_zero_of_mul hq
    exact hone p q (h p hp) (h q hq)
  · refine congrArg (· ⬝ᵥ v) (funext fun i => ?_)
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem
      (F.isAttachingFamily_lower F.z_notMem_lower).isCurveFamily hc.1.isCurveFamily hc.2.crosses i
    have hθ' : F.lower i (Circle.exp θ) ∉ circleSet F.core := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h; hθ j hj
    exact (hn i θ (hl ▸ hθ')).unique (hl ▸ hxj q i θ hθ')

end FloerTheory.TwistedInfinity

end
