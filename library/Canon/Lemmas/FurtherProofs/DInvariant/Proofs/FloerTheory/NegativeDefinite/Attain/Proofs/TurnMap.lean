import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection

/-!
# The map that reads the turns

When the lower circles of a frame have with a system of circles an intersection matrix of nonzero
determinant, a combination of their dual maps, with the last row of the adjugate as coefficients,
has degree zero along all lower circles and all circles of the system but the last, and nonzero
degree along that one. The middle circle of a tunnel is homotopic to its core in the band, so every
map has the same degree along the two.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lastDegreeMap`: the map for any
  system of the same kind.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.degree_middleSystem_castSucc`: degrees
  along the middle circles. -/

open scoped Manifold ContDiff Matrix unitInterval

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.GenusDetection
  FurtherProofs.DInvariant.FloerAnalysis.GenusDetection Bruschlinsky FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The middle circle of a tunnel is homotopic to its core. -/
theorem homotopic_middleSystem_castSucc {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (i : Fin t)
    (h₁ : Continuous (F.middleSystem hε hε' i.castSucc))
    (h₂ : Continuous (F.meridianSystem i.castSucc)) :
    (⟨_, h₁⟩ : C(Circle, S)).Homotopic ⟨_, h₂⟩ := by
  have hq : IsOpenQuotientMap (Prod.map (id : I → I) Circle.exp) :=
    IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  have hp : ∀ c : ℝ, Periodic (fun s => F.band i (s, c * Real.sin s)) (2 * Real.pi) := fun c s => by
    simp only [Real.sin_add_two_pi]
    exact (F.isBand i).periodic s _
  have hc : Continuous fun x : I × Circle =>
      graphCircle (F.band i) (fun s => (1 - (x.1 : ℝ)) * ε * Real.sin s) x.2 := by
    refine hq.continuous_comp_iff.1 ?_
    convert (F.isBand i).contMDiff.continuous.comp
      (by fun_prop : Continuous fun x : I × ℝ => (x.2, (1 - (x.1 : ℝ)) * ε * Real.sin x.2))
    ext x
    exact circleDescent_exp (hp _) x.2
  exact ⟨{ toFun := _, continuous_toFun := hc
           map_zero_left := fun u => by simp [TriangleFrame.middleSystem]
           map_one_left := fun u => by simp [TriangleFrame.meridianSystem]; rfl }⟩

/-- **Every map has the same degree along the middle circle of a tunnel and along its core.** -/
theorem degree_middleSystem_castSucc {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (i : Fin t)
    (v : C(S, Circle)) (h₁ : Continuous (F.middleSystem hε hε' i.castSucc))
    (h₂ : Continuous (F.meridianSystem i.castSucc)) :
    Circle.degree (v.comp ⟨_, h₁⟩) = Circle.degree (v.comp ⟨_, h₂⟩) := by
  rw [← degree_cls, ← degree_cls,
    degree_eq_of_homotopic (homotopic_middleSystem_castSucc F hε hε' i h₁ h₂)]

variable [RiemannSurface S] [CompactSpace S]

/-- **A map that reads the last circle of a system.**  If the lower circles have with a system
an intersection matrix of nonzero determinant, some map has degree zero along the lower circles and
all circles of the system but the last, and nonzero degree along that one. -/
theorem exists_lastDegreeMap {e : Fin (t + 1) → Circle → S}
    (he : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e j))
    (hae : IsTransversePair F.lower e) (hdet : (intersectionMatrix F.lower e).det ≠ 0) :
    ∃ u : C(S, Circle),
      (∀ k, Circle.degree
        (u.comp ⟨F.lower k, (F.lower_isSmoothEmbedding k).isEmbedding.continuous⟩) = 0) ∧
      (∀ i : Fin t,
        Circle.degree (u.comp ⟨e i.castSucc, (he i.castSucc).isEmbedding.continuous⟩) = 0) ∧
      Circle.degree (u.comp ⟨e (Fin.last t), (he (Fin.last t)).isEmbedding.continuous⟩) ≠ 0 := by
  classical
  choose v hv using fun k => exists_isDualMap (F.lower_isSmoothEmbedding k)
  set M := intersectionMatrix F.lower e with hM
  obtain ⟨u, hu⟩ := cls_surjective (∑ k, M.adjugate (Fin.last t) k • cls (v k))
  have hdeg : ∀ δ : C(Circle, S), Circle.degree (u.comp δ) =
      ∑ k, M.adjugate (Fin.last t) k * Circle.degree ((v k).comp δ) := fun δ => by
    simp only [← degree_cls, hu, map_sum, map_smul, smul_eq_mul]
  have hend : ∀ j, Circle.degree (u.comp ⟨e j, (he j).isEmbedding.continuous⟩) =
      M.det * (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ) (Fin.last t) j := fun j => by
    rw [hdeg, Finset.sum_congr rfl fun k _ => by
      rw [degree_eq_algebraicIntersection (F.lower_isSmoothEmbedding k) (he j) (hae k j) (hv k),
        ← intersectionMatrix_apply],
      ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨u, fun l => ?_, fun i => ?_, ?_⟩
  · rw [hdeg]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    rcases eq_or_ne l k with rfl | hne
    · exact (hv l).degree_self _
    · exact (hv k).degree_of_disjoint _ (F.lower_disjoint hne)
  · rw [hend, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne', mul_zero]
  · rw [hend, Matrix.one_apply_eq, mul_one]
    exact hdet

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
