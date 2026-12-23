/-
The numbers of solutions of two families over the line which are faces of a family over the plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Sweeps
import Canon.Lemmas.FurtherProofs.SingularCube.FrameSigns

/-!
# Two families over the line with homotopic numbers

Two families over the line are faces of one complete family over the plane, in opposite
orientations.  On the rest of infinity there are no solutions of dimension one.  Then the numbers of
solutions of both families are homotopic.

## Main result

* `FurtherProofs.Orbifold.Passage.exists_sub_eq_of_isComplete`
-/

open scoped Manifold ContDiff
open Set Manifold Filter Module
open FurtherProofs.InstantonKnot (Slab basisSign)
open FurtherProofs.SingularCube (faceMap faceTime faceTime_faceMap symm_faceMap_fst)

noncomputable section

namespace FurtherProofs.Orbifold.Passage

open Bordism QuaternionBundle.Ends

/-- The sign of an isomorphism of one space is that of its determinant. -/
private theorem basisSign_eq_sign {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : V ≃L[ℝ] V) :
    basisSign e = SignType.sign (LinearMap.det (e : V →ₗ[ℝ] V)) := by
  have h1 : basisSign e = SignType.sign ((finBasis ℝ V).det
    (((finBasis ℝ V).map e.toLinearEquiv).reindex (finCongr e.finrank_eq))) := rfl
  have h2 : ⇑(((finBasis ℝ V).map e.toLinearEquiv).reindex (finCongr e.finrank_eq)) =
      (e : V →ₗ[ℝ] V) ∘ finBasis ℝ V := by
    ext i
    simp
  rw [h1, h2, Basis.det_comp, Basis.det_self, mul_one]

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c c' : ℝ} {N N' : FloerSlice} {w : Wall F N.datum r}
  {w' : Wall F N'.datum r} {p : Passage w w'}

/-- **Two constant faces** of a complete family over the plane, in opposite orientations.  If there
are no solutions of dimension one on the rest of infinity, then the numbers of solutions on both
faces are homotopic. -/
theorem exists_sub_eq_of_isComplete (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hr : 3 ≤ r)
    {R : Family p.bundle (ℝ × ℝ)} (hR : p.IsComplete R c') {P : Bool → Family p.bundle ℝ}
    (hP : ∀ b, p.toWallPart.IsAlmostComplete (P b) c) {e : Bool → (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ}
    (h0 : 0 < LinearMap.det (e true : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (h0' : LinearMap.det (e false : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) < 0)
    (he : ∀ b, ¬SameRay ℝ (e b (0, 1)) (e (!b) (0, 1))) {g : Bool → ℝ → ℝ}
    (hg : ∀ b, ContDiff ℝ ∞ (g b))
    (h : ∀ b, ∃ a, ∀ l, a ≤ faceTime (e b) (g b) l → R.CoincidesAt l (P b) ((e b).symm l).1)
    {ℱ : Filter (ℝ × ℝ)} (hℱ : R.HasDimensionsAlong p.ends ℱ 2)
    (hΛ : cocompact (ℝ × ℝ) ≤ (⨆ b, comap (faceTime (e b) (g b)) atTop) ⊔ ℱ) :
    ∃ m : N.Generator → N'.Generator → ℤ, ∀ x y,
      p.signs.number (hP true).isIn.toIsOver univ (limits (fun _ => x) fun _ => y) -
        p.signs.number (hP false).isIn.toIsOver univ (limits (fun _ => x) fun _ => y) =
          ∑ s, N.differential x s * m s y - ∑ s, m x s * N'.differential s y := by
  have hN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part
  choose U _ hU hU' using fun b => (hP b).isAlmostComplete.exists_isRegularOver
    (hM.hasIndexStep.openPart p.part) hN (hP b).isIn.toIsCylindrical p.exists_time_pos
    isCompact_empty
  have h1 (b) : ∀ᶠ t in atTop, ∀ l, R.CoincidesAt (faceMap (e b) (g b) t l) (P b) l := by
    obtain ⟨a, ha⟩ := h b
    filter_upwards [eventually_ge_atTop a] with t ht l
    have h1 := ha (faceMap (e b) (g b) t l) (ht.trans_eq (faceTime_faceMap _ _).symm)
    rwa [symm_faceMap_fst] at h1
  let S : Slab r := ⟨1, 2, by norm_num, by norm_num, by linarith⟩
  have h2 (x y) := (eventually_sum_mul_eq hM hR (β := Empty) (K := fun b => b.elim)
    (k := fun b => b.elim) (p' := fun b => b.elim) (p'' := fun b => b.elim) (n := fun b => b.elim)
    (S := S) (χ := fun b => b.elim) (fun b => b.elim) (Λ' := fun _ => ℝ) (Λ'' := fun _ => ℝ)
    (P' := fun b => b.elim) (P'' := fun b => b.elim) (c' := 1) (fun b => b.elim) (fun b => b.elim)
    one_pos (by linarith) le_rfl (show 2 + 1 ≤ 2 * r by linarith) (e := fun b => b.elim)
    (g := fun b => b.elim) (fun b => b.elim) (fun b => b.elim) (γ := Bool) (P₁ := P)
    (fun b => (hP b).isIn.toIsOver) hU hU' (e₁ := e) (g₁ := g) hg h1 (by
      rintro (b | b) (b' | b') hb
      exacts [b.elim, b.elim, b'.elim,
        Bool.eq_not_of_ne (fun h => hb (congrArg Sum.inr h.symm)) ▸ he b]) hℱ
    (hΛ.trans (sup_le_sup_right le_sup_right _)) x y).exists
  refine ⟨fun x y => InstantonKnot.lastSign ℝ * InstantonKnot.lastSign Unit *
    boundarySign (ℝ × ℝ) * p.number hR x y, fun x y => ?_⟩
  obtain ⟨t, ht⟩ := h2 x y
  have h3 : (InstantonKnot.lastSign ℝ * InstantonKnot.lastSign Unit) *
      (InstantonKnot.lastSign ℝ * InstantonKnot.lastSign Unit) = 1 := by
    rw [mul_mul_mul_comm, InstantonKnot.lastSign_mul_self, InstantonKnot.lastSign_mul_self, one_mul]
  have h4 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fintype.sum_bool, basisSign_eq_sign,
    sign_pos h0, sign_neg h0', SignType.coe_one, SignType.coe_neg_one, h4] at ht
  simp only [mul_left_comm _ (InstantonKnot.lastSign ℝ * InstantonKnot.lastSign Unit *
    boundarySign (ℝ × ℝ)), mul_assoc _ _ (N'.differential _ _), ← Finset.mul_sum]
  linear_combination (InstantonKnot.lastSign ℝ * InstantonKnot.lastSign Unit) * ht -
    (p.signs.number (hP true).isIn.toIsOver univ (limits (fun _ => x) fun _ => y) -
      p.signs.number (hP false).isIn.toIsOver univ (limits (fun _ => x) fun _ => y)) * h3

end FurtherProofs.Orbifold.Passage
