import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.FurtherTheory.TurnedFraming
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# The vector of the half-interval in the frame of a product

The vector of the half-interval may have any number in the frame of a product with a half-interval.
Numbering the vectors anew carries the products of one kind to those of another.  Where this vector
comes last the products are bordisms with free boundary; a quarter turn of the frame along the free
boundary makes the others bordisms with free boundary, too.

## Main definitions

* `FreeBoundary.changeFrame A K`: a linear change of the frame as a map of the spaces of framed
  bordisms with coloured boundary.
* `FreeBoundary.moveLast j`: the automorphism of `ℝ^(n+1)` that reverses the coordinate `j` and
  puts it last.

## Main results

* `FreeBoundary.isTimesHalfInterval_changeFrame_iff`: numbering the vectors of a product anew.
* `FreeBoundary.exists_toColoured_eq`: the products in which the vector of the half-interval comes
  last are bordisms with free boundary.
* `FreeBoundary.exists_turned_iff`: the products whose frame is turned by a quarter turn along the
  free boundary lie in the same components as the products of the bordism with another frame.
-/

open CategoryTheory Opposite Bundle Simplicial

noncomputable section

namespace FurtherTheory.FreeBoundary

open HigherCat HigherBord CobordismProgram HigherFusion
open FurtherNotions.HalfInterval (isTimesHalfInterval_iff putLast_last)

variable {n d : ℕ}

/-- A linear automorphism of `ℝ^n` is a map of the trivial bundle over a point. -/
theorem isFibrewiseIso_const {S : Type} [TopologicalSpace S]
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsFibrewiseIso fun q : S × FrameTotal n =>
      (TotalSpace.mk' _ q.2.proj (A q.2.snd) : FrameTotal n) := by
  refine ⟨?_, fun _ x => x, fun _ _ => A, continuous_snd, fun _ => rfl⟩
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff]
  refine Continuous.prodMk ((continuous_const (y := PUnit.unit)).congr fun _ => rfl) ?_
  exact (LinearMap.continuous_of_finiteDimensional A.toLinearMap).comp
    ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_snd)

/-- Every framed bordism has one with the same manifold whose frame is changed by a linear
automorphism of `ℝ^n`. -/
theorem exists_changed_frame {K : Fin n → SimplexCategory}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ q' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌, q'.1.1 = q.1.1 ∧
      ∀ w, w ∈ q'.1.2 0 ↔ (w.1, TotalSpace.mk' _ w.2.proj (A w.2.snd)) ∈ q.1.2 0 := by
  refine ⟨StableStrTuple.postcomp _ (isFibrewiseIso_const A.symm) q, rfl,
    fun w => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact Set.mem_of_eq_of_mem (y := z)
      (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (A.apply_symm_apply z.2.snd)))) hz
  · exact ⟨_, h, Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (A.symm_apply_apply _)))⟩

/-- The framed bordisms with coloured boundary whose frame has `n` vectors, in `d` directions. -/
abbrev coloured (n d : ℕ) : NUpleSimplicialSpace.{0} d :=
  (PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    n d).obj (1 : ℕ)

/-- The image of a graph under a linear change of the frame is the preimage under its inverse. -/
theorem image_postAt_const {l : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d l)) :
    postAt (fun q : ((Fin d → ℝ) × ExtSimplex l) × FrameTotal n =>
      (TotalSpace.mk' _ q.2.proj (A.symm q.2.snd) : FrameTotal n)) '' G =
        {z | (z.1, TotalSpace.mk' _ z.2.proj (A z.2.snd)) ∈ G} := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : ((z.1, TotalSpace.mk' _ z.2.proj (A (A.symm z.2.snd))) : GraphInf _ _ _ _) = z :=
      Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (A.apply_symm_apply z.2.snd)))
    exact (Set.mem_of_eq_of_mem h hz : _ ∈ G)
  · exact fun h => ⟨_, h, Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (A.symm_apply_apply _)))⟩

/-- The map of the spaces of framed bordisms with coloured boundary that changes the frame by a
linear automorphism of `ℝ^n`: the coordinates of a tangent vector in the old frame are the image of
those in the new one. -/
def changeFrame (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : (Fin d → SimplexCategory)ᵒᵖ) : (coloured n d).obj K ⟶ (coloured n d).obj K where
  app L := TypeCat.ofHom fun p =>
    ⟨(p.1.1, fun β => {z | (z.1, TotalSpace.mk' _ z.2.proj (A z.2.snd)) ∈ p.1.2 β}), by
      obtain ⟨⟨⟨I, G⟩, h⟩, hI, hG⟩ := exists_postAt_bdry p (isFibrewiseIso_const A.symm)
      obtain rfl : I = p.1.1 := hI
      obtain rfl : G = _ := funext fun β => (hG β).trans (image_postAt_const A _)
      exact h⟩
  naturality _ _ _ := rfl

/-! ### Numbering the vectors of a product anew -/

section Number

variable {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory} {k : Fin (n + 1)}
  {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}

/-- The linear automorphism of `ℝ^(n+1)` that puts the coordinate `i` behind the others. -/
def putLastEquiv (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun e := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (i.removeNth (WithLp.ofLp e)) (e i))
  invFun e := WithLp.toLp 2 (i.insertNth (α := fun _ => ℝ) (e (Fin.last n))
    (Fin.init (WithLp.ofLp e)))
  map_add' e f := by
    ext l
    cases l using Fin.lastCases with
    | last => simp
    | cast l => simp [Fin.removeNth]
  map_smul' a e := by
    ext l
    cases l using Fin.lastCases with
    | last => simp
    | cast l => simp [Fin.removeNth]
  left_inv e := by
    ext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
    · simp
    · simp [Fin.removeNth]
  right_inv e := by
    ext l
    cases l using Fin.lastCases with
    | last => simp
    | cast l => simp [Fin.init]

/-- A triple belongs to a product when the triple with the vectors of the frame in another order
belongs to the product in which the vector of the half-interval comes last. -/
theorem putLast_mem_timesHalfInterval_iff (i : Fin (n + 1)) {c : ℝ} {J : Fin (n + 1) → ℕ}
    {I : ∀ i, IntSimplex (J i) 0} {M : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0)}
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    putLast i z ∈ timesHalfInterval k (Fin.last n) c I M ↔ z ∈ timesHalfInterval k i c I M := by
  change _ ∧ _ ∧ _ ∧ _ ∧ GraphInf.lastCoord (putLast (Fin.last n) (putLast i z)) = _ ∧
    dropHalfInterval k (putLast (Fin.last n) (putLast i z)) ∈ M ↔ _
  rw [putLast_last]
  exact Iff.rfl

/-- Numbering the vectors of the frame anew carries the products in which the vector of the
half-interval comes last to those in which it has the number `i`. -/
theorem isTimesHalfInterval_changeFrame_iff (i : Fin (n + 1))
    (p : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌) :
    IsTimesHalfInterval k i q p.1.1
        (((changeFrame (putLastEquiv i) (op K')).app (op ⦋0⦌) p).1.2 0) ↔
      IsTimesHalfInterval k (Fin.last n) q p.1.1 (p.1.2 0) := by
  rw [isTimesHalfInterval_iff, isTimesHalfInterval_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hs : Function.Surjective (putLast i) := fun z =>
    ⟨(z.1, TotalSpace.mk' _ z.2.proj ((putLastEquiv i).symm z.2.snd)),
      Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ((putLastEquiv i).apply_symm_apply z.2.snd)))⟩
  refine Iff.trans ?_ (Set.preimage_injective.2 hs).eq_iff
  refine iff_of_eq (congrArg _ (Set.ext fun z => ?_))
  exact (putLast_mem_timesHalfInterval_iff i z).symm

/-- Every product is one in which the vector of the half-interval comes last, with the vectors
numbered anew. -/
theorem exists_changeFrame_eq {i : Fin (n + 1)} {p : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌}
    (h : IsTimesHalfInterval k i q p.1.1 (p.1.2 0)) :
    ∃ p', IsTimesHalfInterval k (Fin.last n) q p'.1.1 (p'.1.2 0) ∧
      (changeFrame (putLastEquiv i) (op K')).app (op ⦋0⦌) p' = p := by
  have e : (changeFrame (putLastEquiv i) (op K')).app (op ⦋0⦌)
      ((changeFrame (putLastEquiv i).symm (op K')).app (op ⦋0⦌) p) = p := by
    refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
    refine iff_of_eq (congrArg (· ∈ p.1.2 β) (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))))
    exact (putLastEquiv i).symm_apply_apply z.2.snd
  exact ⟨_, (isTimesHalfInterval_changeFrame_iff i _).1 (e.symm ▸ h), e⟩

/-- A product in which the vector of the half-interval comes last is a bordism with free
boundary. -/
theorem exists_toColoured_eq {p : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌}
    (h : IsTimesHalfInterval k (Fin.last n) q p.1.1 (p.1.2 0)) :
    ∃ r : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌,
      freeBoundaryBord.toColoured r = p := by
  obtain ⟨-, -, -, c, -, -, hp⟩ := isTimesHalfInterval_iff.1 h
  refine ⟨⟨p, fun β z hz _ => ?_⟩, rfl⟩
  obtain rfl : β = 0 := Fin.fin_one_eq_zero β
  rw [hp] at hz
  obtain ⟨-, -, -, hv, hl, -⟩ := hz
  rw [putLast_last] at hl
  rw [hl, hv]

end Number

/-! ### Turning the frame of a product -/

section Turn

/-- Two turns in the same plane add up. -/
theorem turnedFraming_turnedFraming (j : Fin n) (θ θ' : C(Fin (n + 1) → ℝ, ℝ))
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)) :
    turnedFraming j θ (turnedFraming j θ' M) = turnedFraming j (θ' + θ) M :=
  Set.ext fun _ => iff_of_eq (congrArg (· ∈ M) (Prod.ext rfl (TotalSpace.ext rfl
    (heq_of_eq (planeTurn_planeTurn j _ _ _)))))

/-- Turning through the angle zero changes nothing. -/
theorem turnedFraming_zero (j : Fin n) (M : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)) :
    turnedFraming j 0 M = M :=
  Set.ext fun _ => iff_of_eq (congrArg (· ∈ M) (Prod.ext rfl (TotalSpace.ext rfl
    (heq_of_eq (planeTurn_zero j _)))))

/-- The family of rotations that turns a framing back. -/
abbrev turnBack (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ))
    (q : ((Fin (n + 1) → ℝ) × ExtSimplex 0) × FrameTotal (n + 1)) : FrameTotal (n + 1) :=
  TotalSpace.mk' _ q.2.proj ((planeTurn j (θ q.1.1)).symm q.2.snd)

/-- Turning back is a continuous family of maps of the trivial bundle over a point. -/
theorem isFibrewiseIso_turnBack (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ)) :
    IsFibrewiseIso (turnBack j θ) := by
  refine ⟨?_, fun _ x => x, fun s _ => (planeTurn j (θ s.1)).symm, continuous_snd, fun _ => rfl⟩
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1}
    (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff]
  refine Continuous.prodMk ((continuous_const (y := PUnit.unit)).congr fun _ => rfl) ?_
  have hθ : Continuous fun q : ((Fin (n + 1) → ℝ) × ExtSimplex 0) × FrameTotal (n + 1) =>
      -θ q.1.1 := (θ.continuous.comp (continuous_fst.comp continuous_fst)).neg
  have hv : Continuous fun q : ((Fin (n + 1) → ℝ) × ExtSimplex 0) × FrameTotal (n + 1) =>
      (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) :=
    (continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin (n + 1)))).continuous).comp continuous_snd
  exact ((continuous_planeTurn j).comp (hθ.prodMk hv)).congr fun q => (planeTurn_symm j _ _).symm

/-- Turning the framing of a framed manifold changes it by this family. -/
theorem image_turnBack (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ))
    (M : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)) :
    postAt (turnBack j θ) '' M = turnedFraming j θ M := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : ((z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (θ z.1.1.2.1)
        ((planeTurn j (θ z.1.1.2.1)).symm z.2.snd))) : GraphInf _ _ _ _) = z :=
      Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ((planeTurn j _).apply_symm_apply z.2.snd)))
    exact (Set.mem_of_eq_of_mem h hz : _ ∈ M)
  · exact fun h => ⟨_, h, Prod.ext rfl
      (TotalSpace.ext rfl (heq_of_eq ((planeTurn j _).symm_apply_apply _)))⟩

/-- Turning the framing of a framed bordism gives a framed bordism with the same intervals. -/
theorem exists_turnedFraming (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ))
    {K' : Fin (n + 1) → SimplexCategory}
    (p : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    ∃ p' : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K')) _⦋0⦌, p'.1.1 = p.1.1 ∧
      p'.1.2 0 = turnedFraming j θ (p.1.2 0) := by
  obtain ⟨p', hI, hG⟩ := exists_postAt_tuple p (isFibrewiseIso_turnBack j θ)
  exact ⟨p', hI, (hG 0).trans (image_turnBack j θ _)⟩

/-- Turning the framing of a framed bordism with coloured boundary gives such a bordism with the
same intervals. -/
theorem exists_turnedFraming_coloured (j : Fin n) (θ : C(Fin (n + 1) → ℝ, ℝ))
    {K' : Fin (n + 1) → SimplexCategory} (p : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌) :
    ∃ p' : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌, p'.1.1 = p.1.1 ∧
      p'.1.2 0 = turnedFraming j θ (p.1.2 0) := by
  obtain ⟨p', hI, hG⟩ := exists_postAt_bdry p (isFibrewiseIso_turnBack j θ)
  exact ⟨p', hI, (hG 0).trans (image_turnBack j θ _)⟩

/-- At every point of a framed bordism with coloured boundary there are tangent vectors with any
given coordinates in the frame. -/
theorem exists_tangent {K : Fin d → SimplexCategory} (p : ((coloured n d).obj (op K)) _⦋0⦌) {z}
    (hz : z ∈ p.1.2 0) (f : EuclideanSpace ℝ (Fin n)) :
    ∃ v, (((z.1.1, v), ⟨PUnit.unit, f⟩) : GraphInf _ _ _ _) ∈ p.1.2 0 := by
  obtain ⟨Q, -, -, hG⟩ := p.2
  obtain ⟨⟨r, hr⟩, -⟩ := Q.2
  obtain ⟨σ, -, hσ⟩ := hr 0
  rw [hG 0, ← hσ] at hz ⊢
  obtain ⟨⟨⟨⟨y, w⟩, hy⟩, rfl⟩, h0⟩ := hz
  let v := (σ.triv ⟨y, hy.1⟩).symm f
  exact ⟨_, ⟨⟨(y, v.1), hy.1, v.2⟩, Prod.ext rfl (TotalSpace.ext rfl
    (heq_of_eq ((σ.triv ⟨y, hy.1⟩).apply_symm_apply f)))⟩, h0⟩

/-- The turned product of a framed bordism with a half-interval is a bordism with free boundary
exactly when the frame makes a quarter turn along the free boundary. -/
theorem exists_turned_product_iff {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory}
    {k : Fin (n + 1)} {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {N : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌} {j : Fin n}
    (h : IsTimesHalfInterval k j.castSucc q N.1.1 (N.1.2 0)) (θ : C(Fin (n + 1) → ℝ, ℝ)) :
    (∃ p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌, p.1.1.1 = N.1.1 ∧
        p.1.1.2 0 = turnedFraming j θ (N.1.2 0)) ↔
      ∀ z ∈ N.1.2 0, z.1.1.1 0 = 0 → Real.sin (θ z.1.1.2.1) = 1 := by
  have hN : ∀ z ∈ N.1.2 0,
      z.1.2.1 0 = (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) j.castSucc := by
    intro z hz
    obtain ⟨-, -, -, -, c, -, -, hN⟩ := h
    rw [hN] at hz
    obtain ⟨-, -, -, hv, hl, -⟩ := hz
    rw [hv, ← hl]
    simp [GraphInf.lastCoord]
  have hj : ∀ (φ : ℝ) (f : EuclideanSpace ℝ (Fin (n + 1))), planeTurn j φ f j.castSucc =
      Real.cos φ * f j.castSucc + Real.sin φ * f (Fin.last n) := fun φ f => by
    simp [planeTurn, (Fin.castSucc_lt_last j).ne]
  constructor
  · rintro ⟨p, -, hp⟩ z hz h0
    have key : ∀ f : EuclideanSpace ℝ (Fin (n + 1)), SignType.sign (f (Fin.last n)) =
        SignType.sign (Real.cos (θ z.1.1.2.1) * f j.castSucc +
          Real.sin (θ z.1.1.2.1) * f (Fin.last n)) := fun f => by
      obtain ⟨v, hv⟩ := exists_tangent N hz (planeTurn j (θ z.1.1.2.1) f)
      have h1 : (((z.1.1, v), ⟨PUnit.unit, f⟩) : GraphInf _ _ _ _) ∈ p.1.1.2 0 := hp ▸ hv
      exact (p.2 0 _ h1 h0).trans (congrArg SignType.sign ((hN _ hv).trans (hj _ _)))
    have hc := key (EuclideanSpace.single j.castSucc 1)
    have hs := key (EuclideanSpace.single (Fin.last n) 1)
    simp at hc hs
    have hc₀ := sign_eq_zero_iff.1 hc.symm
    have hs₀ := sign_eq_one_iff.1 hs.symm
    nlinarith [Real.sin_sq_add_cos_sq (θ z.1.1.2.1)]
  · intro hθ
    obtain ⟨p, hI, hG⟩ := exists_turnedFraming_coloured j θ N
    refine ⟨⟨p, fun β z hz h0 => ?_⟩, hI, hG⟩
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    rw [hG] at hz
    have hs := hθ _ hz h0
    have hc : Real.cos (θ z.1.1.2.1) = 0 := by
      have h := Real.sin_sq_add_cos_sq (θ z.1.1.2.1)
      rw [hs] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    refine congrArg SignType.sign (Eq.symm ((hN _ hz).trans ((hj _ _).trans ?_)))
    rw [hs, hc, zero_mul, one_mul, zero_add]
    rfl

variable {K : Fin (n + 1) → SimplexCategory} {K' : Fin (n + 2) → SimplexCategory} {k : Fin (n + 2)}

/-- The linear automorphism of `ℝ^(n+1)` that puts minus the coordinate `j` behind the others. -/
def moveLast (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun e := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (j.removeNth (WithLp.ofLp e)) (-e j))
  invFun e := WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) (-e (Fin.last n))
    (Fin.init (WithLp.ofLp e)))
  map_add' e f := by
    ext i
    cases i using Fin.lastCases with
    | last => simp; ring
    | cast i => simp [Fin.removeNth]
  map_smul' a e := by
    ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.removeNth]
  left_inv e := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · simp
    · simp [Fin.removeNth]
  right_inv e := by
    ext i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.init]

/-- After a quarter turn of the frame of a product its vectors are those of the product of the
bordism numbered as by `moveLast`, in which the vector of the half-interval comes last. -/
theorem quarterTurn_mem_timesHalfInterval_iff (j : Fin (n + 1)) {c : ℝ} {J : Fin (n + 2) → ℕ}
    {I : ∀ i, IntSimplex (J i) 0} {M M' : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0)}
    (hM : ∀ w, w ∈ M' ↔ (w.1, TotalSpace.mk' _ w.2.proj (moveLast j w.2.snd)) ∈ M)
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0) :
    (z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (Real.pi / 2) z.2.snd)) ∈
        timesHalfInterval k j.castSucc c I M ↔
      z ∈ timesHalfInterval k (Fin.last (n + 1)) c I M' := by
  have hl : GraphInf.lastCoord (putLast j.castSucc
      (z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (Real.pi / 2) z.2.snd))) =
        GraphInf.lastCoord z := by
    simp [planeTurn, GraphInf.lastCoord]
  have hd : dropHalfInterval k (putLast j.castSucc
      (z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (Real.pi / 2) z.2.snd))) =
        ((dropHalfInterval k z).1, TotalSpace.mk' _ (dropHalfInterval k z).2.proj
          (moveLast j (dropHalfInterval k z).2.snd)) := by
    refine Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ?_))
    ext i
    cases i using Fin.lastCases with
    | last =>
      have h : j.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by simp
      simp [dropHalfInterval, planeTurn, moveLast, Fin.removeNth, h]
    | cast i =>
      have h : j.castSucc.succAbove i.castSucc = (j.succAbove i).castSucc := by simp
      simp [dropHalfInterval, planeTurn, moveLast, Fin.removeNth, h]
  change _ ∧ _ ∧ _ ∧ _ ∧ GraphInf.lastCoord (putLast j.castSucc _) = _ ∧ _ ∈ M ↔
    _ ∧ _ ∧ _ ∧ _ ∧ GraphInf.lastCoord (putLast (Fin.last _) z) = _ ∧
      dropHalfInterval k (putLast (Fin.last _) z) ∈ M'
  rw [hl, hd, putLast_last, hM]

/-- The bordism with free boundary `p` is the product of `q` with a half-interval, with its frame
turned in the plane of the vectors number `j` and `n`: in the product the vector of the
half-interval has the number `j`, and along the free boundary the frame makes a quarter turn, which
puts it last. -/
def IsTurnedProduct (j : Fin n) {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory}
    (k : Fin (n + 1)) (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌) : Prop :=
  ∃ (N : ((coloured (n + 1) (n + 1)).obj (op K')) _⦋0⦌) (θ : C(Fin (n + 1) → ℝ, ℝ)),
    IsTimesHalfInterval k j.castSucc q N.1.1 (N.1.2 0) ∧
      (∀ z ∈ N.1.2 0, z.1.1.1 0 = 0 → θ z.1.1.2.1 = Real.pi / 2) ∧
        p.1.1.1 = N.1.1 ∧ p.1.1.2 0 = turnedFraming j θ (N.1.2 0)

/-- The turned products lie in the same components as the products in which the vector of the
half-interval comes last, of the bordism with the vector number `j` reversed and put last. -/
theorem exists_turned_iff (j : Fin (n + 1))
    {q q' : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (hI : q'.1.1 = q.1.1)
    (hq : ∀ w, w ∈ q'.1.2 0 ↔ (w.1, TotalSpace.mk' _ w.2.proj (moveLast j w.2.snd)) ∈ q.1.2 0)
    (x : SSet.π₀ (((freeBoundaryBord (n + 1)).obj (1 : ℕ)).obj (op K'))) :
    (∃ p, IsTimesHalfInterval k (Fin.last (n + 1)) q' p.1.1.1 (p.1.1.2 0) ∧
        SSet.π₀.mk p = x) ↔
      ∃ p, IsTurnedProduct j k q p ∧ SSet.π₀.mk p = x := by
  constructor
  · rintro ⟨p, ⟨-, hl, hk, hends, c, hc, hc', hp⟩, rfl⟩
    change p.1.1.2 0 = _ at hp
    let θ : C(Fin (n + 2) → ℝ, ℝ) := ContinuousMap.const _ (Real.pi / 2)
    obtain ⟨N, hN, hNG⟩ := exists_turnedFraming_coloured j (-θ) (freeBoundaryBord.toColoured p)
    change N.1.2 0 = turnedFraming j (-θ) (p.1.1.2 0) at hNG
    refine ⟨p, ⟨N, θ, isTimesHalfInterval_iff.2 ⟨hl, hk, by rw [hN, ← hI]; exact hends, c,
      by rwa [hN], by rwa [hN], ?_⟩, fun _ _ _ => rfl, hN.symm, ?_⟩, rfl⟩
    · rw [hNG, hp, hN]
      ext z
      refine (quarterTurn_mem_timesHalfInterval_iff j hq _).symm.trans (iff_of_eq (congrArg
        (· ∈ timesHalfInterval k j.castSucc c p.1.1.1 (q.1.2 0)) (Prod.ext rfl (TotalSpace.ext rfl
          (heq_of_eq ((planeTurn_planeTurn j _ _ _).trans ?_))))))
      simp [θ, planeTurn_zero]
    · rw [hNG, turnedFraming_turnedFraming, neg_add_cancel, turnedFraming_zero]
  · rintro ⟨p, ⟨N, θ, ⟨-, hl, hk, hends, c, hc, hc', hN⟩, hθ, hpI, hpG⟩, rfl⟩
    obtain ⟨p', hp, hI', hG⟩ := exists_π₀_mk_eq_planeTurn p j
      ((continuous_const (y := Real.pi / 2)).sub θ.continuous) fun z hz h0 => by
        rw [hpG] at hz
        simp [hθ _ hz h0]
    refine ⟨p', isTimesHalfInterval_iff.2 ⟨hl, hk, ?_, c, ?_, ?_,
      Set.ext fun z => (hG z).trans ?_⟩, hp.symm⟩
    · change ∀ (i : Fin (n + 1)) l l', _ → (p'.1.1.1 _).a l _ = _ ∧ (p'.1.1.1 _).b l _ = _
      rw [hI', hpI, hI]
      exact hends
    · change (p'.1.1.1 k).b 0 _ < c
      rwa [hI', hpI]
    · change c < (p'.1.1.1 k).a _ _
      rwa [hI', hpI]
    · have e : turnHalfIntervalFrame j (θ z.1.1.2.1) (z.1, TotalSpace.mk' _ z.2.proj
          (planeTurn j (Real.pi / 2 - θ z.1.1.2.1) z.2.snd)) =
          (z.1, TotalSpace.mk' _ z.2.proj (planeTurn j (Real.pi / 2) z.2.snd)) :=
        Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq ((planeTurn_planeTurn j _ _ _).trans
          (congrArg (fun φ => planeTurn j φ _) (add_sub_cancel _ _)))))
      rw [hpG, hN]
      change turnHalfIntervalFrame j (θ z.1.1.2.1) (z.1, TotalSpace.mk' _ z.2.proj
          (planeTurn j (Real.pi / 2 - θ z.1.1.2.1) z.2.snd)) ∈
        timesHalfInterval k j.castSucc c N.1.1 (q.1.2 0) ↔ z ∈ timesHalfInterval k _ c p'.1.1.1 _
      rw [hI', hpI, e]
      exact quarterTurn_mem_timesHalfInterval_iff j hq z

/-- A linear change of the frame does not change whether a bordism is a closed cell. -/
theorem isClosedCell_iff_of_changed_frame {K : Fin n → SimplexCategory} (k : ℕ)
    {A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {q q' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} (hI : q'.1.1 = q.1.1)
    (hq : ∀ w, w ∈ q'.1.2 0 ↔ (w.1, TotalSpace.mk' _ w.2.proj (A w.2.snd)) ∈ q.1.2 0) :
    IsClosedCell k q' ↔ IsClosedCell k q := by
  have h : ∀ w, w ∈ q.1.2 0 → (w.1, TotalSpace.mk' _ w.2.proj (A.symm w.2.snd)) ∈ q'.1.2 0 :=
    fun w hw => (hq _).2 (Set.mem_of_eq_of_mem (y := w)
      (Prod.ext rfl (TotalSpace.ext rfl (heq_of_eq (A.apply_symm_apply w.2.snd)))) hw)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · exact ⟨fun ⟨w, hw⟩ => ⟨_, (hq w).1 hw⟩, fun ⟨w, hw⟩ => ⟨_, h w hw⟩⟩
  · rw [hI]
    exact ⟨fun H w hw => (H _ (h w hw) :), fun H w hw => (H _ ((hq w).1 hw) :)⟩

/-- A property of components of bordisms with free boundary holds at a product of a closed cell in
which the vector of the half-interval comes last exactly when it holds at a turned product of a
closed cell. -/
theorem exists_closedCell_turned_iff (m : ℕ) (j : Fin (n + 1))
    {P : (((freeBoundaryBord (n + 1)).obj (1 : ℕ)).obj (op K')) _⦋0⦌ → Prop}
    (hP : ∀ p p', SSet.π₀.mk p = SSet.π₀.mk p' → P p → P p') :
    (∃ (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (p : _),
        IsClosedCell m q ∧
          IsTimesHalfInterval k (Fin.last (n + 1)) q p.1.1.1 (p.1.1.2 0) ∧ P p) ↔
      ∃ (q : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (p : _),
        IsClosedCell m q ∧ IsTurnedProduct j k q p ∧ P p := by
  constructor
  · rintro ⟨q', p, hq', hp, hv⟩
    obtain ⟨q, hI, hq⟩ := exists_changed_frame (moveLast j).symm q'
    have hq₁ : ∀ w, w ∈ q'.1.2 0 ↔
        (w.1, TotalSpace.mk' _ w.2.proj (moveLast j w.2.snd)) ∈ q.1.2 0 := fun w => by
      refine Iff.trans (iff_of_eq (congrArg (· ∈ q'.1.2 0) ?_))
        (hq (w.1, TotalSpace.mk' _ w.2.proj (moveLast j w.2.snd))).symm
      exact Prod.ext rfl (TotalSpace.ext rfl
        (heq_of_eq ((moveLast j).symm_apply_apply w.2.snd).symm))
    obtain ⟨p', hp', e⟩ := (exists_turned_iff j hI.symm hq₁ _).1 ⟨p, hp, rfl⟩
    exact ⟨q, p', (isClosedCell_iff_of_changed_frame m hI hq).2 hq', hp', hP p p' e.symm hv⟩
  · rintro ⟨q, p, hq, hp, hv⟩
    obtain ⟨q', hI, hq'⟩ := exists_changed_frame (moveLast j) q
    obtain ⟨p', hp', e⟩ := (exists_turned_iff j hI hq' _).2 ⟨p, hp, rfl⟩
    exact ⟨q', p', (isClosedCell_iff_of_changed_frame m hI hq').2 hq, hp', hP p p' e.symm hv⟩

end Turn

end FurtherTheory.FreeBoundary
