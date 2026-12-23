import Canon.Lemmas.Cluster.FlipQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.GreenRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.Arrows

/-!
# The integral quiver of an `m`-triangulated quadrilateral

The vertices of two `m`-triangulated triangles glued along an edge are the points of
`Cluster.FlipSeed.InQuad`.  Without the half arrows along the four sides their exchange matrix is
integral; the rows of the centres of a flip at their turn are those of squares.

## Main statements

* `GarsideBaxter.DonaldsonThomas.QuadPoint`, `GarsideBaxter.DonaldsonThomas.quadMatrix`: the
  vertices and the matrix.
* `GarsideBaxter.DonaldsonThomas.quadMutations`: the centres of the flip, in their order.
* `GarsideBaxter.DonaldsonThomas.quadStage_apply`: the row of a centre at its turn.
-/

open Cluster Cluster.FlipSeed

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

/-- The vertices of the quadrilateral. -/
abbrev QuadPoint (m : ℕ) : Type :=
  {p : ℤ × ℤ // InQuad (m : ℤ) p}

variable {m : ℕ}

/-- A quadrilateral has finitely many points. -/
instance : Fintype (QuadPoint m) :=
  Fintype.subtype ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (InQuad (m : ℤ)))
    fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
      intro h
      simp only [InQuad] at h
      omega

/-- The exchange matrix of the quadrilateral without the half arrows along its sides. -/
def quadMatrix (m : ℕ) : Matrix (QuadPoint m) (QuadPoint m) ℤ :=
  Matrix.of fun u v => if OnOneSide (m : ℤ) u.1 v.1 then 0 else -pairing u.1 v.1

/-- The matrix of the quadrilateral is skew-symmetric. -/
theorem quadMatrix_skew (u v : QuadPoint m) : quadMatrix m u v = -quadMatrix m v u := by
  have h : OnOneSide (m : ℤ) u.1 v.1 ↔ OnOneSide (m : ℤ) v.1 u.1 := by
    simp only [OnOneSide]; omega
  simp only [quadMatrix, Matrix.of_apply, h, pairing_skew u.1 v.1]
  split_ifs <;> simp

/-- The labelling of the first triangle by its points. -/
def firstLabel (r : TriangleVertex m) : QuadPoint m :=
  ⟨firstPoint r, inQuad_firstPoint r⟩

/-- The labelling of the second triangle by its points. -/
def secondLabel (r : TriangleVertex m) : QuadPoint m :=
  ⟨secondPoint r, inQuad_secondPoint r⟩

variable (hm : 2 ≤ m)

/-- The vertex with the label of a point is the point. -/
theorem quadVertex_label {p : ℤ × ℤ} (hp : InQuad (m : ℤ) p) :
    quadVertex hm firstLabel secondLabel p = (⟨p, hp⟩ : QuadPoint m) := by
  obtain ⟨σ, x⟩ := p
  rw [quadVertex, dif_pos hp]
  simp only [InQuad] at hp
  split_ifs with h
  all_goals
    refine Subtype.ext ?_
    simp only [firstLabel, secondLabel, firstPoint, secondPoint, Prod.mk.injEq]
    omega

/-- The two labellings form a flip pair. -/
theorem isFlipPair_label : IsFlipPair hm (firstLabel (m := m)) secondLabel := by
  refine ⟨fun p r hp h1 h2 => Subtype.ext ?_, fun a ha b hb h => ?_⟩
  · have := p.valid
    have := r.valid
    simp only [firstLabel, secondLabel, firstPoint, secondPoint, Prod.mk.injEq]
    omega
  · rw [quadVertex_label hm ha, quadVertex_label hm hb] at h
    exact congrArg Subtype.val h

/-- The mutations of the flip. -/
def quadMutations (m : ℕ) : List (QuadPoint m) :=
  Flip.mutations firstLabel secondLabel

/-- The centres of the steps before step `i + 1`. -/
def quadSteps (i : ℕ) : List (QuadPoint m) :=
  ((List.range i).flatMap (squareCentres m)).map (quadVertex hm firstLabel secondLabel)

/-- The mutations of the quadrilateral are all the steps. -/
theorem quadMutations_eq : quadMutations m = quadSteps hm (m - 1) :=
  mutations_eq_map hm _ _

/-- The centres of step `i + 1`. -/
def quadStep (i : ℕ) : List (QuadPoint m) :=
  (squareCentres m i).map (quadVertex hm firstLabel secondLabel)

/-- The steps up to the next one. -/
theorem quadSteps_succ (i : ℕ) : quadSteps hm (i + 1) = quadSteps hm i ++ quadStep hm i := by
  simp [quadSteps, quadStep, List.range_succ]

/-- The points of a step. -/
theorem mem_quadStep {i : ℕ} (hi : i + 1 ≤ m - 1) {k : QuadPoint m} :
    k ∈ quadStep hm i ↔ InStep (m : ℤ) ((i : ℤ) + 1) k.1 := by
  obtain ⟨hn, hmem⟩ := isFlipSequence_squareCentres m i (by omega)
  rw [quadStep, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [quadVertex_label hm (inQuad_of_inStep ((hmem p).1 hp))]
    exact (hmem p).1 hp
  · exact fun h => ⟨k.1, (hmem _).2 h, quadVertex_label hm k.2⟩

/-- A step has no repeated points. -/
theorem nodup_quadStep {i : ℕ} (hi : i + 1 ≤ m - 1) : (quadStep hm i).Nodup := by
  obtain ⟨hn, hmem⟩ := isFlipSequence_squareCentres m i (by omega)
  exact hn.map_on fun a ha b hb h => by
    rw [quadVertex_label hm (inQuad_of_inStep ((hmem a).1 ha)),
      quadVertex_label hm (inQuad_of_inStep ((hmem b).1 hb))] at h
    exact congrArg Subtype.val h

/-- Twice the matrix as a form. -/
def quadEta (m : ℕ) : (QuadPoint m → ℤ) →+ (QuadPoint m → ℤ) →+ ℤ :=
  quiverForm (Matrix.of fun u v => 2 * quadMatrix m u v)

/-- The form of the quadrilateral is skew-symmetric. -/
theorem quadEta_skew (a b : QuadPoint m → ℤ) : quadEta m b a = -quadEta m a b := by
  simp only [quadEta, quiverForm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, Matrix.of_apply, quadMatrix_skew j i]
  ring

/-- The form on two basic points is twice the matrix. -/
theorem quadEta_single (u v : QuadPoint m) :
    quadEta m (Pi.single u 1) (Pi.single v 1) = 2 * quadMatrix m u v := by
  simp [quadEta, quiverForm_apply, Pi.single_apply]

/-- The form along a run is twice the mutated matrix. -/
theorem form_seedAfter {I L : Type*} [DecidableEq I] [AddCommGroup L] {η : L →+ L →+ ℤ}
    (hη : ∀ a b, η b a = -η a b) (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (c : I → L), (∀ a b, η (c a) (c b) = 2 * ε a b) → ∀ a b,
      η (GreenRun.seedAfter (-η) c ks a) (GreenRun.seedAfter (-η) c ks b) =
        2 * ks.foldl (matrixMutation id) ε a b := by
  induction ks with
  | nil => exact fun ε c hc => hc
  | cons k ks ih => exact fun ε c hc => ih _ _ (matrixMutation_green hη hc k)

/-- The matrix before step `i + 1`. -/
def quadStage (i : ℕ) : Matrix (QuadPoint m) (QuadPoint m) ℤ :=
  (quadSteps hm i).foldl (matrixMutation id) (quadMatrix m)

/-- **The row of a centre at its turn** is that of a square. -/
theorem quadStage_apply {i : ℕ} (hi : i + 1 ≤ m - 1) {k : QuadPoint m}
    (hk : InStep (m : ℤ) ((i : ℤ) + 1) k.1) (p : QuadPoint m) :
    quadStage hm i k p = -squareArrows k.1 p.1 := by
  set c : QuadPoint m → (QuadPoint m → ℤ) := fun u => Pi.single u 1 with hc
  set v := quadVertex hm (firstLabel (m := m)) secondLabel with hv
  have hskew : ∀ a b, (-quadEta m) a b = -(-quadEta m) b a := fun a b => by
    simp only [AddMonoidHom.neg_apply, quadEta_skew b a]
  have hq : IsQuadSeed (-quadEta m) (c ∘ v) (m : ℤ) := fun u w hu hw => by
    have hside : ¬OnOneSide (m : ℤ) u w := by simp only [OnOneSide, IsInner] at *; omega
    simp only [Function.comp_apply, AddMonoidHom.neg_apply, hc, hv,
      quadVertex_label hm (inQuad_of_isInner hu), quadVertex_label hm hw]
    refine (congrArg Neg.neg (quadEta_single _ _)).trans ?_
    rw [quadMatrix, Matrix.of_apply, if_neg hside]
    ring
  have hout : ∀ z, (∀ q, InQuad (m : ℤ) q → v q ≠ z) → ∀ u, IsInner (m : ℤ) u →
      (-quadEta m) (c (v u)) (c z) = 0 := fun z hz =>
    absurd (quadVertex_label hm z.2) (hz z.1 z.2)
  obtain ⟨-, hin, -⟩ := seedAfter_flip hskew c v (isFlipPair_label hm).2 hq hout
    (isFlipSequence_squareCentres m) i (by omega)
  have h := form_seedAfter quadEta_skew (quadSteps hm i) (quadMatrix m) c quadEta_single k p
  have hk' := hin k.1 k.2
  have hp' := hin p.1 p.2
  rw [hv, quadVertex_label hm k.2] at hk'
  rw [hv, quadVertex_label hm p.2] at hp'
  have hform := form_stepVector_after hq (by omega : (0 : ℤ) ≤ i) (by omega) hk p.2
  rw [← after_of_inStep (c ∘ v) hk, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply,
    ← hk', ← hp'] at hform
  change -(quadEta m (GreenRun.seedAfter (-quadEta m) c (quadSteps hm i) k))
    (GreenRun.seedAfter (-quadEta m) c (quadSteps hm i) p) = _ at hform
  rw [h] at hform
  rw [quadStage]
  omega

end GarsideBaxter.DonaldsonThomas
