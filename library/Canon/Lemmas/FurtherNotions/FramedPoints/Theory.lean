import Canon.Bordism.Higher.SignedPoint
import Canon.Lemmas.Bordism.Higher.LinearAction
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.FurtherNotions.FramedPoints.Count
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The theory that counts framed points in dimension three

The signed number of points of a framed bordism of dimension three is a symmetric monoidal functor
to the group of integers.  It takes the `+` point to `1` and the `-` point to `-1`.

## Main definitions and results

* `HigherBord.StableStrTuple.pointCount`: the signed number of points of an entry of a tuple.
* `HigherBord.pointCountGamma`: the symmetric monoidal functor.
* `HigherBord.pointCountGamma_signedPoint`: its values at the two points.
-/

open CategoryTheory Simplicial Opposite Bundle Matrix Set HigherCat

noncomputable section

namespace HigherBord

/-- Moving a graph along a map of extended simplices moves its points. -/
theorem GraphInf.ncard_detPoints_preimage {l l' : ℕ} (f : Fin (l + 1) → Fin (l' + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l'))
    (t : Fin 3 → ℝ) (s : ExtSimplex l) (b : Bool) :
    (GraphInf.detPoints (GraphInf.map f ⁻¹' G) t s b).ncard =
      (GraphInf.detPoints G t (ExtSimplex.map f s) b).ncard := by
  have hmap : ∀ (y : TotalInf 3 l) (z : GraphInf (EuclideanSpace ℝ (Fin 3))
      (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 l'), z.1.1 = TotalInf.map f y →
        GraphInf.map f ((y, z.1.2), z.2) = z := fun y z hz => Prod.ext (Prod.ext hz.symm rfl) rfl
  refine ncard_congr (fun y _ => TotalInf.map f y) ?_ ?_ ?_
  · rintro _ ⟨ht, hs, ⟨z, hz, rfl⟩, a, ha, hsign⟩
    refine ⟨ht, congrArg (ExtSimplex.map f) hs, ⟨GraphInf.map f z, hz, rfl⟩, a,
      fun w hw hwz i => ha ((z.1.1, w.1.2), w.2) ?_ rfl i, hsign⟩
    show GraphInf.map f ((z.1.1, w.1.2), w.2) ∈ G
    rwa [hmap _ w hwz]
  · rintro y y' ⟨-, hs, -⟩ ⟨-, hs', -⟩ h
    exact Prod.ext (congrArg Prod.fst h :)
      (Prod.ext (congrArg (fun v : TotalInf 3 l' => v.2.1) h :) (hs.trans hs'.symm))
  · rintro _ ⟨ht, hs, ⟨z, hz, rfl⟩, a, ha, hsign⟩
    let y : TotalInf 3 l := (z.1.1.1, z.1.1.2.1, s)
    have hy : TotalInf.map f y = z.1.1 := Prod.ext rfl (Prod.ext rfl hs.symm)
    refine ⟨y, ⟨ht, rfl, ⟨((y, z.1.2), z.2), ?_, rfl⟩, a, fun w hw hwy i =>
      ha (GraphInf.map f w) hw (by rw [← hy, ← hwy]; rfl) i, hsign⟩, hy⟩
    show GraphInf.map f ((y, z.1.2), z.2) ∈ G
    rwa [hmap _ z hy.symm]

namespace StableStrTuple

variable {m m' l l' : ℕ} {k k' : Fin 3 → ℕ}

/-- The middle of the first intervals. -/
def middle (I : ∀ i : Fin 3, IntSimplex (k i) l) (s : ExtSimplex l) : Fin 3 → ℝ :=
  fun i => ((I i).a 0 s + (I i).b 0 s) / 2

/-- The middle of the first intervals lies inside them. -/
theorem middle_mem (I : ∀ i : Fin 3, IntSimplex (k i) l) (s : ExtSimplex l) (i : Fin 3) :
    middle I s i ∈ Ioo ((I i).a 0 s) ((I i).b 0 s) := by
  have h := (I i).lt 0 s
  constructor <;> unfold middle <;> linarith

/-- The signed number of points of an entry of a tuple of framed bordisms of dimension three: the
points at the middle of the first intervals at which the frame has the orientation of the box, minus
the others. -/
def pointCount (p : StableStrTuple (EuclideanSpace ℝ (Fin 3))
    (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k 0) (β : Fin m) : ℤ :=
  (GraphInf.detPoints (p.1.2 β) (middle p.1.1 (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
      true).ncard -
    (GraphInf.detPoints (p.1.2 β) (middle p.1.1 (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
      false).ncard

/-- Selecting intervals does not change the number. -/
theorem pointCount_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      3 3 m k 0) (β : Fin m) : (p.reindex g).pointCount β = p.pointCount β := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hmid := middle_mem (p.reindex g).1.1 (ExtSimplex.vertex 0)
  have hbox : (middle (p.reindex g).1.1 (ExtSimplex.vertex 0), ExtSimplex.vertex 0) ∈
      boxFamily (p.reindex g).1.1 := fun i =>
    ⟨(hmid i).1, (hmid i).2.trans_le (((p.reindex g).1.1 i).b_mono 0 _ (Fin.zero_le _) _)⟩
  have h := fun b => congrArg ncard (GraphInf.detPoints_inter (p.1.2 β) hbox b)
  refine (congrArg₂ (fun a b : ℕ => (a - b : ℤ)) (h true) (h false)).trans ?_
  rw [pointCount, ← hG]
  simp only [StrSimplex.ncard_detPoints]
  refine σ.detCount_eq (j := fun i => g i 0) (j' := 0) (fun i => ?_) fun i => ?_
  · rw [hI]
    exact hmid i
  · rw [hI]
    exact middle_mem p.1.1 _ i

/-- The vertices of a family have the same number. -/
theorem pointCount_spatial_eq (f f' : Fin 1 → Fin (l + 1))
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
      3 3 m k l) (β : Fin m) : (p.spatial f).pointCount β = (p.spatial f').pointCount β := by
  -- one interval in the first direction is enough
  let k' : Fin 3 → ℕ := Fin.cons 0 fun i => k i.succ
  let g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1) :=
    Fin.cases (OrderHom.const _ 0) fun i => OrderHom.id
  rw [← pointCount_reindex g, ← pointCount_reindex g, ← spatial_reindex, ← spatial_reindex]
  obtain ⟨r, hr⟩ := (p.reindex g).2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hbox : ∀ (s : ExtSimplex l) (i : Fin 3), middle (p.reindex g).1.1 s i ∈
      Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s) := fun s i => by
    rw [hI]
    have h := middle_mem (p.reindex g).1.1 s i
    exact ⟨h.1, h.2.trans_le (((p.reindex g).1.1 i).b_mono 0 _ (Fin.zero_le _) _)⟩
  have key : ∀ (f : Fin 1 → Fin (l + 1)) b,
      (GraphInf.detPoints (((p.reindex g).spatial f).1.2 β)
        (middle ((p.reindex g).spatial f).1.1 (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
          b).ncard =
      (σ.detFibre (middle (p.reindex g).1.1 (ExtSimplex.map f (ExtSimplex.vertex 0)))
        (ExtSimplex.map f (ExtSimplex.vertex 0)) b).ncard := fun f b => by
    rw [← σ.ncard_detPoints, hG]
    exact GraphInf.ncard_detPoints_preimage f _ _ _ b
  simp only [pointCount, key]
  rw [σ.ncard_detFibre_eq rfl (hbox _) (hbox _) true,
    σ.ncard_detFibre_eq rfl (hbox _) (hbox _) false]

/-- The points of a sign of an entry are finitely many. -/
theorem finite_detPoints (p : StableStrTuple (EuclideanSpace ℝ (Fin 3))
    (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k 0) (β : Fin m) (b : Bool) :
    (GraphInf.detPoints (p.1.2 β) (middle p.1.1 (ExtSimplex.vertex 0)) (ExtSimplex.vertex 0)
      b).Finite := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  have hmid := middle_mem p.1.1 (ExtSimplex.vertex 0)
  rw [← hI] at hmid ⊢
  rw [← hG, σ.detPoints_graphInf]
  exact (σ.finite_detFibre (fun i => ⟨(hmid i).1, (hmid i).2.trans_le
    ((σ.I i).b_mono 0 _ (Fin.zero_le _) _)⟩) (hmid 0) (hmid 1) b).image _

/-- The number of a union over a fibre of a pointed map is the sum over the fibre. -/
theorem pointCount_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StableStrTuple
    (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k 0) :
    (p.gamma f).pointCount = gammaPush f p.pointCount := by
  classical
  funext j
  let t := middle p.1.1 (ExtSimplex.vertex 0)
  have key : ∀ b, (GraphInf.detPoints ((p.gamma f).1.2 j) t (ExtSimplex.vertex 0) b).ncard =
      ∑ β : Fin m, if f β.succ = j.succ then
        (GraphInf.detPoints (p.1.2 β) t (ExtSimplex.vertex 0) b).ncard else 0 := by
    intro b
    let S : Fin m → Set (TotalInf 3 0) := fun β => if f β.succ = j.succ then
      GraphInf.detPoints (p.1.2 β) t (ExtSimplex.vertex 0) b else ∅
    have hS : GraphInf.detPoints ((p.gamma f).1.2 j) t (ExtSimplex.vertex 0) b = ⋃ β, S β := by
      ext y
      simp only [S, mem_iUnion]
      constructor
      · rintro ⟨ht, hs, ⟨z, hz, hzy⟩, a, ha, hsign⟩
        obtain ⟨β, hβ, hzβ⟩ : ∃ β : Fin m, f β.succ = j.succ ∧ z ∈ p.1.2 β := by
          simpa [StableStrTuple.gamma] using hz
        refine ⟨β, ?_⟩
        rw [if_pos hβ]
        exact ⟨ht, hs, ⟨z, hzβ, hzy⟩, a, fun w hw => ha w
          (by simpa [StableStrTuple.gamma] using ⟨β, hβ, hw⟩), hsign⟩
      · rintro ⟨β, hy⟩
        by_cases hβ : f β.succ = j.succ
        · rw [if_pos hβ] at hy
          obtain ⟨ht, hs, ⟨z, hz, hzy⟩, a, ha, hsign⟩ := hy
          refine ⟨ht, hs, ⟨z, by simpa [StableStrTuple.gamma] using ⟨β, hβ, hz⟩, hzy⟩, a,
            fun w hw hwy => ha w ?_ hwy, hsign⟩
          obtain ⟨β', -, hw'⟩ : ∃ β' : Fin m, f β'.succ = j.succ ∧ w ∈ p.1.2 β' := by
            simpa [StableStrTuple.gamma] using hw
          by_contra hne
          refine disjoint_left.1 (p.2.2 fun h : β' = β => hne (h ▸ hw')) ⟨w, hw', rfl⟩ ⟨z, hz, ?_⟩
          exact hzy.trans hwy.symm
        · rw [if_neg hβ] at hy
          exact absurd hy (notMem_empty y)
    have hfin : ∀ β, (S β).Finite := fun β => by
      simp only [S]
      split_ifs
      · exact finite_detPoints p β b
      · exact finite_empty
    have hdisj : Pairwise (Function.onFun Disjoint S) := fun β β' hne => by
      simp only [Function.onFun, S]
      split_ifs
      · refine (p.2.2 hne).mono ?_ ?_ <;>
        · rintro y ⟨-, -, ⟨z, hz, hzy⟩, -⟩
          exact ⟨z, hz, hzy⟩
      all_goals simp
    rw [hS, ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun β _ => by by_cases hβ : f β.succ = j.succ <;> simp [S, hβ]
  show ((GraphInf.detPoints ((p.gamma f).1.2 j) t _ true).ncard : ℤ) -
      (GraphInf.detPoints ((p.gamma f).1.2 j) t _ false).ncard =
    ∑ β : Fin m, if f β.succ = j.succ then
      ((GraphInf.detPoints (p.1.2 β) t _ true).ncard : ℤ) -
        (GraphInf.detPoints (p.1.2 β) t _ false).ncard else 0
  rw [key, key, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => by split_ifs <;> simp

end StableStrTuple

/-- **The signed count of framed points in dimension three**, as a symmetric monoidal functor from
the framed bordisms to the group of integers. -/
def pointCountGamma : PBordFrGamma 3 3 ⟶ (gammaConst 3).obj (AddCommMonCat.of ℤ) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableStrTuple (EuclideanSpace ℝ (Fin 3))
              (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m (fun i => (K.unop i).len)
              L.unop.len => (p.spatial fun _ => 0).pointCount
          naturality := fun L L' f => by
            ext p
            funext β
            exact (congrArg (fun q => StableStrTuple.pointCount q β)
              (StableStrTuple.spatial_comp _ _ p).symm).trans
              (StableStrTuple.pointCount_spatial_eq _ _ p β) }
      naturality := fun K K' g => by
        ext L p
        funext β
        exact (congrArg (fun q => StableStrTuple.pointCount q β)
          (StableStrTuple.spatial_reindex _ (fun i => (g.unop i).toOrderHom) p)).trans
          (StableStrTuple.pointCount_reindex (fun i => (g.unop i).toOrderHom) _ β) }
  naturality m m' f := by
    ext K L p
    exact (congrArg StableStrTuple.pointCount
      (StableStrTuple.gamma_spatial f.hom.toFun _ p).symm).trans
      (StableStrTuple.pointCount_gamma f.hom.toFun _)

/-- The point with the framing changed by an invertible matrix counts as the sign of the
determinant. -/
theorem pointCount_reframe_point (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    StableStrTuple.pointCount (k := fun _ => 0) (StableStrTuple.reframe
      (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point 3)) 0 =
        if 0 < (g : Matrix (Fin 3) (Fin 3) ℝ).det then 1 else -1 := by
  let p : StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
    3 3 1 (fun _ => 0) 0 :=
      StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g) (PBordFrGamma.point 3)
  let t := StableStrTuple.middle p.1.1 (ExtSimplex.vertex 0)
  let y : TotalInf 3 0 := (0, t, ExtSimplex.vertex 0)
  have hg : IsUnit (g : Matrix (Fin 3) (Fin 3) ℝ).det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  have ht : ∀ i, 0 < t i ∧ t i < 1 := fun i => by
    have h := StableStrTuple.middle_mem p.1.1 (ExtSimplex.vertex 0) i
    exact ⟨(show (p.1.1 i).a 0 _ = 0 from rfl) ▸ h.1, (show (p.1.1 i).b 0 _ = 1 from rfl) ▸ h.2⟩
  have hmem := PBordFrGamma.mem_reframe_point_graph 3 g
  -- the box coordinates, read in the frame, form the inverse matrix
  have ha : ∀ a : Fin 3 → Fin 3 → ℝ, (∀ z ∈ p.1.2 0, z.1.1 = y → ∀ i,
      a i ⬝ᵥ (z.2.2 : EuclideanSpace ℝ (Fin 3)).ofLp = z.1.2.2 i) ↔
        Matrix.of a * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    intro a
    have hrow : ∀ (w : Fin 3 → ℝ) i, a i ⬝ᵥ (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w =
        ((Matrix.of a * (g : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w) i := fun w i => by
      rw [← Matrix.mulVec_mulVec]
      rfl
    constructor
    · intro h
      refine Matrix.ext_of_mulVec_single fun j => funext fun i => ?_
      rw [← hrow, Matrix.one_mulVec]
      exact h ((y, (0, Pi.single j 1)), ⟨PUnit.unit, WithLp.toLp 2 _⟩)
        ((hmem _).2 ⟨rfl, ht, rfl, rfl⟩) rfl i
    · intro h z hz _ i
      rw [((hmem z).1 hz).2.2.2]
      refine (hrow _ i).trans ?_
      rw [h, Matrix.one_mulVec]
  have hfib : ∀ b, GraphInf.detPoints (p.1.2 0) t (ExtSimplex.vertex 0) b =
      {u | u = y ∧ HasSign b (g : Matrix (Fin 3) (Fin 3) ℝ).det} := by
    intro b
    have hsign : ∀ a : Fin 3 → Fin 3 → ℝ, Matrix.of a * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 →
        (HasSign b (a 0 ⬝ᵥ a 1 ⨯₃ a 2) ↔ HasSign b (g : Matrix (Fin 3) (Fin 3) ℝ).det) := by
      intro a h
      have h1 : a 0 ⬝ᵥ a 1 ⨯₃ a 2 * (g : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
        rw [triple_product_eq_det, ← Matrix.det_one (n := Fin 3) (R := ℝ), ← h, Matrix.det_mul]
        congr 2
        ext i j
        fin_cases i <;> rfl
      rw [eq_inv_of_mul_eq_one_left h1]
      cases b
      · exact inv_neg''
      · exact inv_pos
    ext u
    constructor
    · rintro ⟨hu, -, ⟨z, hz, rfl⟩, a, h, hs⟩
      have hzy : z.1.1 = y := Prod.ext ((hmem z).1 hz).1 (Prod.ext hu (Subsingleton.elim _ _))
      exact ⟨hzy, (hsign a ((ha a).1 (hzy ▸ h))).1 hs⟩
    · rintro ⟨rfl, hs⟩
      have hinv : Matrix.of (fun i => (g : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ i) *
          (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Matrix.nonsing_inv_mul _ hg
      exact ⟨rfl, rfl, ⟨((y, (0, 0)), ⟨PUnit.unit, WithLp.toLp 2 (g.1 *ᵥ 0)⟩),
        (hmem _).2 ⟨rfl, ht, rfl, rfl⟩, rfl⟩, _, (ha _).2 hinv, (hsign _ hinv).2 hs⟩
  show ((GraphInf.detPoints (p.1.2 0) t _ true).ncard : ℤ) -
    (GraphInf.detPoints (p.1.2 0) t _ false).ncard = _
  rw [hfib, hfib]
  obtain h | h := lt_or_gt_of_ne hg.ne_zero
  · simp [HasSign, h, h.not_gt]
  · simp [HasSign, h, h.not_gt]

/-- The theory takes the point of the sign `ε` to the integer `ε`. -/
theorem pointCountGamma_signedPoint (ε : ℤˣ) :
    ((pointCountGamma.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (PBordFrGamma.signedPoint 3 ε) =
      gammaConst.ofElement 3 (op (zeroIndex 3)) (ε : ℤ) := by
  funext j
  obtain rfl := Subsingleton.elim j 0
  refine (congrArg (fun q => StableStrTuple.pointCount (k := fun _ => 0) q 0)
    (StableStrTuple.spatial_id (k := fun _ => 0) (PBordFrGamma.signedPoint 3 ε))).trans
      ((pointCount_reframe_point (firstSignMatrix 3 ε)).trans ?_)
  have hdet : (firstSignMatrix 3 ε : Matrix (Fin 3) (Fin 3) ℝ).det = ((ε : ℤ) : ℝ) :=
    Matrix.det_diagonal.trans (by simp)
  rw [hdet]
  show _ = (ε : ℤ)
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp

end HigherBord
