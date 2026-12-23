import Canon.Lemmas.FurtherTheory.HalfIntervalPlace
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.Cell
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# Closed manifolds have products with a half-interval

A closed manifold of dimension `k`, a `k`-morphism of framed bordisms, has a product with a
half-interval in the direction `k`, and any two products are joined by a path.

## Main results

* `FurtherNotions.HalfInterval.existsUnique_isTimesHalfInterval`: the products of a closed manifold with
  a half-interval, with a given number of its vector in the frame, exist and lie in one component.
-/

open CategoryTheory Bundle Opposite Simplicial

namespace FurtherNotions.HalfInterval

open HigherCat HigherBord HigherFusion CobordismProgram FurtherTheory.FreeBoundary

noncomputable section

variable {n : ℕ}

/-- Over given intervals there are those of a product with a half-interval. -/
theorem exists_isHalfBox {K : Fin n → ℕ} {K' : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    (I : ∀ i, IntSimplex (K i) 0) (hl : ∀ i, K' (k.succAbove i) = K i) (hk : K' k = 1) :
    ∃ J : ∀ i, IntSimplex (K' i) 0, IsHalfBox k I J (1 / 2) := by
  let e : ∀ i, Fin (K' (k.succAbove i) + 1) →o Fin (K i + 1) := fun i =>
    ⟨Fin.cast (by rw [hl]), fun _ _ h => h⟩
  let e₀ : Fin (K' k + 1) →o Fin (1 + 1) := ⟨Fin.cast (by rw [hk]), fun _ _ h => h⟩
  refine ⟨k.insertNth (α := fun i => IntSimplex (K' i) 0)
    ((IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).reindex e₀) fun i => (I i).reindex (e i), hl, hk, fun i j j' hj => ?_, ?_, ?_⟩
  · obtain rfl : e i j = j' := Fin.ext hj
    rw [Fin.insertNth_apply_succAbove]
    exact ⟨rfl, rfl⟩
  · rw [Fin.insertNth_apply_same]
    show ![1 / 4, 1] (e₀ 0) < (1 / 2 : ℝ)
    rw [show e₀ 0 = 0 from rfl]
    norm_num
  · rw [Fin.insertNth_apply_same]
    show (1 / 2 : ℝ) < ![0, 3 / 4] (e₀ (Fin.last _))
    rw [show e₀ (Fin.last _) = 1 from Fin.ext hk]
    norm_num

variable {K : Fin n → SimplexCategory} {K' : Fin (n + 1) → SimplexCategory} {k : Fin (n + 1)}
  {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌} {r : ℕ}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    r n n (fun i => (K i).len) 0}

/-- A closed manifold of dimension `k` lies over no interval of a direction before `k`. -/
theorem isClosedBefore (h : IsClosedCell k q) (hI : σ.I = q.1.1) (hG : σ.graphInf = q.1.2 0) :
    IsClosedBefore k σ.toPBordSimplex where
  len i hi := (h.2.1 i).trans (if_neg (not_lt.2 (Fin.le_def.1 hi)))
  lt x hx i hi j ha := by
    have hs : x.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    obtain ⟨hb, ha'⟩ := h.2.2.2 _ (hG.le ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩) i hi
    rw [hI, hs] at ha ⊢
    have hK : (K i).len = 1 := (h.2.1 i).trans (if_pos hi)
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rwa [show j = 0 from Fin.ext hj]
    · refine absurd ha' (not_lt.2 (Eq.trans_le (congrArg (fun m => (q.1.1 i).a m _) ?_) ha))
      exact Fin.ext (le_antisymm (hK.trans_le hj) (Nat.le_of_lt_succ j.isLt))

variable {J J' : ∀ i, IntSimplex (K' i).len 0} {c c' : ℝ}

/-- The manifold of a product over given intervals and heights. -/
theorem mem_cell (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin 1 → ℝ) (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0) :
    z ∈ (cell hσ h h' w).1.1.2 0 ↔ 0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily (BdryChart.moving J J' w) ∧
      z.1.1.1 0 = z.1.1.2.1 k - height w c c' z.1.1.2.2 ∧ z.1.2.1 0 = z.1.2.2 k ∧
        GraphInf.lastCoord z = z.1.2.2 k ∧ dropHalfInterval k z ∈ σ.graphInf := by
  have hd : GraphInf.map (fun _ => (0 : Fin (0 + 1))) (dropGraph k z) = dropHalfInterval k z :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
  rw [← hd]
  exact (and_congr (mem_graph hσ h h' w z) Iff.rfl).trans and_comm

/-- At the time `0` the height is the first one. -/
theorem height_zero {l : ℕ} (c c' : ℝ) (s : ExtSimplex l) : height (fun _ => 0) c c' s = c := by
  simp [height, ExtSimplex.stepTime_zero]

/-- At the time `1` the height is the second one. -/
theorem height_one {l : ℕ} (c c' : ℝ) (s : ExtSimplex l) : height (fun _ => 1) c c' s = c' := by
  simp [height, ExtSimplex.stepTime_one]

/-- Any two products of a closed manifold with a half-interval are joined by a path. -/
theorem π₀_mk_eq (h : IsClosedCell k q)
    {p p' : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (hp : IsTimesHalfInterval k (Fin.last n) q p.1.1.1 (p.1.1.2 0))
    (hp' : IsTimesHalfInterval k (Fin.last n) q p'.1.1.1 (p'.1.1.2 0)) :
    SSet.π₀.mk p = SSet.π₀.mk p' := by
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hσ := isClosedBefore h hI hG
  obtain ⟨hl, hk, hends, c, hc, hc', hiff⟩ := toColoured_iff.1 hp
  obtain ⟨-, -, hends', c₁, hc₁, hc₁', hiff'⟩ := toColoured_iff.1 hp'
  have H : IsHalfBox k σ.I p.1.1.1 c := ⟨hl, hk, by rwa [hI], hc, hc'⟩
  have H' : IsHalfBox k σ.I p'.1.1.1 c₁ := ⟨hl, hk, by rwa [hI], hc₁, hc₁'⟩
  have h₀ : cell hσ H H' (fun _ : Fin 1 => 0) = p := by
    refine Subtype.ext (Subtype.ext (Prod.ext (BdryChart.moving_zero _ _)
      (funext fun β => Set.ext fun z => ?_)))
    obtain rfl : β = 0 := Subsingleton.elim _ _
    refine (mem_cell hσ H H' _ z).trans (Iff.trans ?_ (hiff z).symm)
    rw [height_zero, BdryChart.moving_zero, hG]
  have h₁ : cell hσ H H' (fun _ : Fin 1 => 1) = p' := by
    refine Subtype.ext (Subtype.ext (Prod.ext (BdryChart.moving_one _ _)
      (funext fun β => Set.ext fun z => ?_)))
    obtain rfl : β = 0 := Subsingleton.elim _ _
    refine (mem_cell hσ H H' _ z).trans (Iff.trans ?_ (hiff' z).symm)
    rw [height_one, BdryChart.moving_one, hG]
  refine SSet.π₀.sound (SSet.Edge.mk
    (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) (cell hσ H H' ![(0 : ℝ), 1]) ?_ ?_)
  · exact (cell_spatial hσ H H' _ _).trans ((congrArg (cell hσ H H')
      (funext fun j => by fin_cases j; rfl)).trans h₀)
  · exact (cell_spatial hσ H H' _ _).trans ((congrArg (cell hσ H H')
      (funext fun j => by fin_cases j; rfl)).trans h₁)

/-- A closed manifold of dimension `k` has a product with a half-interval in the direction `k`. -/
theorem exists_isTimesHalfInterval (h : IsClosedCell k q)
    (hl : ∀ i, (K' (k.succAbove i)).len = (K i).len) (hk : (K' k).len = 1) :
    ∃ p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌,
      IsTimesHalfInterval k (Fin.last n) q p.1.1.1 (p.1.1.2 0) := by
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  obtain ⟨J, hJ⟩ := exists_isHalfBox (K' := fun i => (K' i).len) σ.I hl hk
  obtain ⟨p, hpI, hp⟩ : ∃ p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op K')) _⦋0⦌,
      p.1.1.1 = J ∧ p = cell (isClosedBefore h hI hG) hJ hJ fun _ => 0 :=
    ⟨_, BdryChart.moving_zero J J, rfl⟩
  refine ⟨p, toColoured_iff.2 ⟨hl, hk, ?_, 1 / 2, ?_, ?_, fun z => ?_⟩⟩
  · rw [hpI, ← hI]
    exact hJ.ends
  · rw [hpI]
    exact hJ.b_lt
  · rw [hpI]
    exact hJ.lt_a
  · rw [hpI, hp]
    refine (mem_cell _ hJ hJ _ z).trans ?_
    rw [height_zero, BdryChart.moving_zero, hG]

/-- The products of a closed manifold of dimension `k` with a half-interval in the direction `k`,
for every number of the vector of the half-interval in the frame, exist and lie in one component. -/
theorem existsUnique_isTimesHalfInterval (h : IsClosedCell k q)
    (hl : ∀ i, (K' (k.succAbove i)).len = (K i).len) (hk : (K' k).len = 1) (i : Fin (n + 1)) :
    ∃! x : SSet.π₀ ((coloured (n + 1) (n + 1)).obj (op K')),
      ∃ p, IsTimesHalfInterval k i q p.1.1 (p.1.2 0) ∧ SSet.π₀.mk p = x := by
  let φ : ((freeBoundaryBord n).obj (1 : ℕ)).obj (op K') ⟶ (coloured (n + 1) (n + 1)).obj (op K') :=
    { app := fun L => TypeCat.ofHom fun p => freeBoundaryBord.toColoured p
      naturality := fun _ _ _ => rfl }
  obtain ⟨p, hp⟩ := exists_isTimesHalfInterval h hl hk
  refine ⟨_, ⟨_, (isTimesHalfInterval_changeFrame_iff i _).2 hp, rfl⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  obtain ⟨s, hs, rfl⟩ := exists_changeFrame_eq hp'
  obtain ⟨r, rfl⟩ := exists_toColoured_eq hs
  exact congrArg (SSet.mapπ₀ (φ ≫ changeFrame (putLastEquiv i) (op K'))) (π₀_mk_eq h hs hp)

end

end FurtherNotions.HalfInterval
