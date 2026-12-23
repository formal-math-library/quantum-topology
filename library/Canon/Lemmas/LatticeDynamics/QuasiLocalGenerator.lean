/-
Interactions made of quasi-local elements.
-/
import Canon.Lemmas.LatticeDynamics.QuasiLocalEvolution

/-!
# Generators given by quasi-local families

A sum of quasi-local elements, boundedly many around each site, is an interaction with pieces on
the balls around the sites whose pair sums have decay weights of every degree.  Hence conjugation
by its propagator and the commutator with it spread local elements polynomially.

* `LatticeDynamics.isSpreading_propagator_of_isQuasiLocal`: conjugation by the propagator.
* `LatticeDynamics.isSpreading_commutator_of_isQuasiLocal`: the commutator.
-/

open MeasureTheory Real Finset

namespace LatticeDynamics

/-- The pair-sum constants of a generator made of quasi-local elements of profile `C`. -/
noncomputable def generatorPairBound (growth : ℝ) (dim Q : ℕ) (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  Q * growth * 2 ^ (dim + 2 + (k + dim)) * inverseSquareSum
    * (C 0 + 2 ^ (dim + 2 + (k + dim) + dim + 2 + 1) * C (dim + 2 + (k + dim) + dim + 2))

/-- The bound of the piece of radius `n` of a quasi-local element of profile `C`, in the degree used
for the pair sums of order `k`. -/
noncomputable def generatorPieceBound (dim : ℕ) (C : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (C 0 + 2 ^ (dim + 2 + (k + dim) + dim + 2 + 1) * C (dim + 2 + (k + dim) + dim + 2))
    / (1 + n : ℝ) ^ (dim + 2 + (k + dim) + dim + 2)

/-- The pair-sum constants are nonnegative. -/
theorem generatorPairBound_nonneg {growth : ℝ} (hg : 0 ≤ growth) {dim Q k : ℕ} {C : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ C k) : 0 ≤ generatorPairBound growth dim Q C k := by
  have := inverseSquareSum_nonneg
  have := hC 0
  have := hC (dim + 2 + (k + dim) + dim + 2)
  unfold generatorPairBound
  positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P) (htop : P Finset.univ = ⊤)
  (G : SiteGeometry V) {ι : Type*} [Fintype ι] {anchor : ι → V} {Q : ℕ} {C : ℕ → ℝ}
  (hQ : ∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) (hC : ∀ k, 0 ≤ C k)

omit [Fintype V] in
include hQ in
/-- At most `Q` pieces have a given centre and radius. -/
theorem card_pieces_le (N : ℕ) (x : V) (n : ℕ) :
    ((univ : Finset (ι × Fin N)).filter fun i => anchor i.1 = x ∧ (i.2 : ℕ) = n).card ≤ Q := by
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun i hi => ?_) fun i hi j hj hij => ?_)
    (hQ x)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hi hj
    exact Prod.ext hij (Fin.ext (hi.2.trans hj.2.symm))

omit [Fintype ι] in
include hP in
/-- The local pieces of a quasi-local element have polynomially decaying norms. -/
theorem norm_localPiece_univ_le {u : V} {a : A} (h : IsQuasiLocal P G u a C) (n j : ℕ) :
    ‖hP.localPiece Finset.univ (G.ball u) a n‖ ≤ (C 0 + 2 ^ (j + 1) * C j) / (1 + n : ℝ) ^ j := by
  have hj := h.nonneg j
  have hb : ∀ m : ℕ, ∀ w ∈ unitary A, w ∈ P (Finset.univ \ G.ball u m) →
      ‖a * w - w * a‖ ≤ C j / (1 + m : ℝ) ^ j := fun m w hw hwm => by
    refine (h.commutator_le j m (fun y hy => ?_) hwm).trans
      (mul_le_of_le_one_right (div_nonneg hj (by positivity)) (norm_le_one_of_mem_unitary hw))
    rw [Finset.mem_sdiff, G.mem_ball] at hy
    exact not_le.1 hy.2
  cases n with
  | zero =>
    simpa using (hP.norm_localPiece_zero_le.trans h.1).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hj))
  | succ n =>
    refine (hP.norm_localPiece_succ_le (φ := fun m => C j / (1 + m : ℝ) ^ j)
      fun m _ _ => hb m).trans ?_
    calc C j / (1 + n : ℝ) ^ j + C j / (1 + (n + 1 : ℕ) : ℝ) ^ j
        ≤ C j / (1 + n : ℝ) ^ j + C j / (1 + n : ℝ) ^ j := by gcongr; simp
      _ = 2 ^ (j + 1) * C j / (2 * (1 + n : ℝ)) ^ j := by
        rw [mul_pow, pow_succ]; field_simp; ring
      _ ≤ 2 ^ (j + 1) * C j / (1 + (n + 1 : ℕ) : ℝ) ^ j := by gcongr; push_cast; linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (h.nonneg 0)

omit [Fintype ι] in
include hP in
/-- The bound of the pieces used for the pair sums of order `k`. -/
theorem norm_localPiece_univ_le_generatorPieceBound {u : V} {a : A} (h : IsQuasiLocal P G u a C)
    (k n : ℕ) :
    ‖hP.localPiece Finset.univ (G.ball u) a n‖ ≤ generatorPieceBound G.dim C k n :=
  norm_localPiece_univ_le hP G h n (G.dim + 2 + (k + G.dim) + G.dim + 2)

omit [Fintype V] in
include hQ hC in
/-- The pair sums of the pieces. -/
theorem pairSum_pieces_le (N k : ℕ) (x y : V) :
    ∑ i ∈ (univ : Finset (ι × Fin N)).filter
        (fun i => x ∈ G.ball (anchor i.1) i.2 ∧ y ∈ G.ball (anchor i.1) i.2),
      generatorPieceBound G.dim C k i.2
      ≤ generatorPairBound G.growth G.dim Q C k
          * decayWeight G 0 (G.dim + 2 + (k + G.dim)) x y := by
  refine pairSum_le_decayWeight G le_rfl (G.dim + 2 + (k + G.dim)) (anchor := fun i => anchor i.1)
    (rad := fun i : ι × Fin N => (i.2 : ℕ))
    (b := fun i : ι × Fin N => generatorPieceBound G.dim C k i.2)
    (M := C 0 + 2 ^ (G.dim + 2 + (k + G.dim) + G.dim + 2 + 1)
      * C (G.dim + 2 + (k + G.dim) + G.dim + 2)) ?_ (fun i => Finset.Subset.rfl) (card_pieces_le hQ N)
    (fun i => le_of_eq (by simp [generatorPieceBound])) x y
  have := hC 0
  have := hC (G.dim + 2 + (k + G.dim) + G.dim + 2)
  positivity

include hP htop in
/-- A family of quasi-local elements is the sum of its pieces on the balls around the sites. -/
theorem exists_sum_pieces_eq : ∃ N, ∀ (a : ι → A),
    ∑ i : ι × Fin N, hP.localPiece Finset.univ (G.ball (anchor i.1)) (a i.1) i.2 = ∑ i, a i ∧
      ∀ i : ι × Fin N,
        hP.localPiece Finset.univ (G.ball (anchor i.1)) (a i.1) i.2 ∈ P (G.ball (anchor i.1) i.2) := by
  choose N hN using fun i => G.exists_subset_ball Finset.univ (anchor i)
  refine ⟨Finset.univ.sup N + 1, fun a => ⟨?_, fun i => hP.mono Finset.inter_subset_right
    (hP.localPiece_mem (G.ball_mono _) (by rw [htop]; trivial) _)⟩⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun n => hP.localPiece Finset.univ (G.ball (anchor i)) (a i) n)]
  exact hP.sum_localPiece_eq_self ((hN i).trans (G.ball_mono _ (Finset.le_sup (Finset.mem_univ i))))

include hP htop hQ hC in
/-- **Propagators of generators made of quasi-local elements spread local elements
polynomially.** -/
theorem isSpreading_propagator_of_isQuasiLocal {D : ι → ℝ → A}
    (hsa : ∀ i r, IsSelfAdjoint (D i r)) (hcont : ∀ i, Continuous (D i))
    (hD : ∀ i r, IsQuasiLocal P G (anchor i) (D i r) C) {U : ℝ → A} {s t T : ℝ} (hU1 : U s = 1)
    (hUu : ∀ r, U r ∈ unitary A)
    (hU : ∀ r, HasDerivAt U (generatorField (fun q => ∑ i, D i q) r (U r)) r)
    (ht : |t - s| ≤ T) (u : V) :
    IsSpreading P G u (fun a => star (U t) * a * U t)
      (evolutionSpread G.growth G.dim (generatorPairBound G.growth G.dim Q C) T) fun k => k := by
  obtain ⟨N, hN⟩ := exists_sum_pieces_eq hP htop G (anchor := anchor)
  have hpl : ∀ (i : ι × Fin N), Continuous fun r =>
      hP.localPiece Finset.univ (G.ball (anchor i.1)) (D i.1 r) i.2 := fun i => by
    cases h : (i.2 : ℕ) with
    | zero => exact (hP.expect _).continuous.comp (hcont i.1)
    | succ n =>
      exact ((hP.expect _).continuous.comp (hcont i.1)).sub ((hP.expect _).continuous.comp (hcont i.1))
  have hb : ∀ k (i : ι × Fin N) r,
      ‖hP.localPiece Finset.univ (G.ball (anchor i.1)) (D i.1 r) i.2‖
        ≤ generatorPieceBound G.dim C k i.2 :=
    fun k i r => norm_localPiece_univ_le_generatorPieceBound hP G (hD i.1 r) k i.2
  refine isSpreading_propagator hP G ?_
    (Φ := fun (i : ι × Fin N) r => hP.localPiece Finset.univ (G.ball (anchor i.1)) (D i.1 r) i.2)
    (S := fun i => G.ball (anchor i.1) i.2)
    (b := fun k i => generatorPieceBound G.dim C k i.2)
    ?_ ?_ hpl ?_ ?_ hU1 hUu ?_ ht u
  · exact fun k => generatorPairBound_nonneg G.growth_nonneg hC
  · exact fun i r => (hN fun j => D j r).2 i
  · exact fun i r => hP.isSelfAdjoint_localPiece (hsa i.1 r) _
  · exact hb
  · exact fun k x y => pairSum_pieces_le G hQ hC N k x y
  · intro r
    convert hU r using 2
    funext q
    exact (hN fun j => D j q).1

include hP htop hQ hC in
/-- **Commutators with sums of quasi-local elements spread local elements polynomially.** -/
theorem isSpreading_commutator_of_isQuasiLocal {a : ι → A}
    (ha : ∀ i, IsQuasiLocal P G (anchor i) (a i) C) (u : V) :
    IsSpreading P G u (fun x => (∑ i, a i) * x - x * ∑ i, a i)
      (commutatorSpread G.growth G.dim (generatorPairBound G.growth G.dim Q C))
      fun k => k + G.dim := by
  obtain ⟨N, hN⟩ := exists_sum_pieces_eq hP htop G (anchor := anchor)
  rw [← (hN a).1]
  refine isSpreading_commutator hP G ?_
    (h := fun i : ι × Fin N => hP.localPiece Finset.univ (G.ball (anchor i.1)) (a i.1) i.2)
    (S := fun i => G.ball (anchor i.1) i.2)
    (b := fun k i => generatorPieceBound G.dim C k i.2)
    ?_ ?_ ?_ u
  · exact fun k => generatorPairBound_nonneg G.growth_nonneg hC
  · exact fun i => (hN a).2 i
  · exact fun k i => norm_localPiece_univ_le_generatorPieceBound hP G (ha i.1) k i.2
  · exact fun k x y => pairSum_pieces_le G hQ hC N k x y

end LatticeDynamics
