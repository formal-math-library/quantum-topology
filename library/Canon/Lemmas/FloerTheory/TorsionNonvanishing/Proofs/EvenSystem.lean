/-
Systems of attaching circles whose periodic domains have even boundaries.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenPairs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FrameExists
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Slides

/-!
# Even systems

If the matrix of intersection numbers of two systems is not zero, some circle of the second is not
the boundary of a periodic domain.  Slides of others over it make the sum of the coefficients even
for each periodic domain.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_nullBasis`: a basis of the null combinations of a slid
  system.
* `FloerTheory.TorsionNonvanishing.exists_evenSystem`: the system, with a basis of the null
  combinations.
* `FloerTheory.TorsionNonvanishing.exists_periodicBasis_of_null`: the basis of periodic domains.
-/

open Set Function Matrix HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {a b : Fin g → Circle → S} {z : S}

/-- Some map to the circle has given degrees along the circles of an attaching family. -/
theorem exists_degree_eq (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (v : Fin g → ℤ) :
    ∃ w : C(S, Circle), ∀ i,
      Circle.degree (w.comp ⟨a i, (ha.1 i).isEmbedding.continuous⟩) = v i := by
  have := hS.connectedSpace
  have := hS.compactSpace
  obtain ⟨η, hη, hd⟩ := exists_dual_system hS ha
  obtain ⟨u, hu, -⟩ := hd.exists_dual_classes ha hη
  obtain ⟨w, hw⟩ := Bruschlinsky.cls_surjective (∑ j, v j • u j)
  refine ⟨w, fun i => ?_⟩
  rw [← Bruschlinsky.degree_cls, hw]
  simp [hu]

variable [CompactSpace S]

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- The null combinations are a group. -/
theorem IsNullCombination.sub_sum {ha : ∀ i, Continuous (a i)} {hb : ∀ i, Continuous (b i)}
    {n m : Fin g → ℤ} (h : IsNullCombination ha hb n m) {k : ℕ} {x y : Fin k → Fin g → ℤ}
    (hxy : ∀ q, IsNullCombination ha hb (x q) (y q)) (c : Fin k → ℤ) :
    IsNullCombination ha hb (n - ∑ q, c q • x q) (m - ∑ q, c q • y q) := fun u => by
  have h₁ := h u
  have h₂ := IsNullCombination.sum_smul hxy c u
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  linarith

omit [CompactSpace S] in
/-- A null combination without circles of the second system is zero. -/
theorem IsNullCombination.eq_zero (hS : _root_.Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) {ha' : ∀ i, Continuous (a i)} {hb : ∀ i, Continuous (b i)}
    {n : Fin g → ℤ} (h : IsNullCombination ha' hb n 0) : n = 0 := funext fun i => by
  obtain ⟨w, hw⟩ := exists_degree_eq hS ha (Pi.single i 1)
  have := h w
  simp only [hw, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
  simpa [Pi.single_apply] using this

/-- The coefficients of the second system in a null combination are in the kernel of the matrix of
intersection numbers. -/
theorem IsNullCombination.mulVec_eq_zero [ConnectedSpace S] (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {n m : Fin g → ℤ}
    (h : IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous n m) :
    intersectionMatrix a b *ᵥ m = 0 := funext fun i => by
  obtain ⟨u, hu⟩ := exists_isDualMap (ha.1 i)
  have := h u
  simp only [degree_eq_zero_of_isAttachingFamily ha hu, mul_zero, Finset.sum_const_zero, zero_add,
    degree_eq_algebraicIntersection (ha.1 i) (hb.1 _) (hab i _) hu] at this
  rw [Pi.zero_apply, ← this, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [intersectionMatrix_apply, mul_comm]

/-- **The null combinations of a slid system.**  Slides change the matrix of intersection numbers by
a matrix `U` and signs.  If vectors `v` of the kernel of the changed matrix are the unit vectors at
some circles and determine the kernel by these, they give a basis of the null combinations.  The
degrees of a map along the first system are those of the coordinates `v`. -/
theorem exists_nullBasis (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {b' : Fin g → Circle → S}
    (hb' : IsAttachingFamily b' z) (hab' : IsTransversePair a b') {U : Matrix (Fin g) (Fin g) ℤ}
    {s : Fin g → ℤ} (hs : ∀ j, s j * s j = 1) (hd : ∀ j (w : C(S, Circle)),
      Circle.degree (w.comp ⟨b' j, (hb'.1 j).isEmbedding.continuous⟩) =
        s j * ∑ l, U j l * Circle.degree (w.comp ⟨b l, (hb.1 l).isEmbedding.continuous⟩))
    {k : ℕ} {idx : Fin k → Fin g} {v : Fin k → Fin g → ℤ}
    (hv : ∀ q, (intersectionMatrix a b * Uᵀ) *ᵥ v q = 0)
    (hve : ∀ p q, v q (idx p) = if p = q then 1 else 0)
    (hker : ∀ y : Fin g → ℤ, (intersectionMatrix a b * Uᵀ) *ᵥ y = 0 → (∀ q, y (idx q) = 0) →
      y = 0) :
    ∃ x y : Fin k → Fin g → ℤ, (∀ q, IsNullCombination ha.isCurveFamily.continuous
        hb'.isCurveFamily.continuous (x q) (y q)) ∧ (∀ p q, y q (idx p) = if p = q then 1 else 0) ∧
      (∀ n m, IsNullCombination ha.isCurveFamily.continuous hb'.isCurveFamily.continuous n m →
        n = ∑ q, m (idx q) • x q ∧ m = ∑ q, m (idx q) • y q) ∧
      (∀ q j, y q j = s (idx q) * (s j * v q j)) ∧ ∀ q (w : C(S, Circle)),
        ∑ i, x q i * Circle.degree (w.comp ⟨a i, ha.isCurveFamily.continuous i⟩) =
          -s (idx q) * (v q ⬝ᵥ U *ᵥ fun j =>
            Circle.degree (w.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)) := by
  have := hS.connectedSpace
  choose u hu using fun i => exists_isDualMap (ha.1 i)
  have hmul (m : Fin g → ℤ) : intersectionMatrix a b' *ᵥ m =
      (intersectionMatrix a b * Uᵀ) *ᵥ fun j => s j * m j := funext fun i => by
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionMatrix_apply,
      ← degree_eq_algebraicIntersection (ha.1 i) (hb'.1 j) (hab' i j) (hu i), hd,
      Matrix.mul_apply, mul_comm (s j), mul_assoc]
    refine congrArg (· * (s j * m j)) (Finset.sum_congr rfl fun l _ => ?_)
    rw [degree_eq_algebraicIntersection (ha.1 i) (hb.1 l) (hab i l) (hu i),
      intersectionMatrix_apply, transpose_apply, mul_comm]
  have hss (j) (c : ℤ) : s j * (s j * c) = c := by rw [← mul_assoc, hs, one_mul]
  let y (q : Fin k) (j : Fin g) : ℤ := s (idx q) * (s j * v q j)
  have hy (q) : intersectionMatrix a b' *ᵥ y q = 0 := by
    rw [hmul, show (fun j => s j * y q j) = s (idx q) • v q from funext fun j => by
      simp only [y, Pi.smul_apply, smul_eq_mul, mul_left_comm (s j) (s (idx q)), hss],
      mulVec_smul, hv, smul_zero]
  have hyi (p q) : y q (idx p) = if p = q then 1 else 0 := by
    simp only [y, hve]
    split_ifs with h
    · rw [h, mul_one, hs]
    · rw [mul_zero, mul_zero]
  choose x hx using fun q => exists_isNullCombination hS ha hb' hab' (hy q)
  have hbasis {n m : Fin g → ℤ} (h : IsNullCombination ha.isCurveFamily.continuous
      hb'.isCurveFamily.continuous n m) :
      n - ∑ q, m (idx q) • x q = 0 ∧ m - ∑ q, m (idx q) • y q = 0 := by
    have h1 := h.sub_sum hx fun q => m (idx q)
    have h3 := hker _ ((hmul _).symm.trans (h1.mulVec_eq_zero ha hb' hab')) fun p => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hyi, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
    have h4 : m - ∑ q, m (idx q) • y q = 0 := funext fun j => by
      rw [← hss j ((m - ∑ q, m (idx q) • y q) j)]
      exact (congrArg (s j * ·) (congrFun h3 j)).trans (mul_zero _)
    exact ⟨IsNullCombination.eq_zero hS ha (h4 ▸ h1), h4⟩
  refine ⟨x, y, hx, hyi, fun n m h => ⟨sub_eq_zero.1 (hbasis h).1, sub_eq_zero.1 (hbasis h).2⟩,
    fun q j => rfl, fun q w => (eq_neg_of_add_eq_zero_left (hx q w)).trans ?_⟩
  rw [neg_mul, neg_inj, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd, mul_assoc, mul_mul_mul_comm, hs, one_mul]
  rfl

/-- **The even system.**  If the matrix of intersection numbers of two systems is not zero, the
second is joined off the basepoint to a system for which the null combinations have a basis: each
of its elements has the coefficient one at one of some circles and zero at the others of these, and
the coefficients of the second system have an even sum.  The coefficients of the first system are
those of null combinations of the given systems, and a given map to the circle turns along one of
these combinations at most. -/
theorem exists_evenSystem (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) (hM : intersectionMatrix a b ≠ 0)
    (w : C(S, Circle)) :
    ∃ (k : ℕ) (idx : Fin k ↪ Fin g) (b' : Fin g → Circle → S) (hb' : IsAttachingFamily b' z)
      (x y : Fin k → Fin g → ℤ), MOV.SystemsJoined {z} b b' ∧ IsTransversePair a b' ∧
      (∀ q, IsNullCombination ha.isCurveFamily.continuous hb'.isCurveFamily.continuous (x q)
        (y q)) ∧ (∀ p q, y q (idx p) = if p = q then 1 else 0) ∧
      (∀ n m, IsNullCombination ha.isCurveFamily.continuous hb'.isCurveFamily.continuous n m →
        n = ∑ q, m (idx q) • x q ∧ m = ∑ q, m (idx q) • y q) ∧
      (∀ q, Even (∑ j, y q j)) ∧
      (∀ q, ∃ m, IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous (x q)
        m) ∧
      ∀ p q, ∑ i, x p i * Circle.degree (w.comp ⟨a i, ha.isCurveFamily.continuous i⟩) ≠ 0 →
        ∑ i, x q i * Circle.degree (w.comp ⟨a i, ha.isCurveFamily.continuous i⟩) ≠ 0 → p = q := by
  obtain ⟨U, k, idx, v, hU, hv, hve, hev, hker, hone⟩ := exists_adapted_even hM fun j =>
    Circle.degree (w.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)
  obtain ⟨b', hb', s, hj, hab', hs, hd⟩ :=
    exists_transverse_unimodular hS (fun i => (ha.1 i).contMDiff) hb hU
  obtain ⟨x, y, hx, hyi, hbasis, hy, hw⟩ := exists_nullBasis hS ha hb hab hb' hab' hs hd hv hve hker
  refine ⟨k, idx, b', hb', x, y, hj, hab', hx, hyi, hbasis, fun q => ?_,
    fun q => ⟨fun l => ∑ j, y q j * (s j * U j l), fun f => ?_⟩, fun p q hp hq => ?_⟩
  · have hodd (j) : Odd (s j) := by
      obtain h | h := mul_self_eq_one_iff.1 (hs j) <;> simp [h]
    have h1 : Even (∑ j, (y q j - v q j)) := Finset.even_sum _ fun j _ => by
      have : y q j - v q j = (s (idx q) * s j - 1) * v q j := by
        rw [hy]
        ring
      exact this ▸ (((hodd _).mul (hodd j)).sub_odd odd_one).mul_right _
    rw [Finset.sum_sub_distrib] at h1
    simpa using h1.add (hev q)
  · rw [← hx q f]
    simp only [hd, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · rw [hw] at hp hq
    exact hone p q (right_ne_zero_of_mul hp) (right_ne_zero_of_mul hq)

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- The periodic domains are a group. -/
theorem isPeriodicDomain_sub_sum {A B P : Set S} {f : S → ℤ} (hf : IsPeriodicDomain univ A B P f)
    {ι : Type*} {g : ι → S → ℤ} (hg : ∀ i, IsPeriodicDomain univ A B P (g i)) (c : ι → ℤ)
    (T : Finset ι) : IsPeriodicDomain univ A B P fun x => f x - ∑ i ∈ T, c i * g i x := by
  classical
  induction T using Finset.induction with
  | empty => simpa using hf
  | insert i T hi ih =>
    convert SpinAdmissible.isPeriodicDomain_add ih (isPeriodicDomain_mul (hg i) (-c i)) using 2
    rw [Finset.sum_insert hi]
    ring

/-- **The basis of periodic domains** from a basis of the null combinations of two systems. -/
theorem exists_periodicBasis_of_null (hS : _root_.Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {k : ℕ}
    {idx : Fin k → Fin g} {x y : Fin k → Fin g → ℤ}
    (hxy : ∀ q, IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous (x q)
      (y q)) (hy : ∀ p q, y q (idx p) = if p = q then 1 else 0)
    (hbasis : ∀ n m, IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous n m →
      n = ∑ q, m (idx q) • x q ∧ m = ∑ q, m (idx q) • y q) :
    ∃ P : Fin k → S → ℤ,
      (∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} (P q)) ∧
      (∀ p q θ, b (idx p) (Circle.exp θ) ∉ circleSet a →
        HasJump (P q) (b (idx p)) θ (if p = q then 1 else 0)) ∧
      ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f →
        ∃ c : Fin k → ℤ, ∀ x ∉ circleSet a ∪ circleSet b, f x = ∑ q, c q * P q x := by
  choose P hP hPx hPy using fun q => exists_periodic_of_null hS ha hb (hxy q)
  refine ⟨P, hP, fun p q θ hθ => hy p q ▸ hPy q _ θ hθ, fun f hf => ?_⟩
  obtain ⟨n, m, -, -, hm, -⟩ := exists_null_jumps hS ha hb hab hf
  have hd := isPeriodicDomain_sub_sum hf hP (fun q => m (idx q)) Finset.univ
  obtain ⟨n', m', hnm', -, hm', h0⟩ := exists_null_jumps hS ha hb hab hd
  have h1 (p : Fin k) : m' (idx p) = 0 := by
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem hb.isCurveFamily ha.isCurveFamily
      (isTransversePair_comm hab).crosses (idx p)
    have hθ' : b (idx p) (Circle.exp θ) ∉ circleSet a := fun h =>
      let ⟨j, hj⟩ := mem_iUnion.1 h; hθ j hj
    refine (hm' (idx p) θ hθ').unique ?_
    filter_upwards [hm (idx p) θ hθ', Filter.eventually_all.2 fun q => hPy q (idx p) θ hθ']
      with ε e1 e2
    have e3 : ∑ q, m (idx q) * P q (sidePoint (b (idx p)) θ ε) -
        ∑ q, m (idx q) * P q (sidePoint (b (idx p)) θ (-ε)) = m (idx p) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun q _ => by
        rw [← mul_sub, e2 q, hy], Finset.sum_congr rfl fun q _ => mul_ite _ _ _ _]
      simp
    omega
  obtain ⟨h2, h3⟩ := hbasis n' m' hnm'
  simp only [h1, zero_smul, Finset.sum_const_zero] at h2 h3
  exact ⟨fun q => m (idx q), fun p hp =>
    sub_eq_zero.1 (h0 (fun i => congrFun h2 i) (fun j => congrFun h3 j) p hp)⟩

end FloerTheory.TorsionNonvanishing
