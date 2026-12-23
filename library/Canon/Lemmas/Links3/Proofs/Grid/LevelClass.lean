import Canon.Lemmas.Grid.Concordance.Switch
import Canon.Lemmas.Grid.Concordance.WeightCycle
import Canon.Lemmas.Links3.Grid.InfinityQuotient

/-!
# The half-planes that define `Υ`

The class in Maslov grading zero of the complex `CFK^∞` of a grid diagram of a knot has a
representative in some of the half-planes `(t / 2) j + (1 - t / 2) i ≤ s`. For
`Published3.Grid.upsilon` all variables of the grid complex are inverted and lower `i`; the level of
a monomial then depends on its grid state alone. For `Grid.Diagram.HasLevelClass` only one variable
`U_μ` is inverted, and only this variable lowers `i`. The half-planes are the same: since the
variables are homotopic, a cycle can be changed by a boundary so that one variable after the other
may stop lowering `i`.

## Main result

* `Published3.Links.LevelClass.hasLevelClass_iff`: the half-planes of the proofs are those whose
  level is at least `-Υ(t) / 2`.
-/

open Finset MvPolynomial

namespace Published3.Links.LevelClass

variable {n : ℕ}

/-- The level of the monomial `U ^ a x`, moved to the Maslov grading zero, when the variables of the
columns in `S` do not lower `i`. -/
noncomputable def weight (G : Grid.Diagram n) (t : ℝ) (S : Finset (Fin n)) (x : Equiv.Perm (Fin n))
    (a : Fin n →₀ ℕ) : ℝ :=
  t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2 + (1 - t / 2) * ∑ i ∈ S, (a i : ℝ)

/-- A linear map of the grid complex that changes the Maslov grading by `p` and the total Alexander
filtration level by at most `q` raises the weights by at most `(t / 2) q - p / 2`. -/
theorem weight_map_le (G : Grid.Diagram n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    {φ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))} {p q : ℤ}
    (hM : ∀ d, ∀ z ∈ G.maslovPiece (ZMod 2) d, φ z ∈ G.maslovPiece (ZMod 2) (d + p))
    (hA : ∀ K, ∀ z ∈ G.totalLevel K, φ z ∈ G.totalLevel (K + q)) {S : Finset (Fin n)} {s : ℝ}
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : ∀ x, ∀ a ∈ (z x).support, weight G t S x a ≤ s) (y : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
    (ha : a ∈ (φ z y).support) : weight G t S y a ≤ s + (t / 2 * q - (p : ℝ) / 2) := by
  classical
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at ha
  obtain ⟨x, -, ha⟩ := Finset.mem_biUnion.1 (support_sum ha)
  rw [show Finsupp.single x (z x) = z x • Finsupp.single x 1 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, Finsupp.smul_apply, smul_eq_mul] at ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  have hone : Finsupp.single x (1 : MvPolynomial (Fin n) (ZMod 2)) ∈
      G.maslovPiece (ZMod 2) (G.maslov x) ∧ Finsupp.single x (1 : MvPolynomial (Fin n) (ZMod 2)) ∈
      G.totalLevel (G.totalAlexander x) :=
    ⟨Submodule.subset_span ⟨x, 0, by simp, by simp⟩,
      Submodule.subset_span ⟨x, 0, by simp, by simp⟩⟩
  have h1 : (G.maslov y : ℝ) - 2 * ∑ i, (c i : ℝ) = G.maslov x + p := by
    exact_mod_cast G.mem_maslovPiece_iff.1 (hM _ _ hone.1) y c hc
  have h2 : (G.totalAlexander y : ℝ) - ∑ i, (c i : ℝ) ≤ G.totalAlexander x + q := by
    exact_mod_cast G.mem_totalLevel_iff.1 (hA _ _ hone.2) y c hc
  have h3 : ∑ i ∈ S, (c i : ℝ) ≤ ∑ i, (c i : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _
  have h4 := hz x b hb
  simp only [weight, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib] at h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t / 2 by linarith [ht.1])
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - t / 2 by linarith [ht.2])
  linarith

/-- If a property holds for all `a` such that `U_j U ^ a` is a monomial of `(U_j + U_μ) q`, and it
passes from `b` to `a` when `U_j U ^ a = U_μ U ^ b`, then it holds for the monomials `U ^ a` of
`q`. -/
theorem forall_mem_support_of_mul {j μ : Fin n} (hj : j ≠ μ) {q : MvPolynomial (Fin n) (ZMod 2)}
    {P : (Fin n →₀ ℕ) → Prop}
    (hP : ∀ a b, a + Finsupp.single j 1 = b + Finsupp.single μ 1 → P b → P a)
    (h : ∀ a, a + Finsupp.single j 1 ∈ ((X j + X μ) * q).support → P a) :
    ∀ a ∈ q.support, P a := by
  classical
  by_contra! hne
  obtain ⟨a₀, ha₀, hPa₀⟩ := hne
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (q.support.filter fun a => ¬ P a) (fun a => a j)
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, hPa₀⟩⟩
  obtain ⟨ha, hPa⟩ := Finset.mem_filter.1 ha
  have h0 : coeff (a + Finsupp.single j 1) ((X j + X μ) * q) = 0 :=
    notMem_support_iff.1 fun h' => hPa (h a h')
  rw [add_mul, coeff_add, mul_comm (X j), coeff_mul_X, mul_comm (X μ), coeff_mul_X'] at h0
  split_ifs at h0 with hμ
  · set b := a + Finsupp.single j 1 - Finsupp.single μ 1 with hb
    have hab : a + Finsupp.single j 1 = b + Finsupp.single μ 1 := by
      refine (tsub_add_cancel_of_le ?_).symm
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hμ)
    have hbq : b ∈ q.support := by
      rw [mem_support_iff] at ha ⊢
      intro hb0
      rw [hb0, add_zero] at h0
      exact ha h0
    have h1 := hmax b (Finset.mem_filter.2 ⟨hbq, fun h' => hPa (hP a b hab h')⟩)
    have h2 := DFunLike.congr_fun hab j
    simp [hj.symm] at h2
    omega
  · exact mem_support_iff.1 ha (by simpa using h0)

/-- A polynomial and the polynomial with `U_μ` in the place of `U_j` differ by a multiple of
`U_j + U_μ`. -/
theorem dvd_add_rename (j μ : Fin n) (q : MvPolynomial (Fin n) (ZMod 2)) :
    X j + X μ ∣ q + rename (Function.update id j μ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [CharTwo.add_self_eq_zero]
  | add p q hp hq =>
    rw [map_add, add_add_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hi : X j + X μ ∣ (X i + X (Function.update id j μ i) : MvPolynomial (Fin n) (ZMod 2)) := by
      rcases eq_or_ne i j with rfl | h
      · rw [Function.update_self]
      · rw [Function.update_of_ne h, id_eq, CharTwo.add_self_eq_zero]
        exact dvd_zero _
    rw [map_mul, rename_X]
    convert dvd_add (hp.mul_right (X i)) (hi.mul_left (rename (Function.update id j μ) p)) using 1
    linear_combination -CharTwo.add_self_eq_zero (rename (Function.update id j μ) p * X i)

/-- The step: a cycle can be changed by a boundary so that its levels stay at most `s` when the
variable `U_j` stops lowering `i`. -/
theorem exists_add_differential (G : Grid.Diagram n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    {j μ : Fin n} (hj : j ≠ μ) (hG : G.comp j = G.comp μ) {S : Finset (Fin n)} (hjS : j ∉ S)
    (hμS : μ ∉ S) {D : ℤ} {s : ℝ} {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : z ∈ G.maslovPiece (ZMod 2) D) (hdz : G.differential (ZMod 2) (fun _ => 1) z = 0)
    (hs : ∀ x, ∀ a ∈ (z x).support, weight G t S x a ≤ s) :
    ∃ b ∈ G.maslovPiece (ZMod 2) (D + 1), ∀ x,
      ∀ a ∈ ((z + G.differential (ZMod 2) (fun _ => 1) b) x).support,
        weight G t (insert j S) x a ≤ s := by
  classical
  obtain ⟨H, hH, hHA, hHM, -⟩ := G.exists_totalHomotopy hG
  set f : Fin n → Fin n := Function.update id j μ
  set y : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) := z.mapRange (rename f) (map_zero _)
  obtain ⟨v, hv⟩ : ∃ v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2),
      (X j + X μ : MvPolynomial (Fin n) (ZMod 2)) • v = z + y := by
    choose g hg using fun x => dvd_add_rename j μ (z x)
    refine ⟨Finsupp.equivFunOnFinite.symm g, Finsupp.ext fun x => ?_⟩
    simp [y, f, hg x]
  set d := G.differential (ZMod 2) fun _ => 1
  have hself (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : c + c = 0 :=
    Grid.Diagram.chain_add_self c
  -- the monomials with `U_μ` in the place of `U_j`
  have hy (x) (b) (hb : b ∈ (y x).support) : ∃ a ∈ (z x).support, b = a.mapDomain f := by
    rw [Finsupp.mapRange_apply] at hb
    obtain ⟨a, rfl, ha⟩ := coeff_rename_ne_zero f (z x) b (mem_support_iff.1 hb)
    exact ⟨a, mem_support_iff.2 ha, rfl⟩
  have hf (a : Fin n →₀ ℕ) : ∑ i, (a.mapDomain f i : ℤ) = ∑ i, (a i : ℤ) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [Finsupp.mapDomain_add, Finset.sum_add_distrib, ha, hb]
    | single i k => simp [Finsupp.single_apply]
  have hf' (a : Fin n →₀ ℕ) : ∑ i ∈ insert j S, (a.mapDomain f i : ℝ) = ∑ i ∈ S, (a i : ℝ) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.mapDomain_add, Finsupp.add_apply, Nat.cast_add,
        Finset.sum_add_distrib, ha, hb]
    | single i k =>
      rcases eq_or_ne i j with rfl | h
      · simp [f, Finsupp.single_apply, hj.symm, hμS, hjS]
      · simp [f, Finsupp.single_apply, h]
  have hyD : y ∈ G.maslovPiece (ZMod 2) D := by
    refine G.mem_maslovPiece_iff.2 fun x b hb => ?_
    obtain ⟨a, ha, rfl⟩ := hy x b hb
    rw [hf]
    exact G.mem_maslovPiece_iff.1 hz x a ha
  have hys (x) (b) (hb : b ∈ (y x).support) : weight G t (insert j S) x b ≤ s := by
    obtain ⟨a, ha, rfl⟩ := hy x b hb
    rw [weight, hf']
    exact hs x a ha
  have hdv : (X j + X μ : MvPolynomial (Fin n) (ZMod 2)) • d v = d y := by
    rw [← map_smul, hv, map_add, hdz, zero_add]
  have hdys := weight_map_le G ht (φ := d) (p := -1) (q := 0)
    (fun e c hc => G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hc)
    (fun K c hc => by rw [add_zero]; exact Grid.Diagram.differential_mem_totalLevel hc) hys
  have hsum (a : Fin n →₀ ℕ) (i : Fin n) :
      ∑ k, ((a + Finsupp.single i 1 : Fin n →₀ ℕ) k : ℤ) = ∑ k, (a k : ℤ) + 1 := by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  have hsum' (a : Fin n →₀ ℕ) (i : Fin n) :
      ∑ k ∈ insert j S, ((a + Finsupp.single i 1 : Fin n →₀ ℕ) k : ℝ) =
        ∑ k ∈ insert j S, (a k : ℝ) + if i ∈ insert j S then 1 else 0 := by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  have hvD : v ∈ G.maslovPiece (ZMod 2) (D + 2) := by
    refine G.mem_maslovPiece_iff.2 fun x => forall_mem_support_of_mul hj (fun a b hab hb => ?_)
      fun a ha => ?_
    · have h := congrArg (fun c : Fin n →₀ ℕ => ∑ i, (c i : ℤ)) hab
      simp only [hsum] at h
      linarith
    · have h := G.mem_maslovPiece_iff.1 (hv ▸ add_mem hz hyD) x _ ha
      rw [hsum] at h
      linarith
  have hdvs (x) : ∀ a ∈ (d v x).support,
      weight G t (insert j S) x a ≤ s + 1 / 2 - (1 - t / 2) := by
    refine forall_mem_support_of_mul hj (fun a b hab hb => ?_) fun a ha => ?_
    · have h := congrArg (fun c : Fin n →₀ ℕ => ∑ i ∈ insert j S, (c i : ℝ)) hab
      simp only [hsum', Finset.mem_insert_self, if_true, Finset.mem_insert, hj.symm, hμS, or_self,
        if_false, add_zero] at h
      rw [weight, ← h] at hb
      rw [weight]
      linarith [ht.2]
    · have h := hdys x (a + Finsupp.single j 1) (by rw [← hdv]; exact ha)
      rw [weight, hsum', if_pos (Finset.mem_insert_self j S)] at h
      rw [weight]
      push_cast at h
      linarith
  have hHs := weight_map_le G ht (φ := H) (p := -1) (q := -1) hHM hHA hdvs
  refine ⟨H v, ?_, fun x a ha => ?_⟩
  · convert hHM _ v hvD using 2
    ring
  · have hzy : z + d (H v) = y + H (d v) := by
      linear_combination (norm := abel) hH v + hv + hself z - hself (H (d v))
    rw [hzy, Finsupp.add_apply] at ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hys x a h
    · refine (hHs x a h).trans (le_of_eq ?_)
      push_cast
      ring

/-- A cycle can be changed by a boundary so that its levels stay at most `s` when all variables but
`U_μ` stop lowering `i`. -/
theorem exists_add_differential_erase (G : Grid.Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (μ : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) {D : ℤ} {s : ℝ}
    {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : z ∈ G.maslovPiece (ZMod 2) D) (hdz : G.differential (ZMod 2) (fun _ => 1) z = 0)
    (hs : ∀ x, ∀ a ∈ (z x).support, weight G t ∅ x a ≤ s) :
    ∃ b ∈ G.maslovPiece (ZMod 2) (D + 1), ∀ x,
      ∀ a ∈ ((z + G.differential (ZMod 2) (fun _ => 1) b) x).support,
        weight G t (univ.erase μ) x a ≤ s := by
  suffices h : ∀ S ⊆ univ.erase μ, ∃ b ∈ G.maslovPiece (ZMod 2) (D + 1), ∀ x,
      ∀ a ∈ ((z + G.differential (ZMod 2) (fun _ => 1) b) x).support, weight G t S x a ≤ s from
    h _ subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨0, zero_mem _, by simpa using hs⟩
  | insert j S hj ih =>
    intro hS
    obtain ⟨b, hb, hbs⟩ := ih ((Finset.subset_insert j S).trans hS)
    have hjμ : j ≠ μ := (Finset.mem_erase.1 (hS (Finset.mem_insert_self j S))).1
    have hμS : μ ∉ S := fun h => (Finset.mem_erase.1 (hS (Finset.mem_insert_of_mem h))).1 rfl
    obtain ⟨c, hc, hcs⟩ := exists_add_differential G ht hjμ (hG j μ) hj hμS
      (add_mem hz (by
        simpa using G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb))
      (by rw [map_add, hdz, zero_add, G.differential_differential_two]) hbs
    exact ⟨b + c, add_mem hb hc, by simpa only [map_add, ← add_assoc] using hcs⟩

/-- In the grading `-2 p` the weight, when only `U_μ` lowers `i`, is the level of the monomial over
`U_μ ^ p`. -/
theorem weight_erase (G : Grid.Diagram n) (t : ℝ) (μ : Fin n) {p : ℕ} {x : Equiv.Perm (Fin n)}
    {a : Fin n →₀ ℕ} (h : G.maslov x - 2 * ∑ i, (a i : ℤ) = -2 * p) :
    weight G t (univ.erase μ) x a =
      t / 2 * ((G.totalAlexander x - ∑ i, (a i : ℤ) + p : ℤ) : ℝ) +
        (1 - t / 2) * ((p : ℝ) - a μ) := by
  have h1 : (G.maslov x : ℝ) - 2 * ∑ i, (a i : ℝ) = -2 * p := by exact_mod_cast h
  have h2 := Finset.add_sum_erase univ (fun i => (a i : ℝ)) (Finset.mem_univ μ)
  rw [weight]
  push_cast
  rw [← h2] at h1 ⊢
  linear_combination (-1 / 2 : ℝ) * h1

/-- The level of a monomial in Maslov grading zero. -/
theorem halfPlaneLevel_eq (G : Grid.Diagram n) (t : ℝ) {g : Grid.State n × (Fin n → ℤ)}
    (h : G.maslov g.1 - 2 * ∑ i, g.2 i = 0) :
    Published3.Grid.halfPlaneLevel G t g =
      t / 2 * (G.totalAlexander g.1 : ℝ) - (G.maslov g.1 : ℝ) / 2 := by
  have h' : (G.maslov g.1 : ℝ) = 2 * (∑ i, g.2 i : ℤ) := by exact_mod_cast sub_eq_zero.1 h
  rw [Published3.Grid.halfPlaneLevel, ← G.totalAlexander_cast, Rat.cast_intCast, h']
  ring

open InfinityQuotient in
/-- **The half-planes with a representative of the class are the same.** On a grid diagram of a knot
and for `t` between `0` and `2`, the domain of `Υ`, the class in Maslov grading zero has a
representative in the half-plane `(t / 2) j + (1 - t / 2) i ≤ s` of the complex with all variables
inverted if and only if it has one in the complex with only `U_μ` inverted. -/
theorem isRepresentedBelow_iff_hasLevelClass (G : Grid.Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (μ : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) (s : ℝ) :
    Published3.Grid.IsRepresentedBelow G t s ↔ G.HasLevelClass μ t s := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := match n, μ, G with
    | 0, μ, _ => μ.elim0
    | 1, μ, G => absurd (Subsingleton.elim _ _) (G.O_ne_X μ)
    | m + 2, _, _ => ⟨m, rfl⟩
  set d := G.differential (ZMod 2) fun _ => 1
  have htop {z₀ : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
      (h1 : G.topCoeff z₀ = 1) (hd : d z₀ = 0) (p : ℕ) :
      (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀ ∉ LinearMap.range d := by
    intro h
    obtain ⟨b, hb⟩ := G.mem_range_differential_of_X_pow_smul μ p hd h
    rw [← hb, G.topCoeff_differential] at h1
    exact zero_ne_one h1
  have hX {z : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)} {e : ℤ}
      (hz : z ∈ G.maslovPiece (ZMod 2) e) (p : ℕ) :
      (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z ∈ G.maslovPiece (ZMod 2) (e - 2 * p) :=
    (Grid.Diagram.X_pow_smul_mem μ p (G.mem_totalLevel_sum_abs z) hz).2
  have hX₀ {z : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
      (hz : z ∈ G.maslovPiece (ZMod 2) 0) (p : ℕ) :
      (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z ∈ G.maslovPiece (ZMod 2) (-2 * p) := by
    simpa using hX hz p
  constructor
  · rintro ⟨c, hc, hdc, hnc⟩
    obtain ⟨N, z, rfl⟩ := exists_over c
    rw [infinityDifferential_over] at hdc
    have hdz : d z = 0 := over_injective N (hdc.trans (map_zero _).symm)
    have hnz : z ∉ LinearMap.range d := fun ⟨b, hb⟩ =>
      hnc ⟨over _ N b, by rw [infinityDifferential_over, hb]⟩
    have hzc (x) (a) (ha : a ∈ (z x).support) :=
      hc (mem_support_over.2 ⟨a, ha, rfl⟩ : lower N (x, a) ∈ (over _ N z).support)
    have hzs (x) (a) (ha : a ∈ (z x).support) : weight G t ∅ x a ≤ s := by
      have h := (hzc x a ha).2
      rw [halfPlaneLevel_eq G t (hzc x a ha).1] at h
      simpa [weight, lower] using h
    set p := (m + 2) * N with hp
    have hzD : z ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
      refine G.mem_maslovPiece_iff.2 fun x a ha => ?_
      have h := (hzc x a ha).1
      simp only [lower, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
      rw [hp]
      push_cast at h ⊢
      linarith
    obtain ⟨b, hb, hbs⟩ := exists_add_differential_erase G hG μ ht hzD hdz hzs
    obtain ⟨z₀, hz₀, hdz₀, h1⟩ := G.exists_cycle_topCoeff_eq_one
    have hzp : z + d b ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) :=
      add_mem hzD (by simpa using G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb)
    have hzp' := hX₀ hz₀ p
    obtain ⟨-, hr⟩ := G.sub_mem_range_differential hzp hzp'
      (by rw [map_add, hdz, zero_add, G.differential_differential_two])
      (by rw [map_smul, hdz₀, smul_zero])
      (fun ⟨c, hc⟩ => hnz ⟨c - b, by rw [map_sub, hc, add_sub_cancel_right]⟩) (htop h1 hdz₀ p)
    obtain ⟨b', hb', hdb'⟩ := G.exists_mem_maslovPiece_differential_eq (sub_mem hzp hzp') hr
    refine ⟨p, z₀, b', hdz₀, hz₀, h1, ?_, fun x a ha => ?_⟩
    · convert hb' using 2
      ring
    · rw [hdb', add_sub_cancel] at ha
      rw [← weight_erase G t μ (G.mem_maslovPiece_iff.1 hzp x a ha)]
      exact hbs x a ha
  · rintro ⟨p, z₀, b, hdz₀, hz₀, h1, hb, hs⟩
    set z := (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ p • z₀ + d b
    have hzp : z ∈ G.maslovPiece (ZMod 2) (-2 * (p : ℤ)) := by
      refine add_mem (hX₀ hz₀ p) ?_
      convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hb using 2
      ring
    have hdz : d z = 0 := by
      rw [map_add, map_smul, hdz₀, smul_zero, zero_add, G.differential_differential_two]
    have hnz : z ∉ LinearMap.range d := fun ⟨c, hc⟩ =>
      htop h1 hdz₀ p ⟨c - b, by rw [map_sub, hc, add_sub_cancel_right]⟩
    refine ⟨over _ p ((X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^ ((m + 1) * p) • z),
      fun g hg => ?_, ?_, ?_⟩
    · obtain ⟨a, ha, hga⟩ := mem_support_over.1 hg
      have hM := G.mem_maslovPiece_iff.1 (hX hzp ((m + 1) * p)) g.1 a ha
      have h0 : G.maslov g.1 - 2 * ∑ i, g.2 i = 0 := by
        rw [hga]
        simp only [lower, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast at hM ⊢
        linarith
      refine ⟨h0, ?_⟩
      rw [halfPlaneLevel_eq G t h0]
      rw [Finsupp.smul_apply, smul_eq_mul] at ha
      obtain ⟨-, -, a', ha', -⟩ := Finset.mem_add.1 (support_mul _ _ ha)
      have h2 := hs g.1 a' ha'
      rw [← weight_erase G t μ (G.mem_maslovPiece_iff.1 hzp g.1 a' ha'), weight] at h2
      have h3 : 0 ≤ ∑ i ∈ univ.erase μ, (a' i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      nlinarith [mul_nonneg (show 0 ≤ 1 - t / 2 by linarith [ht.2]) h3]
    · rw [infinityDifferential_over, map_smul, hdz, smul_zero, map_zero]
    · rintro ⟨b', hb'⟩
      obtain ⟨N, b', rfl⟩ := exists_over b'
      rw [infinityDifferential_over, ← over_prod_pow_smul N p, ← over_prod_pow_smul p N,
        add_comm p N] at hb'
      have hprod (S : Finset (Fin (m + 2))) (h : (∏ i ∈ S, X i ^ N :
          MvPolynomial (Fin (m + 2)) (ZMod 2)) • (X μ : MvPolynomial (Fin (m + 2)) (ZMod 2)) ^
            ((m + 1) * p) • z ∈ LinearMap.range d) :
          z ∈ LinearMap.range d := by
        induction S using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, one_smul] at h
          exact G.mem_range_differential_of_X_pow_smul μ _ hdz h
        | insert i S hi ih =>
          rw [Finset.prod_insert hi, mul_smul] at h
          exact ih (G.mem_range_differential_of_X_pow_smul i N
            (by rw [map_smul, map_smul, hdz, smul_zero, smul_zero]) h)
      exact hnz (hprod univ ⟨_, (map_smul d _ b').trans (over_injective _ hb')⟩)

/-- There is a least half-plane with a representative of the class, and its level is
`-Υ(t) / 2`. -/
theorem isRepresentedBelow_iff (G : Grid.Diagram n) {t s₀ : ℝ}
    (h₀ : Published3.Grid.IsRepresentedBelow G t s₀) (s : ℝ) :
    Published3.Grid.IsRepresentedBelow G t s ↔ -Published3.Grid.upsilon G t / 2 ≤ s := by
  set V : Grid.State n → ℝ := fun x => t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2
  have hV {s : ℝ} (h : Published3.Grid.IsRepresentedBelow G t s) :
      ∃ x, V x ≤ s ∧ Published3.Grid.IsRepresentedBelow G t (V x) := by
    obtain ⟨c, hc, hd, hn⟩ := h
    obtain ⟨g, hg, hmax⟩ := c.support.exists_max_image (fun g => V g.1)
      (Finsupp.support_nonempty_iff.2 fun h => hn (h ▸ zero_mem _))
    exact ⟨g.1, (halfPlaneLevel_eq G t (hc hg).1).symm.trans_le (hc hg).2, c, fun g' hg' =>
      ⟨(hc hg').1, (halfPlaneLevel_eq G t (hc hg').1).trans_le (hmax g' hg')⟩, hd, hn⟩
  obtain ⟨x₀, -, hx₀⟩ := hV h₀
  obtain ⟨x, hx, hmin⟩ := (Set.toFinite {x | Published3.Grid.IsRepresentedBelow G t
    (V x)}).exists_minimalFor V _ ⟨x₀, hx₀⟩
  have h : {s | Published3.Grid.IsRepresentedBelow G t s} = Set.Ici (V x) := by
    refine Set.ext fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨y, h1, h2⟩ := hV hs
      exact ((le_total (V y) (V x)).elim (hmin h2) id).trans h1
    · obtain ⟨c, hc, hd⟩ := hx
      exact ⟨c, fun g hg => ⟨(hc hg).1, (hc hg).2.trans hs⟩, hd⟩
  rw [Published3.Grid.upsilon, h, csInf_Ici, neg_mul, neg_neg, mul_div_cancel_left₀ _ two_ne_zero]
  exact Set.ext_iff.1 h s

/-- **The half-planes of the proofs from `Υ`.** On a grid diagram of a knot and for `t` between `0`
and `2`, the proofs find the class in the half-plane `(t / 2) j + (1 - t / 2) i ≤ s` exactly when
`-Υ(t) / 2 ≤ s`. -/
theorem hasLevelClass_iff (G : Grid.Diagram n) (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 2) (s : ℝ) :
    G.HasLevelClass μ t s ↔ -Published3.Grid.upsilon G t / 2 ≤ s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := match n, μ, G with
    | 0, μ, _ => μ.elim0
    | 1, μ, G => absurd (Subsingleton.elim _ _) (G.O_ne_X μ)
    | m + 2, _, _ => ⟨m, rfl⟩
  obtain ⟨z₀, hz₀, hdz₀, h1⟩ := G.exists_cycle_topCoeff_eq_one
  set f : Grid.State (m + 2) → (Fin (m + 2) →₀ ℕ) → ℝ := fun x a =>
    t / 2 * ((G.totalAlexander x - ∑ i, (a i : ℤ) + (0 : ℕ) : ℤ) : ℝ) +
      (1 - t / 2) * (((0 : ℕ) : ℝ) - a μ)
  have h₀ : G.HasLevelClass μ t (∑ x, ∑ a ∈ (z₀ x).support, |f x a|) := by
    refine ⟨0, z₀, 0, hdz₀, hz₀, h1, zero_mem _, fun x a ha => (le_abs_self (f x a)).trans ?_⟩
    rw [pow_zero, one_smul, map_zero, add_zero] at ha
    exact (Finset.single_le_sum (f := fun a => |f x a|) (fun _ _ => abs_nonneg _) ha).trans
      (Finset.single_le_sum (f := fun x => ∑ a ∈ (z₀ x).support, |f x a|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  rw [← isRepresentedBelow_iff_hasLevelClass G hG μ ht]
  exact isRepresentedBelow_iff G ((isRepresentedBelow_iff_hasLevelClass G hG μ ht _).2 h₀) s

end Published3.Links.LevelClass
