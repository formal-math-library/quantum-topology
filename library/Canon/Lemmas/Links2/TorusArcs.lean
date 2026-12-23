/-
The pieces into which parallel circles cut the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The annuli between parallel circles of a torus

The `n` division points `exp (2πij / n)` cut the circle into `n` open arcs, and the `n` circles of
the torus of two angles over these points cut it into the `n` annuli over the arcs, for either of
the two coordinates.

## Main results

* `Published2.TorusArcs.exp_eq_exp_iff`: two numbers give the same angle `2πx / n` when they differ
  by a multiple of `n`.
* `Published2.TorusArcs.existsUnique_fst`, `Published2.TorusArcs.existsUnique_snd`: every piece of
  the torus without the `n` circles holds exactly one of `n` points which are distributed over the
  annuli by a permutation.
-/

namespace Published2.TorusArcs

open HeegaardFloer Real Set

/-- The angles `2πx / n` and `2πy / n` give the same point of the circle exactly when `x` and `y`
differ by a multiple of `n`. -/
theorem exp_eq_exp_iff {n : ℕ} (hn : n ≠ 0) {x y : ℝ} :
    Circle.exp (2 * π * x / n) = Circle.exp (2 * π * y / n) ↔ ∃ k : ℤ, x = y + k * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ := pi_ne_zero
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp

/-- If `s` is the union of disjoint open pieces `U i`, then every component of `s` lies in one of
them. -/
theorem connectedComponentIn_subset {X ι : Type*} [TopologicalSpace X] {s : Set X} {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hs : ⋃ i, U i = s)
    {i : ι} {p : X} (hi : p ∈ U i) : connectedComponentIn s p ⊆ U i := by
  subst hs
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho i)
    (isOpen_biUnion fun j (_ : j ≠ i) => ho j) ?_ ?_
    ⟨p, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hi⟩), hi⟩
  · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  · intro q hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 (_root_.connectedComponentIn_subset _ _ hq)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)

/-- If `s` is the union of disjoint open connected pieces `U i`, and one point `w m` is chosen in
each of them, then every component of `s` holds exactly one of these points. -/
theorem existsUnique_mem_connectedComponentIn {X ι κ : Type*} [TopologicalSpace X] {s : Set X}
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsPreconnected (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hs : ⋃ i, U i = s) (e : κ ≃ ι) {w : κ → X}
    (hw : ∀ m, w m ∈ U (e m)) {p : X} (hp : p ∈ s) : ∃! m, w m ∈ connectedComponentIn s p := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs ▸ hp)
  refine ⟨e.symm i, ?_, fun m hm => ?_⟩
  · refine (hc i).subset_connectedComponentIn hi (hs ▸ subset_iUnion U i) ?_
    simpa using hw (e.symm i)
  · by_contra h
    exact disjoint_left.1 (hd (i := e m) (j := i) fun h' => h (by simp [← h'])) (hw m)
      (connectedComponentIn_subset ho hd hs hi hm)

/-- The open arc of the circle between the angles `2πj / n` and `2π(j + 1) / n`. -/
def arc (n : ℕ) (j : Fin n) : Set Circle :=
  (fun x : ℝ => Circle.exp (2 * π * x / n)) '' Ioo (j : ℝ) (j + 1)

/-- The arcs are open. -/
theorem isOpen_arc (n : ℕ) (j : Fin n) : IsOpen (arc n j) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have h : IsOpenMap fun x : ℝ => 2 * π * x / n := by
    simpa [mul_div_right_comm] using
      (Homeomorph.mulLeft₀ (2 * π / n) (by positivity)).isOpenMap
  exact (isLocalHomeomorph_circleExp.isOpenMap.comp h) _ isOpen_Ioo

/-- The arcs are connected. -/
theorem isPreconnected_arc (n : ℕ) (j : Fin n) : IsPreconnected (arc n j) :=
  isPreconnected_Ioo.image _
    (Circle.exp.continuous.comp (by fun_prop : Continuous fun x : ℝ => 2 * π * x / n)).continuousOn

/-- The arcs are disjoint. -/
theorem disjoint_arc (n : ℕ) : Pairwise fun i j => Disjoint (arc n i) (arc n j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
  obtain ⟨k, rfl⟩ := (exp_eq_exp_iff i.pos.ne').1 h
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < n := by linarith
  have hk : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : (-1 : ℝ) < k := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  subst hk
  simp only [Int.cast_zero, zero_mul, add_zero] at hy
  refine hij (Fin.ext (le_antisymm ?_ ?_)) <;> refine Nat.lt_succ_iff.1 ?_
  · exact_mod_cast hx.1.trans hy.2
  · exact_mod_cast hy.1.trans hx.2

/-- The arcs fill the circle up to the division points. -/
theorem iUnion_arc (n : ℕ) [NeZero n] :
    ⋃ j, arc n j = (range fun j : Fin n => Circle.exp (2 * π * j / n))ᶜ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  ext u
  simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists]
  constructor
  · rintro ⟨j, x, hx, rfl⟩ i h
    obtain ⟨k, hk⟩ := (exp_eq_exp_iff (NeZero.ne n)).1 h
    have h1 : ((j : ℕ) : ℤ) < (i : ℕ) - k * n := by
      have : ((j : ℕ) : ℝ) < (i : ℕ) - k * n := by linarith [hx.1]
      exact_mod_cast this
    have h2 : ((i : ℕ) : ℤ) - k * n < (j : ℕ) + 1 := by
      have : ((i : ℕ) : ℝ) - k * n < (j : ℕ) + 1 := by linarith [hx.2]
      exact_mod_cast this
    omega
  · intro h
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) n, Circle.exp (2 * π * x / n) = u := by
      refine ⟨toIcoMod two_pi_pos 0 (u : ℂ).arg * n / (2 * π), ⟨?_, ?_⟩, ?_⟩
      · have := (toIcoMod_mem_Ico two_pi_pos 0 (u : ℂ).arg).1
        positivity
      · have := (toIcoMod_mem_Ico two_pi_pos 0 (u : ℂ).arg).2
        rw [div_lt_iff₀ two_pi_pos]
        nlinarith
      · have h1 : 2 * π * (toIcoMod two_pi_pos 0 (u : ℂ).arg * n / (2 * π)) / n =
            toIcoMod two_pi_pos 0 (u : ℂ).arg := by field_simp
        refine Eq.trans ?_ (Circle.exp_arg u)
        rw [h1, Circle.exp_eq_exp]
        refine ⟨-toIcoDiv two_pi_pos 0 (u : ℂ).arg, ?_⟩
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring
    have hfl : ⌊x⌋₊ < n := (Nat.floor_lt hx.1).2 hx.2
    refine ⟨⟨⌊x⌋₊, hfl⟩, x, ⟨lt_of_le_of_ne (Nat.floor_le hx.1) fun he => ?_,
      Nat.lt_floor_add_one x⟩, rfl⟩
    exact h ⟨⌊x⌋₊, hfl⟩ (by simp only [he])

/-- The annuli of the torus over the arcs are connected. -/
theorem isPreconnected_snd_arc (n : ℕ) (j : Fin n) :
    IsPreconnected {q : AngleTorus | q.2 ∈ arc n j} := by
  have h : {q : AngleTorus | q.2 ∈ arc n j} =
      (fun a : Circle × Circle => AngleTorus.mk a.1 a.2) '' univ ×ˢ arc n j :=
    Set.ext fun q => ⟨fun hq => ⟨(q.1, q.2), ⟨mem_univ _, hq⟩, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha.2⟩
  rw [h]
  exact (isPreconnected_univ.prod (isPreconnected_arc n j)).image _
    (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- The annuli of the torus over the arcs are connected. -/
theorem isPreconnected_fst_arc (n : ℕ) (j : Fin n) :
    IsPreconnected {q : AngleTorus | q.1 ∈ arc n j} := by
  have h : {q : AngleTorus | q.1 ∈ arc n j} =
      (fun a : Circle × Circle => AngleTorus.mk a.1 a.2) '' arc n j ×ˢ univ :=
    Set.ext fun q => ⟨fun hq => ⟨(q.1, q.2), ⟨hq, mem_univ _⟩, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha.1⟩
  rw [h]
  exact ((isPreconnected_arc n j).prod isPreconnected_univ).image _
    (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- Every component of the torus without the `n` circles over the division points of the second
coordinate holds exactly one of the points `w m`, when these lie in the annuli over the arcs `σ m`
for a permutation `σ`. -/
theorem existsUnique_snd {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {w : Fin n → AngleTorus}
    (hw : ∀ m, (w m).2 ∈ arc n (σ m)) {p : AngleTorus}
    (hp : p ∉ ⋃ j : Fin n, range fun u => AngleTorus.mk u (Circle.exp (2 * π * j / n))) :
    ∃! m, w m ∈ connectedComponentIn
      (⋃ j : Fin n, range fun u => AngleTorus.mk u (Circle.exp (2 * π * j / n)))ᶜ p := by
  refine existsUnique_mem_connectedComponentIn (U := fun j => {q : AngleTorus | q.2 ∈ arc n j})
    (fun j => (isOpen_arc n j).preimage AngleTorus.continuous_snd) (isPreconnected_snd_arc n)
    (fun i j h => (disjoint_arc n h).preimage _) ?_ σ hw hp
  ext q
  have h := Set.ext_iff.1 (iUnion_arc n) q.2
  simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists, mem_ofPred_eq] at h ⊢
  exact h.trans ⟨fun h j u hu => h j (congrArg Prod.snd hu), fun h j hj =>
    h j q.1 (Prod.ext rfl hj)⟩

/-- Every component of the torus without the `n` circles over the division points of the first
coordinate holds exactly one of the points `w m`, when these lie in the annuli over the arcs `σ m`
for a permutation `σ`. -/
theorem existsUnique_fst {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {w : Fin n → AngleTorus}
    (hw : ∀ m, (w m).1 ∈ arc n (σ m)) {p : AngleTorus}
    (hp : p ∉ ⋃ i : Fin n, range (AngleTorus.mk (Circle.exp (2 * π * i / n)))) :
    ∃! m, w m ∈ connectedComponentIn
      (⋃ i : Fin n, range (AngleTorus.mk (Circle.exp (2 * π * i / n))))ᶜ p := by
  refine existsUnique_mem_connectedComponentIn (U := fun j => {q : AngleTorus | q.1 ∈ arc n j})
    (fun j => (isOpen_arc n j).preimage AngleTorus.continuous_fst) (isPreconnected_fst_arc n)
    (fun i j h => (disjoint_arc n h).preimage _) ?_ σ hw hp
  ext q
  have h := Set.ext_iff.1 (iUnion_arc n) q.1
  simp only [mem_iUnion, mem_compl_iff, mem_range, not_exists, mem_ofPred_eq] at h ⊢
  exact h.trans ⟨fun h j u hu => h j (congrArg Prod.fst hu), fun h j hj =>
    h j q.2 (Prod.ext hj rfl)⟩

/-- The point of angle `2π(j + 1/2) / n` is the middle of the arc `j`. -/
theorem middle_mem_arc {n : ℕ} (j : Fin n) : Circle.exp (2 * π * (j + 1 / 2) / n) ∈ arc n j :=
  ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The middles of the arcs are distinct. -/
theorem middle_injective (n : ℕ) :
    Function.Injective fun j : Fin n => Circle.exp (2 * π * (j + 1 / 2) / n) := fun i j h => by
  by_contra hij
  exact Set.disjoint_left.1 (disjoint_arc n hij) (middle_mem_arc i)
    ((congrArg (· ∈ arc n j) h).mpr (middle_mem_arc j))

/-- No division point is the middle of an arc. -/
theorem exp_ne_middle {n : ℕ} (i j : Fin n) :
    Circle.exp (2 * π * i / n) ≠ Circle.exp (2 * π * (j + 1 / 2) / n) := fun h =>
  haveI : NeZero n := ⟨i.pos.ne'⟩
  (Set.ext_iff.1 (iUnion_arc n) _).1 (mem_iUnion.2 ⟨j, middle_mem_arc j⟩) ⟨i, h⟩

/-- The division points `exp (2πij / n)` of the circle are distinct. -/
theorem exp_injective (n : ℕ) : Function.Injective fun j : Fin n => Circle.exp (2 * π * j / n) := by
  intro i j h
  obtain ⟨k, hk⟩ := (exp_eq_exp_iff i.pos.ne').1 h
  have hk' : ((i : ℕ) : ℤ) = (j : ℕ) + k * n := by exact_mod_cast hk
  have hi := i.2
  have hj := j.2
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hk0
  exact Fin.ext (by simpa using hk')

end Published2.TorusArcs
