/-
Closed normal paths of triangulations by glued tetrahedra as simple closed curves in the space.
-/
import Canon.Lemmas.FurtherNotions.NormalLoops
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Normal paths as simple closed curves

Every closed normal path of a triangulation by glued tetrahedra is the record of a simple closed
curve in the space: the passages can be drawn through different points of the faces and bent at
points in general position, so that no two of them meet.

## Main results

* `FurtherNotions.isNormalPath_iff_exists_simpleLoop`
-/

open Set TuraevViro Checks.OrderedGluing

namespace FurtherNotions

/-- There is an interior point of the tetrahedron, near its centre, off any finitely many proper
subspaces. -/
theorem exists_stdSimplex_notMem {S : Set (Submodule ℝ (Fin 4 → ℝ))} (hS : S.Finite) (h : ⊤ ∉ S) :
    ∃ x ∈ stdSimplex ℝ (Fin 4), (∀ l, 0 < x l ∧ x l ≤ 1 / 2) ∧ ∀ p ∈ S, x ∉ p := by
  let U : Set (Fin 4 → ℝ) := {x | ∀ l, 0 < x l ∧ 2 * x l < ∑ i, x i}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      (isOpen_lt continuous_const (continuous_apply l)).inter
        (isOpen_lt (continuous_const.mul (continuous_apply l))
          (continuous_finsetSum _ fun i _ => continuous_apply i))
  have hne : U.Nonempty := ⟨fun _ => 1, fun l => by norm_num⟩
  have hnull : MeasureTheory.volume (⋃ p ∈ S, (p : Set (Fin 4 → ℝ))) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff hS.countable).2 fun p hp =>
      MeasureTheory.Measure.addHaar_submodule _ p fun e => h (e ▸ hp)
  obtain ⟨y, hy, hyS⟩ : ∃ y ∈ U, y ∉ ⋃ p ∈ S, (p : Set (Fin 4 → ℝ)) := by
    by_contra! hc
    exact (hU.measure_pos MeasureTheory.volume hne).ne' (MeasureTheory.measure_mono_null hc hnull)
  have hs : 0 < ∑ i, y i := Finset.sum_pos (fun i _ => (hy i).1) Finset.univ_nonempty
  refine ⟨(∑ i, y i)⁻¹ • y, ⟨fun i => ?_, ?_⟩, fun l => ⟨?_, ?_⟩, fun p hp hmem => hyS ?_⟩
  · exact mul_nonneg (inv_nonneg.2 hs.le) (hy i).1.le
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · exact mul_pos (inv_pos.2 hs) (hy l).1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hs]
    linarith [(hy l).2]
  · refine mem_biUnion hp ?_
    have := p.smul_mem (∑ i, y i) hmem
    rwa [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at this

/-- Points in general position with respect to a finite set of points: none of them lies in the
span of two points of the set, nor in the span of two such points and an earlier one. -/
theorem exists_seq_stdSimplex_notMem {E : Set (Fin 4 → ℝ)} (hE : E.Finite) :
    ∃ w : ℕ → Fin 4 → ℝ, (∀ n, w n ∈ stdSimplex ℝ (Fin 4) ∧ (∀ l, 0 < w n l ∧ w n l ≤ 1 / 2) ∧
        ∀ e ∈ E, ∀ e' ∈ E, w n ∉ Submodule.span ℝ {e, e'}) ∧
      ∀ m n, m < n → ∀ e ∈ E, ∀ e' ∈ E, w n ∉ Submodule.span ℝ {w m, e, e'} := by
  refine exists_seq_of_forall_finset_exists
    (fun x => x ∈ stdSimplex ℝ (Fin 4) ∧ (∀ l, 0 < x l ∧ x l ≤ 1 / 2) ∧
      ∀ e ∈ E, ∀ e' ∈ E, x ∉ Submodule.span ℝ {e, e'})
    (fun x y => ∀ e ∈ E, ∀ e' ∈ E, y ∉ Submodule.span ℝ {x, e, e'}) fun s _ => ?_
  classical
  let S₁ : Set (Submodule ℝ (Fin 4 → ℝ)) := (fun e : _ × _ => Submodule.span ℝ {e.1, e.2}) '' E ×ˢ E
  let S₂ : Set (Submodule ℝ (Fin 4 → ℝ)) :=
    (fun e : _ × _ × _ => Submodule.span ℝ {e.1, e.2.1, e.2.2}) '' (s : Set _) ×ˢ E ×ˢ E
  have hlt {t : Finset (Fin 4 → ℝ)} (hc : t.card ≤ 3) :
      Submodule.span ℝ (t : Set (Fin 4 → ℝ)) ≠ ⊤ := fun he => by
    have h := finrank_span_finset_le_card (R := ℝ) t
    rw [Set.finrank, he, finrank_top, Module.finrank_fin_fun] at h
    omega
  obtain ⟨y, hy, hyl, hyS⟩ := exists_stdSimplex_notMem (S := S₁ ∪ S₂)
    (((hE.prod hE).image _).union ((s.finite_toSet.prod (hE.prod hE)).image _)) (by
      rintro (⟨e, -, he⟩ | ⟨e, -, he⟩)
      · exact hlt (t := {e.1, e.2}) (Finset.card_le_two.trans (by norm_num)) (by simpa using he)
      · exact hlt (t := {e.1, e.2.1, e.2.2}) Finset.card_le_three (by simpa using he))
  exact ⟨y, ⟨hy, hyl, fun e he e' he' => hyS _ (.inl ⟨(e, e'), ⟨he, he'⟩, rfl⟩)⟩,
    fun x hx e he e' he' => hyS _ (.inr ⟨(x, e, e'), ⟨hx, he, he'⟩, rfl⟩)⟩

/-- The path from `a` to `b` that is bent at `w`. -/
def kinkedPath (a w b : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  max (1 - 2 * s) 0 • a + (1 - |2 * s - 1|) • w + max (2 * s - 1) 0 • b

variable {a w b a' w' b' : Fin 4 → ℝ} {s t : ℝ}

theorem kinkedPath_apply (l : Fin 4) : kinkedPath a w b s l =
    max (1 - 2 * s) 0 * a l + (1 - |2 * s - 1|) * w l + max (2 * s - 1) 0 * b l :=
  rfl

theorem kinkedPath_mem {C : Set (Fin 4 → ℝ)} (hC : Convex ℝ C) (ha : a ∈ C) (hw : w ∈ C)
    (hb : b ∈ C) (hs : 0 ≤ s) (hs' : s ≤ 1) : kinkedPath a w b s ∈ C := by
  rcases le_total (2 * s) 1 with h | h
  · have e : kinkedPath a w b s = (1 - 2 * s) • a + (2 * s) • w := by
      simp only [kinkedPath]
      rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      module
    rw [e]
    exact hC ha hw (by linarith) (by linarith) (by ring)
  · have e : kinkedPath a w b s = (2 - 2 * s) • w + (2 * s - 1) • b := by
      simp only [kinkedPath]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      module
    rw [e]
    exact hC hw hb (by linarith) (by linarith) (by ring)

/-- Two bent paths with bends in general position meet at most at their ends. -/
theorem kinkedPath_ne (hw : ∀ e ∈ ({a, b} : Set (Fin 4 → ℝ)), ∀ e' ∈ ({a', b'} : Set (Fin 4 → ℝ)),
    w' ∉ Submodule.span ℝ {w, e, e'}) (ht : 0 < t) (ht' : t < 1) :
    kinkedPath a w b s ≠ kinkedPath a' w' b' t := by
  intro h
  have hpos : (1 - |2 * t - 1|) ≠ 0 := by
    have : |2 * t - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨e, he, x, he'⟩ : ∃ e ∈ ({a, b} : Set (Fin 4 → ℝ)), ∃ x : ℝ,
      kinkedPath a w b s = x • e + (1 - |2 * s - 1|) • w := by
    rcases le_total (2 * s) 1 with h | h
    · refine ⟨a, .inl rfl, max (1 - 2 * s) 0, ?_⟩
      simp [kinkedPath, max_eq_right (show 2 * s - 1 ≤ 0 by linarith)]
    · refine ⟨b, .inr rfl, max (2 * s - 1) 0, ?_⟩
      simp [kinkedPath, max_eq_right (show 1 - 2 * s ≤ 0 by linarith), add_comm]
  obtain ⟨f, hf, y, hf'⟩ : ∃ e ∈ ({a', b'} : Set (Fin 4 → ℝ)), ∃ x : ℝ,
      kinkedPath a' w' b' t = x • e + (1 - |2 * t - 1|) • w' := by
    rcases le_total (2 * t) 1 with h | h
    · refine ⟨a', .inl rfl, max (1 - 2 * t) 0, ?_⟩
      simp [kinkedPath, max_eq_right (show 2 * t - 1 ≤ 0 by linarith)]
    · refine ⟨b', .inr rfl, max (2 * t - 1) 0, ?_⟩
      simp [kinkedPath, max_eq_right (show 1 - 2 * t ≤ 0 by linarith), add_comm]
  rw [he', hf'] at h
  refine hw e he f hf ?_
  have h1 : w' = (1 - |2 * t - 1|)⁻¹ • (x • e + (1 - |2 * s - 1|) • w - y • f) := by
    rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  rw [h1]
  have hmem (v : Fin 4 → ℝ) (hv : v ∈ ({w, e, f} : Set (Fin 4 → ℝ))) :
      v ∈ Submodule.span ℝ {w, e, f} := Submodule.subset_span hv
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem e (by simp))) (Submodule.smul_mem _ _ (hmem w (by simp))))
    (Submodule.smul_mem _ _ (hmem f (by simp))))

/-- A bent path from one side of a tetrahedron to another does not meet itself. -/
theorem kinkedPath_injective {i j : Fin 4} (hai : a i = 0) (hbi : b i ≠ 0) (hbj : b j = 0)
    (haj : a j ≠ 0) (hw : w ∉ Submodule.span ℝ {a, b})
    (h : kinkedPath a w b s = kinkedPath a w b t) : s = t := by
  have hω : |2 * s - 1| = |2 * t - 1| := by
    by_contra hne
    refine hw ?_
    have h0 : |2 * s - 1| - |2 * t - 1| ≠ 0 := sub_ne_zero.2 hne
    have h1 : w = (|2 * s - 1| - |2 * t - 1|)⁻¹ • ((max (1 - 2 * s) 0 - max (1 - 2 * t) 0) • a +
        (max (2 * s - 1) 0 - max (2 * t - 1) 0) • b) := by
      rw [eq_inv_smul_iff₀ h0]
      simp only [kinkedPath] at h
      linear_combination (norm := module) (-1 : ℝ) • h
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [kinkedPath_apply, hai, hbj, hω, mul_zero, zero_add, add_zero, add_right_inj,
    add_left_inj, mul_eq_mul_right_iff, hbi, haj, or_false] at hi hj
  have hs := max_zero_sub_max_neg_zero_eq_self (2 * s - 1)
  have ht := max_zero_sub_max_neg_zero_eq_self (2 * t - 1)
  rw [neg_sub] at hs ht
  linarith

theorem continuous_kinkedPath : Continuous (kinkedPath a w b) := by
  unfold kinkedPath
  fun_prop

@[simp] theorem kinkedPath_zero : kinkedPath a w b 0 = a := by
  simp [kinkedPath]

@[simp] theorem kinkedPath_one : kinkedPath a w b 1 = b := by
  simp [kinkedPath, show (2 : ℝ) - 1 = 1 by norm_num]

/-- Between its ends a bent path stays in the interior. -/
theorem kinkedPath_pos (ha : ∀ l, 0 ≤ a l) (hw : ∀ l, 0 < w l) (hb : ∀ l, 0 ≤ b l) (hs : 0 < s)
    (hs' : s < 1) (l : Fin 4) : 0 < kinkedPath a w b s l := by
  have h : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [kinkedPath_apply]
  have h₁ := mul_nonneg (le_max_right (1 - 2 * s) 0) (ha l)
  have h₂ := mul_nonneg (le_max_right (2 * s - 1) 0) (hb l)
  have h₃ := mul_pos (sub_pos.2 h) (hw l)
  linarith

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- A point of a side is glued to the point with the same coordinates in the neighbouring side. -/
theorem mk_eq_mk_of_gluingPerm {P Q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)} {j : Fin 4}
    (hP : (P.2 : Fin 4 → ℝ) j = 0) (h : Q.1 = (T.neighbourSide P.1 j).1)
    (hQ : ∀ l, (Q.2 : Fin 4 → ℝ) (T.gluingPerm P.1 j l) = (P.2 : Fin 4 → ℝ) l) :
    (Quot.mk _ P : GluedSpace T.side T.perm T.ideal) = Quot.mk _ Q := by
  obtain ⟨f, b, hf⟩ := T.exists_side_eq (P.1, j)
  obtain ⟨hf₁, rfl⟩ := Prod.ext_iff.1 hf
  replace hf₁ : P.1 = (T.side (f, b)).1 := hf₁.symm
  have hg : T.gluingPerm P.1 (T.side (f, b)).2 =
      T.gluingPerm (T.side (f, b)).1 (T.side (f, b)).2 := by rw [hf₁]
  rw [hf₁] at h
  rw [hg] at hQ
  cases b
  · rw [T.neighbourSide_side_false] at h
    rw [T.gluingPerm_side_false] at hQ
    refine Quot.sound ⟨f, hf₁, hP, h, funext fun l => ?_⟩
    rw [Function.comp_apply, ← hQ, Equiv.apply_symm_apply]
  · rw [T.neighbourSide_side_true] at h
    rw [T.gluingPerm_side_true] at hQ
    refine (Quot.sound ⟨f, h, ?_, hf₁, funext fun l => ?_⟩).symm
    · rw [← hP, ← hQ, ← T.perm_apex, Equiv.symm_apply_apply]
    · exact (hQ l).symm

/-- An interior point is glued to no other point. -/
theorem eq_of_mk_eq_of_ne_zero {P Q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (hP : ∀ l, (P.2 : Fin 4 → ℝ) l ≠ 0)
    (h : (Quot.mk _ P : GluedSpace T.side T.perm T.ideal) = Quot.mk _ Q) : P = Q := by
  have hstep (A B) (hAB : GlueStep T.side T.perm T.ideal A B) : (P = A) = (P = B) := by
    obtain ⟨f, hA, hA0, hB, hAB⟩ := hAB
    refine propext ⟨?_, ?_⟩
    · rintro rfl
      exact absurd hA0 (hP _)
    · rintro rfl
      refine absurd ?_ (hP (T.perm f (T.side (f, false)).2))
      rw [hAB, Function.comp_apply, Equiv.symm_apply_apply, hA0]
  have hS : (P = P) = (P = Q) := congrArg (Quot.lift (fun A => P = A) hstep) h
  exact hS.mp rfl

/-- The sum of the squares of the coordinates is a function on the glued space. -/
theorem sum_sq_eq_of_mk_eq {P Q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : (Quot.mk _ P : GluedSpace T.side T.perm T.ideal) = Quot.mk _ Q) :
    ∑ l, (P.2 : Fin 4 → ℝ) l ^ 2 = ∑ l, (Q.2 : Fin 4 → ℝ) l ^ 2 := by
  refine congrArg (Quot.lift (fun A : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
    ∑ l, (A.2 : Fin 4 → ℝ) l ^ 2) ?_) h
  rintro A B ⟨f, -, -, -, hAB⟩
  simp only [hAB, Function.comp_apply]
  exact (Equiv.sum_comp (T.perm f).symm fun l => (A.2 : Fin 4 → ℝ) l ^ 2).symm

/-- Every point of the circle of length `m` lies in one interval `[k, k + 1)`. -/
theorem exists_coe_eq_of_lt_one {m : ℕ} [NeZero m] (θ : AddCircle (m : ℝ)) :
    ∃ (k : Fin m) (u : unitInterval), (u : ℝ) < 1 ∧
      ((((k : ℕ) : ℝ) + u : ℝ) : AddCircle (m : ℝ)) = θ := by
  have : Fact ((0 : ℝ) < m) := ⟨Nat.cast_pos.2 (NeZero.pos m)⟩
  obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq (m : ℝ) 0).ge (mem_univ θ)
  rw [zero_add] at ht
  have h := Nat.lt_floor_add_one t
  exact ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩, ⟨t - ⌊t⌋₊, sub_nonneg.2 (Nat.floor_le ht.1),
    by linarith⟩, by linarith, by simp⟩

/-- The point of the side opposite to `π 3` with coordinate `h` at `π 0` and equal coordinates at
`π 1` and `π 2`. -/
noncomputable def passagePoint (π : Equiv.Perm (Fin 4)) (h : ℝ) : Fin 4 → ℝ :=
  ![h, (1 - h) / 2, (1 - h) / 2, 0] ∘ π.symm

theorem passagePoint_eq_zero_iff {π : Equiv.Perm (Fin 4)} {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (l : Fin 4) : passagePoint π h l = 0 ↔ l = π 3 := by
  have h2 : (1 - h) / 2 ≠ 0 := by linarith
  rw [← Equiv.symm_apply_eq, passagePoint, Function.comp_apply]
  generalize π.symm l = i
  fin_cases i <;> simp [h0.ne', h2]

/-- The points of the tetrahedron with no coordinate beyond `1 / 2`. -/
def halfSimplex : Set (Fin 4 → ℝ) :=
  stdSimplex ℝ (Fin 4) ∩ Iic fun _ => 1 / 2

theorem convex_halfSimplex : Convex ℝ halfSimplex :=
  (convex_stdSimplex ℝ (Fin 4)).inter (convex_Iic _)

theorem comp_mem_halfSimplex {x : Fin 4 → ℝ} (hx : x ∈ halfSimplex) (σ : Equiv.Perm (Fin 4)) :
    x ∘ σ ∈ halfSimplex :=
  ⟨⟨fun l => hx.1.1 (σ l), (Equiv.sum_comp σ x).trans hx.1.2⟩, fun l => hx.2 (σ l)⟩

theorem passagePoint_mem {π : Equiv.Perm (Fin 4)} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    passagePoint π h ∈ halfSimplex := by
  refine comp_mem_halfSimplex ⟨⟨fun l => ?_, ?_⟩, fun l => ?_⟩ π.symm
  · fin_cases l <;> simp <;> linarith
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    ring
  · fin_cases l <;> simp <;> linarith

theorem sum_sq_passagePoint (π : Equiv.Perm (Fin 4)) (h : ℝ) :
    ∑ l, passagePoint π h l ^ 2 = h ^ 2 + (1 - h) ^ 2 / 2 := by
  refine (Equiv.sum_comp π.symm fun l => ![h, (1 - h) / 2, (1 - h) / 2, 0] l ^ 2).trans ?_
  simp [Fin.sum_univ_four]
  ring

/-- **Normal paths are simple closed curves.** A record of passages is a closed normal path exactly
when it is the record of a simple closed curve in the triangulated space that meets no vertex and no
edge and crosses every triangle that it meets. -/
theorem isNormalPath_iff_exists_simpleLoop {m : ℕ} (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) :
    IsNormalPath T γ ↔ ∃ p, IsNormalLoop T γ p ∧ Function.Injective p := by
  refine ⟨fun h => ?_, fun ⟨p, hp, _⟩ => (isNormalPath_iff_exists_loop γ).2 ⟨p, hp⟩⟩
  -- different points on the triangles that are crossed
  let H (k : Fin (m + 1)) : ℝ := 1 / 3 + 1 / (6 * ((k : ℕ) + 1))
  have hH (k) : 1 / 3 < H k ∧ H k ≤ 1 / 2 := by
    have h1 : (0 : ℝ) < 1 / (6 * ((k : ℕ) + 1)) := by positivity
    have h2 : (1 : ℝ) / (6 * ((k : ℕ) + 1)) ≤ 1 / 6 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith [(k : ℕ).cast_nonneg (α := ℝ)]
    constructor <;> simp only [H] <;> linarith
  have hHinj {k l} (hkl : H k ^ 2 + (1 - H k) ^ 2 / 2 = H l ^ 2 + (1 - H l) ^ 2 / 2) : k = l := by
    have h1 : H k = H l := by
      have h2 : (H k - H l) * (3 * (H k + H l) / 2 - 1) = 0 := by linear_combination hkl
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith [(hH k).1, (hH l).1]
    simp only [H, add_right_inj, one_div, inv_inj, mul_eq_mul_left_iff, add_left_inj,
      Nat.cast_inj] at h1
    exact Fin.ext (h1.resolve_right (by norm_num))
  let b (k : Fin (m + 1)) : Fin 4 → ℝ := passagePoint (γ k).2 (H k)
  let g (k : Fin (m + 1)) : Equiv.Perm (Fin 4) := T.gluingPerm (γ k).1 ((γ k).2 3)
  let a (k : Fin (m + 1)) : Fin 4 → ℝ := b (k - 1) ∘ (g (k - 1)).symm
  have hb (k l) : b k l = 0 ↔ l = (γ k).2 3 :=
    passagePoint_eq_zero_iff (by linarith [(hH k).1]) (by linarith [(hH k).2]) l
  have hg (k) : g (k - 1) ((γ (k - 1)).2 3) = (γ k).2 2 := by
    have h1 := congrArg Prod.snd (h (k - 1))
    rw [sub_add_cancel] at h1
    rw [T.gluingPerm_apply_self, ← h1]
  have ha (k l) : a k l = 0 ↔ l = (γ k).2 2 := by
    rw [← hg, ← Equiv.symm_apply_eq]
    exact hb _ _
  have hbm (k) : b k ∈ halfSimplex := passagePoint_mem (by linarith [(hH k).1]) (hH k).2
  have ham (k) : a k ∈ halfSimplex := comp_mem_halfSimplex (hbm _) _
  -- bends in general position
  obtain ⟨w, hw, hw'⟩ := exists_seq_stdSimplex_notMem ((finite_range a).union (finite_range b))
  have haE (k) : a k ∈ range a ∪ range b := .inl ⟨k, rfl⟩
  have hbE (k) : b k ∈ range a ∪ range b := .inr ⟨k, rfl⟩
  have hm (k : Fin (m + 1)) (s : unitInterval) : kinkedPath (a k) (w k) (b k) s ∈ halfSimplex :=
    kinkedPath_mem convex_halfSimplex (ham k) ⟨(hw k).1, fun l => ((hw k).2.1 l).2⟩ (hbm k)
      s.2.1 s.2.2
  have hT (k : Fin (m + 1)) (s : unitInterval) :
      kinkedPath (a k) (w k) (b k) s ∈ truncatedTetrahedron (T.ideal (γ k).1) :=
    ⟨(hm k s).1, fun l _ => ((hm k s).2 l).trans (by norm_num)⟩
  let P (k : Fin (m + 1)) (s : unitInterval) : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) :=
    ⟨(γ k).1, kinkedPath (a k) (w k) (b k) s, hT k s⟩
  have hpos (k : Fin (m + 1)) {s : unitInterval} (h0 : s ≠ 0) (h1 : s ≠ 1) (l : Fin 4) :
      (P k s).2.1 l ≠ 0 :=
    (kinkedPath_pos (ham k).1.1 (fun l => ((hw k).2.1 l).1) (hbm k).1.1
      (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1) l).ne'
  have hjoin (k) : (Quot.mk _ (P k 1) : GluedSpace T.side T.perm T.ideal) =
      Quot.mk _ (P (k + 1) 0) := by
    refine mk_eq_mk_of_gluingPerm (j := (γ k).2 3) ?_ (congrArg Prod.fst (h k)) fun l => ?_
    · simp [P, hb]
    · simp [P, a, g]
  obtain ⟨p, hp⟩ := exists_loop (m := m + 1) (fun k => ⟨fun s => T.homeo (Quot.mk _ (P k s)),
    T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      (Continuous.subtype_mk (continuous_kinkedPath.comp continuous_subtype_val) _)))⟩)
    fun k => congrArg T.homeo (hjoin k)
  refine ⟨p, fun k => ⟨⟨⟨fun s => ⟨kinkedPath (a k) (w k) (b k) s, (hm k s).1⟩,
    Continuous.subtype_mk (continuous_kinkedPath.comp continuous_subtype_val) _⟩,
    ⟨fun l => ?_, fun l => ?_, fun s h0 h1 l => hpos k h0 h1 l⟩, hT k, hp k⟩, fun e =>
      T.neighbourSide_ne _ _ ((h k).symm.trans e)⟩, fun θ θ' e => ?_⟩
  · exact (Eq.congr_left (congrFun kinkedPath_zero l)).trans (ha k l)
  · exact (Eq.congr_left (congrFun kinkedPath_one l)).trans (hb k l)
  -- the curve is simple
  obtain ⟨k, s, hs, rfl⟩ := exists_coe_eq_of_lt_one (m := m + 1) θ
  obtain ⟨l, t, ht, rfl⟩ := exists_coe_eq_of_lt_one (m := m + 1) θ'
  rw [hp, hp] at e
  replace e : (Quot.mk _ (P k s) : GluedSpace T.side T.perm T.ideal) = Quot.mk _ (P l t) :=
    T.homeo.injective e
  have hval {k l : Fin (m + 1)} {s t : unitInterval} (hs : (s : ℝ) < 1) (h0 : s ≠ 0)
      (e : (Quot.mk _ (P k s) : GluedSpace T.side T.perm T.ideal) = Quot.mk _ (P l t)) :
      kinkedPath (a k) (w k) (b k) s = kinkedPath (a l) (w l) (b l) t ∧ t ≠ 0 := by
    have h1 : s ≠ 1 := unitInterval.lt_one_iff_ne_one.1 hs
    have h2 : kinkedPath (a k) (w k) (b k) s = kinkedPath (a l) (w l) (b l) t :=
      congrArg (fun A => (A.2 : Fin 4 → ℝ)) (eq_of_mk_eq_of_ne_zero (hpos k h0 h1) e)
    refine ⟨h2, ?_⟩
    rintro rfl
    refine hpos k h0 h1 ((γ l).2 2) ((congrFun h2 _).trans ?_)
    simp [ha]
  have key {k l : Fin (m + 1)} {s t : unitInterval} (ht : (t : ℝ) < 1) (h0 : t ≠ 0)
      (e : kinkedPath (a k) (w k) (b k) s = kinkedPath (a l) (w l) (b l) t) : ¬ (k : ℕ) < l := by
    intro hkl
    refine kinkedPath_ne (fun x hx y hy => hw' k l hkl x ?_ y ?_)
      (unitInterval.pos_iff_ne_zero.2 h0) ht e
    · rcases hx with rfl | rfl
      exacts [haE k, hbE k]
    · rcases hy with rfl | rfl
      exacts [haE l, hbE l]
  by_cases h0 : s = 0
  · by_cases h0' : t = 0
    · subst h0 h0'
      have h1 := sum_sq_eq_of_mk_eq e
      have h2 (k) : ∑ l, ((P k 0).2 : Fin 4 → ℝ) l ^ 2 =
          H (k - 1) ^ 2 + (1 - H (k - 1)) ^ 2 / 2 := by
        rw [← sum_sq_passagePoint (γ (k - 1)).2]
        simp only [P, Set.Icc.coe_zero, kinkedPath_zero]
        exact Equiv.sum_comp (g (k - 1)).symm fun l => b (k - 1) l ^ 2
      rw [h2, h2] at h1
      rw [sub_left_injective (hHinj h1)]
    · exact absurd h0 (hval ht h0' e.symm).2
  · obtain ⟨h1, h0'⟩ := hval hs h0 e
    obtain rfl : k = l := Fin.ext (le_antisymm (not_lt.1 (key hs h0 h1.symm))
      (not_lt.1 (key ht h0' h1)))
    have h2 : (s : ℝ) = t := kinkedPath_injective (i := (γ k).2 2) (j := (γ k).2 3) ((ha k _).2 rfl)
      (by simp [hb]) ((hb k _).2 rfl) (by simp [ha]) ((hw k).2.2 _ (haE k) _ (hbE k)) h1
    rw [h2]

end FurtherNotions
