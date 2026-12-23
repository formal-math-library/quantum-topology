/-
Compatible homotopies of collapsed simplices to a point.
-/
import Canon.Lemmas.Geometry.Manifold.SimplexCollapse
import Mathlib.Algebra.BigOperators.Fin

/-!
# Compatible homotopies of collapsed simplices to a point

Let `N` be a manifold in which every map that is smooth near a compact subset of a vector space of
dimension at most three extends smoothly.  Then the collapsed simplices of dimension at most two
have homotopies to a constant that restrict on each face to the homotopy of the face, read through
one more collapse and a change of parameter that is constant near the ends.  For a simplex of
dimension three these give a smooth map of the whole affine space that is the collapsed simplex
near the standard simplex and constant far from it.

## Main definitions

* `Manifold.HasSmoothExtensions`: the extension property of `N`.

## Main results

* `Manifold.HasSmoothExtensions.exists_path`: it makes `N` path connected.
* `Manifold.exists_collapseHomotopies`: the homotopies in dimensions zero, one and two.
* `Manifold.exists_flattened`: the flattened extension of a three-simplex.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]

variable (J N) in
/-- Maps that are smooth near a compact subset of a vector space of dimension at most three agree
there with maps that are smooth everywhere. The compact subset is arbitrary, so this is a strong
condition on `N`, which most manifolds do not meet: `N` is path connected, and maps near a circle or
a sphere extend over the ball. Total spaces of universal bundles meet it. -/
def HasSmoothExtensions : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    Module.finrank ℝ X ≤ 3 → ∀ W K : Set X, IsOpen W → IsCompact K → K ⊆ W →
      ∀ g : X → N, ContMDiffOn 𝓘(ℝ, X) J ∞ g W →
        ∃ f : X → N, ContMDiff 𝓘(ℝ, X) J ∞ f ∧ ∀ x ∈ K, f x = g x

/-- A manifold with smooth extensions is path connected, through smooth paths. -/
theorem HasSmoothExtensions.exists_path (h : HasSmoothExtensions J N) (a b : N) :
    ∃ f : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) J ∞ f ∧ f 0 = a ∧ f 1 = b := by
  obtain ⟨f, hf, hfg⟩ := h ℝ (by simp) {t | t ≠ 1 / 2} {0, 1} isOpen_ne
    (Set.toFinite _).isCompact (by rintro t (rfl | rfl) <;> norm_num)
    (fun t => if t < 1 / 2 then a else b) fun t ht => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      obtain hlt | hgt := lt_or_gt_of_ne (show t ≠ 1 / 2 from ht)
      · exact (contMDiffAt_const (c := a)).congr_of_eventuallyEq <| by
          filter_upwards [Iio_mem_nhds hlt] with r hr using if_pos hr
      · exact (contMDiffAt_const (c := b)).congr_of_eventuallyEq <| by
          filter_upwards [Ioi_mem_nhds hgt] with r hr using if_neg (not_lt.2 (le_of_lt hr))
  exact ⟨f, hf, by simp [hfg 0], by rw [hfg 1 (by simp), if_neg (by norm_num)]⟩

/-- The change of parameter, `0` up to `1/4` and `1` from `3/4` on. -/
def homotopyTime (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1 / 2)

/-- The change of parameter is smooth. -/
theorem contDiff_homotopyTime : ContDiff ℝ ∞ homotopyTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The change of parameter vanishes up to `1/4`. -/
theorem homotopyTime_of_le {t : ℝ} (h : t ≤ 1 / 4) : homotopyTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The change of parameter is one from `3/4` on. -/
theorem homotopyTime_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : homotopyTime t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The change of parameter takes its values in the unit interval. -/
theorem homotopyTime_mem (t : ℝ) : homotopyTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Homotopies of the simplices of dimension `k`, in barycentric coordinates, from the simplices
collapsed `k + 1` times to a constant. -/
structure IsCollapseHomotopy (e₀ : N) {k : ℕ}
    (h : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N) : Prop where
  /-- The homotopy of each simplex is smooth. -/
  smooth : ∀ σ, ContMDiff 𝓘(ℝ, ℝ × (Fin k → ℝ)) J ∞ fun q : ℝ × (Fin k → ℝ) =>
    h σ q.1 (barycentric q.2)
  /-- It starts at the collapsed simplex. -/
  start : ∀ σ (u : stdSimplex ℝ (Fin (k + 1))), h σ 0 u.1 = σ.1 (faceCollapseIter k u.1)
  /-- It ends at the constant. -/
  finish : ∀ σ (u : stdSimplex ℝ (Fin (k + 1))), h σ 1 u.1 = e₀

/-- The homotopies `h` restrict on the faces to the homotopies `h'`. -/
def RestrictsTo {k : ℕ} (h : SmoothSimplex J N (k + 1) → ℝ → (Fin (k + 2) → ℝ) → N)
    (h' : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N) : Prop :=
  ∀ (σ : SmoothSimplex J N (k + 1)) (i : Fin (k + 2)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    ∀ u : stdSimplex ℝ (Fin (k + 1)), h σ t (stdSimplex.map i.succAbove u).1 =
      h' (σ.comap i.succAbove) (homotopyTime t) (faceCollapse u.1).1

/-- The value that the homotopies `h'` of the faces prescribe near the face opposite `i`. -/
def facePiece {k : ℕ} (h' : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N)
    (σ : SmoothSimplex J N (k + 1)) (i : Fin (k + 2)) (t : ℝ) (y : Fin (k + 2) → ℝ) : N :=
  h' (σ.comap i.succAbove) (homotopyTime t) (faceCollapse (y ∘ i.succAbove)).1

section FacePiece

variable {e₀ : N} {k : ℕ} {h' : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N}

/-- A point near a face keeps a large coordinate on the face. -/
theorem hasLargeCoord_comp_succAbove {y : Fin (k + 2) → ℝ} (hk : k ≤ 2) (hy : ∑ i, y i = 1)
    {i : Fin (k + 2)} (hi : y i ≤ 1 / 8) : HasLargeCoord (y ∘ i.succAbove) := by
  obtain ⟨l, hl⟩ := hasLargeCoord_of_sum (by omega) hy
  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun h => by
    rw [h] at hl
    linarith
  exact ⟨l', hl⟩

/-- The prescribed value is smooth near the face. -/
theorem IsCollapseHomotopy.contMDiffAt_facePiece (hh : IsCollapseHomotopy e₀ h')
    (σ : SmoothSimplex J N (k + 1)) {i : Fin (k + 2)} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : X → ℝ} (hτ : ContDiff ℝ ∞ τ) {Y : X → Fin (k + 2) → ℝ}
    (hY : ContDiff ℝ ∞ Y) {x : X} (hx : HasLargeCoord (Y x ∘ i.succAbove)) :
    ContMDiffAt 𝓘(ℝ, X) J ∞ (fun x => facePiece h' σ i (τ x) (Y x)) x := by
  have hp : ContDiffAt ℝ ∞ (fun x => (homotopyTime (τ x),
      Fin.tail (faceCollapse (Y x ∘ i.succAbove)).1)) x := by
    refine (contDiff_homotopyTime.comp hτ).contDiffAt.prodMk (contDiffAt_pi.2 fun j => ?_)
    refine contDiffAt_pi.1 (ContDiffAt.comp (f := fun x => Y x ∘ i.succAbove)
      (g := fun z => (faceCollapse z).1) x (contDiffAt_faceCollapse hx) ?_) j.succ
    exact contDiffAt_pi.2 fun l => (contDiff_pi.1 hY _).contDiffAt
  refine (((hh.smooth (σ.comap i.succAbove)) _).comp x hp.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  show h' _ _ (faceCollapse (Y z ∘ i.succAbove)).1 =
    h' _ _ (barycentric (Fin.tail (faceCollapse (Y z ∘ i.succAbove)).1))
  rw [barycentric_tail (faceCollapse (Y z ∘ i.succAbove)).2.2]

/-- Up to the time `1/4` the prescribed value is the collapsed simplex. -/
theorem IsCollapseHomotopy.facePiece_of_time_le (hh : IsCollapseHomotopy e₀ h') (hk : k ≤ 2)
    (σ : SmoothSimplex J N (k + 1)) {i : Fin (k + 2)} {t : ℝ} (ht : t ≤ 1 / 4)
    {y : Fin (k + 2) → ℝ} (hy : HasLargeCoord y) (hi : y i ≤ 1 / 8) :
    facePiece h' σ i t y = σ.1 (faceCollapseIter (k + 1) y) := by
  rw [facePiece, homotopyTime_of_le ht, hh.start, faceCollapseIter_eq_map_of_le hk hy hi]
  rfl

/-- From the time `3/4` on the prescribed value is the constant. -/
theorem IsCollapseHomotopy.facePiece_of_le_time (hh : IsCollapseHomotopy e₀ h')
    (σ : SmoothSimplex J N (k + 1)) (i : Fin (k + 2)) {t : ℝ} (ht : 3 / 4 ≤ t)
    (y : Fin (k + 2) → ℝ) : facePiece h' σ i t y = e₀ := by
  rw [facePiece, homotopyTime_of_ge ht, hh.finish]

end FacePiece

/-- The two ways of omitting two vertices agree. -/
theorem succAbove_comp_succAbove_eq {n : ℕ} {i j : Fin (n + 3)} {j' i' : Fin (n + 2)}
    (hj : i.succAbove j' = j) (hi : j.succAbove i' = i) :
    i.succAbove ∘ j'.succAbove = j.succAbove ∘ i'.succAbove := by
  subst hj
  refine funext fun l => Fin.ext ?_
  have h := congrArg Fin.val hi
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at h ⊢
  split_ifs at h ⊢ <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Near two faces at once the prescribed values agree. -/
theorem RestrictsTo.facePiece_eq {k : ℕ}
    {h' : SmoothSimplex J N (k + 1) → ℝ → (Fin (k + 2) → ℝ) → N}
    {h'' : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N} (hr : RestrictsTo h' h'')
    (hk : k ≤ 1) (σ : SmoothSimplex J N (k + 2)) {i j : Fin (k + 3)} (t : ℝ)
    {y : Fin (k + 3) → ℝ} (hy : ∑ l, y l = 1) (hi : y i ≤ 1 / 8) (hj : y j ≤ 1 / 8) :
    facePiece h' σ i t y = facePiece h' σ j t y := by
  obtain rfl | hij := eq_or_ne i j
  · rfl
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  have key : ∀ {a b : Fin (k + 3)} {b' : Fin (k + 2)}, y a ≤ 1 / 8 → a.succAbove b' = b →
      y b ≤ 1 / 8 → facePiece h' σ a t y =
        h'' ((σ.comap a.succAbove).comap b'.succAbove) (homotopyTime (homotopyTime t))
          (faceCollapse (faceCollapse (y ∘ (a.succAbove ∘ b'.succAbove))).1).1 := by
    intro a b b' ha hb' hb
    subst hb'
    rw [facePiece, faceCollapse_eq_map_of_le (hasLargeCoord_comp_succAbove (by omega) hy ha)
      (show (y ∘ a.succAbove) b' ≤ 1 / 8 from hb)]
    exact hr _ b' _ (homotopyTime_mem t) _
  rw [key hi hj' hj, key hj hi' hi, SmoothSimplex.comap_comap, SmoothSimplex.comap_comap,
    succAbove_comp_succAbove_eq hj' hi']

/-- The homotopies in dimension zero: paths to the constant. -/
theorem exists_collapseHomotopy_zero (hext : HasSmoothExtensions J N) (e₀ : N) :
    ∃ h : SmoothSimplex J N 0 → ℝ → (Fin 1 → ℝ) → N, IsCollapseHomotopy e₀ h := by
  choose f hf hf0 hf1 using fun σ : SmoothSimplex J N 0 =>
    hext.exists_path (σ.1 (stdSimplex.vertex 0)) e₀
  refine ⟨fun σ t _ => f σ t, fun σ => (hf σ).comp contDiff_fst.contMDiff,
    fun σ u => (hf0 σ).trans ?_, fun σ u => hf1 σ⟩
  have : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  exact congrArg σ.1 (Subsingleton.elim _ _)

open Classical in
/-- Homotopies of the faces that agree where two of them are prescribed extend one dimension
higher. -/
theorem exists_collapseHomotopy_succ (hext : HasSmoothExtensions J N) {e₀ : N} {k : ℕ}
    (hk : k ≤ 1) {h' : SmoothSimplex J N k → ℝ → (Fin (k + 1) → ℝ) → N}
    (hh : IsCollapseHomotopy e₀ h')
    (hpair : ∀ (σ : SmoothSimplex J N (k + 1)) (i j : Fin (k + 2)) (t : ℝ)
      (y : Fin (k + 2) → ℝ), ∑ l, y l = 1 → y i ≤ 1 / 8 → y j ≤ 1 / 8 →
      facePiece h' σ i t y = facePiece h' σ j t y) :
    ∃ h : SmoothSimplex J N (k + 1) → ℝ → (Fin (k + 2) → ℝ) → N,
      IsCollapseHomotopy e₀ h ∧ RestrictsTo h h' := by
  let b : ℝ × (Fin (k + 1) → ℝ) → Fin (k + 2) → ℝ := fun q => barycentric q.2
  have hb : ContDiff ℝ ∞ b := (contDiff_barycentric _).comp contDiff_snd
  have hbc : ∀ i, Continuous fun q => b q i := fun i => (contDiff_pi.1 hb i).continuous
  let g : SmoothSimplex J N (k + 1) → ℝ × (Fin (k + 1) → ℝ) → N := fun σ q =>
    if q.1 < 1 / 4 then σ.1 (faceCollapseIter (k + 1) (b q))
    else if 3 / 4 < q.1 then e₀
    else if h : ∃ i, b q i < 1 / 8 then facePiece h' σ h.choose q.1 (b q) else e₀
  have hgi : ∀ σ q i, b q i < 1 / 8 → g σ q = facePiece h' σ i q.1 (b q) := by
    intro σ q i hi
    have hl : HasLargeCoord (b q) := hasLargeCoord_of_sum (by omega) (sum_barycentric q.2)
    show (if _ then _ else _) = _
    split_ifs with h0 h1 h2
    · exact (hh.facePiece_of_time_le (by omega) σ h0.le hl hi.le).symm
    · exact (hh.facePiece_of_le_time σ i h1.le _).symm
    · exact hpair σ _ i q.1 _ (sum_barycentric q.2) h2.choose_spec.le hi.le
    · exact absurd ⟨i, hi⟩ h2
  let W : Set (ℝ × (Fin (k + 1) → ℝ)) :=
    {q | q.1 < 1 / 4} ∪ {q | 3 / 4 < q.1} ∪ ⋃ i, {q | b q i < 1 / 8}
  have hWo : IsOpen W := ((isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)).union
    (isOpen_iUnion fun i => isOpen_lt (hbc i) continuous_const)
  let K : Set (ℝ × (Fin (k + 1) → ℝ)) := (Icc 0 1 ×ˢ affineSimplex (k + 1)) ∩
    ({q | q.1 = 0} ∪ {q | q.1 = 1} ∪ ⋃ i, {q | b q i = 0})
  have hKc : IsCompact K := (isCompact_Icc.prod (AffineSimplex.isCompact _)).inter_right
    (((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)).union
      (isClosed_iUnion_of_finite fun i => isClosed_eq (hbc i) continuous_const))
  have hKW : K ⊆ W := by
    rintro q ⟨-, (h | h) | h⟩
    · exact Or.inl (Or.inl (show q.1 < 1 / 4 by rw [show q.1 = 0 from h]; norm_num))
    · exact Or.inl (Or.inr (show 3 / 4 < q.1 by rw [show q.1 = 1 from h]; norm_num))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, show b q i < 1 / 8 by
        rw [show b q i = 0 from hi]; norm_num⟩)
  have hgW : ∀ σ, ContMDiffOn 𝓘(ℝ, ℝ × (Fin (k + 1) → ℝ)) J ∞ (g σ) W := by
    intro σ q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain (h | h) | h := hq
    · have hc := ((σ.contMDiff_faceCollapseIter (by omega) (k + 1)).comp
        (contDiff_snd (𝕜 := ℝ) (n := ∞)).contMDiff) q
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with r hr
      exact if_pos hr
    · refine (contMDiffAt_const (c := e₀)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with r hr
      have hr' : 3 / 4 < r.1 := hr
      show (if _ then _ else _) = e₀
      rw [if_neg (by linarith), if_pos hr']
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine (hh.contMDiffAt_facePiece σ contDiff_fst hb
        (hasLargeCoord_comp_succAbove (by omega) (sum_barycentric q.2)
          (le_of_lt hi))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (hbc i) continuous_const).mem_nhds hi] with r hr
      exact hgi σ r i hr
  choose f hf hfK using fun σ => hext (ℝ × (Fin (k + 1) → ℝ))
    (by simp [Module.finrank_prod]; omega) W K hWo hKc hKW (g σ) (hgW σ)
  have hmem : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ u : stdSimplex ℝ (Fin (k + 2)),
      (t, Fin.tail u.1) ∈ Icc (0 : ℝ) 1 ×ˢ affineSimplex (k + 1) ∧
        b (t, Fin.tail u.1) = u.1 := fun t ht u =>
    ⟨⟨ht, mem_affineSimplex_iff_barycentric.2 (by rw [barycentric_tail u.2.2]; exact u.2)⟩,
      barycentric_tail u.2.2⟩
  refine ⟨fun σ t y => f σ (t, Fin.tail y), ⟨fun σ => ?_, fun σ u => ?_, fun σ u => ?_⟩,
    fun σ i t ht u => ?_⟩
  · refine (hf σ).congr fun q => ?_
    simp [barycentric]
  · obtain ⟨hm, hbu⟩ := hmem 0 ⟨le_rfl, zero_le_one⟩ u
    rw [hfK σ _ ⟨hm, Or.inl (Or.inl rfl)⟩]
    show (if _ then _ else _) = _
    rw [if_pos (by norm_num), hbu]
  · obtain ⟨hm, -⟩ := hmem 1 ⟨zero_le_one, le_rfl⟩ u
    rw [hfK σ _ ⟨hm, Or.inl (Or.inr rfl)⟩]
    show (if _ then _ else _) = _
    rw [if_neg (by norm_num), if_pos (by norm_num)]
  · obtain ⟨hm, hbu⟩ := hmem t ht (stdSimplex.map i.succAbove u)
    have h0 : b (t, Fin.tail (stdSimplex.map i.succAbove u).1) i = 0 := by
      rw [hbu, map_succAbove_apply_self]
    show f σ (t, Fin.tail (stdSimplex.map i.succAbove u).1) = _
    rw [hfK σ _ ⟨hm, Or.inr (mem_iUnion.2 ⟨i, h0⟩)⟩, hgi σ _ i (by rw [h0]; norm_num),
      facePiece, hbu]
    exact congrArg (fun z => h' _ _ (faceCollapse z).1) (funext fun j => map_succAbove_apply i u j)

/-- **Compatible homotopies of the collapsed simplices** of dimension at most two to a
constant. -/
theorem exists_collapseHomotopies (hext : HasSmoothExtensions J N) (e₀ : N) :
    ∃ (h₁ : SmoothSimplex J N 1 → ℝ → (Fin 2 → ℝ) → N)
      (h₂ : SmoothSimplex J N 2 → ℝ → (Fin 3 → ℝ) → N),
      IsCollapseHomotopy e₀ h₂ ∧ RestrictsTo h₂ h₁ := by
  obtain ⟨h₀, hh₀⟩ := exists_collapseHomotopy_zero hext e₀
  obtain ⟨h₁, hh₁, hr₁⟩ := exists_collapseHomotopy_succ hext (Nat.zero_le 1) hh₀
    fun σ i j t y hy hi hj => by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      have : y i + y j = 1 := by
        rw [← hy, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j
        all_goals first | exact absurd rfl hij | (simp [add_comm])
      linarith
  obtain ⟨h₂, hh₂, hr₂⟩ := exists_collapseHomotopy_succ hext le_rfl hh₁
    fun σ i j t y hy hi hj => hr₁.facePiece_eq (Nat.zero_le 1) σ t hy hi hj
  exact ⟨h₁, h₂, hh₂, hr₂⟩

/-- The cut-off in one coordinate, `0` up to `-1` and `1` from `-1/8` on. -/
def coordCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (8 / 7 * (r + 1))

/-- The time at which the flattened extension is read at a point with coordinates `y`. -/
def cutoffTime {k : ℕ} (y : Fin (k + 1) → ℝ) : ℝ :=
  1 - ∏ j, coordCutoff (y j)

/-- The time is smooth. -/
theorem contDiff_cutoffTime (k : ℕ) : ContDiff ℝ ∞ (cutoffTime (k := k)) :=
  contDiff_const.sub (contDiff_prod fun j _ =>
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((contDiff_apply ℝ ℝ j).add contDiff_const))))

/-- **The flattened extension of a three-simplex**: a smooth map of affine space that is the
collapsed simplex on the standard simplex, is given near and beyond a face by the homotopy of the
face, and is constant far away. -/
theorem exists_flattened {e₀ : N}
    {h₁ : SmoothSimplex J N 1 → ℝ → (Fin 2 → ℝ) → N}
    {h₂ : SmoothSimplex J N 2 → ℝ → (Fin 3 → ℝ) → N}
    (hh : IsCollapseHomotopy e₀ h₂) (hr : RestrictsTo h₂ h₁) (σ : SmoothSimplex J N 3) :
    ∃ F : (Fin 3 → ℝ) → N, ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ F ∧
      (∀ u : stdSimplex ℝ (Fin 4), F (Fin.tail u.1) = σ.1 (faceCollapseIter 3 u.1)) ∧
      (∀ v i, barycentric v i < 1 / 8 →
        F v = facePiece h₂ σ i (cutoffTime (barycentric v)) (barycentric v)) ∧
      ∀ v, 5 < ‖v‖ → F v = e₀ := by
  classical
  let b := barycentric (k := 3)
  have hbc : ∀ i, Continuous fun v => b v i := fun i =>
    (contDiff_pi.1 (contDiff_barycentric 3) i).continuous
  have hneg : ∀ {v : Fin 3 → ℝ}, ¬ (∀ j, -(1 / 8) < b v j) → ∃ i, b v i < 1 / 8 := fun h => by
    obtain ⟨j, hj⟩ := not_forall.1 h
    exact ⟨j, by linarith [not_lt.1 hj]⟩
  let F : (Fin 3 → ℝ) → N := fun v =>
    if h : ∀ j, -(1 / 8) < b v j then σ.1 (faceCollapseIter 3 (b v))
    else facePiece h₂ σ (hneg h).choose (cutoffTime (b v)) (b v)
  have hzero : ∀ {v : Fin 3 → ℝ}, (∀ j, -(1 / 8) < b v j) → cutoffTime (b v) = 0 := fun {v} h => by
    have h1 : ∏ j, coordCutoff (b v j) = 1 := Finset.prod_eq_one fun j _ =>
      Real.smoothTransition.one_of_one_le (by linarith [h j])
    show 1 - ∏ j, coordCutoff (b v j) = 0
    rw [h1, sub_self]
  have hFi : ∀ v i, b v i < 1 / 8 → F v = facePiece h₂ σ i (cutoffTime (b v)) (b v) := by
    intro v i hi
    have hs := sum_barycentric v
    show dite _ _ _ = _
    split_ifs with h
    · exact (hh.facePiece_of_time_le le_rfl σ (by rw [hzero h]; norm_num)
        (hasLargeCoord_of_sum le_rfl hs) hi.le).symm
    · exact hr.facePiece_eq le_rfl σ _ hs (hneg h).choose_spec.le hi.le
  refine ⟨F, fun v => ?_, fun u => ?_, hFi, fun v hv => ?_⟩
  · by_cases h : ∀ j, -(1 / 8) < b v j
    · refine (σ.contMDiff_faceCollapseIter le_rfl 3 v).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_iInter_of_finite fun j =>
        isOpen_lt continuous_const (hbc j)).mem_nhds (mem_iInter.2 h)] with w hw
      exact dif_pos (mem_iInter.1 hw)
    · obtain ⟨i, hi⟩ := hneg h
      refine (hh.contMDiffAt_facePiece σ ((contDiff_cutoffTime 3).comp
        (contDiff_barycentric 3)) (contDiff_barycentric 3)
        (hasLargeCoord_comp_succAbove le_rfl (sum_barycentric v) hi.le)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (hbc i) continuous_const).mem_nhds hi] with w hw
      exact hFi w i hw
  · have hb : b (Fin.tail u.1) = u.1 := barycentric_tail u.2.2
    show dite _ _ _ = _
    rw [dif_pos fun j => by rw [hb]; linarith [u.2.1 j], hb]
  · obtain ⟨j, hj⟩ : ∃ j, b v j ≤ -1 := by
      by_contra h
      simp only [not_exists, not_le] at h
      refine absurd hv (not_lt.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l => ?_))
      have h0 := h 0
      have h1 := h (0 : Fin 3).succ
      have h2 := h (1 : Fin 3).succ
      have h3 := h (2 : Fin 3).succ
      simp only [b, barycentric, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three] at h0 h1 h2 h3
      rw [Real.norm_eq_abs, abs_le]
      fin_cases l <;> refine ⟨?_, ?_⟩ <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> linarith
    have ht : cutoffTime (b v) = 1 := by
      rw [cutoffTime, Finset.prod_eq_zero (Finset.mem_univ j)
        (Real.smoothTransition.zero_of_nonpos (by linarith)), sub_zero]
    rw [hFi v j (by linarith), ht]
    exact hh.facePiece_of_le_time σ j (by norm_num) _

end Manifold
