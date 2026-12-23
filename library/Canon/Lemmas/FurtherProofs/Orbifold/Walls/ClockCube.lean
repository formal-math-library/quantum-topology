/-
Four-orbifolds whose walls have the metrics of one clock.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockWalls
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PieceMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.CutLengths

/-!
# Clock cubes

Let the links of a cube which show the last two pictures be walls of a four-orbifold with a time,
whose metrics are those of one clock.  For given times of the changes between two links the clock
becomes later, at each link in between, by the length of the cut.  These clocks give a smooth family
of metrics on the part between the two links.

## Main definitions

* `FurtherProofs.Orbifold.IsClockCube t g q K`: the walls of one clock.
* `FurtherProofs.Orbifold.cubeClock t f q v u l`: the clocks between two links.
* `FurtherProofs.Orbifold.WallPart.HasClock X t θ G`: metrics of clocks on a part.

## Main result

* `FurtherProofs.Orbifold.IsClockCube.exists_hasClock`: the metrics of the clocks between two
  links.
-/

open scoped ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularCube
open InstantonKnot (IsWallClock Slab)

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ}
  {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))}

/-- **The walls of one clock.**  The links in `B` show the last two pictures.  They lie at the
places `q` in cylinders with the time `t`, and their walls have the metrics of the clock `g`. -/
structure IsClockCube (t : M → ℝ) (g : ℝ × ℝ → ℝ) (q : (Fin n → Fin (m + 1)) → M → ℝ)
    (K : ∀ v : B, Wall F (S v).datum r) : Prop where
  isSmoothFunction : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) t
  isWallClock : IsWallClock r g
  isLowerSet : IsLowerSet B
  le_one {v} : v ∈ B → ∀ i, (v i : ℕ) ≤ 1
  place_eq (v : B) : (K v).place = q v
  exists_isPlace (v : B) : ∃ c, F.IsPlace t (S v).datum r c (q v) ∧
    ∀ p ∈ (K v).map.source, (c.symm ((K v).map p)).2 = p.2
  core_eq (v : B) : (K v).core = {x | |q v x| ≤ r + 4 + 1 / 20}
  isClock (v : B) : T.IsClock t (fun x => t x + g (t x, q v x)) (K v).metric {x | |q v x| ≤ r + 5}
  areApart ⦃v u : B⦄ : u < v → (K v).AreApart (K u) 1 1

/-- **The clock between two links** for given times of the changes.  At each link in between it
becomes later by the length of the cut. -/
def cubeClock (t : M → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (q : (Fin n → Fin (m + 1)) → M → ℝ)
    (v u : Fin n → Fin (m + 1)) (l : Times (changes v u)) (x : M) : ℝ :=
  t x + ∑ w ∈ Finset.Ioo u v, f (cutLength (changes v w) (changes w u) l.1, t x, q w x)

/-- A metric on a part is that of the clock `θ`. -/
def WallPart.HasClock [T2Space M] [MeasurableSpace M] [BorelSpace M] {κ : Type}
    {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ} (X : WallPart w ε)
    (t θ : M → ℝ) (G : X.frame.Stretch) : Prop :=
  ∃ G' : T.Stretch, T.IsClock t θ G' univ ∧ ∀ x : X.part, G.toFun x = G'.toFun x

/-! ## Derivatives -/

/-- The derivative of a function of smooth functions along the frame. -/
private theorem frameDeriv_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {φ : M → V} {x : M}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod (𝓡 3)) φ x) (i : Fin 4) :
    T.frameDeriv i (fun y => f (φ y)) x = fderiv ℝ f (φ x) (T.frameDeriv i φ x) := by
  have h0 : (φ ∘ proj) (lift x : Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M) = φ x := congrArg φ (proj_lift x)
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 (h0 ▸ hf).hasFDerivAt).comp (lift x)
    hφ.mdifferentiableAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (lift x : Cover _ M) →L[ℝ] W =>
    L (T.cover.frame i (lift x))) h).trans ?_
  rw [h0]
  rfl

/-- The derivative of a function in a direction in which it does not change. -/
private theorem fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {p v : V} (hf : DifferentiableAt ℝ f p) (h : ∀ᶠ s in 𝓝 (0 : ℝ), f (p + s • v) = f p) :
    fderiv ℝ f p v = 0 := by
  rw [← hf.lineDeriv_eq_fderiv]
  exact (Filter.EventuallyEq.deriv_eq h).trans (deriv_const _ _)

variable {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {K : ∀ v : B, Wall F (S v).datum r} {L : Slab r}

/-- Away from a link the clock does not change derivatives. -/
private theorem fderiv_neckClock_eq_zero (hf : L.IsNeckClock g f) {a s q : ℝ}
    (hq : r + 4 + 1 / 20 < |q|) (x y : ℝ) : fderiv ℝ f (a, s, q) (0, x, y) = 0 := by
  refine fderiv_eq_zero (hf.contDiff.differentiable (by simp) _) ?_
  have h1 : Filter.Tendsto (fun z : ℝ => q + z * y) (𝓝 0) (𝓝 q) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  rcases lt_abs.1 hq with hq | hq
  · filter_upwards [h1.eventually_const_lt hq] with z hz
    show f (a + z * 0, s + z * x, q + z * y) = _
    rw [hf.eq_length hz.le, hf.eq_length hq.le, mul_zero, add_zero]
  · rw [lt_neg] at hq
    filter_upwards [h1.eventually_lt_const hq] with z hz
    show f (a + z * 0, s + z * x, q + z * y) = _
    rw [hf.eq_zero hz.le, hf.eq_zero hq.le]

section Cuts

variable {v w w' u : Fin n → Fin (m + 1)}

/-- If a cut is long, those at links which are neither before nor after it have the length zero. -/
theorem cutLength_eq_zero_of_not_le (hw : w ∈ Finset.Ioo u v) (hw' : w' ∈ Finset.Ioo u v)
    (h : ¬w ≤ w') (h' : ¬w' ≤ w) {τ : Fin n × Fin m → ℝ}
    (hτ : 2 ≤ cutLength (changes v w) (changes w u) τ) :
    cutLength (changes v w') (changes w' u) τ = 0 := by
  rw [Finset.mem_Ioo] at hw hw'
  obtain ⟨i, hi⟩ := not_forall.1 h
  obtain ⟨j, hj⟩ := not_forall.1 h'
  rw [not_le, Fin.lt_def] at hi hj
  have h1 : (w i : ℕ) ≤ v i := hw.2.le i
  have h2 : (w' j : ℕ) ≤ v j := hw'.2.le j
  have h3 : (u i : ℕ) ≤ w' i := hw'.1.le i
  have h4 : (u j : ℕ) ≤ w j := hw.1.le j
  refine cutLength_eq_zero (i := (i, ⟨w' i, by omega⟩)) (j := (j, ⟨w j, by omega⟩))
    (mem_changes.2 ⟨le_rfl, hi.trans_le h1⟩) (mem_changes.2 ⟨h4, hj⟩) ?_
  exact add_one_le_of_le_gap (hτ.trans_eq (cutLength_eq_gap (changes_nonempty hw.2)
    (changes_nonempty hw.1) (.inl hτ))) (mem_changes.2 ⟨le_rfl, hj.trans_le h2⟩)
      (mem_changes.2 ⟨h3, hi⟩)

end Cuts

namespace IsClockCube

variable {v u : B} {w : Fin n → Fin (m + 1)} (h : IsClockCube t g q K)
include h

theorem isSmoothFunction_place (hw : w ∈ B) : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) (q w) :=
  (h.exists_isPlace ⟨w, hw⟩).choose_spec.1.isSmoothFunction

theorem mem_of_mem_Ioo (hw : w ∈ Finset.Ioo u.1 v.1) : w ∈ B :=
  h.isLowerSet (Finset.mem_Ioo.1 hw).2.le v.2

variable (hf : L.IsNeckClock g f)
include hf

/-- The derivative of the clock. -/
private theorem frameDeriv_cubeClock (l : Times (changes v.1 u.1)) (x : M) (i : Fin 4) :
    T.frameDeriv i (cubeClock t f q v u l) x = T.frameDeriv i t x + ∑ w ∈ Finset.Ioo u.1 v.1,
      fderiv ℝ f (cutLength (changes v.1 w) (changes w u.1) l.1, t x, q w x)
        (0, T.frameDeriv i t x, T.frameDeriv i (q w) x) := by
  have ht := h.isSmoothFunction
  have hfd : Differentiable ℝ f := hf.contDiff.differentiable (by simp)
  have h1 {w} (hw : w ∈ Finset.Ioo u.1 v.1) (a : ℝ) :
      IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun y => (a, t y, q w y) :=
    (isSmoothFunction_const a).prodMk_space
      (ht.prodMk_space (h.isSmoothFunction_place (h.mem_of_mem_Ioo hw)))
  have h2 {w} (hw : w ∈ Finset.Ioo u.1 v.1) (a : ℝ) :
      IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun y => f (a, t y, q w y) :=
    hf.contDiff.contMDiff.comp (h1 hw a)
  have h3 {w} (hw : w ∈ Finset.Ioo u.1 v.1) (a : ℝ) :
      T.frameDeriv i (fun y => (a, t y, q w y)) x =
        (0, T.frameDeriv i t x, T.frameDeriv i (q w) x) := by
    have h4 := (h1 hw a).isDiffFunctionAt x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (T.frameDeriv_clm_apply i (.fst ℝ ℝ (ℝ × ℝ)) h4).symm.trans
        (T.frameDeriv_fun_const i a x)
    · exact (T.frameDeriv_clm_apply i (.fst ℝ ℝ ℝ ∘L .snd ℝ ℝ (ℝ × ℝ)) h4).symm
    · exact (T.frameDeriv_clm_apply i (.snd ℝ ℝ ℝ ∘L .snd ℝ ℝ (ℝ × ℝ)) h4).symm
  have h5 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun y => ∑ w ∈ Finset.Ioo u.1 v.1,
      f (cutLength (changes v.1 w) (changes w u.1) l.1, t y, q w y) :=
    contMDiff_finsetSum fun w hw => h2 hw _
  refine (T.frameDeriv_fun_add i (ht.isDiffFunctionAt x) (h5.isDiffFunctionAt x)).trans
    (congrArg _ ((T.frameDeriv_finsetSum i _ fun w hw => (h2 hw _).isDiffFunctionAt x).trans
      (Finset.sum_congr rfl fun w hw => ?_)))
  rw [frameDeriv_comp (hfd _) ((h1 hw _).isDiffFunctionAt x), h3 hw]

/-- Off the links in between the clock does not change derivatives. -/
theorem frameDeriv_cubeClock_eq {x : M} (hx : ∀ w ∈ Finset.Ioo u.1 v.1, r + 4 + 1 / 20 < |q w x|)
    (l : Times (changes v.1 u.1)) (i : Fin 4) :
    T.frameDeriv i (cubeClock t f q v u l) x = T.frameDeriv i t x := by
  rw [h.frameDeriv_cubeClock hf, Finset.sum_eq_zero fun w hw =>
    fderiv_neckClock_eq_zero hf (hx w hw) _ _, add_zero]

/-- At the links in between the clock goes forward. -/
private theorem sum_frameDeriv_pos {x : M} (hw : w ∈ Finset.Ioo u.1 v.1)
    (hx : |q w x| ≤ r + 4 + 1 / 20) (l : Times (changes v.1 u.1)) :
    0 < ∑ i, T.frameDeriv i t x * T.frameDeriv i (cubeClock t f q v u l) x := by
  have hB {w} (hw : w ∈ Finset.Ioo u.1 v.1) : w ∈ B := h.mem_of_mem_Ioo hw
  have hc {w} (hx : |q w x| ≤ r + 4 + 1 / 20) : |q w x| ≤ r + 5 := by linarith
  obtain ⟨c, hp, -⟩ := h.exists_isPlace ⟨w, hB hw⟩
  have h1 := hp.frameDeriv_time h.isSmoothFunction (hc hx)
  have h2 : ∑ i, T.frameDeriv i t x * T.frameDeriv i (cubeClock t f q v u l) x =
      T.frameDeriv 0 (cubeClock t f q v u l) x := by
    simp [h1, Pi.single_apply]
  rw [h2, h.frameDeriv_cubeClock hf, h1, Pi.single_eq_same]
  have h3 {w} (hw : w ∈ Finset.Ioo u.1 v.1) (hx : |q w x| ≤ r + 4 + 1 / 20) :
      0 < T.frameDeriv 0 (q w) x := by
    obtain ⟨c, hp, -⟩ := h.exists_isPlace ⟨w, hB hw⟩
    exact hp.frameDeriv_place_pos (hc hx)
  have hfd : Differentiable ℝ f := hf.contDiff.differentiable (by simp)
  by_cases hl : ∃ w ∈ Finset.Ioo u.1 v.1, |q w x| ≤ r + 4 + 1 / 20 ∧
      4 < cutLength (changes v.1 w) (changes w u.1) l.1
  · obtain ⟨w', hw', hx', hl⟩ := hl
    -- only the long neck counts, since the links at the same place are neither before nor after it
    have h4 {w w''} (hw : w ∈ Finset.Ioo u.1 v.1) (hw'' : w'' ∈ Finset.Ioo u.1 v.1)
        (hx : |q w x| ≤ r + 4 + 1 / 20) (hx'' : |q w'' x| ≤ r + 4 + 1 / 20) (hne : w ≠ w'') :
        ¬w ≤ w'' := fun hle => by
      have h5 := (h.areApart (v := ⟨w'', hB hw''⟩) (u := ⟨w, hB hw⟩)
        (hle.lt_of_ne hne)).disjoint_core
      rw [h.core_eq, h.core_eq] at h5
      exact disjoint_left.1 h5 hx'' hx
    rw [Finset.sum_eq_single_of_mem w' hw' fun w'' hw'' hne => ?_]
    · exact hf.pos (cutLength_nonneg _ _ _) (hp.mem_Icc (hc hx)) _ one_pos (h3 hw' hx')
    rcases le_or_gt |q w'' x| (r + 4 + 1 / 20) with hx'' | hx''
    · rw [cutLength_eq_zero_of_not_le hw' hw'' (h4 hw' hw'' hx' hx'' hne.symm)
        (h4 hw'' hw' hx'' hx' hne) (by linarith)]
      exact fderiv_eq_zero (hfd _) (.of_forall fun s => by simp [hf.zero_eq])
    · exact fderiv_neckClock_eq_zero hf hx'' _ _
  · push Not at hl
    refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun w' hw' => ?_)
    rcases le_or_gt |q w' x| (r + 4 + 1 / 20) with hx' | hx'
    · have h4 (y : ℝ) : ((0, 1, y) : ℝ × ℝ × ℝ) = (0, 1, 0) + y • (0, 0, 1) := by simp
      have h5 := hl w' hw' hx'
      rw [h4, map_add, map_smul, fderiv_eq_zero (hfd _) (.of_forall fun s => ?_), zero_add]
      · exact mul_nonneg (h3 hw' hx').le (hf.nonneg ⟨cutLength_nonneg _ _ _, h5⟩ _ _)
      · simpa using hf.congr h5
    · exact (fderiv_neckClock_eq_zero hf hx' _ _).ge

/-- The clock is a smooth function of the times of the changes and of the point. -/
theorem contMDiff_cubeClock :
    ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
      fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M =>
        cubeClock t f q v u z.1 (proj z.2) := by
  have h1 : ContMDiff (𝓘(ℝ, Times (changes v.1 u.1)).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
      fun z : Times (changes v.1 u.1) × Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M => t (proj z.2) :=
    ContMDiff.comp (g := t ∘ proj) h.isSmoothFunction contMDiff_snd
  refine h1.add (contMDiff_finsetSum fun w hw => hf.contDiff.contMDiff.comp
    (ContMDiff.prodMk_space ?_ (h1.prodMk_space (ContMDiff.comp (g := q w ∘ proj)
      (h.isSmoothFunction_place (h.mem_of_mem_Ioo hw)) contMDiff_snd))))
  exact ((contDiff_cutLength _ _).comp (Times (changes v.1 u.1)).subtypeL.contDiff).contMDiff.comp
    contMDiff_fst

/-- The metrics of the clocks between two links. -/
private theorem exists_isClock : ∃ G : Times (changes v.1 u.1) → T.Stretch,
    MetricFrame.IsSmoothFamily G ∧ ∀ l, T.IsClock t (cubeClock t f q v u l) (G l) univ := by
  refine T.exists_isClock h.isSmoothFunction (h.contMDiff_cubeClock hf) fun l x => ?_
  by_cases hx : ∃ w ∈ Finset.Ioo u.1 v.1, |q w x| ≤ r + 4 + 1 / 20
  · obtain ⟨w, hw, hx⟩ := hx
    exact .inr (h.sum_frameDeriv_pos hf hw hx l)
  · push Not at hx
    refine .inl ?_
    have h1 : ∀ᶠ z : Times (changes v.1 u.1) × M in 𝓝 (l, x), ∀ w ∈ Finset.Ioo u.1 v.1,
        r + 4 + 1 / 20 < |q w z.2| := (Finset.eventually_all _).2 fun w hw =>
      (isOpen_lt continuous_const ((h.isSmoothFunction_place
        (h.mem_of_mem_Ioo hw)).continuous.comp continuous_snd).abs).eventually_mem (x := (l, x))
          (hx w hw)
    filter_upwards [h1] with z hz i using h.frameDeriv_cubeClock_eq hf hz z.1 i

end IsClockCube

/-- **The metrics of the clocks** between two links. -/
theorem IsClockCube.exists_hasClock [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (h : IsClockCube t g q K) (hr : 0 < r) (hf : L.IsNeckClock g f) {v u : B}
    (p : Passage (K v) (K u)) :
    ∃ Q : Times (changes v.1 u.1) → p.frame.Stretch, MetricFrame.IsSmoothFamily Q ∧
      (∀ l, p.HasClock t (cubeClock t f q v u l) (Q l)) ∧
      ∀ l (x : p.part), (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (Q l).toFun x = 1 := by
  obtain ⟨G, hG, hGc⟩ := h.exists_isClock hf (v := v) (u := u)
  have hG1 (l) {x : M} (hx : ∀ w, u < w → w < v → x ∉ (K w).core) : (G l).toFun x = 1 := by
    refine (hGc l).toFun_eq_one (mem_univ x) fun i => h.frameDeriv_cubeClock_eq hf (fun w hw => ?_)
      l i
    have hw' := Finset.mem_Ioo.1 hw
    have h1 := hx ⟨w, h.mem_of_mem_Ioo hw⟩ hw'.1 hw'.2
    rwa [h.core_eq, mem_ofPred_eq, not_le] at h1
  obtain ⟨Q, hQ, hQG⟩ := p.isPiece.exists_isSmoothFamily hG
    (C := ⋃ w ∈ Ioo u v, (K w).core) ((toFinite _).isClosed_biUnion fun w _ =>
      (K w).isCompact_core.isClosed) (fun x hx k => by
      obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
      rcases k with k | k
      · have h1 := (h.areApart hw.2).le_place_of_mem_core hx
        show -1 * (K v).place x < r + 1
        linarith
      · have h1 := (h.areApart hw.1).place_le_of_mem_core hx
        show 1 * (K u).place x < r + 1
        linarith) fun l x hx => hG1 l fun w h₁ h₂ hx' => hx (mem_biUnion ⟨h₁, h₂⟩ hx')
  exact ⟨Q, hQ, fun l => ⟨G l, hGc l, hQG l⟩, fun l x hx => (hQG l x).trans (hG1 l hx)⟩

end FurtherProofs.Orbifold
