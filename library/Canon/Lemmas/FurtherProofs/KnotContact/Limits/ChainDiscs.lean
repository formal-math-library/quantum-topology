/-
The discs of a chain, with their punctures in order, and their edges.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SplitEdges
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# The discs of a chain

The discs of a chain have their punctures in the order of those of the sequence, and the next disc
hangs at the last one.  Their boundary values are limits of those of the sequence.

## Main results

* `KnotContact.Compactness.ChainLimit.isEndDisc_snoc`, `…isEndDisc_last`: the discs.
* `KnotContact.Compactness.ChainLimit.tendsto_edge`: their boundary values.
* `KnotContact.Compactness.ChainLimit.tendsto_puncture`: the punctures of the next disc.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness.ChainLimit

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k m q : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- The punctures of a disc of a chain are in the order of those of the sequence. -/
theorem point_lt_point (s : ChainLimit 𝒯 L R V m T a u c e) (ha : ∀ n, StrictMono (a n))
    {j j' : Fin k} (hj : s.level j = s.level j') (h : j < j') : s.point j < s.point j' := by
  have h1 := (s.tendstoChain.tendsto (s.level j')).tendsto_point
  refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' (h1 (.inl ⟨j, hj⟩)) (h1 (.inl ⟨j', rfl⟩))
    fun n => ?_) fun h2 => ?_
  · have h2 := (s.tendstoChain.pos.1 n (s.level j')).1
    have h3 := (ha (s.index n) h).le
    dsimp
    gcongr
  · have h3 := (s.isEndDisc (s.level j')).1 (a₁ := .inl ⟨j, hj⟩) (a₂ := .inl ⟨j', rfl⟩) h2
    exact h.ne (congrArg Subtype.val (Sum.inl_injective h3))

/-- **A disc of a chain**, with the puncture at which the next one hangs at the end. -/
theorem isEndDisc_snoc (s : ChainLimit 𝒯 L R V m T a u c e) (ha : ∀ n, StrictMono (a n))
    (l : Fin m) (σ : Fin q ≃o {j // s.level j = l.castSucc}) :
    StrictMono (Fin.snoc (fun i => s.point (σ i)) (s.joint l) : Fin (q + 1) → ℝ) ∧
      IsEndDisc (s.target l.castSucc) L R V
        (Fin.snoc (fun i => s.point (σ i)) (s.joint l) : Fin (q + 1) → ℝ)
        ((Fin.cons c s.chord : Fin (m + 1) → ι) l.castSucc)
        (Fin.snoc (fun i => e (σ i)) (s.chord l) : Fin (q + 1) → ι) (s.map l.castSucc) := by
  constructor
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact absurd hij (Fin.le_last j).not_gt
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using s.point_lt _ _ (σ i).2
      | cast j =>
        simpa using s.point_lt_point ha ((σ i).2.trans (σ j).2.symm)
          (σ.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij))
  · let ψ : Fin (q + 1) → {j // s.level j = l.castSucc} ⊕ {i : Fin m // i.castSucc = l.castSucc} :=
      Fin.snoc (fun i => .inl (σ i)) (.inr ⟨l, rfl⟩)
    have hψ : Function.Bijective ψ := by
      refine ⟨Fin.snoc_injective_of_injective (Sum.inl_injective.comp σ.injective) (by simp), ?_⟩
      rintro (j | ⟨i, hi⟩)
      · exact ⟨(σ.symm j).castSucc, by simp [ψ]⟩
      · obtain rfl := Fin.castSucc_injective _ hi
        exact ⟨Fin.last q, by simp [ψ]⟩
    convert (s.isEndDisc l.castSucc).comp_equiv (.ofBijective ψ hψ) using 1
    all_goals exact funext (Fin.lastCases (by simp [ψ]) fun i => by simp [ψ])

/-- **The last disc of a chain.** -/
theorem isEndDisc_last (s : ChainLimit 𝒯 L R V m T a u c e) (ha : ∀ n, StrictMono (a n))
    (σ : Fin q ≃o {j // s.level j = Fin.last m}) :
    StrictMono (fun i => s.point (σ i)) ∧ IsEndDisc (s.target (Fin.last m)) L R V
      (fun i => s.point (σ i)) ((Fin.cons c s.chord : Fin (m + 1) → ι) (Fin.last m))
      (fun i => e (σ i)) (s.map (Fin.last m)) := by
  have : IsEmpty {i : Fin m // i.castSucc = Fin.last m} := ⟨fun i => i.1.castSucc_lt_last.ne i.2⟩
  exact ⟨fun i j hij => s.point_lt_point ha ((σ i).2.trans (σ j).2.symm) (σ.strictMono hij),
    (s.isEndDisc (Fin.last m)).comp_equiv (σ.toEquiv.trans (.symm (.sumEmpty _ _)))⟩

/-- The places of all later discs tend to the puncture at which the next one hangs. -/
theorem tendsto_place (s : ChainLimit 𝒯 L R V m T a u c e) (l : Fin m) {l' : Fin (m + 1)}
    (h : l.castSucc < l') :
    Tendsto (fun n => (s.place n l' - s.place n l.castSucc) / s.unit n l.castSucc) atTop
      (𝓝 (s.joint l)) ∧ Tendsto (fun n => s.unit n l' / s.unit n l.castSucc) atTop (𝓝 0) := by
  have hpos := fun n l => (s.tendstoChain.pos.1 n l).1.ne'
  have hnext (i : Fin m) := (s.tendstoChain.tendsto i.castSucc).tendsto_point (.inr ⟨i, rfl⟩)
  induction l' using Fin.induction with
  | zero => exact absurd h (Fin.zero_le _).not_gt
  | succ i ih =>
    obtain hi | hi := (Fin.le_castSucc_iff.2 h).eq_or_lt
    · obtain rfl := Fin.castSucc_injective _ hi
      exact ⟨hnext l, s.tendsto_unit_div l⟩
    · obtain ⟨h1, h2⟩ := ih hi
      have h3 := ((hnext i).mul h2).add h1
      have h4 := (s.tendsto_unit_div i).mul h2
      simp only [mul_zero, zero_add, Sum.elim_inr] at h3 h4
      refine ⟨h3.congr fun n => ?_, h4.congr fun n => div_mul_div_cancel₀ (hpos n _)⟩
      have h5 := hpos n i.castSucc
      have h6 := hpos n l.castSucc
      field_simp
      ring

/-- **The punctures of all later discs** tend to the puncture at which the next one hangs. -/
theorem tendsto_puncture (s : ChainLimit 𝒯 L R V m T a u c e) {l : Fin m} {j : Fin k}
    (hj : l.castSucc < s.level j) :
    Tendsto (fun n => (a (s.index n) j - s.place n l.castSucc) / s.unit n l.castSucc) atTop
      (𝓝 (s.joint l)) := by
  obtain ⟨h1, h2⟩ := s.tendsto_place l hj
  have h3 := (((s.tendstoChain.tendsto (s.level j)).tendsto_point (.inl ⟨j, rfl⟩)).mul h2).add h1
  simp only [mul_zero, zero_add, Sum.elim_inl] at h3
  refine h3.congr fun n => ?_
  have h4 := (s.tendstoChain.pos.1 n (s.level j)).1.ne'
  have h5 := (s.tendstoChain.pos.1 n l.castSucc).1.ne'
  field_simp
  ring

/-- **The boundary values** of the discs of a chain. -/
theorem tendsto_edge (s : ChainLimit 𝒯 L R V m T a u c e) {l : Fin (m + 1)} {x : ℝ}
    (hx : ∀ j, s.level j = l → x ≠ s.point j) (hx' : ∀ i : Fin m, i.castSucc = l → x ≠ s.joint i) :
    (s.map l x).2 ≠ 0 ∧ (∀ᶠ n in atTop, ∀ j, s.place n l + s.unit n l * x ≠ a (s.index n) j) ∧
      Tendsto (fun n => scaleFibre (s.factor n l)
        (u (s.index n) (s.place n l + s.unit n l * x : ℝ))) atTop (𝓝 (s.map l x)) := by
  have hpos := fun n l => (s.tendstoChain.pos.1 n l).1
  have hU : (x : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hne {y : ℝ} (h : x ≠ y) : 0 < ‖(x - y : ℂ)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h1 => h (Complex.ofReal_injective h1))
  have hw : (s.map l x).2 ≠ 0 := (s.isEndDisc l).continuousOn.2 x hU fun i h => by
    obtain ⟨j, hj⟩ | ⟨i, hi⟩ := i
    · exact hx j hj (Complex.ofReal_injective h)
    · exact hx' i hi (Complex.ofReal_injective h)
  have hj : ∀ᶠ n in atTop, ∀ j, s.place n l + s.unit n l * x ≠ a (s.index n) j := by
    refine eventually_all.2 fun j => ?_
    obtain h1 | h1 | h1 := lt_trichotomy l (s.level j)
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last _)).ne
      filter_upwards [(s.tendsto_puncture h1).eventually_ne (hx' i rfl).symm] with n h2 h3
      exact h2 (by rw [← h3, add_sub_cancel_left, mul_div_cancel_left₀ _ (hpos n _).ne'])
    · have h2 := (s.tendstoChain.tendsto l).tendsto_point (.inl ⟨j, h1.symm⟩)
      filter_upwards [h2.eventually_ne (hx j h1.symm).symm] with n h2 h3
      refine h2 ?_
      rw [Sum.elim_inl, ← h3, add_sub_cancel_left, mul_div_cancel_left₀ _ (hpos n _).ne']
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last _)).ne
      obtain ⟨h2, h3⟩ := s.tendsto_place i (hi ▸ h1)
      have h4 := h2.add (h3.mul_const x)
      rw [zero_mul, add_zero] at h4
      have h5 := (s.tendstoChain.tendsto i.castSucc).tendsto_point (.inl ⟨j, hi.symm⟩)
      filter_upwards [h5.eventually_lt h4 (s.point_lt i j hi.symm)] with n h6 h7
      refine h6.ne ?_
      have := (hpos n i.castSucc).ne'
      rw [Sum.elim_inl, ← h7]
      field_simp
      ring
  refine ⟨hw, hj, tendsto_of_relDist_right hw ?_⟩
  have h1 := (s.tendstoChain.tendsto l).tendsto_relDist (z := fun _ => (x : ℂ)) le_rfl
    (fun i => ?_) ?_
  · simpa using h1
  · obtain ⟨j, hj⟩ | ⟨i, hi⟩ := i
    · exact ⟨_, hne (hx j hj), .of_forall fun _ => le_rfl⟩
    · exact ⟨_, hne (hx' i hi), .of_forall fun _ => le_rfl⟩
  · have h1 : ∀ᶠ n in atTop, ∀ i : Fin m, i.succ = l → s.unit n l * ‖(x : ℂ)‖ ≤ s.radius n i := by
      refine eventually_all.2 fun i => eventually_imp_distrib_left.2 ?_
      rintro rfl
      filter_upwards [(s.tendstoChain.tendsto_radius i).2.eventually_ge_atTop ‖(x : ℂ)‖] with n hn
      rwa [le_div_iff₀' (hpos n _)] at hn
    have h2 : ∀ᶠ n in atTop, ∀ i : Fin m, i.castSucc = l →
        s.radius n i ≤ ‖(s.place n l + s.unit n l * x - s.place n i.succ : ℂ)‖ := by
      refine eventually_all.2 fun i => eventually_imp_distrib_left.2 ?_
      rintro rfl
      have h3 := ((s.tendsto_place i i.castSucc_lt_succ).1.const_sub x).abs
      filter_upwards [(s.tendstoChain.tendsto_radius i).1.eventually_lt h3
        (abs_pos.2 (sub_ne_zero.2 (hx' i rfl)))] with n hn
      rw [div_lt_iff₀ (hpos n _), ← abs_of_pos (hpos n i.castSucc), ← abs_mul] at hn
      refine hn.le.trans_eq ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hpos n i.castSucc)]
      congr 1
      have := (hpos n i.castSucc).ne'
      field_simp
      ring
    filter_upwards [hj, h1, h2] with n hj h1 h2
    exact ⟨hU, fun j h => hj j (by exact_mod_cast h), h1, h2⟩

/-- **A disc of a chain with a second positive puncture** is one, too, if the next disc hangs over a
cylinder of negative action and has the second positive puncture of the sequence beneath it. -/
theorem isDoubleDisc {ι : Type} {V : Cylinders ι} {K : SpaceKnot} {p : Space} {b : ℕ → Fin k → ℝ}
    {b' : ℕ → ℝ} {c f : ι} {e : Fin k → ι}
    (hu : ∀ n, IsDoubleDisc K p (T n) L R V (b n) (b' n) c e f (u n))
    (s : ChainLimit 𝒯 L R V m T (fun n => Fin.snoc (b n) (b' n)) u c (Fin.snoc e f)) (l : Fin m)
    (hl : l.castSucc < s.level (Fin.last k)) (hneg : V.action (s.chord l) < 0)
    (σ : Fin q ≃o {j // s.level j = l.castSucc}) :
    IsDoubleDisc K p (s.target l.castSucc) L R V (fun i => s.point (σ i)) (s.joint l)
      ((Fin.cons c s.chord : Fin (m + 1) → ι) l.castSucc)
      (fun i => (Fin.snoc e f : Fin (k + 1) → ι) (σ i)) (s.chord l) (s.map l.castSucc) := by
  obtain ⟨h1, h2⟩ := s.isEndDisc_snoc (fun n => (hu n).1) l σ
  have hedge {x : ℝ} (hx : ∀ i, x ≠ (Fin.snoc (fun i => s.point (σ i)) (s.joint l) :
      Fin (q + 1) → ℝ) i) := s.tendsto_edge (l := l.castSucc) (x := x)
    (fun j hj => by simpa using hx (σ.symm ⟨j, hj⟩).castSucc)
    (fun i hi => by simpa [Fin.castSucc_injective _ hi] using hx (Fin.last q))
  have hpos := fun n => s.tendstoChain.pos.1 n l.castSucc
  refine ⟨h1, h2, by simpa using hneg, fun i hi => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Fin.snoc_castSucc]
    exact (hu 0).2.2.action_pos _ fun h => hl.ne ((σ i).2.symm.trans (congrArg s.level h))
  · obtain ⟨h3, h4, h5⟩ := hedge hx'
    have hL := isLagrangianCone_fibreCone p
    refine hL.mem_of_mem_closure _ (mem_closure_of_tendsto h5 ?_) h3
    rw [Fin.snoc_last] at hx
    filter_upwards [h4, (s.tendsto_puncture hl).eventually_lt_const hx] with n h4 h6
    refine hL.scale_mem _ ((hu _).2.2.right _ ?_ h4) _ (hpos n).2
    rw [div_lt_iff₀' (hpos n).1] at h6
    linarith
  · obtain ⟨h3, h4, h5⟩ := hedge hx'
    have hL := isLagrangianCone_conormalCone K
    refine hL.mem_of_mem_closure _ (mem_closure_of_tendsto h5 ?_) h3
    rw [Fin.snoc_last] at hx
    filter_upwards [h4, (s.tendsto_puncture hl).eventually_const_lt hx] with n h4 h6
    refine hL.scale_mem _ ((hu _).2.2.left _ ?_ h4) _ (hpos n).2
    rw [lt_div_iff₀' (hpos n).1] at h6
    linarith

/-- **Discs that converge to a chain are near it in all coordinates**: the discs of the chain may be
changed by symmetries, and the scalings of the sequence by others with the right limits. -/
theorem eventually_isNearMap_move (s : ChainLimit 𝒯 L R V m T a u c e) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {D : Fin (m + 1) → HalfMap} {g : Fin (m + 1) → SL(2, ℝ)}
    {r : Fin (m + 1) → ℝ} (hr : ∀ l, r l ≠ 0)
    (hD : ∀ l, ∀ z : ℍ, D l z = scaleFibre (r l) (s.map l (g l • z : ℍ)))
    {f : ℕ → Fin (m + 1) → ℝ} (hf : ∀ l, Tendsto (fun n => f n l / s.factor n l) atTop (𝓝 (r l)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ h : Fin (m + 1) → SL(2, ℝ), (∀ l, h l 1 0 = 0 ∧
      IsNearMap ε (HalfMap.move (h l * g l) (f n l) (U (s.index n))) (D l)) ∧
        ∀ l : Fin m, IsNearBoundary δ (((h l.castSucc)⁻¹ * h l.succ) • I) (s.joint l : ℝ) := by
  let D₀ l := HalfMap.move (g l)⁻¹ (r l)⁻¹ (D l)
  have hD₀ l : HalfMap.move (g l) (r l) (D₀ l) = D l := by
    rw [HalfMap.move_move, inv_mul_cancel, mul_inv_cancel₀ (hr l), HalfMap.move_one]
  have hD₀' l (z : ℍ) : D₀ l z = s.map l z := by
    change scaleFibre (r l)⁻¹ (D l ((g l)⁻¹ • z)) = _
    rw [hD, smul_inv_smul, scaleFibre_scaleFibre, inv_mul_cancel₀ (hr l)]
    simp [scaleFibre]
  choose η hη hηD using fun l => exists_isNearMap_move (D₀ l) (g l) (r l) hε
  obtain ⟨η₀, hη₀, hη₀'⟩ : ∃ η₀ > 0, η₀ ≤ δ ∧ ∀ l, η₀ ≤ η l := by
    refine ⟨min δ (Finset.univ.inf' Finset.univ_nonempty η), ?_, min_le_left _ _, fun l =>
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ l))⟩
    simp [hδ, hη]
  filter_upwards [s.eventually_isNearMap hU hD₀' hη₀, eventually_all.2 fun l =>
    (hf l).eventually (Metric.ball_mem_nhds _ (hη l))] with n ⟨h, h1, h2⟩ h3
  refine ⟨h, fun l => ⟨(h1 l).1, ?_⟩, fun l => (h2 l).1.mono hη₀ hη₀'.1⟩
  have h4 := hηD l _ _ ((h1 l).2.mono hη₀ (hη₀'.2 l)) (h3 l)
  rwa [hD₀, HalfMap.move_move, div_mul_cancel₀ _ (s.tendstoChain.pos.1 n l).2.ne'] at h4

end KnotContact.Compactness.ChainLimit
