import Canon.Braid.PlaneBraid
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Topology.ConfigurationSpace.Maps

/-!
# Isotopic motions of points and homotopic geometric braids

`Braid.MotionIsotopic f g` says that two families of moving points of the plane, which start at
`0, …, n - 1` and rest from some time on, can be deformed into each other with fixed ends.
`Braid.PlaneBraid.Homotopic` says the same of geometric braids, subsets of `ℂ × [0, 1]` with the
ends `1, …, n`. For motions that end at `0, …, n - 1` the two agree. For motions with any ends, the
first notion is the homotopy of paths in the space of configurations of `n` points.

## Main results

* `Published2.Links.MotionIsotopy.motionIsotopic_iff_homotopic`: the two notions agree.
* `Published2.Links.MotionIsotopy.motionIsotopic_iff_exists_homotopic_motionPath`: motions with any
  ends.
-/

open Function Set unitInterval

namespace Published2.Links.MotionIsotopy

open Braid (MotionIsotopic IsStrandFamily PlaneBraid braidEnds strandGraph)
open Braid.PlaneBraid (Homotopic ofStrands)

variable {n : ℕ} {f g : Fin n → ℝ → ℂ} {T M : ℝ}

/-- A continuous family of points with ends among `1, …, n` is constant. -/
theorem eq_of_range_eq_braidEnds {u : Fin n → I → ℂ} (hu : ∀ i, Continuous (u i))
    (hr : ∀ s, range (fun i => u i s) = braidEnds n) (i : Fin n) (s s' : I) : u i s = u i s' :=
  (isPreconnected_univ (α := I)).constant_of_mapsTo (T := braidEnds n)
    (finite_range _).isDiscrete (hu i).continuousOn (fun x _ => hr x ▸ ⟨i, rfl⟩)
    (mem_univ _) (mem_univ _)

/-- A motion of points that starts at `0, …, n - 1` and rests from the time `T` on is continuous and
keeps the points apart at all times if it does so up to the time `T`. -/
theorem isStrandFamily_rescale (hT : 0 < T)
    (hf : IsStrandFamily fun k (s : I) => f k (T * s) + 1) (hf0 : ∀ k t, t ≤ 0 → f k t = (k : ℕ))
    (hf1 : ∀ k t, T ≤ t → f k t = f k T) :
    (∀ k, Continuous (f k)) ∧ ∀ t, Injective fun k => f k t := by
  have key : ∀ k t, f k t = (f k (T * (projIcc (0 : ℝ) 1 zero_le_one (t / T) : ℝ)) + 1) - 1 := by
    intro k t
    rw [add_sub_cancel_right]
    rcases le_total t 0 with h0 | h0
    · rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg h0 hT.le), hf0 k t h0]
      simp [hf0 k 0 le_rfl]
    · rcases le_total T t with h1 | h1
      · rw [projIcc_of_right_le _ ((one_le_div hT).2 h1), hf1 k t h1, mul_one]
      · rw [projIcc_of_mem _ ⟨div_nonneg h0 hT.le, (div_le_one hT).2 h1⟩, mul_div_cancel₀ _ hT.ne']
  refine ⟨fun k => ?_, fun t j k h => ?_⟩
  · rw [show f k = _ from funext (key k)]
    exact ((hf.continuous k).comp (continuous_projIcc.comp (continuous_id.div_const T))).sub
      continuous_const
  · refine hf.injective (projIcc (0 : ℝ) 1 zero_le_one (t / T)) ?_
    simp only at h
    rw [key j, key k] at h
    exact sub_left_injective h

/-- The points run through the same geometric braid, up to a homotopy, when the time of rest at the
end becomes longer. -/
theorem exists_homotopic_of_le (hT : 0 < T) (hTM : T ≤ M)
    (hf : IsStrandFamily fun k (s : I) => f k (T * s) + 1) (hf0 : ∀ k t, t ≤ 0 → f k t = (k : ℕ))
    (hf1 : ∀ k t, T ≤ t → f k t = f k T) :
    ∃ h : IsStrandFamily fun k (s : I) => f k (M * s) + 1,
      Homotopic (ofStrands hf) (ofStrands h) := by
  obtain ⟨hc, hi⟩ := isStrandFamily_rescale hT hf hf0 hf1
  have key : ∀ N, T ≤ N → IsStrandFamily fun k (s : I) => f k (N * s) + 1 := fun N hN =>
    ⟨fun k => ((hc k).comp (by fun_prop)).add continuous_const,
      fun t j k h => hi _ (add_left_injective 1 h),
      by simpa using hf.range_zero,
      by simpa [hf1 _ N hN] using hf.range_one⟩
  refine ⟨key M hTM, fun k p => f k ((T + p.1 * (M - T)) * p.2) + 1,
    fun k => ((hc k).comp (by fun_prop)).add continuous_const,
    fun s => key (T + s * (M - T)) ?_, ?_, ?_⟩
  · have := mul_nonneg s.2.1 (sub_nonneg.2 hTM)
    linarith
  · simp [ofStrands]
  · simp [ofStrands]

/-- **Isotopy of motions is homotopy of geometric braids.** Let `f` and `g` be two families of `n`
moving points of the plane that are at `0, …, n - 1` up to the time `0`, rest from the time `T` on
and fill `0, …, n - 1` then, and are distinct at all times. They are isotopic in the sense of
`Braid.MotionIsotopic` exactly when the geometric braids that they run through from the time `0` to
the time `T`, moved by one to have the ends `1, …, n`, are homotopic in the sense of
`Braid.PlaneBraid.Homotopic`. -/
theorem motionIsotopic_iff_homotopic (hT : 0 < T)
    (hf : IsStrandFamily fun k (s : I) => f k (T * s) + 1)
    (hf0 : ∀ k t, t ≤ 0 → f k t = (k : ℕ)) (hf1 : ∀ k t, T ≤ t → f k t = f k T)
    (hg : IsStrandFamily fun k (s : I) => g k (T * s) + 1)
    (hg0 : ∀ k t, t ≤ 0 → g k t = (k : ℕ)) (hg1 : ∀ k t, T ≤ t → g k t = g k T) :
    MotionIsotopic f g ↔ Homotopic (ofStrands hf) (ofStrands hg) := by
  constructor
  · rintro ⟨T', H, -, hc, h0, h1, htop, hbot, hinj⟩
    obtain ⟨hf', hff'⟩ := exists_homotopic_of_le hT (le_max_left T T') hf hf0 hf1
    obtain ⟨hg', hgg'⟩ := exists_homotopic_of_le hT (le_max_left T T') hg hg0 hg1
    refine hff'.trans (Homotopic.trans ?_ hgg'.symm)
    refine ⟨fun k p => H p.1 k (max T T' * p.2) + 1,
      fun k => ((hc k).comp (by fun_prop : Continuous fun p : I × I =>
        ((p.1 : ℝ), max T T' * (p.2 : ℝ)))).add continuous_const, fun s => ⟨fun k => ?_,
        fun t j k h => hinj s s.2.1 s.2.2 _ (add_left_injective 1 h), ?_, ?_⟩, ?_, ?_⟩
    · exact ((hc k).comp (by fun_prop : Continuous fun t : I =>
        ((s : ℝ), max T T' * (t : ℝ)))).add continuous_const
    · simp [htop s s.2.1 s.2.2 _ 0 le_rfl, braidEnds]
    · have : ∀ k, H s k (max T T') = f k (max T T') := fun k => by
        rw [hbot s s.2.1 s.2.2 k _ (le_max_right _ _), ← h0 k (max T T'),
          hbot 0 le_rfl zero_le_one k _ (le_max_right _ _)]
      simpa [this] using hf'.range_one
    · simp [h0, ofStrands]
    · simp [h1, ofStrands]
  · rintro ⟨G, hc, hG, h0, h1⟩
    obtain ⟨e, he⟩ := Braid.PlaneBraid.exists_perm_of_strandGraph_eq hf (hG 0) h0.symm
    obtain ⟨e', he'⟩ := Braid.PlaneBraid.exists_perm_of_strandGraph_eq hg (hG 1) h1.symm
    have hzero := eq_of_range_eq_braidEnds (u := fun i s => G i (s, 0))
      (fun i => (hc i).comp (by fun_prop)) fun s => (hG s).range_zero
    have hone := eq_of_range_eq_braidEnds (u := fun i s => G i (s, 1))
      (fun i => (hc i).comp (by fun_prop)) fun s => (hG s).range_one
    have hstart : ∀ k, G (e k) (0, 0) = (k : ℕ) + 1 := fun k => by
      rw [← congrFun (he k) 0]
      simp [hf0]
    obtain rfl : e' = e := by
      ext k
      refine congrArg Fin.val ((hG 0).injective 0 ?_)
      simp only
      rw [hstart k, hzero (e' k) 0 1, ← congrFun (he' k) 0]
      simp [hg0]
    have hP : ∀ {t : ℝ}, t ≤ 0 → projIcc (0 : ℝ) 1 zero_le_one (t / T) = 0 := fun h =>
      projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg h hT.le)
    have hQ : ∀ {t : ℝ}, T ≤ t → projIcc (0 : ℝ) 1 zero_le_one (t / T) = 1 := fun h =>
      projIcc_of_right_le _ ((one_le_div hT).2 h)
    have key : ∀ {h : Fin n → ℝ → ℂ} (_ : ∀ k t, t ≤ 0 → h k t = (k : ℕ))
        (_ : ∀ k t, T ≤ t → h k t = h k T) (k : Fin n) (t : ℝ),
        h k (T * (projIcc (0 : ℝ) 1 zero_le_one (t / T) : ℝ)) = h k t := by
      intro h h0 h1 k t
      rcases le_total t 0 with ht | ht
      · rw [hP ht, h0 k t ht]
        simp [h0]
      · rcases le_total T t with ht' | ht'
        · rw [hQ ht', h1 k t ht']
          simp
        · rw [projIcc_of_mem _ ⟨div_nonneg ht hT.le, (div_le_one hT).2 ht'⟩,
            mul_div_cancel₀ _ hT.ne']
    refine ⟨T, fun v k t =>
        G (e' k) (projIcc 0 1 zero_le_one v, projIcc 0 1 zero_le_one (t / T)) - 1, hT.le,
      fun k => ?_, fun k t => ?_, fun k t => ?_, fun v hv0 hv1 k t ht => ?_,
      fun v hv0 hv1 k t ht => ?_, fun v hv0 hv1 t j k h => ?_⟩
    · exact ((hc _).comp ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp (continuous_snd.div_const T)))).sub continuous_const
    · simp only [projIcc_left]
      rw [← key hf0 hf1 k t, sub_eq_iff_eq_add]
      exact (congrFun (he k) _).symm
    · simp only [projIcc_right]
      rw [← key hg0 hg1 k t, sub_eq_iff_eq_add]
      exact (congrFun (he' k) _).symm
    · simp only [hP ht]
      rw [hzero _ _ 0, hstart, add_sub_cancel_right]
    · simp only [hQ ht]
      rw [hone _ _ 0, sub_eq_iff_eq_add, ← congrFun (he k) 1]
      simp
    · exact e'.injective ((hG _).injective _ (sub_left_injective h))

/-- The path of configurations of moving points, from the time `0` to the time `T`. -/
def motionPath (hc : ∀ k, Continuous (f k)) (hi : ∀ t, Injective fun k => f k t) (T : ℝ) :
    Path (X := TopCat.configurationSpace (Fin n) ℂ) ⟨fun k => f k 0, hi 0⟩
      ⟨fun k => f k T, hi T⟩ where
  toFun s := ⟨fun k => f k (T * s), hi _⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k => (hc k).comp (by fun_prop))
  source' := Subtype.ext (funext fun k => congrArg (f k) (mul_zero T))
  target' := Subtype.ext (funext fun k => congrArg (f k) (mul_one T))

/-- A family of moving points with fixed ends is a homotopy of paths of configurations. -/
theorem homotopic_of_family {x y : TopCat.configurationSpace (Fin n) ℂ} {p q : Path x y}
    {G : Fin n → I × I → ℂ} (hc : ∀ k, Continuous (G k)) (hi : ∀ z, Injective fun k => G k z)
    (hp : ∀ k s, (p s).1 k = G k (0, s)) (hq : ∀ k s, (q s).1 k = G k (1, s))
    (hx : ∀ k v, G k (v, 0) = x.1 k) (hy : ∀ k v, G k (v, 1) = y.1 k) : p.Homotopic q :=
  ⟨{  toFun := fun z => ⟨fun k => G k z, hi z⟩
      continuous_toFun := continuous_induced_rng.2 (continuous_pi hc)
      map_zero_left := fun s => Subtype.ext (funext fun k => (hp k s).symm)
      map_one_left := fun s => Subtype.ext (funext fun k => (hq k s).symm)
      prop' := by
        rintro v s (rfl | rfl)
        · exact Subtype.ext (funext fun k => (hx k v).trans (by simp))
        · exact Subtype.ext (funext fun k => (hy k v).trans (by simp)) }⟩

/-- **Isotopy of motions is homotopy of paths of configurations.** Let `f` and `g` be two families
of `n` moving points of the plane that are at `0, …, n - 1` up to the time `0`, rest from the time
`T` on and are distinct at all times. They are isotopic in the sense of `Braid.MotionIsotopic`
exactly when they end at the same points and their paths of configurations are homotopic. -/
theorem motionIsotopic_iff_exists_homotopic_motionPath (hT : 0 < T) (hf : ∀ k, Continuous (f k))
    (hfi : ∀ t, Injective fun k => f k t) (hf0 : ∀ k t, t ≤ 0 → f k t = (k : ℕ))
    (hf1 : ∀ k t, T ≤ t → f k t = f k T) (hg : ∀ k, Continuous (g k))
    (hgi : ∀ t, Injective fun k => g k t) (hg0 : ∀ k t, t ≤ 0 → g k t = (k : ℕ))
    (hg1 : ∀ k t, T ≤ t → g k t = g k T) :
    MotionIsotopic f g ↔ ∃ h : ∀ k, f k T = g k T, (motionPath hf hfi T).Homotopic
      ((motionPath hg hgi T).cast (Subtype.ext (funext fun k => by simp [hf0, hg0]))
        (Subtype.ext (funext h))) := by
  constructor
  · rintro ⟨T', H, hT', hc, h0, h1, htop, hbot, hinj⟩
    set M := max T T'
    have hM : ∀ v ∈ Icc (0 : ℝ) 1, ∀ k, H v k M = f k T := fun v hv k => by
      rw [hbot v hv.1 hv.2 k M (le_max_right _ _), ← hbot 0 le_rfl zero_le_one k M
        (le_max_right _ _), h0, hf1 k _ (le_max_left _ _)]
    have h : ∀ k, f k T = g k T := fun k => by
      rw [← hM 1 ⟨zero_le_one, le_rfl⟩ k, h1, hg1 k _ (le_max_left _ _)]
    -- the time of rest at the end may be longer
    have key : ∀ {u : Fin n → ℝ → ℂ} (_ : ∀ k, Continuous (u k)) (_ : ∀ t, Injective fun k => u k t)
        (_ : ∀ k t, T ≤ t → u k t = u k T) {x y : TopCat.configurationSpace (Fin n) ℂ}
        {p q : Path x y},
        (∀ k s, (p s).1 k = u k (T * s)) → (∀ k s, (q s).1 k = u k (M * s)) → p.Homotopic q := by
      intro u hu hui hu1 x y p q hp hq
      refine homotopic_of_family (G := fun k z => u k ((T + z.1 * (M - T)) * z.2))
        (fun k => (hu k).comp (by fun_prop)) (fun z => hui _) (fun k s => by simp [hp])
        (fun k s => by simp [hq]) (fun k v => ?_) fun k v => ?_
      · rw [← p.source, hp]
        simp
      · have : 0 ≤ (v : ℝ) * (M - T) := mul_nonneg v.2.1 (sub_nonneg.2 (le_max_left _ _))
        rw [← p.target, hp]
        simp [hu1 k (T + v * (M - T)) (by linarith)]
    refine ⟨h, (key hf hfi hf1 (q := (motionPath hf hfi M).cast rfl
      (Subtype.ext (funext fun k => (hf1 k M (le_max_left _ _)).symm))) (fun _ _ => rfl)
        fun _ _ => rfl).trans (Path.Homotopic.trans ?_ (key hg hgi hg1 (p := (motionPath hg hgi
          T).cast _ _) (q := (motionPath hg hgi M).cast (Subtype.ext (funext fun k => by
            simp [hf0, hg0])) (Subtype.ext (funext fun k => (h k).trans
              (hg1 k M (le_max_left _ _)).symm))) (fun _ _ => rfl) fun _ _ => rfl).symm)⟩
    refine homotopic_of_family (G := fun k z => H z.1 k (M * z.2))
      (fun k => (hc k).comp (by fun_prop : Continuous fun z : I × I => ((z.1 : ℝ), M * (z.2 : ℝ))))
      (fun z => hinj _ z.1.2.1 z.1.2.2 _) (fun k s => (h0 k _).symm) (fun k s => (h1 k _).symm)
      (fun k v => ?_) fun k v => ?_
    · simp [htop v v.2.1 v.2.2 k 0 le_rfl, hf0]
    · simp [hM v v.2]
  · rintro ⟨h, ⟨F⟩⟩
    have key : ∀ {u : Fin n → ℝ → ℂ} (_ : ∀ k t, t ≤ 0 → u k t = (k : ℕ))
        (_ : ∀ k t, T ≤ t → u k t = u k T) (k : Fin n) (t : ℝ),
        u k (T * (projIcc (0 : ℝ) 1 zero_le_one (t / T) : ℝ)) = u k t := by
      intro u h0 h1 k t
      rcases le_total t 0 with ht | ht
      · rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg ht hT.le), h0 k t ht]
        simp [h0]
      · rcases le_total T t with ht' | ht'
        · rw [projIcc_of_right_le _ ((one_le_div hT).2 ht'), h1 k t ht']
          simp
        · rw [projIcc_of_mem _ ⟨div_nonneg ht hT.le, (div_le_one hT).2 ht'⟩,
            mul_div_cancel₀ _ hT.ne']
    refine ⟨T, fun v k t => (F (projIcc 0 1 zero_le_one v, projIcc 0 1 zero_le_one (t / T))).1 k,
      hT.le, fun k => ?_, fun k t => ?_, fun k t => ?_, fun v _ _ k t ht => ?_,
      fun v _ _ k t ht => ?_, fun v _ _ t => (F _).2⟩
    · exact (continuous_apply k).comp (continuous_induced_dom.comp (F.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk
          (continuous_projIcc.comp (continuous_snd.div_const T)))))
    · exact (congrArg (fun v => (F (v, _)).1 k) (projIcc_left _)).trans
        ((congrArg (fun c => c.1 k) (F.apply_zero _)).trans (key hf0 hf1 k t))
    · exact (congrArg (fun v => (F (v, _)).1 k) (projIcc_right _)).trans
        ((congrArg (fun c => c.1 k) (F.apply_one _)).trans (key hg0 hg1 k t))
    · exact (congrArg (fun s => (F (_, s)).1 k) (projIcc_of_le_left _
        (div_nonpos_of_nonpos_of_nonneg ht hT.le))).trans
          ((congrArg (fun c => c.1 k) (F.source _)).trans (hf0 k 0 le_rfl))
    · exact (congrArg (fun s => (F (_, s)).1 k) (projIcc_of_right_le _
        ((one_le_div hT).2 ht))).trans (congrArg (fun c => c.1 k) (F.target _))

end Published2.Links.MotionIsotopy
