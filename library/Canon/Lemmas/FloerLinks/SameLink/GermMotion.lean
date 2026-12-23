/-
The germs of the stages of a motion.
-/
import Canon.Lemmas.FloerLinks.SameLink.GermMap
import Canon.Lemmas.FloerLinks.SameLink.Slide
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# The germs of a motion

A motion that keeps the over segment straight at every crossing at all stages gives, stage by
stage and linearly in between, maps with germs at the crossings for one radius and one distance.

## Main definitions

* `FloerLinks.SameLink.stageMap`: the points between two stages of a motion.

## Main results

* `FloerLinks.SameLink.exists_germs_motion`: the germs.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- At the time `t` between the stages `j` and `j + 1` of the motion. -/
def stageMap (l : List (ℝ × ℝ → ℝ × ℝ)) (j : ℕ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t) • motion (l.take j) x + t • motion (l.take (j + 1)) x

/-- Motions are piecewise affine along every line. -/
theorem isPLOnLines_motion {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) :
    IsPLOnLines (motion l) := by
  induction l with
  | nil => exact isPLOnLines_affineMap (AffineMap.id ℝ (ℝ × ℝ))
  | cons d l ih =>
    exact (ih fun x hx => hl x (List.mem_cons_of_mem d hx)).comp
      ((isPLOnLines_affineMap (AffineMap.id ℝ (ℝ × ℝ))).add (hl d List.mem_cons_self).1)

/-- Motions are continuous. -/
theorem continuous_motion {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) :
    Continuous (motion l) := by
  obtain ⟨e, he⟩ := exists_homeomorph_motion hl
  exact (funext he : ⇑e = motion l) ▸ e.continuous

/-- The prefixes of a motion made of pushes are made of pushes. -/
theorem isPush_of_mem_take {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) (j : ℕ) :
    ∀ d ∈ l.take j, IsPush d := fun d hd => hl d (List.mem_of_mem_take hd)

/-- Between two stages the motion stays one to one. -/
theorem injective_stageMap {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.Injective (stageMap l j t) := by
  have hinj := injective_motion (isPush_of_mem_take hl j)
  by_cases hj : j < l.length
  · have he : stageMap l j t =
        (fun y => y + t • l[j] y) ∘ motion (l.take j) := by
      funext x
      rw [stageMap, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        motion_append, motion_cons, motion_nil, Function.comp_apply]
      module
    rw [he]
    exact ((hl _ (List.getElem_mem hj)).injective ht).comp hinj
  · have he : stageMap l j t = motion (l.take j) := by
      funext x
      rw [stageMap, List.take_of_length_le (by omega : l.length ≤ j + 1),
        List.take_of_length_le (by omega : l.length ≤ j)]
      module
    rw [he]
    exact hinj

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  cases nonempty_fintype ι
  by_cases h : Nonempty ι
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ h⟩

/-- A piecewise affine map is affine on short segments at both sides of a point of a line. -/
theorem IsPLOnLines.exists_germ {f : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOnLines f) (a b : ℝ × ℝ) (s : ℝ) :
    ∃ r > 0, ∃ p m : ℝ × ℝ,
      (∀ x, s ≤ x → x ≤ s + r → f (lineMap a b x) = f (lineMap a b s) + (x - s) • p) ∧
      ∀ x, s - r ≤ x → x ≤ s → f (lineMap a b x) = f (lineMap a b s) + (x - s) • m := by
  classical
  obtain ⟨S, hS⟩ := hf a b
  obtain ⟨r, hr, hrS⟩ := exists_pos_forall_le (ι := ↥(S.erase s))
    (f := fun z => |z.1 - s|) fun z => abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase z.2))
  have hgap : ∀ z ∈ S, z ≤ s - r ∨ z = s ∨ s + r ≤ z := fun z hz => by
    rcases eq_or_ne z s with h | h
    · exact Or.inr (Or.inl h)
    · rcases le_abs.1 (hrS ⟨z, Finset.mem_erase.2 ⟨h, hz⟩⟩) with h' | h'
      exacts [Or.inr (Or.inr (by linarith)), Or.inl (by linarith)]
  refine ⟨r, hr, r⁻¹ • (f (lineMap a b (s + r)) - f (lineMap a b s)),
    r⁻¹ • (f (lineMap a b s) - f (lineMap a b (s - r))), fun x h₁ h₂ => ?_, fun x h₁ h₂ => ?_⟩
  · rw [hS.eq_lineMap (x := s) (y := s + r) (by linarith)
      (fun z hz => (hgap z hz).elim (fun h => Or.inl (by linarith)) fun h =>
        h.elim (fun h => Or.inl h.le) Or.inr) ⟨h₁, h₂⟩,
      lineMap_apply_module', add_comm, smul_smul, add_sub_cancel_left, ← div_eq_mul_inv]
  · rw [hS.eq_lineMap (x := s - r) (y := s) (by linarith)
      (fun z hz => (hgap z hz).elim Or.inl fun h => Or.inr (h.elim (fun h => h.ge) fun h => by
        linarith)) ⟨h₁, h₂⟩, lineMap_apply_module', sub_sub_cancel, smul_smul,
      show (x - (s - r)) / r = 1 + (x - s) * r⁻¹ by field_simp; ring]
    module

/-- A map that is one to one and radial at a crossing is transversal there. -/
theorem det2_ne_zero_of_injOn {F : ℝ × ℝ → ℝ × ℝ} (hF : InjOn F (diagramSupport D))
    {c : Fin D.numCrossings} {r : ℝ} (hr : 0 < r)
    (hro : Icc (overParam D c - r) (overParam D c + r) ⊆ Icc 0 1)
    (hru : Icc (underParam D c - r) (underParam D c + r) ⊆ Icc 0 1) {v p : ℝ × ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ho : ∀ a, |a - overParam D c| ≤ r →
      F (point D (D.overEdge c) a) = F (crossPt D c) + (a - overParam D c) • v)
    (hu : ∀ x ∈ Icc 0 r,
      F (point D (D.underEdge c) (underParam D c + σ * x)) = F (crossPt D c) + (σ * x) • p) :
    det2 v p ≠ 0 := by
  have hmem : ∀ a, |a - overParam D c| ≤ r →
      point D (D.overEdge c) a ∈ diagramSupport D := fun a ha =>
    point_mem_diagramSupport (hro ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩)
  intro hdet
  by_cases hv : v = 0
  · have h := hF (hmem (overParam D c + r) (by rw [add_sub_cancel_left, abs_of_pos hr]))
      (hmem _ (by rw [sub_self, abs_zero]; exact hr.le))
      ((ho _ (by rw [add_sub_cancel_left, abs_of_pos hr])).trans
        (by rw [hv, smul_zero, add_zero]; rfl))
    linarith [point_injective _ h]
  obtain ⟨k, rfl⟩ : ∃ k : ℝ, p = k • v := by
    simp only [det2] at hdet
    rcases eq_or_ne v.1 0 with h1 | h1
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      refine ⟨p.2 / v.2, Prod.ext ?_ (by simp [h2])⟩
      rw [h1] at hdet
      simp only [Prod.smul_fst, h1, smul_eq_mul, mul_zero]
      exact (mul_eq_zero.1 (show v.2 * p.1 = 0 by linarith)).resolve_left h2
    · refine ⟨p.1 / v.1, Prod.ext (by simp [h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]
      linarith
  set x := r / (1 + |k|) with hx
  have hk : 0 < 1 + |k| := by positivity
  have hx0 : 0 < x := div_pos hr hk
  have hxr : x ≤ r := (div_le_iff₀ hk).2 (by nlinarith [abs_nonneg k])
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hkx : |(overParam D c + σ * x * k) - overParam D c| ≤ r := by
    rw [add_sub_cancel_left, abs_mul, abs_mul, hσ', one_mul, abs_of_pos hx0, hx,
      div_mul_eq_mul_div]
    exact (div_le_iff₀ hk).2 (by nlinarith [abs_nonneg k])
  have hu' : point D (D.underEdge c) (underParam D c + σ * x) ∈ diagramSupport D :=
    point_mem_diagramSupport (hru (by rcases hσ with rfl | rfl <;> constructor <;> linarith))
  have h := hF hu' (hmem _ hkx) (by
    rw [hu x ⟨hx0.le, hxr⟩, ho _ hkx, add_sub_cancel_left, smul_smul])
  have := (eq_params_of_crossesAt (c := c) h.symm).2
  rcases hσ with rfl | rfl <;> linarith

/-- **The germs of a motion.**  One radius, one distance, and at every stage three vectors at
each crossing, serve all times between two stages. -/
theorem exists_germs_motion (D : DrawnDiagram) {l : List (ℝ × ℝ → ℝ × ℝ)}
    (hl : ∀ d ∈ l, IsPush d)
    (hstr : ∀ j c s s', CrossesAt D c s s' → IsStraightAt (motion (l.take j))
      (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s) :
    ∃ r > 0, ∃ R > 0, ∃ v p m : ℕ → Fin D.numCrossings → ℝ × ℝ,
      (∀ c, r < overParam D c ∧ overParam D c + r < 1 ∧
        r < underParam D c ∧ underParam D c + r < 1) ∧
      (∀ j ≤ l.length, ∀ t ∈ Icc (0 : ℝ) 1, IsGermMap D (stageMap l j t) r R
        ((1 - t) • v j + t • v (j + 1)) ((1 - t) • p j + t • p (j + 1))
        ((1 - t) • m j + t • m (j + 1))) ∧
      ∀ c, v 0 c = D.head (D.overEdge c) - D.tail (D.overEdge c) ∧
        p 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) ∧
        m 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) := by
  classical
  have hover : ∀ j c, ∃ v : ℝ × ℝ, ∃ r > 0, ∀ a, |a - overParam D c| ≤ r →
      motion (l.take j) (point D (D.overEdge c) a) =
        motion (l.take j) (crossPt D c) + (a - overParam D c) • v := by
    intro j c
    obtain ⟨v, hv⟩ := hstr j c _ _ (point_overParam c)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hv
    exact ⟨v, ε / 2, half_pos hε, fun a ha => hball (by rw [Real.dist_eq]; linarith)⟩
  choose v ro hro hv using hover
  have hunder := fun j c => (isPLOnLines_motion (isPush_of_mem_take hl j)).exists_germ
    (D.tail (D.underEdge c)) (D.head (D.underEdge c)) (underParam D c)
  choose ru hru p m hp hm using hunder
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_pos_forall_le
    (f := fun i : Fin (l.length + 2) × Fin D.numCrossings => min (ro i.1 i.2) (ru i.1 i.2))
    fun i => lt_min (hro _ _) (hru _ _)
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_pos_forall_le (f := fun c : Fin D.numCrossings =>
      min (min (overParam D c) (1 - overParam D c)) (min (underParam D c) (1 - underParam D c)))
    fun c => lt_min (lt_min (overParam_mem c).1 (by linarith [(overParam_mem (D := D) c).2]))
      (lt_min (underParam_mem c).1 (by linarith [(underParam_mem (D := D) c).2]))
  set r := min r₁ (r₂ / 2) with hrdef
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hin : ∀ c, r < overParam D c ∧ overParam D c + r < 1 ∧
      r < underParam D c ∧ underParam D c + r < 1 := fun c => by
    have h := hr₂' c
    simp only [le_min_iff] at h
    have := min_le_right r₁ (r₂ / 2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hle : ∀ j ≤ l.length + 1, ∀ c, r ≤ ro j c ∧ r ≤ ru j c := fun j hj c => by
    have h := hr₁' (⟨j, by omega⟩, c)
    simp only [le_min_iff] at h
    exact ⟨(min_le_left _ _).trans h.1, (min_le_left _ _).trans h.2⟩
  -- the three equations at the times between two stages
  have ho : ∀ j ≤ l.length, ∀ (t : ℝ) c a, |a - overParam D c| ≤ r →
      stageMap l j t (point D (D.overEdge c) a) = stageMap l j t (crossPt D c) +
        (a - overParam D c) • ((1 - t) • v j + t • v (j + 1)) c := by
    intro j hj t c a ha
    simp only [stageMap, hv j c a (ha.trans (hle j (by omega) c).1),
      hv (j + 1) c a (ha.trans (hle (j + 1) (by omega) c).1), Pi.add_apply, Pi.smul_apply]
    module
  have hcp : ∀ c, crossPt D c = lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c))
      (underParam D c) := point_overParam
  have hpos : ∀ j ≤ l.length, ∀ (t : ℝ) c a, underParam D c ≤ a → a ≤ underParam D c + r →
      stageMap l j t (point D (D.underEdge c) a) = stageMap l j t (crossPt D c) +
        (a - underParam D c) • ((1 - t) • p j + t • p (j + 1)) c := by
    intro j hj t c a h₁ h₂
    simp only [stageMap, point, hcp,
      hp j c a h₁ (h₂.trans (by linarith [(hle j (by omega) c).2])),
      hp (j + 1) c a h₁ (h₂.trans (by linarith [(hle (j + 1) (by omega) c).2])), Pi.add_apply,
      Pi.smul_apply]
    module
  have hneg : ∀ j ≤ l.length, ∀ (t : ℝ) c a, underParam D c - r ≤ a → a ≤ underParam D c →
      stageMap l j t (point D (D.underEdge c) a) = stageMap l j t (crossPt D c) +
        (a - underParam D c) • ((1 - t) • m j + t • m (j + 1)) c := by
    intro j hj t c a h₁ h₂
    simp only [stageMap, point, hcp,
      hm j c a (le_trans (by linarith [(hle j (by omega) c).2]) h₁) h₂,
      hm (j + 1) c a (le_trans (by linarith [(hle (j + 1) (by omega) c).2]) h₁) h₂, Pi.add_apply,
      Pi.smul_apply]
    module
  -- the sides do not change
  set f : ℕ → Fin D.numCrossings → ℝ → ℝ := fun j c t =>
    det2 (((1 - t) • v j + t • v (j + 1)) c) (((1 - t) • p j + t • p (j + 1)) c) *
      det2 (((1 - t) • v j + t • v (j + 1)) c) (((1 - t) • m j + t • m (j + 1)) c) with hf
  have hne : ∀ j ≤ l.length, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, f j c t ≠ 0 := by
    intro j hj c t ht
    obtain ⟨i₁, i₂, i₃, i₄⟩ := hin c
    have hI : ∀ s, r < s → s + r < 1 → Icc (s - r) (s + r) ⊆ Icc (0 : ℝ) 1 := fun s a b =>
      Icc_subset_Icc (by linarith) (by linarith)
    refine mul_ne_zero ?_ ?_
    · refine det2_ne_zero_of_injOn (injective_stageMap hl j ht).injOn hr (hI _ i₁ i₂) (hI _ i₃ i₄)
        (σ := 1) (Or.inl rfl) (ho j hj t c) fun x hx => ?_
      rw [one_mul, hpos j hj t c _ (by linarith [hx.1]) (by linarith [hx.2]), add_sub_cancel_left]
    · refine det2_ne_zero_of_injOn (injective_stageMap hl j ht).injOn hr (hI _ i₁ i₂) (hI _ i₃ i₄)
        (σ := -1) (Or.inr rfl) (ho j hj t c) fun x hx => ?_
      rw [neg_one_mul, hneg j hj t c _ (by linarith [hx.2]) (by linarith [hx.1]),
        add_sub_cancel_left]
  have hinit : ∀ c, v 0 c = D.head (D.overEdge c) - D.tail (D.overEdge c) ∧
      p 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) ∧
      m 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) := by
    intro c
    have h := fun {e : Fin D.numEdges} {s x : ℝ} {u : ℝ × ℝ} (hx : x ≠ 0)
        (he : point D e (s + x) = point D e s + x • u) =>
      show u = D.head e - D.tail e by
        rw [point_eq, point_eq, add_smul, ← add_assoc, add_right_inj] at he
        exact (smul_right_injective _ hx he).symm
    refine ⟨h (s := overParam D c) (hro 0 c).ne' ?_, h (s := underParam D c) (hru 0 c).ne' ?_,
      h (s := underParam D c) (neg_ne_zero.2 (hru 0 c).ne') ?_⟩
    · have := hv 0 c (overParam D c + ro 0 c)
        (by rw [add_sub_cancel_left, abs_of_pos (hro 0 c)])
      rwa [List.take_zero, motion_nil, motion_nil, add_sub_cancel_left] at this
    · have := hp 0 c (underParam D c + ru 0 c) (by linarith [hru 0 c]) le_rfl
      rwa [List.take_zero, motion_nil, motion_nil, add_sub_cancel_left] at this
    · have := hm 0 c (underParam D c + -ru 0 c) (by linarith) (by linarith [hru 0 c])
      rwa [List.take_zero, motion_nil, motion_nil, add_sub_cancel_left] at this
  have hsides : ∀ j ≤ l.length, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, 0 < f j c t := by
    have step : ∀ j ≤ l.length, ∀ c, 0 < f j c 0 → ∀ t ∈ Icc (0 : ℝ) 1, 0 < f j c t := by
      intro j hj c h0 t ht
      by_contra h
      have hcont : Continuous (f j c) := by
        simp only [hf, det2, Pi.add_apply, Pi.smul_apply]
        fun_prop
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn
        ⟨not_lt.1 h, h0.le⟩
      exact hne j hj c u ⟨hu.1, hu.2.trans ht.2⟩ hu0
    intro j
    induction j with
    | zero =>
      intro hj c
      refine step 0 hj c ?_
      obtain ⟨e₁, e₂, e₃⟩ := hinit c
      simp only [hf, sub_zero, one_smul, zero_smul, add_zero, e₁, e₂, e₃]
      exact mul_self_pos.2 (D.crosses c).1
    | succ j ih =>
      intro hj c
      refine step (j + 1) hj c ?_
      have h := ih (by omega) c 1 (right_mem_Icc.2 zero_le_one)
      simp only [hf, sub_self, zero_smul, zero_add, one_smul] at h
      simp only [hf, sub_zero, one_smul, zero_smul, add_zero]
      exact h
  -- the distance
  set A : Fin D.numCrossings → Fin D.numEdges → Set ℝ := fun c e =>
    Icc 0 1 ∩ {a | ¬((e = D.overEdge c ∧ |a - overParam D c| < r) ∨
      (e = D.underEdge c ∧ |a - underParam D c| < r))} with hA
  have hfar : ∀ i : Fin (l.length + 1) × Fin D.numCrossings × Fin D.numEdges, ∃ R > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A i.2.1 i.2.2,
        R ≤ ‖stageMap l i.1 t (point D i.2.2 a) - stageMap l i.1 t (crossPt D i.2.1)‖ := by
    rintro ⟨j, c, e⟩
    have hclosed : IsClosed {a : ℝ | ¬((e = D.overEdge c ∧ |a - overParam D c| < r) ∨
        (e = D.underEdge c ∧ |a - underParam D c| < r))} := by
      show IsClosed ({a : ℝ | e = D.overEdge c ∧ |a - overParam D c| < r} ∪
        {a : ℝ | e = D.underEdge c ∧ |a - underParam D c| < r})ᶜ
      have hopen : ∀ (q : Prop) (x : ℝ), IsOpen {a : ℝ | q ∧ |a - x| < r} := fun q x => by
        by_cases h : q
        · simp only [h, true_and]
          exact isOpen_lt (by fun_prop : Continuous fun a : ℝ => |a - x|) continuous_const
        · simp [h]
      exact ((hopen _ _).union (hopen _ _)).isClosed_compl
    have hcont : Continuous fun q : ℝ × ℝ =>
        ‖stageMap l j q.1 (point D e q.2) - stageMap l j q.1 (crossPt D c)‖ := by
      have h₁ := continuous_motion (isPush_of_mem_take hl j)
      have h₂ := continuous_motion (isPush_of_mem_take hl (j + 1))
      have h₃ : Continuous fun a => point D e a := by
        simp only [point_eq]
        fun_prop
      simp only [stageMap]
      fun_prop
    obtain ⟨R, hR, hRle⟩ := (isCompact_Icc.prod (isCompact_Icc.inter_right hclosed)
      : IsCompact (Icc (0 : ℝ) 1 ×ˢ A c e)).exists_forall_le' hcont.continuousOn (a := 0)
        fun q hq => norm_pos_iff.2 <| sub_ne_zero.2 fun h => by
          obtain ⟨hq₁, ha, hq₂⟩ := hq
          have hpt := injective_stageMap hl j hq₁ h
          rcases eq_or_ne e (D.overEdge c) with rfl | hne'
          · exact hq₂ (Or.inl ⟨rfl, by rw [point_injective _ hpt, sub_self, abs_zero]; exact hr⟩)
          · rcases point_eq_cases hne' ha (Ioo_subset_Icc_self (overParam_mem c)) hpt with
              ⟨-, h'⟩ | ⟨d, ⟨-, e₂, -, e₄⟩ | ⟨e₁, e₂, e₃, -⟩⟩
            · rcases h' with h' | h' <;> linarith [(overParam_mem (D := D) c).1,
                (overParam_mem (D := D) c).2]
            · exact Sum.inr_ne_inl
                (D.crossing_injective (a₁ := .inr d) (a₂ := .inl c) e₂.symm)
            · obtain rfl : d = c := Sum.inl_injective
                (D.crossing_injective (a₁ := .inl d) (a₂ := .inl c) e₂.symm)
              exact hq₂ (Or.inr ⟨e₁, by rw [e₃, sub_self, abs_zero]; exact hr⟩)
    exact ⟨R, hR, fun t ht a ha => hRle (t, a) ⟨ht, ha⟩⟩
  choose Rf hRf hRle using hfar
  obtain ⟨R, hR, hRmin⟩ := exists_pos_forall_le hRf
  exact ⟨r, hr, R, hR, v, p, m, hin, fun j hj t ht =>
    { injective := (injective_stageMap hl j ht).injOn
      r_pos := hr
      R_pos := hR
      far := fun c e a ha hn =>
        (hRmin _).trans (hRle (⟨j, by omega⟩, c, e) t ht a ⟨ha, hn⟩)
      over_eq := ho j hj t
      under_pos := hpos j hj t
      under_neg := hneg j hj t
      sides := fun c => hsides j hj c t ht }, hinit⟩

end FloerLinks.SameLink
