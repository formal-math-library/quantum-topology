/-
The terms of families of equations at the times between the changes of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.AddedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallCharts

/-!
# The terms at the times between the changes

For given times of the changes between two links of a cube, the terms of the family of equations
live near the links in between.  If there are terms at the time `t₀`, then at this time the part is
the cylinder over one of these links, and its changes are not near.  The terms are those of the
link, for all near times of the changes.

## Main result

* `FurtherProofs.Orbifold.IsClockCube.terms_eq_zero_or_exists`: the terms at a time.
-/

open scoped Manifold Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab headForm timeSlice liftForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube SingularInstanton

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin 6) → FloerSlice} {B : Set (Fin n → Fin 6)}
  {K : ∀ v : B, Wall F (S v).datum r} {v s u : B} {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
  {q : (Fin n → Fin 6) → M → ℝ} {L : Slab r}

/-- Without coefficients there are no perturbations. -/
private theorem liftForm_value_eq_zero {N : SliceDatum (𝓡 3)} (V : TermSpace N) {a : ℝ}
    {x : SumSpace} (h : a = 0 ∧ x = 0) (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : N.Slice) :
    liftForm (V.value a x B y) = 0 := by
  have h1 : V.value a x B y = 0 := by
    rw [TermSpace.value, h.1, h.2, zero_smul, zero_add]
    exact (tsum_congr fun k => by rw [lp.coeFn_zero, Pi.zero_apply, zero_div, zero_smul]).trans
      tsum_zero
  rw [h1]
  exact PiLp.ext (Fin.cases rfl fun _ => rfl)

/-- A link does not count if its weight is zero. -/
private theorem factors_eq_zero {v s u : Fin n → Fin 2} {τ : Fin n → ℝ} {R : ℝ}
    (h : cylinderWeight R v s u τ = 0) (p : (Fin n → Fin 2) → (Fin n → ℝ) × ℝ → SumSpace) (a : ℝ) :
    vertexFactor R v s u (τ, a) = 0 ∧ collarSum R p v s u (τ, a) = 0 :=
  ⟨mul_eq_zero_of_left h _, Finset.sum_eq_zero fun w _ => by rw [h, zero_mul, zero_smul]⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A point near a wall is given by its place and a point of the slice. -/
private theorem Wall.map_place {N : SliceDatum (𝓡 3)} (w : Wall F N r) {x : M}
    (hx : |w.place x| < r + 4) : w.map (w.place x, (w.map.symm x).2) = x := by
  have h1 := w.mem_target_iff.2 hx
  have h2 := w.place_map (w.map.map_target h1)
  rw [w.map.right_inv h1] at h2
  rw [h2]
  exact w.map.right_inv h1

namespace IsClockCube

variable (h : IsClockCube t g q K)
include h

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The vertices of the small cube are links. -/
private theorem exists_resolution_eq {w : Fin n → Fin 2} (hu : resolution u.1 ≤ w)
    (hv : w ≤ resolution v.1) : ∃ s : B, resolution s.1 = w ∧ u ≤ s ∧ s ≤ v := by
  let s (i : Fin n) : Fin 6 := if w i = 0 then 0 else 1
  have h1 : resolution s = w := funext fun i => by
    have key : ∀ a : Fin 2,
        (if (if a = 0 then (0 : Fin 6) else 1) = 0 then (0 : Fin 2) else 1) = a := by decide
    exact key (w i)
  have h2 : s ≤ v.1 := (resolution_le_iff fun i => by
    show ((if w i = 0 then (0 : Fin 6) else 1 : Fin 6) : ℕ) ≤ 1
    split_ifs <;> simp).1 (h1 ▸ hv)
  exact ⟨⟨s, h.isLowerSet h2 v.2⟩, h1, (resolution_le_iff (h.le_one u.2)).1 (h1 ▸ hu), h2⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- If the pieces before a link come long before those after it, it has a long neck. -/
private theorem le_gap (h₁ : u < s) (h₂ : s < v) {l : Fin n × Fin 5 → ℝ} {R : ℝ}
    (hl : ∀ i ∈ differing (resolution v.1) (resolution s.1),
      ∀ j ∈ differing (resolution s.1) (resolution u.1), lastPieces l i + R ≤ lastPieces l j) :
    R - 1 ≤ gap (changes v.1 s.1) (changes s.1 u.1) l := by
  have h3 := lastTime_add_le (differing_nonempty (h.resolution_lt h₂))
    (differing_nonempty (h.resolution_lt h₁)) hl
  rw [gap, softMax_changes (h.le_one v.2) h₂, softMax_changes (h.le_one s.2) h₁]
  exact le_sub_iff_add_le'.2 h3

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **The time** near a wall depends continuously on the times of the changes. -/
private theorem eventually_forall_mem_core (hf : L.IsNeckClock g f) {l₀ : Times (changes v.1 u.1)}
    {t₀ : ℝ} {C : Times (changes v.1 u.1) × ℝ → Prop} (hC : ∀ᶠ z in 𝓝 (l₀, t₀), C z) (s : B) :
    ∀ᶠ z : Times (changes v.1 u.1) × ℝ in 𝓝 (l₀, t₀), ∀ x ∈ (K s).core,
      passageTime t g f q r v u l₀ x - softMax (changes v.1 u.1) (-l₀.1) = z.2 →
        C (z.1, passageTime t g f q r v u z.1 x - softMax (changes v.1 u.1) (-z.1.1)) := by
  have h1 : Continuous fun z : Times (changes v.1 u.1) × M => cubeClock t f q v u z.1 z.2 := by
    refine (h.isSmoothFunction.continuous.comp continuous_snd).add
      (continuous_finsetSum _ fun w hw => hf.contDiff.continuous.comp ?_)
    exact ((contDiff_cutLength _ _).continuous.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk ((h.isSmoothFunction.continuous.comp continuous_snd).prodMk
        ((h.isSmoothFunction_place (h.mem_of_mem_Ioo hw)).continuous.comp continuous_snd))
  have h2 : Continuous fun l : Times (changes v.1 u.1) => softMax (changes v.1 u.1) (-l.1) :=
    (contDiff_softMax _).continuous.comp continuous_subtype_val.neg
  have h3 : Continuous fun z : (Times (changes v.1 u.1) × ℝ) × M => (z.1.1, z.1.2 +
      (cubeClock t f q v u z.1.1 z.2 - cubeClock t f q v u l₀ z.2) -
        (softMax (changes v.1 u.1) (-z.1.1.1) - softMax (changes v.1 u.1) (-l₀.1))) := by
    have h3 := h1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd :
      Continuous fun z : (Times (changes v.1 u.1) × ℝ) × M => (z.1.1, z.2))
    have h4 := h1.comp (continuous_const.prodMk continuous_snd :
      Continuous fun z : (Times (changes v.1 u.1) × ℝ) × M => (l₀, z.2))
    exact (continuous_fst.comp continuous_fst).prodMk (((continuous_snd.comp continuous_fst).add
      (h3.sub h4)).sub ((h2.comp (continuous_fst.comp continuous_fst)).sub continuous_const))
  filter_upwards [(K s).isCompact_core.eventually_forall_of_forall_eventually
    (x₀ := (l₀, t₀)) (P := fun z x => C (z.1, z.2 +
      (cubeClock t f q v u z.1 x - cubeClock t f q v u l₀ x) -
        (softMax (changes v.1 u.1) (-z.1.1) - softMax (changes v.1 u.1) (-l₀.1)))) fun x _ =>
      (h3.tendsto' ((l₀, t₀), x) (l₀, t₀) (by simp)).eventually hC] with z hz x hx hxz
  convert hz x hx using 2
  rw [← hxz, passageTime, passageTime]
  ring

section Terms

variable (hr : 0 < r) (hf : L.IsNeckClock g f) (huv : u < v) {p : Passage (K v) (K u)} {R R' : ℝ}
  (hR : 4 * (r + 5) + 2 ≤ R) {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}
  (hd : ∀ s w, resolution u.1 ≤ w → w < s → s ≤ resolution v.1 → (d s w).IsFor R' s w)
  {V : ∀ s : B, TermSpace (S s).datum} {P : Family p.bundle (Times (changes v.1 u.1))}
  (hP : p.HasCubeTerms R V d P)
include hr hf huv hR hd hP

/-- **The terms near a wall** at the time between the links `v` and `u`. -/
private theorem term_eq_value (hu : u ≤ s) (hv : s ≤ v) {l : Times (changes v.1 u.1)}
    (hl : cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0)
    {A : p.part → FormSpace} (hA : p.bundle.IsConnection A) {x : p.part}
    (hx : |(K s).place x| < r + 4) {θ : ℝ}
    (hθ : passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) = θ) :
    P.term l A x = liftForm ((V s).value
      (vertexFactor R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1, θ))
      (collarSum R (collarTerm d (resolution s.1)) (resolution v.1) (resolution s.1)
        (resolution u.1) (lastPieces l.1, θ)) (p.wallSlice s A ((K s).place x))
        ((K s).map.symm x).2) := by
  have h1 := (K s).map_place hx
  have h2 := (h.mem_part_iff p).1 x.2
  have h3 := h.factors_eq hr hf huv hu hv (l := l) (fun hu hv => by
    linarith [h.le_gap hu hv fun i hi j hj => (lt_of_cylinderWeight_ne_zero hl i hi j hj).le])
    (by linarith : 1 ≤ R) hd (h.place_eq s ▸ hx) (by linarith [h2.1]) h2.2 hθ
  have h4 : (K s).map ((K s).place x, ((K s).map.symm x).2) ∈ p.part := h1.symm ▸ x.2
  rw [h3.1, h3.2, ← h.place_eq, ← hP.term_eq hu hv hl hA h4 hx]
  exact congrArg _ (Subtype.ext h1.symm)

/-- The terms are the same, if the link does not count. -/
private theorem term_eq_value_of_le (hu : u ≤ s) (hv : s ≤ v) {l : Times (changes v.1 u.1)}
    (hl : ∀ i ∈ differing (resolution v.1) (resolution s.1),
      ∀ j ∈ differing (resolution s.1) (resolution u.1), lastPieces l.1 i ≤ lastPieces l.1 j)
    {A : p.part → FormSpace} (hA : p.bundle.IsConnection A) {x : p.part}
    (hx : |(K s).place x| < r + 4) {θ : ℝ}
    (hθ : passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) = θ) :
    P.term l A x = liftForm ((V s).value
      (vertexFactor R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1, θ))
      (collarSum R (collarTerm d (resolution s.1)) (resolution v.1) (resolution s.1)
        (resolution u.1) (lastPieces l.1, θ)) (p.wallSlice s A ((K s).place x))
        ((K s).map.symm x).2) := by
  by_cases h0 : cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1)
    (lastPieces l.1) = 0
  · rw [liftForm_value_eq_zero _ (factors_eq_zero h0 _ θ)]
    refine hP.term_eq_zero hA fun w hwu hwv hw => ?_
    have h1 := (K s).target_subset ((K s).mem_target_iff.2 hx)
    have hne : w ≠ s := fun hws => hw (hws ▸ h0)
    rcases le_or_le_of_cylinderWeight_ne_zero (by linarith) (resolution_mono hv)
      (resolution_mono hu) (resolution_mono hwv) (resolution_mono hwu) hl hw with h2 | h2
    · have h3 := (h.areApart (lt_of_le_of_ne ((resolution_le_iff (h.le_one w.2)).1 h2)
        hne)).place_le_of_mem_core h1
      exact le_abs.2 (.inr (by linarith))
    · have h3 := (h.areApart (lt_of_le_of_ne ((resolution_le_iff (h.le_one s.2)).1 h2)
        hne.symm)).le_place_of_mem_core h1
      exact le_abs.2 (.inl (by linarith))
  · exact h.term_eq_value hr hf huv hR hd hP hu hv h0 hA hx hθ

end Terms

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **The time near a wall** only depends on the place. -/
private theorem exists_passageTime_eq (hr : 0 < r) (hf : L.IsNeckClock g f) (huv : u < v)
    (hu : u ≤ s) (hv : s ≤ v) {l : Times (changes v.1 u.1)}
    (hl : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) :
    ∃ φ : ℝ → ℝ, ∀ x, |(K s).place x| < r + 4 →
      passageTime t g f q r v u l x = φ ((K s).place x) := by
  simp only [h.place_eq]
  rcases hv.eq_or_lt with rfl | hv
  · exact (h.exists_passageTime_eq_left hr.le hf huv).imp fun φ hφ x hx => hφ x hx.le
  rcases hu.eq_or_lt with rfl | hu
  · exact (h.exists_passageTime_eq_right hr.le hf huv).imp fun φ hφ x hx => hφ x hx.le
  · exact ⟨fun a => softMax (changes v.1 s.1) l.1 + 41 / 8 + L.flow (2 * (r + 5) + 3 / 4 +
      (gap (changes v.1 s.1) (changes s.1 u.1) l.1 - 4 * (r + 5))) (a + r) +
        softMax (changes v.1 u.1) (-l.1), fun x hx => sub_eq_iff_eq_add.1
          (h.passageTime_eq_flow hf hu hv (sub_nonneg.2 (hl hu hv)) (by ring) hx.le)⟩

end IsClockCube

/-- **The slices of a chart** near a wall have one place. -/
private theorem Passage.IsWallChart.place_eq {p : Passage (K v) (K u)} {Q : p.frame.Stretch}
    {θ : M → ℝ} {e : OpenPartialHomeomorph (ℝ × (S s).Space) p.part} (he : p.IsWallChart Q θ s e)
    {a : ℝ} {y y' : (S s).Space} (hy : (a, y) ∈ e.source) (hy' : (a, y') ∈ e.source) :
    (K s).place (e (a, y)) = (K s).place (e (a, y')) := by
  have h1 {y : (S s).Space} (hy : (a, y) ∈ e.source) : θ (e (a, y)) = a := by
    have h1 := he.symm_eq (e.map_source hy)
    rw [e.left_inv hy] at h1
    exact (Prod.ext_iff.1 h1).1.symm
  refine le_antisymm (not_lt.1 fun h2 => ?_) (not_lt.1 fun h2 => ?_)
  · exact (he.lt (e.map_source hy') (e.map_source hy) h2).ne ((h1 hy').trans (h1 hy).symm)
  · exact (he.lt (e.map_source hy) (e.map_source hy') h2).ne ((h1 hy).trans (h1 hy').symm)

/-- **The terms in a chart** near a wall. -/
private theorem IsClockCube.exists_term_rebase_eq (h : IsClockCube t g q K) (hr : 0 < r)
    (hf : L.IsNeckClock g f) (huv : u < v) {p : Passage (K v) (K u)} {R R' : ℝ}
    (hR : 4 * (r + 5) + 2 ≤ R) {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}
    (hd : ∀ s w, resolution u.1 ≤ w → w < s → s ≤ resolution v.1 → (d s w).IsFor R' s w)
    {V : ∀ s : B, TermSpace (S s).datum} {P : Family p.bundle (Times (changes v.1 u.1))}
    (hP : p.HasCubeTerms R V d P) (hu : u ≤ s) (hv : s ≤ v) {l₀ l : Times (changes v.1 u.1)}
    (hQ : p.HasClock t (cubeClock t f q v u l₀) (P.metric l₀))
    (hl₀ : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l₀.1)
    (hl : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) {θ : M → ℝ}
    {e : OpenPartialHomeomorph (ℝ × (S s).Space) p.part} (he : p.IsWallChart (P.metric l₀) θ s e)
    {a : ℝ} (ha : ∀ y, (a, y) ∈ e.source) :
    ∃ b, (∀ y, passageTime t g f q r v u l (e (a, y)) - softMax (changes v.1 u.1) (-l.1) = b) ∧
      ∀ A, (p.bundle.stretch (P.metric l₀)).IsConnection A → ∀ y,
        (P.rebase l₀).term l A (e (a, y)) = headForm 3 ℍ[ℝ] ((V s).value
          (vertexFactor R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1, b))
          (collarSum R (collarTerm d (resolution s.1)) (resolution v.1) (resolution s.1)
            (resolution u.1) (lastPieces l.1, b)) (timeSlice (A ∘ e) a) y) := by
  have h1 (y : (S s).Space) := he.abs_place_lt (e.map_source (ha y))
  obtain ⟨φ, hφ⟩ := h.exists_passageTime_eq hr hf huv hu hv hl
  rcases isEmpty_or_nonempty (S s).Space with h0 | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun y => isEmptyElim y, fun _ _ y => isEmptyElim y⟩
  have h2 (y : (S s).Space) : passageTime t g f q r v u l (e (a, y)) -
      softMax (changes v.1 u.1) (-l.1) =
        φ ((K s).place (e (a, y₀))) - softMax (changes v.1 u.1) (-l.1) := by
    rw [hφ _ (h1 y), he.place_eq (ha y) (ha y₀)]
  refine ⟨_, h2, fun A hA y => ?_⟩
  have h3 : p.bundle.IsConnection ((P.metric l₀).inv.components A) := by
    rwa [← p.bundle.isConnection_components (P.metric l₀),
      (P.metric l₀).components_components_inv]
  have h4 (y : (S s).Space) : ((K s).map.symm (e (a, y))).2 = y := by
    have h4 := he.symm_eq (e.map_source (ha y))
    rw [e.left_inv (ha y)] at h4
    exact (Prod.ext_iff.1 h4).2.symm
  have h5 : p.wallSlice s ((P.metric l₀).inv.components A) ((K s).place (e (a, y))) =
      timeSlice (A ∘ e) a := funext fun y' => by
    refine h.wallSlice_components_inv hf hQ hu hv hl₀ (x := e (a, y')) ?_ (h1 y) A
    have h5 := (K s).map_place (h1 y')
    rw [h4] at h5
    rw [he.place_eq (ha y) (ha y'), h5]
  have h6 := h.term_eq_value_of_le hr hf huv hR hd hP hu hv (fun i hi j hj => by
    have h6 : s < v := lt_of_le_of_ne hv fun h => mem_differing.1 (h ▸ hi) rfl
    have h7 : u < s := lt_of_le_of_ne hu fun h => mem_differing.1 (h ▸ hj) rfl
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_of_le_gap
      (show 2 ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1 by linarith [hl h7 h6])
      (mem_changes_of_mem_differing hv hi) (mem_changes_of_mem_differing hu hj))) h3 (h1 y) (h2 y)
  rw [h5, h4] at h6
  exact h6

/-- **The terms of a family between two links** at the time `t₀`, for the times `l₀` of the changes:
there are none, or at this time the part is the cylinder over a link in between, and there they are
the terms of this link. -/
theorem IsClockCube.terms_eq_zero_or_exists (h : IsClockCube t g q K) (hr : 0 < r)
    (hf : L.IsNeckClock g f) (huv : u < v) (p : Passage (K v) (K u)) {R R' : ℝ}
    (hR : 4 * (r + 5) + 2 ≤ R) {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}
    (hd : ∀ s w, resolution u.1 ≤ w → w < s → s ≤ resolution v.1 → (d s w).IsFor R' s w)
    {V : ∀ s : B, TermSpace (S s).datum}
    {P : Family p.bundle (Times (changes v.1 u.1))}
    (hQ : ∀ l, p.HasClock t (cubeClock t f q v u l) (P.metric l)) (hP : p.HasCubeTerms R V d P)
    {θ : Times (changes v.1 u.1) → M → ℝ}
    (hθ : ∀ l, ∀ s : B, u ≤ s → s ≤ v → ∀ x, |(K s).place x| < r + 4 →
      θ l x = passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1))
    (l₀ : Times (changes v.1 u.1)) (t₀ : ℝ) :
    ((∀ᶠ z : Times (changes v.1 u.1) × ℝ in 𝓝 (l₀, t₀), ∀ s, resolution u.1 ≤ s →
        s ≤ resolution v.1 →
          vertexFactor R (resolution v.1) s (resolution u.1) (lastPieces z.1.1, z.2) = 0 ∧
          collarSum R (collarTerm d s) (resolution v.1) s (resolution u.1)
            (lastPieces z.1.1, z.2) = 0) ∧
      ∀ᶠ z : Times (changes v.1 u.1) × ℝ in 𝓝 (l₀, t₀), ∀ A, p.bundle.IsConnection A →
        ∀ x : p.part, θ l₀ x = z.2 → P.term z.1 A x = 0) ∨
    ∃ (s : B) (e : OpenPartialHomeomorph (ℝ × (S s).Space) p.part), u ≤ s ∧ s ≤ v ∧
      (∀ i ∈ differing (resolution v.1) (resolution s.1), lastPieces l₀.1 i + 1 < t₀) ∧
      (∀ i ∈ differing (resolution s.1) (resolution u.1), t₀ < lastPieces l₀.1 i) ∧
      (S s).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch (P.metric l₀)).toMetricBundle e ∧
      (∀ᶠ t in 𝓝 t₀, ∀ y, (t, y) ∈ e.source) ∧
      (∀ z ∈ e.source, θ l₀ (e z) = z.1 ∧ ∃ a, |a| < r + 4 ∧ (e z : M) = (K s).map (a, z.2)) ∧
      ∀ᶠ z : Times (changes v.1 u.1) × ℝ in 𝓝 (l₀, t₀), ∃ t, (∀ y, θ z.1 (e (z.2, y)) = t) ∧
        ∀ A, (p.bundle.stretch (P.metric l₀)).IsConnection A → ∀ y,
          (P.rebase l₀).term z.1 A (e (z.2, y)) = headForm 3 ℍ[ℝ] ((V s).value
            (vertexFactor R (resolution v.1) (resolution s.1) (resolution u.1)
              (lastPieces z.1.1, t))
            (collarSum R (collarTerm d (resolution s.1)) (resolution v.1) (resolution s.1)
              (resolution u.1) (lastPieces z.1.1, t)) (timeSlice (A ∘ e) z.2) y) := by
  by_cases h0 : ∀ w, resolution u.1 ≤ w → w ≤ resolution v.1 →
    ∀ᶠ z : Times (changes v.1 u.1) × ℝ in 𝓝 (l₀, t₀),
      vertexFactor R (resolution v.1) w (resolution u.1) (lastPieces z.1.1, z.2) = 0 ∧
        collarSum R (collarTerm d w) (resolution v.1) w (resolution u.1)
          (lastPieces z.1.1, z.2) = 0
  · have h1 := eventually_all.2 fun w => eventually_imp_distrib_left.2 fun hu =>
      eventually_imp_distrib_left.2 fun hv => h0 w hu hv
    refine .inl ⟨h1, ?_⟩
    filter_upwards [eventually_all.2 fun s : B => h.eventually_forall_mem_core hf h1 s]
      with z hz A hA x hx
    by_contra h2
    refine h2 (hP.term_eq_zero hA fun s hu hv hl => ?_)
    by_contra! h3
    refine h2 ((h.term_eq_value hr hf huv hR hd hP hu hv hl hA h3 rfl).trans
      (liftForm_value_eq_zero _ ?_ _ _))
    exact hz s x ((K s).target_subset ((K s).mem_target_iff.2 h3))
      ((hθ l₀ s hu hv x h3).symm.trans hx) _ (resolution_mono hu) (resolution_mono hv)
  · obtain ⟨w, hw⟩ := not_forall.1 h0
    obtain ⟨hu, hw⟩ := Classical.not_imp.1 hw
    obtain ⟨hv, hw⟩ := Classical.not_imp.1 hw
    obtain ⟨s, rfl, hu, hv⟩ := h.exists_resolution_eq hu hv
    have h1 : Continuous fun z : Times (changes v.1 u.1) × ℝ => (lastPieces z.1.1, z.2) :=
      (continuous_pi fun i => (continuous_apply _).comp (continuous_subtype_val.comp
        continuous_fst)).prodMk continuous_snd
    obtain ⟨h2, h3, h4⟩ := add_le_of_frequently_ne_zero hd (resolution_mono hv) (resolution_mono hu)
      (by linarith) ((h1.tendsto (l₀, t₀)).frequently
        ((not_eventually.1 hw).mono fun z hz => not_and_or.1 hz))
    have h5 (hu : u < s) (hv : s < v) := h.le_gap hu hv h2
    obtain ⟨e, he, het⟩ := h.exists_isWallChart hr hf huv (hQ l₀) hu hv (t₀ := t₀)
      (fun hu hv => by linarith [h5 hu hv])
      (fun hv => by
        rw [softMax_changes (h.le_one v.2) hv]
        exact h3 (h.resolution_lt hv))
      fun hu => by
        rw [softMax_changes (h.le_one s.2) hu]
        exact h4 (h.resolution_lt hu)
    have h6 : ∀ᶠ t in 𝓝 t₀, ∀ y, (t, y) ∈ e.source := by
      filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun t y => (t, y) ∈ e.source) fun y _ => e.open_source.mem_nhds (het y)] with t ht y
        using ht y trivial
    refine .inr ⟨s, e, hu, hv, fun i hi => ?_, fun i hi => ?_, he.isIdentification, h6,
      fun z hz => ?_, ?_⟩
    · have h7 := h3 ((resolution_mono hv).lt_of_ne fun h => mem_differing.1 hi (h ▸ rfl))
      linarith [le_lastTime (τ := lastPieces l₀.1) hi]
    · have h7 := h4 ((resolution_mono hu).lt_of_ne fun h => mem_differing.1 hi (h ▸ rfl))
      have h8 := le_lastTime (τ := -lastPieces l₀.1) hi
      rw [Pi.neg_apply] at h8
      linarith
    · have h7 := he.abs_place_lt (e.map_source hz)
      have h8 := he.symm_eq (e.map_source hz)
      rw [e.left_inv hz] at h8
      refine ⟨(hθ l₀ s hu hv _ h7).trans (Prod.ext_iff.1 h8).1.symm, _, h7, ?_⟩
      rw [(Prod.ext_iff.1 h8).2]
      exact ((K s).map_place h7).symm
    · have h7 : ∀ᶠ l : Times (changes v.1 u.1) in 𝓝 l₀, u < s → s < v →
          4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1 :=
        eventually_imp_distrib_left.2 fun hu => eventually_imp_distrib_left.2 fun hv => by
          have h7 : Continuous fun l : Times (changes v.1 u.1) =>
              gap (changes v.1 s.1) (changes s.1 u.1) l.1 :=
            ((contDiff_softMax _).continuous.comp continuous_subtype_val.neg).neg.sub
              ((contDiff_softMax _).continuous.comp continuous_subtype_val)
          exact ((h7.tendsto l₀).eventually_const_lt (by linarith [h5 hu hv])).mono
            fun _ => le_of_lt
      rw [nhds_prod_eq]
      filter_upwards [h7.prod_mk h6] with z hz
      obtain ⟨b, hb, h8⟩ := h.exists_term_rebase_eq hr hf huv hR hd hP hu hv (hQ l₀)
        (fun hu hv => by linarith [h5 hu hv]) hz.1 he hz.2
      exact ⟨b, fun y => (hθ _ s hu hv _ (he.abs_place_lt (e.map_source (hz.2 y)))).trans (hb y),
        h8⟩

end FurtherProofs.Orbifold
