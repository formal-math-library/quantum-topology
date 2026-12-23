import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.Motions
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Disc
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Apart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Transport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.TransverseImage

/-!
# Diffeomorphisms adapted to systems

In a model whose disc lies in a round one off the standard circles, a system is carried from the
standard one so that the base points and the middle round disc avoid given further systems and
given points avoid the stems, and a system off that disc is reached from the standard one fixing
the inner disc, with given images of the base points and given points off the images of the stems.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.roundDisc`: the round discs
  about the basepoint.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsRound`: the disc lies in a
  round one off the circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_carrier`: the first
  system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_mover`: a further
  system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.isTransversePair_of_ranges`:
  crossings are read back. -/

open Set Function Metric Topology HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A system carried by a diffeomorphism is a system. -/
theorem IsPointedSystem.diffeomorph_comp {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {z : S}
    {g : ℕ} {a : Fin g → Circle → S} (ha : IsPointedSystem z a)
    (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') : IsPointedSystem (F z) fun i => F ∘ a i where
  isOfType := ha.isOfType.of_homeomorph F.toHomeomorph
  isSmoothEmbedding i :=
    have := SmoothEmbedding.isManifold_real S
    have := SmoothEmbedding.isManifold_real S'
    (ha.isSmoothEmbedding i).diffeomorph_comp F
  disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective F.injective (ha.disjoint hij)
  notMem i := by
    rintro ⟨u, hu⟩
    exact ha.notMem i ⟨u, F.injective hu⟩
  isConnected_compl := by
    rw [show (⋃ i, range (F ∘ a i))ᶜ = F '' (⋃ i, range (a i))ᶜ by
      rw [image_compl_eq (show Bijective F from F.bijective), image_iUnion]
      simp [range_comp]]
    exact ha.isConnected_compl.image _ F.continuous.continuousOn

/-- Finitely many closed sets without interior have a union without interior. -/
theorem interior_iUnion_eq_empty {S ι : Type*} [TopologicalSpace S] [Finite ι] {A : ι → Set S}
    (hA : ∀ i, IsClosed (A i)) (hi : ∀ i, interior (A i) = ∅) : interior (⋃ i, A i) = ∅ := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, interior (⋃ i ∈ s, A i) = ∅ by simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hA j)
      (ih), hi j]

/-- A circle has a point outside a set that it meets in a finite set. -/
theorem exists_notMem_of_finite {S : Type*} {c : Circle → S} (hc : Injective c) {B : Set S}
    (h : (range c ∩ B).Finite) : ∃ u, c u ∉ B := by
  by_contra! hall
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    norm_num [Circle.coe_exp] at this⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  exact infinite_range_of_injective hc (h.subset fun _ hx => ⟨hx, by
    obtain ⟨u, rfl⟩ := hx
    exact hall u⟩)

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- The standard circles are a system pointed at the basepoint. -/
theorem isPointedSystem_circle : IsPointedSystem M.base M.circle where
  isOfType := M.isOfType
  isSmoothEmbedding := M.circle_attaching.1
  disjoint := M.circle_attaching.2.1
  notMem i h := M.circle_attaching.2.2.2 (mem_iUnion.2 ⟨i, h⟩)
  isConnected_compl :=
    ⟨⟨M.base, M.circle_attaching.2.2.2⟩, M.circle_attaching.2.2.1⟩

/-- The round disc of radius `ρ` about the basepoint. -/
def roundDisc (ρ : ℝ) : Set M.Surface :=
  (chartAt ℂ M.base).symm '' closedBall (chartAt ℂ M.base M.base) ρ

/-- The disc lies in the round one of radius `r`; that of radius `R` is off the standard
circles. -/
structure IsRound (r R : ℝ) : Prop where
  /-- The inner radius. -/
  pos : 0 < r
  /-- The outer radius. -/
  lt : r < R
  /-- The outer disc lies in the chart. -/
  target : closedBall (chartAt ℂ M.base M.base) R ⊆ (chartAt ℂ M.base).target
  /-- The disc of the model. -/
  disc_subset : M.disc ⊆ M.roundDisc r
  /-- The circles. -/
  circle_off : ∀ i, Disjoint (range (M.circle i)) (M.roundDisc R)

variable {M} {r R : ℝ}

/-- The round discs grow. -/
theorem roundDisc_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : M.roundDisc ρ ⊆ M.roundDisc ρ' :=
  image_mono (closedBall_subset_closedBall h)

/-- The round discs inside the outer one are closed. -/
theorem IsRound.isClosed_roundDisc (h : M.IsRound r R) {ρ : ℝ} (hρ : ρ ≤ R) :
    IsClosed (M.roundDisc ρ) :=
  have := M.isOfType.t2Space
  ((isCompact_closedBall _ ρ).image_of_continuousOn
    ((chartAt ℂ M.base).continuousOn_symm.mono
      ((closedBall_subset_closedBall hρ).trans h.target))).isClosed

/-- The standard circles are off the round discs. -/
theorem IsRound.notMem_circle (h : M.IsRound r R) {ρ : ℝ} (hρ : ρ ≤ R) {x : M.Surface}
    (hx : x ∈ M.roundDisc ρ) : x ∉ ⋃ i, range (M.circle i) := fun hh => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  exact disjoint_left.1 (h.circle_off i) hi (roundDisc_mono hρ hx)

/-- The stems have no interior. -/
theorem interior_iUnion_stem : interior (⋃ i, range (M.stem i)) = ∅ :=
  interior_iUnion_eq_empty (fun i => (M.isCompact_range_stem i).isClosed) M.stem_thin

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {z : S}
  {a : Fin n → Circle → S}

/-- **The first system.**  The standard system is carried to a given one so that the base points
and the middle round disc avoid a closed set that meets the system in finitely many points, and
given points of that set off the system avoid the stems. -/
theorem exists_carrier (h : M.IsRound r R) (ha : IsPointedSystem z a) {B : Set S} (hB : IsClosed B)
    (hzB : z ∉ B) (hfin : ((⋃ i, range (a i)) ∩ B).Finite) {Q : Set S} (hQ : Q.Finite)
    (hQB : Q ⊆ B) (hQA : Disjoint Q (⋃ i, range (a i))) :
    ∃ e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧ e M.base = z ∧
      (∀ i, e '' range (M.circle i) = range (a i)) ∧ (∀ i, e (M.basePoint i) ∉ B) ∧
      (∀ x ∈ M.roundDisc ((r + R) / 2), e x ∉ B) ∧
      ∀ q ∈ Q, e.symm q ∉ ⋃ i, range (M.stem i) := by
  obtain ⟨hr, hrR, htgt, -, -⟩ := id h
  have := SmoothEmbedding.isManifold_real M.Surface
  have := SmoothEmbedding.isManifold_real S
  have := ha.isOfType.compactSpace
  have hM := M.isPointedSystem_circle
  set κ := chartAt ℂ M.base
  set w := κ M.base
  have hbaseD : M.base ∈ M.roundDisc r :=
    ⟨w, mem_closedBall_self hr.le, κ.left_inv (mem_chart_source ℂ M.base)⟩
  set CC := ⋃ i, range (M.circle i)
  have hCCc : IsClosed CC := hM.isClosed_iUnion
  obtain ⟨e₀, he₀, he₀z, he₀a⟩ := hM.exists_transport ha
  have hu : ∀ i, ∃ u, e₀ (M.circle i u) ∉ B := fun i => by
    refine exists_notMem_of_finite (c := fun u => e₀ (M.circle i u))
      (e₀.injective.comp (hM.isSmoothEmbedding i).isEmbedding.injective) (hfin.subset ?_)
    rintro x ⟨⟨u, rfl⟩, hx⟩
    exact ⟨mem_iUnion.2 ⟨i, he₀a i ▸ mem_image_of_mem _ (mem_range_self u)⟩, hx⟩
  choose u hu using hu
  obtain ⟨kₐ, hkₐ, hkₐK, hkₐc⟩ := exists_turn hM.isSmoothEmbedding hM.disjoint
    (K := {M.base}) isClosed_singleton (fun i => disjoint_singleton_right.2 (hM.notMem i))
    fun i => Complex.arg (u i) - M.baseAngle i
  set e₁ := kₐ.trans e₀
  have he₁a : ∀ i, e₁ '' range (M.circle i) = range (a i) := fun i => by
    rw [← he₀a i]
    show (⇑e₀ ∘ ⇑kₐ) '' _ = _
    rw [image_comp]
    congr 1
    rw [← range_comp, show ⇑kₐ ∘ M.circle i = M.circle i ∘
      fun v => Circle.exp (Complex.arg (u i) - M.baseAngle i) * v from funext fun v => hkₐc i v]
    exact (MulAction.surjective (α := Circle) (β := Circle) _).range_comp _
  have he₁P : ∀ i, e₁ (M.basePoint i) ∉ B := fun i => by
    show e₀ (kₐ (M.circle i _)) ∉ B
    rw [hkₐc, ← Circle.exp_add, sub_add_cancel, Circle.exp_arg]
    exact hu i
  have he₁z : e₁ M.base = z := by
    show e₀ (kₐ M.base) = z
    rw [hkₐK _ rfl, he₀z]
  set r₁ := (r + R) / 2 with hr₁
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > 0, ∀ y ∈ ball w δ, e₁ (κ.symm y) ∉ B := by
    have hc : ContinuousAt (fun y => e₁ (κ.symm y)) w := e₁.continuous.continuousAt.comp
      (κ.continuousAt_symm (κ.map_source (mem_chart_source ℂ M.base)))
    have hw : e₁ (κ.symm w) ∈ Bᶜ := by
      rw [κ.left_inv (mem_chart_source ℂ M.base), he₁z]
      exact hzB
    exact Metric.mem_nhds_iff.1 (hc (hB.isOpen_compl.mem_nhds hw))
  obtain ⟨m, hm, hmout, hmsc⟩ := exists_chartScale M.base (r := r₁) (R := R)
    (c := min (δ / (2 * r₁)) 1) (by linarith) (by linarith)
    (lt_min (div_pos hδ (by linarith)) one_pos) (min_le_right _ _) htgt
  have hmCC : ∀ x ∈ CC, m x = x := fun x hx => hmout x fun h' => h.notMem_circle le_rfl h' hx
  set e₂ := m.trans e₁
  have he₂a : ∀ i, e₂ '' range (M.circle i) = range (a i) := fun i => by
    show (⇑e₁ ∘ ⇑m) '' _ = _
    rw [image_comp, show m '' range (M.circle i) = range (M.circle i) from
      (EqOn.image_eq fun x hx => hmCC x (mem_iUnion.2 ⟨i, hx⟩)).trans (image_id _), he₁a]
  have he₂D : ∀ x ∈ M.roundDisc r₁, e₂ x ∉ B := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y - w‖ ≤ r₁ := by simpa [dist_eq_norm] using hy
    show e₁ (m (κ.symm y)) ∉ B
    have h := hmsc (y - w) hy'
    rw [add_sub_cancel] at h
    rw [h]
    refine hδB _ ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_min (div_pos hδ (by linarith)).le zero_le_one)]
    calc min (δ / (2 * r₁)) 1 * ‖y - w‖ ≤ δ / (2 * r₁) * r₁ :=
          mul_le_mul (min_le_left _ _) hy' (norm_nonneg _) (div_pos hδ (by linarith)).le
      _ = δ / 2 := by field_simp [show r₁ ≠ 0 by rw [hr₁]; linarith]
      _ < δ := half_lt_self hδ
  have := hQ.to_subtype
  obtain ⟨kb, hkb, hkbA, hkbT⟩ := exists_nudge
    (hCCc.union (h.isClosed_roundDisc (ρ := r₁) (by linarith))) interior_iUnion_stem
    (x := fun q : Q => e₂.symm q) (e₂.symm.injective.comp Subtype.val_injective) fun q hq => by
      rcases hq with hq | hq
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        refine disjoint_left.1 hQA q.2 (mem_iUnion.2 ⟨i, ?_⟩)
        rw [← he₂a i]
        exact ⟨_, hi, e₂.apply_symm_apply _⟩
      · exact he₂D _ hq (by rw [e₂.apply_symm_apply]; exact hQB q.2)
  refine ⟨kb.trans e₂, det_trans_pos hkb (det_trans_pos hm (det_trans_pos hkₐ he₀)),
    ?_, fun i => ?_, fun i => ?_, fun x hx => ?_, fun q hq => hkbT ⟨q, hq⟩⟩
  · show e₁ (m (kb M.base)) = z
    rw [hkbA _ (Or.inr (roundDisc_mono (by linarith) hbaseD))]
    have h := hmsc 0 (by rw [norm_zero]; linarith)
    rw [mul_zero, add_zero, κ.left_inv (mem_chart_source ℂ M.base)] at h
    rw [h, he₁z]
  · show (⇑e₂ ∘ ⇑kb) '' _ = _
    rw [image_comp, show kb '' range (M.circle i) = range (M.circle i) from
      (EqOn.image_eq fun x hx => hkbA x (Or.inl (mem_iUnion.2 ⟨i, hx⟩))).trans (image_id _),
      he₂a]
  · have hP : M.basePoint i ∈ CC := mem_iUnion.2 ⟨i, mem_range_self _⟩
    show e₁ (m (kb (M.basePoint i))) ∉ B
    rw [hkbA _ (Or.inl hP), hmCC _ hP]
    exact he₁P i
  · show e₂ (kb x) ∉ B
    rw [hkbA x (Or.inr hx)]
    exact he₂D x hx

/-- **A further system.**  The standard system is carried to a system of the model off the middle
round disc by a map that fixes the inner one, takes given points of it as the images of the base
points and leaves given further points off the images of the stems. -/
theorem exists_mover (h : M.IsRound r R) {b : Fin n → Circle → M.Surface}
    (hb : IsPointedSystem M.base b)
    (hbD : ∀ x ∈ M.roundDisc ((r + R) / 2), x ∉ ⋃ i, range (b i)) {y : Fin n → M.Surface}
    (hy : ∀ i, y i ∈ range (b i)) {Q : Set M.Surface} (hQ : Q.Finite)
    (hQb : Disjoint Q (⋃ i, range (b i))) (hQD : Disjoint Q (M.roundDisc r)) :
    ∃ s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface, s ∈ M.fixedGroup ∧
      (∀ i, range (M.movedCircle s i) = range (b i)) ∧ (∀ i, s (M.basePoint i) = y i) ∧
      ∀ q ∈ Q, ∀ i, q ∉ range (s ∘ M.stem i) := by
  obtain ⟨hr, hrR, htgt, hdisc, -⟩ := id h
  have := SmoothEmbedding.isManifold_real M.Surface
  have := M.isOfType.compactSpace
  have := M.isOfType.t2Space
  have hM := M.isPointedSystem_circle
  set CC := ⋃ i, range (M.circle i)
  have hCCc : IsClosed CC := hM.isClosed_iUnion
  obtain ⟨s₀, hs₀, hs₀z, hs₀b⟩ := hM.exists_transport hb
  obtain ⟨s₁, hs₁, hs₁A, -, hs₁D⟩ := exists_fix_closedBall s₀ hs₀ hs₀z (A := CC)
    (s₀.toHomeomorph.isClosedMap _ hCCc) (r := r) (R := (r + R) / 2) hr (by linarith)
    ((closedBall_subset_closedBall (by linarith)).trans htgt) (by
      refine disjoint_left.2 fun x hx hxD => ?_
      rcases hx with hx | ⟨x, hx, rfl⟩
      · exact h.notMem_circle (by linarith) hxD hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact hbD _ hxD (mem_iUnion.2 ⟨i, hs₀b i ▸ mem_image_of_mem s₀ hi⟩))
  have hs₁b : ∀ i, s₁ '' range (M.circle i) = range (b i) := fun i => by
    rw [← hs₀b i]
    exact EqOn.image_eq fun x hx => hs₁A x (mem_iUnion.2 ⟨i, hx⟩)
  have hu' : ∀ i, ∃ t, s₁ (M.circle i t) = y i := fun i => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ : y i ∈ s₁ '' range (M.circle i) := by
      rw [hs₁b i]
      exact hy i
    exact ⟨t, ht⟩
  choose t ht using hu'
  obtain ⟨k₁, hk₁, hk₁D, hk₁c⟩ := exists_turn hM.isSmoothEmbedding hM.disjoint
    (h.isClosed_roundDisc hrR.le)
    (fun i => (h.circle_off i).mono_right (roundDisc_mono hrR.le))
    fun i => Complex.arg (t i) - M.baseAngle i
  set s₂ := k₁.trans s₁
  have hs₂c : ∀ i, s₂ '' range (M.circle i) = range (b i) := fun i => by
    rw [← hs₁b i]
    show (⇑s₁ ∘ ⇑k₁) '' _ = _
    rw [image_comp]
    congr 1
    rw [← range_comp, show ⇑k₁ ∘ M.circle i = M.circle i ∘
      fun w => Circle.exp (Complex.arg (t i) - M.baseAngle i) * w from funext fun w => hk₁c i w]
    exact (MulAction.surjective (α := Circle) (β := Circle) _).range_comp _
  have hs₂D : ∀ x ∈ M.roundDisc r, s₂ x = x := fun x hx => by
    show s₁ (k₁ x) = x
    rw [hk₁D x hx, hs₁D x hx]
  have hs₂P : ∀ i, s₂ (M.basePoint i) = y i := fun i => by
    show s₁ (k₁ (M.circle i _)) = y i
    rw [hk₁c, ← Circle.exp_add, sub_add_cancel, Circle.exp_arg, ht]
  have := hQ.to_subtype
  obtain ⟨k₂, hk₂, hk₂A, hk₂T⟩ := exists_nudge (hCCc.union (h.isClosed_roundDisc hrR.le))
    interior_iUnion_stem (x := fun q : Q => s₂.symm q)
    (s₂.symm.injective.comp Subtype.val_injective) fun q hq => by
      rcases hq with hq | hq
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        refine disjoint_left.1 hQb q.2 (mem_iUnion.2 ⟨j, ?_⟩)
        rw [← hs₂c j]
        exact ⟨_, hj, s₂.apply_symm_apply _⟩
      · have h' := hs₂D _ hq
        rw [s₂.apply_symm_apply] at h'
        exact disjoint_left.1 hQD q.2 (h' ▸ hq)
  refine ⟨k₂.trans s₂, ⟨fun x _ => det_trans_pos hk₂ (det_trans_pos hk₁ hs₁) x,
    fun x hx => ?_⟩, fun i => ?_, fun i => ?_, fun q hq i => ?_⟩
  · show s₂ (k₂ x) = x
    rw [hk₂A x (Or.inr (hdisc hx)), hs₂D x (hdisc hx)]
  · show range ((⇑s₂ ∘ ⇑k₂) ∘ M.circle i) = _
    rw [range_comp, image_comp ⇑s₂,
      (EqOn.image_eq (f₂ := id) fun x hx => hk₂A x (Or.inl (mem_iUnion.2 ⟨i, hx⟩))),
      image_id, hs₂c]
  · show s₂ (k₂ _) = _
    rw [hk₂A (M.basePoint i) (Or.inl (mem_iUnion.2 ⟨i, mem_range_self _⟩)), hs₂P]
  · rintro ⟨w, hw⟩
    refine hk₂T ⟨q, hq⟩ (mem_iUnion.2 ⟨i, w, ?_⟩)
    simp only [comp_apply] at hw
    show M.stem i w = k₂.symm (s₂.symm q)
    rw [← hw]
    simp

/-- **Crossings are read back**: systems read in a model through a diffeomorphism cross there. -/
theorem isTransversePair_of_ranges {b : Fin n → Circle → S} (ha : IsPointedSystem z a)
    (hb : IsPointedSystem z b) (hab : CurveFamily.Crosses a b)
    {e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hae : ∀ i, range (e ∘ M.circle i) = range (a i))
    (hsb : ∀ i, range (e ∘ M.movedCircle s i) = range (b i)) :
    IsTransversePair M.circle (M.movedCircle s) := by
  have := SmoothEmbedding.isManifold_real M.Surface
  have := SmoothEmbedding.isManifold_real S
  have := ha.isOfType.compactSpace
  have hM := M.isPointedSystem_circle
  have hec := hM.diffeomorph_comp e
  have hes := (hM.diffeomorph_comp s).diffeomorph_comp e
  have hswap : ∀ x y : ℂ, ((starRingEnd ℂ) x * y).im = -((starRingEnd ℂ) y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  have h₂ : CurveFamily.Crosses (fun i => e ∘ M.circle i) fun i => e ∘ M.movedCircle s i := by
    intro i j u v huv
    refine HS.transverse_of_range_eq (hec.isSmoothEmbedding i) (hb.isSmoothEmbedding j)
      (hes.isSmoothEmbedding j) (hsb j) (fun u v huv' => ?_) huv
    rw [hswap, neg_ne_zero]
    refine HS.transverse_of_range_eq (hb.isSmoothEmbedding j) (ha.isSmoothEmbedding i)
      (hec.isSmoothEmbedding i) (hae i) (fun v u h => ?_) huv'.symm
    rw [hswap, neg_ne_zero]
    exact hab i j u v h.symm
  have key : ∀ x : ℝ, x ≠ 0 → (SignType.sign x : ℤ) ≠ 0 := fun x hx => by
    rcases lt_or_gt_of_ne hx with hl | hl
    · simp [sign_neg hl]
    · simp [sign_pos hl]
  have h₃ : IsTransversePair (fun i => e ∘ M.circle i) fun i => e ∘ M.movedCircle s i :=
    fun i j t t' h => key _ (h₂ i j t t' h)
  have h₄ := GradingAgreement.isTransversePair_diffeomorph_comp e.symm
    (fun i => (hec.isSmoothEmbedding i).contMDiff) (fun i => (hes.isSmoothEmbedding i).contMDiff)
    h₃
  simp only [← comp_assoc, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, id_comp]
    at h₄
  exact h₄

/-- A system read through a diffeomorphism. -/
theorem mem_range_symm_comp {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (c : Circle → T) {p : M.Surface} :
    p ∈ range (e.symm ∘ c) ↔ e p ∈ range c := by
  refine ⟨fun ⟨t, ht⟩ => ⟨t, ?_⟩, fun ⟨t, ht⟩ => ⟨t, ?_⟩⟩
  · rw [← ht]
    simp
  · simp [ht]

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
