/-
Isomorphisms of bundles over orbifolds, chosen measurably.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.MeasurablePoint

/-!
# Measurable isomorphisms of bundles

An isomorphism of bundles over orbifolds is given near each point by lifts to the manifolds.  At the
singular points the lifts are not unique, so the matrices between the frames and the isomorphisms of
the fibres may be chosen there in a measurable way.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCoveredLift.exists_isCoveredLift`: a lift near another
  point.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.exists_measurable_fibres`: isomorphisms of the
  fibres.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.exists_measurable`: the same with the frames.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.exists_measurable_of_isIdentification`: the
  identity where the bundles are already identified.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {y : Cover I' X'}

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {U U₁ : X' → V ≃ₗᵢ[ℝ] V}
  {W : Cover I' X' → V ≃ₗᵢ[ℝ] V}

/-- **A lift of an isomorphism near another point** of its domain.  The isomorphism of the fibre
over this point is that of the lift. -/
theorem MetricBundle.IsCoveredLift.exists_isCoveredLift (h : F'.IsCoveredLift F j U x e W)
    (hy : y ∈ e.source)
    (hU : ∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → U₁ (proj z) = U (proj z))
    (hy' : U₁ (proj y) = W y) : ∃ e₁ W₁, F'.IsCoveredLift F j U₁ (proj y) e₁ W₁ ∧
      e ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] move (base (e y)) ∘ e₁ := by
  obtain ⟨e₁, h₁, h2⟩ := h.toIsLift.exists_comp_move_eventuallyEq hy
  have hk := T.cover.mem_source_index (e₁ (lift (proj y)))
  have hl := T'.cover.mem_source_index (lift (proj y))
  set k := T.cover.index (e₁ (lift (proj y)))
  set l := T'.cover.index (lift (proj y))
  have hm := isMatched_base y
  have hm' : IsMatched (base (e y)) (e₁ (lift (proj y))) := by
    rw [h₁.apply_lift, ← h.proj_apply hy]
    exact isMatched_base (e y)
  have hc : ContinuousAt (move (base y)) (lift (proj y)) := (move (base y)).continuousAt hm.1
  have hc₁ : ContinuousAt e₁ (lift (proj y)) := (h₁.contMDiffAt h₁.lift_mem_source).continuousAt
  obtain ⟨s, hs, hso, hys⟩ := eventually_nhds_iff.1 ((e₁.open_source.eventually_mem
    h₁.lift_mem_source).and (((move (base y)).open_source.eventually_mem hm.1).and
      ((hc.eventually (e.open_source.mem_nhds (by rwa [move_base]))).and (h2.and
        ((hc₁.eventually ((move (base (e y))).open_source.mem_nhds hm'.1)).and
          ((hc₁.eventually ((T.cover.isOpen_source k).mem_nhds hk)).and
            ((T'.cover.isOpen_source l).eventually_mem hl)))))))
  set k' := T.carry (base (e y)) k
  set l' := T'.carry (base y) l
  let W₁ (w : Cover I' X') : V ≃ₗᵢ[ℝ] V := (F'.cover.turn l w).trans
    ((F'.cover.turn l' (move (base y) w)).symm.trans ((W (move (base y) w)).trans
      ((F.cover.turn k' (e (move (base y) w))).trans (F.cover.turn k (e₁ w)).symm)))
  have hW {w : Cover I' X'} (hw : w ∈ s) (hw' : w ∈ insert (lift (proj y)) regular) :
      W₁ w = W (move (base y) w) := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hs w hw
    have h4 : IsMatched (base y) w := hw'.elim (fun h => h ▸ hm) fun h => ⟨a1, .inl h⟩
    have h5 : IsMatched (base (e y)) (e₁ w) := hw'.elim (fun h => h ▸ hm')
      fun h => ⟨a4, .inl ((h₁.mem_regular_iff a0).2 h)⟩
    have h6 : F'.cover.turn l' (move (base y) w) = F'.cover.turn l w := F'.turn_carry h4 a6
    have h7 : F.cover.turn k' (e (move (base y) w)) = F.cover.turn k (e₁ w) :=
      (congrArg (F.cover.turn k') a3).trans (F.turn_carry h5 a5)
    refine LinearIsometryEquiv.ext fun p => ?_
    simp [W₁, h6, h7]
  refine ⟨e₁.restrOpen s hso, W₁, ⟨h₁.restr hso hys, fun k₂ l₂ w hw hk₂ hl₂ => ?_,
    fun {w} hw hw' => ?_⟩, h2⟩
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hs w hw.2
    have h4 : e (move (base y) w) ∈ T.cover.source k' := by
      rw [show e (move (base y) w) = move (base (e y)) (e₁ w) from a3]
      exact T.mem_source_carry a4 a5
    have h5 := (h.isCovered k' l' _ a2 h4 (T'.mem_source_carry a1 a6)).comp w
      ((contMDiffOn_move (base y)).contMDiffAt ((move (base y)).open_source.mem_nhds a1))
    refine (((F.cover.contMDiffAt_change hk₂ a5).comp w (h₁.contMDiffAt a0)).clm_comp
      (h5.clm_comp (F'.cover.contMDiffAt_change a6 hl₂))).congr_of_eventuallyEq (.of_forall
        fun z => ContinuousLinearMap.ext fun p => ?_)
    show F.cover.turn k₂ (e₁ z) (W₁ z ((F'.cover.turn l₂ z).symm p)) = _
    simp [W₁, InstantonKnot.MetricBundle.change_apply, InstantonKnot.MetricBundle.readMap]
  · obtain ⟨a0, a1, a2, -⟩ := hs w hw.2
    rw [hW hw.2 hw']
    obtain rfl | hr := hw'
    · rw [move_base, proj_lift, hy']
    · rw [h.apply_eq a2 (.inr ((move_mem_regular_iff _ a1).2 hr)), proj_move _ a1,
        hU _ hr (h₁.proj_mem_source a0)]

/-- The isomorphisms of the fibres which are given by measurably chosen lifts are measurable. -/
private theorem exists_fibres [MeasurableSpace X] [BorelSpace X]
    {d : j.source → OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    {W : j.source → Cover I' X' → V ≃ₗᵢ[ℝ] V}
    (hd : ∀ x : j.source, F'.IsCoveredLift F j U x (d x) (W x))
    {f : ℕ → j.source} {k : X → ℕ} {b : X → Cover I X} (hk : Measurable k) (hb : Measurable b)
    (hz : ∀ x ∈ j.source, ∃ z ∈ (d (f (k (j x)))).source, proj z = x ∧
      d (f (k (j x))) z = b (j x)) :
    ∃ R : X → V ≃ₗᵢ[ℝ] V, (∀ p, @Measurable X V _ (borel V) fun y => R y p) ∧
      (∀ x ∈ j.source, ∀ z ∈ (d (f (k (j x)))).source, d (f (k (j x))) z = b (j x) →
        R (j x) = W (f (k (j x))) z) ∧
      (∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = U (proj z)) ∧
      ∀ y ∉ j.target, R y = .refl ℝ V := by
  classical
  borelize V
  choose w hw hw' using fun n => InstantonKnot.MetricBundle.measurable_of_isCovered
    (hd (f n)).isCovered
  let R (y : X) : V ≃ₗᵢ[ℝ] V :=
    if y ∈ j.target then W (f (k y)) ((d (f (k y))).symm (b y)) else .refl ℝ V
  have hR {x : X'} (hx : x ∈ j.source) {z : Cover I' X'} (hz : z ∈ (d (f (k (j x)))).source)
      (hdz : d (f (k (j x))) z = b (j x)) : R (j x) = W (f (k (j x))) z := by
    simp only [R, if_pos (j.map_source hx), ← hdz, (d (f (k (j x)))).left_inv hz]
  refine ⟨R, fun p => ?_, fun x hx z => hR hx, fun z hr hx => ?_, fun y hy => if_neg hy⟩
  · have h1 : (fun y => R y p) = fun y => if y ∈ j.target then w (k y) p (b y) else p :=
        funext fun y => by
      by_cases hy : y ∈ j.target
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
        obtain ⟨z, hz, -, hdz⟩ := hz x hx
        rw [if_pos hy, hw' _ _ _ (hdz ▸ (d _).map_source hz), hR hx hz hdz, ← hdz,
          (d _).left_inv hz]
      · simp only [R, if_neg hy]
        rfl
    rw [h1]
    refine Measurable.ite j.open_target.measurableSet ?_ measurable_const
    refine (measurable_from_prod_countable_right (f := fun z : ℕ × Cover I X => w z.1 p z.2)
      fun n => ?_).comp (hk.prodMk hb)
    have h2 := hw n p
    rwa [← BorelSpace.measurable_eq] at h2
  · obtain ⟨y, hy, hyz, hdy⟩ := hz _ hx
    have h1 : y ∈ regular := by rwa [← lift_mem_regular_iff, hyz, lift_mem_regular_iff]
    rw [hR hx hy hdy, (hd _).apply_eq hy (.inr h1), hyz]

/-- **Measurable isomorphisms of the fibres.**  An isomorphism of bundles over `j` is given by
measurable isomorphisms of the fibres, which at the regular points are the given ones. -/
theorem MetricBundle.IsCovered.exists_measurable_fibres (hU : F'.IsCovered F j U) :
    ∃ R : X → V ≃ₗᵢ[ℝ] V, (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧
      F'.IsCovered F j (R ∘ j) ∧
      (∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = U (proj z)) ∧
      ∀ y ∉ j.target, R y = .refl ℝ V := by
  obtain h0 | h0 := j.source.eq_empty_or_nonempty
  · exact ⟨fun _ => .refl ℝ V, fun _ => @measurable_const _ _ (borel V) (borel X) _,
      fun x hx => absurd hx (h0 ▸ notMem_empty x),
      fun z _ hz => absurd hz (h0 ▸ notMem_empty _), fun _ _ => rfl⟩
  choose d W hd using fun x : j.source => hU x x.2
  borelize X V
  obtain ⟨f, k, b, hk, hb, hz⟩ := exists_measurable_lift h0 fun x => (hd x).toIsLift
  obtain ⟨R, hm, hR, hRU, h1⟩ := exists_fibres hd hk hb hz
  refine ⟨R, hm, fun x hx => ?_, hRU, h1⟩
  obtain ⟨z, hz, rfl, hdz⟩ := hz x hx
  obtain ⟨e, W₁, he, -⟩ := (hd _).exists_isCoveredLift hz (U₁ := R ∘ j) hRU (hR _ hx _ hz hdz)
  exact ⟨e, W₁, he⟩

/-- **Measurable isomorphisms.**  An isometry which is covered by an isomorphism of bundles is given
near each point by lifts whose rotations of the frames and isomorphisms of the fibres are
measurable.  At the regular points the isomorphisms are the given ones. -/
theorem MetricBundle.IsCovered.exists_measurable [I'.Boundaryless] (hU : F'.IsCovered F j U)
    (hj : T'.IsIsometry T j) : ∃ (S : X → Matrix (Fin n) (Fin n) ℝ) (R : X → V ≃ₗᵢ[ℝ] V),
      ((∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        ∀ i l, Measurable[borel X] fun y => S y i l) ∧
      (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧
      (∀ x ∈ j.source, ∃ e W, F'.IsCoveredLift F j (R ∘ j) x e W ∧
        T'.cover.derivMatrix T.cover e (lift x) = S (j x)) ∧
      (∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = U (proj z)) ∧
      ∀ y ∉ j.target, S y = 1 ∧ R y = .refl ℝ V := by
  classical
  obtain h0 | h0 := j.source.eq_empty_or_nonempty
  · exact ⟨fun _ => 1, fun _ => .refl ℝ V, ⟨fun _ => one_mem _, fun _ _ => measurable_const⟩,
      fun _ => @measurable_const _ _ (borel V) (borel X) _,
      fun x hx => absurd hx (h0 ▸ notMem_empty x),
      fun z _ hz => absurd hz (h0 ▸ notMem_empty _), fun _ _ => ⟨rfl, rfl⟩⟩
  choose d W hd using fun x : j.source => hU x x.2
  borelize X V
  obtain ⟨f, k, b, hk, hb, hz⟩ := exists_measurable_lift h0 fun x => (hd x).toIsLift
  obtain ⟨R, hRm, hR, hRU, h1⟩ := exists_fibres hd hk hb hz
  choose S₀ hS₀ hm hT _ using fun n => InstantonKnot.MetricFrame.IsIsometry.exists_regauge
    (T' := T'.cover) (T := T.cover) (j := d (f n)) ⟨(hd _).contMDiffOn, (hd _).contMDiffOn_symm,
      fun z hz => ⟨_, hj.derivMatrix_mem (hd _).toIsLift hz,
        InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover (d (f n)) z⟩⟩
  let S (y : X) : Matrix (Fin n) (Fin n) ℝ := if y ∈ j.target then S₀ (k y) (b y) else 1
  refine ⟨S, R, ⟨fun y => ?_, fun i l => ?_⟩, hRm, fun x hx => ?_, hRU,
    fun y hy => ⟨if_neg hy, h1 y hy⟩⟩
  · by_cases hy : y ∈ j.target
    · simpa only [S, if_pos hy] using hS₀ _ _
    · simpa only [S, if_neg hy] using one_mem _
  · have h1 : (fun y => S y i l) = fun y => if y ∈ j.target then S₀ (k y) (b y) i l else
        (1 : Matrix (Fin n) (Fin n) ℝ) i l := funext fun y => by
      by_cases hy : y ∈ j.target
      · simp only [S, if_pos hy]
      · simp only [S, if_neg hy]
    rw [h1]
    refine Measurable.ite j.open_target.measurableSet ?_ measurable_const
    refine (measurable_from_prod_countable_right (f := fun z : ℕ × Cover I X => S₀ z.1 z.2 i l)
      fun n => ?_).comp (hk.prodMk hb)
    have h2 := hm n i l
    rwa [← BorelSpace.measurable_eq] at h2
  · obtain ⟨z, hz, rfl, hdz⟩ := hz x hx
    obtain ⟨e, W₁, he, h3⟩ := (hd _).exists_isCoveredLift hz (U₁ := R ∘ j) hRU (hR _ hx _ hz hdz)
    refine ⟨e, W₁, he, ((hd _).derivMatrix_eq_of_eventuallyEq T' T hz he.toIsLift h3).symm.trans ?_⟩
    have h5 : S (j (proj z)) = S₀ (k (j (proj z))) (d (f (k (j (proj z)))) z) := by
      rw [hdz]
      exact if_pos (j.map_source hx)
    rw [h5]
    exact T.cover.eq_of_sum_smul_frame_eq (x := d (f (k (j (proj z)))) z) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover _ z i).symm.trans
        ((hT _).mfderiv_frame i z hz)

/-- **Measurable isomorphisms** for bundles which are already identified on a part.  There they are
the identity. -/
theorem MetricBundle.IsCovered.exists_measurable_of_isIdentification [I'.Boundaryless]
    (hU : F'.IsCovered F j fun _ => .refl ℝ V) (hj : T'.IsIsometry T j) {D : Set X}
    (hD : IsOpen D) {s : Set X'} (hs : IsOpen s) (h : F'.IsIdentification F (j.restrOpen s hs))
    (hsD : ∀ x ∈ j.source, j x ∈ D → x ∈ s) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ) (R : X → V ≃ₗᵢ[ℝ] V),
      ((∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        ∀ i l, Measurable[borel X] fun y => S y i l) ∧
      (∀ p, @Measurable X V (borel X) (borel V) fun y => R y p) ∧
      (∀ x ∈ j.source, ∃ e W, F'.IsCoveredLift F j (R ∘ j) x e W ∧
        T'.cover.derivMatrix T.cover e (lift x) = S (j x)) ∧
      (∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → R (j (proj z)) = .refl ℝ V) ∧
      ∀ y, y ∉ j.target ∨ y ∈ D → S y = 1 ∧ R y = .refl ℝ V := by
  classical
  obtain ⟨S, R, ⟨hS, hSm⟩, hRm, hlift, hRU, h1⟩ := hU.exists_measurable hj
  have hR {z : Cover I' X'} (hz : z ∈ regular) (hx : proj z ∈ j.source) :
      D.piecewise (fun _ => .refl ℝ V) R (j (proj z)) = .refl ℝ V := by
    by_cases h2 : j (proj z) ∈ D
    · exact piecewise_eq_of_mem _ _ _ h2
    · rw [piecewise_eq_of_notMem _ _ _ h2, hRU z hz hx]
  borelize X V
  refine ⟨D.piecewise (fun _ => 1) S, D.piecewise (fun _ => .refl ℝ V) R, ⟨fun y => ?_,
    fun i l => ?_⟩, fun p => ?_, fun x hx => ?_, fun z hz hx => hR hz hx, fun y hy => ?_⟩
  · by_cases h2 : y ∈ D
    · rw [piecewise_eq_of_mem _ _ _ h2]
      exact one_mem _
    · rw [piecewise_eq_of_notMem _ _ _ h2]
      exact hS y
  · rw [show (fun y => D.piecewise (fun _ => 1) S y i l) = _ from funext fun y =>
      apply_piecewise D _ _ fun _ (B : Matrix (Fin n) (Fin n) ℝ) => B i l]
    exact Measurable.piecewise hD.measurableSet measurable_const (hSm i l)
  · rw [show (fun y => D.piecewise (fun _ => .refl ℝ V) R y p) = _ from funext fun y =>
      apply_piecewise D _ _ fun _ (U : V ≃ₗᵢ[ℝ] V) => U p]
    exact Measurable.piecewise hD.measurableSet measurable_const (hRm p)
  · by_cases h2 : j x ∈ D
    · obtain ⟨e, he⟩ := h x ⟨hx, hsD x hx h2⟩
      obtain ⟨t, ht, W, hxt, h3⟩ := he.exists_isCoveredLift
      refine ⟨_, W, ⟨h3.toIsLift.congr fun z hz => ⟨(h3.proj_mem_source hz).1, rfl⟩, h3.isCovered,
        fun {z} hz hz' => ?_⟩, ?_⟩
      · rw [h3.apply_eq hz hz']
        obtain rfl | hr := hz'
        · rw [proj_lift, Function.comp_apply, piecewise_eq_of_mem _ _ _ h2]
        · exact (hR hr (h3.proj_mem_source hz).1).symm
      · rw [piecewise_eq_of_mem _ _ _ h2]
        refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
          (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover _ _ i).symm.trans
            ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans ?_)
        simp [Matrix.one_apply]
    · obtain ⟨e, W, he, h3⟩ := hlift x hx
      refine ⟨e, W, ⟨he.toIsLift, he.isCovered, fun {z} hz hz' => ?_⟩, ?_⟩
      · obtain rfl | hr := hz'
        · rw [he.apply_eq hz (mem_insert _ _), proj_lift, Function.comp_apply,
            Function.comp_apply, piecewise_eq_of_notMem _ _ _ h2]
        · exact (he.apply_eq hz (.inr hr)).trans
            ((hRU z hr (he.proj_mem_source hz)).trans (hR hr (he.proj_mem_source hz)).symm)
      · rw [piecewise_eq_of_notMem _ _ _ h2, h3]
  · by_cases h2 : y ∈ D
    · exact ⟨piecewise_eq_of_mem _ _ _ h2, piecewise_eq_of_mem _ _ _ h2⟩
    · rw [piecewise_eq_of_notMem _ _ _ h2, piecewise_eq_of_notMem _ _ _ h2]
      exact h1 y (hy.resolve_right h2)

end

end FurtherProofs.Orbifold
