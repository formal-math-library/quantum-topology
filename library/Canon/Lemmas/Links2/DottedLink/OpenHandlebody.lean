/-
The interior of the handlebody of a link with dotted components.
-/
import Canon.Lemmas.Links2.DottedLink.TraceInterior
import Canon.Published2.DottedLink.Handlebody
import Canon.WRT.LinkTrace

/-!
# The open handlebody of a link with dots

* `Published2.DottedLink.IsOpenHandlebody.isOpenEmbedding`: the dotted ball is an open part of it;
* `Published2.DottedLink.IsOpenHandlebody.gluing`: the handles are glued to the ball along the tube;
* `Published2.DottedLink.IsOpenHandlebody.congr`: the values of the maps off the interior play no
  part.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.DottedLink

variable {n : ℕ} {r : ℝ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K) {m : ℕ} (f : Fin m → Fin n) {d : Set (Fin n)}
  {Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- If all components carry a dot, the handlebody is the dotted ball, which lies in `ℝ⁴`. -/
theorem isOpenHandlebody_univ (hr : 0 < r) (hr1 : r < 1) (h : IsSpanningDiscs K univ Δ)
    (η : Fin n → ℂ × ℂ → _) : IsOpenHandlebody r T univ Δ (fun p => p) η := by
  let f : Fin 0 ↪ Fin n := ⟨Fin.elim0, fun i => i.elim0⟩
  have hS : ∀ p, Kirby.Trace.ball _ p ∈ openHandlebody r T f univ Δ ↔ p.1 ∈ dottedBall r univ Δ := by
    intro p
    rw [mem_dottedBall_iff]
    constructor
    · intro hx
      refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).lt_of_ne fun hp => ?_),
        hx.2 p rfl⟩
      exact hx.1 ((ball_mem_surgeredSphere_iff T f f.injective).2
        ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, fun j => j.elim0, rfl⟩)
    · refine fun hp => ⟨fun hx => ?_, fun q hq => ?_⟩
      · obtain ⟨x, -, hx⟩ := (ball_mem_surgeredSphere_iff T f f.injective).1 hx
        exact (mem_ball_zero_iff.1 hp.1).ne ((congrArg norm hx).trans (norm_eq_of_mem_sphere x))
      · rw [Kirby.Trace.ball_injective _ hq]
        exact hp.2
  obtain ⟨φ, hφ, hg⟩ := exists_isOpenEmbedding_of_isEmpty T f
    (isOpen_dottedBall finite_univ h.continuousOn) (fun p hp => ball_subset_closedBall hp.1) hS
  exact ⟨⟨hr, hr1⟩, h, 0, f, φ, by simp [f], hφ, hg, fun j => j.elim0⟩

/-- The points of the dotted ball lie in the open handlebody. -/
theorem ball_mem_openHandlebody (hf : Function.Injective f)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p.1 ∈ dottedBall r d Δ) :
    Kirby.Trace.ball _ p ∈ openHandlebody r T f d Δ := by
  refine ⟨fun hx => ?_, fun q hq => ?_⟩
  · obtain ⟨x, -, hx⟩ := (ball_mem_surgeredSphere_iff T f hf).1 hx
    have h2 : ‖p.1‖ = 1 := (congrArg norm hx).trans (norm_eq_of_mem_sphere x)
    exact (mem_ball_zero_iff.1 hp.1).ne h2
  · rw [Kirby.Trace.ball_injective _ hq]
    exact (mem_dottedBall_iff.1 hp).2

/-- The points of the ball in the open handlebody lie in the dotted ball or in an open solid
torus. -/
theorem ball_mem_openHandlebody_imp (hf : Function.Injective f)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Kirby.Trace.ball _ p ∈ openHandlebody r T f d Δ) :
    p.1 ∈ dottedBall r d Δ ∪ ⋃ i ∈ range f, Subtype.val '' (T i '' (univ ×ˢ ball 0 1)) := by
  rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
  · exact Or.inl (mem_dottedBall_iff.2 ⟨mem_ball_zero_iff.2 h, hp.2 p rfl⟩)
  · have hx := mt (ball_mem_surgeredSphere_iff T f hf).2 hp.1
    simp only [Kirby.Trace.exterior, mem_ofPred_eq, not_exists, not_and] at hx
    have hx := mt (hx ⟨p.1, mem_sphere_zero_iff_norm.2 h⟩) (not_not.2 rfl)
    push Not at hx
    obtain ⟨j, a, b, hb, he⟩ := hx
    refine Or.inr (mem_iUnion₂.2 ⟨f j, mem_range_self j, _,
      ⟨(_, b.1), ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, rfl⟩, congrArg Subtype.val he⟩)

/-- The points of the handles `D² × D²` with second coordinate in the open disc lie in the open
handlebody. -/
theorem handle_mem_openHandlebody (hf : Function.Injective f) (hr : 0 < r) (hr1 : r < 1)
    (h : IsSpanningDiscs K d Δ) {j : Fin m} (hj : f j ∉ d)
    {q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (hq : ‖(q.2 : ℂ)‖ < 1) :
    Kirby.Trace.handle _ j q ∈ openHandlebody r T f d Δ := by
  refine ⟨handle_notMem_surgeredSphere T f hf hq, fun p hp i hi hp' => ?_⟩
  obtain ⟨a, -, ha⟩ := eq_tube_of_ball_eq_handle T f hp
  obtain ⟨t, ht⟩ := exists_eq_of_mem_pushedDisc h hr.le hr1 hi (ha ▸ hp')
  rw [← T.core, ← Circle.exp_arg a, Kirby.attachingMap_exp] at ht
  exact hj ((T.injective ht).1 ▸ hi)

variable {T f} {X : Type*} [TopologicalSpace X] {g : EuclideanSpace ℝ (Fin 4) → X}
  {η : Fin n → ℂ × ℂ → X}

/-- The map of the ball embeds the dotted ball as an open subset. -/
theorem IsOpenHandlebody.isOpenEmbedding (h : IsOpenHandlebody r T d Δ g η) :
    IsOpenEmbedding fun p : dottedBall r d Δ => g p := by
  obtain ⟨-, h, m, f, φ, hf, hφ, hg, -⟩ := h
  have hb := Kirby.Trace.isClosedEmbedding_ball (fun j => Kirby.attachingMap T (f j))
    fun j => Kirby.continuous_attachingMap T (f j)
  let c : dottedBall r d Δ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    ⟨p.1, ball_subset_closedBall p.2.1⟩
  let e : dottedBall r d Δ → openHandlebody r T f d Δ := fun p =>
    ⟨Kirby.Trace.ball _ (c p), ball_mem_openHandlebody T f f.injective p.2⟩
  have he : IsOpenEmbedding e := by
    have hc : IsEmbedding c := IsEmbedding.subtypeVal.codRestrict _ _
    refine ⟨(hb.isEmbedding.comp hc).codRestrict _ _, ?_⟩
    have hr : range e = Subtype.val ⁻¹' (Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j)) ''
        (Subtype.val ⁻¹' dottedBall r d Δ)) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨c p, p.2, rfl⟩
      · rintro ⟨q, hq, hx⟩
        exact ⟨⟨q.1, hq⟩, Subtype.ext hx⟩
    rw [hr]
    refine IsOpen.preimage continuous_subtype_val
      ((Kirby.Trace.isQuotientMap_mk _).isOpen_preimage.1 ?_)
    have ho : IsOpen (dottedBall r d Δ) := isOpen_dottedBall d.toFinite h.continuousOn
    refine isOpen_sum_iff.2 ⟨?_, ?_⟩
    · convert ho.preimage continuous_subtype_val using 1
      ext q
      refine ⟨fun ⟨q', hq', he⟩ => ?_, fun hq => ⟨q, hq, rfl⟩⟩
      rwa [← Kirby.Trace.ball_injective _ he]
    · convert isOpen_empty using 1
      refine eq_empty_of_forall_notMem fun ⟨j, q⟩ ⟨p, hp, he⟩ => ?_
      obtain ⟨a, -, ha⟩ := eq_tube_of_ball_eq_handle T f he
      exact (mem_ball_zero_iff.1 (ha ▸ hp.1)).ne (norm_eq_of_mem_sphere _)
  have hge : (fun p : dottedBall r d Δ => g p) = φ ∘ e := funext fun p => hg (c p) (e p) rfl
  exact hge ▸ hφ.comp he

/-- The handles are glued to the ball along the tube. -/
theorem IsOpenHandlebody.gluing (h : IsOpenHandlebody r T d Δ g η) {i : Fin n} (hi : i ∉ d) (t : ℝ)
    {b : ℂ} (hb : ‖b‖ < 1) : η i (Complex.exp (t * Complex.I), b) = g (T i (t, b)) := by
  obtain ⟨⟨hr, hr1⟩, h, m, f, φ, hf, -, hg, hη⟩ := h
  obtain ⟨j, rfl⟩ : i ∈ range f := hf ▸ hi
  have hm := handle_mem_openHandlebody T f f.injective hr hr1 h (j := j) hi
    (q := (⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
      ⟨b, mem_closedBall_zero_iff.2 hb.le⟩)) hb
  have hg' : Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j))
      ⟨_, sphere_subset_closedBall (Kirby.attachingMap T (f j) (Circle.exp t, ⟨b, _⟩)).2⟩ =
      Kirby.Trace.handle _ j (⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
        ⟨b, mem_closedBall_zero_iff.2 hb.le⟩) :=
    Quot.sound ⟨j, _, _, rfl, rfl⟩
  have h1 := hg _ ⟨_, hm⟩ hg'
  have h2 := hη j _ ⟨_, hm⟩ rfl
  rw [Kirby.attachingMap_exp] at h1
  exact h2.trans h1.symm

/-- The interior of every handle is embedded. -/
theorem IsOpenHandlebody.injOn (h : IsOpenHandlebody r T d Δ g η) {i : Fin n} (hi : i ∉ d) :
    InjOn (η i) (closedBall 0 1 ×ˢ ball 0 1) := by
  obtain ⟨⟨hr, hr1⟩, h, m, f, φ, hf, hφ, -, hη⟩ := h
  obtain ⟨j, rfl⟩ : i ∈ range f := hf ▸ hi
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ he
  have h1 := hη j (⟨a, ha⟩, ⟨b, ball_subset_closedBall hb⟩) ⟨_, handle_mem_openHandlebody T f
    f.injective hr hr1 h hi (mem_ball_zero_iff.1 hb)⟩ rfl
  have h2 := hη j (⟨a', ha'⟩, ⟨b', ball_subset_closedBall hb'⟩) ⟨_, handle_mem_openHandlebody T f
    f.injective hr hr1 h hi (mem_ball_zero_iff.1 hb')⟩ rfl
  have h3 := congrArg Subtype.val (hφ.injective (h1.symm.trans (he.trans h2)))
  have h4 := (eq_of_handle_eq_handle T f f.injective h3).2
  exact Prod.ext (congrArg (fun q => (q.1 : ℂ)) h4) (congrArg (fun q => (q.2 : ℂ)) h4)

/-- Only the values of the maps on the interior play a part. -/
theorem IsOpenHandlebody.congr {g' : EuclideanSpace ℝ (Fin 4) → X} {η' : Fin n → ℂ × ℂ → X}
    (h : IsOpenHandlebody r T d Δ g η)
    (hg : EqOn g g' (dottedBall r d Δ ∪ ⋃ i ∈ dᶜ, Subtype.val '' (T i '' (univ ×ˢ ball 0 1))))
    (hη : ∀ i ∉ d, EqOn (η i) (η' i) (closedBall 0 1 ×ˢ ball 0 1)) :
    IsOpenHandlebody r T d Δ g' η' := by
  obtain ⟨hr, h, m, f, φ, hf, hφ, hg', hη'⟩ := h
  refine ⟨hr, h, m, f, φ, hf, hφ, fun p x hp => ?_, fun j q x hq => ?_⟩
  · rw [← hg' p x hp]
    have hx := ball_mem_openHandlebody_imp T f f.injective (hp ▸ x.2)
    rw [hf] at hx
    exact (hg hx).symm
  · rw [← hη' j q x hq]
    refine (hη (f j) (hf ▸ mem_range_self j : f j ∈ dᶜ) ⟨q.1.2, ?_⟩).symm
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 q.2.2).lt_of_ne fun h1 => ?_)
    exact x.2.1 (hq ▸ Or.inr (mem_iUnion.2 ⟨j, q, h1, rfl⟩))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- The ball with the 2-handles of the components without a dot contains the open handlebody. -/
theorem isOpenHandlebody_of_isTwoHandlebodyData (hr : 0 < r) (hr1 : r < 1)
    (hΔ : IsSpanningDiscs K d Δ) {f : Fin m ↪ Fin n} (hf : range f = dᶜ)
    {φ : Kirby.Trace (Kirby.attachingMap (T.sublink f)) ≃ₜ W} {g : EuclideanSpace ℝ (Fin 4) → W}
    {η : Fin n → ℂ × ℂ → W}
    (h : Kirby.IsTwoHandlebodyData o (T.sublink f) φ g fun j => η (f j)) :
    IsOpenHandlebody r T d Δ g η := by
  let ψ : (Kirby.Trace fun j => Kirby.attachingMap T (f j)) ≃ₜ W := φ
  exact ⟨⟨hr, hr1⟩, hΔ, m, f, fun x => ψ x.1, hf, ψ.isOpenEmbedding.comp
    (isOpen_interior T f hΔ.continuousOn).isOpenEmbedding_subtypeVal,
    fun p x hp => (h.1 p).trans (congrArg ψ hp), fun j q x hq => (h.2.1 j q).trans (congrArg ψ hq)⟩

end Published2.DottedLink

end
