/-
The interior of the ball with 2-handles, without discs pushed into the ball.
-/
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Links2.DottedLink.PushedDiscs
import Canon.Published2.DottedLink.SpanningDiscs

/-!
# The interior of the ball with 2-handles

* `Published2.DottedLink.isOpen_interior`: the ball with 2-handles, without its boundary and without
  finitely many discs pushed into the ball, is open;
* `Published2.DottedLink.exists_isOpenEmbedding_of_isEmpty`: without 2-handles it lies in `ℝ⁴`;
* `Published2.DottedLink.tube_eq_of_gluing`: the tube along which a 2-handle is attached is
  determined by the maps of the ball and of the handle.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.DottedLink

variable {n : ℕ} {r : ℝ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K) {m : ℕ} (f : Fin m → Fin n) {d : Set (Fin n)}
  {Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The exterior of the open solid tori of some components is closed. -/
theorem isClosed_exterior : IsClosed (Kirby.Trace.exterior fun j => Kirby.attachingMap T (f j)) := by
  have h : Kirby.Trace.exterior (fun j => Kirby.attachingMap T (f j)) =
      (⋃ j, T (f j) '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ := by
    ext x
    simp only [Kirby.Trace.exterior, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun j => ⟨?_, ?_⟩
    · rintro h ⟨⟨t, b⟩, ⟨-, hb⟩, rfl⟩
      have hb' : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
      exact h (Circle.exp t) ⟨b, mem_closedBall_zero_iff.2 hb'.le⟩ hb'
        (Kirby.attachingMap_exp T (f j) t _)
    · rintro h a b hb rfl
      exact h ⟨(_, b.1), ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, rfl⟩
  rw [h]
  exact (isOpen_iUnion fun j => T.isOpenMap (f j) _ (isOpen_univ.prod isOpen_ball)).isClosed_compl

/-- The boundary of the ball with 2-handles is closed. -/
theorem isClosed_surgeredSphere :
    IsClosed (Kirby.Trace.surgeredSphere fun j => Kirby.attachingMap T (f j)) := by
  have := Kirby.Trace.t2Space (fun j => Kirby.attachingMap T (f j))
    fun j => Kirby.continuous_attachingMap T (f j)
  refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun j => ?_)
  · exact ((isClosed_exterior T f).isCompact.image ((Kirby.Trace.continuous_ball _).comp
      (continuous_subtype_val.subtype_mk _))).isClosed
  · have h : IsClosed {p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact (h.isCompact.image (Kirby.Trace.continuous_handle _ j)).isClosed

/-- The ball with 2-handles, without its boundary and without discs pushed into the ball, is
open. -/
theorem isOpen_interior (hc : ∀ i ∈ d, ContinuousOn (Δ i) (closedBall 0 1)) :
    IsOpen {x | x ∉ Kirby.Trace.surgeredSphere (fun j => Kirby.attachingMap T (f j)) ∧
      ∀ p, Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j)) p = x →
        ∀ i ∈ d, p.1 ∉ pushedDisc r (Δ i)} := by
  have := Kirby.Trace.t2Space (fun j => Kirby.attachingMap T (f j))
    fun j => Kirby.continuous_attachingMap T (f j)
  have h : {x | x ∉ Kirby.Trace.surgeredSphere (fun j => Kirby.attachingMap T (f j)) ∧
      ∀ p, Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j)) p = x →
        ∀ i ∈ d, p.1 ∉ pushedDisc r (Δ i)} =
      (Kirby.Trace.surgeredSphere fun j => Kirby.attachingMap T (f j))ᶜ ∩
        (Kirby.Trace.ball _ '' (Subtype.val ⁻¹' ⋃ i ∈ d, pushedDisc r (Δ i)))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_image, mem_preimage, mem_iUnion,
      exists_prop, not_exists, not_and]
    exact and_congr_right fun _ => forall_congr' fun p => ⟨fun h ⟨i, hi, hp⟩ he => h he i hi hp,
      fun h he i hi hp => h ⟨i, hi, hp⟩ he⟩
  rw [h]
  have hcl : IsClosed (Subtype.val ⁻¹' ⋃ i ∈ d, pushedDisc r (Δ i) :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (d.toFinite.isClosed_biUnion fun i hi =>
      (isCompact_pushedDisc (hc i hi)).isClosed).preimage continuous_subtype_val
  exact (isClosed_surgeredSphere T f).isOpen_compl.inter
    (hcl.isCompact.image (Kirby.Trace.continuous_ball _)).isClosed.isOpen_compl

/-- A point of the ball lies on the boundary of the ball with 2-handles exactly if it lies on the
sphere and outside the open solid tori. -/
theorem ball_mem_surgeredSphere_iff (hf : Function.Injective f)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    Kirby.Trace.ball _ p ∈ Kirby.Trace.surgeredSphere (fun j => Kirby.attachingMap T (f j)) ↔
      ∃ x ∈ Kirby.Trace.exterior (fun j => Kirby.attachingMap T (f j)), p.1 = x.1 := by
  have hinj : ∀ i j p q, Kirby.attachingMap T (f i) p = Kirby.attachingMap T (f j) q →
      i = j ∧ p = q := fun i j p q h =>
    ⟨hf (Kirby.attachingMap_injective T _ _ _ _ h).1, (Kirby.attachingMap_injective T _ _ _ _ h).2⟩
  constructor
  · rintro (⟨x, hx, he⟩ | he)
    · exact ⟨x, hx, congrArg Subtype.val (Kirby.Trace.ball_injective _ he.symm)⟩
    · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 he
      obtain ⟨h1, h2⟩ := (Kirby.Trace.ball_eq_handle_iff _).1 he.symm
      refine ⟨_, Kirby.Trace.tube_mem_exterior _ hinj j ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ hq, ?_⟩
      rw [h2, Kirby.Trace.attach_of_norm_eq_one _ h1]
  · rintro ⟨x, hx, he⟩
    exact Or.inl ⟨x, hx, congrArg (Kirby.Trace.ball _) (Subtype.ext he.symm)⟩

/-- A point of the ball that lies in a handle is a point of the solid torus. -/
theorem eq_tube_of_ball_eq_handle {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} {j : Fin m}
    {q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : Kirby.Trace.ball (fun j => Kirby.attachingMap T (f j)) p = Kirby.Trace.handle _ j q) :
    ∃ a : Circle, (a : ℂ) = q.1 ∧ p.1 = Kirby.attachingMap T (f j) (a, q.2) := by
  obtain ⟨h1, rfl⟩ := (Kirby.Trace.ball_eq_handle_iff _).1 h
  exact ⟨⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩, rfl, by
    rw [Kirby.Trace.attach_of_norm_eq_one _ h1]⟩

/-- The handles are embedded and disjoint. -/
theorem eq_of_handle_eq_handle (hf : Function.Injective f) {i j : Fin m}
    {p q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : Kirby.Trace.handle (fun j => Kirby.attachingMap T (f j)) i p = Kirby.Trace.handle _ j q) :
    i = j ∧ p = q := by
  rcases (Kirby.Trace.handle_eq_handle_iff _).1 h with h | ⟨hp, hq, h⟩
  · exact h
  · rw [Kirby.Trace.attach_of_norm_eq_one _ hp, Kirby.Trace.attach_of_norm_eq_one _ hq] at h
    obtain ⟨h1, h2⟩ := Kirby.attachingMap_injective T _ _ _ _ (Subtype.ext (Subtype.mk.inj h))
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact ⟨hf h1, Prod.ext (Subtype.ext (congrArg (fun a : Circle => (a : ℂ)) h3)) h4⟩

/-- The points of the handles `D² × D²` with second coordinate in the open disc do not lie on the
boundary of the ball with 2-handles. -/
theorem handle_notMem_surgeredSphere (hf : Function.Injective f) {j : Fin m}
    {q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (hq : ‖(q.2 : ℂ)‖ < 1) :
    Kirby.Trace.handle _ j q ∉
      Kirby.Trace.surgeredSphere (fun j => Kirby.attachingMap T (f j)) := by
  rintro (⟨x, hx, he⟩ | he)
  · obtain ⟨a, -, ha⟩ := eq_tube_of_ball_eq_handle T f he
    exact hx j a q.2 hq (Subtype.ext ha.symm)
  · obtain ⟨i, q', hq', he⟩ := mem_iUnion.1 he
    obtain ⟨-, rfl⟩ := eq_of_handle_eq_handle T f hf he
    exact hq.ne hq'

/-- Without 2-handles, an open part of the ball lies in `ℝ⁴`. -/
theorem exists_isOpenEmbedding_of_isEmpty (f : Fin 0 → Fin n)
    {S : Set (Kirby.Trace fun j => Kirby.attachingMap T (f j))} {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hU : IsOpen U) (hU1 : U ⊆ closedBall 0 1) (hS : ∀ p, Kirby.Trace.ball _ p ∈ S ↔ p.1 ∈ U) :
    ∃ φ : S → EuclideanSpace ℝ (Fin 4), IsOpenEmbedding φ ∧
      ∀ p x, Kirby.Trace.ball _ p = x.1 → p.1 = φ x := by
  let e := Kirby.Trace.emptyHomeomorph fun j => Kirby.attachingMap T (f j)
  have he : ∀ p, e (Kirby.Trace.ball _ p) = p := Kirby.Trace.emptyHomeomorph_ball _
  have he' : ∀ p, e.symm p = Kirby.Trace.ball _ p := fun p => by rw [e.symm_apply_eq, he]
  refine ⟨fun x => (e x.1).1, ⟨?_, ?_⟩, fun p x hp => ?_⟩
  · exact IsEmbedding.subtypeVal.comp (e.isEmbedding.comp IsEmbedding.subtypeVal)
  · have hr : range (fun x : S => (e x.1).1) = U := by
      ext p
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨p, rfl⟩ := e.symm.surjective x
        rw [he', hS] at hx
        simpa using hx
      · intro hp
        exact ⟨⟨Kirby.Trace.ball _ ⟨p, hU1 hp⟩, (hS _).2 hp⟩, by simp [he]⟩
    rwa [hr]
  · change p.1 = (e x.1).1
    rw [← hp, he]

/-- Spanning discs are continuous on the closed unit disc. -/
theorem IsSpanningDiscs.continuousOn (h : IsSpanningDiscs K d Δ) :
    ∀ i ∈ d, ContinuousOn (Δ i) (closedBall 0 1) :=
  fun i hi => (h.1 i hi).1.continuous.continuousOn

/-- A disc pushed into the ball meets the sphere only in points of its link component. -/
theorem exists_eq_of_mem_pushedDisc (h : IsSpanningDiscs K d Δ) (hr : 0 ≤ r) (hr1 : r < 1)
    {i : Fin n} (hi : i ∈ d) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x.1 ∈ pushedDisc r (Δ i)) : ∃ t : ℝ, x = K i t := by
  obtain ⟨⟨s, z⟩, ⟨hs, hz⟩ | ⟨hs, hz⟩, he⟩ := hx
  · have he : s • (Δ i z : EuclideanSpace ℝ (Fin 4)) = x := he
    have hs1 : s = 1 := by
      have := congrArg norm he
      rwa [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hr.trans hs.1)] at this
    have hz1 : z = Complex.exp (Complex.arg z * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul, eq_comm] at this
    rw [hs1, one_smul, hz1, (h.1 i hi).2.2.2] at he
    exact ⟨_, Subtype.ext he.symm⟩
  · have hs1 := congrArg norm he
    rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mem_singleton_iff.1 hs, mul_one,
      Real.norm_of_nonneg hr] at hs1
    exact absurd hs1 hr1.ne

/-- The tube along which a 2-handle is attached is determined by the maps `g` of the ball and `η` of
the handle. -/
theorem tube_eq_of_gluing {X : Type*} {g : EuclideanSpace ℝ (Fin 4) → X} {η : ℂ × ℂ → X}
    {T T' : Knot.Tube K} {i : Fin n}
    (hη : InjOn η (sphere 0 1 ×ˢ ball 0 1))
    (h : ∀ (t : ℝ) (b : ℂ), ‖b‖ < 1 → η (Complex.exp (t * Complex.I), b) = g (T i (t, b)))
    (h' : ∀ (t : ℝ) (b : ℂ), ‖b‖ < 1 → η (Complex.exp (t * Complex.I), b) = g (T' i (t, b)))
    (t : ℝ) {b : ℂ} (hb : ‖b‖ ≤ 1) : T i (t, b) = T' i (t, b) := by
  have hc : Continuous (T i) := (T.contMDiff i).continuous
  have hc' : Continuous (T' i) := (T'.contMDiff i).continuous
  let S : Set (ℝ × ℂ) := univ ×ˢ ball 0 1
  have hS : IsPreconnected S := (convex_univ.prod (convex_ball 0 1)).isPreconnected
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  let A : Set S := {y | T i y = T' i y}
  have hA : IsClosed A := isClosed_eq (hc.comp continuous_subtype_val)
    (hc'.comp continuous_subtype_val)
  have hA' : A = (fun y : S => T' i y) ⁻¹' (T i '' S) := by
    ext y
    constructor
    · exact fun hy => ⟨y, y.2, hy⟩
    · rintro ⟨⟨s, c⟩, hs, he⟩
      obtain ⟨⟨t, b⟩, ht⟩ := y
      have hb := mem_ball_zero_iff.1 ht.2
      have hc := mem_ball_zero_iff.1 hs.2
      have he : T i (s, c) = T' i (t, b) := he
      have h1 := hη (x₁ := (Complex.exp (t * Complex.I), b)) (x₂ := (Complex.exp (s * Complex.I), c))
        ⟨by simp [Complex.norm_exp_ofReal_mul_I], ht.2⟩
        ⟨by simp [Complex.norm_exp_ofReal_mul_I], hs.2⟩ ((h' t b hb).trans (he ▸ (h s c hc).symm))
      obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      refine Eq.trans (T.apply_eq_iff.2 ⟨rfl, rfl, k, ?_⟩) he
      have h3 := congrArg Complex.im hk
      simp at h3
      linarith
  have hAo : IsOpen A := by
    rw [hA']
    exact (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).preimage
      (hc'.comp continuous_subtype_val)
  have hA1 : A = univ := IsClopen.eq_univ ⟨hA, hAo⟩ ⟨⟨(0, 0), mem_univ _, mem_ball_self one_pos⟩,
    (T.core i 0).trans (T'.core i 0).symm⟩
  have hcl : closure S ⊆ {y | T i y = T' i y} :=
    closure_minimal (fun y hy => (hA1 ▸ mem_univ (⟨y, hy⟩ : S) : (⟨y, hy⟩ : S) ∈ A))
      (isClosed_eq hc hc')
  refine hcl ?_
  rw [closure_prod_eq, closure_univ, closure_ball 0 one_ne_zero]
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2 hb⟩

end Published2.DottedLink

end
