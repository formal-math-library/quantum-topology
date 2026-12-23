/-
Basic topology of the trace of surgery.
-/
import Canon.Kirby.Trace
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Basic topology of the trace of surgery

General facts on `Kirby.Trace t`: the canonical maps are continuous, the gluing identifies exactly
what it should, and for continuous attaching maps the trace is a compact Hausdorff space in which
the ball is embedded.  For the boundary, `Kirby.Trace.boundaryHomeomorph` recognises it from a map
defined on the exterior of the tubes and on the parts `D² × ∂D²` of the handles.
-/

open Metric Set Topology

namespace Kirby

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The quotient map onto the trace. -/
def mk (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : Trace t :=
  Quot.mk _ x

/-- The class of a point of the ball. -/
theorem mk_inl (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : mk t (Sum.inl x) = ball t x :=
  rfl

/-- The class of a point of a handle. -/
theorem mk_inr (i : Fin m) (p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    mk t (Sum.inr (i, p)) = handle t i p :=
  rfl

/-- The map onto the trace is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk t) :=
  isQuotientMap_quot_mk

/-- The map onto the trace is continuous. -/
theorem continuous_mk : Continuous (mk t) :=
  (isQuotientMap_mk t).continuous

/-- The map onto the trace is surjective. -/
theorem surjective_mk : Function.Surjective (mk t) :=
  (isQuotientMap_mk t).surjective

/-- The canonical map of the ball into the trace is continuous. -/
theorem continuous_ball : Continuous (ball t) :=
  (continuous_mk t).comp continuous_inl

/-- The canonical map of a handle into the trace is continuous. -/
theorem continuous_handle (i : Fin m) : Continuous (handle t i) :=
  (continuous_mk t).comp (continuous_inr.comp (Continuous.prodMk continuous_const continuous_id))

/-- The gluing: the point `t i (a, b)` of the ball is the point `(a, b)` of the `i`-th handle. -/
theorem ball_tube (i : Fin m) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ball t ⟨t i (a, b), sphere_subset_closedBall (t i (a, b)).2⟩ =
      handle t i (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) :=
  Quot.sound ⟨i, a, b, rfl, rfl⟩

/-- Every point of the trace comes from the ball or from a handle. -/
theorem exists_ball_or_handle (p : Trace t) :
    (∃ x, ball t x = p) ∨ ∃ i q, handle t i q = p := by
  obtain ⟨x | ⟨i, q⟩, rfl⟩ := surjective_mk t p
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨i, q, rfl⟩

/-- The point of the ball to which the point `q` of the attaching region `∂D² × D²` of a handle is
glued; for `q` outside the attaching region, the centre of the ball. -/
noncomputable def attach (q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : ‖(q.2.1 : ℂ)‖ = 1 then
    ⟨t q.1 (⟨q.2.1, mem_sphere_zero_iff_norm.2 h⟩, q.2.2),
      sphere_subset_closedBall (t q.1 (⟨q.2.1, mem_sphere_zero_iff_norm.2 h⟩, q.2.2)).2⟩
  else ⟨0, mem_closedBall_self zero_le_one⟩

/-- The value of `attach` on the attaching region. -/
theorem attach_of_norm_eq_one {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : ‖(q.2.1 : ℂ)‖ = 1) :
    attach t q = ⟨t q.1 (⟨q.2.1, mem_sphere_zero_iff_norm.2 h⟩, q.2.2),
      sphere_subset_closedBall (t q.1 (⟨q.2.1, mem_sphere_zero_iff_norm.2 h⟩, q.2.2)).2⟩ := by
  simp [attach, h]

/-- A representative of the class of a point: points of the attaching regions of the handles are
replaced by the points of the ball that they are glued to. -/
noncomputable def canon (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  Sum.elim Sum.inl (fun q => if ‖(q.2.1 : ℂ)‖ = 1 then Sum.inl (attach t q) else Sum.inr q) x

/-- Points of the ball are their own representatives. -/
theorem canon_inl (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    canon t (Sum.inl x) = Sum.inl x := rfl

/-- The representative of a point of the attaching region of a handle. -/
theorem canon_inr_of_norm_eq_one {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : ‖(q.2.1 : ℂ)‖ = 1) : canon t (Sum.inr q) = Sum.inl (attach t q) := by
  simp [canon, h]

/-- Points of a handle outside its attaching region are their own representatives. -/
theorem canon_inr_of_norm_ne_one {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1}
    (h : ‖(q.2.1 : ℂ)‖ ≠ 1) : canon t (Sum.inr q) = Sum.inr q := by
  simp [canon, h]

/-- A point and its representative have the same class. -/
theorem mk_canon (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : mk t (canon t x) = mk t x := by
  rcases x with x | ⟨i, a, b⟩
  · rfl
  · by_cases h : ‖(a : ℂ)‖ = 1
    · rw [canon_inr_of_norm_eq_one t h, attach_of_norm_eq_one t h]
      exact ball_tube t i ⟨a, mem_sphere_zero_iff_norm.2 h⟩ b
    · rw [canon_inr_of_norm_ne_one t h]

/-- Points related by the gluing relation have the same representative. -/
theorem canon_eq_of_rel {x y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} (h : traceRel t x y) :
    canon t x = canon t y := by
  obtain ⟨i, a, b, rfl, rfl⟩ := h
  rw [canon_inl, canon_inr_of_norm_eq_one t (q := (i, _, b)) a.norm_coe,
    attach_of_norm_eq_one t (q := (i, _, b)) a.norm_coe]
  rfl

/-- Two points have the same class in the trace exactly if they have the same representative. -/
theorem mk_eq_mk_iff {x y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} :
    mk t x = mk t y ↔ canon t x = canon t y := by
  constructor
  · intro h
    have := congrArg (Quot.lift (canon t) (fun _ _ h => canon_eq_of_rel t h)) h
    exact this
  · intro h
    rw [← mk_canon t x, ← mk_canon t y, h]

/-- On the attaching regions of the handles, the attaching map is continuous. -/
theorem continuous_attach_restrict (ht : ∀ i, Continuous (t i)) :
    Continuous fun q : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => attach t q.1 := by
  have h1 : Continuous fun p : Fin m × Circle × closedBall (0 : ℂ) 1 => t p.1 p.2 :=
    continuous_prod_of_discrete_left.2 ht
  have h2 : Continuous fun q : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => ((q.1.1, (⟨q.1.2.1, mem_sphere_zero_iff_norm.2 q.2⟩ : Circle),
        q.1.2.2) : Fin m × Circle × closedBall (0 : ℂ) 1) := by
    refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) (Continuous.prodMk ?_ ?_)
    · exact Continuous.subtype_mk (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) _
    · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have h3 := h1.comp h2
  have h4 : (fun q : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => attach t q.1) = fun q => ⟨t q.1.1
        (⟨q.1.2.1, mem_sphere_zero_iff_norm.2 q.2⟩, q.1.2.2), sphere_subset_closedBall
          (t q.1.1 (⟨q.1.2.1, mem_sphere_zero_iff_norm.2 q.2⟩, q.1.2.2)).2⟩ := by
    funext q
    exact attach_of_norm_eq_one t q.2
  rw [h4]
  exact Continuous.subtype_mk (continuous_subtype_val.comp h3) _

/-- The canonical map of the ball into the trace is injective. -/
theorem ball_injective : Function.Injective (ball t) := by
  intro x y h
  have h' := (mk_eq_mk_iff t (x := Sum.inl x) (y := Sum.inl y)).1 h
  exact Sum.inl_injective h'

/-- A point of the ball and a point of a handle have the same class exactly if the latter lies in
the attaching region and is glued to the former. -/
theorem ball_eq_handle_iff {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} {i : Fin m}
    {p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} :
    ball t x = handle t i p ↔ ‖(p.1 : ℂ)‖ = 1 ∧ x = attach t (i, p) := by
  rw [← mk_inl, ← mk_inr, mk_eq_mk_iff, canon_inl]
  by_cases h : ‖(p.1 : ℂ)‖ = 1
  · rw [canon_inr_of_norm_eq_one t (q := (i, p)) h]
    simp [h]
  · rw [canon_inr_of_norm_ne_one t (q := (i, p)) h]
    simp [h]

/-- Two points of handles have the same class exactly if they are equal or both lie in the
attaching regions and are glued to the same point of the ball. -/
theorem handle_eq_handle_iff {i j : Fin m}
    {p q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1} :
    handle t i p = handle t j q ↔ (i = j ∧ p = q) ∨
      (‖(p.1 : ℂ)‖ = 1 ∧ ‖(q.1 : ℂ)‖ = 1 ∧ attach t (i, p) = attach t (j, q)) := by
  rw [← mk_inr, ← mk_inr, mk_eq_mk_iff]
  by_cases hp : ‖(p.1 : ℂ)‖ = 1 <;> by_cases hq : ‖(q.1 : ℂ)‖ = 1
  · rw [canon_inr_of_norm_eq_one t (q := (i, p)) hp, canon_inr_of_norm_eq_one t (q := (j, q)) hq]
    constructor
    · intro h
      exact Or.inr ⟨hp, hq, Sum.inl_injective h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨-, -, h⟩)
      · rfl
      · rw [h]
  · rw [canon_inr_of_norm_eq_one t (q := (i, p)) hp, canon_inr_of_norm_ne_one t (q := (j, q)) hq]
    constructor
    · intro h
      exact absurd h (by simp)
    · rintro (⟨rfl, rfl⟩ | ⟨-, h, -⟩)
      · exact absurd hp hq
      · exact absurd h hq
  · rw [canon_inr_of_norm_ne_one t (q := (i, p)) hp, canon_inr_of_norm_eq_one t (q := (j, q)) hq]
    constructor
    · intro h
      exact absurd h (by simp)
    · rintro (⟨rfl, rfl⟩ | ⟨h, -, -⟩)
      · exact absurd hq hp
      · exact absurd h hp
  · rw [canon_inr_of_norm_ne_one t (q := (i, p)) hp, canon_inr_of_norm_ne_one t (q := (j, q)) hq]
    constructor
    · intro h
      have := Sum.inr_injective h
      exact Or.inl ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h, -, -⟩)
      · rfl
      · exact absurd h hp


/-- For continuous attaching maps, the relation of having the same class in the trace is closed. -/
theorem isClosed_ker (ht : ∀ i, Continuous (t i)) :
    IsClosed {p : (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ×
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) | mk t p.1 = mk t p.2} := by
  have hA : IsClosed {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 |
      ‖(q.2.1 : ℂ)‖ = 1} :=
    isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))) continuous_const
  have : CompactSpace {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} := isCompact_iff_compactSpace.1 hA.isCompact
  have hc := continuous_attach_restrict t ht
  have hG : IsClosed (range fun q : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => ((Sum.inl (attach t q.1), Sum.inr q.1) :
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ×
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1))) :=
    (isCompact_range (Continuous.prodMk (continuous_inl.comp hc)
      (continuous_inr.comp continuous_subtype_val))).isClosed
  have hG' : IsClosed (range fun q : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => ((Sum.inr q.1, Sum.inl (attach t q.1)) :
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ×
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1))) :=
    (isCompact_range (Continuous.prodMk (continuous_inr.comp continuous_subtype_val)
      (continuous_inl.comp hc))).isClosed
  have hK0 : IsClosed {p : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} × {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} | attach t p.1.1 = attach t p.2.1} :=
    isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  have hK : IsClosed ((fun p : {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} × {q : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 //
      ‖(q.2.1 : ℂ)‖ = 1} => ((Sum.inr p.1.1, Sum.inr p.2.1) :
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ×
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
          Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1))) ''
      {p | attach t p.1.1 = attach t p.2.1}) :=
    (hK0.isCompact.image (Continuous.prodMk
      (continuous_inr.comp (continuous_subtype_val.comp continuous_fst))
      (continuous_inr.comp (continuous_subtype_val.comp continuous_snd)))).isClosed
  have hD : IsClosed {p : (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ×
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  convert ((hD.union hG).union hG').union hK using 1
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, mem_union, mem_range, mem_image, Prod.mk.injEq]
  rcases x with x | ⟨i, p⟩ <;> rcases y with y | ⟨j, q⟩
  · constructor
    · intro h
      exact Or.inl (Or.inl (Or.inl (congrArg Sum.inl (ball_injective t h))))
    · rintro (((h | ⟨_, _, h⟩) | ⟨_, h, _⟩) | ⟨_, _, h, _⟩)
      · rw [h]
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := (ball_eq_handle_iff t).1 h
      exact Or.inl (Or.inl (Or.inr ⟨⟨(j, q), h1⟩, by rw [h2], rfl⟩))
    · rintro (((h | ⟨⟨q', hq'⟩, h1, h2⟩) | ⟨_, h, _⟩) | ⟨_, _, h, _⟩)
      · exact absurd h (by simp)
      · have h3 : q' = (j, q) := Sum.inr_injective h2
        subst h3
        exact (ball_eq_handle_iff t).2 ⟨hq', (Sum.inl_injective h1).symm⟩
      · exact absurd h (by simp)
      · exact absurd h (by simp)
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := (ball_eq_handle_iff t).1 h.symm
      exact Or.inl (Or.inr ⟨⟨(i, p), h1⟩, rfl, by rw [h2]⟩)
    · rintro (((h | ⟨_, h, _⟩) | ⟨⟨q', hq'⟩, h1, h2⟩) | ⟨_, _, _, h⟩)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · have h3 : q' = (i, p) := Sum.inr_injective h1
        subst h3
        exact ((ball_eq_handle_iff t).2 ⟨hq', (Sum.inl_injective h2).symm⟩).symm
      · exact absurd h (by simp)
  · constructor
    · intro h
      rcases (handle_eq_handle_iff t).1 h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr ⟨(⟨(i, p), h1⟩, ⟨(j, q), h2⟩), h3, rfl, rfl⟩
    · rintro (((h | ⟨_, h, _⟩) | ⟨_, _, h⟩) | ⟨⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩, h3, h1, h2⟩)
      · rw [h]
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · have e1 : p' = (i, p) := Sum.inr_injective h1
        have e2 : q' = (j, q) := Sum.inr_injective h2
        subst e1 e2
        exact (handle_eq_handle_iff t).2 (Or.inr ⟨hp', hq', h3⟩)

/-- For continuous attaching maps the trace is a Hausdorff space. -/
theorem t2Space (ht : ∀ i, Continuous (t i)) : T2Space (Trace t) :=
  (isQuotientMap_mk t).t2Space_of_isClosed_ker (isClosed_ker t ht)

/-- The trace is a compact space. -/
instance compactSpace : CompactSpace (Trace t) :=
  inferInstanceAs (CompactSpace (Quot (traceRel t)))

/-- For continuous attaching maps, the ball is embedded in the trace as a closed subset. -/
theorem isClosedEmbedding_ball (ht : ∀ i, Continuous (t i)) : IsClosedEmbedding (ball t) :=
  haveI := t2Space t ht
  (continuous_ball t).isClosedEmbedding (ball_injective t)

/-- The canonical map of the exterior of the tubes and of the parts `D² × ∂D²` of the handles onto
the boundary of the trace. -/
def boundaryMk :
    ↥(exterior t) ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle → ↥(surgeredSphere t) :=
  Sum.elim
    (fun x => ⟨ball t ⟨x.1, sphere_subset_closedBall x.1.2⟩, Or.inl ⟨x.1, x.2, rfl⟩⟩)
    (fun q => ⟨handle t q.1 (q.2.1, ⟨q.2.2, mem_closedBall_zero_iff.2 q.2.2.norm_coe.le⟩),
      Or.inr (mem_iUnion.2 ⟨q.1, _, q.2.2.norm_coe, rfl⟩)⟩)

/-- The value of `boundaryMk` on a point of the exterior. -/
theorem boundaryMk_inl (x : ↥(exterior t)) :
    (boundaryMk t (Sum.inl x) : Trace t) = ball t ⟨x.1, sphere_subset_closedBall x.1.2⟩ :=
  rfl

/-- The value of `boundaryMk` on a point of a handle. -/
theorem boundaryMk_inr (i : Fin m) (a : closedBall (0 : ℂ) 1) (b : Circle) :
    (boundaryMk t (Sum.inr (i, a, b)) : Trace t) =
      handle t i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) :=
  rfl

/-- The canonical map onto the boundary of the trace is continuous. -/
theorem continuous_boundaryMk : Continuous (boundaryMk t) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (continuous_ball t).comp (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _)
  · have h1 : Continuous fun q : Fin m × closedBall (0 : ℂ) 1 × Circle =>
        ((Sum.inr (q.1, q.2.1, ⟨q.2.2, mem_closedBall_zero_iff.2 q.2.2.norm_coe.le⟩) :
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
            Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)) := by
      refine continuous_inr.comp (Continuous.prodMk continuous_fst (Continuous.prodMk
        (continuous_fst.comp continuous_snd) (Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) _)))
    exact (continuous_mk t).comp h1

/-- The canonical map onto the boundary of the trace is surjective. -/
theorem surjective_boundaryMk : Function.Surjective (boundaryMk t) := by
  rintro ⟨p, hp⟩
  rcases hp with ⟨x, hx, rfl⟩ | hp
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · obtain ⟨i, ⟨a, b⟩, hb, rfl⟩ := mem_iUnion.1 hp
    exact ⟨Sum.inr (i, a, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩), rfl⟩

/-- Two points of the exterior have the same class only if they are equal. -/
theorem boundaryMk_inl_eq_inl_iff {x y : ↥(exterior t)} :
    boundaryMk t (Sum.inl x) = boundaryMk t (Sum.inl y) ↔ x = y := by
  constructor
  · intro h
    have h1 := ball_injective t (congrArg Subtype.val h)
    have h2 : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = y :=
      Subtype.mk.inj h1
    exact Subtype.ext (Subtype.ext h2)
  · rintro rfl
    rfl

/-- A point of the exterior and a point of a handle have the same class exactly if the point of
the handle lies on `∂D² × ∂D²` and is glued to the point of the exterior. -/
theorem boundaryMk_inl_eq_inr_iff {x : ↥(exterior t)} {i : Fin m} {a : closedBall (0 : ℂ) 1}
    {b : Circle} :
    boundaryMk t (Sum.inl x) = boundaryMk t (Sum.inr (i, a, b)) ↔
      ∃ h : ‖(a : ℂ)‖ = 1, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        t i (⟨a, mem_sphere_zero_iff_norm.2 h⟩, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) := by
  rw [Subtype.ext_iff, boundaryMk_inl, boundaryMk_inr, ball_eq_handle_iff]
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨h, ?_⟩
    rw [attach_of_norm_eq_one t (q := (i, a, _)) h] at hx
    have h2 : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        t i (⟨a, mem_sphere_zero_iff_norm.2 h⟩, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) :=
      Subtype.mk.inj hx
    exact Subtype.ext h2
  · rintro ⟨h, hx⟩
    refine ⟨h, ?_⟩
    rw [attach_of_norm_eq_one t (q := (i, a, _)) h]
    have h2 : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        t i (⟨a, mem_sphere_zero_iff_norm.2 h⟩, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) := by
      rw [hx]
    exact Subtype.ext h2

/-- For jointly injective attaching maps, two points of the parts `D² × ∂D²` of the handles have
the same class only if they are equal. -/
theorem boundaryMk_inr_eq_inr_iff (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q)
    {p q : Fin m × closedBall (0 : ℂ) 1 × Circle} :
    boundaryMk t (Sum.inr p) = boundaryMk t (Sum.inr q) ↔ p = q := by
  constructor
  · obtain ⟨i, a, b⟩ := p
    obtain ⟨j, a', b'⟩ := q
    intro h
    rw [Subtype.ext_iff, boundaryMk_inr, boundaryMk_inr, handle_eq_handle_iff] at h
    rcases h with ⟨rfl, h⟩ | ⟨h1, h2, h3⟩
    · have ha : a = a' := (Prod.mk.inj h).1
      have hb0 : (b : ℂ) = b' := Subtype.mk.inj (Prod.mk.inj h).2
      have hb : b = b' := Subtype.ext hb0
      rw [ha, hb]
    · rw [attach_of_norm_eq_one t (q := (i, a, _)) h1,
        attach_of_norm_eq_one t (q := (j, a', _)) h2] at h3
      have h3' : ((t i (⟨a, mem_sphere_zero_iff_norm.2 h1⟩,
          ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) :
            sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
          t j (⟨a', mem_sphere_zero_iff_norm.2 h2⟩,
            ⟨b', mem_closedBall_zero_iff.2 b'.norm_coe.le⟩) := Subtype.mk.inj h3
      have h4 := hinj _ _ _ _ (Subtype.ext h3')
      obtain ⟨rfl, h5⟩ := h4
      have ha0 : (a : ℂ) = a' := Subtype.mk.inj (Prod.mk.inj h5).1
      have hb0 : (b : ℂ) = b' := Subtype.mk.inj (Prod.mk.inj h5).2
      have ha : a = a' := Subtype.ext ha0
      have hb : b = b' := Subtype.ext hb0
      rw [ha, hb]
  · rintro rfl
    rfl

/-- For jointly injective attaching maps, the points `t i (a, b)` with `b` on the unit circle lie
in the exterior. -/
theorem tube_mem_exterior (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) (i : Fin m)
    (a : Circle) {b : closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ = 1) : t i (a, b) ∈ exterior t := by
  intro j a' b' hb' h
  have h1 := (hinj _ _ _ _ h).2
  have h2 : b' = b := (Prod.mk.inj h1).2
  rw [h2, hb] at hb'
  exact lt_irrefl _ hb'

/-- For continuous attaching maps with closed exterior, the canonical map onto the boundary of the
trace is a quotient map. -/
theorem isQuotientMap_boundaryMk (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t)) :
    IsQuotientMap (boundaryMk t) := by
  have := t2Space t ht
  have : CompactSpace ↥(exterior t) := isCompact_iff_compactSpace.1 hE.isCompact
  exact IsQuotientMap.of_compact_t2 (continuous_boundaryMk t) (surjective_boundaryMk t)

/-- If the exterior is closed, the boundary of the trace is compact. -/
theorem compactSpace_boundary (hE : IsClosed (exterior t)) :
    CompactSpace ↥(surgeredSphere t) := by
  have : CompactSpace ↥(exterior t) := isCompact_iff_compactSpace.1 hE.isCompact
  exact (surjective_boundaryMk t).compactSpace (continuous_boundaryMk t)

/-- A recognition principle for the boundary of the trace of jointly injective continuous attaching
maps with closed exterior: a continuous surjection `G` onto a Hausdorff space, defined on the
disjoint union of the exterior and of the parts `D² × ∂D²` of the handles, that is injective on
each piece and identifies a point of the exterior with a point of a handle exactly if the gluing
does, induces a homeomorphism from the boundary of the trace. -/
noncomputable def boundaryHomeomorph (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (G : ↥(exterior t) ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle → Z) (hG : Continuous G)
    (hsurj : Function.Surjective G)
    (h1 : ∀ x y, G (Sum.inl x) = G (Sum.inl y) → x = y)
    (h2 : ∀ (i : Fin m) (a b : Circle)
      (hx : t i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) ∈ exterior t),
      G (Sum.inl ⟨_, hx⟩) = G (Sum.inr (i, ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)))
    (h3 : ∀ x i a b, G (Sum.inl x) = G (Sum.inr (i, a, b)) →
      ∃ h : ‖(a : ℂ)‖ = 1, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        t i (⟨a, mem_sphere_zero_iff_norm.2 h⟩, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩))
    (h4 : ∀ p q, G (Sum.inr p) = G (Sum.inr q) → p = q) : ↥(surgeredSphere t) ≃ₜ Z :=
  haveI : CompactSpace ↥(exterior t) := isCompact_iff_compactSpace.1 hE.isCompact
  (isQuotientMap_boundaryMk t ht hE).homeomorphOfKerEq (IsQuotientMap.of_compact_t2 hG hsurj) (by
    have key : ∀ (x : ↥(exterior t)) (q : Fin m × closedBall (0 : ℂ) 1 × Circle),
        boundaryMk t (Sum.inl x) = boundaryMk t (Sum.inr q) ↔ G (Sum.inl x) = G (Sum.inr q) := by
      rintro x ⟨i, a, b⟩
      constructor
      · intro h
        obtain ⟨ha, hx⟩ := (boundaryMk_inl_eq_inr_iff t).1 h
        have hx' := x.2
        rw [hx] at hx'
        have h5 := h2 i ⟨a, mem_sphere_zero_iff_norm.2 ha⟩ b hx'
        have h6 : x = ⟨_, hx'⟩ := Subtype.ext hx
        rw [h6]
        exact h5
      · intro h
        exact (boundaryMk_inl_eq_inr_iff t).2 (h3 x i a b h)
    rintro (x | p) (y | q)
    · rw [boundaryMk_inl_eq_inl_iff]
      exact ⟨fun h => by rw [h], h1 x y⟩
    · exact key x q
    · rw [eq_comm, key y p, eq_comm]
    · rw [boundaryMk_inr_eq_inr_iff t hinj]
      exact ⟨fun h => by rw [h], h4 p q⟩)

/-- The homeomorphism `boundaryHomeomorph` sends the class of a point to its image under `G`. -/
theorem boundaryHomeomorph_apply (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (G : ↥(exterior t) ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle → Z) (hG : Continuous G)
    (hsurj : Function.Surjective G)
    (h1 : ∀ x y, G (Sum.inl x) = G (Sum.inl y) → x = y)
    (h2 : ∀ (i : Fin m) (a b : Circle)
      (hx : t i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) ∈ exterior t),
      G (Sum.inl ⟨_, hx⟩) = G (Sum.inr (i, ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)))
    (h3 : ∀ x i a b, G (Sum.inl x) = G (Sum.inr (i, a, b)) →
      ∃ h : ‖(a : ℂ)‖ = 1, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        t i (⟨a, mem_sphere_zero_iff_norm.2 h⟩, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩))
    (h4 : ∀ p q, G (Sum.inr p) = G (Sum.inr q) → p = q)
    (x : ↥(exterior t) ⊕ Fin m × closedBall (0 : ℂ) 1 × Circle) :
    boundaryHomeomorph t ht hE hinj G hG hsurj h1 h2 h3 h4 (boundaryMk t x) = G x :=
  IsQuotientMap.homeomorphOfKerEq_apply _ _ _ x

end Trace

end Kirby
