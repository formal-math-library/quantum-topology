import Canon.Jacobi.SkeletonDiagram
import Canon.Lemmas.Checks.OneManifoldComponents
import Canon.Lemmas.Links3.Proofs.Jacobi.CyclicNumbering
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Diagram
import Mathlib.Topology.Homotopy.Lifting

/-!
# Jacobi diagrams on a skeleton: combinatorial and drawn

The proofs about finite type invariants use a combinatorial Jacobi diagram
(`Canon.FiniteType.JacobiDiagram`): numbers of vertices on the components of a skeleton and a
pairing of half-edges. The official notion (`Jacobi.SkeletonDiagram`) is a uni-trivalent graph whose
legs carry a label or are attached to interior points of a compact oriented one-manifold.

Every compact oriented one-manifold consists of finitely many oriented intervals and circles, and
any numbers of them occur (`Checks.OneManifold.exists_areComponents`,
`Checks.OneManifold.exists_areComponents_of_numbers`). After a choice of the parametrisations, a
drawn diagram is coded by a combinatorial one, which records the order of the points of attachment
along the orientation of each component (`IsCode`).

## Main result

* `Published3.Links.DrawnDiagram.exists_equiv`: codes give a bijection from the isotopy classes of
  official diagrams to the isomorphism classes of the combinatorial diagrams.
-/

open Canon.FiniteType CompactOrientedCurve Checks.OneManifold Function Set
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace Published3.Links.DrawnDiagram

open CyclicNumbering

/-! ### Paths on the components -/

/-- A path that starts on a component stays there. -/
theorem exists_path_of_isPart {Y X : CompactOrientedCurve} {f : Y.carrier → X.carrier}
    (hf : IsPart Y X f) (u : C(I, X.carrier)) {y : Y.carrier} (hy : f y = u 0) :
    ∃ v : C(I, Y.carrier), v 0 = y ∧ ∀ s, f (v s) = u s := by
  have hc : Continuous f := hf.isLocalDiffeomorph.contMDiff.continuous
  have ho : IsOpenMap f := hf.isLocalDiffeomorph.isOpenMap
  have hcl : IsClopen (range f) := ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩
  have hu : ∀ s, u s ∈ range f := by
    have h1 : IsClopen (u ⁻¹' range f) := hcl.preimage u.continuous
    have h2 := h1.eq_univ ⟨0, ⟨y, hy⟩⟩
    exact fun s => (h2 ▸ mem_univ s : s ∈ u ⁻¹' range f)
  choose v hv using hu
  have he : Topology.IsEmbedding f :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc hf.injective ho).isEmbedding
  refine ⟨⟨v, he.continuous_iff.2 ?_⟩, hf.injective ((hv 0).trans hy.symm), hv⟩
  exact (funext hv : f ∘ v = u) ▸ u.continuous

/-- A path on the circle has a parameter. -/
theorem exists_param_circle (v : C(I, circle.carrier)) {a : ℝ} (ha : circlePoint a = v 0) :
    ∃ θ : C(I, ℝ), θ 0 = a ∧ ∀ s, circlePoint (θ s) = v s := by
  let D := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞
  let w : C(I, Circle) := ⟨fun s => D.symm (v s), D.symm.continuous.comp v.continuous⟩
  have hw : w 0 = Circle.exp (2 * Real.pi * a) := by
    show D.symm (v 0) = _
    rw [← ha]
    exact D.symm_apply_apply _
  obtain ⟨θ, h1, h2⟩ := Circle.isCoveringMap_exp.exists_path_lifts w _ hw
  refine ⟨⟨fun s => θ s / (2 * Real.pi), θ.continuous.div_const _⟩, ?_, fun s => ?_⟩
  · show θ 0 / (2 * Real.pi) = a
    rw [h2, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  · show D (Circle.exp (2 * Real.pi * (θ s / (2 * Real.pi)))) = v s
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    have := congrFun h1 s
    have h3 : Circle.exp (θ s) = D.symm (v s) := this
    rw [h3]
    exact D.apply_symm_apply _

/-- A continuous function on the unit interval that avoids `0` and `1` and starts between them stays
between them. -/
theorem mem_Ioo_of_avoids {d : I → ℝ} (hd : Continuous d) (h0 : ∀ s, d s ≠ 0) (h1 : ∀ s, d s ≠ 1)
    (h : d 0 ∈ Ioo (0 : ℝ) 1) (s : I) : d s ∈ Ioo (0 : ℝ) 1 := by
  have he : d ⁻¹' Ioo (0 : ℝ) 1 = d ⁻¹' Icc (0 : ℝ) 1 := by
    ext s
    exact ⟨fun hs => ⟨hs.1.le, hs.2.le⟩,
      fun hs => ⟨lt_of_le_of_ne hs.1 (h0 s).symm, lt_of_le_of_ne hs.2 (h1 s)⟩⟩
  have hcl : IsClopen (d ⁻¹' Ioo (0 : ℝ) 1) :=
    ⟨he ▸ isClosed_Icc.preimage hd, isOpen_Ioo.preimage hd⟩
  have := hcl.eq_univ ⟨0, h⟩
  exact (this ▸ mem_univ s : s ∈ d ⁻¹' Ioo (0 : ℝ) 1)


/-- A continuous function on the unit interval without zeros that starts positive stays positive. -/
theorem pos_of_avoids {d : I → ℝ} (hd : Continuous d) (h0 : ∀ s, d s ≠ 0) (h : 0 < d 0) (s : I) :
    0 < d s := by
  have hcl : IsClopen (d ⁻¹' Ioi (0 : ℝ)) := by
    refine ⟨?_, isOpen_Ioi.preimage hd⟩
    have he : d ⁻¹' Ioi (0 : ℝ) = d ⁻¹' Ici (0 : ℝ) := by
      ext s
      exact ⟨fun hs => (le_of_lt hs : (0 : ℝ) ≤ d s), fun hs => lt_of_le_of_ne hs (h0 s).symm⟩
    exact he ▸ isClosed_Ici.preimage hd
  have := hcl.eq_univ ⟨0, h⟩
  exact (this ▸ mem_univ s : s ∈ d ⁻¹' Ioi (0 : ℝ))

variable {S : Skeleton} {C : Type*} [Finite C] {X : CompactOrientedCurve}
  {α : Fin S.numIntervals → interval.carrier → X.carrier}
  {β : Fin S.numCircles → circle.carrier → X.carrier} {n : ℕ}

variable (α β) in
/-- The points `x 0, x 1, …` lie on the component `c` of the one-manifold and follow each other in
this order along its orientation: on an interval from its start to its end, on a circle within one
turn. The intervals are parametrised by `α` and the circles by `β`. -/
def Follows : S.Component → (Fin n → X.carrier) → Prop
  | .inl j, x => ∃ t : Fin n → ℝ, IsTurn t ∧ ∀ p, β j (circlePoint (t p)) = x p
  | .inr i, x => ∃ t : Fin n → Icc (0 : ℝ) 1, StrictMono t ∧ ∀ p, α i (t p) = x p

/-- The order of points along a component does not change while the points move and stay
different. -/
theorem Follows.of_path (h : AreComponents X α β) {c : S.Component} {u : Fin n → C(I, X.carrier)}
    (hu : ∀ s, Injective fun p => u p s) (h0 : Follows α β c fun p => u p 0) :
    Follows α β c fun p => u p 1 := by
  rcases c with j | i
  · obtain ⟨t, ht, htu⟩ := h0
    choose v hv0 hv using fun p => exists_path_of_isPart (h.circle_isPart j) (u p) (htu p)
    choose θ hθ0 hθ using fun p => exists_param_circle (v p) (hv0 p).symm
    have key : ∀ p q, p < q → θ q 1 - θ p 1 ∈ Ioo (0 : ℝ) 1 := by
      intro p q hpq
      have hne : ∀ s, ∀ m : ℤ, θ q s ≠ θ p s + m := fun s m hm => by
        have h1 : u q s = u p s := by
          rw [← hv q s, ← hv p s, ← hθ q s, ← hθ p s, circlePoint_eq_iff.2 ⟨m, hm⟩]
        exact hpq.ne' (hu s h1)
      refine mem_Ioo_of_avoids (d := fun s => θ q s - θ p s) (by fun_prop) (fun s hs => hne s 0 ?_)
        (fun s hs => hne s 1 ?_) ?_ 1
      · push_cast; linarith
      · push_cast; linarith
      · show θ q 0 - θ p 0 ∈ Ioo (0 : ℝ) 1
        rw [hθ0, hθ0]
        exact ⟨sub_pos.2 (ht.1 hpq), by linarith [ht.2 p q]⟩
    refine ⟨fun p => θ p 1, ⟨fun p q hpq => sub_pos.1 (key p q hpq).1, fun p q => ?_⟩, fun p => ?_⟩
    · rcases lt_trichotomy p q with hpq | rfl | hpq
      · linarith [(key p q hpq).2]
      · linarith
      · linarith [(key q p hpq).1]
    · rw [hθ, hv]
  · obtain ⟨t, ht, htu⟩ := h0
    choose v hv0 hv using fun p => exists_path_of_isPart (h.arc_isPart i) (u p) (htu p)
    let w : ∀ p, C(I, Icc (0 : ℝ) 1) := v
    refine ⟨fun p => w p 1, fun p q hpq => ?_, fun p => hv p 1⟩
    have key := pos_of_avoids (d := fun s => ((w q s : ℝ) - w p s)) (by fun_prop)
      (fun s hs => ?_) ?_ 1
    · exact Subtype.coe_lt_coe.1 (sub_pos.1 key)
    · have h1 : w q s = w p s := Subtype.ext (sub_eq_zero.1 hs)
      exact hpq.ne' (hu s ((hv q s).symm.trans ((congrArg (α i) h1).trans (hv p s))))
    · have h1 : ∀ p, w p 0 = t p := hv0
      show 0 < ((w q 0 : ℝ) - w p 0)
      rw [h1, h1]
      exact sub_pos.2 (Subtype.coe_lt_coe.2 (ht hpq))

/-- The numbering of points along a circle may be rotated. -/
theorem Follows.rotate {j : Fin S.numCircles} {x : Fin n → X.carrier} (h : Follows α β (.inl j) x)
    (r : ℕ) : Follows α β (.inl j) (x ∘ (finRotate n ^ r : Equiv.Perm (Fin n))) := by
  obtain ⟨t, ht, htx⟩ := h
  obtain ⟨t', ht', h1⟩ := ht.rotate_pow r
  refine ⟨t', ht', fun p => ?_⟩
  obtain ⟨m, hm⟩ := h1 p
  rw [circlePoint_eq_iff.2 ⟨m, hm⟩, htx]
  rfl

/-- Two numberings of the same points along an oriented interval agree. -/
theorem Follows.perm_eq_one (h : AreComponents X α β) {i : Fin S.numIntervals}
    {x x' : Fin n → X.carrier} (hx : Follows α β (.inr i) x) (hx' : Follows α β (.inr i) x')
    {π : Equiv.Perm (Fin n)} (hπ : ∀ p, x' (π p) = x p) : π = 1 := by
  obtain ⟨t, ht, htx⟩ := hx
  obtain ⟨t', ht', htx'⟩ := hx'
  have h1 : ∀ p, t' (π p) = t p := fun p =>
    (h.arc_isPart i).injective ((htx' _).trans ((hπ p).trans (htx p).symm))
  refine perm_eq_one_of_strictMono fun p q hpq => ht'.lt_iff_lt.1 ?_
  rw [h1, h1]
  exact ht hpq

/-- Two numberings of the same points along an oriented circle differ by a rotation. -/
theorem Follows.perm_eq_pow (h : AreComponents X α β) {j : Fin S.numCircles}
    {x x' : Fin n → X.carrier} (hx : Follows α β (.inl j) x) (hx' : Follows α β (.inl j) x')
    {π : Equiv.Perm (Fin n)} (hπ : ∀ p, x' (π p) = x p) : ∃ r : ℕ, π = finRotate n ^ r := by
  obtain ⟨t, ht, htx⟩ := hx
  obtain ⟨t', ht', htx'⟩ := hx'
  exact ht.exists_eq_pow ht' fun p => circlePoint_eq_iff.1
    ((h.circle_isPart j).injective ((htx' _).trans ((hπ p).trans (htx p).symm)))

/-- Points that follow each other along a component are different. -/
theorem Follows.injective (h : AreComponents X α β) {c : S.Component} {x : Fin n → X.carrier}
    (hx : Follows α β c x) : Injective x := by
  rcases c with j | i
  · obtain ⟨t, ht, htx⟩ := hx
    intro p q hpq
    obtain ⟨m, hm⟩ := circlePoint_eq_iff.1
      ((h.circle_isPart j).injective ((htx p).trans (hpq.trans (htx q).symm)))
    have h1 := ht.2 p q
    have h2 := ht.2 q p
    have h3 : ((m : ℤ) : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < (m : ℤ) := by linarith
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    obtain rfl : m = 0 := by omega
    exact ht.1.injective (by simpa using hm)
  · obtain ⟨t, ht, htx⟩ := hx
    exact fun p q hpq => ht.injective
      ((h.arc_isPart i).injective ((htx p).trans (hpq.trans (htx q).symm)))

/-- Points on different components are different. -/
theorem Follows.comp_eq (h : AreComponents X α β) {c c' : S.Component} {n' : ℕ}
    {x : Fin n → X.carrier} {x' : Fin n' → X.carrier} (hx : Follows α β c x)
    (hx' : Follows α β c' x') {p : Fin n} {p' : Fin n'} (hp : x p = x' p') : c = c' := by
  rcases c with j | i <;> rcases c' with j' | i' <;> obtain ⟨t, ht, htx⟩ := hx <;>
    obtain ⟨t', ht', htx'⟩ := hx' <;> have h1 := (htx p).trans (hp.trans (htx' p').symm)
  · rw [(h.circle_injective h1).1]
  · exact absurd h1.symm (h.arc_ne_circle _ _ _ _)
  · exact absurd h1 (h.arc_ne_circle _ _ _ _)
  · rw [(h.arc_injective h1).1]

/-- The point `x` lies on the component `c`. -/
def OnComponent (α : Fin S.numIntervals → interval.carrier → X.carrier)
    (β : Fin S.numCircles → circle.carrier → X.carrier) (c : S.Component) (x : X.carrier) : Prop :=
  ∃ y : Fin 1 → X.carrier, Follows α β c y ∧ y 0 = x

/-- The points of a circle lie on its component. -/
theorem onComponent_circle (j : Fin S.numCircles) (t : ℝ) :
    OnComponent α β (.inl j) (β j (circlePoint t)) :=
  ⟨fun _ => β j (circlePoint t), ⟨fun _ => t, ⟨Subsingleton.strictMono _, fun _ _ => by linarith⟩,
    fun _ => rfl⟩, rfl⟩

/-- The points of an interval lie on its component. -/
theorem onComponent_interval (i : Fin S.numIntervals) (t : Icc (0 : ℝ) 1) :
    OnComponent α β (.inr i) (α i t) :=
  ⟨fun _ => α i t, ⟨fun _ => t, Subsingleton.strictMono _, fun _ => rfl⟩, rfl⟩

/-- Every point lies on some component. -/
theorem exists_onComponent (h : AreComponents X α β) (x : X.carrier) :
    ∃ c, OnComponent α β c x := by
  rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
  · exact ⟨_, onComponent_interval i t⟩
  · exact ⟨_, onComponent_circle j t⟩

/-- Finitely many different real numbers can be numbered in increasing order. -/
theorem exists_strictMono {A T : Type*} [Finite A] [LinearOrder T] {t : A → T} (ht : Injective t) :
    ∃ (n : ℕ) (e : Fin n ≃ A), StrictMono (t ∘ e) := by
  have := Fintype.ofFinite A
  let _ : LinearOrder A := LinearOrder.lift' t ht
  exact ⟨_, (Fintype.orderIsoFinOfCardEq A rfl).toEquiv, fun p q hpq =>
    (Fintype.orderIsoFinOfCardEq A rfl).strictMono hpq⟩

/-- Finitely many different points on a component can be numbered along its orientation. -/
theorem exists_follows {A : Type*} [Finite A] {c : S.Component} {x : A → X.carrier}
    (hx : Injective x) (hc : ∀ a, OnComponent α β c (x a)) :
    ∃ (n : ℕ) (e : Fin n ≃ A), Follows α β c (x ∘ e) := by
  choose y hy hyx using hc
  rcases c with j | i
  · have h1 : ∀ a, ∃ t ∈ Ico (0 : ℝ) 1, β j (circlePoint t) = x a := fun a => by
      obtain ⟨t, -, ht⟩ := hy a
      obtain ⟨s, hs, hst⟩ := exists_circlePoint (circlePoint (t 0))
      exact ⟨s, hs, by rw [hst, ht, hyx]⟩
    choose t ht htx using h1
    have hti : Injective t := fun a b hab => hx (by rw [← htx a, ← htx b, hab])
    obtain ⟨n, e, he⟩ := exists_strictMono hti
    refine ⟨n, e, t ∘ e, ⟨he, fun p q => ?_⟩, fun p => htx _⟩
    show t (e q) < t (e p) + 1
    linarith [(ht (e p)).1, (ht (e q)).2]
  · have h1 : ∀ a, ∃ t : Icc (0 : ℝ) 1, α i t = x a := fun a => by
      obtain ⟨t, -, ht⟩ := hy a
      exact ⟨t 0, by rw [ht, hyx]⟩
    choose t htx using h1
    have hti : Injective t := fun a b hab => hx (by rw [← htx a, ← htx b, hab])
    obtain ⟨n, e, he⟩ := exists_strictMono hti
    exact ⟨n, e, t ∘ e, he, fun p => htx _⟩

/-- On every component there are `n` interior points that follow each other. -/
theorem exists_follows_interior (h : AreComponents X α β) (c : S.Component) (n : ℕ) :
    ∃ x : Fin n → X.carrier, Follows α β c x ∧ ∀ p, (𝓡∂ 1).IsInteriorPoint (x p) := by
  have hlt : ∀ p : Fin n, ((p : ℕ) + 1 : ℝ) / (n + 1) < 1 := fun p => by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ p.2
  have hpos : ∀ p : Fin n, (0 : ℝ) < ((p : ℕ) + 1 : ℝ) / (n + 1) := fun p => by positivity
  have hmono : StrictMono fun p : Fin n => ((p : ℕ) + 1 : ℝ) / (n + 1) := fun p q hpq => by
    have h1 : (p : ℕ) < q := hpq
    show ((p : ℕ) + 1 : ℝ) / (n + 1) < ((q : ℕ) + 1 : ℝ) / (n + 1)
    gcongr
  rcases c with j | i
  · exact ⟨fun p => β j (circlePoint (((p : ℕ) + 1 : ℝ) / (n + 1))),
      ⟨_, ⟨hmono, fun p q => by linarith [hlt q, hpos p]⟩, fun p => rfl⟩, fun p =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
          (h.not_isBoundaryPoint_circle _ _)⟩
  · let t : Fin n → Icc (0 : ℝ) 1 := fun p => ⟨((p : ℕ) + 1 : ℝ) / (n + 1), (hpos p).le, (hlt p).le⟩
    refine ⟨fun p => α i (t p), ⟨t, hmono, fun p => rfl⟩, fun p =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_⟩
    rcases (h.isBoundaryPoint_arc_iff i (t p)).1 hb with h0 | h1
    · exact (hpos p).ne' h0
    · exact (hlt p).ne h1

/-- A weighted mean of two positive numbers is positive. -/
theorem mean_pos (s : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < (1 - (s : ℝ)) * a + s * b := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) ha.le) (mul_pos h hb)

/-- Interior points that follow each other along a component can be moved into any others that do
so, and follow each other all the time. -/
theorem exists_motion (h : AreComponents X α β) {c : S.Component} {x x' : Fin n → X.carrier}
    (hx : Follows α β c x) (hx' : Follows α β c x') (hi : ∀ p, (𝓡∂ 1).IsInteriorPoint (x p))
    (hi' : ∀ p, (𝓡∂ 1).IsInteriorPoint (x' p)) :
    ∃ u : Fin n → C(I, X.carrier), (∀ p, u p 0 = x p) ∧ (∀ p, u p 1 = x' p) ∧
      ∀ s, Follows α β c (fun p => u p s) ∧ ∀ p, (𝓡∂ 1).IsInteriorPoint (u p s) := by
  rcases c with j | i
  · obtain ⟨t, ht, htx⟩ := hx
    obtain ⟨t', ht', htx'⟩ := hx'
    have hc : Continuous fun s : ℝ => β j (circlePoint s) :=
      (h.isLocalDiffeomorph_circle j).contMDiff.continuous
    refine ⟨fun p => ⟨fun s => β j (circlePoint ((1 - (s : ℝ)) * t p + s * t' p)),
      hc.comp (by fun_prop)⟩, fun p => by simp [htx], fun p => by simp [htx'],
      fun s => ⟨⟨fun p => (1 - (s : ℝ)) * t p + s * t' p, ⟨fun p q hpq => ?_, fun p q => ?_⟩,
        fun p => rfl⟩, fun p => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
          (h.not_isBoundaryPoint_circle _ _)⟩⟩
    · have h1 := mean_pos s (sub_pos.2 (ht.1 hpq)) (sub_pos.2 (ht'.1 hpq))
      show (1 - (s : ℝ)) * t p + s * t' p < (1 - (s : ℝ)) * t q + s * t' q
      linarith
    · have h1 := mean_pos s (sub_pos.2 (ht.2 p q)) (sub_pos.2 (ht'.2 p q))
      show (1 - (s : ℝ)) * t q + s * t' q < (1 - (s : ℝ)) * t p + s * t' p + 1
      linarith
  · obtain ⟨t, ht, htx⟩ := hx
    obtain ⟨t', ht', htx'⟩ := hx'
    have hc : Continuous (α i) := (h.arc_isPart i).isLocalDiffeomorph.contMDiff.continuous
    have hin : ∀ r : Icc (0 : ℝ) 1, (𝓡∂ 1).IsInteriorPoint (α i r) ↔ 0 < (r : ℝ) ∧ (r : ℝ) < 1 :=
      fun r => by
        rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, h.isBoundaryPoint_arc_iff,
          not_or, lt_iff_le_and_ne, lt_iff_le_and_ne]
        exact ⟨fun h1 => ⟨⟨r.2.1, Ne.symm h1.1⟩, r.2.2, h1.2⟩, fun h1 => ⟨h1.1.2.symm, h1.2.2⟩⟩
    have ht1 : ∀ p, 0 < (t p : ℝ) ∧ (t p : ℝ) < 1 := fun p => (hin _).1 (by rw [htx]; exact hi p)
    have ht1' : ∀ p, 0 < (t' p : ℝ) ∧ (t' p : ℝ) < 1 :=
      fun p => (hin _).1 (by rw [htx']; exact hi' p)
    have hm : ∀ (s : I) p, 0 < (1 - (s : ℝ)) * t p + s * t' p ∧
        (1 - (s : ℝ)) * t p + s * t' p < 1 := fun s p => by
      have h1 := mean_pos s (sub_pos.2 (ht1 p).2) (sub_pos.2 (ht1' p).2)
      exact ⟨mean_pos s (ht1 p).1 (ht1' p).1, by linarith⟩
    let w : Fin n → I → Icc (0 : ℝ) 1 := fun p s =>
      ⟨(1 - (s : ℝ)) * t p + s * t' p, (hm s p).1.le, (hm s p).2.le⟩
    have hw : ∀ p, Continuous (w p) := fun p => Continuous.subtype_mk (by fun_prop) _
    refine ⟨fun p => ⟨fun s => α i (w p s), hc.comp (hw p)⟩, fun p => ?_, fun p => ?_,
      fun s => ⟨⟨fun p => w p s, fun p q hpq => ?_, fun p => rfl⟩, fun p => (hin _).2 (hm s p)⟩⟩
    · have h1 : w p 0 = t p := Subtype.ext (by simp [w])
      exact (congrArg (α i) h1).trans (htx p)
    · have h1 : w p 1 = t' p := Subtype.ext (by simp [w])
      exact (congrArg (α i) h1).trans (htx' p)
    · have h1 := mean_pos s (sub_pos.2 (Subtype.coe_lt_coe.2 (ht hpq)))
        (sub_pos.2 (Subtype.coe_lt_coe.2 (ht' hpq)))
      show (1 - (s : ℝ)) * t p + s * t' p < (1 - (s : ℝ)) * t q + s * t' q
      linarith

/-! ### Diagrams and their codes -/

/-- The map of half-edges induced by a map `f` of the internal vertices, with a rotation `r v` of
the three half-edges at every internal vertex `v`, and a map `g` of the legs. -/
def halfEdgeMap {V V' L L' : Type*} (f : V → V') (r : V → Fin 3) (g : L → L') :
    Jacobi.HalfEdge V L → Jacobi.HalfEdge V' L' :=
  Sum.map (fun a => (f a.1, a.2 + r a.1)) g

variable {V L V' L' : Type*}

variable (α β) in
/-- `J` is a code of the diagram `D`, which is based on the one-manifold with the components `α`,
`β` and on the labels `C`: the vertices, the legs attached to each component and the legs with a
label are numbered, and `J` records the edges, the labels and the order of the points of attachment
along each component. -/
def IsCode (J : JacobiDiagram S C)
    (D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L) : Prop :=
  ∃ (f : V ≃ Fin J.numVertices) (r : V → Fin 3)
    (g : L ≃ (Σ c, Fin (J.numPoints c)) ⊕ Fin J.numLegs),
    (∀ a, J.mate (halfEdgeMap f r g a) = halfEdgeMap f r g (D.pair a)) ∧
    (∀ l, D.place (g.symm (.inr l)) = .inr (J.colour l)) ∧
    ∀ c, ∃ x, Follows α β c x ∧ ∀ p, D.place (g.symm (.inl ⟨c, p⟩)) = .inl (x p)

/-- The diagrams `D` and `D'` are isotopic: an isomorphism of their graphs, which keeps the cyclic
orders at the vertices, matches their legs, and while the graph and the labels of `D` stay the same,
its points of attachment move along the skeleton to those of `D'`, through diagrams. -/
def IsIsotopicTo (D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L)
    (D' : Jacobi.SkeletonDiagram X.carrier X.orientation C V' L') : Prop :=
  ∃ (f : V ≃ V') (r : V → Fin 3) (g : L ≃ L'),
    (∀ a, D'.pair (halfEdgeMap f r g a) = halfEdgeMap f r g (D.pair a)) ∧
    ∃ γ : I → Jacobi.SkeletonDiagram X.carrier X.orientation C V L,
      γ 0 = D ∧ (∀ s, (γ s).toDiagram = D.toDiagram) ∧
      (∀ l, ∃ y : C(I, X.carrier) ⊕ C, ∀ s, (γ s).place l = y.map (fun u => u s) id) ∧
      ∀ l, (γ 1).place l = D'.place (g l)

/-- A bijection of disjoint unions that keeps the summands consists of bijections of them. -/
theorem exists_sigma_equiv {ι B B' : Type*} {A A' : ι → Type*}
    (h : (Σ c, A c) ⊕ B ≃ (Σ c, A' c) ⊕ B')
    (h1 : ∀ c a, ∃ a', h (.inl ⟨c, a⟩) = .inl ⟨c, a'⟩) (h2 : ∀ b, ∃ b', h (.inr b) = .inr b') :
    ∃ (e : ∀ c, A c ≃ A' c) (t : B ≃ B'),
      (∀ c a, h (.inl ⟨c, a⟩) = .inl ⟨c, e c a⟩) ∧ ∀ b, h (.inr b) = .inr (t b) := by
  choose e he using h1
  choose t ht using h2
  refine ⟨fun c => Equiv.ofBijective (e c) ⟨fun a b hab => ?_, fun a' => ?_⟩,
    Equiv.ofBijective t ⟨fun a b hab => ?_, fun b' => ?_⟩, he, ht⟩
  · have h3 : h (.inl ⟨c, a⟩) = h (.inl ⟨c, b⟩) := by rw [he, he, hab]
    simpa using h3
  · obtain ⟨y, hy⟩ := h.surjective (.inl ⟨c, a'⟩)
    rcases y with ⟨c', a⟩ | b
    · rw [he] at hy
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj (Sum.inl_injective hy)
      exact ⟨a, eq_of_heq h3⟩
    · rw [ht] at hy
      exact absurd hy.symm Sum.inl_ne_inr
  · have h3 : h (.inr a) = h (.inr b) := by rw [ht, ht, hab]
    simpa using h3
  · obtain ⟨y, hy⟩ := h.surjective (.inr b')
    rcases y with ⟨c', a⟩ | b
    · rw [he] at hy
      exact absurd hy Sum.inl_ne_inr
    · rw [ht] at hy
      exact ⟨b, Sum.inr_injective hy⟩

/-- Numberings by `Fin n` and `Fin n'` with equal `n` and `n'` are the same. -/
theorem Follows.cast {c : S.Component} {n' : ℕ} {x : Fin n → X.carrier} (hx : Follows α β c x)
    (h : n' = n) : Follows α β c fun p => x (Fin.cast h p) := by
  subst h
  exact hx

/-- Two codes of one diagram are isomorphic. -/
theorem IsCode.iso (h : AreComponents X α β) {J J' : JacobiDiagram S C}
    {D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L} (hJ : IsCode α β J D)
    (hJ' : IsCode α β J' D) : Nonempty (J.Iso J') := by
  obtain ⟨f, r, g, hp, hl, hc⟩ := hJ
  obtain ⟨f', r', g', hp', hl', hc'⟩ := hJ'
  choose x hx hxp using hc
  choose x' hx' hxp' using hc'
  obtain ⟨e, t, he, ht⟩ := exists_sigma_equiv (g.symm.trans g') (fun c p => by
      have h1 := hxp c p
      rcases h2 : g' (g.symm (.inl ⟨c, p⟩)) with ⟨c', p'⟩ | l'
      · have h3 := hxp' c' p'
        rw [← h2, Equiv.symm_apply_apply, h1] at h3
        obtain rfl := (hx c).comp_eq h (hx' c') (Sum.inl_injective h3)
        exact ⟨p', h2⟩
      · have h3 := hl' l'
        rw [← h2, Equiv.symm_apply_apply, h1] at h3
        exact absurd h3 Sum.inl_ne_inr) (fun l => by
      have h1 := hl l
      rcases h2 : g' (g.symm (.inr l)) with ⟨c', p'⟩ | l'
      · have h3 := hxp' c' p'
        rw [← h2, Equiv.symm_apply_apply, h1] at h3
        exact absurd h3.symm Sum.inl_ne_inr
      · exact ⟨l', h2⟩)
  have hk : J.numPoints = J'.numPoints := funext fun c => Fin.equiv_iff_eq.1 ⟨e c⟩
  let π : ∀ c, Equiv.Perm (Fin (J.numPoints c)) := fun c =>
    (e c).trans (finCongr (congrFun hk c).symm)
  have hπ : ∀ c p, x' c (Fin.cast (congrFun hk c) (π c p)) = x c p := fun c p => by
    have h1 : g.symm (.inl ⟨c, p⟩) = g'.symm (.inl ⟨c, e c p⟩) := by
      rw [← he c p]
      simp
    have h2 := hxp c p
    rw [h1, hxp'] at h2
    exact Sum.inl_injective h2
  have hr : ∀ a : Jacobi.HalfEdge V L,
      JacobiDiagram.relabelEnd (f.symm.trans f') (fun w => r' (f.symm w) - r (f.symm w)) hk
        (fun c => π c) t (halfEdgeMap f r g a) = halfEdgeMap f' r' g' a := by
    rintro (⟨v, i⟩ | l)
    · simp [halfEdgeMap, JacobiDiagram.relabelEnd]
    · obtain ⟨y, rfl⟩ := g.symm.surjective l
      rcases y with ⟨c, p⟩ | l
      · have h1 : g' (g.symm (.inl ⟨c, p⟩)) = .inl ⟨c, e c p⟩ := he c p
        simp [halfEdgeMap, JacobiDiagram.relabelEnd, h1, π]
      · have h1 : g' (g.symm (.inr l)) = .inr (t l) := ht l
        simp [halfEdgeMap, JacobiDiagram.relabelEnd, h1]
  refine ⟨⟨f.symm.trans f', fun w => r' (f.symm w) - r (f.symm w), hk, π,
    ⟨fun j => ?_, fun i => ?_⟩, t, fun l => ?_, fun b => ?_⟩⟩
  · exact (hx _).perm_eq_pow h ((hx' _).cast (congrFun hk (.inl j))) (hπ _)
  · exact (hx _).perm_eq_one h ((hx' _).cast (congrFun hk (.inr i))) (hπ _)
  · have h1 : g.symm (.inr l) = g'.symm (.inr (t l)) := by
      rw [← ht l]
      simp
    have h2 := hl l
    rw [h1, hl'] at h2
    exact Sum.inr_injective h2
  · obtain ⟨a, rfl⟩ : ∃ a, halfEdgeMap f r g a = b := by
      rcases b with ⟨w, i⟩ | y
      · exact ⟨.inl (f.symm w, i - r (f.symm w)), by simp [halfEdgeMap]⟩
      · exact ⟨.inr (g.symm y), by simp [halfEdgeMap]⟩
    rw [hp, hr, hr, hp']

/-- A diagram isomorphic to a code of `D` is a code of `D`. -/
theorem IsCode.of_iso {J J' : JacobiDiagram S C}
    {D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L} (hJ : IsCode α β J D)
    (e : J.Iso J') : IsCode α β J' D := by
  obtain ⟨f, r, g, hp, hl, hc⟩ := hJ
  let G : (Σ c, Fin (J.numPoints c)) ⊕ Fin J.numLegs ≃
      (Σ c, Fin (J'.numPoints c)) ⊕ Fin J'.numLegs :=
    Equiv.sumCongr (Equiv.sigmaCongrRight fun c =>
      (e.pointPerm c).trans (finCongr (congrFun e.numPoints_eq c))) e.legEquiv
  have hr : ∀ a, JacobiDiagram.relabelEnd e.vertexEquiv e.rotation e.numPoints_eq
      (fun c => e.pointPerm c) e.legEquiv (halfEdgeMap f r g a) =
        halfEdgeMap (f.trans e.vertexEquiv) (fun v => r v + e.rotation (f v)) (g.trans G) a := by
    rintro (⟨v, i⟩ | l)
    · simp [halfEdgeMap, JacobiDiagram.relabelEnd, add_assoc]
    · show Sum.inr _ = Sum.inr (G (g l))
      rcases g l with ⟨c, p⟩ | l' <;> rfl
  refine ⟨f.trans e.vertexEquiv, fun v => r v + e.rotation (f v), g.trans G, fun a => ?_,
    fun l => ?_, fun c => ?_⟩
  · rw [← hr, ← hr, ← hp, e.mate_comm]
  · have h1 := hl (e.legEquiv.symm l)
    rw [← e.colour_comp, Equiv.apply_symm_apply] at h1
    exact h1
  · obtain ⟨x, hx, hxp⟩ := hc c
    refine ⟨fun p => x ((e.pointPerm c).symm (Fin.cast (congrFun e.numPoints_eq c).symm p)), ?_,
      fun p => hxp _⟩
    refine Follows.cast (x := fun p => x ((e.pointPerm c).symm p)) ?_
      (congrFun e.numPoints_eq c).symm
    rcases c with j | i
    · obtain ⟨k, hk⟩ := e.isRenumbering.1 j
      have h2 : (e.pointPerm (.inl j))⁻¹ ∈ Submonoid.powers (finRotate (J.numPoints (.inl j))) := by
        rw [mem_powers_iff_mem_zpowers, hk]
        exact inv_mem (pow_mem (Subgroup.mem_zpowers _) k)
      obtain ⟨m, hm⟩ := h2
      have h3 := hx.rotate m
      rw [show finRotate (J.numPoints (.inl j)) ^ m = (e.pointPerm (.inl j))⁻¹ from hm] at h3
      exact h3
    · rw [e.isRenumbering.2 i]
      exact hx

/-- An isotopic diagram has the same codes. -/
theorem IsCode.of_isotopic (h : AreComponents X α β) {J : JacobiDiagram S C}
    {D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L}
    {D' : Jacobi.SkeletonDiagram X.carrier X.orientation C V' L'} (hJ : IsCode α β J D)
    (hD : IsIsotopicTo D D') : IsCode α β J D' := by
  obtain ⟨f, r, g, hp, hl, hc⟩ := hJ
  obtain ⟨f', r', g', hp', γ, h0, -, hy, h1⟩ := hD
  choose y hy using hy
  subst h0
  refine ⟨f'.symm.trans f, fun v => r (f'.symm v) - r' (f'.symm v), g'.symm.trans g, fun a => ?_,
    fun l => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ b, halfEdgeMap f' r' g' b = a := by
      rcases a with ⟨w, i⟩ | y
      · exact ⟨.inl (f'.symm w, i - r' (f'.symm w)), by simp [halfEdgeMap]⟩
      · exact ⟨.inr (g'.symm y), by simp [halfEdgeMap]⟩
    have hr : ∀ a, halfEdgeMap (f'.symm.trans f) (fun v => r (f'.symm v) - r' (f'.symm v))
        (g'.symm.trans g) (halfEdgeMap f' r' g' a) = halfEdgeMap f r g a := by
      rintro (⟨v, i⟩ | l) <;> simp [halfEdgeMap]
    rw [hp', hr, hr, hp]
  · show D'.place (g' (g.symm (.inr l))) = _
    have h2 := hl l
    rw [hy] at h2
    rw [← h1, hy]
    rcases hz : y (g.symm (.inr l)) with u | b
    · rw [hz] at h2
      exact absurd h2 Sum.inl_ne_inr
    · rw [hz] at h2
      exact h2
  · obtain ⟨x, hx, hxp⟩ := hc c
    have h2 : ∀ p, ∃ u : C(I, X.carrier), y (g.symm (.inl ⟨c, p⟩)) = .inl u := fun p => by
      have h3 := hxp p
      rw [hy] at h3
      rcases hz : y (g.symm (.inl ⟨c, p⟩)) with u | b
      · exact ⟨u, rfl⟩
      · rw [hz] at h3
        exact absurd h3.symm Sum.inl_ne_inr
    choose u hu using h2
    have h3 : ∀ p s, (γ s).place (g.symm (.inl ⟨c, p⟩)) = .inl (u p s) := fun p s => by
      rw [hy, hu]
      rfl
    refine ⟨fun p => u p 1, Follows.of_path h (fun s p q hpq => ?_) ?_, fun p => ?_⟩
    · have h4 := (γ s).eq_of_place _ _ _ (h3 p s) ((h3 q s).trans (congrArg Sum.inl hpq.symm))
      simpa using h4
    · have h4 : (fun p => u p 0) = x :=
        funext fun p => Sum.inl_injective ((h3 p 0).symm.trans (hxp p))
      rw [h4]
      exact hx
    · show D'.place (g' (g.symm (.inl ⟨c, p⟩))) = _
      rw [← h1, h3]

/-- Diagrams with a common code are isotopic. -/
theorem IsCode.isotopic (h : AreComponents X α β) {J : JacobiDiagram S C}
    {D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L}
    {D' : Jacobi.SkeletonDiagram X.carrier X.orientation C V' L'} (hJ : IsCode α β J D)
    (hJ' : IsCode α β J D') : IsIsotopicTo D D' := by
  obtain ⟨f, r, g, hp, hl, hc⟩ := hJ
  obtain ⟨f', r', g', hp', hl', hc'⟩ := hJ'
  choose x hx hxp using hc
  choose x' hx' hxp' using hc'
  choose u hu0 hu1 hu hui using fun c => exists_motion h (hx c) (hx' c)
    (fun p => D.isInteriorPoint_of_place _ _ (hxp c p))
    (fun p => D'.isInteriorPoint_of_place _ _ (hxp' c p))
  let y : L → C(I, X.carrier) ⊕ C := fun l => (g l).map (fun q => u q.1 q.2) J.colour
  have hy : ∀ l s z, (y l).map (fun u => u s) id = .inl z →
      ∃ c p, g l = .inl ⟨c, p⟩ ∧ u c p s = z := by
    intro l s z hz
    rcases hg : g l with ⟨c, p⟩ | k
    · simp only [y, hg] at hz
      exact ⟨c, p, rfl, Sum.inl_injective hz⟩
    · simp only [y, hg] at hz
      exact absurd hz.symm Sum.inl_ne_inr
  let γ : I → Jacobi.SkeletonDiagram X.carrier X.orientation C V L := fun s =>
    { toDiagram := D.toDiagram
      place := fun l => (y l).map (fun u => u s) id
      isInteriorPoint_of_place := fun l z hz => by
        obtain ⟨c, p, -, rfl⟩ := hy l s z hz
        exact hui c s p
      eq_of_place := fun l l' z hz hz' => by
        obtain ⟨c, p, hg, h1⟩ := hy l s z hz
        obtain ⟨c', p', hg', h1'⟩ := hy l' s z hz'
        obtain rfl := (hu c s).comp_eq h (hu c' s) (h1.trans h1'.symm)
        obtain rfl := (hu c s).injective h (h1.trans h1'.symm)
        exact g.injective (hg.trans hg'.symm) }
  have hγ0 : (γ 0).place = D.place := by
    funext l
    obtain ⟨l, rfl⟩ := g.symm.surjective l
    rcases l with ⟨c, p⟩ | k
    · simp [γ, y, hu0, hxp]
    · simp [γ, y, hl]
  refine ⟨f.trans f'.symm, fun v => r v - r' (f'.symm (f v)), g.trans g'.symm, fun a => ?_, γ, ?_,
    fun _ => rfl, fun l => ⟨y l, fun _ => rfl⟩, fun l => ?_⟩
  · have hr : ∀ a, halfEdgeMap f' r' g' (halfEdgeMap (f.trans f'.symm)
        (fun v => r v - r' (f'.symm (f v))) (g.trans g'.symm) a) = halfEdgeMap f r g a := by
      rintro (⟨v, i⟩ | l) <;> simp [halfEdgeMap, add_assoc]
    have hi : Injective (halfEdgeMap f' r' g') := by
      refine Injective.sumMap (fun a b hab => ?_) g'.injective
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      have h3 := f'.injective h1
      exact Prod.ext h3 (by rw [h3] at h2; exact add_right_cancel h2)
    refine hi ?_
    rw [← hp', hr, hr, hp]
  · have h1 : ∀ D' : Jacobi.SkeletonDiagram X.carrier X.orientation C V L,
        D'.toDiagram = D.toDiagram → D'.place = D.place → D' = D := by
      rintro ⟨Γ, pl, _, _⟩ h1 h2
      cases D
      simp only at h1 h2
      subst h1 h2
      rfl
    exact h1 _ rfl hγ0
  · obtain ⟨l, rfl⟩ := g.symm.surjective l
    rcases l with ⟨c, p⟩ | k
    · simp [γ, y, hu1, hxp']
    · simp [γ, y, hl']

/-- Every diagram has a code. -/
theorem exists_isCode (h : AreComponents X α β)
    (D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L) :
    ∃ J : JacobiDiagram S C, IsCode α β J D := by
  have := D.finite_vertices
  have := D.finite_legs
  have hk : ∀ l, ∃ o : Option S.Component,
      (∀ c, o = some c → ∃ x, D.place l = .inl x ∧ OnComponent α β c x) ∧
        (o = none → ∃ b, D.place l = .inr b) := fun l => by
    rcases hl : D.place l with x | b
    · obtain ⟨c, hc⟩ := exists_onComponent h x
      exact ⟨some c, fun c' hc' => ⟨x, rfl, Option.some_injective _ hc' ▸ hc⟩,
        fun hc' => by simp at hc'⟩
    · exact ⟨none, fun c hc => by simp at hc, fun _ => ⟨b, rfl⟩⟩
  choose κ hκ hκ' using hk
  choose x hx hxc using fun (c : S.Component) (l : {l // κ l = some c}) => hκ l.1 c l.2
  choose b hb using fun l : {l // κ l = none} => hκ' l.1 l.2
  choose n e he using fun c => exists_follows (x := x c) (fun l l' hll => Subtype.ext
    (D.eq_of_place _ _ _ (hx c l) ((hx c l').trans (congrArg Sum.inl hll.symm)))) (hxc c)
  let e' := (Finite.equivFin {l // κ l = none}).symm
  let φ : (Σ c, Fin (n c)) ⊕ Fin (Nat.card {l // κ l = none}) → L :=
    Sum.elim (fun q => (e q.1 q.2).1) fun k => (e' k).1
  have hφ : Bijective φ := by
    constructor
    · rintro (⟨c, p⟩ | k) (⟨c', p'⟩ | k') hq
      · have h1 : (e c p).1 = (e c' p').1 := hq
        obtain rfl : c = c' := Option.some_injective _ ((e c p).2.symm.trans (h1 ▸ (e c' p').2))
        rw [(e c).injective (Subtype.ext h1)]
      · have h1 : (e c p).1 = (e' k').1 := hq
        exact absurd ((e c p).2.symm.trans (h1 ▸ (e' k').2)) (by simp)
      · have h1 : (e' k).1 = (e c' p').1 := hq
        exact absurd ((e' k).2.symm.trans (h1 ▸ (e c' p').2)) (by simp)
      · rw [e'.injective (Subtype.ext hq)]
    · intro l
      rcases hl : κ l with - | c
      · exact ⟨.inr (e'.symm ⟨l, hl⟩), by simp [φ]⟩
      · exact ⟨.inl ⟨c, (e c).symm ⟨l, hl⟩⟩, by simp [φ]⟩
  let f := Finite.equivFin V
  let G := (Equiv.ofBijective φ hφ).symm
  let H : Jacobi.HalfEdge V L ≃ JacobiDiagram.End (Nat.card V) n (Nat.card {l // κ l = none}) :=
    Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl _)) G
  refine ⟨⟨Nat.card V, n, _, fun k => b (e' k), fun a => H (D.pair (H.symm a)), fun a => by simp,
    fun a ha => D.pair_ne (H.symm a) (H.eq_symm_apply.2 ha)⟩, f, fun _ => 0, G, fun a => ?_,
    fun k => hb (e' k), fun c => ⟨_, he c, fun p => hx c (e c p)⟩⟩
  have h1 : ∀ a, halfEdgeMap f (fun _ => 0) G a = H a := by
    rintro (⟨v, i⟩ | l) <;> simp [halfEdgeMap, H]
  show H (D.pair (H.symm (halfEdgeMap f (fun _ => 0) G a))) =
    halfEdgeMap f (fun _ => 0) G (D.pair a)
  rw [h1, h1, Equiv.symm_apply_apply]

/-- Every combinatorial diagram is the code of a diagram. -/
theorem exists_diagram (h : AreComponents X α β) (J : JacobiDiagram S C) :
    ∃ (V L : Type) (D : Jacobi.SkeletonDiagram X.carrier X.orientation C V L), IsCode α β J D := by
  choose x hx hxi using fun c => exists_follows_interior h c (J.numPoints c)
  refine ⟨Fin J.numVertices, (Σ c, Fin (J.numPoints c)) ⊕ Fin J.numLegs,
    { pair := ⟨J.mate, J.mate, J.mate_mate, J.mate_mate⟩
      pair_pair := J.mate_mate
      pair_ne := J.mate_ne
      place := Sum.map (fun q => x q.1 q.2) J.colour
      isInteriorPoint_of_place := ?_
      eq_of_place := ?_ }, Equiv.refl _, fun _ => 0, Equiv.refl _, fun a => ?_, fun k => rfl,
    fun c => ⟨_, hx c, fun p => rfl⟩⟩
  · rintro (⟨c, p⟩ | k) z hz
    · obtain rfl := Sum.inl_injective hz
      exact hxi c p
    · exact absurd hz.symm Sum.inl_ne_inr
  · rintro (⟨c, p⟩ | k) (⟨c', p'⟩ | k') z hz hz'
    · have h1 := Sum.inl_injective (hz.trans hz'.symm)
      obtain rfl := (hx c).comp_eq h (hx c') h1
      obtain rfl := (hx c).injective h h1
      rfl
    · exact absurd hz'.symm Sum.inl_ne_inr
    · exact absurd hz.symm Sum.inl_ne_inr
    · exact absurd hz'.symm Sum.inl_ne_inr
  · have h1 : ∀ a : J.Ends, halfEdgeMap (Equiv.refl _) (fun _ => 0) (Equiv.refl _) a = a := by
      rintro (⟨v, i⟩ | l) <;> simp [halfEdgeMap]
    rw [h1, h1]
    rfl

/-- **Jacobi diagrams on a skeleton.** Let the one-manifold `X` consist of the oriented intervals
`α` and circles `β`, as many as the skeleton `S` has. The isotopy classes of the official diagrams
based on `X` and the labels `C` correspond to the isomorphism classes of the combinatorial diagrams
on `S` with legs coloured by `C`: the class of `D` corresponds to that of `J` exactly when `J` is a
code of `D`. -/
theorem exists_equiv (h : AreComponents X α β) :
    ∃ e : Quot (fun D D' : Σ V L : Type, Jacobi.SkeletonDiagram X.carrier X.orientation C V L =>
          IsIsotopicTo D.2.2 D'.2.2) ≃
        Quot fun J J' : JacobiDiagram S C => Nonempty (J.Iso J'),
      ∀ D J, e (Quot.mk _ D) = Quot.mk _ J ↔ IsCode α β J D.2.2 := by
  choose code hcode using fun D : Σ V L : Type,
    Jacobi.SkeletonDiagram X.carrier X.orientation C V L => exists_isCode h D.2.2
  choose V L D hD using fun J : JacobiDiagram S C => exists_diagram h J
  refine ⟨⟨Quot.lift (fun D => Quot.mk _ (code D)) fun D D' hDD' =>
      Quot.sound (((hcode D).of_isotopic h hDD').iso h (hcode D')),
    Quot.lift (fun J => Quot.mk _ ⟨V J, L J, D J⟩) fun J J' ⟨e⟩ =>
      Quot.sound (((hD J).of_iso e).isotopic h (hD J')), ?_, ?_⟩,
    fun E J => ⟨fun hE => ?_, fun hJ => ?_⟩⟩
  · rintro ⟨E⟩
    exact Quot.sound ((hD _).isotopic h (hcode E))
  · rintro ⟨J⟩
    exact Quot.sound ((hcode ⟨V J, L J, D J⟩).iso h (hD J))
  · have key : ∀ K K' : JacobiDiagram S C,
        Relation.EqvGen (fun J J' => Nonempty (J.Iso J')) K K' →
          (IsCode α β K E.2.2 ↔ IsCode α β K' E.2.2) := fun K K' hK => by
      induction hK with
      | rel K K' e =>
        obtain ⟨e⟩ := e
        exact ⟨fun hK => hK.of_iso e, fun hK' =>
          (hD K).of_isotopic h (((hD K).of_iso e).isotopic h hK')⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ (Quot.eqvGen_exact hE)).1 (hcode E)
  · exact Quot.sound ((hcode E).iso h hJ)

end Published3.Links.DrawnDiagram
