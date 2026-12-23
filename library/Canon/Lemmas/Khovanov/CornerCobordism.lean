/-
Composites of 1-cobordisms between oriented 0-manifolds: the vertical cobordism is an identity,
and a cap followed by its flip.
-/
import Canon.Topology.Knot.Khovanov.Cobordism.ExtendedTQFT

/-!
# Composites of 1-cobordisms with corners

A 1-cobordism between oriented 0-manifolds is given by its arcs and its number of circles, and
`OneCobordism.IsComposite c d e` says that `e` is obtained by gluing `c` and `d` along the middle
0-manifold: the arcs of `e` are the walks through the arcs of `c` and `d`, and the closed walks
are new circles.

## Main results

* `OneCobordism.circles_eq_zero_of_isBasic`: a basic 1-cobordism has no circles.
* `OneCobordism.isComposite_vert_left`, `OneCobordism.isComposite_vert_right`: the vertical
  cobordism is an identity on both sides.
* `OneCobordism.isComposite_flip_capCup`: for a cobordism `b` out of the empty 0-manifold,
  `b.capCup` is the composite of the flip of `b` followed by `b`.
* `OneCobordism.closing_capCup_vert_sameCycle_iff`: the boundary circles between `b.capCup` and
  the vertical cobordism, apart from the circles of `b.capCup`, are the arcs of `b`.
* `OneCobordism.contractionComponentsEquiv`: the connected components of the surface
  `b × [0, 1]` are the arcs and the circles of `b`.
* `TwoCobordism.comp_bijective_of_euler_eq_one`: in a 2-cobordism all of whose components have
  Euler characteristic `1`, every component has genus `0` and exactly one boundary circle.
-/

/-- The oriented 0-manifold `n` has `n` minus points. -/
theorem OrientedZeroManifold.natCard_minus_std (n : ℕ) :
    Nat.card {x // (OrientedZeroManifold.std n).isPlus x = false} = n := by
  have h1 : Fintype.card {k : Fin (2 * n) // decide ((k : ℕ) < n) = true} = n := by
    simp [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
  rw [Nat.card_eq_fintype_card, ← (OrientedZeroManifold.std n).balanced]
  exact h1

namespace OneCobordism

/-- A basic 1-cobordism has no circles: a point of a circle is joined to no boundary point. -/
theorem circles_eq_zero_of_isBasic {M N : OrientedZeroManifold} {c : OneCobordism M N}
    (h : c.IsBasic) : c.circles = 0 := by
  by_contra hc
  obtain ⟨q, hq, r, rfl⟩ := h (.inr ⟨⟨0, by omega⟩, 0⟩)
  obtain ⟨_, h'⟩ := isClopen_range_inr.connectedComponent_subset (Set.mem_range_self _) hq
  rcases r with x | y <;> simp only [OneCobordism.boundary] at h' <;> split_ifs at h'

section Walk

variable {S H : Type*} (g : S → S ⊕ H)

/-- A walk by a step function leaves at one place only. -/
theorem exit_unique {a s s' : S} {h h' : H}
    (hs : Relation.ReflTransGen (fun s s' => g s = .inl s') a s) (hh : g s = .inr h)
    (hs' : Relation.ReflTransGen (fun s s' => g s = .inl s') a s') (hh' : g s' = .inr h') :
    h = h' := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head hs' with rfl | ⟨a₁, ha₁, -⟩
    · exact Sum.inr.inj (hh.symm.trans hh')
    · exact absurd (ha₁.symm.trans hh) (by simp)
  | head ha₁ _ ih =>
    rcases Relation.ReflTransGen.cases_head hs' with rfl | ⟨a₂, ha₂, hs₂⟩
    · exact absurd (ha₁.symm.trans hh') (by simp)
    · obtain rfl : _ = a₂ := Sum.inl.inj (ha₁.symm.trans ha₂)
      exact ih hs₂

/-- A step function along which a rank decreases has no closed walk. -/
theorem not_transGen_self_of_rank (r : S → ℕ) (hr : ∀ s s', g s = .inl s' → r s' < r s) (s : S) :
    ¬ Relation.TransGen (fun s s' => g s = .inl s') s s := by
  have key : ∀ a b, Relation.TransGen (fun s s' => g s = .inl s') a b → r b < r a := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact (hr _ _ h).trans ih
  exact fun h => lt_irrefl _ (key s s h)

end Walk

variable {L M N : OrientedZeroManifold}

/-- The vertical cobordism is an identity on the left: gluing it below a 1-cobordism `c` gives
`c` back. -/
theorem isComposite_vert_left (c : OneCobordism M N) : IsComposite (vert M) c c := by
  have hrank : ∀ s s', glueStep (vert M) c s = .inl s' →
      Sum.elim (Sum.elim (fun _ => 2) fun _ => 0) (fun _ => 1) s' <
        Sum.elim (Sum.elim (fun _ => 2) fun _ => 0) (fun _ => 1) s := by
    rintro ((x | y) | t) s' h
    · obtain rfl : Sum.inr (Sum.inl x) = s' := Sum.inl.inj h
      exact Nat.lt_succ_self 1
    · exact absurd h (by simp [glueStep, vert])
    · cases hc : c.arc t with
      | inl y =>
        have h' : glueStep (vert M) c (.inr t) = .inl (.inl (.inr y)) := by simp [glueStep, hc]
        obtain rfl : Sum.inl (Sum.inr y) = s' := Sum.inl.inj (h'.symm.trans h)
        exact Nat.zero_lt_one
      | inr y => exact absurd h (by simp [glueStep, hc])
  have hwalk : ∀ t : Tail M N, ∃ s,
      Relation.ReflTransGen (fun s s' => glueStep (vert M) c s = .inl s')
        (t.elim (.inl ∘ .inl) (.inr ∘ .inr)) s ∧ glueStep (vert M) c s = .inr (c.arc t) := by
    rintro (x | y)
    · cases hc : c.arc (.inl x) with
      | inl y =>
        refine ⟨.inl (.inr y), ?_, by simp [glueStep, vert]⟩
        exact Relation.ReflTransGen.head (b := .inr (.inl x)) (by simp [glueStep, vert])
          (Relation.ReflTransGen.single (by simp [glueStep, hc]))
      | inr y =>
        exact ⟨.inr (.inl x), Relation.ReflTransGen.single (by simp [glueStep, vert]),
          by simp [glueStep, hc]⟩
    · cases hc : c.arc (.inr y) with
      | inl y' =>
        exact ⟨.inl (.inr y'), Relation.ReflTransGen.single (by simp [glueStep, hc]),
          by simp [glueStep, vert]⟩
      | inr y' => exact ⟨.inr (.inr y), Relation.ReflTransGen.refl, by simp [glueStep, hc]⟩
  refine ⟨fun t h => ⟨?_, ?_⟩, ?_⟩
  · rintro rfl
    exact hwalk t
  · rintro ⟨s, hs, hh⟩
    obtain ⟨s₀, hs₀, hh₀⟩ := hwalk t
    exact exit_unique _ hs₀ hh₀ hs hh
  · have : IsEmpty {s // Relation.TransGen (fun s s' => glueStep (vert M) c s = .inl s') s s} :=
      ⟨fun s => not_transGen_self_of_rank _ _ hrank s.1 s.2⟩
    rw [Nat.card_of_isEmpty]
    simp [vert]

/-- The vertical cobordism is an identity on the right: gluing it above a 1-cobordism `c` gives
`c` back. -/
theorem isComposite_vert_right (c : OneCobordism M N) : IsComposite c (vert N) c := by
  have hrank : ∀ s s', glueStep c (vert N) s = .inl s' →
      Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) s' <
        Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 2) s := by
    rintro (t | x | y) s' h
    · cases hc : c.arc t with
      | inl x => exact absurd h (by simp [glueStep, hc])
      | inr x =>
        have h' : glueStep c (vert N) (.inl t) = .inl (.inr (.inl x)) := by simp [glueStep, hc]
        obtain rfl : Sum.inr (Sum.inl x) = s' := Sum.inl.inj (h'.symm.trans h)
        exact Nat.zero_lt_one
    · exact absurd h (by simp [glueStep, vert])
    · obtain rfl : Sum.inl (Sum.inr y) = s' := Sum.inl.inj h
      exact Nat.lt_succ_self 1
  have hwalk : ∀ t : Tail M N, ∃ s,
      Relation.ReflTransGen (fun s s' => glueStep c (vert N) s = .inl s')
        (t.elim (.inl ∘ .inl) (.inr ∘ .inr)) s ∧ glueStep c (vert N) s = .inr (c.arc t) := by
    rintro (x | y)
    · cases hc : c.arc (.inl x) with
      | inl x' => exact ⟨.inl (.inl x), Relation.ReflTransGen.refl, by simp [glueStep, hc]⟩
      | inr y' =>
        exact ⟨.inr (.inl y'), Relation.ReflTransGen.single (by simp [glueStep, hc]),
          by simp [glueStep, vert]⟩
    · cases hc : c.arc (.inr y) with
      | inl x' =>
        exact ⟨.inl (.inr y), Relation.ReflTransGen.single (by simp [glueStep, vert]),
          by simp [glueStep, hc]⟩
      | inr y' =>
        refine ⟨.inr (.inl y'), ?_, by simp [glueStep, vert]⟩
        exact Relation.ReflTransGen.head (b := .inl (.inr y)) (by simp [glueStep, vert])
          (Relation.ReflTransGen.single (by simp [glueStep, hc]))
  refine ⟨fun t h => ⟨?_, ?_⟩, ?_⟩
  · rintro rfl
    exact hwalk t
  · rintro ⟨s, hs, hh⟩
    obtain ⟨s₀, hs₀, hh₀⟩ := hwalk t
    exact exit_unique _ hs₀ hh₀ hs hh
  · have : IsEmpty {s // Relation.TransGen (fun s s' => glueStep c (vert N) s = .inl s') s s} :=
      ⟨fun s => not_transGen_self_of_rank _ _ hrank s.1 s.2⟩
    rw [Nat.card_of_isEmpty]
    simp [vert]

section Cap

variable {E : OrientedZeroManifold} [IsEmpty E.Pt] (b : OneCobordism E N)

/-- The arc of `b` that starts at the minus point `y` ends at the plus point `b.cap y`. -/
theorem arc_inr_eq_cap (y : {y : N.Pt // N.isPlus y = false}) :
    b.arc (.inr y) = .inr (b.cap y) := by
  cases hc : b.arc (.inr y) with
  | inl x => exact (IsEmpty.false x.1).elim
  | inr x => simp [cap, hc]

/-- For a cobordism `b` out of the empty 0-manifold, `b.capCup` is the composite of the flip of
`b`, from `N` to the empty 0-manifold, followed by `b`. -/
theorem isComposite_flip_capCup : IsComposite b.flip b b.capCup := by
  have hstep : ∀ s, ∃ h, glueStep b.flip b s = .inr h := by
    rintro (t | t)
    · cases hc : b.flip.arc t with
      | inl x => exact ⟨.inl x, by simp [glueStep, hc]⟩
      | inr x => exact (IsEmpty.false x.1).elim
    · cases hc : b.arc t with
      | inl x => exact (IsEmpty.false x.1).elim
      | inr x => exact ⟨.inr x, by simp [glueStep, hc]⟩
  have hnext : ∀ s s', ¬ glueStep b.flip b s = .inl s' := by
    intro s s' h
    obtain ⟨h', hh'⟩ := hstep s
    exact absurd (h.symm.trans hh') (by simp)
  have hwalk : ∀ t : Tail N N,
      glueStep b.flip b (t.elim (.inl ∘ .inl) (.inr ∘ .inr)) = .inr (b.capCup.arc t) := by
    rintro (x | y)
    · have hx : b.arc (.inr (b.cap.symm x)) = .inr x := by
        rw [arc_inr_eq_cap, Equiv.apply_symm_apply]
      have h : b.flip.arc (.inl x) = .inl (b.cap.symm x) := by
        simp [flip, ← hx]
      simp [glueStep, h, capCup]
    · simp [glueStep, arc_inr_eq_cap, capCup]
  refine ⟨fun t h => ⟨?_, ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨_, Relation.ReflTransGen.refl, hwalk t⟩
  · rintro ⟨s, hs, hh⟩
    rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨s₁, hs₁, -⟩
    · exact Sum.inr.inj ((hwalk t).symm.trans hh)
    · exact absurd hs₁ (hnext _ _)
  · have : IsEmpty {s // Relation.TransGen (fun s s' => glueStep b.flip b s = .inl s') s s} :=
      ⟨fun s => by
        rcases Relation.TransGen.head'_iff.1 s.2 with ⟨s₁, hs₁, -⟩
        exact hnext _ _ hs₁⟩
    rw [Nat.card_of_isEmpty]
    simp [flip, capCup]

/-- The permutation that closes `b.capCup` against the vertical cobordism sends the plus end of
an arc of `b` to its minus end. -/
theorem closing_capCup_vert_inl (x : {y : N.Pt // N.isPlus y = true}) :
    b.capCup.closing (vert N) (.inl x) = .inr (b.cap.symm x) :=
  rfl

/-- The permutation that closes `b.capCup` against the vertical cobordism sends the minus end of
an arc of `b` to its plus end. -/
theorem closing_capCup_vert_inr (y : {y : N.Pt // N.isPlus y = false}) :
    b.capCup.closing (vert N) (.inr y) = .inl (b.cap y) :=
  rfl

/-- Two boundary points of `N` lie on one cycle of the permutation that closes `b.capCup` against
the vertical cobordism exactly when they are ends of one arc of `b`; the arcs are named by their
minus ends. -/
theorem closing_capCup_vert_sameCycle_iff (s t : Tail N N) :
    (b.capCup.closing (vert N)).SameCycle s t ↔
      Sum.elim b.cap.symm id s = Sum.elim b.cap.symm id t := by
  have hstep : ∀ u : Tail N N, Sum.elim b.cap.symm id (b.capCup.closing (vert N) u) =
      Sum.elim b.cap.symm id u := by
    rintro (x | y)
    · rfl
    · exact b.cap.symm_apply_apply y
  have hpow : ∀ (n : ℕ) (u : Tail N N),
      Sum.elim b.cap.symm id ((b.capCup.closing (vert N) ^ n) u) = Sum.elim b.cap.symm id u := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ, Equiv.Perm.mul_apply, ih, hstep]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast, hpow]
    · have h := hpow n ((b.capCup.closing (vert N) ^ (-(n : ℤ))) s)
      rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero] at h
      exact h
  · intro h
    rcases s with x | y <;> rcases t with x' | y'
    · obtain rfl : x = x' := b.cap.symm.injective h
      exact Equiv.Perm.SameCycle.refl _ _
    · obtain rfl : b.cap.symm x = y' := h
      exact ⟨1, by rw [zpow_one]; rfl⟩
    · obtain rfl : y = b.cap.symm x' := h
      exact ⟨1, by rw [zpow_one, closing_capCup_vert_inr, Equiv.apply_symm_apply]⟩
    · obtain rfl : y = y' := h
      exact Equiv.Perm.SameCycle.refl _ _

end Cap

section Contraction

variable {E : OrientedZeroManifold} [IsEmpty E.Pt] (b : OneCobordism E N)

/-- The component of a cobordism `b` out of the empty 0-manifold through a point of its space:
an arc, named by its minus end, or a circle. -/
def spaceComp : b.space → {y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles
  | .inl ⟨.inl x, _⟩ => (IsEmpty.false x.1).elim
  | .inl ⟨.inr y, _⟩ => .inl y
  | .inr ⟨j, _⟩ => .inr j

/-- Two points of the surface `b × [0, 1]` over one component of `b` lie in one connected
component. -/
theorem mem_connectedComponent_of_spaceComp_eq {p q : b.contraction}
    (h : b.spaceComp p.1 = b.spaceComp q.1) : q ∈ connectedComponent p := by
  obtain ⟨(⟨x | y, s⟩ | ⟨j, θ⟩), u⟩ := p
  · exact (IsEmpty.false x.1).elim
  · obtain ⟨(⟨x' | y', s'⟩ | ⟨j', θ'⟩), u'⟩ := q
    · exact (IsEmpty.false x'.1).elim
    · obtain rfl : y = y' := Sum.inl.inj h
      have hy : Continuous fun s : unitInterval => (Sum.inl ⟨Sum.inr y, s⟩ : b.space) :=
        continuous_inl.comp continuous_sigmaMk
      have hg : Continuous fun w : unitInterval × unitInterval =>
          ((Sum.inl ⟨Sum.inr y, w.1⟩ : b.space), w.2) :=
        (hy.comp continuous_fst).prodMk continuous_snd
      exact (isPreconnected_range hg).subset_connectedComponent ⟨(s, u), rfl⟩ ⟨(s', u'), rfl⟩
    · exact absurd h (by simp [spaceComp])
  · obtain ⟨(⟨x' | y', s'⟩ | ⟨j', θ'⟩), u'⟩ := q
    · exact (IsEmpty.false x'.1).elim
    · exact absurd h (by simp [spaceComp])
    · obtain rfl : j = j' := Sum.inr.inj h
      have hj : Continuous fun θ : AddCircle (1 : ℝ) => (Sum.inr ⟨j, θ⟩ : b.space) :=
        continuous_inr.comp continuous_sigmaMk
      have hg : Continuous fun w : AddCircle (1 : ℝ) × unitInterval =>
          ((Sum.inr ⟨j, w.1⟩ : b.space), w.2) :=
        (hj.comp continuous_fst).prodMk continuous_snd
      exact (isPreconnected_range hg).subset_connectedComponent ⟨(θ, u), rfl⟩ ⟨(θ', u'), rfl⟩

/-- Two points of one connected component of the surface `b × [0, 1]` lie over one component of
`b`. -/
theorem spaceComp_eq_of_mem_connectedComponent {p q : b.contraction}
    (h : q ∈ connectedComponent p) : b.spaceComp q.1 = b.spaceComp p.1 := by
  let _ : TopologicalSpace ({y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles) := ⊥
  have : DiscreteTopology ({y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles) := ⟨rfl⟩
  have hc : Continuous b.spaceComp := by
    refine continuous_sum_dom.2 ⟨continuous_sigma fun t => ?_, continuous_sigma fun j => ?_⟩
    · rcases t with x | y
      · exact (IsEmpty.false x.1).elim
      · exact continuous_const
    · exact continuous_const
  have himage := (hc.comp continuous_fst).image_connectedComponent_eq_singleton p
  have hq : b.spaceComp q.1 ∈ (b.spaceComp ∘ Prod.fst) '' connectedComponent p := ⟨q, h, rfl⟩
  rw [himage] at hq
  exact hq

/-- The connected components of the surface `b × [0, 1]` are the components of `b`: its arcs,
named by their minus ends, and its circles. -/
noncomputable def contractionComponentsEquiv :
    ConnectedComponents b.contraction ≃ {y : N.Pt // N.isPlus y = false} ⊕ Fin b.circles :=
  Equiv.ofBijective
    (Quotient.lift (fun p : b.contraction => b.spaceComp p.1) fun p q (h : _ = _) =>
      (b.spaceComp_eq_of_mem_connectedComponent
        (h ▸ mem_connectedComponent : q ∈ connectedComponent p)).symm)
    ⟨fun a a' => by
      induction a using Quotient.inductionOn with | _ p => ?_
      induction a' using Quotient.inductionOn with | _ q => ?_
      intro h
      exact Quotient.sound (connectedComponent_eq (b.mem_connectedComponent_of_spaceComp_eq h)),
    fun k => by
      rcases k with y | j
      · exact ⟨Quotient.mk _ (.inl ⟨.inr y, 0⟩, 0), rfl⟩
      · exact ⟨Quotient.mk _ (.inr ⟨j, 0⟩, 0), rfl⟩⟩

/-- The component of `b` under a point of the surface `b × [0, 1]`. -/
theorem contractionComponentsEquiv_mk (p : b.contraction) :
    b.contractionComponentsEquiv (ConnectedComponents.mk p) = b.spaceComp p.1 :=
  rfl

end Contraction

end OneCobordism

namespace TwoCobordism

variable {M N : OrientedZeroManifold} {c c' : OneCobordism M N}

/-- In a 2-cobordism all of whose components have Euler characteristic `1`, every component has
genus `0` and carries exactly one boundary circle: the components are discs, one for each
boundary circle. -/
theorem comp_bijective_of_euler_eq_one (S : TwoCobordism c c') (h : ∀ k, S.euler k = 1) :
    (∀ k, S.genus k = 0) ∧ Function.Bijective S.comp := by
  have hk : ∀ k, S.genus k = 0 ∧ Nat.card {b // S.comp b = k} = 1 := by
    intro k
    have := h k
    unfold euler at this
    omega
  refine ⟨fun k => (hk k).1, fun b₁ b₂ hb => ?_, fun k => ?_⟩
  · obtain ⟨-, hcard⟩ := hk (S.comp b₂)
    have : Subsingleton {b // S.comp b = S.comp b₂} :=
      (Nat.card_eq_one_iff_unique.1 hcard).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨b₁, hb⟩ : {b // S.comp b = S.comp b₂})
      ⟨b₂, rfl⟩)
  · obtain ⟨-, hcard⟩ := hk k
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_eq_one_iff_unique.1 hcard).2
    exact ⟨b, hb⟩

end TwoCobordism
