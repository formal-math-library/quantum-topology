import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureTracks
import Canon.Lemmas.FlatTangle.Comp
import Canon.Lemmas.FlatTangle.EndsJoined
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Interlaced
import Canon.Lemmas.Links3.Proofs.Tangle.WebChains
import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat.Widening.Agreement

/-!
# The planar matching of a flat tangle

A flat tangle joins its marked points in pairs. Its arcs do not meet, so the pairs do not separate
each other along the boundary of the strip, and every flat tangle has a planar matching in the sense
of the proofs. Every planar matching of even numbers of points arises in this way. Under this map
the official reflection of flat tangles in the middle line of the strip is the reflection of planar
matchings.

## Main results

* `flatMatching`: the planar matching of a flat tangle, with `draws_flatMatching`.
* `flatMatching_surjective`: every planar matching of even numbers of points is one of these.
* `flatMatching_flipTangle`: the two reflections agree, for all flat tangles.
-/

open Set Canon Function

namespace Published2.Links.TemperleyLieb

variable {n m : ℕ}

/-- The place in the plane of a boundary point of the strip: the bottom points have height `0`, the
top points height `1`, and both lie over the integers `1, 2, …`, from left to right. -/
def stripPoint : Fin n ⊕ Fin m → ℝ × ℝ :=
  Sum.elim (fun i => ((i : ℕ) + 1, 0)) fun j => ((j : ℕ) + 1, 1)

theorem stripPoint_snd (x : Fin n ⊕ Fin m) : (stripPoint x).2 = 0 ∨ (stripPoint x).2 = 1 := by
  cases x
  exacts [.inl rfl, .inr rfl]

theorem stripPoint_injective : Injective (stripPoint : Fin n ⊕ Fin m → ℝ × ℝ) := by
  rintro (i | i) (j | j) h <;> simp [stripPoint, Prod.ext_iff] at h <;> simp [Fin.ext_iff, h]

/-- The places of `2 n` bottom and `2 m` top points are the official marked points. -/
theorem range_stripPoint : range (stripPoint : Fin (2 * n) ⊕ Fin (2 * m) → ℝ × ℝ) =
    FlatTangle.markedPoints m n := by
  ext x
  constructor
  · rintro ⟨i | j, rfl⟩
    exacts [⟨i, .inl ⟨i.isLt, rfl⟩⟩, ⟨j, .inr ⟨j.isLt, rfl⟩⟩]
  · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    exacts [⟨.inl ⟨k, hk⟩, rfl⟩, ⟨.inr ⟨k, hk⟩, rfl⟩]

/-- The map of the strip to the half plane takes the boundary points to real numbers, in the order
of the boundary. -/
theorem exists_stripMap_stripPoint : ∃ r : Fin n ⊕ Fin m → ℝ,
    (∀ x, stripMap (stripPoint x) = r x) ∧
      ∀ x y, PlanarMatching.boundaryPosition x < PlanarMatching.boundaryPosition y → r x < r y := by
  refine ⟨fun x => (stripMap (stripPoint x)).re, fun x => Complex.ext rfl ?_, fun x y h => ?_⟩
  · rw [stripMap_im, Complex.ofReal_im]
    cases x <;> simp [stripPoint]
  · simp only [stripMap_re]
    have hpi := Real.pi_pos
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [PlanarMatching.boundaryPosition_inl, PlanarMatching.boundaryPosition_inr] at h <;>
      simp [stripPoint]
    · exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ h) hpi
    · exact (neg_lt_zero.2 (Real.exp_pos _)).trans (Real.exp_pos _)
    · omega
    · exact mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : (j : ℕ) + 1 < i + 1)) hpi

/-- The set `T` joins the boundary points of the strip as the planar matching `D` does: two boundary
points lie in one connected component of `T` exactly if they are equal or the ends of an arc of
`D`. -/
def Draws (D : PlanarMatching n m) (T : Set (ℝ × ℝ)) : Prop :=
  ∀ x y, stripPoint y ∈ connectedComponentIn T (stripPoint x) ↔ y = x ∨ y = D.partner x

/-- A set joins the boundary points as at most one planar matching does. -/
theorem Draws.unique {D E : PlanarMatching n m} {T : Set (ℝ × ℝ)} (hD : Draws D T)
    (hE : Draws E T) : D = E :=
  PlanarMatching.ext (funext fun x =>
    (((hE x _).1 ((hD x _).2 (.inr rfl))).resolve_left (D.partner_ne x)))

/-- The ends of an arc of a flat tangle, in any order, are joined by a path along the arc. -/
theorem exists_path_arc (p : FlatTangleEmbedding m n) {P Q : ℝ × ℝ} {i : Fin p.nA}
    (h : (p.arc i 0 = P ∧ p.arc i 1 = Q) ∨ (p.arc i 0 = Q ∧ p.arc i 1 = P)) :
    ∃ γ : unitInterval → ℝ × ℝ, Continuous γ ∧ γ 0 = P ∧ γ 1 = Q ∧
      ∀ t, ∃ s ∈ Icc (0 : ℝ) 1, γ t = p.arc i s := by
  have hc := (p.smooth_arc i).continuous
  rcases h with h | h
  · exact ⟨fun t => p.arc i t, hc.comp continuous_subtype_val, by simpa using h.1,
      by simpa using h.2, fun t => ⟨t, t.2, rfl⟩⟩
  · exact ⟨fun t => p.arc i (1 - t), hc.comp (continuous_const.sub continuous_subtype_val),
      by simpa using h.2, by simpa using h.1, fun t => ⟨1 - t, ⟨by linarith [t.2.2], by
        linarith [t.2.1]⟩, rfl⟩⟩

/-- Every parametrised flat tangle joins its marked points as some planar matching does. -/
theorem exists_draws_image (p : FlatTangleEmbedding m n) :
    ∃ D : PlanarMatching (2 * n) (2 * m), Draws D p.image := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let Joined : Fin (2 * n) ⊕ Fin (2 * m) → Fin (2 * n) ⊕ Fin (2 * m) → Fin p.nA → Prop :=
    fun x y i => (p.arc i 0 = stripPoint x ∧ p.arc i 1 = stripPoint y) ∨
      (p.arc i 0 = stripPoint y ∧ p.arc i 1 = stripPoint x)
  have hsymm : ∀ {x y i}, Joined x y i → Joined y x i := fun h => h.symm
  have hne : ∀ {x y i}, Joined x y i → y ≠ x := by
    rintro x _ i (⟨h, h'⟩ | ⟨h, h'⟩) rfl <;>
      exact zero_ne_one (p.arc_inj i i 0 h01 1 h11 (h.trans h'.symm)).2
  have hex : ∀ x, ∃ y i, Joined x y i := by
    intro x
    have hx : stripPoint x ∈ FlatTangle.markedPoints m n := range_stripPoint ▸ mem_range_self x
    obtain ⟨i, hi | hi⟩ := (p.ends _).1 hx
    · obtain ⟨y, hy⟩ := range_stripPoint (n := n) (m := m) ▸ (p.ends _).2 ⟨i, .inr rfl⟩
      exact ⟨y, i, .inl ⟨hi, hy.symm⟩⟩
    · obtain ⟨y, hy⟩ := range_stripPoint (n := n) (m := m) ▸ (p.ends _).2 ⟨i, .inl rfl⟩
      exact ⟨y, i, .inr ⟨hy.symm, hi⟩⟩
  have hend : ∀ {x y i}, Joined x y i → ∃ e ∈ Icc (0 : ℝ) 1, p.arc i e = stripPoint x ∧
      p.arc i (1 - e) = stripPoint y := by
    rintro x y i (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨0, h01, h, by rwa [sub_zero]⟩
    · exact ⟨1, h11, h', by rwa [sub_self]⟩
  have huniq : ∀ {x y y' i i'}, Joined x y i → Joined x y' i' → i = i' ∧ y = y' := by
    intro x y y' i i' h h'
    obtain ⟨e, he, hx, hy⟩ := hend h
    obtain ⟨e', he', hx', hy'⟩ := hend h'
    obtain ⟨rfl, rfl⟩ := p.arc_inj i i' e he e' he' (hx.trans hx'.symm)
    exact ⟨rfl, stripPoint_injective (hy.symm.trans hy')⟩
  choose f a hf using hex
  have hff : ∀ x, f (f x) = x := fun x => (huniq (hf (f x)) (hsymm (hf x))).2
  have hjoin : ∀ {x y i}, Joined x y i → y = f x := fun h => (huniq h (hf _)).2
  have hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (p.arc i s).2 ∈ Icc (0 : ℝ) 1 := fun i s hs =>
    p.arc_snd_mem_Icc i hs
  refine ⟨⟨f, hff, fun x => hne (hf x), fun x y ⟨h₁, h₂, h₃⟩ => ?_⟩, fun x y => ?_⟩
  · -- interlaced arcs would meet
    obtain ⟨r, hr, hlt⟩ := exists_stripMap_stripPoint (n := 2 * n) (m := 2 * m)
    obtain ⟨γ, hγ, hγ0, hγ1, hγa⟩ := exists_path_arc p (hf x)
    obtain ⟨δ, hδ, hδ0, hδ1, hδa⟩ := exists_path_arc p (hf y)
    have hγm : ∀ t, (γ t).2 ∈ Icc (0 : ℝ) 1 := fun t => by
      obtain ⟨s, hs, h⟩ := hγa t
      exact h ▸ hmem _ s hs
    have hδm : ∀ t, (δ t).2 ∈ Icc (0 : ℝ) 1 := fun t => by
      obtain ⟨s, hs, h⟩ := hδa t
      exact h ▸ hmem _ s hs
    obtain ⟨s, t, hst⟩ := exists_eq_of_interlaced_halfPlane (continuous_stripMap.comp hγ)
      (continuous_stripMap.comp hδ) (fun t => stripMap_im_nonneg (hγm t))
      (fun t => stripMap_im_nonneg (hδm t)) (by rw [comp_apply, hγ0, hr])
      (by rw [comp_apply, hγ1, hr]) (by rw [comp_apply, hδ0, hr]) (by rw [comp_apply, hδ1, hr])
      (hlt _ _ h₁) (hlt _ _ h₂) (hlt _ _ h₃)
    have hst := stripMap_injOn (hγm s) (hδm t) hst
    obtain ⟨u, hu, hγu⟩ := hγa s
    obtain ⟨v, hv, hδv⟩ := hδa t
    have ha := (p.arc_inj _ _ u hu v hv (hγu.symm.trans (hst.trans hδv))).1
    have hx := hf x
    rw [ha] at hx
    have hxy : y = x ∨ y = f x := by
      rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hf y with ⟨k, k'⟩ | ⟨k, k'⟩
      · exact .inl (stripPoint_injective (k.symm.trans h))
      · exact .inr (stripPoint_injective (k'.symm.trans h'))
      · exact .inr (stripPoint_injective (k.symm.trans h))
      · exact .inl (stripPoint_injective (k'.symm.trans h'))
    rcases hxy with rfl | rfl
    exacts [lt_irrefl _ h₁, lt_irrefl _ h₂]
  · by_cases hxy : y = x
    · subst hxy
      obtain ⟨e, he, hy, -⟩ := hend (hf y)
      exact iff_of_true (mem_connectedComponentIn (.inl (mem_iUnion.2 ⟨_, e, he, hy⟩))) (.inl rfl)
    · rw [p.mem_connectedComponentIn_image_iff (stripPoint_injective.ne (Ne.symm hxy))
        (stripPoint_snd x) (stripPoint_snd y)]
      refine ⟨fun ⟨i, hi⟩ => .inr (hjoin hi), fun h => ?_⟩
      obtain rfl := h.resolve_left hxy
      exact ⟨_, hf x⟩

/-- The reflection of the plane in the middle line of the strip. -/
def middleReflection : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun x := (x.1, 1 - x.2)
  invFun x := (x.1, 1 - x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem middleReflection_stripPoint (x : Fin n ⊕ Fin m) :
    middleReflection (stripPoint x) = stripPoint x.swap := by
  cases x <;> simp [middleReflection, stripPoint]

/-- A set joins the boundary points as the planar matching `D` does exactly if its official
reflection joins them as the reflection of `D` does. -/
theorem draws_reflect_flip_iff {D : PlanarMatching n m} {T : Set (ℝ × ℝ)} :
    Draws D.reflect (FlatTangle.flip T) ↔ Draws D T := by
  have key : ∀ P Q, middleReflection Q ∈
      connectedComponentIn (middleReflection '' T) (middleReflection P) ↔
        Q ∈ connectedComponentIn T P := by
    intro P Q
    by_cases hP : P ∈ T
    · rw [← middleReflection.image_connectedComponentIn hP,
        middleReflection.injective.mem_set_image]
    · rw [connectedComponentIn_eq_empty hP, connectedComponentIn_eq_empty
        (middleReflection.injective.mem_set_image.not.2 hP)]
      simp
  have hsw : ∀ x y : Fin n ⊕ Fin m, stripPoint y.swap ∈
      connectedComponentIn (FlatTangle.flip T) (stripPoint x.swap) ↔
        stripPoint y ∈ connectedComponentIn T (stripPoint x) := fun x y => by
    rw [show FlatTangle.flip T = middleReflection '' T from rfl, ← middleReflection_stripPoint,
      ← middleReflection_stripPoint, key]
  have hinj : Injective (Sum.swap : Fin n ⊕ Fin m → Fin m ⊕ Fin n) := Sum.swap_leftInverse.injective
  constructor
  · intro h x y
    rw [← hsw, h x.swap y.swap]
    simp [PlanarMatching.reflect, hinj.eq_iff]
  · intro h x y
    have := h x.swap y.swap
    rw [← hsw, Sum.swap_swap, Sum.swap_swap] at this
    rw [this]
    simp only [PlanarMatching.reflect]
    rw [← hinj.eq_iff (a := y.swap), ← hinj.eq_iff (a := y.swap)]
    simp

/-- The planar matching of a flat tangle with `2 n` bottom and `2 m` top points: it joins the marked
points that lie on one arc of the tangle. -/
noncomputable def flatMatching (T : FlatTangle m n) : PlanarMatching (2 * n) (2 * m) :=
  Classical.choose (p := fun D : PlanarMatching (2 * n) (2 * m) => Draws D T.carrier) (by
    obtain ⟨p, hp⟩ := T.isFlatTangle
    exact hp ▸ exists_draws_image p)

/-- A flat tangle joins its marked points as its planar matching does. -/
theorem draws_flatMatching (T : FlatTangle m n) : Draws (flatMatching T) T.carrier :=
  Classical.choose_spec (p := fun D : PlanarMatching (2 * n) (2 * m) => Draws D T.carrier) _

/-- Every planar matching of even numbers of points is that of a flat tangle. -/
theorem flatMatching_surjective :
    Surjective (flatMatching : FlatTangle m n → PlanarMatching (2 * n) (2 * m)) := fun D => by
  have hx : ∀ k, StrictMono fun i : Fin k => ((i : ℕ) : ℝ) + 1 := fun k i j h => by simpa using h
  have hw : ∀ {k N : ℕ}, k ≤ N → ∀ i : Fin k, |((i : ℕ) : ℝ) + 1 - 0| < N + 1 := fun h i => by
    rw [sub_zero, abs_of_pos (by positivity)]
    exact_mod_cast Nat.succ_lt_succ (i.isLt.trans_le h)
  have hp : ∀ k, range (fun i : Fin (2 * k) => ((i : ℕ) : ℝ) + 1) =
      Published3.Links.FlatTangleWeb.places k := fun k => by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi.symm⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, h⟩, hi.symm⟩⟩
  obtain ⟨γ, h⟩ := Canon.Skein.exists_isArcSystem (hx (2 * n)) (hx (2 * m)) zero_lt_one
    (by positivity) (hw (Nat.le_add_right (2 * n) (2 * m))) (hw (Nat.le_add_left _ _)) D
  have hT := GilmerMasbaum.hasWeb_arcs h zero_le_one fun v hv e => by
    rw [abs_of_nonneg hv.1] at e
    linarith [hv.2]
  rw [hp, hp] at hT
  refine ⟨⟨_, Published3.Links.FlatTangleWeb.isFlatTangle hT⟩,
    PlanarMatching.ext (funext fun z => ?_)⟩
  have h0 : ∀ z, γ z 0 = stripPoint z := fun z => by
    rw [h.apply_zero]
    cases z <;> rfl
  have h1 : γ z 1 = stripPoint (D.partner z) := by
    rw [← h0, h.apply_partner, sub_zero]
  refine (((draws_flatMatching _ z (D.partner z)).1 ?_).resolve_left (D.partner_ne z)).symm
  rw [← h0, ← h1]
  have hc : IsPreconnected (γ z '' Icc 0 1) :=
    isPreconnected_Icc.image _ (h.contDiff z).continuous.continuousOn
  exact hc.subset_connectedComponentIn (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (subset_iUnion (fun z => γ z '' Icc 0 1) z)
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))

/-- The official reflection of a flat tangle in the middle line of the strip. -/
def flipTangle (T : FlatTangle m n) : FlatTangle n m :=
  ⟨FlatTangle.flip T.carrier,
    (FlatTangle.isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).1⟩

/-- The official reflection of flat tangles is the reflection of planar matchings: for every flat
tangle, the planar matching of the reflected tangle is the reflected planar matching. -/
theorem flatMatching_flipTangle (T : FlatTangle m n) :
    flatMatching (flipTangle T) = (flatMatching T).reflect :=
  (draws_flatMatching (flipTangle T)).unique (draws_reflect_flip_iff.2 (draws_flatMatching T))

end Published2.Links.TemperleyLieb
