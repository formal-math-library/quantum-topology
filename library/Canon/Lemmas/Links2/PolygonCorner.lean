/-
The corners of polygons in a surface.
-/
import Canon.Lemmas.Links2.PolygonSide
import Canon.Lemmas.Surface.PuncturedFiniteType
import Canon.Lemmas.Topology.CompactQuotient

/-!
# The corners of polygons in a surface

Let a space be made of finitely many polygons whose sides are glued in pairs.  If points have the
same image only where this gluing forces it, every point of the space has arbitrarily small
neighbourhoods that stay connected when the point is removed.  Conversely, in a space with this
property, as every surface has it, corners cannot have the same image for another reason: two
spheres that touch in a point are no surface.

## Main results

* `Published2.PolygonPresentation.exists_isPreconnected_diff`: the neighbourhoods of a point in a
  space that is defined by the gluing of the sides.
* `Published2.PolygonPresentation.eqvGen_of_map_eq`: in a space with such neighbourhoods the gluing
  of the sides determines which corners have the same image.
-/

open Set Topology unitInterval

namespace Published2.PolygonPresentation

section General

variable {Z X : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace X]
  [T2Space X]

/-- Let a compact Hausdorff space be mapped onto a Hausdorff space in which every point has
arbitrarily small neighbourhoods that stay preconnected without the point.  If the map is injective
outside a finite set without isolated points, it is injective. -/
theorem injective_of_isPreconnected_diff {q : Z → X} (hq : Continuous q)
    (hsurj : Function.Surjective q) {C : Set Z} (hC : C.Finite) (hiso : ∀ z ∈ C, (𝓝[≠] z).NeBot)
    (hinj : ∀ z z', q z = q z' → z = z' ∨ z ∈ C ∧ z' ∈ C)
    (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsPreconnected (W \ {x})) :
    Function.Injective q := by
  intro z₁ z₂ h
  by_contra hne
  obtain ⟨hz₁, hz₂⟩ := (hinj z₁ z₂ h).resolve_left hne
  obtain ⟨U, hU, hUd⟩ := hC.t2_separation
  let O₁ : Set Z := U z₁ \ C
  let O₂ : Set Z := (⋃ z ∈ C \ {z₁}, U z) \ C
  have ho₂ : IsOpen (⋃ z ∈ C \ {z₁}, U z) := isOpen_biUnion fun z _ => (hU z).2
  have hd : Disjoint O₁ O₂ := by
    refine (disjoint_iUnion₂_right.2 fun z hz => ?_).mono sdiff_subset sdiff_subset
    exact hUd hz₁ hz.1 (Ne.symm hz.2)
  have himg {O : Set Z} (hO : IsOpen O) : IsOpen (q '' (O \ C)) := by
    have h1 : (q '' (O \ C))ᶜ = q '' (O \ C)ᶜ := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, rfl⟩ := hsurj x
        exact ⟨z, fun hz => hx ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
        rcases hinj z' z hzz with rfl | h2
        · exact hz hz'
        · exact hz'.2 h2.1
    rw [← isClosed_compl_iff, h1]
    exact hq.isClosedMap _ (hO.sdiff hC.isClosed).isClosed_compl
  have hfib {z : Z} (hz : q z = q z₁) : z ∈ C := (hinj z z₁ hz).elim (fun h => h ▸ hz₁) And.left
  have hCsub : C ⊆ U z₁ ∪ ⋃ z ∈ C \ {z₁}, U z := by
    intro z hz
    rcases eq_or_ne z z₁ with rfl | h
    · exact .inl (hU z).1
    · exact .inr (mem_iUnion₂.2 ⟨z, ⟨hz, h⟩, (hU z).1⟩)
  -- a small neighbourhood of the point meets no other image of the finite set
  obtain ⟨W, hWU, hW, hpre⟩ := hX (q z₁)
    (q '' (U z₁ ∪ ⋃ z ∈ C \ {z₁}, U z)ᶜ ∪ (q '' C) \ {q z₁})ᶜ <| by
      refine IsOpen.mem_nhds (isOpen_compl_iff.2 (IsClosed.union
        (hq.isClosedMap _ ((hU z₁).2.union ho₂).isClosed_compl)
        ((hC.image q).subset sdiff_subset).isClosed)) ?_
      rintro (⟨z, hz, h⟩ | h)
      · exact hz (hCsub (hfib h))
      · exact h.2 rfl
  have hcov : W \ {q z₁} ⊆ q '' O₁ ∪ q '' O₂ := by
    rintro x ⟨hx, hx1⟩
    obtain ⟨z, rfl⟩ := hsurj x
    have hzC : z ∉ C := fun h => hWU hx (.inr ⟨⟨z, h, rfl⟩, hx1⟩)
    by_cases hz : z ∈ U z₁ ∪ ⋃ z ∈ C \ {z₁}, U z
    · exact hz.imp (fun h => ⟨z, ⟨h, hzC⟩, rfl⟩) fun h => ⟨z, ⟨h, hzC⟩, rfl⟩
    · exact absurd (.inl ⟨z, hz, rfl⟩) (hWU hx)
  have hmeet {z : Z} (hz : z ∈ C) (hzq : q z = q z₁) {O : Set Z} (hO : O ∈ 𝓝 z) :
      ((W \ {q z₁}) ∩ q '' (O \ C)).Nonempty := by
    have := hiso z hz
    obtain ⟨z', ⟨⟨hz'W, hz'O⟩, hz'C⟩, hz'⟩ := Filter.nonempty_of_mem (f := 𝓝[≠] z)
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Filter.inter_mem
        (hq.continuousAt.preimage_mem_nhds (hzq ▸ hW)) hO)
        ((hC.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (fun h => h.2 rfl : z ∉ C \ {z})))) self_mem_nhdsWithin)
    have hz'C' : z' ∉ C := fun h => hz'C ⟨h, hz'⟩
    exact ⟨q z', ⟨hz'W, fun h => hz'C' (hfib h)⟩, z', ⟨hz'O, hz'C'⟩, rfl⟩
  obtain ⟨_, -, ⟨z, hz, rfl⟩, ⟨z', hz', h'⟩⟩ := hpre _ _ (himg (hU z₁).2) (himg ho₂) hcov
    (hmeet hz₁ rfl ((hU z₁).2.mem_nhds (hU z₁).1))
    (hmeet hz₂ h.symm (ho₂.mem_nhds (mem_iUnion₂.2 ⟨z₂, ⟨hz₂, Ne.symm hne⟩, (hU z₂).1⟩)))
  rcases hinj z' z h' with rfl | h2
  · exact disjoint_left.1 hd hz hz'
  · exact hz.2 h2.2

end General

/-- A point of the closed disc has arbitrarily small neighbourhoods that stay preconnected without
the point. -/
theorem exists_isPreconnected_diff_disc (a : Metric.closedBall (0 : ℂ) 1)
    {V : Set (Metric.closedBall (0 : ℂ) 1)} (hV : V ∈ 𝓝 a) :
    ∃ N ⊆ V, N ∈ 𝓝 a ∧ IsPreconnected (N \ {a}) := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨Metric.ball a r, hrV, Metric.ball_mem_nhds a hr, ?_⟩
  have hind : IsInducing (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) := .subtypeVal
  have himg : Subtype.val '' (Metric.ball a r \ {a}) =
      (Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (a : ℂ) r) \ {(a : ℂ)} := by
    ext z
    exact ⟨fun ⟨w, ⟨hw, hwa⟩, h⟩ => h ▸ ⟨⟨w.2, hw⟩, fun h => hwa (Subtype.ext h)⟩,
      fun ⟨⟨hz, hz'⟩, hza⟩ => ⟨⟨z, hz⟩, ⟨hz', fun h => hza (congrArg Subtype.val h)⟩, rfl⟩⟩
  rw [← hind.isPreconnected_image, himg]
  -- two points of the disc that do not lie on a line with the given one
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ Metric.closedBall (0 : ℂ) 1, ∃ q ∈ Metric.closedBall (0 : ℂ) 1,
      ∀ s t : ℝ, s • (p - a) + t • (q - a) = 0 → s = 0 ∧ t = 0 := by
    by_cases ha : (a : ℂ) = 0
    · refine ⟨1, by simp, Complex.I, by simp, fun s t h => ?_⟩
      rw [ha] at h
      exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
    · refine ⟨0, by simp, Complex.I * a, by simpa using mem_closedBall_zero_iff.1 a.2,
        fun s t h => ?_⟩
      have h1 : (a : ℂ) * (-(s + t) + t * Complex.I) = 0 := by
        rw [Complex.real_smul, Complex.real_smul] at h
        linear_combination h
      have h2 := (mul_eq_zero.1 h1).resolve_left ha
      have h3 : t = 0 := by simpa using congrArg Complex.im h2
      have h4 := congrArg Complex.re h2
      simp [h3] at h4
      exact ⟨h4, h3⟩
  set ρ := min 1 (r / 4)
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hmem {p : ℂ} (hp : p ∈ Metric.closedBall (0 : ℂ) 1) :
      (a : ℂ) + ρ • (p - a) ∈ Metric.closedBall (0 : ℂ) 1 ∩ Metric.ball (a : ℂ) r := by
    refine ⟨(convex_closedBall (0 : ℂ) 1).add_smul_sub_mem a.2 hp ⟨hρ.le, min_le_left _ _⟩, ?_⟩
    rw [mem_closedBall_zero_iff] at hp
    have ha := mem_closedBall_zero_iff.1 a.2
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have h1 := norm_sub_le p a
    have h2 : ρ ≤ r / 4 := min_le_right _ _
    nlinarith [norm_nonneg (p - a)]
  refine (Surface.isPathConnected_convex_diff_singleton ((convex_closedBall (0 : ℂ) 1).inter
    (convex_ball _ r)) (hmem hp) (hmem hq) ?_).isConnected.isPreconnected
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul] at h
  have h := hpq _ _ h
  exact ⟨(mul_eq_zero.1 h.1).resolve_right hρ.ne', (mul_eq_zero.1 h.2).resolve_right hρ.ne'⟩

variable {F : Type} {n : F → ℕ}

/-- The points of a side depend continuously on the parameter. -/
theorem continuous_sidePoint (s : Σ f, Fin (n f)) :
    Continuous (sidePoint s : I → Σ _ : F, Metric.closedBall (0 : ℂ) 1) :=
  continuous_sigmaMk.comp (((continuous_subtype_val.comp Circle.exp.continuous).comp
    (by fun_prop)).subtype_mk _)

variable {pair : (Σ f, Fin (n f)) → Σ f, Fin (n f)} {b : (Σ f, Fin (n f)) → Bool}

/-- A relation between the points of finitely many polygons is closed if it holds for corresponding
points of glued sides and, apart from equal points, only for these and for corners. -/
theorem isClosed_glued [Finite F] {R : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) →
      (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → Prop} (hrefl : ∀ x, R x x)
    (h1 : ∀ s t, R (sidePoint s t) (sidePoint (pair s) (cond (b s) t (σ t))))
    (h2 : ∀ x y, R x y → x = y ∨
      (∃ s t, x = sidePoint s t ∧ y = sidePoint (pair s) (cond (b s) t (σ t))) ∨
      ∃ s s' : Σ f, Fin (n f), x = sidePoint s 0 ∧ y = sidePoint s' 0) :
    IsClosed {p : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) × _ | R p.1 p.2} := by
  have h : {p : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) × _ | R p.1 p.2} = diagonal _ ∪
      (⋃ s, range fun t => (sidePoint s t, sidePoint (pair s) (cond (b s) t (σ t)))) ∪
      {p ∈ range (fun s : Σ f, Fin (n f) => sidePoint s 0) ×ˢ
        range fun s : Σ f, Fin (n f) => sidePoint s 0 | R p.1 p.2} := by
    ext ⟨x, y⟩
    constructor
    · intro h
      rcases h2 x y h with rfl | ⟨s, t, rfl, rfl⟩ | ⟨s, s', rfl, rfl⟩
      · exact .inl (.inl rfl)
      · exact .inl (.inr (mem_iUnion.2 ⟨s, t, rfl⟩))
      · exact .inr ⟨⟨⟨s, rfl⟩, s', rfl⟩, h⟩
    · rintro ((h | h) | h)
      · exact (show x = y from h) ▸ hrefl x
      · obtain ⟨s, t, h⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact h1 s t
      · exact h.2
  rw [h]
  refine (isClosed_diagonal.union (isClosed_iUnion_of_finite fun s => ?_)).union
    (Set.Finite.isClosed (((finite_range _).prod (finite_range _)).subset (sep_subset _ _)))
  refine (isCompact_range ((continuous_sidePoint s).prodMk
    ((continuous_sidePoint (pair s)).comp ?_))).isClosed
  cases b s
  · exact continuous_symm
  · exact continuous_id

/-- A point that is equal to a corner, or corresponds to it on a glued side, is a corner. -/
theorem exists_eq_corner_of_glued {x : Σ _ : F, Metric.closedBall (0 : ℂ) 1} {s' : Σ f, Fin (n f)}
    (h : x = sidePoint s' 0 ∨
      (∃ s t, x = sidePoint s t ∧ sidePoint s' 0 = sidePoint (pair s) (cond (b s) t (σ t))) ∨
      ∃ s q : Σ f, Fin (n f), x = sidePoint s 0 ∧ sidePoint s' 0 = sidePoint q 0) :
    ∃ s : Σ f, Fin (n f), x = sidePoint s 0 := by
  rcases h with h | ⟨s, t, rfl, h⟩ | ⟨s, -, h, -⟩
  · exact ⟨s', h⟩
  · exact exists_eq_corner s ((cond_symm_eq_iff (b s) t).1 (eq_zero_or_one_of_eq_corner h.symm))
  · exact ⟨s, h⟩

variable {X : Type*} [TopologicalSpace X] {f : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → X}

/-- **Corners in a surface.** Let a space be a quotient of finitely many polygons with sides glued
in pairs, in which apart from corresponding points of glued sides only corners can have the same
image.  If every point of the space has arbitrarily small neighbourhoods that stay preconnected
without the point, two points have the same image only if the gluing of the sides forces it. -/
theorem eqvGen_of_map_eq [Finite F] (hf : IsQuotientMap f) (hpair : ∀ s, pair (pair s) = s)
    (hb : ∀ s, b (pair s) = b s)
    (h1 : ∀ s t, f (sidePoint (pair s) (cond (b s) t (σ t))) = f (sidePoint s t))
    (h2 : ∀ x y, f x = f y → x = y ∨
      (∃ s t, x = sidePoint s t ∧ y = sidePoint (pair s) (cond (b s) t (σ t))) ∨
      ∃ s s' : Σ f, Fin (n f), x = sidePoint s 0 ∧ y = sidePoint s' 0)
    (hX : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsPreconnected (W \ {x}))
    {x y : Σ _ : F, Metric.closedBall (0 : ℂ) 1} (h : f x = f y) :
    Relation.EqvGen (fun x y => ∃ s t, x = sidePoint s t ∧
      y = sidePoint (pair s) (cond (b s) t (σ t))) x y := by
  set r : (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → (Σ _ : F, Metric.closedBall (0 : ℂ) 1) → Prop :=
    fun x y => ∃ s t, x = sidePoint s t ∧ y = sidePoint (pair s) (cond (b s) t (σ t))
  have hr (x y) (h : Quot.mk r x = Quot.mk r y) := (equivalence_glued hpair hb).eqvGen_iff.1
    ((Quot.eqvGen_exact h).mono fun x y h => Or.inr (Or.inl h))
  have hZ : T2Space (Quot r) := isQuotientMap_quot_mk.t2Space_of_isClosed_ker
    (isClosed_glued (R := fun x y => Quot.mk r x = Quot.mk r y) (fun _ => rfl)
      (fun s t => Quot.sound ⟨s, t, rfl, rfl⟩) hr)
  have hX' : T2Space X := hf.t2Space_of_isClosed_ker
    (isClosed_glued (R := fun x y => f x = f y) (fun _ => rfl) (fun s t => (h1 s t).symm) h2)
  let q : Quot r → X := Quot.lift f (by
    rintro _ _ ⟨s, t, rfl, rfl⟩
    exact (h1 s t).symm)
  refine Quot.eqvGen_exact (injective_of_isPreconnected_diff (q := q)
    (continuous_quot_lift _ hf.continuous) (fun x => (hf.surjective x).imp' (Quot.mk r) fun _ => id)
    (finite_range fun s : Σ f, Fin (n f) => Quot.mk r (sidePoint s 0)) ?_ ?_ hX h)
  · rintro _ ⟨s, rfl⟩
    have ht : Filter.Tendsto (fun t => Quot.mk r (sidePoint s t)) (𝓝[≠] 0)
        (𝓝[≠] Quot.mk r (sidePoint s 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_quot_mk.comp
        (continuous_sidePoint s)).tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds zero_ne_one)]
        with t h0 h1 h
      obtain ⟨s', hs'⟩ := exists_eq_corner_of_glued (hr _ _ h)
      exact (eq_zero_or_one_of_eq_corner hs').elim h0 h1
    exact ht.neBot
  · rintro ⟨x⟩ ⟨y⟩ h
    rcases h2 x y h with rfl | h | ⟨s, s', rfl, rfl⟩
    · exact .inl rfl
    · exact .inl (Quot.sound h)
    · exact .inr ⟨⟨s, rfl⟩, s', rfl⟩

omit [TopologicalSpace X] in
/-- Near two corresponding points of glued sides there are others. -/
theorem nonempty_image_inter_image (h1 : ∀ s t, f (sidePoint (pair s) (cond (b s) t (σ t))) =
      f (sidePoint s t)) (s : Σ f, Fin (n f)) (t : I)
    {N N' : Set (Σ _ : F, Metric.closedBall (0 : ℂ) 1)} (hN : N ∈ 𝓝 (sidePoint s t))
    (hN' : N' ∈ 𝓝 (sidePoint (pair s) (cond (b s) t (σ t)))) :
    (f '' (N \ {sidePoint s t}) ∩
      f '' (N' \ {sidePoint (pair s) (cond (b s) t (σ t))})).Nonempty := by
  have hc : Continuous fun t => cond (b s) t (σ t) := by
    cases b s
    · exact continuous_symm
    · exact continuous_id
  obtain ⟨u, ⟨⟨hu, hu'⟩, h01⟩, hut⟩ := Filter.nonempty_of_mem (f := 𝓝[≠] t) (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Filter.inter_mem
      ((continuous_sidePoint s).continuousAt.preimage_mem_nhds hN)
      (((continuous_sidePoint (pair s)).comp hc).continuousAt.preimage_mem_nhds hN'))
      (((toFinite {0, 1}).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl : t ∉ ({0, 1} : Set I) \ {t})))) self_mem_nhdsWithin)
  have hu01 : ¬(u = 0 ∨ u = 1) := fun h => h01 ⟨h, hut⟩
  have hcu := (cond_symm_eq_iff (b s) u).not.2 hu01
  refine ⟨f (sidePoint s u), ⟨_, ⟨hu, fun h => hut ?_⟩, rfl⟩, _, ⟨hu', fun h => hut ?_⟩, h1 s u⟩
  · exact (eq_of_sidePoint_eq (fun h => hu01 (.inl h)) (fun h => hu01 (.inr h)) h).2
  · have h := (eq_of_sidePoint_eq (fun h => hcu (.inl h)) (fun h => hcu (.inr h)) h).2
    cases hb : b s <;> simpa [hb] using h

omit [TopologicalSpace X] in
/-- Only finitely many points of polygons have the same image. -/
theorem finite_fibre [Finite F]
    (h2 : ∀ x y, f x = f y → x = y ∨
      (∃ s t, x = sidePoint s t ∧ y = sidePoint (pair s) (cond (b s) t (σ t))) ∨
      ∃ s s' : Σ f, Fin (n f), x = sidePoint s 0 ∧ y = sidePoint s' 0)
    (x : Σ _ : F, Metric.closedBall (0 : ℂ) 1) : {y | f x = f y}.Finite := by
  have hT (s : Σ f, Fin (n f)) : {t : I | x = sidePoint s t}.Finite := by
    refine ((toFinite {0, 1}).union (Set.Subsingleton.finite
      (s := {t : I | x = sidePoint s t} \ {0, 1}) fun t ht t' ht' => ?_)).subset
        fun t ht => (em (t ∈ ({0, 1} : Set I))).imp id fun h => ⟨ht, h⟩
    exact (eq_of_sidePoint_eq (fun h => ht.2 (.inl h)) (fun h => ht.2 (.inr h))
      (ht.1.symm.trans ht'.1)).2
  refine (((finite_singleton x).union (finite_iUnion fun s => (hT s).image fun t =>
    sidePoint (pair s) (cond (b s) t (σ t)))).union (finite_range fun s : Σ f, Fin (n f) =>
      sidePoint s 0)).subset fun y h => ?_
  rcases h2 x y h with rfl | ⟨s, t, hx, rfl⟩ | ⟨-, s, -, rfl⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr (mem_iUnion.2 ⟨s, t, hx, rfl⟩))
  · exact .inr ⟨s, rfl⟩

/-- **A surface has no local cut points.** Let a space be the quotient of finitely many polygons by
the gluing of their sides in pairs.  Then every point has arbitrarily small neighbourhoods that stay
preconnected without the point. -/
theorem exists_isPreconnected_diff [Finite F] (hf : IsQuotientMap f)
    (hpair : ∀ s, pair (pair s) = s) (hb : ∀ s, b (pair s) = b s)
    (h1 : ∀ s t, f (sidePoint (pair s) (cond (b s) t (σ t))) = f (sidePoint s t))
    (h2 : ∀ x y, f x = f y → Relation.EqvGen (fun x y => ∃ s t, x = sidePoint s t ∧
      y = sidePoint (pair s) (cond (b s) t (σ t))) x y) (x : X) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsPreconnected (W \ {x}) := by
  have h2' (x y) (h : f x = f y) := (equivalence_glued hpair hb).eqvGen_iff.1
    ((h2 x y h).mono fun x y h => Or.inr (Or.inl h))
  have hcl : IsClosedMap f := hf.isClosedMap_of_isClosed_ker
    (isClosed_glued (R := fun x y => f x = f y) (fun _ => rfl) (fun s t => (h1 s t).symm) h2')
  have hfin : (f ⁻¹' {x}).Finite := by
    obtain ⟨y, rfl⟩ := hf.surjective x
    exact (finite_fibre h2' y).subset fun z hz => hz.symm
  -- small neighbourhoods of the points over the given one
  have hN (a : f ⁻¹' {x}) : ∃ N ∈ 𝓝 a.1, N ⊆ f ⁻¹' U ∩ (f ⁻¹' {x} \ {a.1})ᶜ ∧
      IsPreconnected (N \ {a.1}) := by
    obtain ⟨⟨i, z⟩, ha⟩ := a
    have hV : f ⁻¹' U ∩ (f ⁻¹' {x} \ {⟨i, z⟩})ᶜ ∈
        𝓝 (⟨i, z⟩ : Σ _ : F, Metric.closedBall (0 : ℂ) 1) :=
      Filter.inter_mem
        (hf.continuous.continuousAt.preimage_mem_nhds ((show f ⟨i, z⟩ = x from ha) ▸ hU))
        ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    have hi := @continuous_sigmaMk F (fun _ => Metric.closedBall (0 : ℂ) 1) _ i
    obtain ⟨N, hNV, hN, hpre⟩ := exists_isPreconnected_diff_disc z
      (hi.continuousAt.preimage_mem_nhds hV)
    refine ⟨Sigma.mk i '' N, isOpenMap_sigmaMk.image_mem_nhds hN, image_subset_iff.2 hNV, ?_⟩
    have := hpre.image _ hi.continuousOn
    rwa [image_sdiff sigma_mk_injective, image_singleton] at this
  choose N hN hNU hpre using hN
  have hNx (a : f ⁻¹' {x}) {y} (hy : y ∈ N a \ {a.1}) : f y ≠ x := fun h =>
    (hNU a hy.1).2 ⟨h, hy.2⟩
  have hW : insert x (⋃ a, f '' (N a \ {a.1})) \ {x} = ⋃ a, f '' (N a \ {a.1}) := by
    rw [insert_sdiff_of_mem _ (mem_singleton x), sdiff_singleton_eq_self]
    rintro h
    obtain ⟨a, y, hy, h⟩ := mem_iUnion.1 h
    exact hNx a hy h
  refine ⟨insert x (⋃ a, f '' (N a \ {a.1})), ?_, ?_, ?_⟩
  · refine insert_subset (mem_of_mem_nhds hU) (iUnion_subset fun a => ?_)
    exact image_subset_iff.2 fun y hy => (hNU a hy.1).1
  · have h := hcl.eventually_nhds_fiber (p := fun y => y ∈ ⋃ a, N a) x fun y hy =>
      Filter.mem_of_superset (hN ⟨y, hy⟩) (subset_iUnion N ⟨y, hy⟩)
    filter_upwards [h] with z hz
    obtain ⟨y, rfl⟩ := hf.surjective z
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hz y rfl)
    by_cases hya : y = a.1
    · exact .inl (hya ▸ a.2)
    · exact .inr (mem_iUnion.2 ⟨a, y, ⟨ha, hya⟩, rfl⟩)
  · rw [hW]
    refine IsPreconnected.iUnion_of_reflTransGen
      (fun a => (hpre a).image f hf.continuous.continuousOn) fun a a' => ?_
    have key (y y') (h : Relation.EqvGen (fun x y => ∃ s t, x = sidePoint s t ∧
        y = sidePoint (pair s) (cond (b s) t (σ t))) y y') : f y = f y' ∧
        ∀ hy hy', Relation.ReflTransGen (fun a a' => (f '' (N a \ {a.1}) ∩
          f '' (N a' \ {a'.1})).Nonempty) ⟨y, hy⟩ ⟨y', hy'⟩ := by
      induction h with
      | rel y y' h =>
        obtain ⟨s, t, rfl, rfl⟩ := h
        exact ⟨(h1 s t).symm, fun hy hy' => .single (nonempty_image_inter_image h1 s t (hN ⟨_, hy⟩)
          (hN ⟨_, hy'⟩))⟩
      | refl y => exact ⟨rfl, fun _ _ => .refl⟩
      | symm y y' _ ih =>
        have hsymm : Std.Symm fun a a' : f ⁻¹' {x} =>
            (f '' (N a \ {a.1}) ∩ f '' (N a' \ {a'.1})).Nonempty :=
          ⟨fun _ _ h => by rwa [inter_comm]⟩
        exact ⟨ih.1.symm, fun hy hy' => (Relation.ReflTransGen.stdSymm).symm _ _ (ih.2 hy' hy)⟩
      | trans y y' z _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hy hz => (ih.2 hy (ih.1.symm.trans hy)).trans (ih'.2 _ hz)⟩
    exact (key a a' (h2 a a' (a.2.trans a'.2.symm))).2 a.2 a'.2

end Published2.PolygonPresentation
