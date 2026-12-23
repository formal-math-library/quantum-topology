/-
Moves of a homeomorphism along a diagram.
-/
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Canon.Lemmas.FloerLinks.SameLink.Slide

/-!
# Moves along a diagram

A homeomorphism of the plane is moved along a diagram by a motion that keeps straight the image
of every over branch at its crossing; off the diagram the new homeomorphism is arbitrary.

## Main definitions

* `FloerLinks.SameLink.IsOverDirection`: the image of an over branch runs along a direction.
* `FloerLinks.SameLink.Moves`: one homeomorphism is moved onto another along the diagram.

## Main results

* `FloerLinks.SameLink.Moves.trans`: moves one after the other.
* `FloerLinks.SameLink.Moves.exists_isOverDirection`: moves keep the over branches straight.
* `FloerLinks.SameLink.MatchesCrossings.exists_isOverDirection`: the start has them straight.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- Near the parameter `s` the map sends the over segment of the crossing into the line through
the image of that point in the direction `u`. -/
def IsOverDirection (D : DrawnDiagram) (h : ℝ × ℝ → ℝ × ℝ) (c : Fin D.numCrossings) (s : ℝ)
    (u : ℝ × ℝ) : Prop :=
  ∀ᶠ r in 𝓝 s, ∃ t : ℝ, h (point D (D.overEdge c) r) = h (point D (D.overEdge c) s) + t • u

/-- On the diagram, `h'` is `h` followed by a motion made of pushes that at all stages fixes the
points off `O` and is straight at every crossing along the image of the over branch. -/
def Moves (D : DrawnDiagram) (O : Set (ℝ × ℝ)) (h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
    (∀ c s s', CrossesAt D c s s' → ∀ u, IsOverDirection D h c s u → ∀ j,
      IsStraightAt (motion (l.take j)) (h (point D (D.overEdge c) s))
        (h (point D (D.overEdge c) s) + u) 0) ∧
    (∀ j, ∀ x ∉ O, motion (l.take j) x = x) ∧
    EqOn h' (motion l ∘ h) (diagramSupport D)

variable {D : DrawnDiagram} {c : Fin D.numCrossings} {s s' : ℝ} {u u' : ℝ × ℝ}

/-- Points of the over segment near its crossing are points of the diagram. -/
theorem CrossesAt.eventually_mem (h : CrossesAt D c s s') :
    ∀ᶠ r in 𝓝 s, point D (D.overEdge c) r ∈ diagramSupport D := by
  have hs := (eq_params_of_crossesAt h).1
  subst hs
  filter_upwards [Ioo_mem_nhds (overParam_mem c).1 (overParam_mem c).2] with r hr
  refine mem_iUnion.2 ⟨D.overEdge c, ?_⟩
  rw [segment_eq_image_lineMap]
  exact ⟨r, Ioo_subset_Icc_self hr, rfl⟩

/-- The direction of an over branch is not zero. -/
theorem IsOverDirection.ne_zero {h : ℝ × ℝ → ℝ × ℝ} (hh : Function.Injective h)
    (hu : IsOverDirection D h c s u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨r, ⟨t, ht⟩, hr⟩ :=
    ((hu.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {s}ᶜ))).exists
  rw [smul_zero, add_zero] at ht
  exact hr (point_injective (D.overEdge c) (hh ht))

/-- The parameters along the direction of an over branch tend to zero at the crossing. -/
theorem IsOverDirection.exists_tendsto {h : ℝ × ℝ → ℝ × ℝ} (hc : Continuous h)
    (hh : Function.Injective h) (hu : IsOverDirection D h c s u) :
    ∃ τ : ℝ → ℝ, Tendsto τ (𝓝 s) (𝓝 0) ∧
      ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) = h (point D (D.overEdge c) s) + τ r • u := by
  have hne := hu.ne_zero hh
  choose! τ hτ using fun r (hr : ∃ t : ℝ,
    h (point D (D.overEdge c) r) = h (point D (D.overEdge c) s) + t • u) => hr
  refine ⟨τ, ?_, hu.mono fun r hr => hτ r hr⟩
  have hcont : Continuous fun r =>
      ‖h (point D (D.overEdge c) r) - h (point D (D.overEdge c) s)‖ / ‖u‖ := by
    unfold point
    fun_prop
  refine squeeze_zero_norm' (hu.mono fun r hr => ?_) (by simpa using hcont.tendsto s)
  rw [hτ r hr, add_sub_cancel_left, norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hne)]

/-- Two directions of one over branch are parallel. -/
theorem IsOverDirection.exists_smul_eq {h : ℝ × ℝ → ℝ × ℝ} (hh : Function.Injective h)
    (hu : IsOverDirection D h c s u) (hu' : IsOverDirection D h c s u') :
    ∃ k : ℝ, u' = k • u := by
  obtain ⟨r, ⟨⟨t, ht⟩, t', ht'⟩, hr⟩ :=
    (((hu.and hu').filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {s}ᶜ))).exists
  have ht0 : t' ≠ 0 := fun h0 => by
    rw [h0, zero_smul, add_zero] at ht'
    exact hr (point_injective (D.overEdge c) (hh ht'))
  refine ⟨t'⁻¹ * t, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ ht0]
  exact add_left_cancel (ht'.symm.trans ht)

/-- Straightness along a direction is straightness along its multiples. -/
theorem IsStraightAt.smul_direction {f : ℝ × ℝ → ℝ × ℝ} {P : ℝ × ℝ}
    (h : IsStraightAt f P (P + u) 0) (k : ℝ) : IsStraightAt f P (P + k • u) 0 := by
  obtain ⟨v, hv⟩ := h
  refine ⟨k • v, ?_⟩
  have hlim : Tendsto (fun r : ℝ => r * k) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_mul_const k).tendsto (0 : ℝ)
  filter_upwards [hlim.eventually hv] with r hr
  simp only [lineMap_apply_module', add_sub_cancel_left, zero_smul, zero_add, sub_zero,
    smul_smul, zero_mul] at hr ⊢
  exact hr

/-- Straightness at a crossing needs checking along one direction of its over branch alone. -/
theorem IsOverDirection.isStraightAt {h f : ℝ × ℝ → ℝ × ℝ} (hh : Function.Injective h)
    (hu : IsOverDirection D h c s u) (hu' : IsOverDirection D h c s u')
    (hf : IsStraightAt f (h (point D (D.overEdge c) s)) (h (point D (D.overEdge c) s) + u) 0) :
    IsStraightAt f (h (point D (D.overEdge c) s)) (h (point D (D.overEdge c) s) + u') 0 := by
  obtain ⟨k, rfl⟩ := hu.exists_smul_eq hh hu'
  exact hf.smul_direction k

/-- A homeomorphism moves onto every one with the same values on the diagram. -/
theorem Moves.of_eqOn {O : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh' : EqOn h' h (diagramSupport D)) : Moves D O h h' :=
  ⟨[], by simp, fun c s s' _ u _ j =>
    isStraightAt_of_eventually_eq (Eventually.of_forall fun r => by simp),
    fun j x _ => by simp, fun x hx => by simpa using hh' hx⟩

/-- A move fixing the points off a set fixes those off a larger set. -/
theorem Moves.mono {O O' : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hm : Moves D O h h')
    (hO : O ⊆ O') : Moves D O' h h' := by
  obtain ⟨l, hl, hs, hoff, he⟩ := hm
  exact ⟨l, hl, hs, fun j x hx => hoff j x fun hx' => hx (hO hx'), he⟩

/-- A motion made of straight pushes after a move keeps the over branches straight. -/
theorem IsOverDirection.image {h h' f : ℝ × ℝ → ℝ × ℝ} (hc : Continuous h)
    (hh : Function.Injective h) (hx : CrossesAt D c s s') (hu : IsOverDirection D h c s u)
    (hh' : EqOn h' (f ∘ h) (diagramSupport D))
    (hf : IsStraightAt f (h (point D (D.overEdge c) s)) (h (point D (D.overEdge c) s) + u) 0) :
    ∃ v, IsOverDirection D h' c s v ∧ ∀ᶠ r in 𝓝 (0 : ℝ),
      f (h (point D (D.overEdge c) s) + r • u) = h' (point D (D.overEdge c) s) + r • v := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨τ, hτ, hτu⟩ := hu.exists_tendsto hc hh
  have hs := hx.eventually_mem
  have h0 : h' (point D (D.overEdge c) s) = f (h (point D (D.overEdge c) s)) := hh' hs.self_of_nhds
  have hv' : ∀ᶠ r in 𝓝 (0 : ℝ),
      f (h (point D (D.overEdge c) s) + r • u) = h' (point D (D.overEdge c) s) + r • v := by
    filter_upwards [hv] with r hr
    simp only [lineMap_apply_module', add_sub_cancel_left, zero_smul, zero_add, sub_zero] at hr
    rw [h0, add_comm, hr]
  refine ⟨v, ?_, hv'⟩
  filter_upwards [hs, hτu, hτ.eventually hv'] with r hr hru hrv
  refine ⟨τ r, ?_⟩
  rw [hh' hr, Function.comp_apply, hru, hrv]

/-- A move keeps the over branches straight. -/
theorem Moves.exists_isOverDirection {O : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : Moves D O h h') (hx : CrossesAt D c s s') (hu : IsOverDirection D h c s u) :
    ∃ v, IsOverDirection D h' c s v := by
  obtain ⟨l, -, hs, -, he⟩ := hm
  have := hs c s s' hx u hu l.length
  rw [List.take_length] at this
  obtain ⟨v, hv, -⟩ := hu.image h.continuous h.injective hx he this
  exact ⟨v, hv⟩

/-- Moves one after the other. -/
theorem Moves.trans {O : Set (ℝ × ℝ)} {h h' h'' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hm : Moves D O h h')
    (hm' : Moves D O h' h'') : Moves D O h h'' := by
  obtain ⟨l, hl, hs, hoff, he⟩ := hm
  obtain ⟨m, hm, hs', hoff', he'⟩ := hm'
  refine ⟨l ++ m, List.forall_mem_append.2 ⟨hl, hm⟩, fun c s s' hx u hu j => ?_,
    fun j x hx => by rw [List.take_append, motion_append, hoff _ x hx, hoff' _ x hx],
    fun x hx => ?_⟩
  · rw [List.take_append]
    rcases le_total j l.length with hj | hj
    · simpa [Nat.sub_eq_zero_of_le hj] using hs c s s' hx u hu j
    rw [List.take_of_length_le hj]
    have hsl := hs c s s' hx u hu l.length
    rw [List.take_length] at hsl
    obtain ⟨v, hv, hlv⟩ := hu.image h.continuous h.injective hx he hsl
    obtain ⟨w, hw⟩ := hs' c s s' hx v hv (j - l.length)
    refine ⟨w, ?_⟩
    have hl0 := hlv.self_of_nhds
    simp only [zero_smul, add_zero] at hl0
    filter_upwards [hlv, hw] with r hr hrw
    simp only [lineMap_apply_module', add_sub_cancel_left, zero_smul, zero_add,
      sub_zero] at hrw ⊢
    rw [motion_append, motion_append, add_comm, hr, hl0, add_comm, hrw]
  · rw [he' hx, Function.comp_apply, he hx, Function.comp_apply, Function.comp_apply,
      motion_append]

/-- At the start the images of the over branches run along the over segments. -/
theorem MatchesCrossings.exists_isOverDirection {D' : DrawnDiagram} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hσ : MatchesCrossings D D' g σ)
    (hx : CrossesAt D c s s') :
    ∃ t t', CrossesAt D' (σ c) t t' ∧
      g (point D (D.overEdge c) s) = point D' (D'.overEdge (σ c)) t ∧
      IsOverDirection D g c s
        (D'.head (D'.overEdge (σ c)) - D'.tail (D'.overEdge (σ c))) := by
  obtain ⟨hu, ho⟩ := hσ c s s' hx
  have hs := ho.self_of_nhds
  rw [segment_eq_image_lineMap] at hu hs
  obtain ⟨t, -, ht⟩ := hs
  obtain ⟨t', -, ht'⟩ := hu
  refine ⟨t, t', ht.trans ht'.symm, ht.symm, ?_⟩
  filter_upwards [ho] with r hr
  rw [segment_eq_image_lineMap] at hr
  obtain ⟨q, -, hq⟩ := hr
  refine ⟨q - t, ?_⟩
  rw [show g (point D (D.overEdge c) r) = _ from hq.symm,
    show g (point D (D.overEdge c) s) = _ from ht.symm,
    lineMap_apply_module', lineMap_apply_module', sub_smul]
  abel

end FloerLinks.SameLink
