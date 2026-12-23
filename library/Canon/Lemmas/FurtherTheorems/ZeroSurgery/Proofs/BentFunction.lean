import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Functions bent to the suture function along a collar

A function that is constant along the orbits of a collar of the edge of a piece is changed in the
collar so that it is the suture function on the edge.  The zeros of the new function are those of
the old one above the middle of the collar and, below it, a graph over the part of the edge where
the two functions have opposite signs.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsEdgeCollar`
* `FurtherTheorems.ZeroSurgery.bent`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isEdgeCollar`
* `FurtherTheorems.ZeroSurgery.IsEdgeCollar.isCompetitor_bent`
* `FurtherTheorems.ZeroSurgery.IsEdgeCollar.exists_hasEulerChar_bent`
-/

noncomputable section

open Set Metric Filter Function Topology Real Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The function `f` bent along a collar to the suture function on the edge. -/
def bent (C : Piece N) (f : N → ℝ) (Φ : ℝ → N → N) (T : ℝ) (x : N) : ℝ :=
  smoothTransition (2 * C.height x / T) * f x +
    (1 - smoothTransition (2 * C.height x / T)) * C.sign (Φ (-C.height x) x)

variable [IsManifold (𝓡 3) ∞ N]

/-- A collar of the edge of height `T` swept out by a flow, with `f` constant along the orbits. -/
structure IsEdgeCollar (C : Piece N) (f : N → ℝ) (Φ : ℝ → N → N)
    (X : N → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : Prop where
  isFlowOf : IsFlowOf Φ X
  pos : 0 < T
  foot_mem : ∀ x ∈ C.side, C.height x ≤ T → Φ (-C.height x) x ∈ C.edge
  height_flow : ∀ x ∈ C.edge, ∀ t, |t| ≤ T → C.height (Φ t x) = t
  apply_flow : ∀ x ∈ C.edge, ∀ t, |t| ≤ T → f (Φ t x) = f x

namespace IsEdgeCollar

variable {C : Piece N} {f : N → ℝ} {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)} {T t : ℝ}
  {x : N} (hc : IsEdgeCollar C f Φ X T)
include hc

/-- The flow carries the foot of a point back to the point. -/
theorem flow_foot (x : N) : Φ (C.height x) (Φ (-C.height x) x) = x := by
  rw [← hc.isFlowOf.map_add, add_neg_cancel, hc.isFlowOf.map_zero]

/-- A point of the edge is the foot of every point of its orbit in the collar. -/
theorem foot_flow (hx : x ∈ C.edge) (ht : |t| ≤ T) : Φ (-C.height (Φ t x)) (Φ t x) = x := by
  rw [hc.height_flow x hx t ht, ← hc.isFlowOf.map_add, neg_add_cancel, hc.isFlowOf.map_zero]

/-- The foot depends smoothly on the point. -/
theorem contMDiff_foot : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => Φ (-C.height x) x :=
  hc.isFlowOf.contMDiff.comp (C.isCompactSide.contMDiff.neg.prodMk contMDiff_id)

/-- The bent function is smooth. -/
theorem contMDiff_bent (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bent C f Φ T) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => smoothTransition (2 * C.height x / T) :=
    smoothTransition.contDiff.contMDiff.comp
      ((contMDiff_const.mul C.isCompactSide.contMDiff).div_const T)
  exact (h.mul hf).add ((contMDiff_const.sub h).mul (C.contMDiff_sign.comp hc.contMDiff_foot))

/-- Above the middle of the collar the bent function is the old one. -/
theorem bent_of_le (hx : T / 2 ≤ C.height x) : bent C f Φ T x = f x := by
  rw [bent, smoothTransition.one_of_one_le ((one_le_div hc.pos).2 (by linarith))]
  ring

/-- On the edge the bent function is the suture function. -/
theorem bent_edge (hx : x ∈ C.edge) : bent C f Φ T x = C.sign x := by
  have h0 : C.height x = 0 := hx
  simp [bent, h0, hc.isFlowOf.map_zero]

/-- In the collar the flow raises the height by the time and keeps `f`. -/
theorem flow_apply (hx : x ∈ C.side) (hxT : C.height x ≤ T) (ht : |C.height x + t| ≤ T) :
    C.height (Φ t x) = C.height x + t ∧ f (Φ t x) = f x ∧
      Φ (-C.height (Φ t x)) (Φ t x) = Φ (-C.height x) x := by
  have hp := hc.foot_mem x hx hxT
  have e : Φ t x = Φ (C.height x + t) (Φ (-C.height x) x) := by
    rw [← hc.isFlowOf.map_add]
    congr 1
    ring
  have hfx := hc.apply_flow _ hp _ (by rwa [abs_of_nonneg hx])
  rw [hc.flow_foot] at hfx
  rw [e]
  exact ⟨hc.height_flow _ hp _ ht, (hc.apply_flow _ hp _ ht).trans hfx.symm, hc.foot_flow hp ht⟩

/-- Along an orbit the bent function passes from the suture function to the old function. -/
theorem bent_flow (hx : x ∈ C.edge) (ht : |t| ≤ T) : bent C f Φ T (Φ t x) =
    smoothTransition (2 * t / T) * f x + (1 - smoothTransition (2 * t / T)) * C.sign x := by
  rw [bent, hc.foot_flow hx ht, hc.height_flow x hx t ht, hc.apply_flow x hx t ht]

/-- Over a point of the edge there is a zero in the lower half of the collar only if the two
functions have opposite signs, and only one. -/
theorem bent_flow_eq_zero (hs : ∀ x ∈ C.sutures, f x < 0) (hx : x ∈ C.edge)
    (ht : t ∈ Icc 0 (T / 2)) (h0 : bent C f Φ T (Φ t x) = 0) :
    x ∈ (C.rPlus ∩ {x | f x ≤ 0}) ∪ (C.rMinus ∩ {x | 0 ≤ f x}) ∧
      ∀ r ∈ Icc 0 (T / 2), bent C f Φ T (Φ r x) = 0 → t = r := by
  have hT := hc.pos
  have habs : ∀ {r}, r ∈ Icc 0 (T / 2) → |r| ≤ T := fun hr => by
    rw [abs_of_nonneg hr.1]
    linarith [hr.2]
  have hmem : ∀ {r}, r ∈ Icc 0 (T / 2) → 2 * r / T ∈ Icc (0 : ℝ) 1 := fun hr =>
    ⟨div_nonneg (by linarith [hr.1]) hT.le, (div_le_one hT).2 (by linarith [hr.2])⟩
  rw [hc.bent_flow hx (habs ht)] at h0
  have h1 := smoothTransition.nonneg (2 * t / T)
  have h2 := smoothTransition.le_one (2 * t / T)
  refine ⟨?_, fun r hr h => ?_⟩
  · rcases lt_trichotomy (C.sign x) 0 with h | h | h
    · refine Or.inr ⟨⟨hx, h.le⟩, show 0 ≤ f x from not_lt.1 fun h' => ?_⟩
      rcases le_total (f x) (C.sign x) with h3 | h3 <;> nlinarith
    · exact Or.inl ⟨⟨hx, h.ge⟩, (hs x ⟨hx, h⟩).le⟩
    · refine Or.inl ⟨⟨hx, h.le⟩, show f x ≤ 0 from not_lt.1 fun h' => ?_⟩
      rcases le_total (f x) (C.sign x) with h3 | h3 <;> nlinarith
  · rw [hc.bent_flow hx (habs hr)] at h
    have hne : f x - C.sign x ≠ 0 := fun e => by
      have h3 : C.sign x = 0 := by linear_combination h0 - smoothTransition (2 * t / T) * e
      linarith [hs x ⟨hx, h3⟩]
    have h3 := smoothTransition_strictMonoOn.injOn (hmem ht) (hmem hr)
      (mul_right_cancel₀ hne (by linear_combination h0 - h))
    rw [div_left_inj' hT.ne'] at h3
    linarith

/-- The feet of the zeros in the lower half of the collar. -/
theorem image_foot (hs : ∀ x ∈ C.sutures, f x < 0) : (fun x => Φ (-C.height x) x) ''
    (C.side ∩ bent C f Φ T ⁻¹' {0} ∩ {x | C.height x ≤ T / 2}) =
      (C.rPlus ∩ {x | f x ≤ 0}) ∪ (C.rMinus ∩ {x | 0 ≤ f x}) := by
  have hT := hc.pos
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, ⟨⟨hx, h0⟩, hxT : C.height x ≤ T / 2⟩, rfl⟩
    exact (hc.bent_flow_eq_zero hs (hc.foot_mem x hx (by linarith)) ⟨hx, hxT⟩
      (by rw [hc.flow_foot]; exact h0)).1
  · have hxe : x ∈ C.edge := hx.elim (fun h => h.1.1) fun h => h.1.1
    obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc (a := 0) (b := T / 2) (f := fun t =>
      smoothTransition (2 * t / T) * f x + (1 - smoothTransition (2 * t / T)) * C.sign x)
      (by
        have := smoothTransition.continuous
        fun_prop) (show (0 : ℝ) ∈ _ by
        simp only [mul_zero, zero_div, smoothTransition.zero, zero_mul, sub_zero, one_mul, zero_add,
          mul_div_cancel₀ T two_ne_zero, div_self hT.ne', smoothTransition.one, sub_self, add_zero]
        rcases hx with h | h
        · exact mem_uIcc.2 (Or.inr ⟨h.2, h.1.2⟩)
        · exact mem_uIcc.2 (Or.inl ⟨h.1.2, h.2⟩))
    rw [uIcc_of_le (half_pos hT).le] at ht
    have htT : |t| ≤ T := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    have hh := hc.height_flow x hxe t htT
    exact ⟨Φ t x, ⟨⟨ht.1.trans_eq hh.symm, (hc.bent_flow hxe htT).trans h0⟩, hh.trans_le ht.2⟩,
      hc.foot_flow hxe htT⟩

/-- Different zeros in the lower half of the collar have different feet. -/
theorem injOn_foot (hs : ∀ x ∈ C.sutures, f x < 0) : InjOn (fun x => Φ (-C.height x) x)
    (C.side ∩ bent C f Φ T ⁻¹' {0} ∩ {x | C.height x ≤ T / 2}) := by
  have hT := hc.pos
  rintro x ⟨⟨hx, hx0⟩, hxT : C.height x ≤ T / 2⟩ y ⟨⟨hy, hy0⟩, hyT⟩
    (e : Φ (-C.height x) x = Φ (-C.height y) y)
  have h := (hc.bent_flow_eq_zero hs (hc.foot_mem x hx (by linarith)) ⟨hx, hxT⟩
    (by rw [hc.flow_foot]; exact hx0)).2 (C.height y) ⟨hy, hyT⟩
    (by rw [e, hc.flow_foot]; exact hy0)
  rw [← hc.flow_foot x, e, h, hc.flow_foot]

/-- The rate of a function along the field at a point of the collar, read off the orbit. -/
private theorem mfderiv_field {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hx : x ∈ C.side)
    (hxT : C.height x < T) {w : ℝ → ℝ} {d : ℝ} (hw : HasDerivAt w d 0)
    (h : ∀ t, |C.height x + t| ≤ T → u (Φ t x) = w t) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x (X x) = d := by
  have h0 : |C.height x + 0| < T := by rwa [add_zero, abs_of_nonneg hx]
  have := (hc.isFlowOf.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0).unique
    (hw.congr_of_eventuallyEq (((continuous_const.add continuous_id).abs.continuousAt.eventually
      (eventually_lt_nhds h0)).mono fun t ht => h t (le_of_lt ht)))
  rwa [hc.isFlowOf.map_zero] at this

/-- In the collar the heights are transversal to the zeros of `f`. -/
theorem surjective_height (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hx : x ∈ C.side)
    (hxT : C.height x < T) (h0 : f x = 0) (c : ℝ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y - c, f y)) x) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => C.height y - c :=
    C.isCompactSide.contMDiff.sub contMDiff_const
  have h1 := hc.mfderiv_field hh hx hxT ((hasDerivAt_id' 0).const_add (C.height x - c))
    fun t ht => by
      rw [(hc.flow_apply hx hxT.le ht).1]
      ring
  have h2 := hc.mfderiv_field hf hx hxT (hasDerivAt_const 0 (f x)) fun t ht =>
    (hc.flow_apply hx hxT.le ht).2.1
  intro w
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => C.height y - c) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
  obtain ⟨v, hv⟩ := surjective_mfderiv_of_ne_zero (hreg x hx h0) (show ℝ × ℝ from w).2
  let v' : EuclideanSpace ℝ (Fin 3) := v
  refine ⟨(((show ℝ × ℝ from w).1 - A v') • X x + v' : EuclideanSpace ℝ (Fin 3)),
    (mfderiv_pair_apply (hh.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) _).trans (Prod.ext ?_ ?_)⟩
  · show A (_ • X x + v') = _
    rw [map_add, map_smul, show A (X x) = 1 from h1, smul_eq_mul, mul_one, sub_add_cancel]
  · show B (_ • X x + v') = _
    rw [map_add, map_smul, show B (X x) = 0 from h2, smul_zero, zero_add]
    exact hv

/-- The zeros of `f` are transversal to the edge. -/
theorem surjective_edge (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hx : x ∈ C.edge)
    (h0 : f x = 0) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, f y)) x) := by
  have hx0 : C.height x = 0 := hx
  have h := hc.surjective_height hf hreg hx0.ge (hx0.trans_lt hc.pos) h0 0
  rwa [show (fun y => (C.height y - 0, f y)) = fun y => (C.height y, f y) from
    funext fun y => by rw [sub_zero]] at h

/-- The zeros of the bent function are transversal to the edge. -/
theorem surjective_bent_edge (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hx : C.height x = 0)
    (h0 : bent C f Φ T x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, bent C f Φ T y)) x) :=
  Piece.surjective_mfderiv_prod_of_eqOn C.contMDiff_sign (hc.contMDiff_bent hf)
    C.isCompactSide.contMDiff hx (fun _ hy => hc.bent_edge hy)
    (C.transverse x hx (by rw [← hc.bent_edge hx, h0, abs_zero]; exact zero_le_one))

/-- At the middle of the collar the heights are transversal to the zeros of the bent function. -/
theorem surjective_bent_middle (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hx : C.height x = T / 2)
    (h0 : bent C f Φ T x = 0) : Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y - T / 2, bent C f Φ T y)) x) := by
  have hT := hc.pos
  rw [hc.bent_of_le hx.ge] at h0
  exact Piece.surjective_mfderiv_prod_of_eqOn hf (hc.contMDiff_bent hf)
    (C.isCompactSide.contMDiff.sub contMDiff_const) (sub_eq_zero.2 hx)
    (fun _ hy => hc.bent_of_le (sub_eq_zero.1 hy).ge)
    (hc.surjective_height hf hreg (show 0 ≤ C.height x by linarith) (by linarith) h0 _)

/-- The bent function has no critical zero on the piece. -/
theorem mfderiv_bent_ne_zero (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hx : x ∈ C.side)
    (h0 : bent C f Φ T x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bent C f Φ T) x ≠ 0 := by
  have hT := hc.pos
  have hb := (hc.contMDiff_bent hf).mdifferentiableAt (x := x) (by simp)
  have hpair : ∀ {g : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x → Surjective (mfderiv (𝓡 3)
      𝓘(ℝ, ℝ × ℝ) (fun y => (g y, bent C f Φ T y)) x) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bent C f Φ T) x ≠ 0 := fun {g} hg h e => by
    obtain ⟨v, hv⟩ := h ((0 : ℝ), (1 : ℝ))
    have := (mfderiv_pair_apply hg hb v).symm.trans hv
    rw [e] at this
    exact zero_ne_one (α := ℝ) (congrArg Prod.snd this)
  have hh := C.isCompactSide.contMDiff.mdifferentiableAt (x := x) (by simp)
  rcases (show 0 ≤ C.height x from hx).eq_or_lt with h1 | h1
  · exact hpair hh (hc.surjective_bent_edge hf h1.symm h0)
  rcases lt_trichotomy (C.height x) (T / 2) with h2 | h2 | h2
  · intro e
    set b := C.sign (Φ (-C.height x) x)
    have hd := hc.mfderiv_field (hc.contMDiff_bent hf) hx (by linarith)
      (w := fun t => smoothTransition (2 * (C.height x + t) / T) * f x +
        (1 - smoothTransition (2 * (C.height x + t) / T)) * b)
      (d := 2 / T * deriv smoothTransition (2 * C.height x / T) * (f x - b)) ?_ fun t ht => by
        obtain ⟨h3, h4, h5⟩ := hc.flow_apply hx (by linarith) ht
        rw [bent, h3, h4, ← h3, h5]
    · rw [e] at hd
      have h3 : 0 < 2 / T * deriv smoothTransition (2 * C.height x / T) :=
        mul_pos (div_pos two_pos hT) (deriv_smoothTransition_pos (div_pos (by linarith) hT)
          ((div_lt_one hT).2 (by linarith)))
      have h4 : f x = b := sub_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left h3.ne')
      have hb0 : b = 0 := by
        have h5 : smoothTransition (2 * C.height x / T) * f x +
          (1 - smoothTransition (2 * C.height x / T)) * b = 0 := h0
        rw [h4] at h5
        linarith
      have hp := hc.foot_mem x hx (by linarith)
      have h5 := hc.apply_flow _ hp (C.height x) (by rw [abs_of_pos h1]; linarith)
      rw [hc.flow_foot] at h5
      linarith [hs _ ⟨hp, hb0⟩]
    · have hd := (((smoothTransition.contDiff (n := 1)).differentiable (by simp)
        (2 * (C.height x + 0) / T)).hasDerivAt.comp (0 : ℝ)
          ((((hasDerivAt_id' (0 : ℝ)).const_add (C.height x)).const_mul 2).div_const T))
      refine ((hd.mul_const (f x)).add ((hd.const_sub 1).mul_const b)).congr_deriv ?_
      rw [add_zero]
      ring
  · exact hpair (hh.sub mdifferentiableAt_const) (hc.surjective_bent_middle hf hreg h2 h0)
  · have he : bent C f Φ T =ᶠ[𝓝 x] f := (C.continuous_height.continuousAt.eventually
      (eventually_gt_nhds h2)).mono fun y hy => hc.bent_of_le hy.le
    rw [he.mfderiv_eq]
    exact hreg x hx (he.self_of_nhds ▸ h0)

/-- The zeros of the bent function are a competitor for the positive part of the edge, provided that
none of their parts is a sphere. -/
theorem isCompetitor_bent (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hfree : SphereFree (C.side ∩ bent C f Φ T ⁻¹' {0})) : C.IsCompetitor (bent C f Φ T) where
  contMDiff := hc.contMDiff_bent hf
  regular _ hx h0 := hc.mfderiv_bent_ne_zero hf hs hreg hx h0
  transverse _ hx h0 := hc.surjective_bent_edge hf hx h0
  zero_iff _ hx := by rw [hc.bent_edge hx]
  pos_iff _ hx := by rw [hc.bent_edge hx]
  not_sphere := hfree

/-- The zeros of `f` above the middle of the collar are a copy of all of them. -/
theorem nonempty_homeomorph_upper : Nonempty
    (↥(C.side ∩ {x | f x = 0}) ≃ₜ ↥({x | T / 2 ≤ C.height x} ∩ {x | f x = 0})) := by
  have hT := hc.pos
  have hcont : ∀ {u : ℝ → ℝ}, Continuous u → Continuous fun x => Φ (u (C.height x)) x :=
    fun hu => hc.isFlowOf.continuous.comp ((hu.comp C.continuous_height).prodMk continuous_id)
  have hup : ∀ x ∈ C.side, C.height (Φ (max (T - C.height x) 0 / 2) x) =
      C.height x + max (T - C.height x) 0 / 2 ∧ f (Φ (max (T - C.height x) 0 / 2) x) = f x := by
    intro x (hx : 0 ≤ C.height x)
    rcases le_total T (C.height x) with h | h
    · rw [max_eq_right (by linarith), zero_div, hc.isFlowOf.map_zero, add_zero]
      exact ⟨rfl, rfl⟩
    · rw [max_eq_left (by linarith)]
      have := hc.flow_apply hx h (t := (T - C.height x) / 2)
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      exact ⟨this.1, this.2.1⟩
  have hdown : ∀ x ∈ {x | T / 2 ≤ C.height x}, C.height (Φ (min (C.height x - T) 0) x) =
      C.height x + min (C.height x - T) 0 ∧ f (Φ (min (C.height x - T) 0) x) = f x := by
    intro x (hx : T / 2 ≤ C.height x)
    rcases le_total T (C.height x) with h | h
    · rw [min_eq_right (by linarith), hc.isFlowOf.map_zero, add_zero]
      exact ⟨rfl, rfl⟩
    · rw [min_eq_left (by linarith)]
      have := hc.flow_apply (x := x) (t := C.height x - T) (show 0 ≤ C.height x by linarith) h
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      exact ⟨this.1, this.2.1⟩
  refine ⟨{
    toFun := fun x => ⟨Φ (max (T - C.height x) 0 / 2) x, ?_, (hup x x.2.1).2.trans x.2.2⟩
    invFun := fun x => ⟨Φ (min (C.height x - T) 0) x, ?_, (hdown x x.2.1).2.trans x.2.2⟩
    left_inv := fun x => Subtype.ext ?_
    right_inv := fun x => Subtype.ext ?_
    continuous_toFun := ((hcont (u := fun h => max (T - h) 0 / 2) (by fun_prop)).comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := ((hcont (u := fun h => min (h - T) 0) (by fun_prop)).comp
      continuous_subtype_val).subtype_mk _ }⟩
  · have hx : 0 ≤ C.height x := x.2.1
    show T / 2 ≤ C.height _
    rw [(hup x x.2.1).1]
    linarith [le_max_left (T - C.height x) 0]
  · have hx : T / 2 ≤ C.height x := x.2.1
    show 0 ≤ C.height _
    rw [(hdown x x.2.1).1]
    rcases min_cases (C.height x - T) 0 with h | h <;> linarith [h.1]
  · have hx : 0 ≤ C.height x := x.2.1
    show Φ (min (C.height (Φ _ x) - T) 0) (Φ _ x) = x
    rw [(hup x x.2.1).1, ← hc.isFlowOf.map_add]
    refine (congrArg (Φ · x.1) ?_).trans (hc.isFlowOf.map_zero x)
    rcases max_cases (T - C.height x) 0 with h | h <;> rw [h.1]
    · rw [min_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith)]
      ring
  · have hx : T / 2 ≤ C.height x := x.2.1
    show Φ (max (T - C.height (Φ _ x)) 0 / 2) (Φ _ x) = x
    rw [(hdown x x.2.1).1, ← hc.isFlowOf.map_add]
    refine (congrArg (Φ · x.1) ?_).trans (hc.isFlowOf.map_zero x)
    rcases min_cases (C.height x - T) 0 with h | h <;> rw [h.1]
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring

variable [T2Space N] [SigmaCompactSpace N]

/-- The zeros of the bent function are those of `f` and the part of the edge beneath, in the count
of Euler characteristics. -/
theorem exists_hasEulerChar_bent (hN : IsOrientableManifold 3 N)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {e : ℤ}
    (he : HasEulerChar ↥((C.rPlus ∩ {x | f x ≤ 0}) ∪ (C.rMinus ∩ {x | 0 ≤ f x})) e) :
    ∃ w, HasEulerChar ↥(C.side ∩ {x | f x = 0}) w ∧
      HasEulerChar ↥(C.side ∩ bent C f Φ T ⁻¹' {0}) (w + e) := by
  have hT := hc.pos
  have hg := hc.contMDiff_bent hf
  have hh := C.isCompactSide.contMDiff
  obtain ⟨-, w, hw, -⟩ := exists_hasEulerChar_levelPart hN C.isCompactSide hf isOpen_univ
    (L := C.side ∩ {x | f x = 0}) (Set.ext fun x => ⟨fun h => ⟨mem_univ x, h⟩, fun h => h.2⟩)
    (C.isCompact_side.inter_right (isClosed_eq hf.continuous continuous_const))
    (fun x hx => hreg x hx.1 hx.2) fun x hx h0 => surjective_mfderiv_swap_pair
      (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
      (hc.surjective_edge hf hreg h0 hx.2)
  refine ⟨w, hw, ?_⟩
  obtain ⟨i⟩ := hc.nonempty_homeomorph_upper
  set Z := C.side ∩ bent C f Φ T ⁻¹' {0}
  have hZ : IsCompact Z := C.isCompact_side.inter_right (isClosed_singleton.preimage hg.continuous)
  have hlow : IsClosed {x | C.height x ≤ T / 2} := isClosed_le C.continuous_height continuous_const
  obtain ⟨j⟩ := Piece.exists_homeomorph_image (hZ.inter_right hlow)
    hc.contMDiff_foot.continuous.continuousOn (hc.injOn_foot hs)
  rw [hc.image_foot hs] at j
  have hup : {x | T / 2 ≤ C.height x} ∩ {x | f x = 0} = Z ∩ {x | T / 2 ≤ C.height x} := by
    ext x
    constructor
    · rintro ⟨h1 : T / 2 ≤ C.height x, h2⟩
      exact ⟨⟨show 0 ≤ C.height x by linarith, (hc.bent_of_le h1).trans h2⟩, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (hc.bent_of_le h2).symm.trans h1.2⟩
  rw [hup] at i
  rw [add_comm]
  exact IsLevelSplit.hasEulerChar (A := Z ∩ {x | C.height x ≤ T / 2})
    (B := Z ∩ {x | T / 2 ≤ C.height x}) (O := {x | 0 < C.height x}) (G := bent C f Φ T)
    (s := fun x => C.height x - T / 2) {
      isOpen := isOpen_lt continuous_const C.continuous_height
      contMDiff_fst := hg
      contMDiff_snd := hh.sub contMDiff_const
      isCompact := hZ
      isClosed_left := hZ.isClosed.inter hlow
      isClosed_right := hZ.isClosed.inter (isClosed_le continuous_const C.continuous_height)
      union_eq := by
        rw [← inter_union_distrib_left]
        exact inter_eq_left.2 fun x _ => le_total (C.height x) (T / 2)
      inter_subset := fun x hx => lt_of_lt_of_le (half_pos hT) hx.2.2
      mem_iff := fun x (hx : 0 < C.height x) => ⟨fun h => h.2, fun h => ⟨hx.le, h⟩⟩
      left_iff := fun x _ hx => ⟨fun h => sub_nonpos.2 h.2, fun h => ⟨hx, sub_nonpos.1 h⟩⟩
      right_iff := fun x _ hx => ⟨fun h => sub_nonneg.2 h.2, fun h => ⟨hx, sub_nonneg.1 h⟩⟩
      transverse := fun x hx => hc.surjective_bent_middle hf hreg (le_antisymm hx.1.2 hx.2.2)
        hx.1.1.2 } (he.of_homeomorph j.symm) (hw.of_homeomorph i)

end IsEdgeCollar

variable [T2Space N] [SigmaCompactSpace N]

/-- A function transversal to the edge, soft signed, is constant along the orbits of a collar. -/
theorem exists_isEdgeCollar (C : Piece N) {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (htr : ∀ x ∈ C.edge, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, f y)) x)) :
    ∃ (k : ℝ) (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (T : ℝ), 0 < k ∧
      IsEdgeCollar C (fun x => softSign (k * f x)) Φ X T := by
  have hh := C.isCompactSide.contMDiff
  obtain ⟨P, k, hk, hPh, hPs, -⟩ := exists_piece_of_transverse C.isCompactSide C.isConnected hf htr
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.sign := P.contMDiff_sign
  obtain ⟨Φ, X, V, hΦ, hV, hEV, hX, hX0⟩ := exists_crossing_flow hh hs C.isCompact_edge
    (isClosed_le hs.continuous.abs continuous_const : IsClosed {x | |P.sign x| ≤ 1})
    (fun x hx => C.isCompactSide.regular x hx) fun x hx => hPh ▸ P.transverse x (hPh ▸ hx.1) hx.2
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => softSign (k * f x) :=
    contDiff_softSign.contMDiff.comp (contMDiff_const.mul hf)
  have hF0 : ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => softSign (k * f x)) y (X y) = (0 : ℝ) := by
    intro y hy
    rw [show (fun x => softSign (k * f x)) = fun x => softSign (P.sign x) by rw [hPs]]
    have hd := ((hasDerivAt_softSign (P.sign y)).hasFDerivAt.hasMFDerivAt.comp y
      (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (X y)) hd).trans ?_
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (X y)) *
      deriv smoothTransition ((P.sign y + 1) / 2) = 0
    rcases le_or_gt |P.sign y| 1 with h | h
    · rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (X y)) = 0 from hX0 y hy h, zero_mul]
    · rw [deriv_smoothTransition_eq_zero, mul_zero]
      rcases lt_abs.1 h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  obtain ⟨V₁, ε, hV₁, hEV₁, hε, hlin⟩ := exists_radius_flow hΦ hh C.isCompact_edge hV hEV hX
  obtain ⟨a, ha, hle⟩ := (C.isCompact_side.diff hV₁).exists_forall_le' (f := C.height)
    C.continuous_height.continuousOn (a := 0)
    fun x hx => hx.1.lt_of_ne fun h => hx.2 (hEV₁ h.symm)
  refine ⟨k, Φ, X, min ε (a / 2), hk, hΦ, lt_min hε (half_pos ha), fun x hx hxT => ?_,
    fun x hx t ht => ?_, fun x hx t ht => ?_⟩
  · have hxV : x ∈ V₁ := by
      by_contra h
      linarith [hle x ⟨hx, h⟩, min_le_right ε (a / 2)]
    have := (hlin x hxV (-C.height x) (by
      rw [abs_neg, abs_of_nonneg hx]
      exact hxT.trans (min_le_left _ _))).2
    rwa [add_neg_cancel] at this
  · rw [(hlin x (hEV₁ hx) t (ht.trans (min_le_left _ _))).2, show C.height x = 0 from hx, zero_add]
  · have := hΦ.apply_eq_add_mul hF (c := 0) (τ := t) (x := x) fun r hr => hF0 _ (hlin x (hEV₁ hx) r
      (((abs_le_abs_of_mem_uIcc_zero hr).trans ht).trans (min_le_left _ _))).1
    simpa using this

end FurtherTheorems.ZeroSurgery
