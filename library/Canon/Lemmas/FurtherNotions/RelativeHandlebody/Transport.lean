/-
Diffeomorphisms of front boundaries induced by diffeomorphisms of front boundaries with fewer
1-handles.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point

/-!
# Transport along diffeomorphisms of a front boundary

Let the regions `R` and `R'` arise from `R₀` and `R₀'` by attaching more 1-handles.  A
diffeomorphism of the front boundaries of `R₀` and `R₀'` that carries the feet of the new 1-handles
of `R` to those of `R'` induces a diffeomorphism of the front boundaries of `R` and `R'`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.Sends g p q`: the diffeomorphism `g` carries the point drawn
  as `p` to the point drawn as `q`.
* `FurtherNotions.RelativeHandlebody.Region.IsMatching g R R'`: the diffeomorphism `g` respects the
  identifications of `R` and `R'`.
* `FurtherNotions.RelativeHandlebody.Region.IsMatching.map`: the induced map of front boundaries.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsMatching.contMDiff_map_family`: the maps induced by a
  smooth family of diffeomorphisms form a smooth family.
* `FurtherNotions.RelativeHandlebody.Region.isMatching`: a diffeomorphism that carries feet to feet
  carries identifications to identifications.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R₀ R₀' R R' : Region}

/-- A point in the collar of a foot lies outside the feet. -/
theorem apply_mem_outside {φ : AttachingMap} (hφ : φ ∈ R.feet) {b : Bool} {v : Space}
    (hv : v ∈ shell) (h : φ b v ∈ R.carrier) : φ b v ∈ R.outside := by
  refine ⟨h, fun h => ?_⟩
  simp only [mem_iUnion] at h
  obtain ⟨ψ, hψ, c, w, hw, e⟩ := h
  obtain ⟨-, -, rfl⟩ := R.isFeet.injective ψ hψ φ hφ c b w
    (closedBall_subset_closedBall (by norm_num) hw) v (mem_closedBall_of_mem_shell hv) e
  exact hv.1.not_ge (mem_closedBall_zero_iff.1 hw)

/-- The diffeomorphism `g` of front boundaries carries the point drawn as `p` to the point drawn as
`q`. -/
def Sends (g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front) (p q : Space) : Prop :=
  ∃ (hp : p ∈ R₀.outside) (hq : q ∈ R₀'.outside), g (R₀.toFront ⟨p, hp⟩) = R₀'.toFront ⟨q, hq⟩

variable {g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front} {p p' q q' : Space}

/-- The inverse diffeomorphism carries the points back. -/
theorem sends_symm_iff : Sends g.symm q p ↔ Sends g p q := by
  refine ⟨fun ⟨hq, hp, h⟩ => ⟨hp, hq, ?_⟩, fun ⟨hp, hq, h⟩ => ⟨hq, hp, ?_⟩⟩ <;> rw [← h] <;> simp

/-- Every point outside the feet is carried to some point. -/
theorem exists_sends (hp : p ∈ R₀.outside) : ∃ q, Sends g p q := by
  obtain ⟨q, hq⟩ := R₀'.surjective_toFront (g (R₀.toFront ⟨p, hp⟩))
  exact ⟨q, hp, q.2, hq.symm⟩

/-- Points are identified when their images are. -/
theorem Sends.rel_iff (h : Sends g p q) (h' : Sends g p' q') : R₀.Rel p p' ↔ R₀'.Rel q q' := by
  obtain ⟨hp, hq, h⟩ := h
  obtain ⟨hp', hq', h'⟩ := h'
  have e1 := toFront_eq_toFront_iff (p := ⟨p, hp⟩) (q := ⟨p', hp'⟩)
  have e2 := toFront_eq_toFront_iff (p := ⟨q, hq⟩) (q := ⟨q', hq'⟩)
  rw [← e1, ← e2, ← h, ← h', EmbeddingLike.apply_eq_iff_eq]

/-- The regions `R` and `R'` have more 1-handles than `R₀` and `R₀'`, and the diffeomorphism `g` of
the front boundaries of `R₀` and `R₀'` carries the points outside the feet of `R` and their
identifications to those of `R'`. -/
structure IsMatching (g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front) (R R' : Region) : Prop where
  outside_le_left : R.outside ≤ R₀.outside
  outside_le_right : R'.outside ≤ R₀'.outside
  mem_outside_iff : ∀ p q, Sends g p q → (p ∈ R.outside ↔ q ∈ R'.outside)
  rel_iff : ∀ p ∈ R.outside, ∀ p' ∈ R.outside, ∀ q q', Sends g p q → Sends g p' q' →
    (R.Rel p p' ↔ R'.Rel q q')

namespace IsMatching

variable (h : IsMatching g R R')

include h in
/-- The inverse diffeomorphism matches the regions the other way round. -/
theorem symm : IsMatching g.symm R' R where
  outside_le_left := h.outside_le_right
  outside_le_right := h.outside_le_left
  mem_outside_iff p q hpq := (h.mem_outside_iff q p (sends_symm_iff.1 hpq)).symm
  rel_iff p hp p' hp' q q' hq hq' := by
    rw [sends_symm_iff] at hq hq'
    exact (h.rel_iff q ((h.mem_outside_iff q p hq).2 hp) q' ((h.mem_outside_iff q' p' hq').2 hp')
      p p' hq hq').symm

include h in
/-- Every point outside the feet of `R` is carried to a point outside the feet of `R'`. -/
theorem exists_sends (p : R.outside) : ∃ q : R'.outside, Sends g p q := by
  obtain ⟨q, hq⟩ := Region.exists_sends (g := g) (h.outside_le_left p.2)
  exact ⟨⟨q, (h.mem_outside_iff p q hq).1 p.2⟩, hq⟩

/-- The map of front boundaries induced by `g`. -/
def map : R.Front → R'.Front :=
  Quotient.map (fun p => (h.exists_sends p).choose) fun p p' => (h.rel_iff p p.2 p' p'.2 _ _
    (h.exists_sends p).choose_spec (h.exists_sends p').choose_spec).1

/-- The induced map carries the point drawn as `p` to the point drawn as `q`. -/
theorem map_toFront {p : R.outside} {q : R'.outside} (hpq : Sends g p q) :
    h.map (R.toFront p) = R'.toFront q :=
  toFront_eq_toFront_iff.2 ((h.rel_iff p p.2 p p.2 _ _ (h.exists_sends p).choose_spec hpq).1
    (Or.inl rfl))

/-- The map induced by the inverse diffeomorphism is a left inverse. -/
theorem symm_map_map (x : R.Front) : h.symm.map (h.map x) = x := by
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  obtain ⟨q, hq⟩ := h.exists_sends p
  rw [h.map_toFront hq, h.symm.map_toFront (sends_symm_iff.2 hq)]

/-- The maps of front boundaries induced by a smooth family of diffeomorphisms form a smooth
family. -/
theorem contMDiff_map_family {ψ : ℝ → R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × R₀.Front => ψ z.1 z.2)
    (h : ∀ u, IsMatching (ψ u) R R') :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × R.Front => (h z.1).map z.2 := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hloc := hid.prodMap (isLocalDiffeomorph_toFront (R := R))
  refine (hloc.contMDiff_comp_iff (surjective_id.prodMap R.surjective_toFront)).1 ?_
  rintro ⟨u, p⟩
  obtain ⟨q, hq⟩ := (h u).exists_sends p
  let q₀ : R₀'.outside := ⟨q, (h u).outside_le_right q.2⟩
  have hq₀ := isLocalDiffeomorph_toFront (R := R₀') q₀
  let i : R.outside → R₀.outside := fun p => ⟨p, (h u).outside_le_left p.2⟩
  have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i := by
    refine ((Manifold.isLocalDiffeomorph_subtype_val R₀.outside).contMDiff_comp_iff_left ?_).1
      contMDiff_subtype_val
    exact continuous_subtype_val.subtype_mk _
  have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : ℝ × R.outside => ψ z.1 (R₀.toFront (i z.2))) (u, p) :=
    (hψ.comp (contMDiff_fst.prodMk
      ((isLocalDiffeomorph_toFront.contMDiff.comp hi).comp contMDiff_snd))).contMDiffAt
  have hF₀ : ψ u (R₀.toFront (i p)) = R₀'.toFront q₀ := hq.2.2
  have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (hq₀.localInverse ∘ fun z : ℝ × R.outside => ψ z.1 (R₀.toFront (i z.2))) (u, p) := by
    refine ContMDiffAt.comp _ ?_ hF
    rw [hF₀]
    exact hq₀.localInverse_contMDiffAt
  have hw₀ : hq₀.localInverse (ψ u (R₀.toFront (i p))) = q₀ := by
    rw [hF₀]
    exact hq₀.localInverse_left_inv hq₀.localInverse_mem_target
  have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (R'.point (R'.toFront q) ∘ Subtype.val ∘
      hq₀.localInverse ∘ fun z : ℝ × R.outside => ψ z.1 (R₀.toFront (i z.2))) (u, p) := by
    refine ContMDiffAt.comp _ ?_ (contMDiff_subtype_val.contMDiffAt.comp _ hw)
    simp only [comp_apply, hw₀]
    exact contMDiffAt_point q.2
  refine hG.congr_of_eventuallyEq ?_
  have hright : ∀ᶠ y in 𝓝 (ψ u (R₀.toFront (i p))), R₀'.toFront (hq₀.localInverse y) = y := by
    rw [hF₀]
    exact hq₀.localInverse_eventuallyEq_right
  filter_upwards [hF.continuousAt.eventually hright] with z hz
  have hs : Sends (ψ z.1) z.2 (hq₀.localInverse (ψ z.1 (R₀.toFront (i z.2))) : R₀'.outside) :=
    ⟨(i z.2).2, Subtype.coe_prop _, hz.symm⟩
  have hm := ((h z.1).mem_outside_iff _ _ hs).1 z.2.2
  exact ((h z.1).map_toFront (q := ⟨_, hm⟩) hs).trans (point_of_mem hm).symm

/-- The induced map is smooth. -/
theorem contMDiff_map : ContMDiff (𝓡 3) (𝓡 3) ∞ h.map :=
  (contMDiff_map_family (ψ := fun _ => g) (g.contMDiff.comp contMDiff_snd) fun _ => h).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The induced map is injective. -/
theorem injective_map : Injective h.map :=
  LeftInverse.injective h.symm_map_map

/-- The induced map has injective differentials. -/
theorem injective_mfderiv_map (x : R.Front) : Injective (mfderiv (𝓡 3) (𝓡 3) h.map x) :=
  injective_mfderiv_of_leftInverse (h.contMDiff_map.mdifferentiable (by simp) _)
    (h.symm.contMDiff_map.mdifferentiable (by simp) _) h.symm_map_map

/-- The image of a subset of the front boundary is drawn as the image of its drawing. -/
theorem mem_trace_image_iff {A : Set R.Front} (hpq : Sends g p q) :
    q ∈ R'.trace (h.map '' A) ↔ p ∈ R.trace A := by
  constructor
  · rintro ⟨hq, x, hx, hxq⟩
    have hp := (h.mem_outside_iff p q hpq).2 hq
    refine ⟨hp, ?_⟩
    rwa [← h.injective_map (hxq.trans (h.map_toFront (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hpq).symm)]
  · rintro ⟨hp, hpA⟩
    have hq := (h.mem_outside_iff p q hpq).1 hp
    exact ⟨hq, _, hpA, h.map_toFront (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) hpq⟩

/-- The image of a framed link in the front boundary. -/
def mapLink (L : FramedLink (𝓡 3) R.Front) : FramedLink (𝓡 3) R'.Front where
  carrier := h.map '' L
  exists_bands := L.exists_bands_image h.contMDiff_map h.injective_map.injOn
    (fun x _ => h.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint

end IsMatching

/-! ### Diffeomorphisms that carry feet to feet -/

/-- The diffeomorphism `g` carries the feet of the 1-handle `φ` to those of `φ'`, up to a linear
isometry of the ball; the two ends of the handle may be exchanged. -/
def SendsFeet (g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front) (φ φ' : AttachingMap) : Prop :=
  ∃ (e : Bool) (ρ : Space ≃ₗᵢ[ℝ] Space), ∀ b, ∀ v ∈ closedBall (0 : Space) 2,
    Sends g (φ b v) (φ' (xor b e) (ρ v))

variable {φ φ' : AttachingMap}

/-- The inverse diffeomorphism carries the feet back. -/
theorem SendsFeet.symm (h : SendsFeet g φ φ') : SendsFeet g.symm φ' φ := by
  obtain ⟨e, ρ, h⟩ := h
  refine ⟨e, ρ.symm, fun b v hv => sends_symm_iff.2 ?_⟩
  have := h (xor b e) (ρ.symm v) (by simpa using hv)
  simpa using this

/-- A point that is identified with a point in the foot of another 1-handle is equal to it. -/
theorem eq_of_rel (hR : R₀.feet ⊆ R.feet) (hφ : φ ∈ R.feet) (hφ₀ : φ ∉ R₀.feet) {b : Bool}
    {v : Space} (hv : v ∈ closedBall (0 : Space) 2) (h : R₀.Rel p (φ b v)) : p = φ b v := by
  obtain h | ⟨ψ, hψ, c, w, hw, -, e⟩ := h
  · exact h
  · obtain ⟨rfl, -⟩ := R.isFeet.injective φ hφ ψ (hR hψ) b (!c) v hv (invert w)
      (mem_closedBall_of_mem_shell (invert_mem_shell hw)) e
    exact absurd hψ hφ₀

/-- Linear isometries commute with the inversion. -/
theorem invert_map (ρ : Space ≃ₗᵢ[ℝ] Space) (v : Space) : invert (ρ v) = ρ (invert v) := by
  simp [invert, EuclideanGeometry.inversion]

/-- A handle whose feet are carried along is not a handle of `R₀`. -/
theorem SendsFeet.notMem (h : SendsFeet g φ φ') : φ ∉ R₀.feet := fun hφ => by
  obtain ⟨e, ρ, h⟩ := h
  obtain ⟨⟨-, h0⟩, -⟩ := h false 0 (mem_closedBall_self zero_le_two)
  exact h0 (mem_biUnion hφ (mem_iUnion.2 ⟨false, 0, mem_closedBall_self (by norm_num), rfl⟩))

/-- The only point that is carried to a given point of a foot is the corresponding one. -/
theorem SendsFeet.exists_eq (h : SendsFeet g φ φ') (hR : R₀.feet ⊆ R.feet) (hφ : φ ∈ R.feet) :
    ∃ (e : Bool) (ρ : Space ≃ₗᵢ[ℝ] Space), ∀ b, ∀ v ∈ closedBall (0 : Space) 2, ∀ p,
      Sends g p (φ' b v) → p = φ (xor b e) (ρ v) := by
  have hφ₀ := h.notMem
  obtain ⟨e, ρ, h⟩ := h
  refine ⟨e, ρ.symm, fun b v hv p hp => eq_of_rel hR hφ hφ₀ (by simpa using hv) ?_⟩
  have h1 := h (xor b e) (ρ.symm v) (by simpa using hv)
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, LinearIsometryEquiv.apply_symm_apply] at h1
  exact (hp.rel_iff h1).2 (Or.inl rfl)

section Feet

variable {K K' : Set AttachingMap} (hR : R.carrier = R₀.carrier) (hR' : R'.carrier = R₀'.carrier)
  (hK : R.feet = R₀.feet ∪ K) (hK' : R'.feet = R₀'.feet ∪ K')

include hR hK in
/-- With more handles there are fewer points outside the feet. -/
theorem outside_le : R.outside ≤ R₀.outside := by
  rintro p ⟨hp, hp'⟩
  refine ⟨hR ▸ hp, fun h => hp' ?_⟩
  rw [hK, biUnion_union]
  exact Or.inl h

include hR' hK hK' in
/-- Points outside the feet are carried to points outside the feet. -/
theorem mem_outside_of_sends (h : ∀ φ' ∈ K', ∃ φ ∈ K, SendsFeet g φ φ') (hp : p ∈ R.outside)
    (hpq : Sends g p q) : q ∈ R'.outside := by
  refine ⟨hR' ▸ hpq.2.1.1, fun hq => ?_⟩
  rw [hK', biUnion_union] at hq
  refine hq.elim hpq.2.1.2 fun hq => ?_
  simp only [mem_iUnion] at hq
  obtain ⟨φ', hφ', b, v, hv, rfl⟩ := hq
  obtain ⟨φ, hφ, h⟩ := h φ' hφ'
  have hφR : φ ∈ R.feet := hK.ge (Or.inr hφ)
  obtain ⟨e, ρ, h⟩ := h.exists_eq (hK.ge.trans' subset_union_left) hφR
  refine hp.2 (mem_biUnion hφR (mem_iUnion.2 ⟨xor b e, ρ v, by simpa using hv, ?_⟩))
  exact (h b v (closedBall_subset_closedBall (by norm_num) hv) p hpq).symm

include hK hK' in
/-- Points with identified images are identified. -/
theorem rel_of_sends (h : ∀ φ' ∈ K', ∃ φ ∈ K, SendsFeet g φ φ') (hpq : Sends g p q)
    (hpq' : Sends g p' q') (hq : R'.Rel q q') : R.Rel p p' := by
  have h0 : R₀'.Rel q q' → R.Rel p p' := fun hq => by
    refine ((hpq.rel_iff hpq').2 hq).imp id ?_
    rintro ⟨φ, hφ, h⟩
    exact ⟨φ, hK.ge (Or.inl hφ), h⟩
  obtain hq | ⟨φ', hφ', b, v, hv, rfl, rfl⟩ := hq
  · exact h0 (Or.inl hq)
  obtain hφ' | hφ' := hK'.le hφ'
  · exact h0 (Or.inr ⟨φ', hφ', b, v, hv, rfl, rfl⟩)
  obtain ⟨φ, hφ, h⟩ := h φ' hφ'
  have hφR : φ ∈ R.feet := hK.ge (Or.inr hφ)
  obtain ⟨e, ρ, h⟩ := h.exists_eq (hK.ge.trans' subset_union_left) hφR
  refine Or.inr ⟨φ, hφR, xor b e, ρ v, ?_, h b v (mem_closedBall_of_mem_shell hv) p hpq, ?_⟩
  · simpa [shell] using hv
  · rw [h (!b) _ (mem_closedBall_of_mem_shell (invert_mem_shell hv)) p' hpq', Bool.not_xor,
      invert_map]

include hR hR' hK hK' in
/-- A diffeomorphism that carries feet to feet carries identifications to identifications. -/
theorem isMatching (h : ∀ φ ∈ K, ∃ φ' ∈ K', SendsFeet g φ φ')
    (h' : ∀ φ' ∈ K', ∃ φ ∈ K, SendsFeet g φ φ') : IsMatching g R R' where
  outside_le_left := outside_le hR hK
  outside_le_right := outside_le hR' hK'
  mem_outside_iff _ _ hpq := ⟨fun hp => mem_outside_of_sends hR' hK hK' h' hp hpq, fun hq =>
    mem_outside_of_sends hR hK' hK (fun φ hφ => (h φ hφ).imp fun _ h => ⟨h.1, h.2.symm⟩) hq
      (sends_symm_iff.2 hpq)⟩
  rel_iff _ _ _ _ _ _ hq hq' := ⟨fun hp => rel_of_sends hK' hK
      (fun φ hφ => (h φ hφ).imp fun _ h => ⟨h.1, h.2.symm⟩) (sends_symm_iff.2 hq)
      (sends_symm_iff.2 hq') hp, rel_of_sends hK hK' h' hq hq'⟩

end Feet

end FurtherNotions.RelativeHandlebody.Region

end
