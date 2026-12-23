/-
The deep parts of the cusps of a complete hyperbolic structure.
-/
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.CuspTorus

/-!
# Deep parts of cusps

Let `m i`, `l i` be generators of the cusps of a complete hyperbolic structure `S` on `X`, in
coordinates `g i`. The deep part of height `T` of the `i`-th cusp is the image in `X` of the
points above height `T` of the coordinate `g i`.

## Main definitions

* `Hyperbolic.CompleteStructure.IsCuspCoordinates`: coordinates of the cusps of a basis.
* `Hyperbolic.CompleteStructure.deepCusp`: the deep part of a cusp.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspBasis.exists_isCuspCoordinates`: coordinates exist.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.disjoint_deepCusp`: different cusps are disjoint.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_forall_disjoint_deepCusp`: deep parts
  leave every compact set.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.isCompact_compl_iUnion_deepCusp`: outside the
  deep parts the space is compact.
-/

noncomputable section

open Set Matrix

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}

/-- Coordinates `g i` of the cusps with generators `m i`, `l i`: these act as the translations by
the independent vectors `a i`, `b i`, the horoballs of height one are precisely invariant, and
their translates cover everything but a compact set. -/
structure IsCuspCoordinates (m l : Fin k → S.Γ) (g : Fin k → SpecialLinearGroup (Fin 2) ℂ)
    (a b : Fin k → ℂ) : Prop where
  /-- The translation vectors of each cusp are independent. -/
  linearIndependent : ∀ i, LinearIndependent ℝ ![a i, b i]
  /-- The meridian is the translation by `a i`. -/
  shift_meridian : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
    g i • UpperHalfSpace.shift (a i) p
  /-- The longitude is the translation by `b i`. -/
  shift_longitude : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
    g i • UpperHalfSpace.shift (b i) p
  /-- The horoballs are precisely invariant. -/
  eq_of_nonempty : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
    i = j ∧ γ ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  /-- The translates of a compact set and of the horoballs cover. -/
  exists_cover : ∃ K : Set UpperHalfSpace, IsCompact K ∧
    ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)

/-- The image in the quotient of the points above height `T` of the coordinate `g`. -/
def deepCusp (g : SpecialLinearGroup (Fin 2) ℂ) (T : ℝ) : Set X :=
  S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t})

variable {S} {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}

/-- A basis of the cusps has coordinates. -/
theorem IsCuspBasis.exists_isCuspCoordinates (h : S.IsCuspBasis m l) :
    ∃ g a b, S.IsCuspCoordinates m l g a b := by
  obtain ⟨g, a, b, hli, hm, hl, hprec, hcov⟩ := h
  exact ⟨g, a, b, hli, hm, hl, hprec, hcov⟩

/-- Deep parts decrease with the height. -/
theorem deepCusp_subset_deepCusp (g : SpecialLinearGroup (Fin 2) ℂ) {T T' : ℝ} (h : T ≤ T') :
    S.deepCusp g T' ⊆ S.deepCusp g T :=
  image_mono (image_mono fun _ hp => h.trans_lt hp)

/-- Deep parts are open. -/
theorem isOpen_deepCusp (g : SpecialLinearGroup (Fin 2) ℂ) (T : ℝ) : IsOpen (S.deepCusp g T) :=
  S.proj_isOpenMap _ ((moebius g).toHomeomorph.isOpenMap _
    (isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords)))

/-- Deep parts are preconnected. -/
theorem isPreconnected_deepCusp (g : SpecialLinearGroup (Fin 2) ℂ) {T : ℝ} (hT : 0 ≤ T) :
    IsPreconnected (S.deepCusp g T) :=
  (isPreconnected_image_smul_setOf_lt_t g hT).image _ S.proj_continuous.continuousOn

namespace IsCuspCoordinates

/-- An element that maps a point above height one of one coordinate to such a point of another
fixes the cusp. -/
theorem eq_of_apply_eq (h : S.IsCuspCoordinates m l g a b) {i j : Fin k}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {p q : UpperHalfSpace} (hp : 1 < p.t)
    (hq : 1 < q.t) (he : γ (g i • p) = g j • q) :
    i = j ∧ γ ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
  h.eq_of_nonempty i j γ hγ ⟨g j • q, ⟨g i • p, ⟨p, hp, rfl⟩, he⟩, ⟨q, hq, rfl⟩⟩

/-- Deep parts of different cusps are disjoint. -/
theorem disjoint_deepCusp (h : S.IsCuspCoordinates m l g a b) {i j : Fin k} (hij : i ≠ j)
    {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') :
    Disjoint (S.deepCusp (g i) T) (S.deepCusp (g j) T') := by
  rw [disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hqp⟩
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact hij (h.eq_of_apply_eq hγ (hT.trans_lt hp) (hT'.trans_lt hq) hγp).1

/-- Deep parts leave every compact set. -/
theorem exists_forall_disjoint_deepCusp (h : S.IsCuspCoordinates m l g a b) {C : Set X}
    (hC : IsCompact C) : ∃ T : ℝ, 1 ≤ T ∧ ∀ i, Disjoint (S.deepCusp (g i) T) C := by
  obtain ⟨K, hK, hCK⟩ := S.exists_isCompact_subset_proj_image hC
  choose T hT1 hT using fun i =>
    S.exists_forall_lt_t_apply_notMem (by simpa using (h.linearIndependent i).ne_zero 0)
      (h.shift_meridian i) hK
  obtain ⟨B, hB⟩ := (finite_range T).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun i => disjoint_left.2 ?_⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hpC
  obtain ⟨q, hq, hqp⟩ := hCK hpC
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact hT i p (((hB ⟨i, rfl⟩).trans (le_max_right _ _)).trans_lt hp) γ hγ (hγp ▸ hq)

/-- Outside the deep parts of a given height the space is compact. -/
theorem isCompact_compl_iUnion_deepCusp (h : S.IsCuspCoordinates m l g a b) (T : ℝ) :
    IsCompact (⋃ i, S.deepCusp (g i) T)ᶜ := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  set box : Fin k → Set UpperHalfSpace := fun i =>
    range fun x : Metric.closedBall (0 : ℂ) (‖a i‖ + ‖b i‖) × Icc (1 : ℝ) T =>
      g i • UpperHalfSpace.mk (x.1 : ℂ) x.2 (one_pos.trans_le x.2.2.1) with hbox
  have hbc : ∀ i, IsCompact (box i) := fun i => by
    have : CompactSpace (Metric.closedBall (0 : ℂ) (‖a i‖ + ‖b i‖)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact isCompact_range ((continuous_const_smul (g i)).comp
      (Continuous.subtype_mk (by fun_prop) _))
  refine ((hK.union (isCompact_iUnion hbc)).image S.proj_continuous).of_isClosed_subset
    (isOpen_iUnion fun i => S.isOpen_deepCusp (g i) T).isClosed_compl fun x hx => ?_
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨γ, hγ, hp⟩ := hcov p
  rw [← S.proj_apply_of_mem hγ p] at hx ⊢
  rcases hp with hp | hp
  · exact ⟨_, Or.inl hp, rfl⟩
  · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
    have hq1 : 1 ≤ q.t := le_of_lt hq
    have hqT : q.t ≤ T := by
      by_contra hlt
      exact hx (mem_iUnion.2 ⟨i, _, ⟨q, lt_of_not_ge hlt, rfl⟩, congrArg S.proj hqp⟩)
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (h.linearIndependent i) q.z
    have hmem : (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
        (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y) ∈ S.Γ :=
      S.Γ.mul_mem (S.Γ.zpow_mem (m i).2 _) (S.Γ.zpow_mem (l i).2 _)
    rw [← hqp, ← S.proj_apply_of_mem hmem (g i • q),
      zpow_mul_zpow_apply_smul (h.shift_meridian i) (h.shift_longitude i)]
    refine ⟨_, Or.inr (mem_iUnion.2 ⟨i, ⟨⟨q.z + (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i), ?_⟩,
      q.t, hq1, hqT⟩, rfl⟩), rfl⟩
    rw [mem_closedBall_zero_iff]
    refine le_trans (le_of_eq ?_) hxy
    congr 1
    push_cast
    ring

end IsCuspCoordinates

end CompleteStructure

end Hyperbolic
