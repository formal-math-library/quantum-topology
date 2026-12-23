/-
The relations between classes of dotted surfaces as equations.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Stack

/-!
# Equations between classes of dotted surfaces

The relations of Bar-Natan, read as equations between the classes of dotted surfaces, and the
surface that an isotopy makes of a given one.

## Main definitions

* `FurtherNotions.AnnularCobordism.DottedSurface.move`: a dotted surface moved by an isotopy.

## Main results

* `FurtherNotions.AnnularCobordism.cls_move`: it has the same class.
* `FurtherNotions.AnnularCobordism.cls_eq_add_of_neck`: a neck is cut.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-! ### The relations -/

/-- Dotted surfaces that are carried to each other, with their dots, by an isotopy of the slab have
the same class. -/
theorem cls_eq_of_isotopy {W W' : DottedSurface C D} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΘ : IsSupportedFamily (slab M) Θ) (hW : Θ 1 '' W.carrier = W'.carrier)
    (hP : Θ 1 '' W.dots = W'.dots) : cls k W = cls k W' := by
  simpa [sub_eq_zero] using linearCombination_cls_eq_zero (k := k) (.isotopy W W' Θ hΘ hW hP)

/-- A dot moves freely on its component. -/
theorem cls_eq_of_joinedIn {W W' : DottedSurface C D} {P : Set (ℂ × ℝ)} {p q : ℂ × ℝ}
    (h : W.carrier = W'.carrier) (hpq : JoinedIn W.carrier p q) (hp : p ∉ P) (hq : q ∉ P)
    (hW : W.dots = insert p P) (hW' : W'.dots = insert q P) : cls k W = cls k W' := by
  simpa [sub_eq_zero] using
    linearCombination_cls_eq_zero (k := k) (.dot W W' P p q h hpq hp hq hW hW')

/-- Two dots on one component give `0`. -/
theorem cls_eq_zero_of_joinedIn {W : DottedSurface C D} {p q : ℂ × ℝ} (hp : p ∈ W.dots)
    (hq : q ∈ W.dots) (hne : p ≠ q) (hpq : JoinedIn W.carrier p q) : cls k W = 0 := by
  simpa using linearCombination_cls_eq_zero (k := k) (.twoDots W p q hp hq hne hpq)

/-- **Neck cutting.** -/
theorem cls_eq_add_of_neck {W W₁ W₂ : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {p q : ℂ × ℝ} (hp : 0 < p.2) (hq : q.2 < 0)
    (hW : W.LooksLike e neck ∅) (hW₁ : W₁.LooksLike e caps {p}) (hW₂ : W₂.LooksLike e caps {q})
    (h₁ : W.AgreeOff e W₁) (h₂ : W.AgreeOff e W₂) : cls k W = cls k W₁ + cls k W₂ := by
  have := linearCombination_cls_eq_zero (k := k)
    (.neck W W₁ W₂ e he p q hp hq hW hW₁ hW₂ h₁ h₂)
  simpa [sub_sub, sub_eq_zero] using this

/-- A sphere that bounds a ball off the rest of the surface gives `0`. -/
theorem cls_eq_zero_of_sphere {W : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) (hW : W.LooksLike e sphere ∅) : cls k W = 0 := by
  simpa using linearCombination_cls_eq_zero (k := k) (.sphere W e he hW)

/-- A sphere with one dot that bounds a ball off the rest of the surface may be left out. -/
theorem cls_eq_of_dottedSphere {W W' : DottedSurface C D} {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsWindow (slab M) e) {p : ℂ × ℝ} (hW : W.LooksLike e sphere {p})
    (hW' : W'.LooksLike e ∅ ∅) (h : W.AgreeOff e W') : cls k W = cls k W' := by
  simpa [sub_eq_zero] using
    linearCombination_cls_eq_zero (k := k) (.dottedSphere W W' e he p hW hW' h)

/-! ### Moving a surface -/

/-- The image of a smooth surface under a stage of a supported family is a smooth surface. -/
theorem IsSurfaceAt.image_of_isSupportedFamily {W O : Set (ℂ × ℝ)} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΘ : IsSupportedFamily O Θ) (t : ℝ) {p : ℂ × ℝ} (h : IsSurfaceAt W p) :
    IsSurfaceAt (Θ t '' W) (Θ t p) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have e : Θ t '' W = Θ' t ⁻¹' W :=
    congrFun (image_eq_preimage_of_inverse (fun q => (hinv t q).1) fun q => (hinv t q).2) W
  rw [e]
  refine IsSurfaceAt.preimage ?_ isOpen_univ (mem_univ _) (hΘ'.contDiff t).contDiffOn
    (hΘ'.bijective_fderiv t _).2
  rwa [(hinv t p).1]

/-- The dotted surface at the end of an isotopy. -/
def DottedSurface.move (W : DottedSurface C D) {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΘ : IsSupportedFamily (slab M) Θ) : DottedSurface C D where
  carrier := Θ 1 '' W.carrier
  dots := Θ 1 '' W.dots
  isClosed := by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    rw [image_eq_preimage_of_inverse (fun q => (hinv 1 q).1) fun q => (hinv 1 q).2]
    exact W.isClosed.preimage (hΘ'.contDiff 1).continuous
  isSurfaceAt := by
    rintro _ ⟨p, hp, rfl⟩
    exact (W.isSurfaceAt p hp).image_of_isSupportedFamily hΘ 1
  exists_isCompact := by
    obtain ⟨K, hK, hKM, hW⟩ := W.exists_isCompact
    obtain ⟨-, -, -, L, hL, hLM, hid⟩ := id hΘ
    have hmem : ∀ p ∈ L, Θ 1 p ∈ L := fun p hp => by
      by_contra h
      have e : Θ 1 p = p := (hΘ.bijective 1).1 (hid 1 _ h)
      exact h (e.symm ▸ hp)
    refine ⟨K ∪ Prod.fst '' L, hK.union (hL.image continuous_fst),
      union_subset hKM (image_subset_iff.2 fun p hp => (hLM hp).1), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpL : p ∈ L
    · exact ⟨Or.inr ⟨_, hmem p hpL, rfl⟩, mem_univ _⟩
    · rw [hid 1 p hpL]
      exact ⟨Or.inl (hW hp).1, mem_univ _⟩
  exists_collar := by
    obtain ⟨ε, hε, hcol⟩ := W.exists_collar
    obtain ⟨-, -, -, L, hL, hLM, hid⟩ := id hΘ
    obtain ⟨δ, hδ, hLδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ L, δ ≤ p.2 ∧ p.2 ≤ 1 - δ := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      obtain ⟨a, ha, ha'⟩ := hL.exists_isMinOn hne continuous_snd.continuousOn
      obtain ⟨b, hb, hb'⟩ := hL.exists_isMaxOn hne continuous_snd.continuousOn
      exact ⟨min a.2 (1 - b.2), lt_min (hLM ha).2.1 (sub_pos.2 (hLM hb).2.2), fun p hp =>
        ⟨(min_le_left _ _).trans (ha' hp), by
          have h1 : p.2 ≤ b.2 := hb' hp
          linarith [min_le_right a.2 (1 - b.2)]⟩⟩
    have hfix : ∀ p ∉ L, (p ∈ Θ 1 '' W.carrier ↔ p ∈ W.carrier) := fun p hp => by
      conv_lhs => rw [← hid 1 p hp]
      exact (hΘ.bijective 1).1.mem_set_image
    refine ⟨min ε δ, lt_min hε hδ, fun z t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [hfix (z, t) fun h => ?_]
      · exact (hcol z t).1 (ht.trans_le (min_le_left _ _))
      · have := (hLδ _ h).1
        linarith [min_le_right ε δ]
    · rw [hfix (z, t) fun h => ?_]
      · exact (hcol z t).2 (by linarith [min_le_left ε δ])
      · have := (hLδ _ h).2
        linarith [min_le_right ε δ]
  finite_dots := W.finite_dots.image _
  dots_subset := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem _ (W.dots_subset hp).1, mem_univ _,
      (hΘ.mapsTo 1 (W.dots_subset_slab hp)).2⟩

/-- A dotted surface has the same class at the end of an isotopy. -/
theorem cls_move (W : DottedSurface C D) {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (hΘ : IsSupportedFamily (slab M) Θ) : cls k (W.move hΘ) = cls k W :=
  (cls_eq_of_isotopy hΘ rfl rfl).symm

end FurtherNotions.AnnularCobordism
