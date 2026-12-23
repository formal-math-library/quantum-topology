/-
Exactness over the group ring for triangulations of hyperbolic ideal gluings.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Interior
import Canon.Lemmas.Triangulation.UniversalChains.Exactness
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# Triangulations of ideal gluings with a hyperbolic interior

The space of an ideal gluing is a retract of its interior, along the normalised squares of the
coordinates cut back at the truncation triangles. If the interior carries a complete hyperbolic
structure, it is covered by the upper half space, which is convex, so the chains of the universal
covering of every triangulation of the space are exact.

* `TuraevViro.IdealDeveloping.unroot`: the left inverse of the map into the interior.
* `TuraevViro.IdealDeveloping.isAugmentedExact_universalBoundary`: exactness.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

/-- The squares of coordinates cut back so that none exceeds twice the sum of the others. -/
def cutSquare (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  min (x a ^ 2) (2 * ((∑ b, x b ^ 2) - x a ^ 2))

/-- The normalised cut squares. -/
def unrootPoint (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  cutSquare x a / ∑ b, cutSquare x b

theorem cutSquare_nonneg (x : Fin 4 → ℝ) (a : Fin 4) : 0 ≤ cutSquare x a :=
  le_min (sq_nonneg _) (mul_nonneg zero_le_two (sub_nonneg.2
    (Finset.single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))))

theorem cutSquare_comp (x : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) (a : Fin 4) :
    cutSquare (x ∘ π.symm) a = cutSquare x (π.symm a) := by
  simp only [cutSquare, Function.comp_apply]
  rw [Equiv.sum_comp π.symm fun b => x b ^ 2]

/-- On a point of the open tetrahedron some cut square is positive. -/
theorem sum_cutSquare_pos {x : Fin 4 → ℝ} (hx : x ∈ openTruncated) : 0 < ∑ b, cutSquare x b := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => cutSquare_nonneg x b) fun h0 => ?_
  have hz : ∀ b, cutSquare x b = 0 := fun b =>
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => cutSquare_nonneg x b).1 h0.symm b
      (Finset.mem_univ b)
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using hx.1.2
  have ha' : 2 * ((∑ b, x b ^ 2) - x a ^ 2) = 0 := by
    rcases min_choice (x a ^ 2) (2 * ((∑ b, x b ^ 2) - x a ^ 2)) with h | h
    · exact absurd ((h.symm.trans (hz a))) (pow_ne_zero 2 ha)
    · exact h.symm.trans (hz a)
  have hrest : ∀ b, b ≠ a → x b = 0 := fun b hb => by
    have hsum : ∑ c ∈ Finset.univ.erase a, x c ^ 2 = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun c _ => sq_nonneg _).1 hsum b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩))
  have h1 := hx.1.2
  rw [Finset.sum_eq_single a (fun b _ hb => hrest b hb)
    (fun h => absurd (Finset.mem_univ a) h)] at h1
  linarith [hx.2 a]

theorem unrootPoint_mem {x : Fin 4 → ℝ} (hx : x ∈ openTruncated) :
    unrootPoint x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, unrootPoint x a ≤ 2 / 3 := by
  have hs := sum_cutSquare_pos hx
  refine ⟨⟨fun a => div_nonneg (cutSquare_nonneg x a) hs.le, ?_⟩, fun a => ?_⟩
  · simp only [unrootPoint, ← Finset.sum_div]
    exact div_self hs.ne'
  rw [unrootPoint, div_le_iff₀ hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h2 : cutSquare x a ≤ 2 * ∑ b ∈ Finset.univ.erase a, cutSquare x b := by
    have hl : cutSquare x a ≤ x a ^ 2 := min_le_left _ _
    have hr : cutSquare x a ≤ 2 * ((∑ b, x b ^ 2) - x a ^ 2) := min_le_right _ _
    by_cases h : ∃ b ∈ Finset.univ.erase a, cutSquare x b ≠ x b ^ 2
    · obtain ⟨b, hb, hne⟩ := h
      have hb' : cutSquare x b = 2 * ((∑ c, x c ^ 2) - x b ^ 2) :=
        (min_choice _ _).resolve_left hne
      have hab : x a ^ 2 ≤ (∑ c, x c ^ 2) - x b ^ 2 := by
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ b)]
        exact Finset.single_le_sum (f := fun c => x c ^ 2) (fun c _ => sq_nonneg _)
          (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hb).1.symm, Finset.mem_univ a⟩)
      have := Finset.single_le_sum (f := cutSquare x) (fun c _ => cutSquare_nonneg x c) hb
      linarith [sq_nonneg (x a)]
    · push Not at h
      rw [Finset.sum_congr rfl h, Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      exact hr
  linarith

/-- The normalised cut squares undo the normalised square roots. -/
theorem unrootPoint_rootPoint {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hle : ∀ a, x a ≤ 2 / 3) : unrootPoint (rootPoint x) = x := by
  set N := ∑ b, √(x b)
  have hN : N ≠ 0 := (sum_sqrt_pos hx).ne'
  have hsq : ∀ b, rootPoint x b ^ 2 = x b / N ^ 2 := fun b => by
    rw [rootPoint, div_pow, Real.sq_sqrt (hx.1 b)]
  have hcut : ∀ b, cutSquare (rootPoint x) b = x b / N ^ 2 := fun b => by
    simp only [cutSquare, hsq, ← Finset.sum_div, hx.2]
    refine min_eq_left ?_
    rw [← sub_div, ← mul_div_assoc]
    gcongr
    linarith [hle b]
  funext a
  simp only [unrootPoint, hcut, ← Finset.sum_div, hx.2]
  field_simp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)

/-- The point of the space over the normalised cut squares of a point of an open tetrahedron. -/
def unrootSpacePoint (t : T.Tet) (x : OpenTruncated) : M :=
  T.homeo (Quot.mk _ ⟨t, ⟨unrootPoint x.1, (unrootPoint_mem x.2).1,
    fun a _ => (unrootPoint_mem x.2).2 a⟩⟩)

/-- The gluings respect the normalised cut squares. -/
theorem unrootSpacePoint_eq {p q : T.Tet × OpenTruncated}
    (h : Relation.EqvGen (OpenStep T) p q) :
    unrootSpacePoint p.1 p.2 = unrootSpacePoint q.1 q.2 := by
  induction h with
  | rel p q h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    refine congrArg T.homeo (Quot.sound ⟨f, h1, ?_, h3, funext fun a => ?_⟩)
    · simp only [unrootPoint, cutSquare, h2]
      rw [min_eq_left]
      · simp
      · have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => sq_nonneg (p.2.1 b)
        simpa using this
    · have hq : q.2.1 = p.2.1 ∘ (T.perm f).symm := congrArg Subtype.val h4
      simp only [Function.comp_apply, unrootPoint, hq, cutSquare_comp]
      rw [Equiv.sum_comp (T.perm f).symm (cutSquare p.2.1)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The map of the interior onto the space by normalised cut squares. -/
def unrootFun (y : InteriorSpace T) : M :=
  unrootSpacePoint (exists_interiorPoint_eq hI y).choose
    (exists_interiorPoint_eq hI y).choose_spec.choose

theorem unrootFun_interiorPoint (t : T.Tet) (x : OpenTruncated) :
    unrootFun hI (interiorPoint hI t x) = unrootSpacePoint t x :=
  unrootSpacePoint_eq (p := (_, _)) (q := (t, x))
    ((interiorPoint_eq_iff hI).1 (exists_interiorPoint_eq hI _).choose_spec.choose_spec)

/-- The continuous left inverse of the map into the interior. -/
def unroot : C(InteriorSpace T, M) := ⟨unrootFun hI, by
  refine continuous_def.2 fun U hU => (isOpen_iff_interiorPoint hI).2 fun t => ?_
  refine (congrArg IsOpen (Set.ext fun x => ?_)).mpr
    (hU.preimage (f := unrootSpacePoint (T := T) t) ?_)
  · simp only [mem_preimage, unrootFun_interiorPoint]
  · refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      (Continuous.subtype_mk (continuous_pi fun a => ?_) _)))
    have hx : ∀ b, Continuous fun x : OpenTruncated => x.1 b :=
      fun b => (continuous_apply b).comp continuous_subtype_val
    have hc : ∀ b, Continuous fun x : OpenTruncated => cutSquare x.1 b := fun b =>
      ((hx b).pow 2).min (continuous_const.mul
        ((continuous_finsetSum _ fun c _ => (hx c).pow 2).sub ((hx b).pow 2)))
    exact (hc a).div (continuous_finsetSum _ fun b _ => hc b)
      fun x => (sum_cutSquare_pos x.2).ne'⟩

/-- **The space is a retract of its interior.** -/
theorem unroot_retract (y : M) : unroot hI (retract hI y) = y := by
  obtain ⟨⟨t, p⟩, rfl⟩ := (isQuotientMap_homeo_mk T).surjective y
  have h := rootMix_mem p.2.1 (fun a => p.2.2 a (hI t a)) 1
  have hx : (retract hI (T.homeo (Quot.mk _ ⟨t, p⟩))) =
      interiorPoint hI t ⟨rootMix 1 p.1, h.1, h.2.2 (Or.inl one_pos)⟩ :=
    Subtype.ext (deform_mk hI 1 t p)
  rw [hx]
  refine (unrootFun_interiorPoint hI t _).trans
    (congrArg T.homeo (congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))))
  have h1 : rootMix 1 p.1 = rootPoint p.1 := funext fun a => by simp [rootMix]
  exact (congrArg unrootPoint h1).trans (unrootPoint_rootPoint p.2.1 fun a => p.2.2 a (hI t a))

include hI in
/-- **Exactness for a hyperbolic ideal gluing.** -/
theorem isAugmentedExact_universalBoundary (S : Hyperbolic.CompleteStructure (InteriorSpace T))
    (K : TriangulationB M) {x₀ : M} (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    Torsion.IsAugmentedExact (TriangulationB.augmentation x₀) (K.universalBoundary γ) := by
  have hcov := S.proj_isQuotientCoveringMap.isCoveringMap
  let e := Hyperbolic.UpperHalfSpace.homeomorphSubtype
  obtain ⟨q, hq⟩ := S.proj_isQuotientCoveringMap.surjective (retract hI x₀)
  refine K.isAugmentedExact_universalBoundary γ (C := {q : ℂ × ℝ | 0 < q.2})
    (convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0)
    (p := ⟨S.proj ∘ e.symm, hcov.continuous.comp e.symm.continuous⟩)
    (hcov.comp_homeomorph e.symm) (retract hI) (unroot hI) (unroot_retract hI) (e q) ?_
  show S.proj (e.symm (e q)) = _
  rw [e.symm_apply_apply, hq]

end TuraevViro.IdealDeveloping
