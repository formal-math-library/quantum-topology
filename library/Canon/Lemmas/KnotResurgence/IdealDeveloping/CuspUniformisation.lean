/-
The uniformisation of the cusp tori of a development.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspLabel
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspQuotient

/-!
# The uniformisation of a cusp torus

At a cusp placed at `∞` a point of a truncation triangle has a horizontal coordinate, the limit
of those of the developed points near it, well defined up to the translations of the group.  A
high horoball lies in the collar of the cusp, so every complex number is such a coordinate, and
only of one point of the torus.  So the torus is the plane modulo these translations, and each
truncation triangle lifts to a triangle similar to the link of its shape.

## Main results

* `TuraevViro.IdealDeveloping.IsDevelopment.exists_cuspUniformisation`: the uniformisation.
-/

noncomputable section

open Set Topology Complex
open Hyperbolic Hyperbolic.UpperHalfSpace
open UpperHalfSpace (edgeParameters)
open scoped OnePoint

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z} {S : CompleteStructure (InteriorSpace T)}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The horizontal coordinate of a point of a truncation triangle is continuous. -/
theorem continuousOn_horizontalPoint {t : T.Tet} {a : Fin 4} {c : ℝ} (hc : 0 < c)
    {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hU : linearOf f (F.vec t a) = c • nullVector ∞) :
    ContinuousOn (fun p => horizontalPoint (fun b => linearOf f (F.vec t b)) (triangleWeight p))
      (triangle (T.ideal t) a) := by
  have hw : ∀ b, ContinuousOn (fun p => triangleWeight p b) (triangle (T.ideal t) a) := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · exact continuousOn_const.congr fun p hp => triangleWeight_self hp
    · exact (continuous_apply b).continuousOn.div
        (continuousOn_const.sub (continuous_apply b).continuousOn)
        fun p hp => by have := triangle_le hp hb; linarith
  refine ContinuousOn.div ?_ ?_ fun p hp => ?_
  · exact continuousOn_finsetSum _ fun b _ =>
      (Complex.continuous_ofReal.comp_continuousOn (hw b)).mul continuousOn_const
  · exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_finsetSum _ fun b _ => (hw b).mul continuousOn_const)
  · exact_mod_cast (sum_triangleWeight_pos hc hU hp).ne'

/-- The coordinate of the corner at a vertex is the point of that vertex. -/
theorem horizontalPoint_corner {V : Fin 4 → Fin 4 → ℝ} {I : Fin 4 → Prop} {a b : Fin 4}
    {p : Fin 4 → ℝ} (hp : p ∈ triangle I a) (hb : b ≠ a) (hpb : p b = 1 / 3) :
    horizontalPoint V (triangleWeight p) = planeMoment (V b) / (planeWeight (V b) : ℂ) := by
  refine horizontalPoint_single ((triangleWeight_ne_zero_iff hp).2 ⟨by rw [hpb]; norm_num, hb⟩)
    fun d hd => ?_
  by_contra h
  obtain ⟨hd0, hda⟩ := (triangleWeight_ne_zero_iff hp).1 h
  have hle : p b + p d ≤ ∑ e ∈ Finset.univ.erase a, p e := by
    rw [← Finset.sum_pair hd.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, hb, hda])
      fun e _ _ => hp.1.1.1 e
  rw [triangle_sum hp, hpb] at hle
  exact hd0 (le_antisymm (by linarith) (hp.1.1.1 d))

/-- The uniformisation when a vertex of the cusp is at `∞`. -/
theorem IsDevelopment.exists_cuspUniformisation_aux (hD : IsDevelopment hI F S G)
    (hT : T.IsOrientedIdeal) {t₀ : T.Tet} {a₀ : Fin 4} {c : ℝ} (hc : 0 < c)
    (hU : linearOf (G t₀) (F.vec t₀ a₀) = c • nullVector ∞) :
    ∃ (Λ : AddSubgroup ℂ) (q : C(ℂ, ↥(T.cuspTorus (T.cuspAt t₀ a₀))))
      (P : T.Tet → Fin 4 → Fin 4 → ℂ) (Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ),
      DiscreteTopology Λ ∧ IsCoveringMap q ∧ Function.Surjective q ∧
      (∀ w w', q w = q w' ↔ w - w' ∈ Λ) ∧
      (∀ t a, T.cuspAt t a = T.cuspAt t₀ a₀ →
        ContinuousOn (Φ t a) {p | p ∈ truncatedTetrahedron (T.ideal t) ∧ p a = 2 / 3} ∧
        (∀ p : truncatedTetrahedron (T.ideal t), (p : Fin 4 → ℝ) a = 2 / 3 →
          (q (Φ t a p) : M) = T.homeo (Quot.mk _ ⟨t, p⟩)) ∧
        ∀ p : truncatedTetrahedron (T.ideal t), (p : Fin 4 → ℝ) a = 2 / 3 → ∀ b ≠ a,
          (p : Fin 4 → ℝ) b = 1 / 3 → Φ t a p = P t a b) ∧
      ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
        T.cuspAt t (π 0) = T.cuspAt t₀ a₀ →
          P t (π 0) (π 1) ≠ P t (π 0) (π 2) ∧
          P t (π 0) (π 3) - P t (π 0) (π 1) =
            edgeParameters (z t) (leadingEdge π).parameterIndex *
              (P t (π 0) (π 2) - P t (π 0) (π 1)) := by
  classical
  set h := T.cuspAt t₀ a₀
  set Λ := translationLattice S
  have hex : ∀ t a, ∃ k ∈ S.Γ, T.cuspAt t a = h →
      linearOf (k * G t) (F.vec t a) = c • nullVector ∞ := fun t a => by
    by_cases e : T.cuspAt t a = h
    · obtain ⟨k, hk, e'⟩ := hD.isPlacement.exists_carry hT.2 e
      exact ⟨k, hk, fun _ => e'.trans hU⟩
    · exact ⟨1, S.Γ.one_mem, fun e' => absurd e' e⟩
  choose k hk hkU using hex
  let V : T.Tet → Fin 4 → Fin 4 → Fin 4 → ℝ := fun t a b => linearOf (k t a * G t) (F.vec t b)
  let Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ := fun t a p => horizontalPoint (V t a) (triangleWeight p)
  have hδ : ∀ {t t' : T.Tet} {a a' : Fin 4} {g : Hyperbolic.UpperHalfSpace ≃ᵢ
      Hyperbolic.UpperHalfSpace}, g ∈ S.Γ → T.cuspAt t a = h → T.cuspAt t' a' = h →
      linearOf (g * G t) (F.vec t a) = linearOf (G t') (F.vec t' a') →
      ∃ l ∈ Λ, k t' a' * g = translation l * k t a := by
    intro t t' a a' g hg ha ha' e
    have hfix : linearOf (k t' a' * g * (k t a)⁻¹) (c • nullVector ∞) = c • nullVector ∞ := by
      rw [← hkU t a ha, ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc (k t' a' * g),
        inv_mul_cancel_left, mul_assoc, linearOf_mul (f := k t' a'), LinearMap.comp_apply, e,
        ← LinearMap.comp_apply, ← linearOf_mul, hkU t a ha]
      exact hkU _ _ ha'
    obtain ⟨l, hl, el⟩ := exists_translation_eq S hD.group_le
      (S.Γ.mul_mem (S.Γ.mul_mem (hk _ _) hg) (S.Γ.inv_mem (hk t a))) hc.ne' hfix
    exact ⟨l, hl, by rw [← el, inv_mul_cancel_right]⟩
  obtain ⟨H₀, hH₀, hlab⟩ := hD.exists_isCollarLabel hT hc hU
  -- surjectivity of the coordinates
  have hsurj : ∀ w : ℂ, ∃ t a p, T.cuspAt t a = h ∧ p ∈ triangle (T.ideal t) a ∧
      w - Φ t a p ∈ Λ := by
    intro w
    set X := Hyperbolic.UpperHalfSpace.mk w (H₀ + 1) (by linarith)
    obtain ⟨g, hg, t, x, a, hxa, hX, hcu, hgU⟩ := hlab X (by show H₀ < H₀ + 1; linarith)
    have hfix : linearOf (g * (k t a)⁻¹) (c • nullVector ∞) = c • nullVector ∞ := by
      rw [← hkU t a hcu, ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc, inv_mul_cancel_left,
        hgU, hkU t a hcu]
    obtain ⟨l, hl, el⟩ := exists_translation_eq S hD.group_le
      (S.Γ.mul_mem hg (S.Γ.inv_mem (hk t a))) hc.ne' hfix
    obtain ⟨b₀, hb₀, hb₀'⟩ : ∃ b ≠ a, 0 < weight x b := by
      obtain ⟨b, d, hbd, hb, hd⟩ := exists_two_weight_pos x
      rcases eq_or_ne b a with rfl | e
      · exact ⟨d, hbd.symm, hd⟩
      · exact ⟨b, e, hb⟩
    obtain ⟨p, hp, ν, hν, hpw⟩ := exists_triangle_point (I := T.ideal t) (a := a)
      (weight_nonneg x) hb₀ hb₀'
    refine ⟨t, a, p, hcu, hp, ?_⟩
    have e : translation l ((k t a * G t) (straighten (F.isDecoration t) x)) = X := by
      rw [← hX, ← el]
      simp [IsometryEquiv.mul_apply]
    have ew := congrArg Hyperbolic.UpperHalfSpace.z e
    rw [(translation_apply _ _).1, straighten_z] at ew
    have hΦ : Φ t a p = horizontalPoint (V t a) (weight x) :=
      horizontalPoint_congr (by simp only [V, hkU t a hcu, planeWeight_infty])
        (by simp only [V, hkU t a hcu, planeMoment_infty]) hν.ne' hpw
    rw [hΦ, show w - horizontalPoint (V t a) (weight x) = l from
      sub_eq_of_eq_add' (Eq.symm ew)]
    exact hl
  -- glued points have one coordinate
  have hstep : ∀ r s : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      GlueStep T.side T.perm T.ideal r s → ∀ a b,
        (r.2 : Fin 4 → ℝ) a = 2 / 3 → (s.2 : Fin 4 → ℝ) b = 2 / 3 →
        T.cuspAt r.1 a = h → T.cuspAt s.1 b = h → Φ r.1 a r.2 - Φ s.1 b s.2 ∈ Λ := by
    have huniq : ∀ {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {a b : Fin 4},
        (p : Fin 4 → ℝ) a = 2 / 3 → (p : Fin 4 → ℝ) b = 2 / 3 → a = b := fun p a b ha hb =>
      by_contra fun e => by
        have := triangle_le ⟨p.2, ha⟩ (Ne.symm e)
        linarith
    intro r s hst
    obtain ⟨f, h1, h2, h3, h4⟩ := hst
    obtain ⟨rt, rp⟩ := r
    obtain ⟨st, sp⟩ := s
    subst h1 h3
    intro a b ha hb hca hcb
    have hb' : b = T.perm f a := huniq sp hb (by rw [h4]; simpa using ha)
    subst hb'
    simp only at h2 h4 ha hca hcb ⊢
    have hane : a ≠ (T.side (f, false)).2 := fun e => by
      rw [e, h2] at ha
      norm_num at ha
    obtain ⟨γ, hγ, -, hmap⟩ := hD.isPlacement.exists_crossing f (hT.2 f)
    obtain ⟨l, hl, el⟩ := hδ hγ hca hcb (hmap a hane)
    have hV : ∀ d, triangleWeight rp d ≠ 0 → V (T.side (f, true)).1 (T.perm f a) (T.perm f d) =
        linearOf (translation l) (V (T.side (f, false)).1 a d) := fun d hd => by
      have hd' : d ≠ (T.side (f, false)).2 := fun e =>
        ((triangleWeight_ne_zero_iff (a := a) ⟨rp.2, ha⟩).1 hd).1 (e ▸ h2)
      simp only [V]
      rw [linearOf_mul, LinearMap.comp_apply, ← hmap d hd', ← LinearMap.comp_apply,
        ← linearOf_mul, ← mul_assoc, el, mul_assoc, linearOf_mul, LinearMap.comp_apply]
    have e : triangleWeight sp = triangleWeight rp ∘ (T.perm f).symm := funext fun d => by
      simp [triangleWeight, h4]
    have hΦ := horizontalPoint_translate hV
      (sum_triangleWeight_pos hc (hkU _ _ hca) ⟨rp.2, ha⟩).ne'
    simp only [Φ, e, hΦ]
    simpa using Λ.neg_mem hl
  -- equal coordinates come from one point
  have hinj : ∀ (t t' : T.Tet) (a a' : Fin 4) (p : truncatedTetrahedron (T.ideal t))
      (p' : truncatedTetrahedron (T.ideal t')), (p : Fin 4 → ℝ) a = 2 / 3 →
      (p' : Fin 4 → ℝ) a' = 2 / 3 → T.cuspAt t a = h → T.cuspAt t' a' = h →
      Φ t' a' p' - Φ t a p ∈ Λ →
      T.homeo (Quot.mk _ ⟨t', p'⟩) = T.homeo (Quot.mk _ ⟨t, p⟩) := by
    intro t t' a a' p p' ha ha' hca hca' hl
    set l := Φ t' a' p' - Φ t a p with hldef
    obtain ⟨H₁, -, hray⟩ := exists_rayPoint hc (hkU t a hca) (show (p : Fin 4 → ℝ) ∈ _ from
      ⟨p.2, ha⟩)
    obtain ⟨H₂, -, hray'⟩ := exists_rayPoint hc (hkU t' a' hca') (show (p' : Fin 4 → ℝ) ∈ _ from
      ⟨p'.2, ha'⟩)
    have hH : max H₁ H₂ + 1 > H₁ ∧ max H₁ H₂ + 1 > H₂ :=
      ⟨by linarith [le_max_left H₁ H₂], by linarith [le_max_right H₁ H₂]⟩
    obtain ⟨x, hxa, hx0, ⟨ν, hν, hxw⟩, hxt, hxz⟩ := hray _ hH.1
    obtain ⟨y, hya, -, ⟨ν', hν', hyw⟩, hyt, hyz⟩ := hray' _ hH.2
    have hX : (translation l * k t a) (G t (straighten (F.isDecoration t) x)) =
        k t' a' (G t' (straighten (F.isDecoration t') y)) := by
      simp only [IsometryEquiv.mul_apply] at hxt hxz hyt hyz ⊢
      refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
      · rw [(translation_apply _ _).1, hxz, hyz]
        show Φ t a p + l = Φ t' a' p'
        rw [hldef]
        ring
      · rw [(translation_apply _ _).2, hxt, hyt]
    obtain ⟨π, hy, -, hq⟩ := hD.isPlacement.exists_match hT.2
      (S.Γ.mul_mem hl (hk t a)) (hk t' a') hX
    have hy' : ∀ d, y.1 d = x.1 (π.symm d) := fun d => by rw [hy]; rfl
    have hπ : π a = a' :=
        eq_of_half_lt (x := y) (by rw [hy', Equiv.symm_apply_apply]; exact hxa) hya
    let p₂ : truncatedTetrahedron (T.ideal t') := ⟨_, truncated_comp_mem hI p π.symm⟩
    have hp₂ : (p₂ : Fin 4 → ℝ) a' = 2 / 3 := by
      show (p : Fin 4 → ℝ) (π.symm a') = _
      rw [← hπ, Equiv.symm_apply_apply]
      exact ha
    have heq : (p' : Fin 4 → ℝ) = p₂ := by
      refine triangle_eq_of_weight ⟨p₂.2, hp₂⟩ ⟨p'.2, ha'⟩ (ν := ν / ν') fun d hd => ?_
      have e : weight y d = weight x (π.symm d) := by rw [hy]; rfl
      rw [hyw d hd, hxw _ (fun e' => hd (by rw [← hπ, ← e', Equiv.apply_symm_apply]))] at e
      show triangleWeight p' d = ν / ν' * triangleWeight p (π.symm d)
      rw [div_mul_eq_mul_div, eq_div_iff hν'.ne']
      linear_combination e
    exact hq p p' (fun d hd => (hx0 d).1 hd) heq
  have := discreteTopology_translationLattice S
  obtain ⟨q, hq, hqs, hqiff, hqΦ⟩ := exists_cuspQuotient hI h Φ
    (fun t a hca => continuousOn_horizontalPoint hc (hkU t a hca)) hsurj hstep hinj
  exact ⟨Λ, q, fun t a b => planeMoment (V t a b) / (planeWeight (V t a b) : ℂ), Φ,
    discreteTopology_translationLattice S, hq, hqs, hqiff,
    fun t a hca => ⟨continuousOn_horizontalPoint hc (hkU t a hca), fun p hp => hqΦ t a p hca hp,
      fun p hp b hb hpb => horizontalPoint_corner ⟨p.2, hp⟩ hb hpb⟩,
    fun t π hsign hca => developed_shape (mul_mem (hD.group_le (hk _ _)) (hD.mem t)) hc hsign
      (hkU _ _ hca)⟩

namespace IsDevelopment

/-- **The uniformisation of a cusp torus**: it is the plane modulo a discrete group, and each of
its triangles lifts continuously to a triangle whose corners form the link of the shape. -/
theorem exists_cuspUniformisation (hD : IsDevelopment hI F S G) (hT : T.IsOrientedIdeal)
    (h : T.Cusp) :
    ∃ (Λ : AddSubgroup ℂ) (q : C(ℂ, ↥(T.cuspTorus h)))
      (P : T.Tet → Fin 4 → Fin 4 → ℂ) (Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ),
      DiscreteTopology Λ ∧ IsCoveringMap q ∧ Function.Surjective q ∧
      (∀ w w', q w = q w' ↔ w - w' ∈ Λ) ∧
      (∀ t a, T.cuspAt t a = h →
        ContinuousOn (Φ t a) {p | p ∈ truncatedTetrahedron (T.ideal t) ∧ p a = 2 / 3} ∧
        (∀ p : truncatedTetrahedron (T.ideal t), (p : Fin 4 → ℝ) a = 2 / 3 →
          (q (Φ t a p) : M) = T.homeo (Quot.mk _ ⟨t, p⟩)) ∧
        ∀ p : truncatedTetrahedron (T.ideal t), (p : Fin 4 → ℝ) a = 2 / 3 → ∀ b ≠ a,
          (p : Fin 4 → ℝ) b = 1 / 3 → Φ t a p = P t a b) ∧
      ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 → T.cuspAt t (π 0) = h →
        P t (π 0) (π 1) ≠ P t (π 0) (π 2) ∧
        P t (π 0) (π 3) - P t (π 0) (π 1) =
          edgeParameters (z t) (leadingEdge π).parameterIndex *
            (P t (π 0) (π 2) - P t (π 0) (π 1)) := by
  obtain ⟨⟨t₀, a₀⟩, rfl⟩ := Quot.exists_rep h
  obtain ⟨S', G', c, hc, hD', hU⟩ := hD.exists_normalised t₀ a₀
  exact hD'.exists_cuspUniformisation_aux hT hc hU

end IsDevelopment

end TuraevViro.IdealDeveloping

end
