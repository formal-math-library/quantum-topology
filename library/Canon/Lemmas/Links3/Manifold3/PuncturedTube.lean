/-
The solid tori of a tube of a link less their cores, as thickened tori.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Solid tori less their cores

A tube `T` of a link parametrises a solid torus around each component.  Less its core, the `i`-th
solid torus is the product of a torus and a line, by a map `P` with
`P ((exp a, z), t) = T i (a, e⁻ᵗ z)`: the first circle runs along the component, the second one
around it, and the coordinate of the line grows towards the component.

## Main results

* `Knot.Tube.puncture_injective`: such maps are injective, with disjoint images.
* `Knot.Tube.image_puncture`: the image of the points where the coordinate of the line is in a set.
* `Knot.Tube.isLocalDiffeomorph_puncture`: such maps are local diffeomorphisms.
-/

open Set
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {i j : Fin n} {P Q : (Circle × Circle) × ℝ → M}

theorem norm_exp_neg_smul (t : ℝ) (z : Circle) : ‖Real.exp (-t) • (z : ℂ)‖ = Real.exp (-t) := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The coordinates on the solid tori less their cores are injective, with disjoint images. -/
theorem puncture_injective
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ)))
    (hQ : ∀ a z t, Q ((Circle.exp a, z), t) = T j (a, Real.exp (-t) • (z : ℂ)))
    {p q : (Circle × Circle) × ℝ} (h : P p = Q q) : i = j ∧ p = q := by
  obtain ⟨⟨x, z⟩, t⟩ := p
  obtain ⟨⟨y, w⟩, s⟩ := q
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  obtain ⟨b, rfl⟩ := Circle.exp_surjective y
  rw [hP, hQ] at h
  obtain ⟨rfl, hd, k, hk⟩ := T.injective h
  have hts : t = s := by
    have h1 := congrArg norm hd
    rwa [norm_exp_neg_smul, norm_exp_neg_smul, Real.exp_eq_exp, neg_inj] at h1
  subst hts
  refine ⟨rfl, Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) ?_) rfl⟩
  exact Subtype.ext (smul_right_injective ℂ (Real.exp_ne_zero (-t)) hd)

/-- The points of a solid torus less its core whose coordinate on the line has a property: the
norm of the disc coordinate is `e⁻ᵗ`. -/
theorem image_puncture
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ))) (S : ℝ → Prop) :
    P '' {p | S p.2} = T i '' {q | q.2 ≠ 0 ∧ S (-Real.log ‖q.2‖)} := by
  ext x
  constructor
  · rintro ⟨⟨⟨y, z⟩, t⟩, ht, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.exp_surjective y
    refine ⟨_, ⟨smul_ne_zero (Real.exp_ne_zero (-t)) z.coe_ne_zero, ?_⟩, (hP a z t).symm⟩
    rwa [norm_exp_neg_smul, Real.log_exp, neg_neg]
  · rintro ⟨⟨a, w⟩, ⟨hw, hS⟩, rfl⟩
    refine ⟨((Circle.exp a, Circle.exp (Complex.arg w)), -Real.log ‖w‖), hS, ?_⟩
    rw [hP, neg_neg, Real.exp_log (norm_pos_iff.2 hw), Complex.real_smul, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]

/-- The logarithm of the radius and the angle are local coordinates of the plane off the origin,
in families over the line. -/
theorem isLocalDiffeomorphAt_exp_sub (p : (ℝ × ℝ) × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : (ℝ × ℝ) × ℝ => (q.1.1, Complex.exp (q.1.2 * Complex.I - q.2))) p := by
  let B : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := .comp (.fst ℝ ℝ ℝ) (.fst ℝ (ℝ × ℝ) ℝ)
  let A : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.I • .comp Complex.ofRealCLM (.comp (.snd ℝ ℝ ℝ) (.fst ℝ (ℝ × ℝ) ℝ)) -
      .comp Complex.ofRealCLM (.snd ℝ (ℝ × ℝ) ℝ)
  have hA : ∀ q, A q = q.1.2 * Complex.I - q.2 := fun q => by simp [A, mul_comm]
  have hd : HasFDerivAt (fun q => (B q, Complex.exp (A q))) (B.prod (Complex.exp (A p) • A)) p :=
    B.hasFDerivAt.prodMk A.hasFDerivAt.cexp
  have hinj : Function.Injective (B.prod (Complex.exp (A p) • A)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, t⟩ h
    have h1 : a = 0 := congrArg Prod.fst h
    have h2 : (b : ℂ) * Complex.I - t = 0 :=
      (hA _).symm.trans
        ((smul_eq_zero.1 (congrArg Prod.snd h)).resolve_left (Complex.exp_ne_zero _))
    have h3 : b = 0 := by simpa using congrArg Complex.im h2
    have h4 : t = 0 := by simpa using congrArg Complex.re h2
    rw [h1, h3, h4]
    rfl
  simp only [← hA]
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun q => (B.contDiff.prodMk A.contDiff.cexp).contMDiff q) ?_
  rw [mfderiv_eq_fderiv]
  show Function.Bijective (fderiv ℝ (fun q => (B q, Complex.exp (A q))) p)
  rw [hd.fderiv]
  have hr : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (ℝ × ℂ) := by
    simp [Complex.finrank_real_complex]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := (B.prod (Complex.exp (A p) • A)).toLinearMap)).1 hinj⟩

/-- The coordinates on a solid torus less its core are a local diffeomorphism. -/
theorem isLocalDiffeomorph_puncture [IsManifold (𝓡 3) ∞ M]
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ))) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P := by
  rintro ⟨⟨x, z⟩, t⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  obtain ⟨b, rfl⟩ := Circle.exp_surjective z
  have h := IsLocalDiffeomorphAt.comp (𝓡 3) M (isLocalDiffeomorphAt_exp_sub ((a, b), t))
    (T.isLocalDiffeomorphAt_self i _)
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (j := Prod.map (Prod.map Circle.exp Circle.exp) id) (w := ((a, b), t))
    (((Manifold.isLocalDiffeomorph_circleExp.prodMap
      Manifold.isLocalDiffeomorph_circleExp).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) ((a, b), t)) ?_
  have he : P ∘ Prod.map (Prod.map Circle.exp Circle.exp) id =
      T i ∘ fun q : (ℝ × ℝ) × ℝ => (q.1.1, Complex.exp (q.1.2 * Complex.I - q.2)) := by
    funext q
    rw [Function.comp_apply, Prod.map_apply', Prod.map_apply', hP, Circle.coe_exp,
      Complex.real_smul, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_exp, ← div_eq_inv_mul,
      ← Complex.exp_sub]
    rfl
  rw [he]
  simp only [← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod]
  exact h

/-- A solid torus less its core lies in the complement of the link. -/
theorem puncture_mem [T2Space M]
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ)))
    (p : (Circle × Circle) × ℝ) : P p ∈ L.complement := by
  obtain ⟨⟨x, z⟩, t⟩ := p
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  refine (L.mem_complement _).2 fun j s h => ?_
  rw [hP, ← T.core] at h
  exact smul_ne_zero (Real.exp_ne_zero (-t)) z.coe_ne_zero (T.injective h).2.1.symm

/-- In the complement of the link, the closed half of a punctured solid torus is closed: it is the
part of radius at most one. -/
theorem isClosed_preimage_image_puncture [T2Space M]
    (hP : ∀ a z t, P ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ))) :
    IsClosed ((↑) ⁻¹' (P '' {p | 0 ≤ p.2}) : Set L.complement) := by
  convert (T.isClosedEmbedding_solidTorusMap i).isClosed_range.preimage
    (continuous_subtype_val (p := (· ∈ L.complement))) using 1
  ext x
  rw [mem_preimage, mem_preimage, image_puncture hP (0 ≤ ·), T.range_solidTorusMap]
  constructor
  · rintro ⟨q, ⟨-, hq⟩, h⟩
    exact ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2
      ((Real.log_nonpos_iff (norm_nonneg _)).1 (neg_nonneg.1 hq))⟩, h⟩
  · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, h⟩
    refine ⟨(a, w), ⟨?_, neg_nonneg.2 (Real.log_nonpos (norm_nonneg _)
      (mem_closedBall_zero_iff.1 hw))⟩, h⟩
    rintro rfl
    exact (L.mem_complement _).1 x.2 i a ((T.core i a).symm.trans h)

/-- In the complement of the link, what the open halves of the punctured solid tori leave of a
compact set is compact. -/
theorem isCompact_preimage_diff_puncture [T2Space M] {P : Fin n → (Circle × Circle) × ℝ → M}
    (hP : ∀ i a z t, P i ((Circle.exp a, z), t) = T i (a, Real.exp (-t) • (z : ℂ)))
    {K : Set M} (hK : IsCompact K) :
    IsCompact ((↑) ⁻¹' (K \ ⋃ i, P i '' {p | 0 < p.2}) : Set L.complement) := by
  have hL : T.exterior ⊆ L.complement := fun x hx => (L.mem_complement x).2 fun i a h => by
    rw [← h, ← T.core, T.apply_mem_exterior_iff, norm_zero] at hx
    exact absurd hx (by norm_num)
  have h : ((↑) ⁻¹' (K \ ⋃ i, P i '' {p | 0 < p.2}) : Set L.complement) =
      (↑) ⁻¹' (K ∩ T.exterior) := by
    ext x
    refine and_congr_right fun _ => not_congr ?_
    simp only [mem_iUnion, image_puncture (hP _) (0 < ·), openTube]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hq0, hq⟩, h⟩
      exact ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2
        ((Real.log_neg_iff (norm_pos_iff.2 hq0)).1 (neg_pos.1 hq))⟩, h⟩
    · rintro ⟨⟨a, w⟩, ⟨-, hw⟩, h⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact (L.mem_complement _).1 x.2 i a ((T.core i a).symm.trans h)
      exact ⟨(a, w), ⟨hw0, neg_pos.2 (Real.log_neg (norm_pos_iff.2 hw0)
        (mem_ball_zero_iff.1 hw))⟩, h⟩
  rw [h]
  exact (Topology.IsInducing.subtypeVal (t := (L.complement : Set M))).isCompact_preimage'
    (hK.inter_right T.isClosed_exterior)
    (inter_subset_right.trans (hL.trans_eq Subtype.range_val.symm))

end Knot.Tube
