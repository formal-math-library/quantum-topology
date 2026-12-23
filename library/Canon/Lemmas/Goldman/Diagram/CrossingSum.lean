/-
The values of the common points of two closed curves in Goldman's terms.
-/
import Canon.Lemmas.Goldman.Diagram.Exchange
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Loops.GenericFamily
import Canon.Lemmas.FundamentalGroup.CollarCrossLoop

/-!
# Crossing values as Goldman's sum

For two closed curves that form a diagram, and a class function `G` on the fundamental group that
is invariant under inversion and satisfies `G a G b = G (a b) + G (a b⁻¹)`, the values of the
common points add up to minus Goldman's sum of `ε (2 G (α β) - G α G β)` over the crossings.

## Main results

* `Goldman.intersectionSign_eq_crossSign`: the two signs of a crossing agree.
* `Goldman.representsLoop_loopFrom`: the loop of a closed curve at any parameter represents it.
* `Goldman.IsDiagram.sum_crossValue`: the sum of the values of the common points.
-/

open scoped Manifold ContDiff
open Set Function Module Real

noncomputable section

namespace Goldman

open FundamentalGroup Path.Homotopic.Quotient

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The loop of a closed curve at any parameter represents the closed curve. -/
theorem representsLoop_loopFrom (α : C^∞⟮𝓡 1, Circle; J, F⟯) (t : ℝ) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (loopFrom α (Circle.exp (2 * π * t)))))
      ⟨α, α.contMDiff.continuous⟩ := by
  refine representsLoop_of_forall_eq_exp _ _
    (VanKampen.linePath (2 * π * t) (2 * π * t + 2 * π)) fun u => ?_
  show α (Circle.exp (2 * π * t) * Circle.exp (2 * π * u)) = α (Circle.exp _)
  rw [← Circle.exp_add, VanKampen.linePath_apply]
  congr 2
  ring

variable [IsManifold J ∞ F]

/-- **The two signs of a crossing agree**: the sign of the intersection of two closed curves is
the sign of the pair of positive multiples of their velocities. -/
theorem intersectionSign_eq_crossSign (o : Manifold.Orientation J F)
    (α β : C^∞⟮𝓡 1, Circle; J, F⟯) {s t : Circle} {a : ℝ} (ha : 0 < a)
    (hli : LinearIndependent ℝ ![a • circleVelocity α s, a • circleVelocity β t]) :
    (intersectionSign o α β s t : ℝ) =
      crossSign o (α s) (a • circleVelocity α s) (a • circleVelocity β t) := by
  set σ := crossSign o (α s) (a • circleVelocity α s) (a • circleVelocity β t) with hσ
  have hσ1 : |σ| = 1 := abs_crossSign o _ _ _
  obtain ⟨b, hb0, hb1, hbo⟩ := exists_crossSign_basis o (α s) finrank_euclideanSpace_fin hli
  rw [← hσ] at hb1
  set b' := b.reindex
    (finCongr (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2).symm) with hb'
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero (o.toFun (α s)))
    b'.det_ne_zero).1 ((Module.Ray.someVector_ray _).trans hbo)).exists_pos
    (Module.Ray.someVector_ne_zero _) b'.det_ne_zero
  let Φ : (EuclideanSpace ℝ (Fin 2)) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ :=
    (o.toFun (α s)).someVector
  have hval : r₁ * Φ b' = r₂ := by
    refine (congrArg (fun f => f (⇑b')) hr).trans ?_
    show r₂ * b'.det b' = r₂
    rw [b'.det_self, mul_one]
  have hvec : (fun i => ![circleVelocity α s, circleVelocity β t]
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) =
      fun i => ![a⁻¹, σ * a⁻¹] (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) •
        b' i := by
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ1, one_mul]
    funext i
    rw [hb', Basis.reindex_apply]
    obtain ⟨k, rfl⟩ := (finCongr
      (finrank_euclideanSpace_fin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2).symm).surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases k
    · show circleVelocity α s = a⁻¹ • b 0
      rw [hb0, inv_smul_smul₀ ha.ne']
    · show circleVelocity β t = (σ * a⁻¹) • b 1
      rw [hb1, smul_smul, smul_smul,
        show σ * a⁻¹ * σ * a = 1 by field_simp; linarith, one_smul]
  show (((SignType.sign (Φ fun i => ![circleVelocity α s, circleVelocity β t]
    (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) : SignType) : ℤ) : ℝ) = σ
  rw [hvec, AlternatingMap.map_smul_univ, smul_eq_mul]
  have hprod : ∏ i, ![a⁻¹, σ * a⁻¹] (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) =
      σ * (a⁻¹ * a⁻¹) := by
    refine (Equiv.prod_comp (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      ![a⁻¹, σ * a⁻¹]).trans ?_
    rw [Fin.prod_univ_two]
    simp
    ring
  rw [hprod]
  have hpos : 0 < r₂ / r₁ * (a⁻¹ * a⁻¹) := by positivity
  have hx : σ * (a⁻¹ * a⁻¹) * Φ b' = σ * (r₂ / r₁ * (a⁻¹ * a⁻¹)) := by
    rw [← hval]
    field_simp
  rw [hx]
  rcases (abs_eq zero_le_one).1 hσ1 with h | h <;> rw [h]
  · rw [one_mul, sign_pos hpos]; simp
  · rw [sign_neg (by linarith)]; simp

variable [T2Space F] [PathConnectedSpace F]

/-- **The values of the common points in Goldman's terms.** -/
theorem IsDiagram.sum_crossValue {c : Fin 2 → C^∞⟮𝓡 1, Circle; J, F⟯}
    (h : IsDiagram J fun i => circleCurve (c i)) (o : Manifold.Orientation J F) {x : F}
    {S : Type*} [CommRing S] {G : FundamentalGroup F x → S}
    (hconj : ∀ a g, G (a * g * a⁻¹) = G g)
    (hrel : ∀ a b, G a * G b = G (a * b) + G (a * b⁻¹)) {γα γβ : FundamentalGroup F x}
    (hα : RepresentsLoop γα ⟨c 0, (c 0).contMDiff.continuous⟩)
    (hβ : RepresentsLoop γβ ⟨c 1, (c 1).contMDiff.continuous⟩)
    (g : {st : Circle × Circle // c 0 st.1 = c 1 st.2} → FundamentalGroup F x)
    (hg : ∀ st, RepresentsLoop (g st) (productLoop (c 0) (c 1) st.1.1 st.1.2 st.2)) :
    ∑ p ∈ h.mixedPoints, h.crossValue o G p =
      -∑ᶠ st, (intersectionSign o (c 0) (c 1) st.1.1 st.1.2 : S) *
        (2 * G (g st) - G γα * G γβ) := by
  classical
  let e : h.mixedPoints → {st : Circle × Circle // c 0 st.1 = c 1 st.2} := fun p =>
    ⟨(Circle.exp (2 * π * p.1.1), Circle.exp (2 * π * p.1.2)), (h.mem_mixedPoints.1 p.2).2⟩
  have he : Bijective e := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      have h1 := exp_two_pi_mul_eq_iff.1 (congrArg (fun st => st.1.1) hpq)
      exact Subtype.ext (h.mixedPoints_ext hp hq (Or.inl ⟨rfl, h1⟩))
    · rintro ⟨⟨s, t⟩, hst⟩
      obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul s
      obtain ⟨v, rfl⟩ := Circle.exists_exp_two_pi_mul t
      refine ⟨⟨_, h.fract_mem_mixedPoints hst⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact exp_two_pi_mul_eq_iff.2 ⟨⌊u⌋, (Int.fract_add_floor u).symm⟩
      · exact exp_two_pi_mul_eq_iff.2 ⟨⌊v⌋, (Int.fract_add_floor v).symm⟩
  rw [← finsum_eq_of_bijective e he (fun p => rfl), ← finsum_neg_distrib,
    finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort h.mixedPoints]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨t, t'⟩, hp⟩ := p
  have heq := (h.mem_mixedPoints.1 hp).2
  -- the loops of the two curves at the crossing
  set L₀ : Path (c 0 (Circle.exp (2 * π * t))) (c 0 (Circle.exp (2 * π * t))) :=
    loopFrom (c 0) (Circle.exp (2 * π * t)) with hL₀
  set L₁ : Path (c 0 (Circle.exp (2 * π * t))) (c 0 (Circle.exp (2 * π * t))) :=
    (loopFrom (c 1) (Circle.exp (2 * π * t'))).cast heq heq with hL₁
  have hseg : ∀ (i : Fin 2) (s : ℝ) (u : unitInterval),
      loopFrom (c i) (Circle.exp (2 * π * s)) u =
        circleCurve (c i) (Path.segment s (s + 1) u) := by
    intro i s u
    show c i (Circle.exp (2 * π * s) * Circle.exp (2 * π * u)) =
      c i (Circle.exp (2 * π * Path.segment s (s + 1) u))
    rw [← Circle.exp_add, Path.segment_apply, AffineMap.lineMap_apply_ring']
    congr 2
    ring
  have e₀ : h.curveLoop 0 t rfl = Path.Homotopic.Quotient.mk L₀ :=
    track_eq_mk _ _ _ (Path.segment t (t + 1)) L₀ fun u => hseg 0 t u
  have e₁ : h.curveLoop 1 t' heq.symm = Path.Homotopic.Quotient.mk L₁ :=
    track_eq_mk _ _ _ (Path.segment t' (t' + 1)) L₁ fun u => hseg 1 t' u
  have hGα : G γα = loopValue G (Path.Homotopic.Quotient.mk L₀) := by
    rw [loopValue]
    obtain ⟨a, ha⟩ := isConj_iff.1
      (((representsLoop_mulEquivOfPath_iff (PathConnectedSpace.somePath _ x)).2
        (representsLoop_loopFrom (c 0) t)).isConj hα)
    rw [← ha, hconj]
  have hGβ : G γβ = loopValue G (Path.Homotopic.Quotient.mk L₁) := by
    rw [loopValue]
    have hr : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk L₁))
        ⟨c 1, (c 1).contMDiff.continuous⟩ := by
      refine representsLoop_of_forall_eq_exp _ L₁
        (VanKampen.linePath (2 * π * t') (2 * π * t' + 2 * π)) fun u => ?_
      show c 1 (Circle.exp (2 * π * t') * Circle.exp (2 * π * u)) = c 1 (Circle.exp _)
      rw [← Circle.exp_add, VanKampen.linePath_apply]
      congr 2
      ring
    obtain ⟨a, ha⟩ := isConj_iff.1
      (((representsLoop_mulEquivOfPath_iff (PathConnectedSpace.somePath _ x)).2 hr).isConj hβ)
    rw [← ha, hconj]
  have hGg : G (g (e ⟨(t, t'), hp⟩)) = loopValue G
      ((Path.Homotopic.Quotient.mk L₀).trans (Path.Homotopic.Quotient.mk L₁)) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact (hg _).apply_eq_loopValue hconj _ fun u => circleMapOfLoop_exp _ u
  have hpair : h.pairValue G heq = 2 * G (g (e ⟨(t, t'), hp⟩)) - G γα * G γβ := by
    rw [pairValue, e₀, e₁, hGα, hGβ, loopValue_mul_loopValue hconj hrel, hGg]
    have key : ∀ A B C D : S, A = C → B = D → A - B = 2 * C - (C + D) := by
      rintro A B _ _ rfl rfl
      ring
    exact key _ _ _ _ rfl rfl
  have hv : ∀ (i : Fin 2) (s : ℝ), pathVelocity J (circleCurve (c i)) s =
      (2 * π) • circleVelocity (c i) (Circle.exp (2 * π * s)) := fun i s =>
    pathVelocity_circleCurve (c i) s
  have hli : LinearIndependent ℝ ![pathVelocity J (circleCurve (c 0)) t,
      pathVelocity J (circleCurve (c 1)) t'] :=
    h.transverse 0 t 1 t' heq fun hs => by simpa using congrArg Fin.val hs.1
  rw [hv, hv] at hli
  have hsign := intersectionSign_eq_crossSign o (c 0) (c 1) Real.two_pi_pos hli
  rw [← hv, ← hv] at hsign
  show h.crossValue o G (t, t') = -((intersectionSign o (c 0) (c 1) (Circle.exp (2 * π * t))
    (Circle.exp (2 * π * t')) : S) * _)
  rw [crossValue, dif_pos heq, hpair]
  have hp0 : circleCurve (c 0) t = c 0 (Circle.exp (2 * π * t)) := rfl
  rw [hp0]
  rcases (abs_eq zero_le_one).1 (abs_crossSign o (c 0 (Circle.exp (2 * π * t)))
    (pathVelocity J (circleCurve (c 0)) t) (pathVelocity J (circleCurve (c 1)) t')) with h1 | h1
  · rw [h1] at hsign
    rw [if_pos (by rw [h1]; exact one_pos)]
    rw [show intersectionSign o (c 0) (c 1) (Circle.exp (2 * π * t)) (Circle.exp (2 * π * t')) = 1
      by exact_mod_cast hsign]
    push_cast
    ring
  · rw [h1] at hsign
    rw [if_neg (by rw [h1]; norm_num)]
    rw [show intersectionSign o (c 0) (c 1) (Circle.exp (2 * π * t)) (Circle.exp (2 * π * t')) = -1
      by exact_mod_cast hsign]
    push_cast
    ring

end Goldman
