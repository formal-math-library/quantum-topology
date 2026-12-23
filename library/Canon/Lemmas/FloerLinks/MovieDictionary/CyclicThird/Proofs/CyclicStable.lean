/-
Avoiding triple points of a closed kind is stable.
-/
import Canon.Lemmas.Diagram.TripleRobust
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TwistDetour

/-!
# Stability of avoiding triple points

The triples of points of a link over one point of the plane, far apart on the circles, form a
compact set.  So an isotopy that avoids the triple points whose signs lie in a closed set keeps
this property under changes that are small together with the velocities.

## Main results

* `FloerLinks.CyclicThird.AvoidsTriples.exists_pos_forall_close`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Real
open Knot
open Diagram (planeDet SameParam vertProj vertProjL)
open Reidemeister (FarApart)

namespace FloerLinks.CyclicThird

variable {n : ℕ}

/-- The signs of the three projected velocities are in `Bad`, and the three points lie over one
point of the plane in weakly decreasing order of height. -/
private def badTriples (Bad : ℝ → ℝ → ℝ → Prop) :
    Set ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
  {y | vertProj y.1.1 = vertProj y.1.2.1 ∧ vertProj y.1.2.1 = vertProj y.1.2.2 ∧
    y.1.2.1 2 ≤ y.1.1 2 ∧ y.1.2.2 2 ≤ y.1.2.1 2 ∧
      Bad (planeDet y.2.1 y.2.2.1) (planeDet y.2.1 y.2.2.2)
        (planeDet y.2.2.1 y.2.2.2)}

private theorem isClosed_badTriples {Bad : ℝ → ℝ → ℝ → Prop}
    (hW : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2}) : IsClosed (badTriples Bad) := by
  have hp : Continuous vertProj := vertProjL.continuous
  have hz : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  simp only [badTriples, ofPred_and]
  exact (isClosed_eq (hp.comp (by fun_prop)) (hp.comp (by fun_prop))).inter
    ((isClosed_eq (hp.comp (by fun_prop)) (hp.comp (by fun_prop))).inter
      ((isClosed_le (hz.comp (by fun_prop)) (hz.comp (by fun_prop))).inter
        ((isClosed_le (hz.comp (by fun_prop)) (hz.comp (by fun_prop))).inter
          (hW.preimage ((Reidemeister.continuous_planeDet_comp (by fun_prop) (by fun_prop)).prodMk
            ((Reidemeister.continuous_planeDet_comp (by fun_prop) (by fun_prop)).prodMk
              (Reidemeister.continuous_planeDet_comp (by fun_prop) (by fun_prop))))))))

/-- Having a nonpositive crossing is a closed condition. -/
theorem isClosed_hasNonpositive : IsClosed {x : ℝ × ℝ × ℝ | HasNonpositive x.1 x.2.1 x.2.2} := by
  simp only [HasNonpositive, ofPred_or]
  exact (isClosed_le continuous_fst continuous_const).union
    ((isClosed_le continuous_snd.fst continuous_const).union
      (isClosed_le continuous_snd.snd continuous_const))

/-- A negative middle is a closed condition. -/
theorem isClosed_hasNegativeMiddle :
    IsClosed {x : ℝ × ℝ × ℝ | HasNegativeMiddle x.1 x.2.1 x.2.2} := by
  simp only [HasNegativeMiddle, ofPred_and]
  exact (isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_snd.snd continuous_const)

/-- **Avoiding triple points of a closed kind is stable.** -/
theorem AvoidsTriples.exists_pos_forall_close {Bad : ℝ → ℝ → ℝ → Prop}
    (hBad : IsClosed {x : ℝ × ℝ × ℝ | Bad x.1 x.2.1 x.2.2})
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (h : AvoidsTriples Bad Φ) :
    ∃ ε > 0, ∀ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
        ‖G u i t - Φ u i t‖ ≤ ε ∧ ‖deriv (G u i) t - deriv (Φ u i) t‖ ≤ ε) →
      AvoidsTriples Bad G := by
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have hW : ∀ i, Continuous fun z : ℝ × ℝ => Φ z.1 i z.2 := fun i => (hΦ i).continuous
  have hV : ∀ i, Continuous fun z : ℝ × ℝ => vertProj (deriv (Φ z.1 i) z.2) := fun i =>
    vertProjL.continuous.comp (Reidemeister.continuous_deriv_curve
      (h := fun p : ℝ × ℝ => Φ p.1 i p.2) ((hΦ i).of_le (by simp)))
  have hVper : ∀ i u, Function.Periodic (fun τ => vertProj (deriv (Φ u i) τ)) (2 * π) :=
    fun i u τ => congrArg vertProj (Reidemeister.periodic_deriv ((Φ u).periodic i) τ)
  have hd : ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) i τ,
      deriv (fun t => vertProj (L i t)) τ = vertProj (deriv (L i) τ) := fun L i τ =>
    Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) τ)
  -- a lower bound of the speed and a length on which the velocity is nearly constant
  choose c hc hc' using fun i => Diagram.exists_pos_le_norm_of_periodic_snd (hV i) hpi (hVper i)
    (a := 0) (b := 1) fun u hu τ => by
      have := (h u hu).1 i τ
      rwa [hd] at this
  obtain ⟨c₀, hc₀, hc₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite c hc
  choose r hr hr' using fun i => Diagram.exists_modulus_of_periodic_snd (hV i) hpi (hVper i) 0 1
    (show (0 : ℝ) < c₀ / 4 by positivity)
  obtain ⟨r₀, hr₀, hr₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite r hr
  -- the triples of far apart points keep a distance from the bad triples
  let X : (Fin n × Fin n × Fin n) → ℝ × ℝ × ℝ × ℝ →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun q x => ((Φ x.1 q.1 x.2.1, Φ x.1 q.2.1 x.2.2.1, Φ x.1 q.2.2 x.2.2.2),
      (vertProj (deriv (Φ x.1 q.1) x.2.1), vertProj (deriv (Φ x.1 q.2.1) x.2.2.1),
        vertProj (deriv (Φ x.1 q.2.2) x.2.2.2)))
  let K : (Fin n × Fin n × Fin n) → Set (ℝ × ℝ × ℝ × ℝ) := fun q =>
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)) ∩
      {x | FarApart (2 * π) r₀ q.1 q.2.1 x.2.1 x.2.2.1 ∧
        FarApart (2 * π) r₀ q.2.1 q.2.2 x.2.2.1 x.2.2.2 ∧
        FarApart (2 * π) r₀ q.1 q.2.2 x.2.1 x.2.2.2}
  have hm : ∀ q, ∃ m > 0, ∀ x ∈ K q, ∀ y, dist y (X q x) < m → y ∉ badTriples Bad := by
    intro q
    have hK : IsCompact (K q) := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc))).inter_right
        (((Reidemeister.isClosed_setOf_farApart _ _ _ _).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.1, x.2.2.1))).inter
          (((Reidemeister.isClosed_setOf_farApart _ _ _ _).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.2.1, x.2.2.2))).inter
          ((Reidemeister.isClosed_setOf_farApart _ _ _ _).preimage
            (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.2.1, x.2.2.2)))))
    have hX : Continuous (X q) := by
      have h₁ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1) := by fun_prop
      have h₂ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1) := by fun_prop
      have h₃ : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2) := by fun_prop
      exact (((hW _).comp h₁).prodMk (((hW _).comp h₂).prodMk ((hW _).comp h₃))).prodMk
        (((hV _).comp h₁).prodMk (((hV _).comp h₂).prodMk ((hV _).comp h₃)))
    have hsub : X q '' K q ⊆ (badTriples Bad)ᶜ := by
      rintro _ ⟨⟨u, s, t, p⟩, ⟨⟨hu, -⟩, h12, h23, -⟩, rfl⟩ ⟨e₁, e₂, z₁, z₂, hcyc⟩
      have hlt : ∀ {i j a b}, FarApart (2 * π) r₀ i j a b →
          vertProj (Φ u i a) = vertProj (Φ u j b) → Φ u j b 2 ≤ Φ u i a 2 →
          Φ u j b 2 < Φ u i a 2 := fun hfar e z => lt_of_le_of_ne z fun e' =>
        hfar.not_sameParam hr₀
          ((Φ u).injective (Diagram.eq_of_vertProj_eq_of_apply_two_eq e e'.symm))
      refine (h u hu).2 _ _ _ s t p e₁ e₂ (hlt h12 e₁ z₁) (hlt h23 e₂ z₂) ?_
      simp only [hd]
      exact hcyc
    obtain ⟨m, hm, hsub⟩ := (hK.image hX).exists_thickening_subset_open
      (isClosed_badTriples hBad).isOpen_compl hsub
    exact ⟨m, hm, fun x hx y hy => hsub (Metric.mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, hy⟩)⟩
  choose m hm hm' using hm
  obtain ⟨m₀, hm₀, hm₀'⟩ := Knot.Perturbation.exists_pos_le_of_finite m hm
  refine ⟨min (c₀ / 4) (m₀ / 2), by positivity, fun G hG u hu => ?_⟩
  have hε₁ := min_le_left (c₀ / 4) (m₀ / 2)
  have hε₂ := min_le_right (c₀ / 4) (m₀ / 2)
  have hclose : ∀ i τ, ‖vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) τ)‖ ≤
      min (c₀ / 4) (m₀ / 2) := fun i τ => by
    rw [show vertProj (deriv (G u i) τ) - vertProj (deriv (Φ u i) τ) =
      vertProj (deriv (G u i) τ - deriv (Φ u i) τ) from (vertProjL.map_sub _ _).symm]
    exact (Reidemeister.norm_vertProj_le _).trans (hG u hu i τ).2
  -- the projection of `G` is injective on short intervals
  have hloc : ∀ i a b, a < b → b - a ≤ r₀ → vertProj (G u i a) ≠ vertProj (G u i b) := by
    intro i a b hab hba
    refine Diagram.ne_of_norm_deriv_sub_le (P := fun t => vertProj (G u i t))
      (v := vertProj (deriv (Φ u i) a)) (κ := c₀ / 2) ?_ hab ?_ ?_
    · exact fun τ => vertProjL.differentiableAt.comp τ
        (((G u).contDiff i).differentiable (by simp) τ)
    · linarith [(hc₀' i).trans (hc' i u hu a)]
    · intro τ hτ
      rw [hd]
      have h1 := hclose i τ
      have h2 := hr' i u hu τ a (by
        rw [abs_of_nonneg (by linarith [hτ.1])]
        linarith [hτ.2, hr₀' i])
      refine (norm_sub_le_norm_sub_add_norm_sub _ (vertProj (deriv (Φ u i) τ)) _).trans ?_
      linarith
  have hfar : ∀ i j s t, vertProj (G u i s) = vertProj (G u j t) → G u i s 2 ≠ G u j t 2 →
      FarApart (2 * π) r₀ i j s t := by
    intro i j s t hst hne
    by_cases hij : i = j
    · subst hij
      refine Or.inr fun z => ?_
      by_contra hlt
      have hper : G u i (t + z * (2 * π)) = G u i t := ((G u).periodic i).int_mul z t
      have hlt' := abs_lt.1 (not_le.1 hlt)
      rcases lt_trichotomy s (t + z * (2 * π)) with h1 | h1 | h1
      · exact hloc i s _ h1 (by linarith) (by rw [hper]; exact hst)
      · exact hne (by rw [h1, hper])
      · exact hloc i _ s h1 (by linarith) (by rw [hper]; exact hst.symm)
    · exact Or.inl hij
  refine ⟨fun i τ h0 => ?_, fun i j k s t p e1 e2 hs1 hs2 hw => ?_⟩
  · rw [hd] at h0
    have h1 := hclose i τ
    rw [h0, zero_sub, norm_neg] at h1
    linarith [(hc₀' i).trans (hc' i u hu τ)]
  · have f12 := hfar i j s t e1 hs1.ne'
    have f23 := hfar j k t p e2 hs2.ne'
    have f13 := hfar i k s p (e1.trans e2) (hs2.trans hs1).ne'
    obtain ⟨a, ha⟩ := Reidemeister.exists_int_sub_mem_Ico hpi s
    obtain ⟨b, hb⟩ := Reidemeister.exists_int_sub_mem_Ico hpi t
    obtain ⟨d, hdp⟩ := Reidemeister.exists_int_sub_mem_Ico hpi p
    have pΦ : ∀ (l : Fin n) (x : ℝ) (z : ℤ), Φ u l (x - z * (2 * π)) = Φ u l x :=
      fun l x z => ((Φ u).periodic l).sub_int_mul_eq z
    have pD : ∀ (l : Fin n) (x : ℝ) (z : ℤ),
        deriv (Φ u l) (x - z * (2 * π)) = deriv (Φ u l) x :=
      fun l x z => (Reidemeister.periodic_deriv ((Φ u).periodic l)).sub_int_mul_eq z
    simp only [hd] at hw
    refine hm' (i, j, k) (u, s - a * (2 * π), t - b * (2 * π), p - d * (2 * π))
      ⟨⟨hu, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb, Ico_subset_Icc_self hdp⟩,
        f12.sub_int_mul a b, f23.sub_int_mul b d, f13.sub_int_mul a d⟩
      ((G u i s, G u j t, G u k p), (vertProj (deriv (G u i) s), vertProj (deriv (G u j) t),
        vertProj (deriv (G u k) p))) ?_ ⟨e1, e2, hs1.le, hs2.le, hw⟩
    simp only [X, pΦ, pD]
    have hv : ∀ l x, ‖G u l x - Φ u l x‖ < m (i, j, k) := fun l x =>
      (hG u hu l x).1.trans_lt (by linarith [hm₀' (i, j, k)])
    have hv' : ∀ l x, ‖vertProj (deriv (G u l) x) - vertProj (deriv (Φ u l) x)‖ < m (i, j, k) :=
      fun l x => (hclose l x).trans_lt (by linarith [hm₀' (i, j, k)])
    simp only [Prod.dist_eq, max_lt_iff]
    simp only [dist_eq_norm]
    exact ⟨⟨hv i s, hv j t, hv k p⟩, hv' i s, hv' j t, hv' k p⟩

end FloerLinks.CyclicThird

end
