/-
Existence of gluings of vector fields along tori.
-/
import Canon.Lemmas.Links3.Manifold3.AngularEnd
import Canon.Lemmas.Links3.Manifold3.PushedField
import Canon.Lemmas.Links3.Manifold3.TorusCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Gluings of vector fields along tori

Outward vector fields on the pieces of a 3-manifold that is split along tori can be glued.

## Main result

* `Published3.TorusEndedManifold.TorusSplitting.exists_isGluedField`: there is a gluing.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace Published3.TorusEndedManifold

universe u v w x y

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)}

namespace TorusSplitting

variable (S : TorusSplitting M σ Q)

theorem push_injective (x : Σ b, (Q b).carrier) : Function.Injective (S.push x) :=
  ((S.isLocalDiffeomorph_incl x.1 x.2).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The velocity of the lines over a torus. -/
theorem push_endDirection (e : Σ b, ι b) (p : (Circle × Circle) × ℝ) :
    S.push (unionEnd Q e p) ((Q e.1).endDirection e.2 p) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (unionEnd Q e (p.1, t))) p.2 (1 : ℝ) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (Q e.1).torusEnd e.2 (p.1, t) :=
    ((Q e.1).isLocalDiffeomorph_torusEnd e.2).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact (mfderiv_comp_apply p.2 ((S.isLocalDiffeomorph_incl e.1).contMDiff.mdifferentiableAt
    (by simp)) (h.mdifferentiableAt (by simp)) _).symm

theorem push_endDirection_true (s : σ) (q : Circle × Circle) (t : ℝ) :
    (S.push (S.sideEnd s true (S.gluing s q, -t)) (endDirection _ _ (S.gluing s q, -t)) :
      EuclideanSpace ℝ (Fin 3)) =
        -S.push (S.sideEnd s false (q, t)) (endDirection _ _ (q, t)) := by
  rw [push_endDirection, push_endDirection]
  exact S.mfderiv_line_true s q t

/-- The direction over a torus that turns from one side to the other. -/
noncomputable def turned (s : σ) (p : (Circle × Circle) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S.push (S.sideEnd s false p)
    (Real.cos (Real.pi * Real.smoothTransition (p.2 + 1 / 2)) • endDirection _ _ p +
      Real.sin (Real.pi * Real.smoothTransition (p.2 + 1 / 2)) • circleDirection _ _ p)

theorem turned_of_le {s : σ} {p : (Circle × Circle) × ℝ} (hp : p.2 ≤ -1 / 2) :
    S.turned s p = S.push (S.sideEnd s false p) (endDirection _ _ p) := by
  have h : Real.smoothTransition (p.2 + 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [turned, h, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]
  exact congrArg (S.push _) (add_zero _)

theorem turned_of_ge {s : σ} {q : Circle × Circle} {t : ℝ} (ht : 1 / 2 ≤ t) :
    S.turned s (q, t) = S.push (S.sideEnd s true (S.gluing s q, -t))
      (endDirection _ _ (S.gluing s q, -t)) := by
  have h : Real.smoothTransition (t + 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [push_endDirection_true, turned, h, mul_one, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul]
  exact (congrArg (S.push _) (add_zero _)).trans (map_neg (S.push (S.sideEnd s false (q, t))) _)

section Existence

variable {S} {u : ∀ (b : β) (x : (Q b).carrier), TangentSpace (𝓡 3) x}
  (hu' : ∀ (s : σ) (ε : Bool) (p : (Circle × Circle) × ℝ), -1 ≤ p.2 →
    u (S.side (.inl (s, ε))).1 ((Q _).torusEnd (S.side (.inl (s, ε))).2 p) = endDirection _ _ p)

include hu'

theorem exists_value (y : M.carrier) : ∃ V : EuclideanSpace ℝ (Fin 3),
    (∀ s p, |p.2| ≤ 1 → S.incl (S.sideEnd s false p) = y → V = S.turned s p) ∧
      ∀ x, S.IsLow x → S.incl x = y → V = S.push x (u x.1 x.2) := by
  rcases S.exists_isLow y with ⟨s, p, hp, rfl⟩ | ⟨x, hx, rfl⟩
  · refine ⟨S.turned s p, fun s' p' _ h => ?_, fun x hx h => ?_⟩
    · obtain ⟨rfl, rfl⟩ := S.incl_sideEnd_false_eq h
      rfl
    · exact absurd hp (IsLow.one_le_abs S hx h.symm).not_gt
  · refine ⟨S.push x (u x.1 x.2), fun s p hp h => ?_, fun x' hx' h => ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 hp
      rcases (S.incl_eq_incl_iff _ _).1 h with rfl | ⟨s', q, t, h⟩
      · have h3 := hx s false p rfl
        rw [S.turned_of_le (by linarith)]
        exact congrArg (S.push _) (hu' s false p h1)
      · rcases Sym2.eq_iff.1 h with ⟨h4, rfl⟩ | ⟨h4, -⟩
        · obtain ⟨rfl, -, rfl⟩ := S.sideEnd_eq_sideEnd h4
          have h3 := hx s true _ rfl
          simp only at h1 h2 h3
          rw [S.turned_of_ge (by linarith)]
          exact congrArg (S.push _) (hu' s true _ (by simp only; linarith))
        · simpa using (S.sideEnd_eq_sideEnd h4).2.1
    · rw [IsLow.eq S hx' hx h]

/-- Over the tori up to the height `-1 / 2` the glued field is that of the piece. -/
theorem value_eq {y : M.carrier} {V : EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ s p, |p.2| ≤ 1 → S.incl (S.sideEnd s false p) = y → V = S.turned s p)
    (hV' : ∀ x, S.IsLow x → S.incl x = y → V = S.push x (u x.1 x.2))
    {x : Σ b, (Q b).carrier} (hx : ∀ s ε p, S.sideEnd s ε p = x → p.2 ≤ -1 / 2)
    (h : S.incl x = y) : V = S.push x (u x.1 x.2) := by
  by_cases hl : S.IsLow x
  · exact hV' x hl h
  simp only [IsLow, not_forall, not_le] at hl
  obtain ⟨s, ε, p, rfl, hp⟩ := hl
  have h1 := hx s ε p rfl
  refine Eq.trans ?_ (congrArg (S.push _) (hu' s ε p hp.le)).symm
  cases ε
  · rw [hV s p (abs_le.2 ⟨hp.le, by linarith⟩) h, S.turned_of_le h1]
  · obtain ⟨q, t⟩ := p
    obtain ⟨r, rfl⟩ := (S.gluing s).surjective q
    obtain ⟨t, rfl⟩ := neg_surjective t
    rw [hV s (r, t) (abs_le.2 ⟨by simp only at h1; linarith, by simp only at hp; linarith⟩)
      ((S.incl_sideEnd s r t).symm.trans h), S.turned_of_ge (by simp only at h1; linarith)]
    rfl

omit hu' in
theorem eventually_push {v : ∀ y : M.carrier, TangentSpace (𝓡 3) y}
    (hv : ∀ x, (∀ s ε p, S.sideEnd s ε p = x → p.2 ≤ -1 / 2) →
      v (S.incl x) = S.push x (u x.1 x.2)) {x : Σ b, (Q b).carrier} (hx : S.IsLow x) :
    ∀ᶠ z in 𝓝 x.2, v (S.incl ⟨x.1, z⟩) = S.push ⟨x.1, z⟩ (u x.1 z) := by
  have := (Q x.1).finite_ends
  have hC : IsClosed (⋃ i ∈ {i : ι x.1 | ∃ s ε, S.side (.inl (s, ε)) = ⟨x.1, i⟩},
      (Q x.1).torusEnd i '' {p | -1 / 2 ≤ p.2}) :=
    (toFinite _).isClosed_biUnion fun i _ => (Q x.1).isClosed_image_torusEnd_Ici i (by norm_num)
  have hx' : x.2 ∉ ⋃ i ∈ {i : ι x.1 | ∃ s ε, S.side (.inl (s, ε)) = ⟨x.1, i⟩},
      (Q x.1).torusEnd i '' {p | -1 / 2 ≤ p.2} := by
    simp only [mem_iUnion, not_exists]
    rintro i ⟨s, ε, hi⟩ ⟨p, hp, h⟩
    have h1 : S.sideEnd s ε p = x := by
      rw [sideEnd, hi]
      exact Sigma.ext rfl (heq_of_eq h)
    have h2 := hx s ε p h1
    simp only [mem_ofPred_eq] at hp
    linarith
  filter_upwards [hC.isOpen_compl.mem_nhds hx'] with z hz
  refine hv ⟨x.1, z⟩ fun s ε p h => ?_
  by_contra h0
  rcases hE : S.side (.inl (s, ε)) with ⟨b, i⟩
  rw [sideEnd, hE] at h
  obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
  obtain rfl : b = x.1 := h1
  exact hz (mem_biUnion ⟨s, ε, hE⟩ ⟨p, (not_le.1 h0).le, eq_of_heq h2⟩)

omit hu' in
theorem contMDiffAt_collar {v : ∀ y : M.carrier, TangentSpace (𝓡 3) y} {s : σ}
    (hv : ∀ p, |p.2| ≤ 1 → v (S.incl (S.sideEnd s false p)) = S.turned s p) {y : (ℝ × ℝ) × ℝ}
    (hy : |y.2| < 1) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
      (S.incl (S.sideEnd s false ((Circle.exp y.1.1, Circle.exp y.1.2), y.2))) := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => Real.pi * Real.smoothTransition (z.2 + 1 / 2) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_snd.add contDiff_const))
  have h2 := (isLocalDiffeomorph_angular (Q (S.side (.inl (s, false))).1)
    (S.side (.inl (s, false))).2)
  refine contMDiffAt_of_push (e := fun z => S.incl ⟨_, angular (Q (S.side (.inl (s, false))).1)
      (S.side (.inl (s, false))).2 z⟩)
    (fun z => (h2 z).comp _ _ (S.isLocalDiffeomorph_incl _ _))
    (contMDiff_vectorSpace_iff_contDiff.2
      (((h1.sin.prodMk contDiff_const).prodMk h1.cos) : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ =>
        ((Real.sin (Real.pi * Real.smoothTransition (z.2 + 1 / 2)), (0 : ℝ)),
          Real.cos (Real.pi * Real.smoothTransition (z.2 + 1 / 2))))) ?_
  have h3 : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 y, |z.2| < 1 :=
    (isOpen_lt (continuous_snd.abs) continuous_const).mem_nhds hy
  filter_upwards [h3] with z hz
  refine (hv ((Circle.exp z.1.1, Circle.exp z.1.2), z.2) hz.le).trans ?_
  refine Eq.trans ?_ (mfderiv_comp_apply z
    ((S.isLocalDiffeomorph_incl _).contMDiff.mdifferentiableAt (by simp))
      (h2.contMDiff.mdifferentiableAt (by simp)) _).symm
  refine congrArg (S.push _) ?_
  rw [endDirection_angular, circleDirection_angular]
  have key (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
      a • L ((0, 0), 1) + b • L ((1, 0), 0) = L ((b, 0), a) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  exact key _ _ _

theorem exists_isGluedField (hu : ∀ b, (Q b).IsOutwardField (u b)) :
    ∃ v, S.IsGluedField u v := by
  choose v hv hv' using exists_value hu'
  have hlow {x} (hx : ∀ s ε p, S.sideEnd s ε p = x → p.2 ≤ -1 / 2) :
      v (S.incl x) = S.push x (u x.1 x.2) := value_eq hu' (hv _) (hv' _) hx rfl
  have hfield : M.IsOutwardField v := by
    refine ⟨fun y => ?_, fun y => ?_, ?_⟩
    · rcases S.exists_isLow y with ⟨s, p, hp, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨y, rfl⟩ := exists_angular p
        exact contMDiffAt_collar (fun q hq => hv _ s q hq rfl) hp
      · exact contMDiffAt_of_push (S.isLocalDiffeomorph_incl x.1) (hu x.1).contMDiff
          (eventually_push (fun x hx => hlow hx) hx)
    · rcases S.exists_isLow y with ⟨s, p, hp, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [hv _ s p hp.le rfl]
        intro h0
        obtain ⟨h1, h2⟩ := smul_endDirection_add_eq_zero _
          (S.push_injective _ (h0.trans (map_zero _).symm))
        have h3 := Real.sin_sq_add_cos_sq (Real.pi * Real.smoothTransition (p.2 + 1 / 2))
        rw [h1, h2] at h3
        norm_num at h3
      · rw [hv' _ x hx rfl]
        exact fun h0 => (hu x.1).ne_zero x.2 (S.push_injective _ (h0.trans (map_zero _).symm))
    · have := M.finite_ends
      refine (eventually_all.2 fun k => (hu (S.side (.inr k)).1).eventually_torusEnd).mono
        fun t ht k q => ?_
      obtain ⟨w, hw, hw'⟩ := ht k (S.side (.inr k)).2 q
      have hk : S.IsLow (unionEnd Q (S.side (.inr k)) (q, t)) := fun s ε p' h => by
        simpa using S.side.injective (unionEnd_eq_unionEnd h).1
      have h1 : (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (fun p => S.incl (unionEnd Q (S.side (.inr k)) p)) (q, t) w : EuclideanSpace ℝ (Fin 3)) =
            S.push (unionEnd Q (S.side (.inr k)) (q, t))
              (u _ (unionEnd Q (S.side (.inr k)) (q, t)).2) :=
        (mfderiv_comp_apply (q, t) ((S.isLocalDiffeomorph_incl _).contMDiff.mdifferentiableAt
          (by simp)) (((Q _).isLocalDiffeomorph_torusEnd _).contMDiff.mdifferentiableAt (by simp))
            w).trans (congrArg (S.push (unionEnd Q (S.side (.inr k)) (q, t))) hw')
      refine ⟨w, hw, ?_⟩
      rw [← show (fun p => S.incl (unionEnd Q (S.side (.inr k)) p)) = M.torusEnd k from
        funext (S.incl_end k)]
      exact h1.trans (hv' _ _ hk rfl).symm
  have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have h := (expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))).ne'
    rw [Real.smoothTransition, sub_half, ← two_mul, div_mul_cancel_right₀ h, one_div]
  refine ⟨v, hu, hu', hfield, fun x hx => hv' _ x hx rfl, fun s p hp =>
    ⟨Real.cos (Real.pi * Real.smoothTransition (p.2 + 1 / 2)),
      Real.sin (Real.pi * Real.smoothTransition (p.2 + 1 / 2)), fun h => ?_, fun h => ?_, ?_,
      hv _ s p hp rfl⟩⟩
  · have h1 := Real.smoothTransition.monotone (show p.2 + 1 / 2 ≤ 1 / 2 by linarith)
    have h2 := Real.smoothTransition.nonneg (p.2 + 1 / 2)
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · have h1 := Real.smoothTransition.monotone (show 1 / 2 ≤ p.2 + 1 / 2 by linarith)
    have h2 := Real.smoothTransition.le_one (p.2 + 1 / 2)
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  · have h1 := Real.smoothTransition.nonneg (p.2 + 1 / 2)
    have h2 := Real.smoothTransition.le_one (p.2 + 1 / 2)
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

end Existence

end TorusSplitting

end Published3.TorusEndedManifold
