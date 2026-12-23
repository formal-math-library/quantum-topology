import Canon.Skein.Hecke.Basic

/-!
# Vertical ribbon graphs

Every framed set of points `ℓ` carries a vertical ribbon graph from `ℓ` to itself: one narrow
band over each point, running up at a point of sign `+` and down at a point of sign `-`.

* `Homfly.FramedPoints.exists_radius`: discs of one small radius round the points of a framed
  set are disjoint and lie in the open unit disc.
* `Homfly.SpecialRibbonGraph.exists_isVertical`: the vertical graph exists.
-/

open Set unitInterval Filter Topology

namespace Homfly

namespace FramedPoints

variable (ℓ : FramedPoints)

/-- Some positive radius keeps the discs round the points inside the open unit disc and apart
from each other. -/
theorem exists_radius : ∃ δ : ℝ, 0 < δ ∧
    (∀ p : ℓ.points, ‖(p : ℂ)‖ + δ < 1) ∧
    ∀ p q : ℓ.points, p ≠ q → 2 * δ < ‖(p : ℂ) - q‖ := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℓ.points, ‖(p : ℂ)‖ + δ < 1 := by
    refine eventually_all.2 fun p => nhdsWithin_le_nhds ?_
    refine (continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const ?_
    simpa using ℓ.norm_lt_one p p.2
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q : ℓ.points, p ≠ q → 2 * δ < ‖(p : ℂ) - q‖ := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases h : p = q
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · suffices hlt : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * δ < ‖(p : ℂ) - q‖ from
        (hlt.filter_mono nhdsWithin_le_nhds).mono fun _ hδ _ => hδ
      refine (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const ?_
      simpa using norm_pos_iff.2 (sub_ne_zero.2 fun e => h (Subtype.ext e))
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, h0, h1, h2⟩ := (h3.and (h1.and h2)).exists
  exact ⟨δ, h0, h1, h2⟩

/-- The thickened band of half thickness `δ / 2` and width `δ` over the point `p`, run up for
the sign `+` and down for the sign `-`. -/
noncomputable def bandChart (δ : ℝ) (p : ℓ.points) : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun u => ((p : ℂ) + ((((u.2.1 - 1 / 2) * δ : ℝ) : ℂ) +
      ((u.2.2 * (δ / 2) : ℝ) : ℂ) * Complex.I) * (ℓ.direction p : ℂ),
    if ℓ.sign p = 1 then u.1 else 1 - u.1), by split_ifs <;> fun_prop⟩

theorem bandChart_injective {δ : ℝ} (hδ : 0 < δ) (p : ℓ.points) :
    Function.Injective (ℓ.bandChart δ p) := by
  rintro ⟨t, s, r⟩ ⟨t', s', r'⟩ h
  simp only [bandChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  have h1 := mul_right_cancel₀ (Circle.coe_ne_zero (ℓ.direction p)) (add_left_cancel h.1)
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  have ht : t = t' := by
    obtain h2 := h.2
    split_ifs at h2
    · exact h2
    · linarith
  refine Prod.ext ht (Prod.ext ?_ ?_)
  · have := hre.resolve_right hδ.ne'
    linarith
  · exact him.resolve_right hδ.ne'

/-- The band over `p` stays within `δ` of `p`. -/
theorem norm_bandChart_sub_le {δ : ℝ} (hδ : 0 < δ) (p : ℓ.points) {u : ℝ × ℝ × ℝ}
    (hs : u.2.1 ∈ Icc (0 : ℝ) 1) (hr : u.2.2 ∈ Icc (-1 : ℝ) 1) :
    ‖(ℓ.bandChart δ p u).1 - p‖ ≤ δ := by
  simp only [bandChart, ContinuousMap.coe_mk, add_sub_cancel_left, norm_mul, Circle.norm_coe,
    mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ,
    abs_of_pos (half_pos hδ)]
  have a : |u.2.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have b : |u.2.2| ≤ 1 := abs_le.2 hr
  nlinarith

end FramedPoints

namespace SpecialRibbonGraph

/-- The parameter space of `n` bands and nothing else. -/
abbrev BandsOnly (n : ℕ) : Type := (Fin n × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 0 × I × I)

/-- The band and the parameters of a point of `n` bands. -/
def bandsCoord (n : ℕ) : C(BandsOnly n, Fin n × I × I) :=
  ⟨Sum.elim id (Sum.elim (fun a => a.1.elim0) fun c => c.1.elim0), by fun_prop⟩

/-- Every framed set of points has a vertical ribbon graph to itself. -/
theorem exists_isVertical (N : ℕ) (ℓ : FramedPoints) :
    ∃ R : SpecialRibbonGraph N ℓ ℓ, R.IsVertical := by
  classical
  obtain ⟨δ, hδ, hdisc, hfar⟩ := ℓ.exists_radius
  set e : Fin ℓ.points.card ≃ ℓ.points := ℓ.points.equivFin.symm with he
  let G : C(Fin ℓ.points.card × ℝ × ℝ × ℝ, ℂ × ℝ) :=
    ⟨fun z => ℓ.bandChart δ (e z.1) z.2,
      continuous_prod_of_discrete_left.2 fun b => (ℓ.bandChart δ (e b)).continuous⟩
  let F : C(BandsOnly ℓ.points.card × Icc (-1 : ℝ) 1, ℂ × ℝ) :=
    G.comp ⟨fun y => ((bandsCoord _ y.1).1, ((bandsCoord _ y.1).2.1 : ℝ),
      ((bandsCoord _ y.1).2.2 : ℝ), (y.2 : ℝ)), by fun_prop⟩
  have hsep : ∀ (b b' : Fin ℓ.points.card) (t t' : ℝ) (s s' : I) (r r' : Icc (-1 : ℝ) 1),
      ℓ.bandChart δ (e b) (t, s, r) = ℓ.bandChart δ (e b') (t', s', r') →
        b = b' ∧ t = t' ∧ s = s' ∧ r = r' := by
    intro b b' t t' s s' r r' h
    have hb : b = b' := by
      refine e.injective (by_contra fun hne => ?_)
      have a := ℓ.norm_bandChart_sub_le hδ (e b) (u := (t, s, r)) s.2 r.2
      have a' := ℓ.norm_bandChart_sub_le hδ (e b') (u := (t', s', r')) s'.2 r'.2
      rw [h] at a
      have := norm_sub_le_norm_sub_add_norm_sub (e b : ℂ) (ℓ.bandChart δ (e b') (t', s', r')).1
        (e b' : ℂ)
      rw [norm_sub_rev] at a
      linarith [hfar _ _ hne]
    subst hb
    have h' := ℓ.bandChart_injective hδ (e b) h
    simp only [Prod.mk.injEq] at h'
    exact ⟨rfl, h'.1, Subtype.ext h'.2.1, Subtype.ext h'.2.2⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩, r⟩ ⟨⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩, r'⟩ h
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    obtain ⟨rfl, ht, rfl, rfl⟩ := hsep b b' t t' s s' r r' h
    rw [Subtype.ext ht]
  let R : SpecialRibbonGraph N ℓ ℓ :=
    { bands := ℓ.points.card
      annuli := 0
      coupons := 0
      toFun := F.comp ⟨fun z => (z, ⟨0, by norm_num⟩), by fun_prop⟩
      attach :=
        { toFun := fun q => .inl (if q.2 = decide (ℓ.sign (e q.1) = 1) then .inr (e q.1)
            else .inl (e q.1))
          invFun := fun
            | .inl (.inl p) => (e.symm p, !decide (ℓ.sign p = 1))
            | .inl (.inr p) => (e.symm p, decide (ℓ.sign p = 1))
            | .inr q => q.1.elim0
          left_inv := fun ⟨b, u⟩ => by
            cases u <;> by_cases h : ℓ.sign (e b) = 1 <;> simp [h]
          right_inv := fun
            | .inl (.inl p) => by by_cases h : ℓ.sign p = 1 <;> simp [h]
            | .inl (.inr p) => by by_cases h : ℓ.sign p = 1 <;> simp [h]
            | .inr q => q.1.elim0 }
      attach_spec := by
        intro b u
        rcases Int.units_eq_one_or (ℓ.sign (e b)) with h | h <;> cases u <;>
          simp [h] <;> refine ⟨δ, hδ, fun t _ _ => ?_⟩ <;>
          simp [F, G, FramedPoints.bandChart, bandsCoord, h]
      coupon_uniform := fun b b' e e' c => c.elim0
      injOn := fun z _ z' _ h => (Prod.ext_iff.1 (hF h)).1
      mem := by
        rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
        · refine ⟨?_, ?_⟩
          · have a := ℓ.norm_bandChart_sub_le hδ (e b) (u := ((t : ℝ), (s : ℝ), (0 : ℝ))) s.2
              (by norm_num)
            have := norm_le_norm_add_norm_sub' (ℓ.bandChart δ (e b) (t, s, 0)).1 (e b : ℂ)
            show ‖(ℓ.bandChart δ (e b) (t, s, 0)).1‖ < 1
            linarith [hdisc (e b)]
          · rcases eq_or_lt_of_le t.2.1 with h0 | h0
            · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl, rfl⟩
            rcases eq_or_lt_of_le t.2.2 with h1 | h1
            · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl, rfl⟩
            · refine Or.inl ?_
              show (if ℓ.sign (e b) = 1 then (t : ℝ) else 1 - t) ∈ Ioo (0 : ℝ) 1
              split_ifs
              · exact ⟨h0, h1⟩
              · exact ⟨sub_pos.2 h1, sub_lt_self 1 h0⟩
        · exact a.elim0
        · exact c.elim0
      tame := ⟨⟨F, fun _ => rfl, hF.injOn⟩, fun b => ⟨ℓ.bandChart δ (e b), fun _ _ => rfl,
        (ℓ.bandChart_injective hδ (e b)).injOn⟩, fun a => a.elim0, fun c => c.elim0⟩ }
  refine ⟨R, rfl, rfl, fun b => ⟨e b, δ, hδ, fun t s => ?_⟩⟩
  simp [R, F, G, FramedPoints.bandChart, bandsCoord]

end SpecialRibbonGraph

end Homfly
