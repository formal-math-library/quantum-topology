/-
The knot of a one bridge braid in the outer handlebody.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Loops
import Canon.Lemmas.Manifold3.HandlebodyTwoGenerators

/-!
# One bridge braids in the outer handlebody

The loops at a point are read in the free group on the inner and the outer pass.  The knot, its
push-off in the strip along it and the loops of the strips read the words of `IsBraidData` turned
by the inner pass, so they generate: hence the knot is primitive, and the surface off it carries
the fundamental group.

## Main results

* `isPrimitiveCurve_sideTwo`: the knot is primitive in the outer handlebody.
* `surjective_sideTwo`: the surface off the knot carries its fundamental group.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-! ### The reading of the loops at a point -/

/-- The word of a loop of the outer handlebody, backwards so as to respect the product of the
fundamental group. -/
def sideTwoHom (x : ↥sideTwo) : FundamentalGroup ↥sideTwo x →* FreeGroup (Fin 2) where
  toFun := Quotient.lift (fun γ : Path x x => (reading (γ.map outerMap.continuous))⁻¹)
    fun _ _ h => congrArg (·⁻¹) (reading_congr (Path.Homotopic.map h outerMap))
  map_one' := by
    show (reading ((Path.refl x).map outerMap.continuous))⁻¹ = 1
    rw [inv_eq_one, show (Path.refl x).map outerMap.continuous = Path.refl (outerMap x) from
      Path.ext rfl, reading_refl]
  map_mul' p q := by
    induction p using Quotient.inductionOn with | _ γ
    induction q using Quotient.inductionOn with | _ δ
    show (reading ((δ.trans γ).map outerMap.continuous))⁻¹ =
      (reading (γ.map outerMap.continuous))⁻¹ * (reading (δ.map outerMap.continuous))⁻¹
    rw [Path.map_trans, reading_trans, mul_inv_rev]

/-- The word of a loop in the second side is its inverse reading. -/
theorem sideTwoHom_mk {x : ↥sideTwo} (γ : Path x x) :
    sideTwoHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (reading (γ.map outerMap.continuous))⁻¹ :=
  rfl

/-- An onto reading is one to one. -/
theorem injective_sideTwoHom {x : ↥sideTwo} (h : Function.Surjective (sideTwoHom x)) :
    Function.Injective (sideTwoHom x) := by
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two isSmoothHandlebody_sideTwo x
  intro p q hpq
  obtain ⟨u, rfl⟩ := he p
  obtain ⟨u', rfl⟩ := he q
  exact congrArg e
    (FreeGroup.injective_of_surjective_endomorphism (f := (sideTwoHom x).comp e) (h.comp he) hpq)

/-- The turn by the inner pass. -/
def turnByInner : MulAut (FreeGroup (Fin 2)) := MulAut.conj (FreeGroup.of (0 : Fin 2))⁻¹

/-- The change of base point is conjugation by the first generator. -/
theorem turnByInner_apply (g : FreeGroup (Fin 2)) :
    turnByInner g = (FreeGroup.of 0)⁻¹ * g * FreeGroup.of 0 := by
  simp [turnByInner]

/-- A homomorphism which meets the turned words of the knot and the loops is onto. -/
theorem surjective_of_words (h : IsBraidData w a n) {G : Type*} [Group G]
    (f : G →* FreeGroup (Fin 2))
    (hf : ∀ g ∈ insert (knotWord w a n) (loopWords w a n), (turnByInner g)⁻¹ ∈ f.range) :
    Function.Surjective f := by
  have htop : f.range.comap turnByInner.toMonoidHom = ⊤ := by
    rw [eq_top_iff, ← h.generates, Subgroup.closure_le]
    exact fun g hg => Subgroup.mem_comap.2 ((inv_mem_iff (H := f.range)).1 (hf g hg))
  refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun g _ => ?_)
  have : turnByInner.symm g ∈ f.range.comap turnByInner.toMonoidHom := htop ▸ Subgroup.mem_top _
  simpa [Subgroup.mem_comap] using this

/-! ### The loops -/

section Loops

variable (h : IsBraidData w a n)
include h

/-- The way back over the tunnel. -/
def tunnelBack : Path (highRight h.pos h.period_pos a) (lowLeft h.pos h.period_pos a) :=
  ((rimArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).trans
    (rimArc h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm).trans
      (sideArc h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).symm

/-- The word of the way back over the tunnel. -/
theorem offWord_tunnelBack :
    offWord (tunnelBack h) = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 := by
  unfold tunnelBack
  rw [offWord_trans, offWord_trans, offWord_symm, offWord_symm, offWord_rimArc, offWord_rimArc,
    offWord_sideArc_left]
  group

omit h in
/-- The word of the point beside the feet below the hole. -/
theorem angleWord_lowAngle : angleWord (-lowAngle) = FreeGroup.of 0 :=
  if_pos meridRadius_lowAngle

omit h in
/-- The word of the point beside the feet above the hole. -/
theorem angleWord_half : angleWord (-(1 / 2)) = FreeGroup.of 1 :=
  if_neg (not_lt.2 (by
    linarith [highEnd_lt_meridRadius_half, lowEnd_bounds.2, highEnd_bounds.1]))

/-- The push-off of the knot along the first strip reads its word. -/
theorem exists_loop_knotWord : ∃ γ : Path (lowLeft h.pos h.period_pos a)
    (lowLeft h.pos h.period_pos a), offWord γ = turnByInner (knotWord w a n) := by
  refine ⟨(stripPath (isStrip_push h.period_pos h.period_le h.coprime)
    (show (lowLeft h.pos h.period_pos a).1 = surfacePoint (-lowAngle) 0 by
      show surfacePoint (-1 * lowAngle) 0 = _; rw [neg_one_mul])
    (show (highRight h.pos h.period_pos a).1 = surfacePoint (-(-(1 / 2))) 0 by
      show surfacePoint (1 * (1 / 2)) 0 = _; rw [one_mul, neg_neg])).trans (tunnelBack h), ?_⟩
  rw [offWord_trans, offWord_stripPath, offWord_tunnelBack h, angleWord_half, turnByInner_apply,
    knotWord]
  group

/-- Every word of the loops is read by a loop of the surface off the knot. -/
theorem exists_loop_of_mem {g : FreeGroup (Fin 2)}
    (hg : g ∈ insert (knotWord w a n) (loopWords w a n)) :
    ∃ γ : Path (lowLeft h.pos h.period_pos a) (lowLeft h.pos h.period_pos a),
      offWord γ = turnByInner g := by
  rcases hg with rfl | ⟨rfl, hnw⟩ | ⟨rfl, hnw⟩ | ⟨q, rfl, -, hqw, hwq, hqa⟩
  · exact exists_loop_knotWord h
  · refine ⟨((stripPath (isStrip_behind h.period_pos hnw h.coprime)
      (show (lowLeft h.pos h.period_pos a).1 = surfacePoint (-lowAngle) 0 by
        show surfacePoint (-1 * lowAngle) 0 = _; rw [neg_one_mul])
      (show (lowRight h.pos h.period_pos a).1 = surfacePoint (-(-lowAngle)) 0 by
        show surfacePoint (1 * lowAngle) 0 = _; rw [one_mul, neg_neg])).trans
      (sideArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1))).trans
        (tunnelBack h), ?_⟩
    rw [offWord_trans, offWord_trans, offWord_stripPath, offWord_sideArc_right,
      offWord_tunnelBack h, angleWord_lowAngle, turnByInner_apply]
    rw [loopBehind, show w - n - 1 = w - 1 - n by omega]
    group
  · refine ⟨((bottomArc h.pos h.period_pos hnw h.coprime).trans
      (sideArc h.pos h.period_pos a (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1))).trans
        (tunnelBack h), ?_⟩
    rw [offWord_trans, offWord_trans, offWord_bottomArc, offWord_sideArc_right,
      offWord_tunnelBack h, turnByInner_apply]
    rw [loopFeet]
    group
  · refine ⟨((sideArc h.pos h.period_pos a (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)).trans
      (stripPath (isStrip_ahead h.period_pos h.period_le h.coprime hqw hwq hqa)
      (show (highLeft h.pos h.period_pos a).1 = surfacePoint (-(1 / 2)) 0 by
        show surfacePoint (-1 * (1 / 2)) 0 = _; rw [neg_one_mul])
      (show (highRight h.pos h.period_pos a).1 = surfacePoint (-(-(1 / 2))) 0 by
        show surfacePoint (1 * (1 / 2)) 0 = _; rw [one_mul, neg_neg]))).trans (tunnelBack h), ?_⟩
    rw [offWord_trans, offWord_trans, offWord_sideArc_left, offWord_stripPath,
      offWord_tunnelBack h, angleWord_half, turnByInner_apply]
    rw [loopAhead, show w - q - 1 = w - 1 - q by omega]
    group

/-- **The surface off the knot carries the group of the outer handlebody.** -/
theorem surjective_sideTwo :
    ∃ (hsub : frontier sideTwo \ (braidKnot h.pos h.period_pos a).carrier ⊆ sideTwo)
      (x : ↥(frontier sideTwo \ (braidKnot h.pos h.period_pos a).carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(↥(frontier sideTwo \ (braidKnot h.pos h.period_pos a).carrier), sideTwo)) x) := by
  set B := lowLeft h.pos h.period_pos a
  refine ⟨frontier_diff_subset_sideTwo, B, ?_⟩
  set i := offIncl h.pos h.period_pos a
  show Function.Surjective (FundamentalGroup.map i B)
  have hsur : Function.Surjective ((sideTwoHom (i B)).comp (FundamentalGroup.map i B)) := by
    refine surjective_of_words h _ fun g hg => ?_
    obtain ⟨γ, hγ⟩ := exists_loop_of_mem h hg
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
    show sideTwoHom (i B)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map i.continuous))) = _
    rw [sideTwoHom_mk, ← hγ]
    rfl
  exact Function.Surjective.of_comp_left hsur
    (injective_sideTwoHom (Function.Surjective.of_comp hsur))

/-- The way from the middle of the tunnel to the start of the loops. -/
theorem exists_path_start (hk : ∀ t, braidKnot h.pos h.period_pos a 0 t ∈ sideTwo) :
    ∃ p : Path (⟨braidKnot h.pos h.period_pos a 0 0, hk 0⟩ : sideTwo)
        (offIncl h.pos h.period_pos a (lowLeft h.pos h.period_pos a)),
      reading (p.map outerMap.continuous) = 1 := by
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  have hmem : ∀ s : I,
      surfacePoint (-((1 - (s : ℝ)) * seamAngle + s * lowAngle)) 0 ∈ sideTwo := by
    intro s
    rcases s.2.1.eq_or_lt with h0 | h0
    · refine surfacePoint_mem_sideTwo (Or.inr ?_)
      rw [meridRadius_eq_lowEnd_iff, ← h0, Real.cos_neg]
      simpa using cos_seamAngle
    · refine surfacePoint_mem_sideTwo (Or.inl (holeFn_pos_of_radius (Or.inl
        (meridRadius_lt_lowEnd ?_)) 0))
      rw [Real.cos_neg, ← cos_seamAngle]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) ?_ ?_ <;>
        nlinarith [s.2.2, lowAngle_bounds.2, show lowAngle = seamAngle + 1 / 8 from rfl]
  refine ⟨{ toFun := fun s => ⟨surfacePoint (-((1 - (s : ℝ)) * seamAngle + s * lowAngle)) 0, hmem s⟩
            continuous_toFun := (continuous_surfacePoint.comp (f := fun s : I =>
              (-((1 - (s : ℝ)) * seamAngle + s * lowAngle), (0 : ℝ))) (by fun_prop)).subtype_mk _
            source' := Subtype.ext ?_
            target' := Subtype.ext ?_ }, ?_⟩
  · show surfacePoint (-((1 - ((0 : I) : ℝ)) * seamAngle + (0 : I) * lowAngle)) 0 =
      braidKnot h.pos h.period_pos a 0 0
    have e := braidKnot_eq (a := a) h.pos h.period_pos le_rfl (Nat.cast_nonneg w)
    have e0 : braidAngle w a n 0 = -seamAngle := by
      simpa [crossingAngle_zero] using braidAngle_intCast (w := w) (a := a) (n := n) 0
    rw [mul_zero, zero_div, e0] at e
    simp [e]
  · show surfacePoint (-((1 - ((1 : I) : ℝ)) * seamAngle + (1 : I) * lowAngle)) 0 =
      surfacePoint (-1 * lowAngle) 0
    simp
  · refine reading_upper _ fun s => ?_
    show 0 ≤ (outerValue (surfacePoint _ 0)).im
    rw [outerValue_surfacePoint, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, Complex.ofReal_im]

/-- The knot reads its word, at the changed base point. -/
theorem reading_curveLoop (hk : ∀ t, braidKnot h.pos h.period_pos a 0 t ∈ sideTwo) :
    reading ((curveLoop sideTwo (braidKnot h.pos h.period_pos a) hk).map outerMap.continuous) =
      turnByInner (knotWord w a n) := by
  have hw := h.pos
  set k := braidKnot h.pos h.period_pos a with hkdef
  let z : C(ℝ, ↥sideTwo) := ⟨fun T => ⟨k 0 (2 * Real.pi * T / w), hk _⟩,
    ((k.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hw' : (w : ℝ) ≠ 0 := by positivity
  have e0 : z 0 = ⟨k 0 0, hk 0⟩ := Subtype.ext (by simp [z])
  have e1 : z w = ⟨k 0 0, hk 0⟩ := Subtype.ext (by
    show k 0 (2 * Real.pi * w / w) = k 0 0
    rw [mul_div_assoc, div_self hw', mul_one]
    simpa using k.periodic 0 0)
  rw [show curveLoop sideTwo k hk = (pathOn z 0 w).cast e0.symm e1.symm from
    Path.ext (funext fun s => Subtype.ext (by
      rw [Path.cast_coe, pathOn_apply]
      show k 0 (2 * Real.pi * s) = k 0 (2 * Real.pi * ((1 - (s : ℝ)) * 0 + s * w) / w)
      congr 1
      field_simp
      ring))]
  have hcast : ∀ {x y x' y' : ↥sideTwo} (γ : Path x y) (hx : x' = x) (hy : y' = y),
      reading ((γ.cast hx hy).map outerMap.continuous) = reading (γ.map outerMap.continuous) := by
    intro x y x' y' γ hx hy
    subst hx hy
    rfl
  rw [hcast, map_pathOn, reading_turns _ (fun T => outerRadius (braidAngle w a n T) T) w
    fun T hT => ⟨outerRadius_pos _ _, ?_⟩]
  swap
  · rw [← outerValue_surfacePoint]
    show outerValue (k 0 (2 * Real.pi * T / w)) = _
    rw [hkdef, braidKnot_eq h.pos h.period_pos hT.1 hT.2]
  rw [turnByInner_apply, knotWord, inv_mul_cancel_left]
  obtain ⟨l, rfl⟩ : ∃ l, w = l + 1 := ⟨w - 1, by omega⟩
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Nat.add_sub_cancel, letters]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    obtain ⟨p1, p2⟩ := crossingAngle_spec (w := l + 1) (a := a) h.period_pos
      (show 0 < j + 1 by omega) (show j + 1 < l + 1 by omega)
    rw [← Int.cast_natCast (R := ℝ) (j + 1), braidAngle_intCast, passWord, letter]
    split_ifs with h1 h2 h2
    · exact absurd h1 (not_lt.2 (one_lt_outerRadius (p1 h2) _).2.le)
    · rfl
    · rfl
    · exact absurd (outerRadius_lt_one (p2 h2) _).2 h1
  · rw [← Int.cast_natCast (R := ℝ) (l + 1), braidAngle_intCast, passWord, if_pos]
    exact outerRadius_lt_one_of_lt (meridRadius_crossingAngle_last h.pos h.period_pos).le _

/-- **The knot is primitive in the outer handlebody.** -/
theorem isPrimitiveCurve_sideTwo :
    IsPrimitiveCurve sideTwo (braidKnot h.pos h.period_pos a) := by
  have hk : ∀ t, braidKnot h.pos h.period_pos a 0 t ∈ sideTwo := fun t => (braidKnot_mem _ _ t).2
  refine ⟨hk, ?_⟩
  set x : ↥sideTwo := ⟨braidKnot h.pos h.period_pos a 0 0, hk 0⟩
  set f := sideTwoHom x
  have hfk : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (curveLoop sideTwo (braidKnot h.pos h.period_pos a) hk))) =
        (turnByInner (knotWord w a n))⁻¹ := by
    rw [sideTwoHom_mk, reading_curveLoop h hk]
  have hsur : Function.Surjective f := by
    refine surjective_of_words h f fun g hg => ?_
    obtain ⟨γ, hγ⟩ := exists_loop_of_mem h hg
    obtain ⟨p, hp⟩ := exists_path_start h hk
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.trans (γ.map (offIncl h.pos h.period_pos a).continuous)).trans p.symm)), ?_⟩
    rw [sideTwoHom_mk, Path.map_trans, Path.map_trans, reading_trans, reading_trans,
      ← Path.map_symm, reading_symm, hp, inv_one, mul_one, one_mul, ← hγ]
    rfl
  obtain ⟨v, hv⟩ := h.primitive
  set ψ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![(turnByInner (knotWord w a n))⁻¹, (turnByInner v)⁻¹] with hψ
  have hψs : Function.Surjective ψ := by
    have htop : ψ.range.comap turnByInner.toMonoidHom = ⊤ := by
      rw [eq_top_iff, ← hv, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.mem_comap.2 ((inv_mem_iff (H := ψ.range)).1 ⟨FreeGroup.of 0, by simp [hψ]⟩)
      · exact Subgroup.mem_comap.2 ((inv_mem_iff (H := ψ.range)).1 ⟨FreeGroup.of 1, by simp [hψ]⟩)
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun g _ => ?_)
    have : turnByInner.symm g ∈ ψ.range.comap turnByInner.toMonoidHom := htop ▸ Subgroup.mem_top _
    simpa [Subgroup.mem_comap] using this
  let e := MulEquiv.ofBijective ψ
    ⟨FreeGroup.injective_of_surjective_endomorphism hψs, hψs⟩
  obtain ⟨b, hb⟩ := hsur (ψ (FreeGroup.of 1))
  obtain ⟨E, hE⟩ := exists_surjective_freeGroup_two isSmoothHandlebody_sideTwo x
  refine IsFreeGroup.isPrimitiveElement_of_surjective hE (f := e.symm.toMonoidHom.comp f) (b := b)
    ?_ ?_
  · rw [MonoidHom.comp_apply, hfk]
    exact (MulEquiv.symm_apply_eq e).2 (by simp [e, hψ])
  · rw [MonoidHom.comp_apply, hb]
    exact (MulEquiv.symm_apply_eq e).2 rfl

end Loops

end FloerLinks.Greene.SolidTorusBraid

end
