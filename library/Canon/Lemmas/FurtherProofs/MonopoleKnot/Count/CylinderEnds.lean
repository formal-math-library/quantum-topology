/-
The constant family of equations on a cylinder has regular ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# The ends of a cylinder

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isCylindrical_family`: far out on the ends the constant
  equations of a cylinder are those of cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.keepsAllowed_family`: for regular data
  solutions which start at allowed pairs end at allowed pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.hasRegularEnds_family`: for regular data the
  ends are regular.
-/

open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}

/-- **Far out on the ends** the constant equations are those of cylinders. -/
theorem isCylindrical_family : (D.family Λ).IsCylindrical D.cylinder where
  posDef _ _ := Matrix.PosDef.one
  hasEnds := by
    refine ⟨D.isAdapted_family Λ, fun {v a R} hv m => ⟨R + 1, fun s _ t _ h => ⟨rfl, ?_⟩⟩⟩
    have h1 (c t : ℝ) : D.neck.slice v t =
        (D.pathEquiv.symm fun p => v (translate D.Slice c p)).2 (t - c) := by
      rw [D.pathEquiv_symm_translate v c]
      exact congrArg (D.neck.slice v) (sub_add_cancel t c).symm
    rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · obtain ⟨x, -, hx⟩ := hv (.inr ())
      have h2 {t : ℝ} (ht : R + 1 < t) : D.neck.slice v t = x :=
        (h1 1 t).trans (hx (t - 1) ((lt_sub_iff_add_lt.2 ht).trans_eq (one_mul _).symm)).2
      exact (h2 hs).trans (h2 ht).symm
    · obtain ⟨x, -, hx⟩ := hv (.inl ())
      have h2 {t : ℝ} (ht : t < -(R + 1)) : D.neck.slice v t = x :=
        (h1 (-1) t).trans (hx (t - -1) (show R < -1 * (t - -1) by linarith)).2
      exact (h2 hs).trans (h2 ht).symm
  isPerturbation_or_disjoint _ _ := .inl (SpincBundle.Neck.isPerturbation_refl _)

/-- **Solutions on the cylinder over regular data** which start at allowed pairs end at allowed
pairs. -/
theorem IsRegular.keepsAllowed_family (hD : D.IsRegular) {δ : ℝ} (hδ : δ * δ = 1)
    {W : D.spinc.Ends (Sum.elim (fun _ : Unit => D) fun _ : Unit => D)
      (Sum.elim (fun _ => -δ) fun _ => δ)} {a b : ℝ}
    (ha : ∀ p, W.map (.inl ()) p = translate D.Slice a p)
    (hb : ∀ p, W.map (.inr ()) p = translate D.Slice b p) : (D.family Λ).KeepsAllowed W := by
  intro l v x hv hvx hx h
  have h1 : D.HasLimit (-δ) (D.pathEquiv.symm v) (x (.inl ())) := by
    refine hasLimit_of_translate (a := a) ((neg_mul_neg δ δ).trans hδ) ?_
    rw [show (fun p => v (translate D.Slice a p)) = fun p => v (W.map (.inl ()) p) from
      funext fun p => congrArg v (ha p).symm]
    exact SpincBundle.End.hasLimit_iff.2 (hvx.2 (.inl ()))
  have h2 : D.HasLimit δ (D.pathEquiv.symm v) (x (.inr ())) := by
    refine hasLimit_of_translate (a := b) hδ ?_
    rw [show (fun p => v (translate D.Slice b p)) = fun p => v (W.map (.inr ()) p) from
      funext fun p => congrArg v (hb p).symm]
    exact SpincBundle.End.hasLimit_iff.2 (hvx.2 (.inr ()))
  have key {x y : MonopoleFloer.Field D.Slice} (hx : MonopoleFloer.IsSmoothField x)
      (hy : MonopoleFloer.IsSmoothField y)
      (h1 : D.HasLimit (-1) (D.pathEquiv.symm v) x) (h2 : D.HasLimit 1 (D.pathEquiv.symm v) y)
      (h : x ∈ D.allowed) : y ∈ D.allowed := by
    obtain ⟨g, hg, g', hg', z, hz, -⟩ := exists_isFlowLine_of_hasLimit hv.isField
      hv.equation_eq_zero ((equivalence_isGaugeEquivalent _).refl v) hx hy h1 h2
    exact (D.gaugeField_mem_allowed_iff hg').1
      (hD.mem_allowed ((D.gaugeField_mem_allowed_iff hg).2 h) hz)
  rcases mul_self_eq_one_iff.1 hδ with rfl | rfl
  · have h3 := h (.inl ()) neg_one_lt_zero
    exact Sum.rec (fun _ => h3) fun _ => key (hx _).smooth (hx _).smooth h1 h2 h3
  · rw [neg_neg] at h1
    have h3 := h (.inr ()) neg_one_lt_zero
    exact Sum.rec (fun _ => key (hx _).smooth (hx _).smooth h2 h1 h3) fun _ => h3

/-- **The ends of a cylinder over regular data** are regular. -/
theorem IsRegular.hasRegularEnds_family (hD : D.IsRegular) (hC : D.spinc.theory.IsCondition C) :
    (D.family Λ).HasRegularEnds D.cylinder C where
  toIsCylindrical := isCylindrical_family
  isRegular k := by rcases k with k | k <;> exact hD
  keepsAllowed := hD.keepsAllowed_family (one_mul 1) (fun _ => rfl) fun _ => rfl
  exists_lt_time t U hU hne := by
    obtain ⟨y⟩ : Nonempty D.Slice := inferInstance
    have hp : (max t 0 + 1, y) ∈ (D.cylinder.map (.inr ())).source :=
      (D.cylinder.mem_source_map (.inr ()) _).2 (by simp; positivity)
    refine ⟨D.cylinder.map (.inr ()) (max t 0 + 1, y), hU.eq_univ hne ▸ mem_univ _, ?_⟩
    refine lt_of_lt_of_eq ?_ ((D.cylinder.isEndSystem.apply_map (.inr ()) _ hp).trans
      (one_mul _)).symm
    exact (le_max_left t 0).trans_lt (lt_add_one _)
  isCondition := hC

end FurtherProofs.MonopoleKnot.SliceDatum
