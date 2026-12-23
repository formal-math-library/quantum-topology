/-
Deleting a puncture from a system of arcs.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.DeleteWord
import Canon.Lemmas.LinkHomotopy.Plane.Meridian

/-!
# Deleting a puncture

When a puncture is filled in, its meridian becomes trivial and the meridians of the other
punctures become their meridians in the new punctured disc.

## Main results

* `LinkHomotopy.Plane.puncturedDisc_subset`, `LinkHomotopy.Plane.isArcSystem_comp`.
* `LinkHomotopy.Plane.exists_isMeridianHom_delete`: meridian homomorphisms and deletion of words.
-/

open Set Metric unitInterval
open DiscStringLink (puncturedDisc IsArcSystem IsMeridianHom meridianCurve)

noncomputable section

namespace LinkHomotopy.Plane

variable {k m : ℕ} {p : Fin k → ℂ} {b : ℂ} {a : Fin k → C(I, ℂ)}

/-- Fewer punctures give a larger punctured disc. -/
theorem puncturedDisc_subset (p : Fin k → ℂ) (f : Fin m → Fin k) :
    puncturedDisc p ⊆ puncturedDisc fun i => p (f i) :=
  fun _ hz => ⟨hz.1, fun ⟨i, hi⟩ => hz.2 ⟨f i, hi⟩⟩

/-- Some of the arcs form a system of arcs to their end points. -/
theorem isArcSystem_comp (ha : IsArcSystem p b a) {f : Fin m → Fin k} (hf : f.Injective) :
    IsArcSystem (fun i => p (f i)) b fun i => a (f i) :=
  ⟨ha.1, fun _ => ha.2.1 _, fun _ => ha.2.2.1 _, fun _ => ha.2.2.2.1 _,
    fun _ _ h => ha.2.2.2.2.1 _ _ (hf.ne h), fun _ _ t h => hf (ha.2.2.2.2.2 _ _ t h)⟩

variable {p : Fin (m + 1) → ℂ} {a : Fin (m + 1) → C(I, ℂ)} {j : Fin (m + 1)} {τ : I}

/-- The meridian of a puncture is trivial once the puncture is filled in. -/
theorem IsMeridianAt.homotopicIn_refl (ha : IsArcSystem p b a) (h : IsMeridianAt p (a j) j τ) :
    (meridianPath (a j) (p j) τ (ha.2.1 j).1).HomotopicIn
      (puncturedDisc fun i => p (j.succAbove i)) (Path.refl b) := by
  set S := puncturedDisc fun i => p (j.succAbove i)
  have hmem : ∀ {z : ℂ}, z ∈ closedBall (p j) ‖a j τ - p j‖ → z ∈ S := fun hz =>
    ⟨h.2.1 hz, fun ⟨i, hi⟩ => h.2.2.1 _ (Fin.succAbove_ne j i)
      (by rw [show p (j.succAbove i) = _ from hi]; exact hz)⟩
  have harc : ∀ s, a j s ∈ S := fun s => by
    rcases eq_or_ne s 1 with rfl | hs
    · rw [(ha.2.1 j).2]
      exact hmem (mem_closedBall_self (norm_nonneg _))
    · exact puncturedDisc_subset p _ (arc_mem_puncturedDisc ha j hs)
  -- shrink the circle to the puncture
  let τ₁ : C(I, I) := ⟨fun u => ⟨(1 - (u : ℝ)) * τ + u,
    by nlinarith [u.2.1, u.2.2, τ.2.1], by nlinarith [u.2.1, u.2.2, τ.2.2]⟩, by fun_prop⟩
  have hτ₁ : ∀ u, τ ≤ τ₁ u := fun u => Subtype.coe_le_coe.1
    (show (τ : ℝ) ≤ (1 - (u : ℝ)) * τ + u by nlinarith [u.2.1, τ.2.2])
  have h1 := meridianPath_homotopicIn (b := b) (S := S) (fun _ => a j)
    ((a j).continuous.comp continuous_snd)
    (ContinuousMap.const I (p j)) τ₁ (fun _ => (ha.2.1 j).1) fun u t =>
      meridianCurve_mem (fun s _ => harc s) (fun z hz => hmem
        (closedBall_subset_closedBall (by
          simpa [Complex.dist_eq] using h.2.2.2 (τ₁ u) (hτ₁ u)) (sphere_subset_closedBall hz))) t.2
  -- pull the arc back to its start
  let sc : I → C(I, I) := fun u => ⟨fun s => ⟨(1 - (u : ℝ)) * s,
    mul_nonneg (by linarith [u.2.2]) s.2.1, by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2]⟩, by fun_prop⟩
  have hsc : Continuous fun w : I × I => sc w.1 w.2 := Continuous.subtype_mk (by fun_prop) _
  have h2 := meridianPath_homotopicIn (b := b) (S := S) (fun u => (a j).comp (sc u))
    ((a j).continuous.comp hsc) ⟨fun u => a j (sc u 1),
      (a j).continuous.comp (hsc.comp (continuous_id.prodMk continuous_const))⟩
    (ContinuousMap.const I 1)
    (fun u => by
      show a j (sc u 0) = b
      rw [show sc u 0 = 0 from Subtype.ext (by simp [sc]), (ha.2.1 j).1]) fun u t =>
      meridianCurve_mem (fun s _ => harc (sc u s)) (fun z hz => by
        rw [show z = a j (sc u 1) by simpa using hz]
        exact harc _) t.2
  have e1 : ∀ t, meridianPath (a j) (p j) τ (ha.2.1 j).1 t =
      meridianPath (a j) (p j) (τ₁ 0) (ha.2.1 j).1 t := fun t => by
    rw [show τ₁ 0 = τ from Subtype.ext (by simp [τ₁])]
  have e2 : (a j).comp (sc 0) = a j := ContinuousMap.ext fun s =>
    congrArg (a j) (Subtype.ext (by simp [sc]))
  have h1' : (meridianPath (a j) (p j) τ (ha.2.1 j).1).HomotopicIn S
      (meridianPath (a j) (p j) (τ₁ 1) (ha.2.1 j).1) := by
    rwa [Path.ext (funext e1)]
  refine h1'.trans ?_
  have e3 : ∀ t, meridianPath (a j) (p j) (τ₁ 1) (ha.2.1 j).1 t =
      meridianCurve ((a j).comp (sc 0)) (a j (sc 0 1)) 1 t := fun t => by
    rw [meridianPath_apply, show τ₁ 1 = 1 from Subtype.ext (by simp [τ₁]), e2,
      show sc 0 1 = 1 from Subtype.ext (by simp [sc]), (ha.2.1 j).2]
  have e4 : ∀ t : I, meridianCurve ((a j).comp (sc 1)) (a j (sc 1 1)) 1 t = b := fun t => by
    have hz : ∀ s, sc 1 s = 0 := fun s => Subtype.ext (by simp [sc])
    simp only [meridianCurve, ContinuousMap.comp_apply, hz, (ha.2.1 j).1]
    split_ifs <;> simp
  convert h2 using 1
  · exact Path.ext (funext e3)
  · exact (Path.ext (funext e4)).symm

/-- A meridian at a puncture is one after deleting other punctures. -/
theorem IsMeridianAt.comp {i : Fin m} (h : IsMeridianAt p (a (j.succAbove i)) (j.succAbove i) τ) :
    IsMeridianAt (fun l => p (j.succAbove l)) (a (j.succAbove i)) i τ :=
  ⟨h.1, h.2.1, fun l hl => h.2.2.1 _ (Fin.succAbove_right_injective.ne hl), h.2.2.2⟩

/-- **Filling in a puncture deletes its letter.** -/
theorem exists_isMeridianHom_delete {bs : puncturedDisc p} (ha : IsArcSystem p bs a)
    {e : FreeGroup (Fin (m + 1)) →* (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ}
    (he : IsMeridianHom a e) (j : Fin (m + 1))
    {bq : puncturedDisc fun i => p (j.succAbove i)} (hb : (bq : ℂ) = bs) :
    ∃ e' : FreeGroup (Fin m) →*
        (FundamentalGroup (puncturedDisc fun i => p (j.succAbove i)) bq)ᵐᵒᵖ,
      IsMeridianHom (fun i => a (j.succAbove i)) e' ∧
      ∀ (w : FreeGroup (Fin (m + 1))) (γ : Path (bs : ℂ) bs) (hγ : ∀ t, γ t ∈ puncturedDisc p),
        e w = loopClass γ hγ → e' (ReducedFreeGroup.deleteWord j w) =
          loopClass (γ.cast hb hb) fun t => puncturedDisc_subset p _ (hγ t) := by
  choose τ hτ using exists_isMeridianAt ha
  have ha' : IsArcSystem (fun i => p (j.succAbove i)) bq fun i => a (j.succAbove i) :=
    hb ▸ isArcSystem_comp ha Fin.succAbove_right_injective
  obtain ⟨e', he'⟩ := exists_isMeridianHom ha'
  let f : C(puncturedDisc p, puncturedDisc fun i => p (j.succAbove i)) :=
    ⟨fun z => ⟨z, puncturedDisc_subset p _ z.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hf : f bs = bq := Subtype.ext hb.symm
  have hmap : ∀ (γ : Path (bs : ℂ) bs) (hγ : ∀ t, γ t ∈ puncturedDisc p),
      (FundamentalGroup.mapOfEq f hf).op (loopClass γ hγ) =
        loopClass (γ.cast hb hb) fun t => puncturedDisc_subset p _ (hγ t) := fun γ hγ => by
    refine congrArg MulOpposite.op ?_
    show FundamentalGroup.mapOfEq f hf (MulOpposite.unop (loopClass γ hγ)) = _
    rw [loopClass, MulOpposite.unop_op, FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
  have hcomp : (e'.comp (ReducedFreeGroup.deleteWord j)) =
      (FundamentalGroup.mapOfEq f hf).op.comp e := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    simp only [MonoidHom.comp_apply]
    rw [(isMeridianHom_iff ha hτ).1 he l, hmap]
    induction l using Fin.succAboveCases j with
    | x =>
      rw [ReducedFreeGroup.deleteWord_self, map_one]
      have h0 := ((hτ j).homotopicIn_refl ha)
      have h1 : ((meridianPath (a j) (p j) (τ j) (ha.2.1 j).1).cast hb hb).HomotopicIn
          (puncturedDisc fun i => p (j.succAbove i)) (Path.refl (bq : ℂ)) := by
        obtain ⟨h2, h3, h4⟩ := h0
        exact ⟨fun t => h2 t, fun _ => bq.2, Path.Homotopic.of_forall_eq
          (p' := ((meridianPath (a j) (p j) (τ j) (ha.2.1 j).1).subtypeMk h2).cast
            (Subtype.ext hb) (Subtype.ext hb))
          (q' := ((Path.refl (bs : ℂ)).subtypeMk h3).cast (Subtype.ext hb) (Subtype.ext hb))
          (fun t => rfl) (fun t => Subtype.ext hb) (h4.map (ContinuousMap.id _) |> fun h => by
            simpa using h.pathCast _ _)⟩
      rw [loopClass_eq h1]
      exact congrArg MulOpposite.op (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).symm
    | p l =>
      rw [ReducedFreeGroup.deleteWord_succAbove,
        (isMeridianHom_iff ha' fun i => (hτ (j.succAbove i)).comp).1 he' l]
      exact congrArg MulOpposite.op (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => rfl)))
  refine ⟨e', he', fun w γ hγ hw => ?_⟩
  rw [← hmap γ hγ, ← hw]
  exact DFunLike.congr_fun hcomp w

end LinkHomotopy.Plane

end
