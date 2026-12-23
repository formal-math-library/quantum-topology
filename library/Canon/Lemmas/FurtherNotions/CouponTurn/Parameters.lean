import Canon.RibbonGraph.Isotopy

/-!
# Figures without the parameters of their coupons

## Main results

* `FurtherNotions.CouponTurn.forgetParameters_eq_iff`: when two figures differ by the parameters of
  their coupons only.
* `FurtherNotions.CouponTurn.forgetParameters_image`, `FurtherNotions.CouponTurn.forgetParameters_sup`,
  `FurtherNotions.CouponTurn.forgetParameters_iSup`: images and unions of figures.
* `FurtherNotions.CouponTurn.exists_image_of_isIsotopy`: an isotopy ends at the image of the diagram, up
  to the parameters of the coupons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

namespace FurtherNotions.CouponTurn

variable {ρ σ : unitSquare ≃ₜ unitSquare}

theorem keepsBases_refl : KeepsBases (Homeomorph.refl unitSquare) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩

/-- The inverse of a change of parameters of a coupon is one. -/
theorem KeepsBases.symm (h : KeepsBases ρ) : KeepsBases ρ.symm := by
  have h1 : ∀ (q : unitSquare) (top : Bool),
      (ρ.symm q : ℝ × ℝ).2 = level top ↔ (q : ℝ × ℝ).2 = level top := fun q top => by
    rw [← h.1, ρ.apply_symm_apply]
  refine ⟨h1, fun q q' top hq hq' hle => le_of_not_gt fun hlt => ?_⟩
  have h2 := h.2 _ _ top ((h1 q' top).2 hq') ((h1 q top).2 hq) hlt.le
  rw [ρ.apply_symm_apply, ρ.apply_symm_apply] at h2
  have h3 : q = q' := Subtype.ext (Prod.ext (le_antisymm hle h2) (hq.trans hq'.symm))
  exact hlt.ne (by rw [h3])

/-- One change of parameters of a coupon after another is one. -/
theorem KeepsBases.trans (h : KeepsBases ρ) (h' : KeepsBases σ) : KeepsBases (ρ.trans σ) :=
  ⟨fun q top => (h'.1 _ top).trans (h.1 q top), fun q q' top hq hq' hle =>
    h'.2 _ _ top ((h.1 q top).2 hq) ((h.1 q' top).2 hq') (h.2 q q' top hq hq' hle)⟩

variable {P Q X X' Y : Type*} {T T' : Set P × Set ((unitSquare → X) × Y)}

/-- **Two figures differ by the parameters of their coupons only** when they have the same ribbons
and every coloured square of one is, after a change of parameters, a coloured square of the
other. -/
theorem forgetParameters_eq_iff : forgetParameters T = forgetParameters T' ↔ T.1 = T'.1 ∧
    (∀ w ∈ T.2, ∃ ρ, KeepsBases ρ ∧ (w.1 ∘ ρ, w.2) ∈ T'.2) ∧
      ∀ w ∈ T'.2, ∃ ρ, KeepsBases ρ ∧ (w.1 ∘ ρ, w.2) ∈ T.2 := by
  have hsub : ∀ {T T' : Set P × Set ((unitSquare → X) × Y)},
      (∀ w ∈ T.2, ∃ ρ, KeepsBases ρ ∧ (w.1 ∘ ρ, w.2) ∈ T'.2) →
        (forgetParameters T).2 ⊆ (forgetParameters T').2 := by
    rintro T T' h w ⟨ρ, hρ, hw⟩
    obtain ⟨σ, hσ, hw'⟩ := h _ hw
    exact ⟨σ.trans ρ, hσ.trans hρ, hw'⟩
  refine ⟨fun h => ⟨(congrArg Prod.fst h :), fun w hw => ?_, fun w hw => ?_⟩, fun h =>
    Prod.ext h.1 (Subset.antisymm (hsub h.2.1) (hsub h.2.2))⟩
  · exact (congrArg Prod.snd h).subset ⟨_, keepsBases_refl, hw⟩
  · exact (congrArg Prod.snd h).superset ⟨_, keepsBases_refl, hw⟩

/-- A figure without coupons has none without their parameters. -/
theorem snd_forgetParameters_eq_empty_iff : (forgetParameters T).2 = ∅ ↔ T.2 = ∅ := by
  simp only [eq_empty_iff_forall_notMem]
  exact ⟨fun h w hw => h w ⟨_, keepsBases_refl, hw⟩, fun h w ⟨_, _, hw⟩ => h _ hw⟩

/-- A figure is empty when it is so without the parameters of its coupons. -/
theorem forgetParameters_eq_bot_iff : forgetParameters T = ⊥ ↔ T = ⊥ := by
  simp only [Prod.ext_iff]
  exact and_congr Iff.rfl snd_forgetParameters_eq_empty_iff

/-- Nothing is forgotten of a figure without coupons. -/
theorem eq_of_forgetParameters_eq (h : forgetParameters T = forgetParameters T') (hT : T.2 = ∅) :
    T = T' := by
  have h2 := congrArg Prod.snd h
  rw [snd_forgetParameters_eq_empty_iff.2 hT] at h2
  exact Prod.ext (congrArg Prod.fst h :) (hT.trans (snd_forgetParameters_eq_empty_iff.1 h2.symm).symm)

/-- The parameters of the coupons can be forgotten before or after a map. -/
theorem forgetParameters_image (f : P → Q) (g : X → X') :
    forgetParameters (f '' T.1, (fun w => (g ∘ w.1, w.2)) '' T.2) =
      (f '' (forgetParameters T).1, (fun w => (g ∘ w.1, w.2)) '' (forgetParameters T).2) := by
  refine Prod.ext rfl (Subset.antisymm ?_ ?_)
  · rintro ⟨w, y⟩ ⟨ρ, hρ, ⟨v, y'⟩, hv, e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    have e2 : (v ∘ ρ.symm) ∘ ρ = v := funext fun q => congrArg v (ρ.symm_apply_apply q)
    refine ⟨(v ∘ ρ.symm, y'), ⟨ρ, hρ, (congrArg (·, y') e2).symm ▸ hv⟩, Prod.ext ?_ rfl⟩
    funext q
    exact (congrFun e1 (ρ.symm q)).trans (congrArg w (ρ.apply_symm_apply q))
  · rintro _ ⟨v, ⟨ρ, hρ, hv⟩, rfl⟩
    exact ⟨ρ, hρ, _, hv, rfl⟩

/-- The parameters of the coupons can be forgotten before or after a union. -/
theorem forgetParameters_sup : forgetParameters (T ⊔ T') = forgetParameters T ⊔ forgetParameters T' :=
  Prod.ext rfl (Set.ext fun _ => (exists_congr fun _ => and_or_left).trans exists_or)

/-- The parameters of the coupons can be forgotten before or after the union of a family. -/
theorem forgetParameters_iSup {ι : Sort*} (T : ι → Set P × Set ((unitSquare → X) × Y)) :
    forgetParameters (⨆ i, T i) = ⨆ i, forgetParameters (T i) := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · simp only [forgetParameters, Prod.fst_iSup]
  · simp only [forgetParameters, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨ρ, h, i, hi⟩ => ⟨i, ρ, h, hi⟩, fun ⟨i, ρ, h, hi⟩ => ⟨ρ, h, i, hi⟩⟩

/-! ### Figures of space -/

variable {C : Type u} [Category.{v} C]

/-- The image under a map of space of a figure without the parameters of its coupons. -/
theorem forgetParameters_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    forgetParameters (T.map h) = Figure.map h (forgetParameters T) :=
  forgetParameters_image _ _

/-- An isotopy of a diagram ends at a diagram whose figure is the image of the first figure, and
every other diagram at which it ends differs from this one by the parameters of the coupons. -/
theorem exists_image_of_isIsotopy [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
    {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.IsIsotopy H D') :
    ∃ E, D.IsIsotopy H E ∧ E.figure = D.figure.map (H 1) ∧
      forgetParameters E.figure = forgetParameters D'.figure := by
  obtain ⟨-, E, hE⟩ := h.2.2.2.1 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨E, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, congrArg _ hE⟩, hE,
    (congrArg _ hE).trans h.2.2.2.2.symm⟩

end FurtherNotions.CouponTurn
