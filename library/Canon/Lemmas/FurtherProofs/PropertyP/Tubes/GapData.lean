/-
Data without insertions on a tube with a short gap.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Sides

/-!
# Data on a tube

A tube is a half of a twisted space whose two ends are the ends of the product of the line with a
three-manifold.  A term of the connections on the slices, which is switched off in a short interval
of times, is a perturbation from which the solutions on unions with the tube are counted.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isCountData`: the data.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {e : Fin 4 → (x : M) → TangentSpace I x}
  {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j)
include h

theorem symm_apply_line (p : ℝ × N) : j.symm (j p) = p := j.left_inv (h.mem_source (mem_univ _))

theorem continuous_line : Continuous j :=
  continuousOn_univ.1 (j.continuousOn.mono fun _ _ => h.mem_source (mem_univ _))

theorem continuous_symm_line : Continuous j.symm :=
  continuousOn_univ.1 (j.continuousOn_symm.mono fun x _ => h.target_eq.superset (mem_univ (τ x)))

/-- The part in a slab or over a set `V` is connected in each component. -/
theorem isPreconnected_inter {δ : ℝ} (hδ : 0 < δ) {V : Set N} (x : M) :
    IsPreconnected ({x | |τ x| < δ ∨ (j.symm x).2 ∈ V} ∩ connectedComponent x) := by
  have hj := h.symm_apply_line
  have hj' := h.continuous_line
  obtain ⟨y, rfl⟩ : ∃ p, j p = x := ⟨_, j.right_inv (h.target_eq.superset (mem_univ (τ x)))⟩
  have h2 : ∀ t, ∀ z ∈ connectedComponent y.2, j (t, z) ∈ connectedComponent (j y) := fun t z hz =>
    ((isPreconnected_univ.prod isPreconnected_connectedComponent).image _
      hj'.continuousOn).subset_connectedComponent ⟨y, ⟨mem_univ _, mem_connectedComponent⟩, rfl⟩
        ⟨(t, z), ⟨mem_univ _, hz⟩, rfl⟩
  have h3 : IsPreconnected (j '' (Ioo (-δ) δ ×ˢ connectedComponent y.2)) :=
    (isPreconnected_Ioo.prod isPreconnected_connectedComponent).image _ hj'.continuousOn
  have h4 : j '' (Ioo (-δ) δ ×ˢ connectedComponent y.2) ⊆
      {x | |τ x| < δ ∨ (j.symm x).2 ∈ V} ∩ connectedComponent (j y) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨.inl (by rw [h.height _ (mem_univ _)]; exact abs_lt.2 hp.1), h2 _ _ hp.2⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  refine isPreconnected_of_forall (j (0, y.2)) fun z hz => ?_
  obtain ⟨p, rfl⟩ : ∃ p, j p = z := ⟨_, j.right_inv (h.target_eq.superset (mem_univ (τ z)))⟩
  have h5 := (continuous_snd.comp h.continuous_symm_line).image_connectedComponent_subset (j y)
    ⟨_, hz.2, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, hj, hj] at h5
  rcases hz.1 with h6 | h6
  · rw [h.height _ (mem_univ _)] at h6
    exact ⟨_, h4, ⟨(0, y.2), ⟨h0, mem_connectedComponent⟩, rfl⟩, ⟨p, ⟨abs_lt.1 h6, h5⟩, rfl⟩, h3⟩
  · rw [hj] at h6
    refine ⟨_ ∪ (fun t => j (t, p.2)) '' univ, union_subset h4 ?_,
      .inl ⟨(0, y.2), ⟨h0, mem_connectedComponent⟩, rfl⟩, .inr ⟨p.1, mem_univ _, rfl⟩,
      h3.union (j (0, p.2)) ⟨(0, p.2), ⟨h0, h5⟩, rfl⟩ ⟨0, mem_univ _, rfl⟩
        (isPreconnected_univ.image _ (hj'.comp (by fun_prop)).continuousOn)⟩
    rintro _ ⟨t, -, rfl⟩
    exact ⟨.inr (by rwa [hj]), h2 _ _ h5⟩

end IsProductPart

end Line

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {R : TwistedHalf g B b} {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × M) R.toPiece}
  {φ : ℤˣ → M → N}

namespace TwistedHalf.IsTube

variable (h : R.IsTube f A c φ τ j)
include h

/-- All slices of the end are slices of the tube. -/
theorem exists_eq (z : N) : ∃ s y, φ s y = z := by
  have h0 := h.isProductPart
  obtain ⟨y, hy⟩ := h0.exists_eq (mem_univ (τ (R.neck (1, z))))
  have h1 : lineEndTime (τ (R.neck (1, z))) = 1 :=
    (h.neckTime_eq _).symm.trans (R.isProductEnd.height (1, z) one_pos)
  have h2 : 2 < |τ (R.neck (1, z))| := lineEndTime_pos_iff.1 (by rw [h1]; exact one_pos)
  rw [lineEndTime_eq h2.le] at h1
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, τ (R.neck (1, z)) = -((s : ℤ) : ℝ) * (1 + 2) := by
    rcases abs_cases (τ (R.neck (1, z))) with h3 | h3
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  refine ⟨s, y, congrArg Prod.snd (R.neck.injOn
    (R.isProductEnd.mem_source (p := (1, φ s y)) one_pos)
      (R.isProductEnd.mem_source (p := (1, z)) one_pos) ?_)⟩
  rw [h.neck_eq s 1 y one_pos, ← hs, hy]

theorem locallyConnectedSpace : LocallyConnectedSpace M := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) R.toPiece
  have h1 : IsOpenMap fun x : R.toPiece => (j.symm x).2 :=
    isOpenMap_snd.comp fun U hU => j.symm.isOpen_image_of_subset_source hU fun x _ =>
      h.isProductPart.target_eq.superset (mem_univ (τ x))
  exact (h1.isQuotientMap (continuous_snd.comp h.isProductPart.continuous_symm_line) fun y =>
    ⟨j (0, y), congrArg Prod.snd (h.isProductPart.symm_apply_line _)⟩).isCoinducing
      |>.locallyConnectedSpace

theorem time_nonpos (x : R.toPiece) : R.time x ≤ 0 := not_lt.1 fun hx =>
  let ⟨m, _⟩ := R.exists_toFun_eq x hx
  (Fin.cast h.card_eq m).elim0

theorem preconnectedSpace [PreconnectedSpace M] : PreconnectedSpace R.toPiece := ⟨by
  have h0 := h.isProductPart
  have h1 := (isPreconnected_univ (α := ℝ × M)).image j h0.continuous_line.continuousOn
  rwa [image_univ, (range_eq_univ (f := j)).2 fun x =>
    ⟨_, j.right_inv (h0.target_eq.superset (mem_univ (τ x)))⟩] at h1⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold J M] [CompactSpace M] [T2Space M] [Nonempty N]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hg : IsLocalFrameOn J E' ∞ g univ}
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] {S : SliceTerm hf pairTwist}
  {S' : SliceTerm hg pairTwist} {ht : IsTwist f pairTwist} {V : Set M} {V' : Set N} {a : ℝ}
  {ϑ : Type}

/-- **Data without insertions on a tube**, if the term `S'` on the slices of the end is the term `S`
on those of the tube. -/
theorem exists_isCountData (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hS : S.IsLoopSum ht V) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hV' : ∀ s y, φ s y ∈ V' ↔ y ∈ V)
    (hM : ∀ (g : Fin 2 → ℤˣ) (y : M), g • y ∈ connectedComponent y)
    (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
      S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
    (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
      S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
        (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist, P.IsProductTerm S A j (gapCut a) ∧
      P.IsLocalOver τ ∧ ∀ (d : ℝ≥0) (C : Insertions R.toPiece.frame (Fin 2 → ℤˣ)
        (Fin ([] : List (Place R.toPiece)).length) ϑ ℂ), (R.later d).IsCountData S' V' [] P C := by
  have h0 := h.isProductPart
  have := h.locallyConnectedSpace
  have : Nonempty M := let ⟨_, y, _⟩ := h.exists_eq (Classical.arbitrary N); ⟨y⟩
  obtain ⟨j₁, h1, hj₁⟩ := h0.exists_mono (isOpen_lt continuous_const continuous_abs)
    (subset_univ {t | a / 8 < |t|})
  have hj := funext hj₁
  obtain ⟨P, hP, hPs⟩ := h1.exists_isSideTerm h0.contMDiff_time h0.time_smul_line
    R.toPiece.isLocalFrameOn R.toPiece.isTwist hS (by positivity) (by linarith) ha1
  have h2 : {x | |τ x| < a / 2 ∨ (j₁.symm x).2 ∈ V} = {x | |τ x| < a / 2 ∨ (j.symm x).2 ∈ V} := by
    ext x
    refine or_congr_right' fun hx => ?_
    have h3 := h1.apply_symm_side (x := x) (by linarith)
    conv_rhs => rw [← h3, hj₁, h0.symm_apply_line]
  have h3 : R.HasSides f A φ τ j₁ (a / 8) 2 :=
    { isProductPart := h1
      contMDiff_time := h0.contMDiff_time
      time_smul := h0.time_smul_line
      exists_eq := h.exists_eq
      neck_eq := fun k t y ht => by rw [h.neck_eq k t y ht, hj₁, Units.val_neg, Int.cast_neg]
      neckTime_eq := fun x y hxy => by rw [h.neckTime_eq, h.neckTime_eq, hxy]
      abs_le := fun x hx => absurd hx (h.time_nonpos x).not_gt }
  refine ⟨P, ⟨fun {X} t i y hX => ?_, fun {X Y} t i y hX hY => ?_⟩, hP.isLocalOver, fun d C =>
    (h3.later d).isCountData hB hS hV hVG hV' hM hSS' hSd (by positivity) (by linarith)
      (by linarith [d.2]) hP hPs (fun x => h2 ▸ h0.isPreconnected_inter (half_pos ha) x) C⟩
  all_goals
    have h4 : τ (j (t, y)) = t := h0.height _ (mem_univ _)
    rcases le_or_gt |t| (a / 8) with h5 | h5
  · have h6 : ∀ k, P.toFun X k (j (t, y)) = 0 := fun k => P.eq_zero k fun hx =>
      hPs.subset hx (.inl (by rw [h4]; linarith))
    simp only [h6, smul_zero, Finset.sum_const_zero, gapCut_eq_zero ha (h5.trans (by linarith)),
      zero_smul]
  · exact hj ▸ hP.toFun_eq i y hX h5
  · have h6 : ∀ k, P.deriv X Y k (j (t, y)) = 0 :=
      Perturbation.deriv_eq_zero_of_majorant hX hY (hP.majorant_eq_zero _ _ (by rwa [h4]))
    simp only [h6, smul_zero, Finset.sum_const_zero, gapCut_eq_zero ha (h5.trans (by linarith)),
      zero_smul]
  · exact hj ▸ hP.deriv_eq i y hX hY h5

end TwistedHalf.IsTube

end FurtherProofs.PropertyP
