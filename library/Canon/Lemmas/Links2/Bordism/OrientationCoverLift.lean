/-
Local diffeomorphisms from oriented manifolds lift to the orientation double cover.
-/
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# Lifting to the orientation double cover

Let `f : X → S` be a local diffeomorphism from an oriented manifold.  The differential of `f` at
`x` carries the orientation of `X` at `x` to an orientation of the tangent space of `S` at `f x`,
so `f` lifts to the orientation double cover of `S`.

## Main definitions and results

* `Published2.OrientationCover.lift`: the lift.
* `Published2.OrientationCover.isLocalDiffeomorph_lift`: it is a local diffeomorphism.
* `Published2.OrientationCover.preserves_lift`: it preserves orientation, for the tautological
  orientation of the double cover.
* `Published2.OrientationCover.lift_neg`: the opposite orientation gives the other lift.
* `Published2.OrientationCover.eq_lift_apply`: the lift is the only one that preserves orientation.
* `Published2.OrientationCover.bijective_lift`: the oriented double covers with an involution that
  reverses orientation are the orientation double covers.
-/

open Filter Module Manifold Manifold.TwistedIBundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace Published2.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

/-- The lift to the orientation double cover of a local diffeomorphism `f` from an oriented
manifold: the point `x` goes to `f x` with the image of the orientation at `x` under the
differential of `f` at `x`. -/
def lift (o : Manifold.Orientation J X) (f : X → S) (hf : IsLocalDiffeomorph J I ∞ f) (x : X) :
    Cover I S :=
  Cover.mk (f x) (_root_.Orientation.congr
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (o.toFun x))

variable (o : Manifold.Orientation J X) (f : X → S) (hf : IsLocalDiffeomorph J I ∞ f)

/-- The lift lies over the map. -/
theorem proj_lift (x : X) : Cover.proj (lift o f hf x) = f x :=
  rfl

/-- The differential of `f` carries the orientation at `x` to the orientation of the lift. -/
theorem carriesOrientation_lift (x : X) :
    CarriesOrientation (E := F) (E' := E) (o.toFun x) (Cover.orient (lift o f hf x))
      (mfderiv J I f x) :=
  ⟨((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, fun _ => rfl, rfl⟩

/-- A linear map carries an orientation to at most one orientation. -/
theorem eq_of_carriesOrientation {w : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    {w₁ w₂ : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {L : F →L[ℝ] E}
    (h₁ : CarriesOrientation w w₁ L) (h₂ : CarriesOrientation w w₂ L) : w₁ = w₂ := by
  obtain ⟨A, hA, rfl⟩ := h₁
  obtain ⟨B, hB, rfl⟩ := h₂
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  rfl

omit [IsManifold J ∞ X] in
/-- A map into the orientation double cover over a differentiable map `f` has the same
differentials as `f`. -/
theorem mfderiv_eq_of_proj_eq {g : X → Cover I S} {f : X → S} {x : X}
    (hg : MDifferentiableAt J I g x) (h : Cover.proj ∘ g =ᶠ[𝓝 x] f) :
    (mfderiv J I g x : F →L[ℝ] E) = mfderiv J I f x := by
  have h1 : mfderiv J I (Cover.proj ∘ g) x = mfderiv J I f x := h.mfderiv_eq
  rw [← h1, mfderiv_comp x ((Cover.contMDiff_proj (n := 1) (g x)).mdifferentiableAt one_ne_zero)
    hg]
  have h2 := Cover.mfderiv_proj (I := I) (g x)
  exact (congrArg (fun P : E →L[ℝ] E => P.comp (mfderiv J I g x : F →L[ℝ] E)) h2).symm

/-- For the opposite orientation the lift is the other one. -/
theorem lift_neg (x : X) : lift (-o) f hf x = Cover.deck (lift o f hf x) :=
  Cover.ext rfl (_root_.Orientation.congr_neg _ _)

/-- A map into the orientation double cover that lies over `f` near `x` and preserves orientation
at `x` agrees with the lift at `x`. -/
theorem eq_lift_apply {g : X → Cover I S} {x : X} (hg : MDifferentiableAt J I g x)
    (h : Cover.proj ∘ g =ᶠ[𝓝 x] f) (hgo : o.PreservesAt Cover.orientation g x) :
    g x = lift o f hf x := by
  have h1 : CarriesOrientation (E := F) (E' := E) (o.toFun x) (Cover.orient (g x))
    (mfderiv J I g x) := hgo
  rw [mfderiv_eq_of_proj_eq hg h] at h1
  exact Cover.ext h.self_of_nhds (eq_of_carriesOrientation h1 (carriesOrientation_lift o f hf x))

variable [FiniteDimensional ℝ F]

/-- Near every point the lift is the composite of `f` with a local inverse of the projection. -/
theorem lift_eventuallyEq (x : X) :
    lift o f hf =ᶠ[𝓝 x]
      (Cover.isLocalDiffeomorph_proj (n := ∞) (lift o f hf x)).localInverse ∘ f := by
  have hp := Cover.isLocalDiffeomorph_proj (I := I) (n := ∞) (lift o f hf x)
  set s := hp.localInverse with hs
  have hsx : s (f x) = lift o f hf x := hp.localInverse_left_inv hp.localInverse_mem_target
  have hsd : IsLocalDiffeomorphAt I I ∞ s (f x) := hp.localInverse_isLocalDiffeomorphAt
  have hg : ContMDiffAt J I 1 (s ∘ f) x :=
    (hsd.contMDiffAt.comp x (hf x).contMDiffAt).of_le (by simp)
  have hover : ∀ᶠ y in 𝓝 x, Cover.proj (s (f y)) = f y :=
    (hf x).contMDiffAt.continuousAt.eventually hp.localInverse_eventuallyEq_right
  have hd : ∀ᶠ y in 𝓝 x, (mfderiv J I (s ∘ f) y : F →L[ℝ] E) = mfderiv J I f y := by
    filter_upwards [hover.eventually_nhds, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg] with y hy hy'
    exact mfderiv_eq_of_proj_eq (hy'.mdifferentiableAt one_ne_zero) hy
  have h0 : CarriesOrientation (E := F) (E' := E) (o.toFun x)
      (Cover.orientation.toFun ((s ∘ f) x)) (mfderiv J I (s ∘ f) x) := by
    have h1 : (mfderiv J I (s ∘ f) x : F →L[ℝ] E) = mfderiv J I f x := hd.self_of_nhds
    have h2 : Cover.orient ((s ∘ f) x) = Cover.orient (lift o f hf x) := congrArg Cover.orient hsx
    have h3 := carriesOrientation_lift o f hf x
    rw [← h1, ← h2] at h3
    exact h3
  filter_upwards [hover, hd, Orientation.eventually_carriesOrientation_mfderiv hg h0]
    with y hy hdy hcy
  refine Cover.ext hy.symm ?_
  rw [hdy] at hcy
  exact eq_of_carriesOrientation (carriesOrientation_lift o f hf y) hcy

/-- The lift is a local diffeomorphism. -/
theorem isLocalDiffeomorph_lift : IsLocalDiffeomorph J I ∞ (lift o f hf) := fun x =>
  have hp := Cover.isLocalDiffeomorph_proj (I := I) (n := ∞) (lift o f hf x)
  isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ (hf x) hp.localInverse_isLocalDiffeomorphAt)
    (lift_eventuallyEq o f hf x).symm

/-- The lift preserves orientation, for the tautological orientation of the double cover. -/
theorem preserves_lift : o.Preserves Cover.orientation (lift o f hf) := fun x => by
  have h := carriesOrientation_lift o f hf x
  rw [← mfderiv_eq_of_proj_eq (g := lift o f hf)
    ((isLocalDiffeomorph_lift o f hf x).mdifferentiableAt (by simp))
    (Eventually.of_forall (proj_lift o f hf))] at h
  exact h

/-- A diffeomorphism of `X` over `f` that reverses orientation exchanges the two points over each
point of the image. -/
theorem lift_apply_of_reverses {D : X → X} (hD : MDifferentiable J J D) (hDo : o.Reverses o D)
    (h : ∀ x, f (D x) = f x) (x : X) : lift o f hf (D x) = Cover.deck (lift o f hf x) := by
  have hl : MDifferentiable J I (lift o f hf) :=
    (isLocalDiffeomorph_lift o f hf).mdifferentiable (by simp)
  have hd : MDifferentiable I I (Cover.deck : Cover I S → Cover I S) :=
    (Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero
  have h1 : Cover.deck ∘ lift o f hf ∘ D = lift o f hf := by
    refine funext fun y => eq_lift_apply o f hf ((hd _).comp y ((hl _).comp y (hD y)))
      (Eventually.of_forall h) ?_
    have h2 : o.PreservesAt (-Cover.orientation) (lift o f hf ∘ D) y :=
      Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2
        (preserves_lift o f hf (D y))) (hDo y) (hl _) (hD y)
    exact Orientation.PreservesAt.comp (Orientation.neg_preserves_iff.2 Cover.reverses_deck _) h2
      (hd _) ((hl _).comp y (hD y))
  rw [← congrFun h1 x]
  exact (Cover.deck_deck _).symm

/-- If the fibres of `f` are the orbits of a diffeomorphism of `X` that reverses orientation, the
lift of `f` is bijective. -/
theorem bijective_lift {D : X → X} (hD : MDifferentiable J J D) (hDo : o.Reverses o D)
    (h : ∀ x, f (D x) = f x) (hfib : ∀ x y, f x = f y → x = y ∨ x = D y)
    (hsurj : Function.Surjective f) : Function.Bijective (lift o f hf) := by
  have hlD := lift_apply_of_reverses o f hf hD hDo h
  refine ⟨fun x y hxy => ?_, fun ξ => ?_⟩
  · refine (hfib x y (congrArg Cover.proj hxy)).resolve_right fun hx => ?_
    rw [hx, hlD] at hxy
    exact Cover.deck_ne _ hxy
  · obtain ⟨x, hx⟩ := hsurj (Cover.proj ξ)
    rcases Cover.eq_or_eq_deck_of_proj_eq (ξ := lift o f hf x) (η := ξ) hx.symm with h1 | h1
    · exact ⟨x, h1.symm⟩
    · exact ⟨D x, (hlD x).trans h1.symm⟩

end Published2.OrientationCover

end
