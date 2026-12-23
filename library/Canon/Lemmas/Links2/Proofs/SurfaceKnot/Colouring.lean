import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Member

/-!
# Colourings of surfaces in four-space

The proof of the invariance of the quandle cocycle state sum colours legs, that is paths that leave
the surface and end high above it (`SurfaceKnot.Family.Colouring`); the official colourings
(`SurfaceKnot.Colouring`) colour the sheets of the broken surface diagram. For every family of
surfaces and every time at which the projection is generic the two notions agree, point by point.

## Main definitions

* `Published2.Links.SurfaceKnot.colouringEquiv`: the one to one correspondence of the colourings.

## Main results

* `Published2.Links.SurfaceKnot.colour_colouringEquiv`: corresponding colourings have the same
  colours.
* `Published2.Links.SurfaceKnot.nonempty_colouring_iff`: the case of the empty quandle.
-/

noncomputable section

open Set Filter Topology Quandles
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family Leg E2 E3 E4 lastCoord up)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  (e : Family A) {t R : ℝ} {X : Type*} [Quandle X]

/-- An official surface-knot as a family at rest. -/
abbrev knotFamily {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold (𝓡 2) ∞ N]
    [CompactSpace N] [T2Space N] (K : SurfaceKnot N) :
    Family (_root_.SurfaceKnot.atlas K.orientation) :=
  K.movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) contDiff_snd

/-- The normals of the family at rest of a member are those of the member. -/
theorem normal_knotFamily (t s : ℝ) (a : Surface A) :
    (knotFamily (member e t)).normal s a = e.normal t a :=
  ((member e t).normal_movingFamily contDiff_snd s a).trans (normal_member e t a)

variable (t) in
/-- The family at rest at a member and that of the member as an official surface-knot differ only
in their charts. -/
theorem isReparam_rest :
    (rest e t).IsReparam (knotFamily (member e t)) (Homeomorph.refl M : M ≃ₜ Surface A) where
  toFun_eq _ _ := rfl
  change a := ⟨id, contDiffAt_id, (atlas_chart_apply (A := A) a a).symm,
    by simp [ContinuousLinearMap.det],
    Filter.Eventually.of_forall fun x => (atlas_chart_symm_apply (A := A) a x).symm⟩

omit [T2Space M] in
/-- A non-empty surface has a leg: the vertical upwards from its highest point. -/
theorem nonempty_leg (hR : ∀ a, e.level t a ≤ R) [Nonempty M] : Nonempty (Leg (e.surface t) R) := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (lastCoord.continuous.comp (e.continuous_toFun t)).continuousOn
  have hpos : 0 < R + 1 - e.level t a := by linarith [hR a]
  refine ⟨⟨fun s => e.toFun t a + ((s : ℝ) * (R + 1 - e.level t a)) • up, by fun_prop⟩,
    ⟨a, by simp⟩, ?_, ?_⟩
  · have h : lastCoord (e.toFun t a) = e.level t a := rfl
    simp only [ContinuousMap.coe_mk, map_add, map_smul, h, _root_.SurfaceKnot.lastCoord_apply, up]
    simp
  · rintro s hs ⟨b, hb⟩
    have h := congrArg lastCoord hb
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
    have hle : e.level t b ≤ e.level t a := ha (mem_univ b)
    have h' : e.level t b = e.level t a + (s : ℝ) * (R + 1 - e.level t a) := by
      refine h.trans ?_
      show lastCoord (e.toFun t a + ((s : ℝ) * (R + 1 - e.level t a)) • up) = _
      rw [map_add, map_smul, show lastCoord up = 1 by simp [up], smul_eq_mul, mul_one]
      rfl
    nlinarith [mul_pos hs' hpos]

/-- For the empty quandle there is a colouring of the legs exactly when there is an official
colouring of the diagram, namely when the surface is empty; there is then only one of each. -/
theorem nonempty_colouring_iff (hR : ∀ a, e.level t a ≤ R) [IsEmpty X] :
    Nonempty (e.Colouring t R X) ↔ Nonempty ((member e t).Colouring X) := by
  rcases isEmpty_or_nonempty M with h | h
  · have : IsEmpty (Leg (e.surface t) R) :=
      ⟨fun γ => let ⟨a, _⟩ := γ.2.1; isEmptyElim a⟩
    exact iff_of_true ⟨⟨isEmptyElim, fun γ => isEmptyElim γ, fun a => isEmptyElim a⟩⟩
      ⟨⟨fun a => h.elim a, fun a => h.elim a, fun a => h.elim a, fun a => h.elim a⟩⟩
  · obtain ⟨γ⟩ := nonempty_leg e hR
    exact iff_of_false (fun ⟨C⟩ => isEmptyElim (C.toFun γ))
      fun ⟨C⟩ => isEmptyElim (C.colour (Classical.arbitrary M))

variable (hgen : (member e t).HasGenericProjection) (hR : ∀ a, e.level t a ≤ R)

include hgen

/-- Where the official surface-knot has a generic projection, the family at rest is regular. -/
theorem isRegularAt_rest : (rest e t).IsRegularAt 0 :=
  ((isReparam_rest e t).isRegularAt_iff 0).1
    ((member e t).isRegularAt_movingFamily (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
      contDiff_snd hgen)

/-- Where the official surface-knot has a generic projection, there are finitely many branch
points. -/
theorem finite_branch_rest : {a | ¬ (rest e t).IsImmersedAt 0 a}.Finite := by
  refine ((member e t).finite_branch (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
    contDiff_snd hgen).subset fun a ha h => ha ?_
  exact ((isReparam_rest e t).isImmersedAt_iff 0 a).2 h

variable [Nonempty X]

/-- **Colourings of legs are colourings of the broken surface diagram.** For every family of
surfaces and every time at which the projection is generic, the colourings of the legs of the
member correspond one to one to the official colourings of its diagram. -/
def colouringEquiv : e.Colouring t R X ≃ (member e t).Colouring X :=
  ((Family.colouringCongr (e := rest e t) (t := 0) (e' := e) (t' := t) rfl).trans
    ((isRegularAt_rest e hgen).colouringEquivGerm (restAmbient e t) hR
      (finite_branch_rest e hgen))).trans
    ((Equiv.subtypeEquivRight fun c =>
      (isReparam_rest e t).isGermColouring_iff (isRegularAt_rest e hgen) c).trans
      ((member e t).colouringEquivGerm (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
        contDiff_snd hgen).symm)

/-- Corresponding colourings give the same colour to every point of the surface. -/
theorem colour_colouringEquiv (C : e.Colouring t R X) (a : M) :
    (colouringEquiv e hgen hR C).colour a = C.colour a :=
  congrArg Classical.epsilon
    (Family.hasColour_congr (e := rest e t) (t := 0) (e' := e) (t' := t) rfl C a)

end Published2.Links.SurfaceKnot
