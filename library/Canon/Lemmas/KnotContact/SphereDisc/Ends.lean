/-
Discs of the symplectisation with boundary on the conormal cones of knots.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Tangent
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv

/-!
# Discs on conormal cones

The discs of the symplectisation for a knot and those for a link have their boundary on conormal
cones of knots, every arc on one of them, and tend to cylinders over Reeb chords at their ends.

## Main definitions

* `KnotContact.IsConicalDisc J B x u a ℓ`: such discs, with the frames `B` of the boundary spaces.

## Main results

* `KnotContact.IsConicalDisc.hasEndSpeeds`: near its ends a disc moves along cylinders.
* `KnotContact.IsConicalDisc.isEndBounded_comp`: functions that do not see the scale of covectors
  are bounded with all derivatives at the ends.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}
  {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {a : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}

theorem isCylinderMap_flowCylinder {y : Phase} (hy : y.2 ≠ 0) (T : ℝ) :
    IsCylinderMap (flowCylinder y T) (T / Real.pi) := by
  refine ⟨contDiff_flowCylinder _ _, fun w => smul_ne_zero (Real.exp_ne_zero _) hy,
    fun w t => Prod.ext ?_ ?_⟩ <;>
    simp [flowCylinder, scaleFibre, smul_smul, ← Real.exp_add]
  ring_nf

/-- The velocity of a map whose boundary runs on a conormal cone is tangent to the cone. -/
theorem fderivWithin_mem_range_coneFrame {s : ℝ} (hu : DifferentiableWithinAt ℝ u upperHalf s)
    (h : ∀ᶠ t : ℝ in 𝓝 s, u t ∈ conormalCone K) :
    fderivWithin ℝ u upperHalf s 1 ∈ range (coneFrame K (u s)) := by
  obtain ⟨p, hp⟩ := (ae_forall_ne (K.contDiff 0)).exists
  have h1 : HasDerivAt (fun t : ℝ => ((s + t : ℝ) : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).ofReal_comp
  have h2 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf s) upperHalf
      ((s + (0 : ℝ) : ℝ) : ℂ) := by
    rw [add_zero]
    exact hu.hasFDerivWithinAt
  have h3 : HasDerivAt (fun t : ℝ => u ((s + t : ℝ) : ℂ)) (fderivWithin ℝ u upperHalf s 1) 0 :=
    hasDerivWithinAt_univ.1 (HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
      (f := fun t : ℝ => ((s + t : ℝ) : ℂ)) h2 h1.hasDerivWithinAt fun t _ => by simp [upperHalf])
  have h4 : Tendsto (fun t : ℝ => s + t) (𝓝 0) (𝓝 s) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero s)
  have h5 := mem_range_linkFrame hp h3 ((h4.eventually h).mono fun t ht => .inl ht)
  obtain ⟨-, t, ht, -⟩ := h.self_of_nhds
  rwa [add_zero, show linkFrame K p (u s) = coneFrame K (u s) from
    if_neg fun h => hp t (ht.trans h)] at h5

/-- The target with the complex frame of `J` and the frames `B` of the boundary spaces. -/
def conicalTarget (J : Phase → Phase →L[ℝ] Phase) (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) :
    FramedTarget :=
  ⟨J, complexFrame J, B⟩

/-- The map `u` is a disc of the symplectisation with boundary on conormal cones: near every point
of the boundary it runs on the cone of a knot, whose frame `B` is at the point.  At the end `e` it
tends to the cylinder over the Reeb chord of length `ℓ e` that begins at `a e`. -/
structure IsConicalDisc (J : Phase → Phase →L[ℝ] Phase) (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase)
    {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (a : Option (Fin k) → Phase)
    (ℓ : Option (Fin k) → ℝ) : Prop where
  cylindrical : IsCylindrical J
  isDisc : IsDisc {y | y.2 ≠ 0} J x u (flowCylinder (a none) (ℓ none)) fun i =>
    flowCylinder (a (some i)) (ℓ (some i))
  boundary : ∀ s : ℝ, (∀ i, s ≠ x i) → ∃ K : SpaceKnot, B (u s) = coneFrame K (u s) ∧
    ∀ᶠ t : ℝ in 𝓝 s, u t ∈ conormalCone K
  norm_start : ∀ e, ‖(a e).2‖ = 1
  length_pos : ∀ e, 0 < ℓ e

namespace IsConicalDisc

variable (h : IsConicalDisc J B x u a ℓ)

include h

theorem nonempty_knot : Nonempty SpaceKnot := by
  obtain ⟨s, hs⟩ := (finite_range x).infinite_compl.nonempty
  obtain ⟨K, -⟩ := h.boundary s fun i hi => hs ⟨i, hi.symm⟩
  exact ⟨K⟩

theorem isComplex : (conicalTarget J B).IsComplex :=
  have ⟨K⟩ := h.nonempty_knot
  (isComplex_linkTarget (K := K) (p := 0) h.cylindrical).congr rfl rfl

theorem isInvariant : (conicalTarget J B).IsInvariant :=
  have ⟨K⟩ := h.nonempty_knot
  (isInvariant_linkTarget (K := K) (p := 0) h.cylindrical).congr rfl rfl

theorem start_ne_zero (e : Option (Fin k)) : (a e).2 ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_start e])

theorem growth_ne_zero (e : Option (Fin k)) : ℓ e / Real.pi ≠ 0 :=
  (div_pos (h.length_pos e) Real.pi_pos).ne'

theorem isCylinderMap (e : Option (Fin k)) :
    IsCylinderMap (flowCylinder (a e) (ℓ e)) (ℓ e / Real.pi) :=
  isCylinderMap_flowCylinder (h.start_ne_zero e) _

theorem asymptotic (e : Option (Fin k)) : IsAsymptoticToCylinder u (e.elim 0 x) (endSign e)
    (flowCylinder (a e) (ℓ e)) := by
  cases e
  exacts [h.isDisc.asymptotic_top, h.isDisc.asymptotic _]

/-- The boundary condition admits translations, and near its ends a disc moves along cylinders. -/
theorem hasEndSpeeds : (conicalTarget J B).HasEndSpeeds x u
    ((complexFrame J (a none)).inverse (0, (a none).2)) fun e => ℓ e / Real.pi := by
  have hF : IsInvariantFrame (complexFrame J) := h.isComplex.isInvariantFrame h.isInvariant
  refine IsDisc.hasEndSpeeds (T := conicalTarget J B) h.isDisc h.isComplex
    ⟨h.growth_ne_zero, fun i => h.isCylinderMap _, h.isCylinderMap _,
      fun i => ⟨_, 0, hF, fun _ _ _ => rfl⟩, ⟨_, 0, hF, fun _ _ _ => rfl, fun θ _ => ?_⟩,
      fun s hs => ?_, fun s hs => ?_⟩
  · have h0 := h.start_ne_zero none
    have h1 : (flowCylinder (a none) (ℓ none) (θ * I)).2 = (a none).2 := by simp [flowCylinder]
    rw [h.cylindrical.inverse_complexFrame_radial (h1 ▸ h0) (h.isComplex.isInvertible (h1 ▸ h0)),
      h1, h.cylindrical.inverse_complexFrame_radial h0 (h.isComplex.isInvertible h0)]
  · obtain ⟨K, hK, hs'⟩ := h.boundary s hs
    have hz : (s : ℂ) ∈ puncturedHalf x :=
      ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    show _ ∈ range (B (u s))
    rw [hK]
    exact fderivWithin_mem_range_coneFrame (((h.isDisc.contDiffOn _ hz).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)) hs'
  · obtain ⟨K, hK, hs'⟩ := h.boundary s hs
    obtain ⟨h0, t, ht, h1⟩ := hs'.self_of_nhds
    show _ ∈ range (B (u s))
    rw [hK]
    exact (mem_range_coneFrame_iff h0 ht h1).2 ⟨0, by simp, by simpa using h1⟩

/-- **Invariant functions** of the points of a disc are bounded at its ends. -/
theorem isEndBounded_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Phase → F}
    (hG : ContDiffOn ℝ ∞ G {x | x.2 ≠ 0})
    (hs : ∀ (c : ℝ) (x : Phase), 0 < c → x.2 ≠ 0 → G (scaleFibre c x) = G x)
    (e : Option (Fin k)) : IsEndBounded (endSign e) fun w => G (u (endPoint x e w)) := by
  have hσ : endSign e ≠ 0 := by rcases endSign_eq e with h | h <;> simp [h]
  obtain ⟨R, hR, hu⟩ := h.isDisc.exists_contDiffOn_exp (e.elim 0 x) hσ
  have hU := h.isCylinderMap e
  refine IsExpDecaying.isEndBounded_of_sub (endSign_eq e)
    (isExpDecaying_comp hG hs hU (endSign_eq e) hu (h.asymptotic e))
    (T := fun θ : ℝ => G (flowCylinder (a e) (ℓ e) (θ * I))) ?_
    (hG.comp (hu.mono fun w hw => ⟨hw.1, le_of_lt hw.2⟩) fun w hw =>
      h.isDisc.fibre_ne_zero _ (hR w hw.1 (le_of_lt hw.2)))
  exact hG.comp (hU.1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
    fun _ _ => hU.2.1 _

end IsConicalDisc

end KnotContact

end
