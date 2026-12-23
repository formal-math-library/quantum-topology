import Canon.Lemmas.Links2.Collar.BoundaryCollar
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.CollarActionLevel

/-!
# Framed links above and below a height of a collar

A framed link of a manifold can be pushed below any given height of a collar of the boundary.  If a
framed link `K` of the manifold is below the height `a`, and a framed link `L` of the thickened
surface is above it, then the class of `L` acts on that of `K` by the union of `K` with the copy of
`L` in the collar.

## Main results

* `Published2.Collar.IsBoundaryCollar.shift`: a collar of the boundary, moved along the line.
* `Published2.Collar.IsBoundaryCollar.exists_mk_eq_below`: a framed link pushed below a height.
* `Published2.Collar.collarAction_mk_mk_of_height`: the action of a link above a height on a link
  below it.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Collar

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

/-- The part of a moved collar over a set of heights. -/
theorem image_shift {F M : Type*} (e : F × ℝ → M) (c : ℝ) (S : Set ℝ) :
    (fun p : F × ℝ => e (p.1, p.2 + c)) '' {p | p.2 ∈ S} = e '' {p | p.2 - c ∈ S} := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2 + c), by simpa using hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2 - c), hp, by simp⟩

/-- A collar of the boundary, moved along the line, is a collar of the boundary. -/
theorem IsBoundaryCollar.shift [T2Space M] [LocallyCompactSpace M] (h : IsBoundaryCollar oF o e)
    (c : ℝ) : IsBoundaryCollar oF o fun p : F × ℝ => e (p.1, p.2 + c) := by
  have := h.compactSpace
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ := isBoundaryCollar_iff.1 h
  have hsm : ContDiff ℝ ∞ fun t : ℝ => t + c := contDiff_id.add contDiff_const
  have hd : ∀ t : ℝ, 0 < deriv (fun s : ℝ => s + c) t := fun t => by
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  have hshift : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + c :=
    (⟨Equiv.addRight c, hsm.contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).isLocalDiffeomorph
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) fun t : ℝ => t + c) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl I F ∞).isLocalDiffeomorph hshift
  have himage : ∀ t : ℝ, (fun p : F × ℝ => e (p.1, p.2 + c)) '' {p | t < p.2} =
      e '' {p | t + c < p.2} := fun t => by
    have := image_shift e c (Ioi t)
    simpa only [mem_Ioi, lt_sub_iff_add_lt] using this
  refine isBoundaryCollar_iff.2 ⟨⟨fun p => IsLocalDiffeomorphAt.comp I' M (hloc p) (h₁ _),
    Collar.injective_level h₂ hd, Collar.preserves_level h₁.contMDiff h₃ hsm hd⟩, fun t => ?_,
    fun K hK => ?_⟩
  · rw [himage]
    exact h₄ _
  · obtain ⟨t, ht⟩ := h₅ K hK
    exact ⟨t - c, by rwa [himage, sub_add_cancel]⟩

/-- **Pushing a link below a height.**  Every framed link of the manifold has the class of one that
does not meet the part of the collar from the height `a` on. -/
theorem IsBoundaryCollar.exists_mk_eq_below [T2Space M] [LocallyCompactSpace M]
    (h : IsBoundaryCollar oF o e) (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ)
    (K : FramedLink I' M) :
    ∃ K' : FramedLink I' M, Disjoint (e '' {p | a ≤ p.2}) (K' : Set M) ∧
      SkeinModule.mk o R A K' = SkeinModule.mk o R A K := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (h.shift (a - 1)).1
  have hs := Collar.contMDiff_shrink h₁ h₂ h₄
  have hi := Collar.injective_shrink h₂
  have ho := Collar.preserves_shrink h₁ h₂ h₃ h₄
  refine ⟨K.map (Collar.shrink fun p : F × ℝ => e (p.1, p.2 + (a - 1))), ?_, ?_⟩
  · rw [FramedLink.coe_map hs hi ho]
    have := Collar.disjoint_image_push h₂ Collar.squeeze_lt_one (S := Ici 1) (fun s hs => hs)
      (K : Set M)
    rw [image_shift] at this
    refine this.mono_left (image_mono fun p hp => ?_)
    have hp' : a ≤ p.2 := hp
    show (1 : ℝ) ≤ p.2 - (a - 1)
    linarith
  · rw [← SkeinModule.map_mk hs hi ho, Collar.map_shrink R A h₁ h₂ h₃ h₄]
    rfl

/-- The change of heights which is the identity from `b` on and has values greater than `a`. -/
private def above (a b t : ℝ) : ℝ := b - (b - a) * Collar.squeeze ((b - t) / (b - a))

private theorem above_of_le {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : above a b t = t := by
  have h0 : (b - t) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [above, Collar.squeeze_of_nonpos h0, mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]
  ring

private theorem lt_above {a b : ℝ} (hab : a < b) (t : ℝ) : a < above a b t := by
  have := mul_lt_mul_of_pos_left (Collar.squeeze_lt_one ((b - t) / (b - a))) (sub_pos.2 hab)
  unfold above
  linarith

private theorem contDiff_above (a b : ℝ) : ContDiff ℝ ∞ (above a b) :=
  contDiff_const.sub (contDiff_const.mul (Collar.contDiff_squeeze.comp
    ((contDiff_const.sub contDiff_id).div_const _)))

private theorem deriv_above_pos {a b : ℝ} (hab : a < b) (t : ℝ) : 0 < deriv (above a b) t := by
  have h1 : HasDerivAt (fun t : ℝ => (b - t) / (b - a)) (-1 / (b - a)) t := by
    simpa using ((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)
  have h2 := ((Collar.contDiff_squeeze.differentiable (by simp)
    ((b - t) / (b - a))).hasDerivAt.comp t h1).const_mul (b - a)
  have h3 := (hasDerivAt_const t b).sub h2
  have h4 : deriv (above a b) t = deriv Collar.squeeze ((b - t) / (b - a)) := by
    refine h3.deriv.trans ?_
    field_simp [(by linarith : b - a ≠ 0)]
    ring
  rw [h4]
  exact Collar.deriv_squeeze_pos _

/-- **A link above a height acts on a link below it.**  If the framed link `L` of the thickened
surface is above the height `a`, and the framed link `K` of the manifold does not meet the part of
the collar from this height on, then the class of `L` acts on that of `K` by the class of the framed
link `e (L) ∪ K`. -/
theorem collarAction_mk_mk_of_height [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) (R : Type*)
    [CommRing R] (A : Rˣ) {a : ℝ} {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {K W : FramedLink I' M}
    (hL : (L : Set (F × ℝ)) ⊆ {q | a < q.2}) (hK : Disjoint (e '' {q | a ≤ q.2}) (K : Set M))
    (hW : (W : Set M) = e '' (L : Set (F × ℝ)) ∪ (K : Set M)) :
    collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L) (SkeinModule.mk o R A K) =
      SkeinModule.mk o R A W := by
  obtain ⟨b, hab, hb⟩ : ∃ b, a < b ∧ ∀ q ∈ (L : Set (F × ℝ)), b ≤ q.2 := by
    rcases (L : Set (F × ℝ)).eq_empty_or_nonempty with h0 | h0
    · exact ⟨a + 1, by linarith, by simp [h0]⟩
    · obtain ⟨q, hq, hmin⟩ := L.isCompact_coe.exists_isMinOn h0 continuous_snd.continuousOn
      exact ⟨q.2, hL hq, fun p hp => hmin hp⟩
  obtain ⟨V, hV, hact⟩ := h.exists_collarAction_mk_level R A (le_max_right a 1) L
    (hK.mono_left (image_mono fun p hp => (le_max_left a 1).trans hp))
  rw [hact]
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (Collar.contDiff_lift_add _) (contDiff_above a b) (Collar.deriv_lift_add_pos _)
    (deriv_above_pos hab) (S := Ioi a) (fun u t => ?_)
    (hK.mono_left (image_mono fun p (hp : a < p.2) => hp.le)) L hV ?_
  · have h1 : a < Collar.lift t + max a 1 := by
      linarith [Collar.one_lt_lift t, le_max_left a 1]
    have h2 := Height.lt_mix (h₀ := fun t => Collar.lift t + max a 1) (h₁ := above a b) h1
      (lt_above hab t) u
    have h3 : (1 - Real.smoothTransition u) * a + Real.smoothTransition u * a = a := by ring
    rw [mem_Ioi]
    linarith
  · rw [hW]
    congr 1
    refine image_congr fun q hq => ?_
    rw [above_of_le hab (hb q hq)]

end Published2.Collar
