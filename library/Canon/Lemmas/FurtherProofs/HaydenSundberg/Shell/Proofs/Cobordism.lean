/-
Link cobordisms as surfaces in the shell of the four-ball.
-/
import Canon.Knot.BallSurface
import Canon.Knot.Movie
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.OnePointFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Motion
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Collar

/-!
# Cobordisms in the shell

A link cobordism is a surface in the product of the sphere with the interval, so it can be attached
to a cap in the four-ball.  Isotopic cobordisms give the same subset of the ball, up to
homeomorphisms that fix the sphere, and traces of isotopies of links change the cap only by a
homeomorphism.

## Main results

* `FurtherProofs.HaydenSundberg.carries_of_isotopicB`: isotopic cobordisms.
* `FurtherProofs.HaydenSundberg.carries_stack`: stacks of cobordisms.
* `FurtherProofs.HaydenSundberg.exists_isFamily_of_isTrace`: the family of an isotopy.
-/

open Set Metric Function Topology Knot
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair (IsFamily)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {L₂ : Link 𝓘(ℝ, E3) E3 n₂}

/-- The surface in the ball of a cobordism to the empty link is attached to the empty cap. -/
theorem ballSurface_eq {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 0}
    (C : LinkCobordism L₀ L₁) : C.ballSurface = Subtype.val '' attach (shell C.carrier) ∅ := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact ⟨_, .inl ⟨(stereoInv y, ⟨t, ht⟩), ⟨y, rfl, hy⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨_, t⟩, ⟨y, rfl, hy⟩, rfl⟩ | ⟨_, h, -⟩, rfl⟩
    · exact ⟨(y, t), ⟨hy, t.2⟩, rfl⟩
    · exact h.elim

/-- **Isotopic cobordisms** with the same cap give the same subset of the ball. -/
theorem carries_of_isotopicB {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') (T : Set B4) :
    Carries (Homeomorph.refl S3) (attach (shell S.carrier) T) (attach (shell S'.carrier) T) := by
  obtain ⟨ψ, hψ, h0, hfix, himg, -⟩ := h
  obtain ⟨A, hA, hSA⟩ := S.exists_isCompact_levels
  obtain ⟨ψ', -, -, hfix', ⟨B, hB, hout⟩, heq⟩ := exists_family_eq_on_prod ψ hψ h0 hfix hA
  obtain ⟨Ψ, γ, hΨ0, hΨ1, hγ, hγ', hΨ⟩ := exists_shellMap (Φ := (ψ' 1).toHomeomorph)
    (ψ := Homeomorph.refl _) hB (fun x hx t => hout 1 (x, t) hx)
    (fun x t ht => hfix' 1 (x, t) (.inl ht)) fun x t ht => hfix' 1 (x, t) (.inr ht)
  have hγ1 : ∀ u, γ u = u := fun u => by
    by_cases hu : u ∈ range stereoInv
    · obtain ⟨x, rfl⟩ := hu
      exact hγ x
    · exact hγ' u hu
  refine (Carries.refl T).attach Ψ hΨ0 (fun u => (hΨ1 u).trans (by rw [hγ1]; rfl)) fun p => ?_
  rw [hΨ S.carrier p]
  have : (ψ' 1).toHomeomorph '' S.carrier = S'.carrier := by
    rw [← himg]
    exact image_congr fun p hp => heq p (hSA p hp)
  rw [this]

/-- **Stacks.**  The upper one of two cobordisms is attached first. -/
theorem carries_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) (T : Set B4) :
    Carries (Homeomorph.refl S3) (attach (shell (S.stack S').carrier) T)
      (attach (shell S.carrier) (attach (shell S'.carrier) T)) := by
  rw [show shell (S.stack S').carrier = stackSet (shell S.carrier) (shell S'.carrier) from ?_]
  · exact carries_attach_stackSet _ _ _
  ext ⟨u, t⟩
  constructor
  · rintro ⟨x, rfl, ⟨h, hx⟩ | ⟨h, hx⟩⟩
    exacts [.inl ⟨h, x, rfl, hx⟩, .inr ⟨h, x, rfl, hx⟩]
  · rintro (⟨h, x, hx, h'⟩ | ⟨h, x, hx, h'⟩)
    exacts [⟨x, hx, .inl ⟨h, h'⟩⟩, ⟨x, hx, .inr ⟨h, h'⟩⟩]

/-- The product of a link with the interval. -/
theorem shell_cylinder (L : Link 𝓘(ℝ, E3) E3 n₀) :
    shell (LinkCobordism.cylinder L).carrier = (stereoInv '' L.carrier) ×ˢ univ := by
  ext ⟨u, t⟩
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, h, hx⟩, mem_univ _⟩
  · rintro ⟨⟨x, h, hx⟩, -⟩
    exact ⟨x, hx, h⟩

/-- The last level of a cobordism. -/
theorem mem_shell_one (S : LinkCobordism L₀ L₁) {u : S3} :
    (u, 1) ∈ shell S.carrier ↔ u ∈ stereoInv '' L₁.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  have h1 := (h 1 (by linarith)).1
  constructor
  · rintro ⟨x, hx, hxS⟩
    exact ⟨x, (h1 x).1 hxS, hx⟩
  · rintro ⟨x, hx, hxu⟩
    exact ⟨x, hxu, (h1 x).2 hx⟩

/-- A cobordism with any cap is collared. -/
theorem isCollared_shell (S : LinkCobordism L₀ L₁) (T : Set B4) :
    IsCollared (stereoInv '' L₀.carrier) (attach (shell S.carrier) T) := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  refine isCollared_attach hε (fun u t ht => ?_) T
  constructor
  · rintro ⟨x, hx, hxS⟩
    exact ⟨x, ((h t ht).1 x).1 hxS, hx⟩
  · rintro ⟨x, hx, hxu⟩
    exact ⟨x, hxu, ((h t ht).1 x).2 hx⟩

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- **Isotopy extension.**  The levels of the trace of an isotopy correspond to the first link under
a family of homeomorphisms of the sphere. -/
theorem exists_isFamily_of_isTrace
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) :
    ∃ Θ : unitInterval → S3 ≃ₜ S3, IsFamily Θ ∧ (∀ u, Θ 0 u = u) ∧
      ∀ (t : unitInterval) (u : S3),
        u ∈ stereoInv '' F.link.carrier ↔ (Θ t u, (t : ℝ)) ∈ shell E.carrier := by
  obtain ⟨hΦ, hΦ0, -, hE⟩ := h
  let C : ℝ → Link (𝓡 3) S3 F.n := fun t => (Φ t).toSphere
  have hC : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => (C p.1 i p.2 : E4) := fun i =>
    (contDiff_coe_stereoInv.comp (hΦ i)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨θ, hθ, -, hθ0, hθu⟩ := IsotopyExtension.exists_homeomorph_family_sphere
    (F := fun u i t => C u i t) Real.two_pi_pos hC (fun u i t => (C u).periodic i t)
    (fun u _ i j s t hst => (C u).injective hst) fun u _ i t => by
      have h1 := IsotopyTrack.hasDerivAt_velT (F := fun u i t => (C u i t : E4)) hC u i t
      have h2 : deriv (fun t => (C u i t : E4)) t =
        IsotopyTrack.velT (fun u i t => (C u i t : E4)) u i t := h1.deriv
      rw [← h2]
      exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        (((C u).contMDiff i).mdifferentiableAt (by simp)) ((C u).mfderiv_ne_zero i t)
  have hc : Continuous fun p : unitInterval × S3 => θ p.1 p.2 :=
    hθ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨fun t => θ t, hc, hθ0, fun t u => ?_⟩
  have hmem : ∀ v, (v, (t : ℝ)) ∈ shell E.carrier ↔ ∃ i s, C t i s = v := fun v => by
    constructor
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hE t t.2 x).1 hx)
      exact ⟨i, s, rfl⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨_, rfl, (hE t t.2 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)⟩
  rw [hmem, ← hΦ0]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, s, (hθu t t.2 i s).symm⟩
  · rintro ⟨i, s, h⟩
    rw [← hθu t t.2 i s] at h
    exact ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, (θ t).injective h⟩

end FurtherProofs.HaydenSundberg
