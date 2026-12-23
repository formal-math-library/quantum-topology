import Canon.Bridge.Proofs.Virtual.SurfaceLinkGauss
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SurfaceFamilies

/-!
# Regular projections of links over a surface

`Canon.SurfaceFamily.IsGenericAt` says that the projection of a link that moves in an oriented
interval bundle over a surface is in general position at one time;
`Virtual.SurfaceLink.IsRegular` says that the projection of a link in the thickening of a closed
oriented surface is regular. Both ask for immersed projected curves, transversal double points and
no triple points. They agree for every link at every time at which both can be asked.

## Main results

* `Published2.Links.Virtual.isGenericAt_iff_isRegular`: a moving link, at any time, and a link in
  a thickened surface with the same projection are both in general position or both not.
* `Published2.Links.Virtual.exists_surfaceFamily`: every link in a thickened surface occurs, as a
  moving link at rest.
* `Published2.Links.Virtual.exists_surfaceLink`: a moving link in a thickened closed oriented
  surface occurs at each time at which every component of the surface lies under the link.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Published2.Links.Virtual

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  {hM : Module.finrank ℝ E' = 3} {o : Canon.ManifoldOrientation J M} {p : M → F}
  {A : Canon.FibreAtlas I J hM o p} {G : Canon.SurfaceFamily A} {τ : ℝ}
  {P : Virtual.SurfaceLink} {e : P.S ≃ₘ⟮P.model, I⟯ F} {hn : P.n = G.numComponents}

/-- The velocity of the projection of a moving link, whose curves have period one, in terms of the
tangent vector of the same projection with period `2π`. -/
theorem velocity_eq
    (h : ∀ i t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t))) (i : Fin P.n) (t : ℝ) :
    G.velocity τ (Fin.cast hn i, t) =
      (2 * π) • (mfderiv P.model I e (P.proj i (2 * π * t)) (P.tangent i (2 * π * t)) : E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) P.model (P.proj i) (2 * π * t) :=
    ((contMDiff_fst.comp (P.link.contMDiff i)).mdifferentiable (by simp)) _
  have hl : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) t :=
    mdifferentiableAt_iff_differentiableAt.2 hl.differentiableAt
  have h3 : MDifferentiableAt P.model I e (P.proj i (2 * π * t)) := e.mdifferentiable (by simp) _
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) t (1 : ℝ) =
      (2 * π) • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    exact hl.deriv
  let c : ℝ → ℝ := fun s => 2 * π * s
  have hcomp : (fun u => G.shadow (Fin.cast hn i) (τ, u)) = e ∘ (P.proj i ∘ c) := funext (h i)
  let A : P.E →L[ℝ] E := mfderiv P.model I e (P.proj i (c t))
  let B : ℝ →L[ℝ] P.E := mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) (c t)
  let C : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c t
  have hC : C 1 = (2 * π) • (1 : ℝ) := hd
  have e1 : mfderiv 𝓘(ℝ, ℝ) I (e ∘ (P.proj i ∘ c)) t = A.comp (B.comp C) :=
    (mfderiv_comp t h3 (h1.comp t h2)).trans
      (congrArg (fun D : ℝ →L[ℝ] P.E => A.comp D) (mfderiv_comp t h1 h2))
  show (mfderiv 𝓘(ℝ, ℝ) I (fun u => G.shadow (Fin.cast hn i) (τ, u)) t : ℝ →L[ℝ] _) (1 : ℝ) =
    (2 * π) • A (B 1)
  rw [hcomp]
  refine Eq.trans (congrArg (fun D : ℝ →L[ℝ] E => D 1) e1) ?_
  show A (B (C 1)) = _
  rw [hC, map_smul, map_smul]

/-- Two parameters over one point of the surface are parameters of the same point of the link
exactly when the heights agree. -/
theorem sameParam_iff {i j : Fin P.n} {s t : ℝ}
    (hp : P.proj i (2 * π * s) = P.proj j (2 * π * t)) :
    Canon.SameParam (Fin.cast hn i, s) (Fin.cast hn j, t) ↔
      P.height i (2 * π * s) = P.height j (2 * π * t) := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hij, k, hk⟩
    obtain rfl : i = j := Fin.cast_injective hn hij
    obtain rfl : t = s + k := hk
    rw [show 2 * π * (s + k) = 2 * π * s + k * (2 * π) by ring]
    exact (P.tangent_add_int_mul i _ k).2.1.symm
  · intro hh
    obtain ⟨rfl, k, hk⟩ := P.eq_or_of_proj_eq hp hh
    refine ⟨rfl, -k, mul_left_cancel₀ h2π ?_⟩
    push_cast
    linear_combination -hk

/-- Two branches of a moving link meet on the surface exactly when the two points of the link in
the thickened surface have the same projection and different heights. -/
theorem isMeeting_iff
    (h : ∀ i t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t))) (i j : Fin P.n)
    (s t : ℝ) :
    G.IsMeeting τ (Fin.cast hn i, s) (Fin.cast hn j, t) ↔
      P.proj i (2 * π * s) = P.proj j (2 * π * t) ∧
        P.height i (2 * π * s) ≠ P.height j (2 * π * t) := by
  rw [Canon.SurfaceFamily.IsMeeting, h i s, h j t]
  refine (and_congr_left' e.injective.eq_iff).trans ?_
  exact and_congr_right fun hp => not_congr (sameParam_iff hp)

/-- The velocities of two branches over one point of the surface are independent exactly when the
two tangent vectors are. -/
theorem linearIndependent_velocity_iff
    (h : ∀ i t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t))) {i j : Fin P.n}
    {s t : ℝ} (hp : P.proj i (2 * π * s) = P.proj j (2 * π * t)) :
    LinearIndependent ℝ ![G.velocity τ (Fin.cast hn i, s), G.velocity τ (Fin.cast hn j, t)] ↔
      LinearIndependent ℝ (M := P.E) ![P.tangent i (2 * π * s), P.tangent j (2 * π * t)] := by
  rw [velocity_eq h, velocity_eq h]
  let D : P.S → (P.E →L[ℝ] E) := fun y => mfderiv P.model I e y
  have hA : Function.Injective ((2 * π) • D (P.proj i (2 * π * s))).toLinearMap := fun x y hxy =>
    (e.mfderivToContinuousLinearEquiv (by simp) (P.proj i (2 * π * s))).injective
      (smul_right_injective E (mul_pos two_pos pi_pos).ne' hxy)
  have hfun : (![(2 * π) • D (P.proj i (2 * π * s)) (P.tangent i (2 * π * s)),
      (2 * π) • D (P.proj j (2 * π * t)) (P.tangent j (2 * π * t))] : Fin 2 → E) =
      ((2 * π) • D (P.proj i (2 * π * s))).toLinearMap ∘
        (![P.tangent i (2 * π * s), P.tangent j (2 * π * t)] : Fin 2 → P.E) := by
    funext k
    fin_cases k
    · rfl
    · exact congrArg (fun B : P.E →L[ℝ] E => (2 * π) • B (P.tangent j (2 * π * t)))
        (congrArg D hp.symm)
  show LinearIndependent ℝ (![(2 * π) • D (P.proj i (2 * π * s)) (P.tangent i (2 * π * s)),
      (2 * π) • D (P.proj j (2 * π * t)) (P.tangent j (2 * π * t))] : Fin 2 → E) ↔ _
  rw [hfun]
  exact LinearMap.linearIndependent_iff_of_injOn _ hA.injOn

/-- **General position of a moving link at one time is regularity of the projection.** If a link
that moves in an interval bundle over a surface has at the time `τ` the same projection as a link
in the thickening of a closed oriented surface, read through a diffeomorphism of the surfaces and
with period one in place of `2π`, then its projection is in general position at this time exactly
when the projection of the link in the thickened surface is regular. -/
theorem isGenericAt_iff_isRegular
    (h : ∀ i t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t))) :
    G.IsGenericAt τ ↔ P.IsRegular := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hpar : ∀ s : ℝ, ∃ s', s = 2 * π * s' := fun s => ⟨s / (2 * π), (mul_div_cancel₀ s h2π).symm⟩
  have hcast : ∀ a : Fin G.numComponents × ℝ, ∃ (i : Fin P.n) (s : ℝ), a = (Fin.cast hn i, s) :=
    fun a => ⟨Fin.cast hn.symm a.1, a.2, rfl⟩
  have hzero : ∀ (i : Fin P.n) (s : ℝ),
      G.velocity τ (Fin.cast hn i, s) = 0 ↔ P.tangent i (2 * π * s) = 0 := fun i s => by
    rw [velocity_eq h]
    exact (smul_eq_zero_iff_right (R := ℝ) (M := E) h2π).trans
      (e.mfderivToContinuousLinearEquiv (by simp) (P.proj i (2 * π * s))).map_eq_zero_iff
  constructor
  · intro hG
    refine ⟨fun i s h0 => ?_, fun i j k s t u hst htu => ?_, fun i j s t hst hne => ?_⟩
    · obtain ⟨s, rfl⟩ := hpar s
      exact hG.immersed _ ((hzero i s).2 h0)
    · obtain ⟨s, rfl⟩ := hpar s
      obtain ⟨t, rfl⟩ := hpar t
      obtain ⟨u, rfl⟩ := hpar u
      by_contra! hne
      exact hne.2.1 ((sameParam_iff htu).1 (hG.noTriple _ _ _
        ((isMeeting_iff h i j s t).2 ⟨hst, hne.1⟩)
        ((isMeeting_iff h i k s u).2 ⟨hst.trans htu, hne.2.2⟩)))
    · obtain ⟨s, rfl⟩ := hpar s
      obtain ⟨t, rfl⟩ := hpar t
      exact (linearIndependent_velocity_iff h hst).1
        (hG.transverse _ _ ((isMeeting_iff h i j s t).2 ⟨hst, hne⟩))
  · intro hP
    refine ⟨fun a => ?_, fun a b hab => ?_, fun a b c hab hac => ?_⟩
    · obtain ⟨i, s, rfl⟩ := hcast a
      exact fun h0 => hP.1 i _ ((hzero i s).1 h0)
    · obtain ⟨i, s, rfl⟩ := hcast a
      obtain ⟨j, t, rfl⟩ := hcast b
      obtain ⟨hst, hne⟩ := (isMeeting_iff h i j s t).1 hab
      exact (linearIndependent_velocity_iff h hst).2 (hP.2.2 i j _ _ hst hne)
    · obtain ⟨i, s, rfl⟩ := hcast a
      obtain ⟨j, t, rfl⟩ := hcast b
      obtain ⟨k, u, rfl⟩ := hcast c
      obtain ⟨hst, hne⟩ := (isMeeting_iff h i j s t).1 hab
      obtain ⟨hsu, hne'⟩ := (isMeeting_iff h i k s u).1 hac
      have htu := hst.symm.trans hsu
      exact (sameParam_iff htu).2
        (((hP.2.1 i j k _ _ _ hst htu).resolve_left hne).resolve_right hne')

end Projection

/-- Every link in the thickening of a closed oriented surface occurs in
`isGenericAt_iff_isRegular`: it is a moving link at rest in the thickening of a surface charted over
the plane. Its projection is regular exactly when that moving link is in general position at any
one time. -/
theorem exists_surfaceFamily (P : Virtual.SurfaceLink) :
    ∃ (S : Canon.ClosedOrientedManifold 2) (A : Canon.SurfaceAtlas S) (G : Canon.SurfaceFamily A)
      (e : P.S ≃ₘ⟮P.model, 𝓡 2⟯ S.carrier) (hn : P.n = G.numComponents),
      (∀ i τ t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t)) ∧
        G.level (Fin.cast hn i) (τ, t) = P.height i (2 * π * t)) ∧
      ∀ τ, G.IsGenericAt τ ↔ P.IsRegular := by
  obtain ⟨L, e, -, hn, hl⟩ := P.exists_isModelledBy
  obtain ⟨A⟩ := Canon.nonempty_fibreAtlas_thickenedSurface L.surface Canon.finrank_thickenedModel
  exact ⟨L.surface, A, L.link.restingFamily A, e, hn, fun i _ t => hl i t,
    fun τ => isGenericAt_iff_isRegular (e := e) (hn := hn) fun i t => (hl i t).1⟩

/-- A link that moves in the thickening of a closed oriented surface occurs in
`isGenericAt_iff_isRegular` at each time at which every component of the surface lies under the
link: it is then a link in the thickened surface, with the same projection and the same heights. -/
theorem exists_surfaceLink {S : Canon.ClosedOrientedManifold 2} {A : Canon.SurfaceAtlas S}
    (G : Canon.SurfaceFamily A) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hG : ∀ x : S.carrier, ∃ i t, G.shadow i (τ, t) ∈ connectedComponent x) :
    ∃ (P : Virtual.SurfaceLink) (e : P.S ≃ₘ⟮P.model, 𝓡 2⟯ S.carrier)
      (hn : P.n = G.numComponents),
      (∀ i t, G.shadow (Fin.cast hn i) (τ, t) = e (P.proj i (2 * π * t)) ∧
        G.level (Fin.cast hn i) (τ, t) = P.height i (2 * π * t)) ∧
      (G.IsGenericAt τ ↔ P.IsRegular) := by
  obtain ⟨P, e, -, hn, hl⟩ := Virtual.SurfaceLink.exists_models ⟨S, G.linkAt hτ, hG⟩
  exact ⟨P, e, hn, hl, isGenericAt_iff_isRegular (e := e) (hn := hn) fun i t => (hl i t).1⟩

end Published2.Links.Virtual
