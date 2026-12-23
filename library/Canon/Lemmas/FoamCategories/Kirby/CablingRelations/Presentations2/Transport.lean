/-
Cabling functors carried along compactly supported isotopies of tubes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Lasagna.Twist.ShellTransport

/-!
# Cabling functors along isotopies of tubes

If the end of a compactly supported isotopy of space carries the solid tori of a tube `T` to those
of `T'`, as parametrised, it carries the framed cables of `T` to those of `T'`, the annuli born
and dying between parallels and the handled cylinders to those of `T'`, and shells over them to
shells.  So a cabling functor of `T` is one of `T'`, its isomorphisms followed by those of the
diffeomorphism of the sphere.

## Main results

* `FoamCat.KirbyColour.isMappedTo_framedCable_of_parallels`,
  `FoamCat.KirbyColour.isMappedTo_framedCable`: the framed cables correspond.
* `FoamCat.KirbyColour.IsCablingFunctor.of_isotopy`: the cabling functor is carried.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff DirectSum
open Lasagna (copyRadius)
open Set

namespace FoamCat.KirbyColour

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere `S³`. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) E3 n} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {h : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- The places of the parallels lie in the open unit disc. -/
theorem norm_copyRadius_lt_one (j : ℕ) : ‖(copyRadius j : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Lasagna.Strand.copyRadius_pos j).le, copyRadius,
    div_lt_one (by positivity)]
  linarith

/-- Framed cables correspond under a diffeomorphism of the sphere that extends one of space
carrying the parallels to the parallels and their fields to their fields. -/
theorem isMappedTo_framedCable_of_parallels
    (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x)) (m : Fin n → ℕ)
    (hc : ∀ (a : Fin (Fintype.card (Parallel m))) (t : ℝ),
      alternatingCable T' m a t = h (alternatingCable T m a t))
    (hf : ∀ (a : Parallel m) (t : ℝ),
      tangentMap (𝓡 3) (𝓡 3) Ξ (T.toSphere.parallelField (copyRadius a.2) Complex.I a.1 t) =
        T'.toSphere.parallelField (copyRadius a.2) Complex.I a.1 t) :
    (framedCable T m).IsMappedTo Ξ (framedCable T' m) := by
  have hc : ∀ i, (Ξ ∘ (alternatingCable T m).toSphere i : ℝ → S3) =
      (alternatingCable T' m).toSphere i := fun i => funext fun t => by
    show Ξ (Knot.stereoInv _) = Knot.stereoInv _
    rw [hΞ, hc]
  have key : ∀ i (t a : ℝ), tangentMap (𝓡 3) (𝓡 3) Ξ ⟨(alternatingCable T m).toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T m).toSphere i) t (1 : ℝ)⟩ =
      ⟨(alternatingCable T' m).toSphere i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T' m).toSphere i) t (1 : ℝ)⟩ := by
    intro i t a
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T m).toSphere i) t :=
      ((alternatingCable T m).toSphere.contMDiff i).mdifferentiable (by simp) _
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T' m).toSphere i) t =
        (mfderiv (𝓡 3) (𝓡 3) Ξ ((alternatingCable T m).toSphere i t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((alternatingCable T m).toSphere i) t) := by
      rw [← hc i]
      exact mfderiv_comp t (Ξ.mdifferentiable (by simp) _) hd
    refine Bundle.TotalSpace.ext (congrFun (hc i) t) (heq_of_eq ?_)
    rw [e]
    exact map_smul _ _ _
  have key' := fun i t => hf ((Fintype.equivFin (Parallel m)).symm i) t
  constructor
  · ext v
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, key i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, key i t a⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, key' i _⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, key' i _⟩

section Carried

variable (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → h (T i (t, w)) = T' i (t, w))
include hT

/-- The parallels of the carried tube are the images of the parallels. -/
theorem alternatingCable_apply_of_isotopy (m : Fin n → ℕ) (a : Fin (Fintype.card (Parallel m)))
    (t : ℝ) : alternatingCable T' m a t = h (alternatingCable T m a t) :=
  (hT _ _ _ (norm_copyRadius_lt_one _).le).symm

/-- The framed cables of the carried tube are the images of the framed cables. -/
theorem isMappedTo_framedCable (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x))
    (m : Fin n → ℕ) : (framedCable T m).IsMappedTo Ξ (framedCable T' m) := by
  have hTs : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Ξ (T.toSphere i (t, w)) = T'.toSphere i (t, w) := fun i t w hw => by
    show Ξ (Knot.stereoInv (T i (t, w))) = Knot.stereoInv (T' i (t, w))
    rw [hΞ, hT i t w hw]
  exact isMappedTo_framedCable_of_parallels hΞ m (alternatingCable_apply_of_isotopy hT m)
    fun a t => Lasagna.tangentMap_parallelField hTs (norm_copyRadius_lt_one _) _ _ _

/-- Turned strip pictures are carried. -/
theorem image_pictureParts {m : Fin n → ℕ} (i : Fin n) {γ : Parallel m → ℝ → ℝ} {c : ℝ → ℝ × ℝ}
    (hγ : ∀ a τ, γ a τ ∈ Ioo (0 : ℝ) 1) (hc : ∀ u, (c u).1 ∈ Ioo (0 : ℝ) 1) :
    Knot.spaceProd h '' (strandPart T γ ∪ arcPart T i c) = strandPart T' γ ∪ arcPart T' i c := by
  have hr : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ‖(r : ℂ)‖ ≤ 1 := fun hr => by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  ext ⟨x, τ⟩
  constructor
  · rintro ⟨⟨y, σ⟩, hy, e⟩
    rw [← e, Knot.spaceProd_apply]
    rcases hy with ⟨a, t, ha⟩ | ⟨u, t, hu, hy⟩
    · refine Or.inl ⟨a, t, ?_⟩
      show h y = _
      rw [show y = _ from ha, hT _ _ _ (hr (hγ a σ))]
    · refine Or.inr ⟨u, t, hu, ?_⟩
      show h y = _
      rw [show y = _ from hy, hT _ _ _ (hr (hc u))]
  · rintro (⟨a, t, ha⟩ | ⟨u, t, hu, hx⟩)
    · refine ⟨(T a.1 (t, (γ a τ : ℂ)), τ), Or.inl ⟨a, t, rfl⟩, Prod.ext ?_ rfl⟩
      exact (hT _ _ _ (hr (hγ a τ))).trans ha.symm
    · refine ⟨(T i (t, ((c u).1 : ℂ)), τ), Or.inr ⟨u, t, hu, rfl⟩, Prod.ext ?_ rfl⟩
      exact (hT _ _ _ (hr (hc u))).trans hx.symm

variable {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- An annulus born between parallels is carried to one. -/
theorem IsPairBirth.of_isotopy
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (hS : IsPairBirth T m i j S)
    {S' : Knot.LinkCobordism (alternatingCable T' m) (alternatingCable T' (addPair m i))}
    (e : S'.carrier = Knot.spaceProd h '' S.carrier) : IsPairBirth T' m i j S' := by
  obtain ⟨hj, γ, c, hp, hc⟩ := hS
  exact ⟨hj, γ, c, hp, by
    rw [e, hc, image_pictureParts hT i (fun a τ => (hp.1 a).2 τ)
      fun u => (hp.2.2.2.2.2.2.2.1 u).1]⟩

/-- An annulus dying between parallels is carried to one. -/
theorem IsPairDeath.of_isotopy
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (hS : IsPairDeath T m i j S)
    {S' : Knot.LinkCobordism (alternatingCable T' (addPair m i)) (alternatingCable T' m)}
    (e : S'.carrier = Knot.spaceProd h '' S.carrier) : IsPairDeath T' m i j S' := by
  obtain ⟨hj, γ, c, hp, hc⟩ := hS
  refine ⟨hj, γ, c, hp, ?_⟩
  rw [e, hc, ← image_pictureParts hT i (fun a τ => (hp.1 a).2 τ)
    fun u => (hp.2.2.2.2.2.2.2.1 u).1]
  ext ⟨x, τ⟩
  constructor
  · rintro ⟨⟨y, σ⟩, hy, e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
    exact ⟨_, hy, rfl⟩
  · rintro ⟨⟨y, σ⟩, hy, e'⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    obtain rfl : σ = 1 - τ := e2
    exact ⟨(y, τ), hy, Prod.ext e1 rfl⟩

/-- A cylinder with a handle on a parallel is carried to one. -/
theorem IsHandledCylinder.of_isotopy {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    (hS : IsHandledCylinder T m a S)
    {S' : Knot.LinkCobordism (alternatingCable T' m) (alternatingCable T' m)}
    (e : S'.carrier = Knot.spaceProd h '' S.carrier) : IsHandledCylinder T' m a S' := by
  obtain ⟨φ, hcyl, hdisc, hrange, hout, hin⟩ := hS
  set H := Knot.spaceProd h
  have hflat : {q : E3 × ℝ | q.1 ∈ (alternatingCable T' m).carrier} =
      H '' {q : E3 × ℝ | q.1 ∈ (alternatingCable T m).carrier} := by
    ext ⟨x, τ⟩
    rw [mem_ofPred_eq]
    rw [Knot.LinkCobordism.mem_carrier_image_link h (alternatingCable_apply_of_isotopy hT m)]
    exact ⟨fun hx => ⟨(h.symm x, τ), hx, H.apply_symm_apply (x, τ)⟩, fun ⟨q, hq, e'⟩ => by
      rw [show h.symm x = q.1 by
        rw [← show h q.1 = x from congrArg Prod.fst e', h.symm_apply_apply]]
      exact hq⟩
  refine ⟨φ.trans H, ?_⟩
  dsimp only
  have himg : ∀ P : Set (E3 × ℝ), φ.trans H '' P = H '' (φ '' P) := fun P => by
    rw [image_image]; rfl
  refine ⟨hcyl, ?_, fun p hp => ?_, ?_, ?_⟩
  · rw [himg, himg, hflat, ← image_inter (f := ⇑H) H.injective, hdisc]
  · obtain ⟨t, ht⟩ := hrange p hp
    refine ⟨t, ?_⟩
    show T' a.1 (_, _) = h (φ p).1
    rw [← ht]
    exact (hT _ _ _ (norm_copyRadius_lt_one _).le).symm
  · rw [himg, hflat, e, ← image_sdiff (f := ⇑H) H.injective, ← image_sdiff (f := ⇑H) H.injective, hout]
  · rw [himg, himg, e, ← image_inter (f := ⇑H) H.injective, hin]

end Carried

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- An image of classes by a shell, moved by the isomorphisms of a diffeomorphism of the sphere. -/
theorem isShellImage_transport {A : Lasagna.Theory.{0} k 2} {K K' K₁ K₁' : Lasagna.SphereLink}
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} {E₁ : Lasagna.Diagram (fun _ : Unit => K₁) K₁'}
    {τ : ∀ p, A.space K p ≃ₗ[k] A.space K₁ p} {τ' : ∀ p, A.space K' p ≃ₗ[k] A.space K₁' p}
    (hE : ∀ p (x : A.space K p),
      DirectSum.of (fun q => A.space K₁' q) (E₁.surface.degree 2 fun _ => p)
          (A.evaluate E₁ (fun _ => p) fun _ => τ p x) =
        DirectSum.of (fun q => A.space K₁' q) (E.surface.degree 2 fun _ => p)
          (τ' _ (A.evaluate E (fun _ => p) fun _ => x)))
    {p q : ℤ × ℤ} {x : A.space K p} {y : A.space K' q} (h : IsShellImage E x y) :
    IsShellImage E₁ (τ p x) (τ' q y) := by
  have h' := congrArg (DirectSum.map fun r => (τ' r).toLinearMap.toAddMonoidHom) h
  rw [DirectSum.map_of, DirectSum.map_of] at h'
  exact (hE p x).trans h'

/-- **A cabling functor is carried along an isotopy of tubes.**  If the end of a compactly
supported isotopy of space carries the solid tori of `T` to those of `T'`, as parametrised, every
cabling functor of `T` is one of `T'`. -/
theorem IsCablingFunctor.of_isotopy {A : Lasagna.Theory.{0} k 2} {Φ : MultilinearFunctor k n}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hΦ : IsCablingFunctor A T Φ d) {Θ : ℝ → E3 → E3}
    (hΘ : Manifold.IsSupportedFamily univ Θ)
    (hΘT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Θ 1 (T i (t, w)) = T' i (t, w)) :
    IsCablingFunctor A T' Φ d := by
  obtain ⟨h, Ξ, hh, hi, hΞ⟩ := hΘ.exists_sphereEnd
  have hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → h (T i (t, w)) = T' i (t, w) := fun i t w hw => by
    rw [hh, hΘT i t w hw]
  have hΞh : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x) := fun x => by rw [hΞ, hh]
  obtain ⟨η, hcup, hcap, hdot⟩ := hΦ.exists_cableIso
  let τ : ∀ (m : Fin n → ℕ) (p : ℤ × ℤ), A.space (framedCable T m) p ≃ₗ[k]
      A.space (framedCable T' m) p := fun m =>
    A.transport Ξ (Lasagna.preserves_of_isotopicRefl hi) _ _ (isMappedTo_framedCable hT hΞh m)
  refine ⟨⟨fun t m p => (η t m p).trans (τ m _), ?_, ?_, ?_⟩⟩
  · intro t m i j hj
    obtain ⟨S, E, hS, hE, hη⟩ := hcup t m i j hj
    obtain ⟨S', hS'⟩ := S.exists_spaceMap h (alternatingCable_apply_of_isotopy hT m)
      (alternatingCable_apply_of_isotopy hT (addPair m i))
    obtain ⟨E', hE', hev⟩ := hE.exists_carried hi hΞh (isMappedTo_framedCable hT hΞh m)
      (isMappedTo_framedCable hT hΞh (addPair m i)) hS'
    exact ⟨S', E', hS.of_isotopy hT hS', hE', fun p x =>
      isShellImage_transport (τ := τ m) (τ' := τ _) (hev A) (hη p x)⟩
  · intro t m i j hj
    obtain ⟨S, E, hS, hE, hη⟩ := hcap t m i j hj
    obtain ⟨S', hS'⟩ := S.exists_spaceMap h (alternatingCable_apply_of_isotopy hT (addPair m i))
      (alternatingCable_apply_of_isotopy hT m)
    obtain ⟨E', hE', hev⟩ := hE.exists_carried hi hΞh (isMappedTo_framedCable hT hΞh (addPair m i))
      (isMappedTo_framedCable hT hΞh m) hS'
    exact ⟨S', E', hS.of_isotopy hT hS', hE', fun p x =>
      isShellImage_transport (τ := τ _) (τ' := τ m) (hev A) (hη p x)⟩
  · intro t m a
    obtain ⟨S, E, hS, hE, hη⟩ := hdot t m a
    obtain ⟨S', hS'⟩ := S.exists_spaceMap h (alternatingCable_apply_of_isotopy hT m)
      (alternatingCable_apply_of_isotopy hT m)
    obtain ⟨E', hE', hev⟩ := hE.exists_carried hi hΞh (isMappedTo_framedCable hT hΞh m)
      (isMappedTo_framedCable hT hΞh m) hS'
    refine ⟨S', E', hS.of_isotopy hT hS', hE', fun p x => ?_⟩
    have h1 := isShellImage_transport (τ := τ m) (τ' := τ m) (hev A) (hη p x)
    rw [map_smul] at h1
    exact h1

end FoamCat.KirbyColour

end
