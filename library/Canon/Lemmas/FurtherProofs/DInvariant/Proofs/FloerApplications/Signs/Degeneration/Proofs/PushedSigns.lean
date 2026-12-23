import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.PushedSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.OrientationPullback

/-!
# Signed counts of classes on an image diagram

A pulled back system of orientations gives every class the signed count of its image.  So when a
diffeomorphism of symmetric products is entrywise a map `h` of the surface on the two tori and
homotopic to it on Whitney discs, a system for tamed paths gives one for the paths on the image
whose pullbacks are tamed, and every class has the signed count of the class that `h` carries to it.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.finsum_diskSign_pullbackOrientation`: a
  pulled back system.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.exists_pushed_orientation`: the system on
  the image.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.finite_orbits_pullbackPath`: finitely many
  orbits.
-/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

section Pullback

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (hP : MapsTo P 𝒥 𝒥') (hPc : ContinuousOn P 𝒥)
  (hPi : ∀ J ∈ 𝒥, Intertwines Φ J (P J)) (o' : CoherentOrientation 𝒥' Tα' Tβ')

/-- **A pulled back system** gives a class the signed count of its image. -/
theorem finsum_diskSign_pullbackOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥)
    {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} (hx : Φ x.1 = x'.1) (hy : Φ y.1 = y'.1)
    (φ : WhitneyClass Tα Tβ (x : X) y) {φ' : WhitneyClass Tα' Tβ' (x' : X') y'}
    (hφ : Sutured.classImage hα hβ hx hy φ = φ') :
    ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (P J) Tα' Tβ' x'.1 y'.1 φ',
        o'.diskSign (x := x') (y := y') (P J) φ' O =
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x.1 y.1 φ,
        (Sutured.pullbackOrientation hα hβ hP hPc hPi o').diskSign (x := x) (y := y) J φ O := by
  classical
  obtain rfl : x' = Sutured.intersectionImage hα hβ x := Subtype.ext hx.symm
  obtain rfl : y' = Sutured.intersectionImage hα hβ y := Subtype.ext hy.symm
  subst hφ
  refine (finsum_mem_congr (Sutured.unparametrizedModuli_classImage hα hβ (hPi J hJ) φ)
    fun _ _ => rfl).trans ?_
  rw [finsum_mem_image (Set.image_injective.2 (compEquiv Φ).injective).injOn]
  refine finsum_mem_congr rfl fun O _ => ?_
  simp only [CoherentOrientation.diskSign,
    Sutured.hasDiskSign_pullback_iff hα hβ hP hPc hPi o' hJ]
  rfl

end Pullback

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- The class that `Φ` carries a class to is the one that `h` carries it to. -/
theorem classImage_eq_pushClass
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {x y : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    Sutured.classImage (image_torus_of_entrywise hA) (image_torus_of_entrywise hB)
      (hA _ x.2.1) (hA _ y.2.1) φ = D.pushClass h hh x.1 y.1 φ := by
  induction φ using Quot.ind with
  | mk u => exact Quot.sound (hΦ x y u.1 u.2)

/-- **Finitely many orbits.**  If a path on the image has finitely many orbits in the class that
`h` carries a class to, so has its pullback in that class. -/
theorem finite_orbits_pullbackPath
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y}
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K
      (torus (range ∘ (D.pushforward h hh).lower)) (torus (range ∘ (D.pushforward h hh).upper))
      (D.pushGenerator h hh x).1 (D.pushGenerator h hh y).1
      (D.pushClass h hh x.1 y.1 φ)).Finite) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath Φ K) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have hα := image_torus_of_entrywise (h := h) (Φ := Φ) hA
  have hβ := image_torus_of_entrywise (h := h) (Φ := Φ) hB
  have key : ∀ {a b : SymmetricProductSpace T D.d} (ha : Φ x.1 = a) (hb : Φ y.1 = b)
      (ψ : WhitneyClass (torus (range ∘ fun i => h ∘ D.lower i))
        (torus (range ∘ fun i => h ∘ D.upper i)) a b),
      Sutured.classImage hα hβ ha hb φ = ψ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ fun i => h ∘ D.lower i))
        (torus (range ∘ fun i => h ∘ D.upper i)) a b ψ).Finite →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath Φ K) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
    rintro a b rfl rfl ψ rfl hf
    exact Set.Finite.of_finite_image
      ((Sutured.unparametrizedModuli_classImage hα hβ (intertwines_pullbackPath Φ K) φ) ▸ hf)
      (Set.image_injective.2 (compEquiv Φ).injective).injOn
  exact key (hA _ x.2.1) (hA _ y.2.1) _ (classImage_eq_pushClass hA hB hΦ φ) hfin

/-- **The pushed system.**  A system for all tamed paths gives one for paths on the image whose
pullbacks are tamed, with the same signed count in every class carried by `h`. -/
theorem exists_pushed_orientation
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d))}
    (hac : ∀ K ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K)
    (hP : ∀ K ∈ 𝒥, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath Φ K)) :
    ∃ o : CoherentOrientation 𝒥 (torus (range ∘ (D.pushforward h hh).lower))
        (torus (range ∘ (D.pushforward h hh).upper)),
      ∀ K ∈ 𝒥, ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y),
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K
            (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper)) (D.pushGenerator h hh x).1
            (D.pushGenerator h hh y).1 (D.pushClass h hh x.1 y.1 φ),
          o.diskSign (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) K
            (D.pushClass h hh x.1 y.1 φ) O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath Φ K)
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
          õ.diskSign (x := x) (y := y) (pullbackPath Φ K) φ O := by
  have hα' := Sutured.image_symm_eq (image_torus_of_entrywise (h := h) (Φ := Φ) hA)
  have hβ' := Sutured.image_symm_eq (image_torus_of_entrywise (h := h) (Φ := Φ) hB)
  have hPc : ContinuousOn (pullbackPath Φ) 𝒥 := fun K hK =>
    (tendsto_pullbackPath Φ (hac K hK)).mono_left (nhdsWithin_mono _ hac)
  have hPi : ∀ K ∈ 𝒥, Intertwines Φ.symm K (pullbackPath Φ K) := fun K _ =>
    (intertwines_pullbackPath Φ K).symm
  have hP' : MapsTo (pullbackPath Φ) 𝒥
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := hP
  refine ⟨Sutured.pullbackOrientation hα' hβ' hP' hPc hPi õ, fun K hK x y φ => ?_⟩
  have hpush : ∀ w : D.Generator, Φ w.1 = (D.pushGenerator h hh w).1 := fun w => hA _ w.2.1
  have hback : ∀ w : D.Generator, Φ.symm (D.pushGenerator h hh w).1 = w.1 := fun w =>
    (congrArg Φ.symm (hpush w)).symm.trans (Φ.symm_apply_apply _)
  refine (finsum_diskSign_pullbackOrientation hα' hβ' hP' hPc hPi õ hK (hback x) (hback y)
    (D.pushClass h hh x.1 y.1 φ) (φ' := φ) ?_).symm
  rw [← classImage_eq_pushClass hA hB hΦ φ]
  induction φ using Quot.ind with
  | mk u =>
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.symm_apply_apply (u.1 w)))

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
