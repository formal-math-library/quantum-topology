/-
Every system of orientations of a balanced diagram induces one on a diagram that lies over it.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.OneOfConst
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedSystems
import Canon.Lemmas.FloerAnalysis.NICE.PuncturedSym
import Canon.Lemmas.FurtherNotions.InducedSystem.ClassImages
import Canon.Lemmas.Sutured.Orientations.Equivalent
import Canon.Lemmas.Sutured.Orientations.Nonempty

/-!
# Induced systems of orientations

Let the surface of one balanced diagram lie over that of another by a local biholomorphism that
carries the curves one to one.  For every coherent system of the second diagram the first has one
that gives a rigid holomorphic disk, on whose points the map is one to one, the sign of its image.

Two systems for which this holds exist.  The given one differs from the second of them by a sign of
the classes, and this sign of the image classes twists the first.

## Main results

* `FurtherNotions.InducedSystem.exists_ratio`: a system with the ratio of the images.
* `FurtherNotions.InducedSystem.exists_induced`: the induced system.
-/

open scoped Manifold ContDiff
open Set Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation Sutured SymmetricProductSpace

noncomputable section

namespace FurtherNotions.InducedSystem

/-- The sign ratio of two systems multiplies the sign of a disk. -/
theorem hasDiskSign_of_hasSignRatio {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {s : ℤˣ} (h : HasSignRatio o o' φ s) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {O : Set C(closedBall (0 : ℂ) 1, X)} {ε : ℤ} (hε : o.HasDiskSign J φ O ε) :
    o'.HasDiskSign J φ O (s * ε) := by
  obtain ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩ := hε
  exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, h J r hJ hr.1 b hb⟩

/-- Reversing a sign ratio. -/
theorem hasSignRatio_symm {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {s : ℤˣ} (h : HasSignRatio o o' φ s) : HasSignRatio o' o φ s := fun J r hJ hr b hb => by
  rw [h J r hJ hr b hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

section Surfaces

variable {S' S : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **A system with the ratio of the images**, over a continuous map of surfaces that carries the
sets of curves, for a sign of the classes that multiplies and is one on disks with constant
boundary. -/
theorem exists_ratio {d' d : ℕ} (hd : d' = d) [T2Space (SymmetricProductSpace S' d')]
    (π : C(S', S)) {a' b' : Fin d' → Set S'} {a b : Fin d → Set S}
    (ha : ∀ k, MapsTo π (a' k) (a (Fin.cast hd k))) (hb : ∀ k, MapsTo π (b' k) (b (Fin.cast hd k)))
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    (o' : CoherentOrientation 𝒥' (torus a') (torus b'))
    {χ : ∀ ⦃x y : ↥(torus a ∩ torus b)⦄,
      WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (ψ : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ ψ) = χ φ * χ ψ)
    (hone : ∀ (x : ↥(torus a ∩ torus b)) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hw : IsWhitneyDisk (torus a) (torus b) (x : SymmetricProductSpace S d) x w),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
        χ (x := x) (y := x) (Quot.mk _ ⟨w, hw⟩) = 1) :
    ∃ or' : CoherentOrientation 𝒥' (torus a') (torus b'),
      ∀ (x' y' : ↥(torus a' ∩ torus b')) (x y : ↥(torus a ∩ torus b)),
        points x.1 = (points x'.1).map π → points y.1 = (points y'.1).map π →
      ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d'))
        (hu : IsWhitneyDisk (torus a') (torus b') x'.1 y'.1 u)
        (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
        (hv : IsWhitneyDisk (torus a) (torus b) x.1 y.1 v),
        (∀ z, points (v z) = (points (u z)).map π) →
          HasSignRatio (x := x') (y := y') o' or' (Quot.mk _ ⟨u, hu⟩)
            (χ (x := x) (y := y) (Quot.mk _ ⟨v, hv⟩)) := by
  subst hd
  have htorus : ∀ {c' : Fin d' → Set S'} {c : Fin d' → Set S}, (∀ k, MapsTo π (c' k) (c k)) →
      MapsTo (symMap (d := d') π) (torus c') (torus c) := by
    rintro c' c hc _ ⟨p, hp, rfl⟩
    exact ⟨π ∘ p, fun k => hc k (hp k), (map_mk π p).symm⟩
  obtain ⟨or', h⟩ := exists_twist_image (htorus ha) (htorus hb) o' hmul hone
  refine ⟨or', fun x' y' x y hx hy u hu v hv huv => ?_⟩
  have hF : ∀ {z' : SymmetricProductSpace S' d'} {z : SymmetricProductSpace S d'},
      points z = (points z').map π → symMap π z' = z := fun hz =>
    SymmetricProductSpace.ext ((points_map _ _).trans hz.symm)
  obtain rfl : (symMap π).comp u = v := ContinuousMap.ext fun z => hF (huv z)
  exact h x' y' x y (hF hx) (hF hy) (Quot.mk _ ⟨u, hu⟩)

end Surfaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]

/-- The ratio of two systems of a balanced diagram as a sign of the classes. -/
theorem exists_character {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (or₀ or : T.Orientations) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y → ℤˣ,
      (∀ ⦃x y : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y), HasSignRatio or₀ or φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z),
        χ (x := x) (y := z) (juxtapose φ ψ) = χ φ * χ ψ) ∧
      ∀ (x : D.Generator) (w : C(closedBall (0 : ℂ) 1, D.SymProduct))
        (hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) x w),
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z = x) →
          χ (x := x) (y := x) (Quot.mk _ ⟨w, hw⟩) = 1 := by
  choose χ hχ using fun (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) =>
      SurfaceFloerData.exists_hasSignRatio or₀ or φ
  have hmul : ∀ (x y z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z),
      χ x z (juxtapose φ ψ) = χ x y φ * χ y z ψ := fun x y z φ ψ =>
    SurfaceFloerData.hasSignRatio_unique (hχ x z _)
      (SurfaceFloerData.hasSignRatio_juxtapose (hχ x y φ) (hχ y z ψ))
  refine ⟨fun x y φ => χ x y φ, hχ, hmul, fun x w hw hconst => ?_⟩
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have : Subsingleton D.SymProduct := ⟨fun p q => SymmetricProductSpace.ext <| by
      rw [Multiset.card_eq_zero.1 ((card_points p).trans hs),
        Multiset.card_eq_zero.1 ((card_points q).trans hs)]⟩
    refine mul_eq_left.1 ((hmul x x x (Quot.mk _ ⟨w, hw⟩) _).symm.trans (congrArg (χ x x) ?_))
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => Subsingleton.elim _ _))
  · have : NeZero D.size := ⟨hs.ne'⟩
    obtain ⟨F, -⟩ := D.exists_framedTori
    obtain ⟨J, hJ, hi⟩ := T.exists_path_eq_I
    have : T2Space D.Surface := D.t2Space_surface
    exact SurfaceFloerData.hasSignRatio_unique (hχ x x _)
      (FarFloer.Signs.hasSignRatio_one_of_boundary_const F hJ hi ⟨w, hw, rfl, hconst⟩
        ⟨_, hχ x x _⟩)

/-- **The induced system.**  Let the surface of one balanced diagram lie over that of another by a
local biholomorphism that carries the curves one to one.  Every system of the second induces one of
the first: a disk whose points lie where the map is one to one has the sign of its image. -/
theorem exists_induced (hd : D'.size = D.size) {π : D'.Surface → D.Surface}
    (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hainj : InjOn π (⋃ k, range (D'.lower k))) (hbinj : InjOn π (⋃ k, range (D'.upper k)))
    (hπa : ∀ k, π '' range (D'.lower k) = range (D.lower (Fin.cast hd k)))
    (hπb : ∀ k, π '' range (D'.upper k) = range (D.upper (Fin.cast hd k)))
    (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations) :
    ∃ or' : T'.Orientations, ∀ (x' y' : D'.Generator) (x y : D.Generator),
        points x.1 = (points x'.1).map π → points y.1 = (points y'.1).map π →
      ∀ (φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x'.1 y'.1)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (u : C(closedBall (0 : ℂ) 1, D'.SymProduct)) (K : Set D'.Surface),
        IsCompact K → InjOn π K → (∀ z, ∀ p ∈ points (u z), p ∈ K) →
      ∀ v : C(closedBall (0 : ℂ) 1, D.SymProduct), (∀ z, points (v z) = (points (u z)).map π) →
        v ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath (d := D.size) _)
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ →
      ∀ ε, or'.HasDiskSign (x := x') (y := y') (complexStructurePath (d := D'.size) _) φ'
          {w | IsTranslate u w} ε →
        or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := D.size) _) φ
          {w | IsTranslate v w} ε := by
  have hmem : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
      {γ : SuturedManifold o} {E : BalancedDiagram γ} [Nonempty E.Surface]
      (Q : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)),
      complexStructurePath (d := E.size) E.SymProduct ∈ Q.paths := fun Q => by
    obtain ⟨J, hJ, hi⟩ := Q.exists_path_eq_I
    convert hJ
    funext s q
    exact ContinuousLinearMap.ext fun v => (hi s q v).symm
  have : T2Space D'.Surface := D'.t2Space_surface
  obtain ⟨o'₀, o₀, hpush⟩ := FarFloer.Sutured.exists_systems_push_cast hd
    D'.isCurveFamily_lower.continuous D'.isCurveFamily_upper.continuous
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    isOpen_univ (fun p => hπ p.1) (fun _ => subset_univ _) (fun _ => subset_univ _) hainj hbinj
    hπa hπb (𝒥' := T'.paths) (𝒥 := T.paths) (fun _ => SurfaceFloerData.isTamedPath)
    (fun _ => SurfaceFloerData.isTamedPath) (hmem T') (hmem T)
  obtain ⟨χ, hχ, hmul, hone⟩ := exists_character o₀ or
  obtain ⟨or', hor'⟩ := exists_ratio hd ⟨π, hπ.isLocalHomeomorph.continuous⟩
    (fun k => mapsTo_iff_image_subset.2 (hπa k).subset)
    (fun k => mapsTo_iff_image_subset.2 (hπb k).subset) o'₀ hmul hone
  refine ⟨or', fun x' y' x y hx hy φ' φ u K hK hKinj hu v huv hv ε hε => ?_⟩
  obtain ⟨-, hum⟩ := GLUB.eq_setOf_isTranslate hε.2.1 (IsTranslate.refl u)
  obtain ⟨-, huW, rfl, -⟩ := hum
  obtain ⟨-, hvW, rfl, -⟩ := id hv
  have hr := hor' x' y' x y hx hy u huW v hvW huv
  have h := hasDiskSign_of_hasSignRatio (hχ _) (hpush x' y' x y hx hy _ _ u K hK (subset_univ K)
    hKinj hu v huv hv _ (hasDiskSign_of_hasSignRatio (hasSignRatio_symm hr) hε))
  rwa [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul] at h

end FurtherNotions.InducedSystem

end
