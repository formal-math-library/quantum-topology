/-
The sign of a disk in the domain of a partial biholomorphism and of its image.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerApplications.Sutured.SystemRestriction
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.GaugePush

/-!
# Signs of image disks at the complex structure

Let framed tori on two manifolds have their transported signs as coherent systems, and let a
partial biholomorphism carry the tori, their frames and angles, at its points.  A holomorphic disk
with values in its domain then has the same sign as its image.

## Main results

* `FarFloer.Sutured.isOver_mono`: representatives over larger tori with the same tangent spaces.
* `FarFloer.Sutured.hasDiskSign_push`: the disk and its image have the same sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric TopologicalSpace HeegaardFloer SingularInstanton FloerAnalysis
  FloerAnalysis.Orientation HeegaardFloer.ModuliTransport
open FarFloer.Signs (pushDeriv)
open HeegaardFloer.Conjugation (diffeoDeriv)

noncomputable section

namespace FarFloer.Sutured

section Mono

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {A B A' B' : Set X} {x y : X}

/-- A representative lies over the class of its disk for larger tori with the same tangent spaces
at the points of the smaller ones. -/
theorem isOver_mono {φ : WhitneyClass A B x y} {r : StripRep d X} (hr : r.IsOver φ)
    (hA : ∀ z ∈ A, tangentVectors (d := d) A z = tangentVectors A' z)
    (hB : ∀ z ∈ B, tangentVectors (d := d) B z = tangentVectors B' z)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk A' B' x y u)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) :
    r.IsOver (Quot.mk _ ⟨u, hu⟩ : WhitneyClass A' B' x y) := by
  have hedge := map_edge_mem hr
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hr
  exact ⟨⟨u, hu, rfl, hmap⟩, h2, h3, h4,
    fun t => ⟨(h5 t).1.trans (hA _ (hedge t).1), (h5 t).2.trans (hB _ (hedge t).2)⟩, h6⟩

end Mono

variable {d : ℕ} {X' X : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X']
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- `Θ` carries the framed tori `F'` to the framed tori `F` at its points. -/
structure CarriesTori (Θ : OpenPartialHomeomorph X' X) {Tα' Tβ' : Set X'} {Tα Tβ : Set X}
    (F' : FramedTori (d := d) Tα' Tβ') (F : FramedTori (d := d) Tα Tβ) : Prop where
  holomorphic : Θ.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target
  mapsTo_α : MapsTo Θ (Tα' ∩ Θ.source) Tα
  mapsTo_β : MapsTo Θ (Tβ' ∩ Θ.source) Tβ
  frameα_eq : ∀ z ∈ Tα' ∩ Θ.source, ∀ v, pushDeriv Θ z (F'.frameα z v) = F.frameα (Θ z) v
  frameβ_eq : ∀ z ∈ Tβ' ∩ Θ.source, ∀ v, pushDeriv Θ z (F'.frameβ z v) = F.frameβ (Θ z) v
  angle_eq : ∀ z ∈ Tα' ∩ Tβ' ∩ Θ.source, F'.angle z = F.angle (Θ z)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In the domain a torus has the tangent spaces of the preimage of the torus it is carried into,
when the derivative carries its frame to the frame of that torus. -/
theorem tangentVectors_eq_preimage {Θ : OpenPartialHomeomorph X' X}
    (hc : Θ.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ))
    (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source)
    (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target) {T' : Set X'}
    {T : Set X} {f' : X' → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {z : X'} (hz : z ∈ Θ.source)
    (hf' : f' z '' realVectors d = tangentVectors T' z)
    (hf : f (Θ z) '' realVectors d = tangentVectors T (Θ z))
    (hff : ∀ v, pushDeriv Θ z (f' z v) = f (Θ z) v) :
    tangentVectors (d := d) T' z = tangentVectors (Θ.source ∩ Θ ⁻¹' T) z := by
  have himg : Θ '' (Θ.source ∩ Θ ⁻¹' T) = Θ.target ∩ T := by
    ext w
    constructor
    · rintro ⟨a, ⟨ha, hT⟩, rfl⟩
      exact ⟨Θ.map_source ha, hT⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Θ.symm w, ⟨Θ.map_target h1, by rwa [mem_preimage, Θ.right_inv h1]⟩,
        Θ.right_inv h1⟩
  ext v
  have hb := bijective_pushDeriv (Θ := Θ) hc hz
  constructor
  · intro hv
    rw [← hf'] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have h2 : pushDeriv Θ z (f' z w) ∈ tangentVectors T (Θ z) := by
      rw [hff, ← hf]
      exact mem_image_of_mem _ hw
    have h3 : pushDeriv Θ z (f' z w) ∈ tangentVectors (Θ.target ∩ T) (Θ z) := by
      rw [← tangentVectors_preimage_val (W := (⟨Θ.target, Θ.open_target⟩ : Opens X)) T
        ⟨Θ z, Θ.map_source hz⟩] at h2
      rw [← tangentVectors_preimage_val (W := (⟨Θ.target, Θ.open_target⟩ : Opens X)) (Θ.target ∩ T)
        ⟨Θ z, Θ.map_source hz⟩]
      convert h2 using 2
      exact Set.ext fun a => ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩
    have h4 := pull_mem_tangentVectors hc hd' inter_subset_left himg h3
    rw [Θ.left_inv hz] at h4
    have h5 : pullFrame Θ (fun _ => ContinuousLinearMap.id ℂ (Fin d → ℂ)) z
        (pushDeriv Θ z (f' z w)) = f' z w :=
      hb.1 (pushDeriv_pullFrame hc _ hz _)
    exact h5 ▸ h4
  · intro hv
    have h2 := push_mem_tangentVectors hd inter_subset_left (mapsTo_iff_image_subset.2 himg.le) hv
    have h3 : pushDeriv Θ z v ∈ tangentVectors T (Θ z) := by
      obtain ⟨c, hc1, hc2, hc3, hc4⟩ := h2
      exact ⟨c, hc1, hc2.trans inter_subset_right, hc3, hc4⟩
    rw [← hf] at h3
    obtain ⟨w, hw, hwv⟩ := h3
    rw [← hff] at hwv
    rw [← hf', ← hb.1 hwv]
    exact mem_image_of_mem _ hw

variable {Θ : OpenPartialHomeomorph X' X} {Tα' Tβ' : Set X'} {Tα Tβ : Set X}
  {F' : FramedTori (d := d) Tα' Tβ'} {F : FramedTori (d := d) Tα Tβ}

/-- **A disk and its image have the same sign** at the complex structure, in the systems of the
transported signs of the framed tori. -/
theorem hasDiskSign_push (h : CarriesTori Θ F' F)
    (hI' : IsTamedPath Tα' Tβ' (complexPath d X')) (hI : IsTamedPath Tα Tβ (complexPath d X))
    (hF' : F'.ExtendsLocally) (hF : F.ExtendsLocally)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsModelSigns sgn)
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (hJ : complexPath d X ∈ 𝒥)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') (o : CoherentOrientation 𝒥 Tα Tβ)
    (ho' : ∀ (x y : ↥(Tα' ∩ Tβ')) (φ : WhitneyClass Tα' Tβ' (x : X') y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X') (r : StripRep d X') (b : StripBorder d),
      o'.sign (x := x) (y := y) φ J r b = orientationSign sgn F' (x : X') y J r b)
    (ho : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
      o.sign (x := x) (y := y) φ J r b = orientationSign sgn F (x : X) y J r b)
    {x' y' : ↥(Tα' ∩ Tβ')} {x y : ↥(Tα ∩ Tβ)} (hx : (x : X) = Θ (x' : X'))
    (hy : (y : X) = Θ (y' : X'))
    {φ' : WhitneyClass Tα' Tβ' (x' : X') y'} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u' : C(closedBall (0 : ℂ) 1, X')} (hu's : ∀ z, u' z ∈ Θ.source)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : ∀ z, v z = Θ (u' z))
    (hvm : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexPath d X) Tα Tβ (x : X) y φ)
    {ε : ℤ} (hε : o'.HasDiskSign (x := x') (y := y') (complexPath d X') φ'
      {w | IsTranslate u' w} ε) :
    o.HasDiskSign (x := x) (y := y) (complexPath d X) φ {w | IsTranslate v w} ε := by
  obtain ⟨hJ', hO', -⟩ := id hε
  obtain ⟨hac', hW', hφ', hhol'⟩ := (GLUB.eq_setOf_isTranslate hO' (IsTranslate.refl _)).2
  set U : Opens X' := ⟨Θ.source, Θ.open_source⟩ with hU
  -- the disk in the domain
  set u₀ : C(closedBall (0 : ℂ) 1, U) :=
    ⟨fun z => ⟨u' z, hu's z⟩, u'.continuous.subtype_mk _⟩ with hu₀def
  have hi : inclDisk u₀ = u' := rfl
  have hxs : (x' : X') ∈ Θ.source := hW'.1 ⟨-Complex.I, by simp⟩ rfl ▸ hu's _
  have hys : (y' : X') ∈ Θ.source := hW'.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hu's _
  set x₀ : ↥(((↑) : U → X') ⁻¹' Tα' ∩ ((↑) : U → X') ⁻¹' Tβ') := ⟨⟨x', hxs⟩, x'.2⟩
  set y₀ : ↥(((↑) : U → X') ⁻¹' Tα' ∩ ((↑) : U → X') ⁻¹' Tβ') := ⟨⟨y', hys⟩, y'.2⟩
  have hW₀ : IsWhitneyDisk (((↑) : U → X') ⁻¹' Tα') (((↑) : U → X') ⁻¹' Tβ') (x₀ : U) y₀ u₀ :=
    ⟨fun z hz => Subtype.ext (hW'.1 z hz), fun z hz => Subtype.ext (hW'.2.1 z hz),
      fun z h1 h2 => hW'.2.2.1 z h1 h2, fun z h1 h2 => hW'.2.2.2 z h1 h2⟩
  set φ₀ : WhitneyClass (((↑) : U → X') ⁻¹' Tα') (((↑) : U → X') ⁻¹' Tβ') (x₀ : U) y₀ :=
    Quot.mk _ ⟨u₀, hW₀⟩
  have hcls : inclClass U φ₀ = φ' := hφ'
  have hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath U (complexPath d X'))
      (((↑) : U → X') ⁻¹' Tα') (((↑) : U → X') ⁻¹' Tβ') (x₀ : U) y₀ φ₀ :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW₀, rfl,
      (isHolomorphicDisk_inclDisk u₀).1 hhol'⟩
  obtain ⟨-, -, u₁, hu₁, r, b, hr, hmap, hlin, hm, hn, hb, ⟨vel, hvel, hvel', hpos⟩, hsign⟩ :=
    (hasDiskSign_restrict_iff hJ' hac' o' hu₀).2 (show o'.HasDiskSign (x := inclPoint U x₀)
      (y := inclPoint U y₀) (complexPath d X') (inclClass U φ₀)
        {w | IsTranslate (inclDisk u₀) w} ε by rw [hcls]; exact hε)
  obtain ⟨hacU, hW₁, hφ₁, hhol₁⟩ := (GLUB.eq_setOf_isTranslate
    (⟨u₀, hu₀, rfl⟩ : _ ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (restrictPath U (complexPath d X'))
      (((↑) : U → X') ⁻¹' Tα') (((↑) : U → X') ⁻¹' Tβ') (x₀ : U) y₀ φ₀) hu₁).2
  -- the domain as the target
  set Θ₀ : OpenPartialHomeomorph U X :=
    (U.openPartialHomeomorphSubtypeCoe ⟨⟨x', hxs⟩⟩).trans Θ with hΘ₀
  have hs : Θ₀.source = univ := by
    refine eq_univ_of_forall fun a => ?_
    simp only [hΘ₀, OpenPartialHomeomorph.trans_source,
      Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage,
      Opens.openPartialHomeomorphSubtypeCoe_coe]
    exact a.2
  have hd₀ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ₀ Θ₀.source := fun a _ =>
    ((h.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds a.2)).comp a
      (contMDiff_subtype_val a)).contMDiffWithinAt
  have htgt : Θ₀.target ⊆ Θ.target := fun w hw => hw.1
  have hsymm : ∀ w ∈ Θ₀.target, ((Θ₀.symm w : U) : X') = Θ.symm w := fun w hw => by
    have h1 := Θ₀.right_inv hw
    have h2 : Θ ((Θ₀.symm w : U) : X') = w := h1
    conv_rhs => rw [← h2]
    exact (Θ.left_inv (Θ₀.symm w).2).symm
  have hd₀' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ₀.symm Θ₀.target := by
    intro w hw
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ w).1 ?_
    exact ((h.contMDiffOn_symm.mono htgt) w hw).congr (fun a ha => hsymm a ha) (hsymm w hw)
  let W : Opens X := ⟨Θ₀.target, Θ₀.open_target⟩
  let Δ : U ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ W := targetDiffeo Θ₀ hs hd₀ hd₀'
  have hder : ∀ a : U, diffeoDeriv Δ a = pushDeriv Θ (a : X') := fun a => by
    refine (mfderiv_targetDiffeo Θ₀ hs hd₀ hd₀' a).trans ?_
    refine (mfderiv_comp a ((h.contMDiffOn.contMDiffAt (Θ.open_source.mem_nhds a.2)).mdifferentiableAt
      (by simp)) ((contMDiff_subtype_val (n := ∞) a).mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_opens_val]
    rfl
  have hco : ∀ a : U, ((Δ a) : X) = Θ (a : X') := fun a => by
    rfl
  have hint : Intertwines Δ (restrictPath U (complexPath d X'))
      (restrictPath W (complexPath d X)) := fun s a w => by
    show diffeoDeriv Δ a (Complex.I • (show Fin d → ℂ from w)) =
      Complex.I • diffeoDeriv Δ a (show Fin d → ℂ from w)
    rw [hder]
    exact pushDeriv_smul h.holomorphic a.2 _ _
  -- the larger tori of the domain
  set A : Set U := Θ₀ ⁻¹' Tα with hA
  set B : Set U := Θ₀ ⁻¹' Tβ with hB
  have htan : ∀ {T' : Set X'} {T : Set X} {f' : X' → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
      {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)},
      (∀ z ∈ T', f' z '' realVectors d = tangentVectors T' z) →
      (∀ z ∈ T, f z '' realVectors d = tangentVectors T z) → MapsTo Θ (T' ∩ Θ.source) T →
      (∀ z ∈ T' ∩ Θ.source, ∀ v, pushDeriv Θ z (f' z v) = f (Θ z) v) →
      ∀ a ∈ ((↑) : U → X') ⁻¹' T', tangentVectors (d := d) (((↑) : U → X') ⁻¹' T') a =
        tangentVectors (Θ₀ ⁻¹' T) a := by
    intro T' T f' f hf' hf hTT hff a ha
    have e : Θ₀ ⁻¹' T = ((↑) : U → X') ⁻¹' (Θ.source ∩ Θ ⁻¹' T) :=
      Set.ext fun c => ⟨fun hc => ⟨c.2, hc⟩, fun hc => hc.2⟩
    rw [e, tangentVectors_preimage_val, tangentVectors_preimage_val]
    exact tangentVectors_eq_preimage h.holomorphic h.contMDiffOn h.contMDiffOn_symm a.2
      (hf' _ ha) (hf _ (hTT ⟨ha, a.2⟩)) (hff _ ⟨ha, a.2⟩)
  have hW₁A : IsWhitneyDisk A B (x₀ : U) y₀ u₁ :=
    ⟨hW₁.1, hW₁.2.1, fun z h1 h2 => h.mapsTo_α ⟨hW₁.2.2.1 z h1 h2, (u₁ z).2⟩,
      fun z h1 h2 => h.mapsTo_β ⟨hW₁.2.2.2 z h1 h2, (u₁ z).2⟩⟩
  set φA : WhitneyClass A B (x₀ : U) y₀ := Quot.mk _ ⟨u₁, hW₁A⟩
  have hrA : r.IsOver φA := isOver_mono hr.1
    (htan F'.image_α F.image_α h.mapsTo_α h.frameα_eq)
    (htan F'.image_β F.image_β h.mapsTo_β h.frameβ_eq) hW₁A hmap
  have hu₁A : u₁ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath U (complexPath d X')) A B
      (x₀ : U) y₀ φA := ⟨hacU, hW₁A, rfl, hhol₁⟩
  -- the image
  have hmemW : ∀ (T : Set X) (a : U), Δ a ∈ ((↑) : W → X) ⁻¹' T ↔ a ∈ Θ₀ ⁻¹' T := fun T a => by
    rw [mem_preimage, mem_preimage, hco a]
    exact Iff.rfl
  have hTim : ∀ T : Set X, Δ '' (Θ₀ ⁻¹' T) = ((↑) : W → X) ⁻¹' T := fun T => by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hmemW T a).2 ha
    · intro hw
      refine ⟨Δ.symm w, (hmemW T _).1 ?_, Δ.apply_symm_apply w⟩
      rw [Δ.apply_symm_apply]
      exact hw
  set x₂ : ↥(((↑) : W → X) ⁻¹' Tα ∩ ((↑) : W → X) ⁻¹' Tβ) :=
    ⟨Δ x₀, (hmemW Tα _).2 (h.mapsTo_α ⟨x₀.2.1, hxs⟩),
      (hmemW Tβ _).2 (h.mapsTo_β ⟨x₀.2.2, hxs⟩)⟩ with hx₂
  set y₂ : ↥(((↑) : W → X) ⁻¹' Tα ∩ ((↑) : W → X) ⁻¹' Tβ) :=
    ⟨Δ y₀, (hmemW Tα _).2 (h.mapsTo_α ⟨y₀.2.1, hys⟩),
      (hmemW Tβ _).2 (h.mapsTo_β ⟨y₀.2.2, hys⟩)⟩ with hy₂
  obtain rfl : inclPoint W x₂ = x := Subtype.ext ((hco x₀).trans hx.symm)
  obtain rfl : inclPoint W y₂ = y := Subtype.ext ((hco y₀).trans hy.symm)
  set φW := classImage (hTim Tα) (hTim Tβ) (x' := (x₂ : W)) (y' := (y₂ : W)) rfl rfl φA
  have hr₂W : (pushRep Δ r).IsOver φW := isOver_pushRep _ _ rfl rfl hrA
  have hr₂ := isOver_inclRep hr₂W
  set r₂ := inclRep (pushRep Δ r) with hr₂def
  -- the translate of the image
  obtain ⟨c, hc, hcu⟩ := hu₁
  set v₁ : C(closedBall (0 : ℂ) 1, X) := (inclMap W).comp
    ((⟨Δ, Δ.continuous⟩ : C(U, W)).comp u₁) with hv₁
  have hv₁t : IsTranslate v v₁ := ⟨c, hc, fun z z' hzz => by
    rw [hv]
    exact (hco _).trans (congrArg (fun a : U => Θ (a : X')) (hcu z z' hzz))⟩
  have hOv : {w | IsTranslate v w} ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (complexPath d X) Tα Tβ
      (inclPoint W x₂ : X) (inclPoint W y₂) φ := ⟨v, hvm, rfl⟩
  have hcls₂ : inclClass W φW = φ := by
    obtain ⟨-, hWv, hφv, -⟩ := (GLUB.eq_setOf_isTranslate hOv hv₁t).2
    exact (congrArg (Quot.mk _) (Subtype.ext rfl)).trans hφv
  have hop : r₂.operator (complexPath d X) = r.operator (restrictPath U (complexPath d X')) := by
    rw [hr₂def, operator_inclRep, operator_pushRep hint]
  have hlin₂ : r₂.IsLinearization (complexPath d X) := (isLinearization_inclRep _).2
    (isLinearization_pushRep hint hacU hu₁A hrA hmap hlin)
  refine ⟨hJ, hOv, v₁, hv₁t, r₂, b, ?_, fun p hp => ?_, hlin₂, hm, hn, hop ▸ hb,
    ⟨vel, hvel, isTranslationVelocity_inclRep.2 (isTranslationVelocity_pushRep hint hrA hvel'),
      hpos⟩, ?_⟩
  · exact isSmoothlyOver_of_isOver (hcls₂ ▸ hr₂)
  · show ((Δ (r.map p) : W) : X) = _
    rw [hmap p hp]
    exact congrArg (fun f : X => f) (MaslovTransport.diskExtension_comp
      ((inclMap W).comp (⟨Δ, Δ.continuous⟩ : C(U, W))) u₁ (stripPoint p)).symm
  · have hr' := isOver_inclRep hr.1
    have hcar : IsCarried Θ F' F (inclRep r) r₂ :=
      { holomorphic := h.holomorphic
        contMDiffOn := h.contMDiffOn
        mem_source := fun p _ => (r.map p).2
        map_eq := fun p _ => hco (r.map p)
        frame_eq := fun p _ => by
          show (diffeoDeriv Δ (r.map p)).comp (r.frame p) = _
          rw [hder]
          rfl
        potential_eq := fun _ _ => rfl
        frameα_eq := h.frameα_eq
        frameβ_eq := h.frameβ_eq
        angle_eq := h.angle_eq }
    rw [ho, ← hsign]
    refine (orientationSign_push (φ := inclClass W φW) hcar hr' hr₂ hI' hI hF' hF hsgn hxs hys
      b).trans ?_
    exact (ho' _ _ _ _ _ _).symm

end FarFloer.Sutured
