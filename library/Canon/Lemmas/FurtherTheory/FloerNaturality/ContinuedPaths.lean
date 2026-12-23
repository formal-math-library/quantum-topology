/-
Nearly symmetric paths continued along smooth families of complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.AlongCurves
import Canon.Lemmas.FurtherTheory.FloerNaturality.InducedDiffeo
import Canon.Lemmas.FurtherTheory.FloerNaturality.MarkedSurface
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamilyProduct
import Canon.Lemmas.Sutured.PathClamp

/-!
# Nearly symmetric paths over a smooth family of marked surfaces

Let marked surfaces depend smoothly on a parameter in a normed space, with metrics of one area form.
A nearly symmetric path at one parameter extends to nearby parameters, and continuously so along
every smooth curve of parameters.

## Main definitions

* `FurtherTheory.FloerNaturality.IsContinuousPath V c J`: along the curve `c` of marked surfaces
  the paths `J t` are continuous at the time `0`.
* `FurtherTheory.FloerNaturality.continuedPath`: a path continued to another marked surface.

## Main result

* `FurtherTheory.FloerNaturality.exists_continuedPath`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport FloerAnalysis
  FloerAnalysis.SymFamily

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- Along the curve `c` of marked surfaces the paths `J t` of endomorphisms on the symmetric
products are continuous at the time `0`, for all identifications of the symmetric products near
this time that are those of the surfaces off closed subsets of `V`. -/
def IsContinuousPath (V : Set (SymmetricProductSpace S d)) (c : ℝ → MarkedSurface S)
    (J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)) : Prop :=
  ∀ (τ : ℝ → ℝ) (W : Set (SymmetricProductSpace (c 0).Carrier d))
    (Φ : ∀ a, SymmetricProductSpace (c 0).Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c (τ a)).Carrier d) g g',
    τ 0 = 0 → W ⊆ symmetricHomeomorph (c 0).map '' V →
    IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 W →
    Tendsto (fun a => pullbackPath (Φ a) (J (τ a))) (𝓝 0) (𝓝 (J 0))

open Classical in
/-- The path `J₀` on the symmetric product of the marked surface `X`, continued to the marked
surface `Y`: the difference from the complex structure is carried over off `V`. -/
def continuedPath (V : Set (SymmetricProductSpace S d)) (X : MarkedSurface S)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d))
    (Y : MarkedSurface S) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Y.Carrier d) :=
  if H : ∃ Ψ, IsInducedOff (X.map.symm.trans Y.map) Ψ (symmetricHomeomorph X.map '' V) then
    deformPath (transport H.choose J₀) (transport H.choose (complexStructurePath _))
      (fun _ : Unit => complexStructurePath _) ()
  else complexStructurePath _

variable {V : Set (SymmetricProductSpace S d)} {X Y : MarkedSurface S}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X.Carrier d)}
  (hJV : ∀ s, ∀ x ∈ symmetricHomeomorph X.map '' V, J₀ s x = complexStructurePath _ s x)

include hJV

omit [RiemannSurface S] in
/-- The continued path is given by every diffeomorphism that is induced off `V`. -/
theorem continuedPath_eq
    {Ψ : SymmetricProductSpace X.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Y.Carrier d}
    (H : IsInducedOff (X.map.symm.trans Y.map) Ψ (symmetricHomeomorph X.map '' V)) :
    continuedPath V X J₀ Y = deformPath (transport Ψ J₀) (transport Ψ (complexStructurePath _))
      (fun _ : Unit => complexStructurePath _) () := by
  have hex : ∃ Ψ, IsInducedOff (X.map.symm.trans Y.map) Ψ (symmetricHomeomorph X.map '' V) := ⟨Ψ, H⟩
  rw [continuedPath, dif_pos hex]
  funext s y
  simp only [deformPath, deformStructure, hex.choose_spec.sub_transport_eq H hJV s y]
  rfl

omit hJV

omit [RiemannSurface S] [Nonempty S] in
/-- The neighbourhoods of the diagonals of two marked surfaces correspond. -/
theorem image_image_marking (V : Set (SymmetricProductSpace S d)) (X Y : MarkedSurface S) :
    symmetricHomeomorph (X.map.symm.trans Y.map) '' (symmetricHomeomorph X.map '' V) =
      symmetricHomeomorph Y.map '' V := by
  rw [image_image]
  refine image_congr fun x _ => ?_
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine (congrArg (symmetricHomeomorph _) (symmetricMap_mk X.map p)).trans ?_
  refine (symmetricMap_mk _ _).trans (Eq.trans ?_ (symmetricMap_mk Y.map p).symm)
  exact congrArg SymmetricProductSpace.mk
    (funext fun k => congrArg Y.map (X.map.symm_apply_apply (p k)))

omit [RiemannSurface S] in
/-- Diffeomorphisms that are induced by the identity of the marked surface compose. -/
theorem IsInducedOff.trans_marking {X Y Z : MarkedSurface S}
    {Ψ : SymmetricProductSpace X.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Y.Carrier d}
    {Φ : SymmetricProductSpace Y.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Z.Carrier d}
    (H : IsInducedOff (X.map.symm.trans Y.map) Ψ (symmetricHomeomorph X.map '' V))
    (H' : IsInducedOff (Y.map.symm.trans Z.map) Φ (symmetricHomeomorph Y.map '' V)) :
    IsInducedOff (X.map.symm.trans Z.map) (Ψ.trans Φ) (symmetricHomeomorph X.map '' V) := by
  rw [← image_image_marking V X Y] at H'
  have h : (X.map.symm.trans Y.map).trans (Y.map.symm.trans Z.map) = X.map.symm.trans Z.map :=
    Diffeomorph.ext fun x => congrArg Z.map (Y.map.symm_apply_apply (X.map.symm x))
  exact h ▸ H.trans H'

include hJV

omit [RiemannSurface S] in
/-- The continued path, pulled back, is the deformation of the path at the other end. -/
theorem continuedPath_eq_transport {Z : MarkedSurface S}
    {Ψ : SymmetricProductSpace X.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Y.Carrier d}
    {Φ : SymmetricProductSpace Y.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace Z.Carrier d}
    (H : IsInducedOff (X.map.symm.trans Y.map) Ψ (symmetricHomeomorph X.map '' V))
    (H' : IsInducedOff (Y.map.symm.trans Z.map) Φ (symmetricHomeomorph Y.map '' V)) :
    continuedPath V X J₀ Z = transport Φ (deformPath (transport Ψ J₀)
      (transport Ψ (complexStructurePath _)) (fun _ : Unit => pullbackPath Φ
        (complexStructurePath _)) ()) := by
  refine (continuedPath_eq hJV (H.trans_marking H')).trans
    (Eq.trans ?_ (transport_deformPath _ _ _ _ _).symm)
  rw [transport_trans, transport_trans, transport_pullbackPath]

omit hJV [RiemannSurface S] in
/-- At the time `0` the complex structure is pulled back to itself. -/
theorem pullbackPath_complexStructurePath {c : ℝ → MarkedSurface S} {t : ℝ} (ht : t = 0)
    (Φ : SymmetricProductSpace (c 0).Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c t).Carrier d)
    (hΦ : ∀ p : Fin d → (c 0).Carrier, Φ (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => (c 0).map.symm.trans (c t).map (p k)) :
    pullbackPath Φ (complexStructurePath _) =
      complexStructurePath (SymmetricProductSpace (c 0).Carrier d) := by
  subst ht
  obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hΦ p).trans (congrArg SymmetricProductSpace.mk
      (funext fun k => (c 0).map.apply_symm_apply (p k)))
  exact transport_refl _

omit [RiemannSurface S] in
/-- **Continued paths are continuous along curves of marked surfaces.** -/
theorem isContinuousPath_continuedPath [CompactSpace S]
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) {c : ℝ → MarkedSurface S}
    {Ψ : SymmetricProductSpace X.Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c 0).Carrier d}
    (H : IsInducedOff (X.map.symm.trans (c 0).map) Ψ (symmetricHomeomorph X.map '' V))
    (hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator (transport Ψ J₀)
      (transport Ψ (complexStructurePath _)) (fun _ : Unit => complexStructurePath _) () s x)) :
    IsContinuousPath V c fun t => continuedPath V X J₀ (c t) := by
  intro τ W Φ g g' hτ hWV hF
  have := (c 0).map.toHomeomorph.compactSpace
  have : CompactSpace (SymmetricProductSpace (c 0).Carrier d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hI₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (SymmetricProductSpace X.Carrier d)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hJ₁ := isAlmostComplexPath_of_intertwines (intertwines_transport Ψ J₀) hJ₀
  have hI₁ := isAlmostComplexPath_of_intertwines (intertwines_transport Ψ _) hI₀
  set I : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c 0).Carrier d) :=
    fun a => pullbackPath (Φ a) (complexStructurePath _) with hI
  have hK : (fun a => pullbackPath (Φ a) (continuedPath V X J₀ (c (τ a)))) =
      deformPath (transport Ψ J₀) (transport Ψ (complexStructurePath _)) I := funext fun a => by
    rw [continuedPath_eq_transport hJV H (hF.isInducedOff hWV (mem_univ a))]
    exact (eq_pullbackPath (intertwines_transport (Φ a) _)).symm
  have hI0 : I 0 = complexStructurePath _ := pullbackPath_complexStructurePath hτ _ hF.apply_base
  have h0 : deformPath (transport Ψ J₀) (transport Ψ (complexStructurePath _)) I 0 =
      continuedPath V X J₀ (c 0) := by
    rw [continuedPath_eq hJV H]
    funext s x
    simp only [deformPath, hI0]
    rfl
  have hIs : ∀ x₀ : SymmetricProductSpace (c 0).Carrier d, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (I b.1) x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := hF.contDiffOn_pullback
  have hunit' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator (transport Ψ J₀)
      (transport Ψ (complexStructurePath _)) I 0 s x) := fun s hs x => by
    simp only [deformDenominator, hI0]
    exact hunit s hs x
  obtain ⟨U', hU'sub, hU'o, h0U'⟩ := mem_nhds_iff.1 (eventually_isUnit_deformDenominator
    isOpen_univ (mem_univ 0) (contDiffOn_coefficients hJ₁.2) (contDiffOn_coefficients hI₁.2)
      hIs hunit')
  rw [hK]
  show Tendsto _ _ (𝓝 (continuedPath V X J₀ (c 0)))
  rw [← h0]
  exact (continuousOn_smoothFamily hU'o (contDiffOn_coefficients_deformPath (subset_univ U')
    (contDiffOn_coefficients hJ₁.2) (contDiffOn_coefficients hI₁.2) hIs
      fun a ha => hU'sub ha)).continuousAt (hU'o.mem_nhds h0U')

omit hJV

omit [RiemannSurface S] [Nonempty S] in
/-- The neighbourhoods of the diagonals contain the tuples with a repeated point. -/
theorem image_mk_subset_image_marking (c : MarkedSurface S)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) :
    SymmetricProductSpace.mk '' {p : Fin d → c.Carrier | ¬ Injective p} ⊆
      symmetricHomeomorph c.map '' V := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨SymmetricProductSpace.mk fun k => c.map.symm (p k),
    hdiag ⟨_, fun hinj => hp (Injective.of_comp hinj), rfl⟩,
    (symmetricMap_mk c.map _).trans (congrArg SymmetricProductSpace.mk
      (funext fun k => c.map.apply_symm_apply (p k)))⟩

/-- The denominator of a carried deformation is invertible where that of the deformation is. -/
theorem isUnit_deformDenominator_transport {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    {J₀ I₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {I : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)} {s : ℝ}
    (h : ∀ x, IsUnit (deformDenominator J₀ I₀ (fun _ : Unit => pullbackPath Φ I) () s x))
    (y : SymmetricProductSpace S' d) :
    IsUnit (deformDenominator (transport Φ J₀) (transport Φ I₀) (fun _ : Unit => I) () s y) := by
  have h1 := (Units.isUnit (derivUnit Φ y)).mul
    ((h (Φ.symm y)).mul (Units.isUnit (derivUnit Φ y)⁻¹))
  refine (congrArg IsUnit ?_).mp h1
  have h2 : endAt I s y = derivUnit Φ y * endAt (pullbackPath Φ I) s (Φ.symm y) *
      ↑(derivUnit Φ y)⁻¹ := by
    rw [← endAt_transport, transport_pullbackPath]
  simp only [deformDenominator, endAt_transport, h2]
  noncomm_ring

/-- **Near a time the continued path is nearly symmetric.** -/
theorem eventually_isNearlySymmetricPathFor_continuedPath [CompactSpace S] {c : ℝ → MarkedSurface S}
    (hc : IsSurfaceFamily univ fun t => (c t).map)
    {g : ∀ t, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : (c t).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ t, IsInvariantI (g t)) {area : S → ℂ → ℂ → ℝ}
    (harea : ∀ t, ∀ (x : S) (v w : ℂ), (g t).inner ((c t).map x)
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c t).map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c t).map x w) = area x v w)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c 0).Carrier d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph (c 0).map '' V)
      (g 0) J₀)
    (hJV : ∀ s, ∀ x ∈ symmetricHomeomorph (c 0).map '' V, J₀ s x = complexStructurePath _ s x) :
    ∀ᶠ t in 𝓝 0, (∃ Ψ, IsInducedOff ((c 0).map.symm.trans (c t).map) Ψ
        (symmetricHomeomorph (c 0).map '' V) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator (transport Ψ J₀)
        (transport Ψ (complexStructurePath _)) (fun _ : Unit => complexStructurePath _) () s x)) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph (c t).map '' V)
        (g t) (continuedPath V (c 0) J₀ (c t)) := by
  have := (c 0).map.toHomeomorph.compactSpace
  have : CompactSpace (SymmetricProductSpace (c 0).Carrier d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set V₀ := symmetricHomeomorph (c 0).map '' V with hV₀
  have hV₀o : IsOpen V₀ := (symmetricHomeomorph (c 0).map).isOpenMap V hV
  have hdiag₀ := image_mk_subset_image_marking (c 0) hdiag
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ := hc.exists_isTrivialisedFamily isOpen_univ
    (mem_univ 0) (fun t _ => hg t) (fun t _ => harea t) hV₀o hdiag₀
  set I₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c 0).Carrier d) :=
    complexStructurePath _ with hI₀def
  have hI₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) I₀ :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  set I : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c 0).Carrier d) :=
    fun a => pullbackPath (Φ a) (complexStructurePath _) with hI
  have hI0 : I 0 = I₀ :=
    pullbackPath_complexStructurePath (hτid 0 (Metric.mem_ball_self hε)) _ hF.apply_base
  have hIs : ∀ x₀ : SymmetricProductSpace (c 0).Carrier d, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (I b.1) x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := hF.contDiffOn_pullback
  have hIsq : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : SymmetricProductSpace (c 0).Carrier d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), I a s x (I a s x v) = -v := fun a s hs x v =>
    mfderiv_injective (Φ a) x (by
      rw [intertwines_pullbackPath, intertwines_pullbackPath, map_neg]
      exact ComplexStructurePath.isAlmostComplexPath_smul_I.1 s hs _ _)
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt I₀ s x) := fun s hs x =>
    isUnit_add_complexStructure hdiag₀ (hg 0) hJ₀ hs x
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I 0 s x) := by
    intro s hs x
    rw [deformDenominator, hI0, sub_add_add_cancel]
    exact hJI s hs x
  obtain ⟨U', hU'sub, hU'o, h0U'⟩ := mem_nhds_iff.1 (eventually_isUnit_deformDenominator
    isOpen_univ (mem_univ 0) (contDiffOn_coefficients hJ₀.1.2) (contDiffOn_coefficients hI₀.2)
      hIs hunit)
  have hK0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt (deformPath J₀ I₀ I 0) s x = endAt J₀ s x := by
    intro s hs x
    show deformStructure (endAt J₀ s x) (endAt I₀ s x) (endAt (I 0) s x) = _
    rw [hI0]
    exact deformStructure_self (ContinuousLinearMap.ext (hJ₀.1.1 s hs x))
      (ContinuousLinearMap.ext (hI₀.1 s hs x)) (hJI s hs x)
  filter_upwards [eventually_tames_path hU'o h0U' hV₀o hdiag₀ (g 0)
      (contDiffOn_coefficients_deformPath (subset_univ U') (contDiffOn_coefficients hJ₀.1.2)
        (contDiffOn_coefficients hI₀.2) hIs fun a ha => hU'sub ha)
      fun s hs p hp v w hv hw => hJ₀.2.2 s hs p hp v w hv
        (hw.trans (ContinuousLinearMap.ext_iff.1 (hK0 s hs (SymmetricProductSpace.mk p)) _)),
    hU'o.mem_nhds h0U', Metric.ball_mem_nhds 0 hε] with a hta ha hball
  rw [← hτid a hball]
  have H := hF.isInducedOff hWV (mem_univ a)
  refine ⟨⟨Φ a, H, fun s hs => isUnit_deformDenominator_transport (hU'sub ha s hs)⟩, ?_⟩
  have hcont : continuedPath V (c 0) J₀ (c (τ a)) = transport (Φ a) (deformPath J₀ I₀ I a) := by
    refine (continuedPath_eq hJV H).trans (Eq.trans ?_ (transport_deformPath _ _ _ _ _).symm)
    show _ = deformPath _ _ (fun _ : Unit => transport (Φ a) (pullbackPath (Φ a)
      (complexStructurePath _))) ()
    rw [transport_pullbackPath]
  rw [hcont, ← image_image_marking V (c 0) (c (τ a)), ← H.image_eq]
  exact isNearlySymmetricPathFor_of_intertwines hF.isClosed_support hWV
    (hF.apply_of_notMem a (mem_univ a)) (hF.area_eq a (mem_univ a)) (intertwines_transport (Φ a) _)
    (isAlmostComplexPath_deformPath (subset_univ U') hJ₀.1 hI₀ hIs (fun a _ => hIsq a)
      (fun a ha => hU'sub ha) ha)
    (fun s hs x hx v => ContinuousLinearMap.ext_iff.1
      (deformStructure_of_eq (hJV s x hx) (hU'sub ha s hs x)) v) hta

/-- **Nearly symmetric paths extend to nearby parameters**, continuously along all smooth curves of
parameters. -/
theorem exists_continuedPath [CompactSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : E → MarkedSurface S} (hX : IsSurfaceFamily univ fun b => (X b).map)
    {g : ∀ b, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : (X b).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ b, IsInvariantI (g b)) {area : S → ℂ → ℂ → ℝ}
    (harea : ∀ b, ∀ (x : S) (v w : ℂ), (g b).inner ((X b).map x)
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X b).map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X b).map x w) = area x v w)
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {b₀ : E} {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (X b₀).Carrier d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph (X b₀).map '' V)
      (g b₀) J₀) :
    ∃ J : ∀ b, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (X b).Carrier d),
      (∀ s ∈ Icc (0 : ℝ) 1, J b₀ s = J₀ s) ∧ ∀ᶠ b in 𝓝 b₀,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph (X b).map '' V)
          (g b) (J b) ∧
        ∀ c : ℝ → E, ContDiff ℝ ∞ c → c 0 = b →
          IsContinuousPath V (fun t => X (c t)) fun t => J (c t) := by
  set J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (X b₀).Carrier d) :=
    fun s => J₀ (projIcc 0 1 zero_le_one s) with hJ₁def
  have hJ₁₀ : ∀ s ∈ Icc (0 : ℝ) 1, J₁ s = J₀ s := fun s hs => by
    simp only [hJ₁def, projIcc_of_mem zero_le_one hs]
  have hJ₁ := hJ₀.congr hJ₁₀
  have hJV : ∀ s, ∀ x ∈ symmetricHomeomorph (X b₀).map '' V,
      J₁ s x = complexStructurePath _ s x := fun s x hx =>
    ContinuousLinearMap.ext (hJ₀.2.1 _ (projIcc 0 1 zero_le_one s).2 x hx)
  refine ⟨fun b => continuedPath V (X b₀) J₁ (X b), fun s hs => ?_, ?_⟩
  · have H : IsInducedOff ((X b₀).map.symm.trans (X b₀).map) (Diffeomorph.refl _ _ _)
        (symmetricHomeomorph (X b₀).map '' V) := by
      refine ⟨∅, isClosed_empty, empty_subset _, fun x _ => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      exact ((symmetricMap_mk _ p).trans (congrArg SymmetricProductSpace.mk
        (funext fun k => (X b₀).map.apply_symm_apply (p k)))).symm
    have h := continuedPath_eq hJV H
    rw [transport_refl, transport_refl] at h
    refine (congrFun h s).trans (Eq.trans (funext fun x => ?_) (hJ₁₀ s hs))
    exact deformStructure_self (ContinuousLinearMap.ext (hJ₁.1.1 s hs x))
      (ContinuousLinearMap.ext (ComplexStructurePath.isAlmostComplexPath_smul_I.1 s hs x))
      (isUnit_add_complexStructure (image_mk_subset_image_marking _ hdiag) (hg b₀) hJ₁ hs x)
  have key : ∀ᶠ b in 𝓝 b₀, (∃ Ψ, IsInducedOff ((X b₀).map.symm.trans (X b).map) Ψ
        (symmetricHomeomorph (X b₀).map '' V) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator (transport Ψ J₁)
        (transport Ψ (complexStructurePath _)) (fun _ : Unit => complexStructurePath _) () s x)) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (symmetricHomeomorph (X b).map '' V)
        (g b) (continuedPath V (X b₀) J₁ (X b)) := by
    refine eventually_nhds_of_forall_curve fun c hc hcb => ?_
    subst hcb
    exact eventually_isNearlySymmetricPathFor_continuedPath (c := fun t => X (c t))
      (hX.comp hc.contDiffOn (mapsTo_univ _ _)) (fun t => hg (c t)) (fun t => harea (c t)) hV hdiag
        hJ₁ hJV
  filter_upwards [key] with b hb
  refine ⟨hb.2, fun c hc hcb => ?_⟩
  subst hcb
  obtain ⟨⟨Ψ, H, hunit⟩, -⟩ := hb
  exact isContinuousPath_continuedPath hJV hJ₁.1 (c := fun t => X (c t)) H hunit

end FurtherTheory.FloerNaturality
