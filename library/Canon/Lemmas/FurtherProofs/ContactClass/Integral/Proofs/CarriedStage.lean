/-
Lemmas only: stages on diffeomorphic surfaces.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.Segments
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex

/-!
# Stages on diffeomorphic surfaces

An orientation preserving diffeomorphism carries a stage to one on another Riemann surface, with the
same image in the manifold.  Pairs of systems and their guards are carried along.

## Main definitions

* `FurtherProofs.ContactClass.carriedStage A hψ`: the stage on the other surface.

## Main results

* `FurtherProofs.ContactClass.isSystemPair_carried`: pairs of systems.
* `FurtherProofs.ContactClass.isGuard_carried`: guards.
-/

open Set Function Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory FloerAnalysis.SpinAdmissible
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A linear map of the plane multiplies the values of an alternating form on the images of `1` and
`i` and a third vector by its determinant. -/
private theorem alternating_comp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (P : ℂ →ₗ[ℝ] E) (L : ℂ →L[ℝ] ℂ) (v : E) :
    f ![P (L 1), P (L Complex.I), v] = L.det * f ![P 1, P Complex.I, v] := by
  have hz : ∀ z : ℂ, P z = z.re • P 1 + z.im • P Complex.I := fun z => by
    rw [← P.map_smul, ← P.map_smul, ← P.map_add]
    congr 1
    apply Complex.ext <;> simp
  let g : E → E → ℝ := fun x y => (f.curryLeft x).curryLeft y ![v]
  have hg : ∀ x y, f ![x, y, v] = g x y := fun x y => rfl
  have h0 : ∀ x, g x x = 0 := fun x =>
    f.map_eq_zero_of_eq ![x, x, v] (i := 0) (j := 1) rfl (by decide)
  have hs : g (P Complex.I) (P 1) = -g (P 1) (P Complex.I) := by
    have h := h0 (P 1 + P Complex.I)
    simp only [g, map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
      AlternatingMap.add_apply] at h h0 ⊢
    linarith [h0 (P 1), h0 (P Complex.I)]
  have hd := im_conj_mul_apply L 1 Complex.I
  simp only [map_one, one_mul, Complex.I_im, mul_one, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] at hd
  rw [hg, hg, hz (L 1), hz (L Complex.I), ← hd]
  have e : ∀ a b c d : ℝ, g (a • P 1 + b • P Complex.I) (c • P 1 + d • P Complex.I) =
      a * c * g (P 1) (P 1) + a * d * g (P 1) (P Complex.I) + b * c * g (P Complex.I) (P 1) +
        b * d * g (P Complex.I) (P Complex.I) := fun a b c d => by
    simp only [g, map_add, map_smul, AlternatingMap.curryLeft_add, AlternatingMap.curryLeft_smul,
      LinearMap.add_apply, LinearMap.smul_apply, AlternatingMap.add_apply,
      AlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [e, h0, h0, hs]
  ring

variable {S : Type} [TopologicalSpace S]

/-- The component of a family of carried circles. -/
private theorem existsUnique_mem_carried {X : Type*} [TopologicalSpace X] {k n : ℕ} (e : X ≃ₜ S)
    {c : Fin n → Circle → X} {w : Fin k → X}
    (h : ∀ p ∉ ⋃ i, range (c i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) (p : S)
    (hp : p ∉ ⋃ i, range (e ∘ c i)) :
    ∃! m, e (w m) ∈ connectedComponentIn (⋃ i, range (e ∘ c i))ᶜ p := by
  obtain ⟨q, rfl⟩ := e.surjective p
  have hu : (⋃ i, range (e ∘ c i)) = e '' ⋃ i, range (c i) := by
    simp only [range_comp, image_iUnion]
  rw [hu, e.injective.mem_set_image] at hp
  rw [hu, ← image_compl_eq e.bijective, ← e.image_connectedComponentIn hp]
  simpa only [e.injective.mem_set_image] using h q hp

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The diagram `D` on the surface `S` to which a diffeomorphism leads. -/
abbrev carriedDiagram (D : PointedDiagram) (ψ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := S
  isOfType := D.isOfType.of_homeomorph ψ.toHomeomorph
  lower i := ψ ∘ D.lower i
  upper i := ψ ∘ D.upper i
  w := ψ ∘ D.w
  lower_isSmoothEmbedding i := (D.lower_isSmoothEmbedding i).diffeomorph_comp ψ
  upper_isSmoothEmbedding i := (D.upper_isSmoothEmbedding i).diffeomorph_comp ψ
  lower_disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective ψ.injective (D.lower_disjoint hij)
  upper_disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective ψ.injective (D.upper_disjoint hij)
  transverse := crosses_comp ψ (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
    (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse
  w_injective := ψ.injective.comp D.w_injective
  w_notMem m h := D.w_notMem m (by
    simp only [range_comp, ← image_iUnion, ← image_union, comp_apply] at h
    exact ψ.injective.mem_set_image.1 h)
  lower_component := existsUnique_mem_carried ψ.toHomeomorph D.lower_component
  upper_component := existsUnique_mem_carried ψ.toHomeomorph D.upper_component

variable {M : Canon.ClosedOrientedManifold 3} (A : Stage M)
  {ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

/-- The stage `A` on the surface `S` to which an orientation preserving diffeomorphism leads. -/
abbrev carriedStage (hψ : IsOrientationPreservingOn ψ univ) : Stage M where
  diagram := carriedDiagram A.diagram ψ
  k_eq_one := A.k_eq_one
  side := A.side
  isOpen_side := A.isOpen_side
  map := A.map ∘ ψ.symm
  placed :=
    { isEmbedding := A.placed.isEmbedding.comp ψ.symm.toHomeomorph.isEmbedding
      contMDiff := A.placed.contMDiff.comp ψ.symm.contMDiff
      injective_mfderiv := fun x => by
        rw [mfderiv_comp x (A.placed.contMDiff.mdifferentiable (by simp) _)
          (ψ.symm.contMDiff.mdifferentiable (by simp) _)]
        exact (A.placed.injective_mfderiv _).comp (injective_mfderiv ψ.symm x)
      range_eq := (ψ.symm.surjective.range_comp A.map).trans A.placed.range_eq
      oriented := fun x v hv => by
        obtain ⟨f, hf, hfo, hpos⟩ := A.placed.oriented (ψ.symm x) v hv
        refine ⟨f, hf, hfo, ?_⟩
        have hd := isOrientationPreservingOn_symm hψ x (mem_univ x)
        have h := alternating_comp_apply (E := EuclideanSpace ℝ (Fin 3))
          (f.domDomCongr (finCongr finrank_euclideanSpace_fin))
          (differential 𝓘(ℝ, ℂ) (𝓡 3) A.map (ψ.symm x)).toLinearMap
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm x) v
        have hc := differential_comp (I := 𝓘(ℝ, ℂ)) (x := x)
          (A.placed.contMDiff.mdifferentiable (by simp) (ψ.symm x))
          (ψ.symm.contMDiff.mdifferentiable (by simp) x)
        rw [hc]
        exact lt_of_lt_of_eq (mul_pos hd hpos) h.symm
      lower_null := fun i => by
        obtain ⟨F, hF, he⟩ := A.placed.lower_null i
        exact ⟨F, hF, fun ζ u h => (he ζ u h).trans (by simp)⟩
      upper_null := fun i => by
        obtain ⟨F, hF, he⟩ := A.placed.upper_null i
        exact ⟨F, hF, fun ζ u h => (he ζ u h).trans (by simp)⟩ }

section Pairs

variable {A} {hψ : IsOrientationPreservingOn ψ univ} {n : ℕ}
  {a b : Fin n → Circle → A.diagram.Surface}

/-- Carried sets have the same image in the manifold. -/
theorem carriedStage_map_image (Y : Set A.diagram.Surface) :
    (carriedStage A hψ).map '' (ψ '' Y) = A.map '' Y := by
  rw [image_image]
  exact image_congr fun x _ => congrArg A.map (ψ.symm_apply_apply x)

/-- Carried circles bound where the circles do. -/
theorem boundsIn_carried {T : Set M.carrier} (h : A.BoundsIn T a) :
    (carriedStage A hψ).BoundsIn T fun i => ψ ∘ a i := fun i => by
  rw [range_comp, carriedStage_map_image]
  exact h i

/-- **Pairs of systems are carried along.** -/
theorem isSystemPair_carried (g : A.IsSystemPair a b) :
    (carriedStage A hψ).IsSystemPair (fun i => ψ ∘ a i) fun i => ψ ∘ b i := by
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real A.diagram.Surface
  have hw : range (carriedStage A hψ).diagram.w = ψ '' range A.diagram.w :=
    range_comp ψ A.diagram.w
  exact ⟨g.card_eq, hw ▸ g.lower.map ψ, hw ▸ g.upper.map ψ,
    crosses_comp ψ (fun i => (g.lower.isSmoothEmbedding i).contMDiff)
      (fun i => (g.upper.isSmoothEmbedding i).contMDiff) g.crosses,
    boundsIn_carried g.lower_bounds, boundsIn_carried g.upper_bounds⟩

end Pairs

/-- **Guards are carried along.** -/
theorem isGuard_carried {A : Stage M} {ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    {hψ : IsOrientationPreservingOn ψ univ} {o : _root_.Manifold.Orientation (𝓡 3) M.carrier}
    {f : Flavour} {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}
    (hQ : IsGuard o f s A a b Q) :
    IsGuard o f s (carriedStage A hψ) (fun i => ψ ∘ a i) (fun i => ψ ∘ b i) (ψ '' Q) := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hQ
  have hu : ∀ {F : CutFamily A.diagram.Surface (Fin A.diagram.d)}
      {a : Fin A.diagram.d → Circle → A.diagram.Surface}, F.union = Manifold3.circleSet a →
      (F.comap ψ.symm.toHomeomorph).union = Manifold3.circleSet fun i => ψ ∘ a i := by
    intro F a hF
    rw [Manifold3.circleSet_comp, ← hF]
    show (⋃ i, ψ.symm ⁻¹' F.curve i) = _
    rw [← preimage_iUnion]
    exact (ψ.toEquiv.image_eq_preimage_symm _).symm
  refine ⟨?_, F.comap ψ.symm.toHomeomorph, G.comap ψ.symm.toHomeomorph, h, hu hFu, hu hGu,
    fun hk hc => hh hk fun θ h1 h2 h3 => ?_, fun v u L hL hv => ?_⟩
  · rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
    exact disjoint_image_of_injective ψ.injective hQd
  · obtain ⟨g, hg⟩ := hc θ h1 h2 h3
    refine ⟨g.comp ⟨ψ, ψ.continuous⟩, fun x => ?_⟩
    have := hg (ψ x)
    simpa [carriedStage, CutFamily.combo_comap] using this
  · have hval : ∀ x, liftValue F G v u (L.comp ⟨ψ, ψ.continuous⟩) x =
        liftValue (F.comap ψ.symm.toHomeomorph) (G.comap ψ.symm.toHomeomorph) v u L (ψ x) :=
      fun x => by simp [liftValue, CutFamily.combo_comap]
    have hL' : IsPeriodicLift F G (range A.diagram.w) v u (L.comp ⟨ψ, ψ.continuous⟩) := by
      refine ⟨fun x => ?_, ?_⟩
      · have := hL.1 (ψ x)
        simpa [CutFamily.combo_comap] using this
      · rintro _ ⟨m, rfl⟩
        rw [hval]
        exact hL.2 _ ⟨m, rfl⟩
    obtain ⟨hs, hw⟩ := hwit v u _ hL' hv
    refine ⟨fun hf n hn => ?_, fun hf h0 => ?_⟩
    · obtain ⟨q, hq, hlt⟩ := hs hf n hn
      exact ⟨ψ q, mem_image_of_mem _ hq, by rwa [← hval]⟩
    · obtain ⟨⟨q, hq, hlt⟩, q', hq', hlt'⟩ := hw hf h0
      exact ⟨⟨ψ q, mem_image_of_mem _ hq, by rwa [← hval]⟩,
        ψ q', mem_image_of_mem _ hq', by rwa [← hval]⟩

/-- **A diagram over a carried pair is over the pair.** -/
theorem isOver_of_carried {X : BasedThreeManifold} {A : Stage X.toClosed}
    {ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {hψ : IsOrientationPreservingOn ψ univ}
    {n : ℕ} {a b : Fin n → Circle → A.diagram.Surface} (g : A.IsSystemPair a b)
    (g' : (carriedStage A hψ).IsSystemPair (fun i => ψ ∘ a i) fun i => ψ ∘ b i)
    {D : AnalyticDiagram X.orientation} (h : g'.stage.IsOver D) : g.stage.IsOver D := by
  have hc : ∀ c : Fin n → Circle → A.diagram.Surface,
      (range fun i => range ((A.map ∘ ψ.symm) ∘ (ψ ∘ c i))) = range fun i => range (A.map ∘ c i) :=
    fun c => congrArg range (funext fun i => congrArg range (funext fun z =>
      congrArg A.map (ψ.symm_apply_apply _)))
  have hw : A.map '' range A.diagram.w = (A.map ∘ ψ.symm) '' range (ψ ∘ A.diagram.w) := by
    rw [range_comp ψ]
    exact (carriedStage_map_image (hψ := hψ) _).symm
  exact ⟨h.1, h.2, h.3.trans (hc a), h.4.trans (hc b), hw.trans h.5⟩

end FurtherProofs.ContactClass

end
