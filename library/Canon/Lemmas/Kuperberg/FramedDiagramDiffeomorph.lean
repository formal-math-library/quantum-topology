/-
Framed Heegaard diagrams carried by a diffeomorphism.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# Framed Heegaard diagrams under diffeomorphisms

The numbers of a framed Heegaard diagram are read from the frame field through differentials
of functions on the manifold and of curves and charts in it. So an orientation-preserving
diffeomorphism `φ` which carries the frame field `F` to the frame field `G`, in the sense that
`G (φ p) = dφ_p ∘ F p`, carries a framed Heegaard diagram for `F` to a framed Heegaard diagram
for `G` with the same numbers (`Kuperberg.IsFramedHeegaardCode.map_diffeomorph`): the images of
the handlebodies and of the circles, with the function `h ∘ φ⁻¹` and the charts `φ ∘ χ`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M] [TopologicalSpace M']
  [ChartedSpace B' M']

section Differentials

variable {E₀ H₀ N : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N] [ChartedSpace H₀ N]

/-- The differential of a map into `M` followed by a diffeomorphism `φ` is the differential of
the map followed by that of `φ`, whether or not the map is differentiable. -/
theorem mfderiv_diffeomorph_comp_apply (φ : M ≃ₘ^∞⟮I, I'⟯ M') (f : N → M) (x : N)
    (w : TangentSpace J x) :
    mfderiv J I' (fun y => φ (f y)) x w = mfderiv I I' φ (f x) (mfderiv J I f x w) := by
  by_cases hf : MDifferentiableAt J I f x
  · have h := mfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp)) hf
    exact congrArg (fun A : TangentSpace J x →L[ℝ] TangentSpace I' (φ (f x)) => A w) h
  · have hf' : ¬MDifferentiableAt J I' (fun y => φ (f y)) x := fun h => by
      have h2 := MDifferentiableAt.comp x (φ.symm.contMDiff.mdifferentiableAt (by simp)) h
      have h3 : (φ.symm ∘ fun y => φ (f y)) = f := funext fun q => by simp
      rw [h3] at h2
      exact hf h2
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    exact (map_zero _).symm

/-- The differential of a function on `M`, carried to `M'` by a diffeomorphism `φ`, on the
image of a tangent vector under the differential of `φ`, is the differential of the function
on the vector. -/
theorem mfderiv_comp_diffeomorph_symm_apply (φ : M ≃ₘ^∞⟮I, I'⟯ M') (f : M → N) (p : M)
    (w : TangentSpace I p) :
    mfderiv I' J (fun q => f (φ.symm q)) (φ p) (mfderiv I I' φ p w) = mfderiv I J f p w := by
  by_cases hf : MDifferentiableAt I J f p
  · have hf' : MDifferentiableAt I' J (fun q => f (φ.symm q)) (φ p) := by
      refine MDifferentiableAt.comp (φ p) ?_ (φ.symm.contMDiff.mdifferentiableAt (by simp))
      rw [Diffeomorph.symm_apply_apply]
      exact hf
    have h := mfderiv_comp p hf' (φ.contMDiff.mdifferentiableAt (by simp))
    have h2 : ((fun q => f (φ.symm q)) ∘ φ) = f := funext fun q => by simp
    rw [h2] at h
    exact (congrArg (fun A : TangentSpace I p →L[ℝ] TangentSpace J (f p) => A w) h).symm
  · have hf' : ¬MDifferentiableAt I' J (fun q => f (φ.symm q)) (φ p) := fun h => by
      have h2 := MDifferentiableAt.comp p h (φ.contMDiff.mdifferentiableAt (by simp))
      have h3 : ((fun q => f (φ.symm q)) ∘ φ) = f := funext fun q => by simp
      rw [h3] at h2
      exact hf h2
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    rfl

end Differentials

variable {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}

/-- The coordinates of the differential of a function in a frame do not change when the
function and the frame are carried by a diffeomorphism. -/
theorem frameGradient_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : M → ℝ) (p : M) (i : Fin 3) :
    frameGradient G (fun q => h (φ.symm q)) (φ p) i = frameGradient F h p i := by
  rw [frameGradient, frameGradient, hG]
  exact mfderiv_comp_diffeomorph_symm_apply φ h p _

/-- The coordinates in a frame of the image of a vector under the differential of a map into
`M` do not change when the map and the frame are carried by a diffeomorphism. -/
theorem frame_symm_mfderiv_map_diffeomorph {E₀ H₀ N : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N]
    [ChartedSpace H₀ N] (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (f : N → M) (x : N)
    (w : TangentSpace J x) :
    (G (φ (f x))).symm (mfderiv J I' (fun y => φ (f y)) x w) =
      (F (f x)).symm (mfderiv J I f x w) := by
  rw [LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]
  exact mfderiv_diffeomorph_comp_apply φ f x w

/-- The velocity of a closed curve in the coordinates of a frame does not change when the curve
and the frame are carried by a diffeomorphism. -/
theorem frameVelocity_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (c : Circle → M) (τ : ℝ) :
    frameVelocity G (fun z => φ (c z)) τ = frameVelocity F c τ :=
  frame_symm_mfderiv_map_diffeomorph (J := 𝓘(ℝ, ℝ)) φ hG (fun s : ℝ => c (Circle.exp s)) τ
    (1 : ℝ)

/-- The zeros of the projection of the first vector of a frame to the level surfaces of a
function are carried along by a diffeomorphism. -/
theorem isCombingZero_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : M → ℝ) (p : M) :
    IsCombingZero G (fun q => h (φ.symm q)) (φ p) ↔ IsCombingZero F h p := by
  rw [IsCombingZero, IsCombingZero, frameGradient_map_diffeomorph φ hG,
    frameGradient_map_diffeomorph φ hG]

/-- The rotation and the twist of a framing along a circle are carried along by a
diffeomorphism. -/
theorem IsCircleRotation.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ} {c : Circle → M} {σ : ℝ}
    {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ} (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) :
    IsCircleRotation G (fun q => h (φ.symm q)) (fun z => φ (c z)) σ ϑ ψ θ ψ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  refine ⟨φ.contMDiff.comp h1, h2, h3, fun τ hτ => ?_, h5, h6, h7, h8, h9, ?_, ?_, ?_⟩
  · simp only [frameVelocity_map_diffeomorph φ hG, frameGradient_map_diffeomorph φ hG]
    exact h4 τ hτ
  · rw [frameGradient_map_diffeomorph φ hG]
    exact h10
  · rw [frameGradient_map_diffeomorph φ hG]
    exact h11
  · rw [frameGradient_map_diffeomorph φ hG]
    exact h12

/-- The winding of the projection of the first vector of a frame around the unit circle of a
chart is carried along by a diffeomorphism. -/
theorem HasCombingIndex.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {χ : EuclideanSpace ℝ (Fin 3) → M}
    {w : ℤ} (hχ : HasCombingIndex F χ w) : HasCombingIndex G (fun v => φ (χ v)) w := by
  obtain ⟨a, ha, hper, hang⟩ := hχ
  refine ⟨a, ha, hper, fun s => ?_⟩
  have e0 := frame_symm_mfderiv_map_diffeomorph (J := 𝓡 3) φ hG χ
    !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))
  have e1 := frame_symm_mfderiv_map_diffeomorph (J := 𝓡 3) φ hG χ
    !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ))
  rw [e0, e1]
  exact hang s

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

/-- A chart which straightens a level surface, followed by a diffeomorphism which preserves
orientation, is a chart which straightens the image of the surface. -/
theorem IsSurfaceChart.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsSurfaceChart o h χ) :
    IsSurfaceChart o' (fun q => h (φ.symm q)) (fun v => φ (χ v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  refine ⟨φ.contMDiff.comp h1, φ.injective.comp h2, fun v => ?_, fun v => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ (χ v)) (h3 v)
      (φ.contMDiff.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  · simp only [Diffeomorph.symm_apply_apply]
    exact h4 v

/-- A chart which shows a zero of index `w` of the projection of the first vector of a frame is
carried along by a diffeomorphism. -/
theorem IsZeroChart.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ} {w : ℤ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsZeroChart o F h χ w) :
    IsZeroChart o' G (fun q => h (φ.symm q)) (fun v => φ (χ v)) w := by
  obtain ⟨h1, h2, h3⟩ := hχ
  exact ⟨h1.map_diffeomorph φ hφ,
    fun v hv hz => h2 v hv ((isCombingZero_map_diffeomorph φ hG h (χ v)).1 hz),
    h3.map_diffeomorph φ hG⟩

/-- A chart which shows a zero of index `-1` of the projection of the first vector of a frame
is carried along by a diffeomorphism. -/
theorem IsBaseChart.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsBaseChart o F h χ) :
    IsBaseChart o' G (fun q => h (φ.symm q)) (fun v => φ (χ v)) :=
  IsZeroChart.map_diffeomorph φ hφ hG hχ

/-- The conditions on a lower circle of a framed diagram are carried along by a
diffeomorphism. -/
theorem IsLowerCircle.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ} {c : Circle → M} {θ : ℝ}
    {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ} (hc : IsLowerCircle o F h c θ ϑ ψ ψ₀) :
    IsLowerCircle o' G (fun q => h (φ.symm q)) (fun z => φ (c z)) θ ϑ ψ ψ₀ := by
  obtain ⟨h1, h2, χ, h3, h4⟩ := hc
  exact ⟨h1.map_diffeomorph φ hG, h2, fun v => φ (χ v), h3.map_diffeomorph φ hφ hG,
    congrArg φ h4⟩

/-- The conditions on an upper circle of a framed diagram are carried along by a
diffeomorphism. -/
theorem IsUpperCircle.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ} {c : Circle → M} {θ : ℝ}
    {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ} (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀) :
    IsUpperCircle o' G (fun q => h (φ.symm q)) (fun z => φ (c z)) θ ϑ ψ ψ₀ := by
  obtain ⟨h1, h2, χ, h3, h4⟩ := hc
  exact ⟨h1.map_diffeomorph φ hG, h2, fun v => φ (χ v), h3.map_diffeomorph φ hφ hG,
    congrArg φ h4⟩

/-- A chart which shows the zero of index `2` of the combing of a framed diagram is carried
along by a diffeomorphism. -/
theorem IsIndexTwoChart.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : IsIndexTwoChart o F h χ) :
    IsIndexTwoChart o' G (fun q => h (φ.symm q)) (fun v => φ (χ v)) := by
  obtain ⟨h1, ⟨combing, hc1, hc2, hc3⟩, h3, χu, χl, hu, hl, hup, hdown, heq⟩ := hχ
  refine ⟨h1.map_diffeomorph φ hφ, ⟨combing, hc1, hc2, fun s => ?_⟩, h3.map_diffeomorph φ hG,
    fun v => φ (χu v), fun v => φ (χl v), hu.map_diffeomorph φ hφ hG, hl.map_diffeomorph φ hφ hG,
    ?_, ?_, ?_⟩
  rotate_left
  · rwa [frameGradient_map_diffeomorph φ hG h]
  · rwa [frameGradient_map_diffeomorph φ hG h]
  · ext q
    obtain ⟨p, rfl⟩ : ∃ p, φ p = q := φ.surjective q
    have hp := Set.ext_iff.1 heq p
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq, isCombingZero_map_diffeomorph φ hG h p] at hp ⊢
    exact hp
  have e0 := frame_symm_mfderiv_map_diffeomorph (J := 𝓡 3) φ hG χ
    !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))
  have e1 := frame_symm_mfderiv_map_diffeomorph (J := 𝓡 3) φ hG χ
    !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ))
  rw [e0, e1]
  exact hc3 s

/-- A diffeomorphism which preserves orientation and carries the frame field `F` to the frame
field `G` carries a framed Heegaard diagram for `F` to a framed Heegaard diagram for `G`, with
the same numbers: the images of the two handlebodies with the images of the circles. -/
theorem IsFramedHeegaardCode.map_diffeomorph [T2Space M] [T2Space M'] (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hφ : o.Preserves o' φ) (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    IsFramedHeegaardCode o' G (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z))
      lower upper n t := by
  obtain ⟨hF, hd, h, hh, hH₁, hH₂, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hall, hlow, hupp⟩, χ, hχ, hoff, hzero⟩ := hcode
  have himage : ∀ S : Set M, φ '' S = {q | φ.symm q ∈ S} := fun S => by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hq
      exact ⟨φ.symm q, hq, φ.apply_symm_apply q⟩
  refine ⟨hF.map_diffeomorph φ hφ hG, hd.image φ.toHomeomorph, fun q => h (φ.symm q),
    hh.comp φ.symm.contMDiff, ?_, ?_, fun q hq => ?_, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀,
    fun i₀ => (hl i₀).map_diffeomorph φ hφ hG, fun j₀ => (hu j₀).map_diffeomorph φ hφ hG,
    ⟨ε, i, j, s, u, fun x => ?_, fun x y hxy => hinj x y (φ.injective hxy),
      fun i₀ j₀ z w hzw => ?_, hlow, hupp⟩,
    fun v => φ (χ v), hχ.map_diffeomorph φ hφ hG, fun v hv i₀ z => ?_, fun q hq hz => ?_⟩
  · rw [himage, hH₁]
    rfl
  · rw [himage, hH₂]
    rfl
  · obtain ⟨p, rfl⟩ := φ.surjective q
    obtain ⟨i₀, hi₀⟩ := hreg p (by simpa using hq)
    exact ⟨i₀, (frameGradient_map_diffeomorph φ hG h p i₀).trans_ne hi₀⟩
  · obtain ⟨⟨p, hp₁, hp₂⟩, hcross, hperp, hcount⟩ := hx x
    refine ⟨⟨φ p, ⟨hp₁.1, congrArg φ hp₁.2⟩, ⟨hp₂.1, congrArg φ hp₂.2⟩⟩,
      hcross.map_diffeomorph φ hφ, ?_, hcount⟩
    rw [frameVelocity_map_diffeomorph φ hG, frameVelocity_map_diffeomorph φ hG]
    exact hperp
  · obtain ⟨x, hx'⟩ := hall i₀ j₀ z w (φ.injective hzw)
    exact ⟨x, congrArg φ hx'⟩
  · exact ⟨fun hv' => (hoff v hv i₀ z).1 (φ.injective hv'),
      fun hv' => (hoff v hv i₀ z).2 (φ.injective hv')⟩
  · obtain ⟨p, rfl⟩ := φ.surjective q
    have hq' : h p = 0 := by simpa using hq
    rcases hzero p hq' ((isCombingZero_map_diffeomorph φ hG h p).1 hz) with ⟨i₀, rfl⟩ |
      ⟨j₀, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inr (Or.inl ⟨j₀, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)

end Kuperberg
