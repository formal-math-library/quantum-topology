/-
Fans up to homotopy and the scalars of loosely presented framings, carried by a diffeomorphism.
-/
import Canon.Lemmas.Hennings.SignOrder.Moves
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# Loosely presented framings under diffeomorphisms

An orientation-preserving diffeomorphism `φ` which carries the frame field `F` to the frame field
`G`, in the sense that `G (φ p) = dφ_p ∘ F p`, carries a Heegaard diagram that presents `F` up to
homotopy to one that presents `G` up to homotopy, with the same scalar.

## Main results

* `HasLooseFan.map_diffeomorph`: the fans.
* `IsLooseElement.map_diffeomorph`: the scalar.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Manifold
open IsPresentedFraming (IsFan modelCombing)
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M] [TopologicalSpace M'] [ChartedSpace B' M']
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G G' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {h : M → ℝ} {σ δ : ℝ}
  {g : ℕ} {γ α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- The form of a framing at the points where its first vector is normal to a surface is carried
along by a diffeomorphism. -/
theorem IsSidePinned.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (hF : IsSidePinned h σ γ χ δ F) :
    IsSidePinned (fun q => h (φ.symm q)) σ (fun j z => φ (γ j z)) (fun v => φ (χ v)) δ G := by
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => ?_, fun v hv hv2 i hi => ?_,
    fun q hq hz hpos => ?_⟩
  · rw [isCombingZero_map_diffeomorph φ hG, frameGradient_map_diffeomorph φ hG]
    exact hF.zero j
  · rw [frameVelocity_map_diffeomorph φ hG, frameVelocity_map_diffeomorph φ hG]
    exact hF.leaves j τ hτ
  · obtain ⟨c, hc, e⟩ := hF.model v hv
    refine ⟨c, hc, (hG (χ v) _).trans ?_⟩
    rw [e, map_smul]
    exact congrArg (c • ·) (mfderiv_diffeomorph_comp_apply (J := 𝓡 3) φ χ v (modelCombing v)).symm
  · have key : ∀ w, (G (φ (χ v))).symm (mfderiv (𝓡 3) I' (fun v => φ (χ v)) v w) =
        (F (χ v)).symm (mfderiv (𝓡 3) I χ v w) := fun w => by
      rw [LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]
      exact mfderiv_diffeomorph_comp_apply (J := 𝓡 3) φ χ v w
    exact (congrArg₂ (inner ℝ) (key _) (key _)).trans (hF.vertical v hv hv2 i hi)
  · obtain ⟨p, rfl⟩ : ∃ p, φ p = q := φ.surjective q
    rw [isCombingZero_map_diffeomorph φ hG] at hz
    rw [frameGradient_map_diffeomorph φ hG] at hpos
    rcases hF.mem p (by simpa using hq) hz hpos with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
    exacts [.inl ⟨j, rfl⟩, .inr ⟨v, hv, rfl⟩]

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

/-- A path of framings of this form is carried along by an orientation-preserving diffeomorphism. -/
theorem IsSideHomotopic.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    (hG' : ∀ p v, G' (φ p) v = mfderiv I I' φ p (F' p v))
    (hF : IsSideHomotopic o h σ γ χ F F') :
    IsSideHomotopic o' (fun q => h (φ.symm q)) σ (fun j z => φ (γ j z)) (fun v => φ (χ v))
      G G' := by
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hp⟩ := hF
  choose L hL using fun t => exists_frame_map_diffeomorph φ (K t)
  refine ⟨δ, hδ, L, ?_, frame_map_diffeomorph_unique φ (hL 0) hG,
    frame_map_diffeomorph_unique φ (hL 1) hG',
    fun t => ⟨(hp t).1.map_diffeomorph φ hφ (hL t), (hp t).2.map_diffeomorph φ (hL t)⟩⟩
  have h1 : Continuous fun q : (unitInterval × M') × EuclideanSpace ℝ (Fin 3) =>
      tangentMap I I' φ (⟨φ.symm q.1.2, K q.1.1 (φ.symm q.1.2) q.2⟩ : TangentBundle I M) :=
    (φ.contMDiff.continuous_tangentMap (by simp)).comp
      (hK.comp (((continuous_fst.comp continuous_fst).prodMk
        (φ.symm.continuous.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
  refine h1.congr fun ⟨⟨t, q⟩, v⟩ => ?_
  obtain ⟨p, rfl⟩ := φ.surjective q
  have hp : φ.symm (φ p) = p := φ.symm_apply_apply p
  show tangentMap I I' φ (⟨φ.symm (φ p), K t (φ.symm (φ p)) v⟩ : TangentBundle I M) =
    (⟨φ p, L t (φ p) v⟩ : TangentBundle I' M')
  rw [hp, tangentMap, hL]

/-- An orientation-preserving diffeomorphism carries fans up to homotopy to fans up to homotopy. -/
theorem HasLooseFan.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (hF : HasLooseFan o h σ γ χ F) :
    HasLooseFan o' (fun q => h (φ.symm q)) σ (fun j z => φ (γ j z)) (fun v => φ (χ v)) G := by
  obtain ⟨F', Θ, hFF', hΘ⟩ := hF
  obtain ⟨G', hG'⟩ := exists_frame_map_diffeomorph φ F'
  have himage : ∀ P : ℝ → Prop, φ '' {p | P (h p)} = {q | P (h (φ.symm q))} := fun P => by
    ext q
    exact ⟨fun ⟨p, hp, e⟩ => by rw [← e]; simpa using hp,
      fun hq => ⟨φ.symm q, hq, φ.apply_symm_apply q⟩⟩
  have h1 := hΘ.map_diffeomorph φ hG'
  rw [himage fun r => 0 ≤ σ * r, himage fun r => σ * r ≤ 0] at h1
  exact ⟨G', φ ∘ Θ, hFF'.map_diffeomorph φ hφ hG hG', h1⟩

/-- An orientation-preserving diffeomorphism carries a diagram that presents a framing up to
homotopy to such a diagram. -/
theorem IsLooselyPresented.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (hF : IsLooselyPresented o F h α β χ) :
    IsLooselyPresented o' G (fun q => h (φ.symm q)) (fun i z => φ (α i z)) (fun j z => φ (β j z))
      (fun v => φ (χ v)) :=
  ⟨hF.chart.map_diffeomorph φ hφ,
    fun v hv i z => ⟨fun e => (hF.off v hv i z).1 (φ.injective e),
      fun e => (hF.off v hv i z).2 (φ.injective e)⟩,
    hF.lower.map_diffeomorph φ hφ hG, hF.upper.map_diffeomorph φ hφ hG⟩

/-- An orientation-preserving diffeomorphism carries a diagram that presents a framing up to
homotopy to one with the same scalar. -/
theorem IsLooseElement.map_diffeomorph {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
    [IsManifold I ∞ M] [T2Space M] [TopologicalSpace M'] [ChartedSpace B M'] [IsManifold I ∞ M']
    [T2Space M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I q} {h : M → ℝ}
    {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
    {P : TypedIntegrals H L} {w : End (𝟙_ C)} (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I φ p (F p v)) (hF : IsLooseElement P o F h α β χ w) :
    IsLooseElement P o' G (fun q => h (φ.symm q)) (fun i z => φ (α i z)) (fun j z => φ (β j z))
      (fun v => φ (χ v)) w := by
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hr⟩ := hF
  have h1 := hc.map_diffeomorph φ hφ hG
  have h2 := h1.eq_lower
  have h3 := h1.eq_upper
  rw [← AdditionalLemmas.SignOrder.pairSign_map_diffeomorph φ hφ, h2, h3] at hr
  rw [h2, h3] at h1
  exact ⟨hF.map_diffeomorph φ hφ hG, θl, ϑl, ψl, θu, ϑu, ψu, h1, hr.map φ.injective⟩

end FurtherProofs.KuperbergFramed
