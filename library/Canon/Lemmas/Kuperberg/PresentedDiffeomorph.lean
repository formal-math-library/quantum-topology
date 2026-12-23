/-
The framing which a Heegaard diagram presents, carried by a diffeomorphism.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Presented framings under diffeomorphisms

The conditions of `Kuperberg.Integrals.IsFramedValue.IsPresented` speak of the frame field
through differentials of maps into the manifold only. So an orientation-preserving
diffeomorphism `φ` which carries the frame field `F` to the frame field `F'`, in the sense that
`F' (φ p) = dφ_p ∘ F p`, carries a Heegaard diagram which presents `F` to one which presents
`F'` (`Kuperberg.Integrals.IsFramedValue.IsPresented.map_diffeomorph`), fans going to fans
(`Kuperberg.IsPresentedFraming.IsFan.map_diffeomorph`) and the second framing of the presented
mean to the second one (`Kuperberg.IsPresentedFraming.IsPartner.map_diffeomorph`).
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Kuperberg

namespace IsPresentedFraming

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M']

/-- The differential of a diffeomorphism is bijective. -/
theorem bijective_mfderiv_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (p : M) :
    Function.Bijective (mfderiv I I' φ p) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) p).bijective

/-- A frame carried by a diffeomorphism reads the carried vectors as the frame read the
vectors. -/
theorem symm_apply_mfderiv_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (p : M) (w : TangentSpace I p) :
    (G (φ p)).symm (mfderiv I I' φ p w) = (F p).symm w := by
  rw [LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]

/-- The differential of a map into `M` followed by a diffeomorphism. -/
theorem mfderiv_diffeomorph_comp (φ : M ≃ₘ^∞⟮I, I'⟯ M') {Θ : EuclideanSpace ℝ (Fin 3) → M}
    {v : EuclideanSpace ℝ (Fin 3)} (hΘ : MDifferentiableAt (𝓡 3) I Θ v)
    (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) I' (φ ∘ Θ) v w = mfderiv I I' φ (Θ v) (mfderiv (𝓡 3) I Θ v w) := by
  rw [mfderiv_comp v (φ.contMDiff.mdifferentiableAt (by simp)) hΘ]
  rfl

/-- A diffeomorphism which carries the frame field `F` to the frame field `G` carries the fans
for `F` to fans for `G`. -/
theorem IsFan.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {H S : Set M} {g : ℕ}
    {γ : Fin g → Circle → M} {ε : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFan F H S γ ε e Θ) :
    IsFan G (φ '' H) (φ '' S) (fun j z => φ (γ j z)) ε (φ ∘ e) (φ ∘ Θ) := by
  obtain ⟨h1, h2, h3, h4, ⟨d, hd, hdisj, himg, hbd⟩, h6, h7, h8, h9⟩ := h
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < ε * v 2} :=
    isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous))
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 →
      MDifferentiableAt (𝓡 3) I Θ v := fun v hv =>
    ((h2.contMDiffAt (hopen.mem_nhds hv)).mdifferentiableAt (by simp))
  have hinj : Function.Injective (φ : M → M') := φ.injective
  have hvel : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < ε * v 2 →
      fanVelocity G (φ ∘ Θ) v = fanVelocity F Θ v := fun v hv => by
    change (G (φ (Θ v))).symm (mfderiv (𝓡 3) I' (φ ∘ Θ) v (EuclideanSpace.single 2 1)) = _
    rw [mfderiv_diffeomorph_comp φ (hdiff v hv), symm_apply_mfderiv_diffeomorph φ hG]
    rfl
  refine ⟨φ.continuous.comp_continuousOn h1, φ.contMDiff.comp_contMDiffOn h2,
    hinj.comp_injOn h3, fun v hv => ?_, ⟨fun j z => φ (d j z),
      fun j => ⟨?_, ?_, ?_, ?_, fun z => ?_⟩, ?_, ?_, ?_⟩,
    fun v hv hv' => congrArg φ (h6 v hv hv'), fun v hv => ?_, fun x hx hγ => ?_,
    fun j => (h9 j).map isOpen_univ (fun q _ => φ.isLocalDiffeomorph q) hinj.injOn
      (fun q _ => hG q) (subset_univ H) (fun _ _ => hinj.mem_set_image) h1 (fun _ _ => mem_univ _)
      hdiff (mem_univ _)⟩
  · have : (mfderiv (𝓡 3) I' (φ ∘ Θ) v : EuclideanSpace ℝ (Fin 3) → TangentSpace I' (φ (Θ v))) =
        (mfderiv I I' φ (Θ v)) ∘ (mfderiv (𝓡 3) I Θ v) :=
      funext fun w => mfderiv_diffeomorph_comp φ (hdiff v hv) w
    rw [this]
    exact (bijective_mfderiv_diffeomorph φ (Θ v)).comp (h4 v hv)
  · exact φ.toHomeomorph.isEmbedding.comp (hd j).1
  · rintro _ ⟨z, rfl⟩
    exact ⟨d j z, (hd j).2.1 ⟨z, rfl⟩, rfl⟩
  · intro z
    change φ (d j z) ∈ φ '' S ↔ _
    rw [hinj.mem_set_image]
    exact (hd j).2.2.1 z
  · intro z u hzu
    exact congrArg φ ((hd j).2.2.2.1 z u hzu)
  · have h := ((hd j).2.2.2.2 z).map isOpen_univ (fun q _ => φ.isLocalDiffeomorph q) hinj.injOn
      (subset_univ H) (fun _ _ => hinj.mem_set_image) (subset_univ _) (mem_univ _)
    rwa [← range_comp] at h
  · intro j j' hjj'
    have h := hdisj hjj'
    change Disjoint (range (φ ∘ d j)) (range (φ ∘ d j'))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hinj).2 h
  · rw [image_comp, himg, image_sdiff hinj, image_sdiff hinj, image_iUnion]
    congr 2
    funext j
    rw [← range_comp]
    rfl
  · rw [image_comp]
    refine (image_mono hbd).trans ?_
    rw [image_union, image_inter hinj, image_iUnion]
    refine union_subset_union_right _ (le_of_eq ?_)
    congr 1
    funext j
    rw [← range_comp]
    rfl
  · rw [hvel v hv]
    exact h7 v hv
  · obtain ⟨ν, hν, hν0, hnormal, hdisc⟩ := h8 x hx fun j hz => hγ j (congrArg φ hz)
    refine ⟨ν, hν.congr' ?_, hν0, fun c hc hmem hc0 => ?_, fun hS => ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin] with v hv
      rw [hvel v hv]
    · have hc' : ∀ t, φ.symm (c t) ∈ H ∩ S := fun t => by
        obtain ⟨⟨p, hp, e⟩, ⟨q, hq, e'⟩⟩ := hmem t
        rw [← e, φ.symm_apply_apply]
        exact ⟨hp, by rwa [hinj (e.trans e'.symm)]⟩
      have h := hnormal (φ.symm ∘ c) (φ.symm.contMDiff.comp hc) hc'
        (by rw [Function.comp_apply, hc0]; exact φ.symm_apply_apply (Θ x))
      have e : c = φ ∘ (φ.symm ∘ c) := funext fun t => (φ.apply_symm_apply (c t)).symm
      have hd' : MDifferentiableAt 𝓘(ℝ, ℝ) I (φ.symm ∘ c) 0 :=
        (φ.symm.contMDiff.comp hc).mdifferentiableAt (by simp)
      have hx0 : φ.symm (c 0) = Θ x := by rw [hc0]; exact φ.symm_apply_apply (Θ x)
      rw [e, mfderiv_comp 0 (φ.contMDiff.mdifferentiableAt (by simp)) hd']
      change inner ℝ ν ((G (φ (Θ x))).symm (mfderiv I I' φ (φ.symm (c 0))
        (mfderiv 𝓘(ℝ, ℝ) I (φ.symm ∘ c) 0 (1 : ℝ)))) = 0
      rw [hx0]
      exact (congrArg (inner ℝ ν) (symm_apply_mfderiv_diffeomorph φ hG (Θ x) _)).trans h
    · obtain ⟨hC, hT⟩ := hdisc fun hz => hS ⟨Θ x, hz, rfl⟩
      refine ⟨(φ.contMDiff.of_le (by simp)).contMDiffAt.comp _ hC, fun w r hw => hT w r ?_⟩
      rw [← hw]
      let P : EuclideanSpace ℝ (Fin 2) → M := fun p => Θ !₂[p 0, p 1, 0]
      have hP : P !₂[x 0, x 1] = Θ x := by
        refine congrArg Θ ?_
        ext i
        fin_cases i <;> simp [hx]
      show (F (Θ x)).symm (mfderiv (𝓡 2) I P !₂[x 0, x 1] w) =
        (G (φ (Θ x))).symm (mfderiv (𝓡 2) I' (φ ∘ P) !₂[x 0, x 1] w)
      rw [mfderiv_comp _ (φ.contMDiff.mdifferentiableAt (by simp))
        (hC.mdifferentiableAt one_ne_zero)]
      change (F (Θ x)).symm _ = (G (φ (Θ x))).symm (mfderiv I I' φ (P !₂[x 0, x 1])
        (mfderiv (𝓡 2) I P !₂[x 0, x 1] w))
      rw [hP]
      exact (symm_apply_mfderiv_diffeomorph φ hG (Θ x) _).symm

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

variable {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {F' G' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- A diffeomorphism which preserves orientation and carries the frame field `F` to the frame
field `F'` carries a Heegaard diagram which presents `F` in the chart `χ` to one which presents
`F'` in the chart `φ ∘ χ`: the images of the two handlebodies with the images of the circles. -/
theorem IsPresentedIn.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v)) (h : IsPresentedIn o F H₁ H₂ α β χ) :
    IsPresentedIn o' F' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun i z => φ (β i z))
      (φ ∘ χ) := by
  obtain ⟨hχ, hχinj, hχo, hside, hcirc, hmodel, ⟨Θ₂, hΘ₂⟩, ⟨Θ₁, hΘ₁⟩⟩ := h
  have hinj : Function.Injective (φ : M → M') := φ.injective
  have hφd : ∀ p, MDifferentiableAt I I' φ p := fun p =>
    φ.contMDiff.mdifferentiableAt (by simp)
  have hχd : ∀ v, MDifferentiableAt (𝓡 3) I χ v := fun v => hχ.mdifferentiableAt (by simp)
  refine ⟨φ.contMDiff.comp hχ, hinj.comp hχinj, fun v => ?_, fun v => ?_, fun v hv i z => ?_,
    fun v hv => ?_, ⟨φ ∘ Θ₂, hΘ₂.map_diffeomorph φ hF⟩, ⟨φ ∘ Θ₁, hΘ₁.map_diffeomorph φ hF⟩⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ (χ v)) (hχo v) (hφd _) (hχd v)
  · change (φ (χ v) ∈ φ '' H₁ ↔ _) ∧ (φ (χ v) ∈ φ '' H₂ ↔ _)
    rw [hinj.mem_set_image, hinj.mem_set_image]
    exact hside v
  · exact ⟨fun hz => (hcirc v hv i z).1 (hinj hz), fun hz => (hcirc v hv i z).2 (hinj hz)⟩
  · obtain ⟨c, hc, hF₀⟩ := hmodel v hv
    refine ⟨c, hc, ?_⟩
    change F' (φ (χ v)) _ = c • mfderiv (𝓡 3) I' (φ ∘ χ) v (modelCombing v)
    rw [hF, hF₀, mfderiv_diffeomorph_comp φ (hχd v), map_smul]

open Integrals.IsFramedValue (IsPresented) in
/-- A diffeomorphism which preserves orientation and carries the frame field `F` to the frame
field `F'` carries a Heegaard diagram which presents `F` to one which presents `F'`. -/
theorem _root_.Kuperberg.Integrals.IsFramedValue.IsPresented.map_diffeomorph
    (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v)) (h : IsPresented o F H₁ H₂ α β) :
    IsPresented o' F' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun i z => φ (β i z)) :=
  let ⟨χ, hχ⟩ := h
  ⟨φ ∘ χ, hχ.map_diffeomorph φ hφ hF⟩

/-- A diffeomorphism which preserves orientation carries a partner of the frame field `F` in the
chart `χ` to a partner of the carried frame field in the chart `φ ∘ χ`. -/
theorem IsPartner.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v))
    (hG : ∀ p v, G' (φ p) v = mfderiv I I' φ p (G p v)) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (h : IsPartner o F G χ) : IsPartner o' F' G' (φ ∘ χ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.map_diffeomorph φ hφ hG, fun q hq => ?_, fun v hv c hc he => h3 v hv c hc ?_⟩
  · have hinj : Function.Injective (φ : M → M') := φ.injective
    obtain ⟨p, rfl⟩ : ∃ p, φ p = q := φ.surjective q
    rw [Set.image_comp, hinj.mem_set_image] at hq
    exact LinearEquiv.ext fun v => by rw [hF, hG, h2 p hq]
  · have he' : mfderiv I I' φ (χ v) (G (χ v) (EuclideanSpace.single 0 1)) =
        -c • mfderiv (𝓡 3) I' (φ ∘ χ) v (rightCombing v) := (hG _ _).symm.trans he
    rw [mfderiv_diffeomorph_comp φ (hχ.mdifferentiableAt (by simp)), ← map_smul] at he'
    exact (bijective_mfderiv_diffeomorph φ _).injective he'

end IsPresentedFraming

end Kuperberg
