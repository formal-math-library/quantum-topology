/-
Concordance of knots is an equivalence relation, and isotopic knots are concordant.
-/
import Canon.Knot.Concordance
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.Isotopy

/-!
# First properties of concordance

* `Knot.isConcordance_track`, `Knot.isConcordance_cylinder`: the track of a smooth family of
  knots that is constant near both ends, and in particular the product annulus over a knot, is a
  concordance.
* `Knot.IsConcordance.symm`, `Knot.IsConcordance.trans`, `Knot.IsConcordance.reverse`: a
  concordance turned upside down, two concordances stacked, and a concordance with the direction
  of the circle reversed are concordances.
* `Knot.Concordant.refl`, `Knot.Concordant.symm`, `Knot.Concordant.trans`,
  `Knot.concordant_equivalence`: concordance is an equivalence relation.
* `Knot.Link.IsotopicB.concordant`: isotopic knots are concordant.
* `Knot.Concordant.reverse`: the reverses of concordant knots are concordant.
* `Knot.IsConcordance.map`, `Knot.Concordant.map`, `Knot.Concordant.toSphere`: the images of
  concordant knots under a smooth injective immersion of the ambient manifold are concordant; in
  particular knots that are concordant in `ℝ³` are concordant in the three-sphere.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K₀ K₁ K₂ : Link I M 1} {F G : ℝ × ℝ → M × ℝ}

/-- The track `(t, u) ↦ (Φ (φ u) t, u)` of a smooth family `Φ` of knots, run through by a smooth
function `φ` that is constant near and before `0` and near and after `1`, is a concordance from
the first to the last knot of the family. -/
theorem isConcordance_track {Φ : ℝ → Link I M 1}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 0 p.2) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {a b ε : ℝ} (hε : 0 < ε) (ha : ∀ u, u < ε → φ u = a)
    (hb : ∀ u, 1 - ε < u → φ u = b) : IsConcordance (Φ a) (Φ b) (Annulus.track Φ φ) := by
  refine ⟨Annulus.contMDiff_track hΦ hφ, Annulus.track_periodic Φ φ, ⟨ε, hε, fun t u hu => ?_⟩,
    ⟨ε, hε, fun t u hu => ?_⟩, fun t u h0 h1 => ⟨h0, h1⟩,
    fun s t u v h => Annulus.track_injective Φ φ h, Annulus.injective_mfderiv_track hΦ hφ⟩
  · rw [Annulus.track_apply, ha u hu]
  · rw [Annulus.track_apply, hb u hu]

/-- The product annulus `(t, u) ↦ (K t, u)` over a knot `K` is a concordance from `K` to `K`. -/
theorem isConcordance_cylinder (K : Link I M 1) :
    IsConcordance K K fun p : ℝ × ℝ => (K 0 p.1, p.2) :=
  isConcordance_track (Φ := fun _ => K) (φ := fun _ => 0) ((K.contMDiff 0).comp contMDiff_snd)
    contDiff_const (a := 0) (b := 0) one_pos (fun _ _ => rfl) (fun _ _ => rfl)

/-- A concordance from `K₀` to `K₁` turned upside down, `(t, u) ↦ (x, 1 - h)` where
`(x, h) = F (t, 1 - u)`, is a concordance from `K₁` to `K₀`. -/
theorem IsConcordance.symm (h : IsConcordance K₀ K₁ F) :
    IsConcordance K₁ K₀ (Annulus.rescale (-1) 1 (-1) 1 F) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hd⟩ := h
  refine ⟨Annulus.contMDiff_rescale _ _ _ _ hs, fun t u => ?_, ⟨ε₁, hε₁, fun t u hu => ?_⟩,
    ⟨ε₀, hε₀, fun t u hu => ?_⟩, fun t u hu0 hu1 => ?_, fun s t u v h => ?_, fun p => ?_⟩
  · rw [Annulus.rescale_apply, Annulus.rescale_apply, hp]
  · rw [Annulus.rescale_apply, h1 t _ (by linarith)]
    ext
    · rfl
    · simp only
      ring
  · rw [Annulus.rescale_apply, h0 t _ (by linarith)]
    ext
    · rfl
    · simp only
      ring
  · obtain ⟨a, b⟩ := hm t (-1 * u + 1) (by linarith) (by linarith)
    rw [Annulus.rescale_apply]
    constructor <;> simp only <;> linarith
  · rw [Annulus.rescale_apply, Annulus.rescale_apply] at h
    have h' : F (s, -1 * u + 1) = F (t, -1 * v + 1) :=
      Prod.ext (Prod.mk.inj h).1 (by linarith [(Prod.mk.inj h).2])
    obtain ⟨e, k⟩ := hi _ _ _ _ h'
    exact ⟨by linarith, k⟩
  · exact Annulus.injective_mfderiv_rescale (by norm_num) (by norm_num) 1 1 hs p (hd _)

/-- A concordance from `K₀` to `K₁` stacked under a concordance from `K₁` to `K₂`, each run
through at double speed and at half height, is a concordance from `K₀` to `K₂`. -/
theorem IsConcordance.trans (h : IsConcordance K₀ K₁ F) (h' : IsConcordance K₁ K₂ G) :
    IsConcordance K₀ K₂ (Annulus.stack F G) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hd⟩ := h
  obtain ⟨hs', hp', ⟨δ₀, hδ₀, g0⟩, ⟨δ₁, hδ₁, g1⟩, gm, gi, gd⟩ := h'
  exact ⟨Annulus.contMDiff_stack hε₁ hδ₀ h1 g0 hs hs', Annulus.stack_periodic hp hp',
    ⟨min ε₀ 1 / 2, half_pos (lt_min hε₀ one_pos), fun t u hu => Annulus.stack_eq_bottom h0 hu⟩,
    ⟨min δ₁ 1 / 2, half_pos (lt_min hδ₁ one_pos), fun t u hu => Annulus.stack_eq_top g1 hu⟩,
    fun t u hu0 hu1 => Annulus.stack_snd_mem hδ₀ hm g0 gm hu0 hu1,
    fun s t u v h => Annulus.stack_injective hε₀ hδ₀ hδ₁ h0 hm g0 g1 gm hi gi h,
    Annulus.injective_mfderiv_stack hε₁ hδ₀ h1 g0 hs hs' hd gd⟩

/-- A concordance from `K₀` to `K₁` with the direction of the circle reversed,
`(t, u) ↦ F (-t, u)`, is a concordance from the reverse of `K₀` to the reverse of `K₁`. -/
theorem IsConcordance.reverse (h : IsConcordance K₀ K₁ F) :
    IsConcordance K₀.reverse K₁.reverse (Annulus.reverse F) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hd⟩ := h
  refine ⟨Annulus.contMDiff_reverse hs, fun t u => ?_, ⟨ε₀, hε₀, fun t u hu => ?_⟩,
    ⟨ε₁, hε₁, fun t u hu => ?_⟩, fun t u hu0 hu1 => hm (-t) u hu0 hu1, fun s t u v h => ?_,
    fun p => Annulus.injective_mfderiv_reverse hs p (hd _)⟩
  · rw [Annulus.reverse_apply, Annulus.reverse_apply, ← hp (-(t + 2 * Real.pi)) u]
    congr 2
    ring
  · rw [Annulus.reverse_apply, h0 (-t) u hu, Link.reverse_apply]
  · rw [Annulus.reverse_apply, h1 (-t) u hu, Link.reverse_apply]
  · rw [Annulus.reverse_apply, Annulus.reverse_apply] at h
    obtain ⟨e, k, hk⟩ := hi _ _ _ _ h
    exact ⟨e, -k, by push_cast; linarith⟩

/-- Every knot is concordant to itself. -/
theorem Concordant.refl (K : Link I M 1) : Concordant K K := ⟨_, isConcordance_cylinder K⟩

/-- Concordance of knots is symmetric. -/
theorem Concordant.symm (h : Concordant K₀ K₁) : Concordant K₁ K₀ := by
  obtain ⟨F, hF⟩ := h
  exact ⟨_, hF.symm⟩

/-- Concordance of knots is transitive. -/
theorem Concordant.trans (h : Concordant K₀ K₁) (h' : Concordant K₁ K₂) : Concordant K₀ K₂ := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  exact ⟨_, hF.trans hG⟩

/-- Concordance is an equivalence relation on the knots in a manifold. -/
theorem concordant_equivalence : Equivalence (Concordant (I := I) (M := M)) :=
  ⟨Concordant.refl, Concordant.symm, Concordant.trans⟩

/-- The reverses of concordant knots are concordant. -/
theorem Concordant.reverse (h : Concordant K₀ K₁) : Concordant K₀.reverse K₁.reverse := by
  obtain ⟨F, hF⟩ := h
  exact ⟨_, hF.reverse⟩

/-- Isotopic knots are concordant: the track of an isotopy, slowed down near its two ends, is a
concordance. -/
theorem Link.IsotopicB.concordant (h : K₀.IsotopicB K₁) : Concordant K₀ K₁ := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ⟨_, isConcordance_track (hΦ 0) hφ (ε := 1 / 3) (by norm_num)
    (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun u hu => Real.smoothTransition.one_of_one_le (by linarith))⟩

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M']

/-- The image of a concordance under a smooth injective immersion `f : M → M'` of the ambient
manifold, applied on every level, is a concordance between the images of the two knots. -/
theorem IsConcordance.map [IsManifold I' ∞ M'] [T2Space M']
    (h : IsConcordance K₀ K₁ F) {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    IsConcordance (K₀.map f hf hinj hd) (K₁.map f hf hinj hd)
      (Prod.map f (id : ℝ → ℝ) ∘ F) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hdF⟩ := h
  have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  refine ⟨hg.comp hs, fun t u => ?_, ⟨ε₀, hε₀, fun t u hu => ?_⟩, ⟨ε₁, hε₁, fun t u hu => ?_⟩,
    fun t u hu0 hu1 => hm t u hu0 hu1, fun s t u v he => ?_, fun p => ?_⟩
  · show Prod.map f id (F (t + 2 * Real.pi, u)) = Prod.map f id (F (t, u))
    rw [hp]
  · show Prod.map f id (F (t, u)) = _
    rw [h0 t u hu]
    rfl
  · show Prod.map f id (F (t, u)) = _
    rw [h1 t u hu]
    rfl
  · have e1 : f (F (s, u)).1 = f (F (t, v)).1 := congrArg (fun q : M' × ℝ => q.1) he
    have e2 : (F (s, u)).2 = (F (t, v)).2 := congrArg (fun q : M' × ℝ => q.2) he
    exact hi s t u v (Prod.ext (hinj e1) e2)
  · refine Annulus.injective_mfderiv_comp (hs.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) (hdF p) ?_
    rw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    intro v w hvw
    have e1 : mfderiv I I' f (F p).1 (v : E × ℝ).1 = mfderiv I I' f (F p).1 (w : E × ℝ).1 :=
      congrArg (fun q : E' × ℝ => q.1) hvw
    have e2 : (v : E × ℝ).2 = (w : E × ℝ).2 := congrArg (fun q : E' × ℝ => q.2) hvw
    exact Prod.ext (hd _ e1) e2

/-- Concordant knots have concordant images under a smooth injective immersion of the ambient
manifold. -/
theorem Concordant.map [IsManifold I' ∞ M'] [T2Space M']
    (h : Concordant K₀ K₁) {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    Concordant (K₀.map f hf hinj hd) (K₁.map f hf hinj hd) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨_, hF.map hf hinj hd⟩

/-- Knots that are concordant in `ℝ³` are concordant in the three-sphere `ℝ³ ∪ {∞}`. -/
theorem Concordant.toSphere {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Concordant K₀ K₁) : Concordant K₀.toSphere K₁.toSphere :=
  h.map _ _ _

end Map

end Knot
