/-
Closures of the empty sutured manifold are mapping tori.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CylinderTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HeightDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MappingTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDiffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusMonodromy
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Closures of the empty sutured manifold

The empty manifold is a sutured manifold without sutures.  Its closures are made from a cylinder
over a closed surface by gluing the top to the bottom, so they are mapping tori of this surface.

## Main results

* `InstantonKnot.exists_isPresentation_closure`: the topological mapping torus.
* `InstantonKnot.exists_isMappingTorusMap_closure`: the smooth one.
-/

open Set Topology Function Sutured
open scoped Manifold ContDiff
open MappingTorusB (IsPresentation)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- A closure of the empty manifold is a cylinder whose top is glued to its bottom. -/
theorem isFolding_inclT [IsEmpty M] (C : γ.Closure oY) :
    IsFolding (fun x => (x.1 : ℝ)) C.inclT where
  continuous := C.inclT.continuous
  surjective y := (C.cover.superset (mem_univ y)).resolve_left fun ⟨x, _⟩ => isEmptyElim x
  height x x' h := by
    by_cases h1 : (x.1 : ℝ) ≠ -1 ∧ (x'.1 : ℝ) ≠ -1
    · exact .inl (by rw [C.injOn_inclT_plus h1.1 h1.2 h])
    by_cases h2 : (x.1 : ℝ) ≠ 1 ∧ (x'.1 : ℝ) ≠ 1
    · exact .inl (by rw [C.injOn_inclT_minus h2.1 h2.2 h])
    grind
  top_eq_bottom := by simpa [eq_empty_of_isEmpty] using C.top_eq_bottom

/-- Each level of the cylinder is embedded. -/
theorem injective_inclT (C : γ.Closure oY) (t : Icc (-1 : ℝ) 1) :
    Injective fun p => C.inclT (t, p) := fun p p' h => by
  by_cases h1 : (t : ℝ) = -1
  · have h2 : (t : ℝ) ≠ 1 := by rw [h1]; norm_num
    exact (Prod.mk.inj (C.injOn_inclT_minus (x₁ := (t, p)) (x₂ := (t, p')) h2 h2 h)).2
  · exact (Prod.mk.inj (C.injOn_inclT_plus (x₁ := (t, p)) (x₂ := (t, p')) h1 h1 h)).2

/-- **A closure of the empty manifold is a mapping torus**, and the height is dual to its
surface. -/
theorem exists_isPresentation_closure [IsEmpty M] [T2Space Y] (C : γ.Closure oY) {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) :
    ∃ (φ : S ≃ₜ S) (q : S × ℝ → Y) (θ : Y → ℂ), IsPresentation φ q ∧ IsDual θ u ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, θ (q (p, t)) = Complex.exp (2 * Real.pi * t * .I) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  have : T2Space C.T := C.isOfType.t2Space
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  have he : Continuous fun x : Icc (-1 : ℝ) 1 × C.T => (x.1 : ℝ) := by fun_prop
  have hC := isFolding_inclT C
  have hu0 : range (fun p => u (p, 0)) = C.inclT '' {x | (x.1 : ℝ) = 1} := by
    ext y
    rw [← hd.eq_one_iff, C.dual_eq_one]
    simp [eq_empty_of_isEmpty]
  obtain ⟨W, hW, hi, hW0, h1⟩ : ∃ W : Icc (-1 : ℝ) 1 × C.T → Y, IsFolding (fun x => (x.1 : ℝ)) W ∧
      (∀ t, Injective fun p => W (t, p)) ∧ range (fun p => u (p, 0)) = W '' {x | (x.1 : ℝ) = 1} ∧
      ∀ δ > 0, ∃ p, ∃ t ∈ Ioo (-δ) 0, ∃ x, W x = u (p, t) ∧ 0 < (x.1 : ℝ) := by
    rcases hC.exists_or he hu.continuous hu0 with h1 | h1
    · exact ⟨C.inclT, hC, injective_inclT C, hu0, h1⟩
    · let σ : Icc (-1 : ℝ) 1 × C.T ≃ₜ Icc (-1 : ℝ) 1 × C.T :=
        ((Homeomorph.neg ℝ).subtype fun t => by simp [neg_le, and_comm]).prodCongr (.refl C.T)
      refine ⟨C.inclT ∘ σ, ?_, fun t => injective_inclT C _, ?_, fun δ hδ => ?_⟩
      · convert hC.neg.comp σ using 1
        exact funext fun x => (neg_neg _).symm
      · rw [hu0, hC.top_eq_bottom, image_comp, σ.image_eq_preimage_symm]
        exact congrArg _ (ext fun x => neg_eq_iff_eq_neg.symm)
      · obtain ⟨p, t, ht, x, hx, hx0⟩ := h1 δ hδ
        exact ⟨p, t, ht, σ.symm x, by simpa using hx, hx0⟩
  have h2 : ∃ x : Icc (-1 : ℝ) 1 × C.T, (x.1 : ℝ) = -1 ∧ x ∈ closure {x | -1 < (x.1 : ℝ)} := by
    obtain ⟨y⟩ : Nonempty C.T := inferInstance
    let b : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
    have hb : b ∈ closure (Ioi b) := by
      rw [closure_Ioi' ⟨⟨1, by norm_num⟩, show (-1 : ℝ) < 1 by norm_num⟩]
      exact self_mem_Ici
    exact ⟨(b, y), rfl, map_mem_closure (f := fun t => (t, y)) (by fun_prop) hb fun t ht => ht⟩
  obtain ⟨hneg, hpos⟩ := hW.eventually_sides he hu hW0 h1 h2
  obtain ⟨θ, hθ, hθW⟩ := hW.exists_isDual he (fun x => x.1.2) hW (.refl hu) (fun _ _ => rfl) hW0
    hneg hpos
  obtain ⟨φ, q, hq, hqW⟩ := hW.exists_isPresentation hi
  obtain ⟨e⟩ : Nonempty (C.T ≃ₜ S) := by
    have h3 : IsEmbedding fun p => W (⟨1, by norm_num⟩, p) :=
      (Continuous.isClosedEmbedding (hW.continuous.comp (by fun_prop)) (hi _)).isEmbedding
    have h4 : IsEmbedding fun p : S => u (p, 0) := hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    exact ⟨h3.toHomeomorph.trans ((Homeomorph.setCongr
      ((image_level W ⟨1, by norm_num⟩).symm.trans hW0.symm)).trans h4.toHomeomorph.symm)⟩
  refine ⟨_, _, _, hq.conj_homeomorph e, hθ, fun p t ht => ?_⟩
  have h3 := hqW (e.symm p) ⟨2 * t - 1, by linarith [ht.1], by linarith [ht.2]⟩
  rw [show (1 + (2 * t - 1)) / 2 = t by ring] at h3
  rw [h3, hθW, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- **A closure of the empty sutured manifold is a smooth mapping torus** of a diffeomorphism with a
fixed point, and its dual map has the class of the height. -/
theorem exists_isMappingTorusMap_closure [IsEmpty M] [T2Space Y] [CompactSpace Y]
    (C : γ.Closure oY) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (g : ℕ) (s : Surface.ClosedOriented S g)
      (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (p₀ : S) (q : S × ℝ → Y) (ζ : Y → ℂ), (g : ℤ) = C.genus ∧
        f p₀ = p₀ ∧ Manifold3.IsMappingTorusMap s.orientation f oY q ∧ IsCircleMap ζ ∧
        (∀ p t, ζ (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) ∧ SameClassOn univ C.dual ζ := by
  obtain ⟨S, _, _, _, _, _, _, g, s, u, hg, -, hu, hd, -⟩ :=
    exists_closureCollar (fun x => isEmptyElim x) C
  obtain ⟨φ, q, θ, hq, hθ, hθq⟩ := exists_isPresentation_closure C hu hd
  obtain ⟨p₀⟩ : Nonempty S := inferInstance
  obtain ⟨f, hf, hp, H, h0, h1, hH⟩ := exists_diffeomorph_isotopic s
    (homeomorphPreserves_of_isPresentation s.orientation oY hq) (finite_singleton p₀)
  obtain ⟨N, r, hr⟩ := Manifold3.exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp)
    s.orientation hf
  obtain ⟨e, he⟩ := hq.exists_homeomorph_of_isotopicB hr.isPresentation
    ⟨⟨⟨H, h0, h1⟩, fun t => isHomeomorph_iff_continuous_bijective.2 ⟨by fun_prop, hH t⟩⟩⟩
  obtain ⟨Φ, -, hΦ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic e isClosed_empty
    (empty_subset _)
  obtain ⟨η, hη, hηr⟩ := exists_height hr
  have hη1 (z) : ‖η z‖ = 1 := by
    obtain ⟨⟨p, t⟩, rfl⟩ := hr.surjective z
    rw [hηr]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have hθη : θ = η ∘ e := funext fun y => by
    obtain ⟨p, t, ht, rfl⟩ := hq.exists_mem_Icc y
    obtain ⟨p', hp'⟩ := he p t ht
    rw [hθq p t ht, comp_apply, hp', hηr]
  obtain ⟨s', hs'⟩ : ∃ s' : Surface.ClosedOriented S g,
      Manifold3.IsMappingTorusMap s'.orientation f oY (Φ.symm ∘ r) := by
    have : ConnectedSpace N.carrier := hr.isPresentation.connectedSpace
    rcases N.orientation.preserves_or_neg_of_diffeomorph oY Φ.symm with h | h
    · exact ⟨s, hr.comp_diffeomorph Φ.symm h⟩
    · refine ⟨⟨-s.orientation, s.isOfType⟩, Manifold3.IsMappingTorusMap.neg_iff.1 ?_⟩
      rw [Manifold.Orientation.neg_neg]
      exact hr.comp_diffeomorph Φ.symm h
  exact ⟨S, _, _, inferInstance, g, s', f, p₀, Φ.symm ∘ r, η ∘ Φ, hg, hp p₀ rfl, hs',
    ⟨hη.comp Φ.contMDiff, fun y => hη1 _⟩, fun p t => by simp [hηr],
    (hd.sameClassOn hu hθ).trans (hθη ▸ SameClassOn.of_homotopic hΦ.symm hη.continuous hη1)⟩

end FurtherProofs.InstantonKnot
