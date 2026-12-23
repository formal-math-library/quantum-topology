/-
Readings whose maps agree through comparisons, and reduction of invariance to one morphism.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.InnerBall
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Coordinates
import Canon.Lemmas.FloerLinks.Ball.Readings

/-!
# Agreement of readings

Two readings agree when their maps correspond under comparisons of charts.  Agreement is an
equivalence, and isotopic cobordisms agree.  An equivalence of morphisms carries readings along, so
invariance under equivalence follows from the agreement of any two readings of one morphism.

## Main definitions and results

* `FloerLinks.Ball.Agree N k S T`: agreement.
* `FloerLinks.Ball.IsCoordinateFree N k`: any two readings of one morphism agree.
* `FloerLinks.Ball.IsReading.of_diffeomorph`, `FloerLinks.Ball.IsReading.of_equivalent`:
  readings of a morphism and of one that it is carried to.
* `FloerLinks.Ball.respectsEquivalence_of_isCoordinateFree`: the reduction.
-/

open FoamCat Knot Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

variable {X Y : BallLink} {f f' : BallCobordism X Y} {c d e : LinkChart X} {c' d' e' : LinkChart Y}

variable (N : ℕ) (k : Type) [CommRing k] in
/-- The maps of the two cobordisms correspond under comparisons of their charts. -/
def Agree (S : LinkCobordism c.link c'.link) (T : LinkCobordism d.link d'.link) : Prop :=
  ∀ (u : LinkKhR N k c.link →ₗ[k] LinkKhR N k d.link)
    (u' : LinkKhR N k c'.link →ₗ[k] LinkKhR N k d'.link)
    (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link)
    (h : LinkKhR N k d.link →ₗ[k] LinkKhR N k d'.link),
    IsComparison c d u → IsComparison c' d' u' → IsKhRMap N k S g → IsKhRMap N k T h →
      u'.comp g = h.comp u

variable (N : ℕ) (k : Type) [CommRing k] in
/-- Any two readings of one morphism agree: the map in coordinates depends on none of the
choices. -/
def IsCoordinateFree : Prop :=
  ∀ (X Y : BallLink) (f : BallCobordism X Y) (c d : LinkChart X) (c' d' : LinkChart Y)
    (S : LinkCobordism c.link c'.link) (T : LinkCobordism d.link d'.link),
    IsReading f c c' S → IsReading f d d' T → Agree N k S T

/-- Charts with one point left out and one map are equal. -/
theorem linkChart_ext {a b : LinkChart X} (hp : a.point = b.point) (ht : a.toFun = b.toFun) :
    a = b := by
  obtain ⟨p, ψ, hψ, L, hL⟩ := a
  obtain ⟨p', ψ', hψ', L', hL'⟩ := b
  obtain rfl : p = p' := hp
  obtain rfl : ψ = ψ' := ht
  obtain rfl := link_eq_of_isLinkInChart hψ hL hL'
  rfl

variable {N : ℕ} {k : Type} [CommRing k]

section trans

variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hM hP hind

/-- Agreement does not depend on the order. -/
theorem Agree.symm {S : LinkCobordism c.link c'.link} {T : LinkCobordism d.link d'.link}
    (h : Agree N k S T) : Agree N k T S := by
  intro u u' g g' hu hu' hg hg'
  obtain ⟨v, hv, -⟩ := exists_unique_isComparison hM hP hind c d
  obtain ⟨v', hv', -⟩ := exists_unique_isComparison hM hP hind c' d'
  have key := h v v' g' g hv hv' hg' hg
  have huv : v.comp u = LinearMap.id :=
    (exists_unique_isComparison hM hP hind d d).unique (hu.trans hM hP hv) (isComparison_refl hM d)
  have hvu : u'.comp v' = LinearMap.id :=
    (exists_unique_isComparison hM hP hind c' c').unique (hv'.trans hM hP hu')
      (isComparison_refl hM c')
  calc u'.comp g = u'.comp (g.comp (v.comp u)) := by rw [huv, LinearMap.comp_id]
    _ = u'.comp ((g.comp v).comp u) := by rw [LinearMap.comp_assoc]
    _ = (u'.comp v').comp (g'.comp u) := by rw [← key]; simp only [LinearMap.comp_assoc]
    _ = g'.comp u := by rw [hvu, LinearMap.id_comp]

/-- Agreement is transitive. -/
theorem Agree.trans {S : LinkCobordism c.link c'.link} {T : LinkCobordism d.link d'.link}
    {U : LinkCobordism e.link e'.link} (h : Agree N k S T) (h' : Agree N k T U) :
    Agree N k S U := by
  intro u u' g i hu hu' hg hi
  obtain ⟨m, hm, -⟩ := hM.existsUnique T
  obtain ⟨a, ha, -⟩ := exists_unique_isComparison hM hP hind c d
  obtain ⟨a', ha', -⟩ := exists_unique_isComparison hM hP hind c' d'
  obtain ⟨b, hb, -⟩ := exists_unique_isComparison hM hP hind d e
  obtain ⟨b', hb', -⟩ := exists_unique_isComparison hM hP hind d' e'
  obtain rfl := (exists_unique_isComparison hM hP hind c e).unique hu (ha.trans hM hP hb)
  obtain rfl := (exists_unique_isComparison hM hP hind c' e').unique hu' (ha'.trans hM hP hb')
  rw [LinearMap.comp_assoc, h a a' g m ha ha' hg hm, ← LinearMap.comp_assoc,
    h' b b' m i hb hb' hm hi, LinearMap.comp_assoc]

/-- Isotopic cobordisms between the same charts agree. -/
theorem agree_of_isotopicB {S T : LinkCobordism c.link c'.link} (h : S.IsotopicB T) :
    Agree N k S T := by
  intro u u' g g' hu hu' hg hg'
  rw [(exists_unique_isComparison hM hP hind c c).unique hu (isComparison_refl hM c),
    (exists_unique_isComparison hM hP hind c' c').unique hu' (isComparison_refl hM c'),
    LinearMap.id_comp, LinearMap.comp_id]
  exact (hM.existsUnique T).unique (hM.isotopic h hg) hg'

end trans

/-- Coordinates of a morphism, moved by a diffeomorphism of the outer ball that is the identity on
both spheres, are coordinates of the morphism that it is carried to. -/
theorem isAnnulusChart_comp {Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space}
    (hΘ : f.IsAnnulusChart Θ) {Φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hfix : ∀ x ∈ (𝓡∂ 4).boundary Y.space, Φ x = x)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, Φ (f.embedding x) = f'.embedding x)
    (hs : Φ '' f.surface.carrier = f'.surface.carrier) : f'.IsAnnulusChart (Φ ∘ Θ) := by
  obtain ⟨hsmooth, hinj, hbij, himg, hbd, hbot, ε, hε, hprod⟩ := hΘ
  have him : ∀ A ⊆ (𝓡∂ 4).boundary X.space, Φ '' (f.embedding '' A) = f'.embedding '' A :=
    fun A hA => by rw [image_image, image_congr fun x hx => he x (hA hx)]
  have hi : Function.Injective Φ := Φ.injective
  have hb : Function.Bijective Φ := Φ.bijective
  have hmem : ∀ y, Φ y ∈ f'.surface.carrier ↔ y ∈ f.surface.carrier := fun y => by
    rw [← hs, hi.mem_set_image]
  refine ⟨Φ.contMDiff.comp_contMDiffOn hsmooth, hi.comp_injOn hinj, fun q hq => ?_,
    ?_, ?_, ?_, ε, hε, fun p t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ×ˢ Icc (0 : ℝ) 1) q :=
      (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn) q hq
    rw [mfderiv_comp_mfderivWithin q ((Φ.contMDiff _).mdifferentiableAt (by simp))
      ((hsmooth q hq).mdifferentiableWithinAt (by simp)) hu]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) (Θ q)).bijective.comp (hbij q hq)
  · rw [image_comp, himg, image_compl_eq hb, AdditionalLemmas.LinkedBalls.image_interior_eq Φ hfix he]
  · have : (fun p => (Φ ∘ Θ) (p, 1)) = fun p => Θ (p, 1) :=
      funext fun p => hfix _ (hbd.2.2.1 ▸ mem_range_self p)
    rw [this]
    exact hbd
  · rw [image_comp, hbot, him _ subset_rfl]
  · rw [Function.comp_apply, Function.comp_apply, hmem, (hprod p t ht).1 h,
      ← him _ X.link_subset_boundary', hi.mem_set_image]
  · rw [Function.comp_apply, Function.comp_apply, hmem, (hprod p t ht).2 h,
      hfix _ (hbd.2.2.1 ▸ mem_range_self p)]

/-- A diffeomorphism of the outer ball that is the identity on both spheres and carries one morphism
to another carries a reading of the first to a reading of the second, by the same cobordism. -/
theorem IsReading.of_diffeomorph {S : LinkCobordism c.link c'.link} (hS : IsReading f c c' S)
    {Φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hfix : ∀ x ∈ (𝓡∂ 4).boundary Y.space, Φ x = x)
    (he : ∀ x ∈ (𝓡∂ 4).boundary X.space, Φ (f.embedding x) = f'.embedding x)
    (hs : Φ '' f.surface.carrier = f'.surface.carrier)
    (hfr : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) Φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) Φ) ''
      f.surface.frames = f'.surface.frames) : IsReading f' c c' S := by
  obtain ⟨Θ, τ, q, hτ, hq, hcp, hc, hcp', hc', hΘ, ⟨q', hq', hq'off⟩, hK, hK', hmem, hor⟩ := hS
  have hmem' : ∀ y, Φ y ∈ f'.surface.carrier ↔ y ∈ f.surface.carrier := fun y => by
    rw [← hs, Function.Injective.mem_set_image (f := ⇑Φ) Φ.injective]
  refine ⟨Φ ∘ Θ, τ, q, hτ, fun t ht h => hq t ht ((hmem' _).1 h), ?_, fun x => ?_, ?_,
    fun x => ?_, isAnnulusChart_comp hΘ hfix he hs, ⟨q', hq', fun t ht h =>
      hq'off t ht ((hmem' _).1 h)⟩, fun i s => ?_, fun i s => ?_, fun x t ht => ?_,
    fun V φ hφ v hv hv2 => ?_⟩
  · rw [Function.comp_apply, ← hcp, he _ c.isChart'.1]
  · rw [Function.comp_apply, ← hc, he _ (c.isChart'.2.2.2.2.2.1.le (mem_range_self x)).1]
  · rw [Function.comp_apply, ← hcp', hfix _ c'.isChart'.1]
  · rw [Function.comp_apply, ← hc', hfix _ (c'.isChart'.2.2.2.2.2.1.le (mem_range_self x)).1]
  · rw [Function.comp_apply, hK, he _ (X.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩))]
  · rw [Function.comp_apply, hK', hfix _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩))]
  · exact (hmem x t ht).trans (hmem' _).symm
  · set F : ℝ × ℝ → Y.space := fun w => Θ (τ (φ w).1, (φ w).2)
    have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v :=
      (mdifferentiableAt_coordinates ⟨hΘ, ⟨q', hq', hq'off⟩, hK, hK', hmem, hor⟩ hv2).comp v
        (hφ.differentiableAt hv).mdifferentiableAt
    have e : ∀ w, (⟨Φ (F v), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (Φ ∘ F) v w⟩ :
        TangentBundle (𝓡∂ 4) Y.space) =
        tangentMap (𝓡∂ 4) (𝓡∂ 4) Φ ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v w⟩ := fun w => by
      rw [mfderiv_comp v ((Φ.contMDiff _).mdifferentiableAt (by simp)) hF]
      rfl
    exact hfr ▸ ⟨_, hor V φ hφ v hv hv2, (congrArg₂ Prod.mk (e (0, 1)) (e (1, 0))).symm⟩

/-- **Readings of equivalent morphisms.**  An equivalence, of either kind, carries a reading of one
morphism to a reading of the other, by the same cobordism. -/
theorem IsReading.of_equivalent {S : LinkCobordism c.link c'.link} (hS : IsReading f c c' S)
    {rel : Bool} (h : f.Equivalent f' rel) : IsReading f' c c' S :=
  let ⟨_, hψ, _, he, hs, hfr, _⟩ := h
  hS.of_diffeomorph (hψ.2.2 1) he hs hfr

/-- **Invariance under equivalence follows from independence of the coordinates.** -/
theorem respectsEquivalence_of_isCoordinateFree (h : IsCoordinateFree N k) :
    RespectsEquivalence N k :=
  fun X Y _ f' c d c' d' S T u u' g g' he hS hT =>
    h X Y f' c d c' d' S T (hS.of_equivalent he) hT u u' g g'

end FloerLinks.Ball

end
