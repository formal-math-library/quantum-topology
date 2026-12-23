/-
Regular families over the strip on the surfaces of a trivialised family.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.CarriedRegular
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli.Basic

/-!
# Regular strip families are carried to nearby surfaces

A diffeomorphism that carries one family of almost complex structures over the strip to another, and
two subsets to two subsets, carries the holomorphic strips of the first to those of the second and
keeps their transversality: this is the statement for conjugate families, used twice.  For the
diffeomorphism of a nearby surface of a trivialised family the classes of strips keep their indices
as well, so regular families go to regular families.

## Main definitions

* `FurtherProofs.FloerNaturality.reflectedFamily K`: the conjugate of a family on one manifold.

## Main results

* `FurtherProofs.FloerNaturality.isTransverseStripFamily_of_carries`: transversality.
* `FurtherProofs.FloerNaturality.isRegularStripFamily_carried`: regularity on nearby surfaces.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Carries

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X}
  {K' : StripFamily 𝓘(ℝ, Fin d → ℂ) X'} {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The family `-K_{1-s,t}`, the conjugate of `K_{s,t}` under the identity. -/
def reflectedFamily (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) : StripFamily 𝓘(ℝ, Fin d → ℂ) X :=
  fun s t x => -K (1 - s) t x

/-- The reflected family of a smooth family of almost complex structures is one. -/
theorem isAlmostComplexFamily_reflectedFamily (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (reflectedFamily K) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t x v, reflectedFamily K s t x v =
      K (1 - s) t x (K (1 - s) t x (K (1 - s) t x v)) := fun s hs t x v =>
    (hK.1 _ (hmem s hs) t x _).symm
  refine ⟨fun s hs t x v => ?_, ?_⟩
  · have h1 := hK.1 _ (hmem s hs) t x v
    show -K (1 - s) t x (-K (1 - s) t x v) = -v
    rw [map_neg, neg_neg, h1]
  · have hρ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
        fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => ((1 - a.1.1, a.1.2), a.2) :=
      (((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    have hG := contMDiff_fst.contMDiffOn.prodMk hK.2
    have h3 := hK.2.comp (hG.comp hG fun a ha => ⟨ha.1, mem_univ _⟩) fun a ha => ⟨ha.1, mem_univ _⟩
    refine (h3.comp hρ.contMDiffOn fun a ha => ⟨⟨hmem _ ha.1.1, mem_univ _⟩, ha.2⟩).congr
      fun a ha => ?_
    exact congrArg (Bundle.TotalSpace.mk a.2.1) (hneg a.1.1 ha.1.1 a.1.2 a.2.1 a.2.2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The identity carries a family to the conjugate of the reflected family. -/
theorem intertwinesConjugateFamily_refl (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IntertwinesConjugateFamily (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) K (reflectedFamily K) :=
  fun t s _ x v => by
    have e : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) x =
        ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [e]
    show K s t x v = - -K (1 - (1 - s)) t x v
    rw [sub_sub_cancel, neg_neg]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- A diffeomorphism that carries `K` to `K'` carries the reflected family to the conjugate of
`K'`. -/
theorem intertwinesConjugateFamily_reflectedFamily
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (K s t x v) =
        K' s t (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) :
    IntertwinesConjugateFamily Φ (reflectedFamily K) K' := fun t s hs x v =>
  (map_neg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x) _).trans
    (congrArg Neg.neg (h t (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x v))

/-- **Transversality is carried** by a diffeomorphism that carries one family to the other. -/
theorem isTransverseStripFamily_of_carries (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K')
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (K s t x v) =
        K' s t (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v))
    (ha : Φ.toHomeomorph '' Tα = Tα') (hb : Φ.toHomeomorph '' Tβ = Tβ')
    (ht : IsTransverseStripFamily K Tα Tβ) : IsTransverseStripFamily K' Tα' Tβ' :=
  isTransverseStripFamily_of_intertwines (intertwinesConjugateFamily_reflectedFamily h)
    (isAlmostComplexFamily_reflectedFamily hK) hK' ha hb
    (isTransverseStripFamily_of_intertwines (intertwinesConjugateFamily_refl K) hK
      (isAlmostComplexFamily_reflectedFamily hK) (image_id Tβ) (image_id Tα) ht)

/-- **The strips of a class are the images of those of a class**, which has the preimages of the
discs. -/
theorem exists_image_continuationModuli (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K')
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (K s t x v) =
        K' s t (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v))
    (ha : Φ.toHomeomorph '' Tα = Tα') (hb : Φ.toHomeomorph '' Tβ = Tβ') {x y : X} {x' y' : X'}
    (hx : Φ x = x') (hy : Φ y = y') (φ' : WhitneyClass Tα' Tβ' x' y') :
    ∃ φ : WhitneyClass Tα Tβ x y,
      (fun u => (Φ.toHomeomorph : C(X, X')).comp u) ''
          continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ =
        continuationModuli 𝓘(ℝ, Fin d → ℂ) K' Tα' Tβ' x' y' φ' := by
  subst hx hy
  obtain ⟨ψ, hψ⟩ := (classEquiv Φ.toHomeomorph ha hb x y).surjective φ'
  obtain ⟨φ, hφ⟩ := (classEquiv (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).toHomeomorph
    (image_id Tβ) (image_id Tα) x y).surjective ψ
  have h1 := image_continuationModuli (intertwinesConjugateFamily_refl K) hK
    (isAlmostComplexFamily_reflectedFamily hK) (image_id Tβ) (image_id Tα) φ
  have h2 := image_continuationModuli (intertwinesConjugateFamily_reflectedFamily h)
    (isAlmostComplexFamily_reflectedFamily hK) hK' ha hb ψ
  refine ⟨φ, ?_⟩
  rw [hψ] at h2
  rw [hφ] at h1
  refine Eq.trans ?_ h2
  erw [← h1, image_image]
  refine image_congr fun u _ => ContinuousMap.ext fun z => ?_
  simp [diskEquiv_apply, conjDisk_apply]

end Carries

/-- **Regular strip families are carried to nearby surfaces.**  If the diffeomorphism of a nearby
surface of a trivialised family carries a family over the strip that is regular for the circles of
the diagram to a second family, then the second one is regular for the images of the circles. -/
theorem isRegularStripFamily_carried {D : PointedDiagram} {A : AnalyticData D}
    {R : ℝ → Type} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
    [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
    {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
    {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
      𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x} {a₀ : ℝ}
    {W : Set (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTrivialisedFamily h Φ A.metric g' univ a₀ W) (hWV : W ⊆ A.nearDiagonal) {a : ℝ}
    (hh : IsOrientationPreservingOn (h a) univ)
    {K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K' : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (R a) D.d)}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin D.d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin D.d → ℂ) K')
    (hKK' : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v,
      mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) (Φ a) x (K s t x v) =
        K' s t (Φ a x) (mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) (Φ a) x v))
    (hreg : IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K) :
    IsRegularStripFamily (range ∘ fun i => h a ∘ D.lower i) (range ∘ fun i => h a ∘ D.upper i)
      K' := by
  set σ := symmetricHomeomorph (d := D.d) (h a) with hσ
  have ha : a ∈ ball a₀ (dist a a₀ + 1) := mem_ball.2 (lt_add_one _)
  have hoff : ∀ z ∉ W, Φ a z = σ z := fun z hz => by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (mem_univ a) q hz).trans (symmetricMap_mk _ q).symm
  have hdisj : ∀ {c : Fin D.d → Circle → D.Surface},
      torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      Disjoint (torus (range ∘ c)) W := fun hc => disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (hc hs)
  have himg : ∀ {c : Fin D.d → Circle → D.Surface},
      torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      (Φ a).toHomeomorph '' torus (range ∘ c) = torus (range ∘ fun i => h a ∘ c i) := by
    refine fun {c} hc => subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hoff z (disjoint_left.1 (hdisj hc) hz)).symm ▸ D.mapsTo_push (h a) c hz
    · have h1 := D.mapsTo_push_symm (h a) c hz
      exact ⟨σ.symm z, h1, (hoff _ (disjoint_left.1 (hdisj hc) h1)).trans (σ.apply_symm_apply _)⟩
  have hl := himg (c := D.lower) subset_union_left
  have hu := himg (c := D.upper) subset_union_right
  refine ⟨isTransverseStripFamily_of_carries hK hK' hKK' hl hu hreg.1,
    fun x' hx' y' hy' φ' hμ => ?_⟩
  have hpt : ∀ z : D.Generator, Φ a z.1 = σ z.1 := fun z =>
    hoff z.1 (disjoint_left.1 (hdisj subset_union_left) z.2.1)
  have hgen : ∀ z' ∈ torus (range ∘ fun i => h a ∘ D.lower i) ∩
      torus (range ∘ fun i => h a ∘ D.upper i), ∃ z : D.Generator, σ z.1 = z' := fun z' hz' =>
    ⟨⟨σ.symm z', D.mapsTo_push_symm (h a) D.lower hz'.1, D.mapsTo_push_symm (h a) D.upper hz'.2⟩,
      σ.apply_symm_apply z'⟩
  obtain ⟨x, rfl⟩ := hgen x' hx'
  obtain ⟨y, rfl⟩ := hgen y' hy'
  obtain ⟨φ, hφ⟩ := exists_image_continuationModuli hK hK' hKK' hl hu (hpt x) (hpt y) φ'
  rw [← hφ]
  refine Set.Finite.image _ ?_
  rcases eq_empty_or_nonempty (continuationModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ) with h0 | ⟨u, hu0⟩
  · exact h0 ▸ finite_empty
  refine hreg.2 x.1 x.2 y.1 y.2 φ ?_
  obtain ⟨-, hw', hφ', -⟩ := hφ ▸ mem_image_of_mem _ hu0
  obtain ⟨-, hw, rfl, -⟩ := hu0
  obtain ⟨w, hwc, hwW, hhom⟩ := hF.exists_homotopicWith_comparisonMap (subset_univ _) ha
    (hdisj subset_union_left) (hdisj subset_union_right) hw
  refine (D.isMaslovIndex_pushClass_iff (h a) hh x y _ 0).1 ?_
  rw [show (Quot.mk _ ⟨u, hw⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1) = Quot.mk _ ⟨w, hwW⟩ from Quot.sound hhom]
  have hcls : D.pushClass (h a) hh x.1 y.1 (Quot.mk _ ⟨w, hwW⟩) = φ' := by
    refine Eq.trans (congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => ?_))) hφ'
    show σ (w z) = Φ a (u z)
    rw [hwc z]
    exact map_comparisonMap a (u z)
  rw [hcls]
  exact hμ

end FurtherProofs.FloerNaturality
