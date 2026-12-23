/-
Regularity in hat pieces on nearby surfaces and small perturbations for the hat complex.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.CarriedDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Pieces
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.RegularWays
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.RecordFamily

/-!
# Small perturbations for the hat complex from smooth families

The discs in hat pieces of a path correspond to those of its image on a nearby surface, with the
same indices and multiplicities, and so regularity in hat pieces is carried along.  When the complex
structures of a smooth family, and nearly symmetric paths over them, lead from one record of a
diagram to another, and the discs of index at most one in hat pieces are regular on the way, then
the ends are small perturbations of each other for the hat complex.

## Main results

* `FurtherProofs.ContactClass.HasRegularHatSolutions.carried`: nearby surfaces.
* `FurtherProofs.ContactClass.HasRegularHatSolutions.hasRegularHatDiscs`: the moduli spaces.
* `FurtherProofs.ContactClass.isHatPerturbation_record`: the small perturbations.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherProofs.ContactClass

section Carried

variable {D : PointedDiagram} {S : Set D.Generator} {z : D.Surface} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A class whose image is a hat piece is one. -/
theorem isHatPiece_of_pushClass {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    {hh : IsOrientationPreservingOn h univ} {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    (hφ : IsHatPiece (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
      (h z) (Subtype.val '' (D.pushGenerator h hh '' S)) (D.pushClass h hh x.1 y.1 φ)) :
    IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) φ := by
  obtain ⟨_, ⟨_, ⟨x', hx', rfl⟩, rfl⟩, _, ⟨_, ⟨y', hy', rfl⟩, rfl⟩, ψ, hμ, hz, hle⟩ := hφ
  obtain ⟨ψ, rfl⟩ := (D.pushClass h hh x'.1 y'.1).surjective ψ
  refine ⟨x'.1, ⟨x', hx', rfl⟩, y'.1, ⟨y', hy', rfl⟩, ψ,
    hμ.imp (D.isMaslovIndex_pushClass_iff h hh x' y' ψ 0).1
      (D.isMaslovIndex_pushClass_iff h hh x' y' ψ 1).1,
    (D.isClassMultiplicity_pushClass_iff h hh x'.1 y'.1 ψ z 0).1 hz, fun q hq m n hm hn =>
    hle (h q) (fun hq' => hq ?_) m n ((D.isClassMultiplicity_pushClass_iff h hh _ _ φ q m).2 hm)
      ((D.isClassMultiplicity_pushClass_iff h hh _ _ ψ q n).2 hn)⟩
  obtain ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := mem_iUnion.1 hq'
  · exact mem_iUnion.2 ⟨i, Or.inl ⟨t, h.injective ht⟩⟩
  · exact mem_iUnion.2 ⟨i, Or.inr ⟨t, h.injective ht⟩⟩

variable {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {r : ℝ}

/-- **Regularity in hat pieces is carried to nearby surfaces.** -/
theorem HasRegularHatSolutions.carried
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) (hh : IsOrientationPreservingOn (h a) univ) :
    HasRegularHatSolutions (range ∘ (D.pushforward (h a) hh).lower)
      (range ∘ (D.pushforward (h a) hh).upper) (h a z)
      (Subtype.val '' (D.pushGenerator (h a) hh '' S)) p (pullbackPath (Φ a).symm J) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ φ' μ hμ1 hμ hφ' u' hu' ⟨c, c', hne⟩
  obtain ⟨φ, rfl, u, hu, huΦ, hreg'⟩ :=
    exists_mem_moduliSpace_of_carried (p := p) hF hWV hr ha hh hu'
  exact hreg' (hreg x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ hμ1
    ((D.isMaslovIndex_pushClass_iff (h a) hh x y φ μ).1 hμ) (isHatPiece_of_pushClass hφ') u hu
    ⟨c, c', fun e => hne (by rw [← huΦ, e, huΦ])⟩)

/-- **Transversality.**  When the discs of index at most one in hat pieces are regular for a path of
the data, their moduli spaces are cut out transversally. -/
theorem HasRegularHatSolutions.hasRegularHatDiscs
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) :
    HasRegularHatDiscs (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ1 hμ hφ
  exact isTransverseClass_of_isRegularDisc hp hp' hJ
    (hreg x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ hμ1 hμ hφ)

end Carried

variable {N : BasedThreeManifold} (D : AnalyticDiagram N.orientation) (hd : 0 < D.genus + 1 - 1)
  {s : Manifold.VectorFieldClass (𝓡 3) N.carrier}

/-- **A smooth family of records is a small perturbation for the hat complex**, in both directions,
when the discs of index at most one in hat pieces are cut out transversally for all its paths. -/
theorem isHatPerturbation_record {c : ℝ → MarkedSurface D.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map)
    (hs : ∀ t, (c t).IsSphereFree (crossingTuples D))
    {K : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (c t).Carrier (D.genus + 1 - 1))}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (recordData D hd (c t)).IsPath (K t) ∧
      HasRegularHatDiscs (range ∘ (recordDiagram D hd (c t)).lower)
        (range ∘ (recordDiagram D hd (c t)).upper) ((c t).map D.basepoint)
        (Subtype.val '' (markedGenerator (AnalyticBridge.pointed D hd) (c t) ''
          D.spinGenerators s)) (K t))
    (hsm : DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ)
      (Y := fun q => SymmetricProductSpace (c q.1).Carrier (D.genus + 1 - 1))
      (fun q => SymmetricProductSpace.map (c q.1).map) (fun q => K q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ) :
    IsHatPerturbation s (record D hd (c 0) (hs 0)) (K 0) (record D hd (c 1) (hs 1)) (K 1) ∧
      IsHatPerturbation s (record D hd (c 1) (hs 1)) (K 1) (record D hd (c 0) (hs 0)) (K 0) := by
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → MapsTo φ (Icc 0 1) (Icc 0 1) →
      IsHatPerturbation s (record D hd (c (φ 0)) (hs (φ 0))) (K (φ 0))
        (record D hd (c (φ 1)) (hs (φ 1))) (K (φ 1)) := fun φ hφ hφI => by
    refine ⟨fun t => record D hd (c (φ t)) (hs (φ t)), fun t => K (φ t),
      fun t => ((c (φ 0)).between (c (φ t))).toHomeomorph,
      fun t => SymmetricProductSpace.map ((c (φ 0)).between (c (φ t))), rfl, rfl,
      fun t ht => ⟨agreeUpToStructure_record D hd (hs (φ 0)) (hs (φ t)), (hK _ (hφI ht)).1, ?_⟩,
      ((isSurfaceFamily_between hc (c (φ 0))).dependsSmoothly.mono (subset_univ _)
        Subset.rfl).comp_param hφ hφI, ?_⟩
    · have hr := (hK _ (hφI ht)).2
      rw [← spinGenerators_record D hd (hs (φ t))] at hr
      exact hr
    · have h := (hsm.comp_param (φ := Prod.map φ id) (T' := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (hφ.prodMap contDiff_id) (hφI.prodMap (mapsTo_id _))).comp
        (m := SymmetricProductSpace.map (c (φ 0)).map.symm)
        (mapsTo_map_symm_repeatedTuples (c (φ 0)) _)
        (fun z hz => isLocalDiffeomorphAt_map (c (φ 0)).map.symm hz)
        fun q _ z hz => (isLocalDiffeomorphAt_map (c (φ q.1)).map hz).mdifferentiableAt (by simp)
      exact h.congr (fun q _ z _ => .of_forall fun x => (SymmetricProductSpace.map_map
        (c (φ q.1)).map (c (φ 0)).map.symm x).symm) fun _ _ _ _ _ => rfl
  refine ⟨key id contDiff_id (mapsTo_id _), ?_⟩
  have h := key (fun t => 1 - t) (contDiff_const.sub contDiff_id)
    fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  rwa [sub_zero, sub_self] at h

end FurtherProofs.ContactClass
