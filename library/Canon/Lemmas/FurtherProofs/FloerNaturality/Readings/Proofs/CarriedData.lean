/-
Analytic data and families over the strip carried by a biholomorphism of surfaces.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.Sutured.PathClamp
import Canon.Lemmas.FurtherProofs.FloerNaturality.DeformationEdges.Proofs.CarriedStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Reading

/-!
# Data and strips carried by a biholomorphism

A biholomorphism between the surfaces of two diagrams that matches their circles, in any order, and
their basepoints carries analytic data, paths of structures and families over the strip from the one
to the other.  Corresponding families have the same counts of strips, and the one is cut out
transversally when the other is.

## Main definitions

* `FurtherProofs.FloerNaturality.imageFamily`: the image of a family over the strip.

## Main results

* `FurtherProofs.FloerNaturality.exists_carriedData`: carried data and carried strips.
* `FurtherProofs.FloerNaturality.IsPair.exists_isPath`: the paths of a diagram, read over a marked
  surface, are paths of carried data.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis.Transport
  FurtherTheory.FloerNaturality
open FloerAnalysis hiding symMap
open HeegaardFloer.Conjugation (carries_iff_eq contDiffOn_coeff_of_isAlmostComplexFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

variable (σ K) in
/-- The image of a family over the strip under a biholomorphism of surfaces. -/
def imageFamily : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  fun s t => NearlySymmetricTransport.transport (realDiffeomorph (symMap σ)) (fun _ => K s t) 0

/-- The biholomorphism carries the family to its image. -/
theorem intertwines_imageFamily (s t : ℝ) : Intertwines (realDiffeomorph (symMap (d := d) σ))
    (fun _ => K s t) fun _ => imageFamily σ K s t :=
  fun _ => NearlySymmetricTransport.intertwines_transport _ (fun _ => K s t) 0

/-- The inverse carries the image back. -/
theorem intertwines_symm_imageFamily (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : ℝ × ℝ) :
    Intertwines (realDiffeomorph (symMap (d := d) σ)).symm (fun _ => imageFamily σ K z.1 z.2)
      fun _ x => (1 : ℝ) • K z.1 z.2 x := by
  refine Intertwines.symm fun _ x v => ?_
  show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (realDiffeomorph (symMap (d := d) σ)) x
    (((1 : ℝ) • K z.1 z.2 x) v) = _
  rw [one_smul]
  exact intertwines_imageFamily z.1 z.2 0 x v

/-- The image of a smooth family of almost complex structures is one. -/
theorem isAlmostComplexFamily_imageFamily (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (imageFamily σ K) := by
  refine ⟨fun s hs t y v => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (realDiffeomorph (symMap (d := d) σ)).surjective y
    obtain ⟨v, rfl⟩ := mfderiv_surjective (realDiffeomorph (symMap (d := d) σ)) x v
    have e := fun w => (intertwines_imageFamily (σ := σ) (K := K) s t 0 x w).symm
    exact (congrArg (imageFamily σ K s t _) (e v)).trans ((e _).trans
      ((congrArg _ (hK.1 s hs t x v)).trans (map_neg _ _)))
  · exact Scaling.contMDiffOn_of_coefficients_param
      (J := fun z : ℝ × ℝ => imageFamily σ K z.1 z.2) fun y₀ =>
      FamilyPullback.contDiffOn_coeff (D := Icc (0 : ℝ) 1 ×ˢ univ) (r := id) (c := 1)
        (J := fun z : ℝ × ℝ => imageFamily σ K z.1 z.2) (J' := fun z : ℝ × ℝ => K z.1 z.2)
        contDiff_id (mapsTo_id _) (fun z _ => intertwines_symm_imageFamily σ K z)
        (contDiffOn_coeff_of_isAlmostComplexFamily hK) y₀

section Curves

variable {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {π ρ : Equiv.Perm (Fin d)}
  (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))

include ha in
/-- The biholomorphism carries the torus onto the torus. -/
theorem image_torus :
    (realDiffeomorph (symMap (d := d) σ)).toHomeomorph '' torus a = torus a' :=
  subset_antisymm (mapsTo_symMap ha).image_subset fun x hx =>
    ⟨(symMap σ).symm x, mapsTo_symMap_symm ha hx, (symMap σ).apply_symm_apply x⟩

include ha hb in
/-- **The counts of strips are carried.** -/
theorem continuationCount_imageFamily (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (z : S)
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a' b' (σ z) (imageFamily σ K) (symMap σ x) (symMap σ y) n =
      continuationCount a b z K x y n := by
  have hK' := isAlmostComplexFamily_imageFamily (σ := σ) hK
  have hint : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v, _ := fun t s _ x v =>
    intertwines_imageFamily (σ := σ) (K := K) s t 0 x v
  have hint' : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v, _ := fun t s _ x v =>
    (intertwines_imageFamily (σ := σ) (K := K) s t).symm 0 x v
  have hm : ∀ {φ u φ'}, u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ →
      compEquiv (realDiffeomorph (symMap (d := d) σ)) u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ)
        (imageFamily σ K) (torus a') (torus b') (symMap σ x) (symMap σ y) φ' →
      φ' = classMap ha hb x y φ := by
    rintro φ u φ' ⟨-, hw, h, -⟩ ⟨-, hw', h', -⟩
    exact h'.symm.trans ((mk_comp_eq_classMap_iff ha hb φ u hw hw').2 h)
  unfold continuationCount
  refine congrArg (fun k : ℕ => (k : ZMod 2)) ((congrArg ncard ?_).trans
    (ncard_image_of_injective _ (compEquiv (realDiffeomorph (symMap (d := d) σ))).injective))
  ext u'
  constructor
  · rintro ⟨φ', hμ, hn, hu'⟩
    obtain ⟨φ, hφ⟩ := exists_image_continuationModuli hK hK' hint (image_torus ha) (image_torus hb)
      rfl rfl φ'
    obtain ⟨u, hu, rfl⟩ := hφ.ge hu'
    obtain rfl := hm hu hu'
    exact ⟨u, ⟨φ, fun μ => (isMaslovIndex_classMap_iff ha hb φ μ).symm.trans (hμ μ),
      fun m => (isClassMultiplicity_classMap_iff ha hb z φ m).symm.trans (hn m), hu⟩, rfl⟩
  · rintro ⟨_, ⟨φ, hμ, hn, hu⟩, rfl⟩
    obtain ⟨φ', hφ'⟩ := exists_image_continuationModuli hK' hK hint'
      ((image_torus ha).symm ▸ (realDiffeomorph (symMap (d := d) σ)).toEquiv.symm_image_image _)
      ((image_torus hb).symm ▸ (realDiffeomorph (symMap (d := d) σ)).toEquiv.symm_image_image _)
      ((symMap σ).symm_apply_apply x) ((symMap σ).symm_apply_apply y) φ
    obtain ⟨u', hu', rfl⟩ := hφ'.ge hu
    have e : compEquiv (realDiffeomorph (symMap (d := d) σ))
        (((realDiffeomorph (symMap (d := d) σ)).symm.toHomeomorph : C(_, _)).comp u') = u' :=
      ContinuousMap.ext fun q => (symMap σ).apply_symm_apply (u' q)
    obtain rfl := hm hu (e.symm ▸ hu')
    exact ⟨_, fun μ => (isMaslovIndex_classMap_iff ha hb φ μ).trans (hμ μ),
      fun m => (isClassMultiplicity_classMap_iff ha hb z φ m).trans (hn m), e.symm ▸ hu'⟩

end Curves

end Surfaces

/-- Families of circles that a bijection matches as sets are matched by its inverse. -/
theorem range_symm_comp_eq {ι ι' S S' : Type*} (e : S ≃ S') {c : ι → Circle → S}
    {c' : ι' → Circle → S'} (h : (range fun i => range (e ∘ c i)) = range (range ∘ c')) :
    (range fun i => range (e.symm ∘ c' i)) = range (range ∘ c) := by
  rw [show (fun i => range (e.symm ∘ c' i)) = (e.symm '' ·) ∘ (range ∘ c') from
    funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
  exact congrArg range (funext fun i => by simp [← range_comp, comp_def])

section Diagrams

variable {D Q : PointedDiagram} {k : Q.Surface ≃ₜ D.Surface}

/-- **Data and strips are carried** by a biholomorphism between the surfaces of two diagrams that
matches their circles and basepoints. -/
theorem exists_carriedData (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm)
    (hl : (range fun i => range (k ∘ Q.lower i)) = range (range ∘ D.lower))
    (hu : (range fun i => range (k ∘ Q.upper i)) = range (range ∘ D.upper))
    (hw : ∀ m, k (Q.w m) ∈ range D.w) (A : AnalyticData D) :
    ∃ A' : AnalyticData Q, (∀ J J', IntertwinesPaths k J J' → A.IsPath J' → A'.IsPath J) ∧
      ∀ {J₀ J₁ J₀' J₁' T U K}, IntertwinesPaths k J₀ J₀' → IntertwinesPaths k J₁ J₁' →
        IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric U J₀' J₁'
          T K → IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) →
        ∃ K', IsStripFamily (range ∘ Q.lower) (range ∘ Q.upper) A'.marked A'.nearDiagonal A'.metric
            univ J₀ J₁ T K' ∧
          IsTransverseStripFamily K' (torus (range ∘ Q.lower)) (torus (range ∘ Q.upper)) ∧
          ∀ {x y x' y'}, Carries k x x' → Carries k y y' → ∀ z n,
            continuationCount (range ∘ Q.lower) (range ∘ Q.upper) z K' x y n =
              continuationCount (range ∘ D.lower) (range ∘ D.upper) (k z) K x' y' n := by
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  let σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨k.symm.toEquiv, (Transport.contMDiff_omega hk.2).of_le le_top,
      (Transport.contMDiff_omega hk.1).of_le le_top⟩
  have hl' := range_symm_comp_eq k.toEquiv hl
  have hu' := range_symm_comp_eq k.toEquiv hu
  have hdd : d' = D.d := by
    have hi : Injective fun i => range (σ ∘ D.lower i) := fun i i' hii' =>
      injective_range_of_disjoint D.lower_disjoint
        ((show Injective (⇑σ) from k.symm.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl'
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq k.symm.injective D.lower_disjoint hld' hl'
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq k.symm.injective D.upper_disjoint hud' hu'
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := exists_image_data (σ := σ) ha hb A
  have hE : ∀ {J J'}, IntertwinesPaths k J J' → EqOn J (NearlySymmetricTransport.transport
      (realDiffeomorph (symMap (d := D.d) σ)) J') (Icc 0 1) := by
    rintro J J' ⟨F, hF, hFJ⟩
    obtain rfl : F = (realDiffeomorph (symMap (d := D.d) σ)).symm :=
      funext fun q => ((carries_iff_eq k q _).1 (hF q)).symm
    exact fun r hr => funext fun q => ContinuousLinearMap.ext fun v =>
      mfderiv_injective (realDiffeomorph (symMap (d := D.d) σ)).symm q ((hFJ r hr q v).trans
        ((NearlySymmetricTransport.intertwines_transport _ J').symm r q v).symm)
  refine ⟨⟨⟨σ '' A.marked, symMap σ '' A.nearDiagonal, g, hdata.elim fun _ h => h.1, hmeet⟩,
    hdis, fun i => ?_⟩, fun J J' h hJ => (hpath J' hJ).congr (hE h), ?_⟩
  · obtain ⟨m, hm⟩ := hw i
    exact ⟨D.w m, A.w_mem m, (congrArg k.symm hm).trans (k.symm_apply_apply _)⟩
  · intro J₀ J₁ J₀' J₁' T U K h₀ h₁ hK htr
    have hend : ∀ {s t J J'}, s ∈ Icc (0 : ℝ) 1 → IntertwinesPaths k J J' → K s t = J' s →
        imageFamily σ K s t = J s := fun {s t J J'} hs h e => (congrArg (fun G =>
      NearlySymmetricTransport.transport (realDiffeomorph (symMap (d := D.d) σ)) (fun _ => G) 0)
        e).trans (hE h hs).symm
    refine ⟨imageFamily σ K, ⟨isAlmostComplexFamily_imageFamily hK.1, fun s hs t =>
      ⟨⟨⟨hdata.elim fun _ h => h.1, hpath _ (hK.2 s hs t).1.1.2⟩, mem_univ _⟩,
        fun ht => hend hs h₀ ((hK.2 s hs t).2.1 ht), fun ht => hend hs h₁ ((hK.2 s hs t).2.2 ht)⟩⟩,
      isTransverseStripFamily_of_carries hK.1 (isAlmostComplexFamily_imageFamily hK.1)
        (fun t s _ x v => intertwines_imageFamily s t 0 x v) (image_torus ha) (image_torus hb) htr,
      fun {x y x' y'} hx hy z n => ?_⟩
    obtain rfl : x = symMap σ x' := ((symMap σ).apply_symm_apply x).symm.trans
      (congrArg (symMap σ) ((carries_iff_eq k x x').1 hx))
    obtain rfl : y = symMap σ y' := ((symMap σ).apply_symm_apply y).symm.trans
      (congrArg (symMap σ) ((carries_iff_eq k y y').1 hy))
    exact (congrArg (fun z => continuationCount _ _ z _ _ _ n) (k.symm_apply_apply z).symm).trans
      (continuationCount_imageFamily (σ := σ) ha hb hK.1 (k z) x' y' n)

end Diagrams

section Readings

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- A diagram that has the circles of a non-empty family has circles. -/
theorem genus_pos_of_range_eq {m : ℕ} (hm : 0 < m) {c : Fin m → Circle → D.Surface}
    (h : (range fun i => range (c i)) = range (range ∘ D.lower)) : 0 < D.genus + 1 - 1 := by
  obtain ⟨i, -⟩ := h.le ⟨⟨0, hm⟩, rfl⟩
  exact i.pos

variable {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} (h : IsPair hd a b)
  {Z : MarkedSurface B.Surface} {k : Z.Carrier ≃ₜ D.Surface}

/-- **The data of a diagram are read over a marked surface**: the paths over the marked surface that
the identification of the surfaces carries to paths of the diagram are paths of carried data. -/
theorem IsPair.exists_isPath (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm)
    (hb : k (Z.map B.basepoint) = D.basepoint)
    (hl : (range fun i => range (k ∘ Z.map ∘ a i)) = range (range ∘ D.lower))
    (hu : (range fun i => range (k ∘ Z.map ∘ b i)) = range (range ∘ D.upper)) :
    ∃ A : AnalyticData h.diagram, ∀ J J', IntertwinesPaths k J J' →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J' →
        (markedData Z A).IsPath J := by
  have hg := genus_pos_of_range_eq hd hl
  obtain ⟨A', hA', -⟩ := exists_carriedData (D := AnalyticBridge.pointed D hg)
    (Q := markedDiagram h.diagram Z) (k := k) hk hl hu (fun _ => ⟨0, hb.symm⟩)
    (AnalyticBridge.data D hg)
  obtain ⟨A, hA⟩ := exists_markedData_isPath_iff (D := h.diagram) Z A'
  exact ⟨A, fun J J' hJ hJ' => (hA J).2 (hA' J J' hJ hJ')⟩

end Readings

end FurtherProofs.FloerNaturality
