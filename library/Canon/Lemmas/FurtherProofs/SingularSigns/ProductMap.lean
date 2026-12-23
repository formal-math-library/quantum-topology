/-
The map of the product cobordism of a link with an arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CobordismCounts
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularCobordism.Products
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialCube
import Canon.Lemmas.FurtherProofs.SingularSigns.CoherentNumbers
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductCobordism
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices

/-!
# The map of a product cobordism

The product of the line with a link with an arc is a cobordism from this link to itself.  If its
data are regular, then its map is the identity of the singular instanton homology, or its negative.

## Main result

* `SingularInstanton.CobordismData.IsProduct.exists_cobordismMap_eq`: **the map**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)
open SingularCube (exists_equiv_eq_inducedHom inducedHom_comp inducedHom_smul)

set_option maxSynthPendingDepth 3

section Numbers

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

private local instance : MeasurableSpace (ConeManifold D) := borel _

private local instance : BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {R₀ : Gram} {R : Gram4} {M : Form}
  {r : N.Slice → ℍ[ℝ]} {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {a : AuxData Γ M} {c : CobordismData Z a a} {S₁ S₀ : SliceTerm N.bundle}
  {J : TangentField Γ.link} {j : AlmostComplexStructure Z J J}

/-- The numbers of isolated solutions over a product induce the identity or its negative. -/
private theorem exists_hasSolutionSigns_homologyMap
    {J' : Gram4} (hJ : j.IsOrthogonalPart c J') (hc : c.IsTransverse)
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₀ : IsSphere Γ.complement a.metric M R₀ N.bundle r)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ.complement R₀ r 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ.complement R₀ r 1)
    (hf : IsTermOf Γ.complement R₀ r a.metric M a.perturbation N.term)
    (hS₁ : IsTermOf Γ.complement R₀ r a.metric M c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ.complement R₀ r a.metric M c.secondary₀ S₀)
    (hW : QuaternionBundle.Ends.MeetStrata W)
    {i : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)} (his : i.source = univ)
    (hit : i.target = univ) (hi : N.bundle.cylinder.AgreesAlong F.toMetricBundle i)
    (hin : ∀ p, p.1 < 0 → (W.endAt (.inl 0)).map p = i p)
    (hout : ∀ p, 0 < p.1 → (W.endAt (.inr 0)).map p = i (1 + p.1, p.2)) {K : FloerSlice}
    {s : K.datum.Slice → ℍ[ℝ]}
    (e : (⟨K.datum, s⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) = ⟨N, r⟩)
    {cls : Form → K.Generator} {σ₀ : Border PairPath PairPath → ℤ}
    {σ : Form → Border PairPath PairPath → ℤ}
    (hK : K.IsComplexOf Γ.complement a.metric R₀ M s a.perturbation (unitField a.metric J.toFun)
      a.basepoint cls σ₀ σ) :
    ∃ (n : Matrix K.Generator K.Generator ℤ) (ε : Set PairPath → ℤ),
      HasSolutionSigns c j cls cls (fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b)
        (fun β b => (-lineSign) ^ (K.degree (cls β)).val * σ β b) ε n ∧
      K.differential * n = n * K.differential ∧
        ∃ e : ℤˣ, FloerSlice.homologyMap n = (e : ℤ) • .id _ := by
  cases e
  obtain ⟨Q, hQ, hQW, hQP, hQt, hQs, -⟩ := h.exists_family h₀ h₀ hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) hf hf hS₁ hS₀
  obtain ⟨o, ho, hn, e', he'⟩ := QuaternionBundle.Cobordism.exists_isCoherent_homologyMap
    modelWithCornersSelf_prod (W := W) (P := Q) ConeManifold.isLocallyDouble.hasIndexStep
    (fun U hU hU' => hW.exists_time_pos_of_isClopenOnStrata ConeManifold.isLocallyDouble hU hU') hQW
    (by norm_num) hQs
    (fun x => c.isRegularTo hc hD h h₀ h₀ hk₁ hk₀ hf hf hS₁ hS₀ hQ hQW hQP hQt x 0) his hit hi
    zero_le_one hin hout
  obtain ⟨D, hD', hσ⟩ := hK.exists_isFramedBy
  obtain ⟨e, ε, hε⟩ := c.exists_hasFieldSigns_of_isCoherent hJ hc hD h h₀ h₀ hk₁ hk₀ hf hf hS₁
    hS₀ K.isMorse K.isMorse hK.cls_eq hK.cls_eq K.hasParity_cylinder K.hasParity_cylinder
    hD'.isNormal hD'.isNormal hσ hσ hQ hQW hQP hQt
    (c.hasInnerLimits hc hD h h₀ h₀ hk₁ hk₀ hf hf hS₁ hS₀ hQ hQW hQP hQt hW) ho
  have h1 := (Matrix.mul_smul _ (e : ℤ) _).trans
    ((congrArg ((e : ℤ) • ·) hn).trans (Matrix.smul_mul (e : ℤ) _ _).symm)
  refine ⟨_, ε, hε.toHasSolutionSigns, h1, e * e',
    (FloerSlice.homologyMap_eq_smul hn h1 (e := e) (b := 0) ?_).trans ?_⟩
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    rfl
  · rw [he', smul_smul, ← Units.val_mul]

end Numbers

/-- A map of a complex which is the identity of the homology, up to signs, in an isomorphic
complex. -/
private theorem inducedHom_eq_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] {D : A →+ A}
    {D' : B →+ B} {m : A →+ A} {m' : B →+ B} (f : A ≃+ B) (hf : ∀ x, f (D x) = D' (f x))
    (hm' : IsChainHom D' D' m') {v u : ℤˣ} (hm : ∀ x, f (m x) = (v : ℤ) • m' (f x))
    (hu : inducedHom D' D' m' = (u : ℤ) • .id _) :
    inducedHom D D m = ((v * u : ℤˣ) : ℤ) • .id _ := by
  have h1 : IsChainHom D D' f.toAddMonoidHom := fun x => (hf x).symm
  have h2 : IsChainHom D D m := fun x => f.injective <| by
    rw [hf, hm, hm, map_zsmul, hm', hf]
  have h3 : IsChainHom D' D' ((v : ℤ) • m') := fun x => by
    rw [AddMonoidHom.smul_apply, map_zsmul, hm', AddMonoidHom.smul_apply]
  obtain ⟨E, hE⟩ := exists_equiv_eq_inducedHom f h1
  refine AddMonoidHom.ext fun x => E.injective ?_
  have h4 : f.toAddMonoidHom.comp m = ((v : ℤ) • m').comp f.toAddMonoidHom := AddMonoidHom.ext hm
  rw [hE, ← inducedHom_comp h2 h1, h4, inducedHom_comp h1 h3, inducedHom_smul hm', ← hE, hu,
    AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
    smul_smul, map_zsmul, Units.val_mul]

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **The solutions over a product cobordism** with regular data have signs, and so have the
framings of the critical points and of the base point.  The numbers of solutions commute with the
differential and induce the identity of the homology or its negative. -/
theorem _root_.SingularInstanton.CobordismData.IsProduct.exists_hasSolutionSigns {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {c : CobordismData Γ.linkCylinder a a} (hc : c.IsProduct)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {J : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J J) (hT : IsClosedPart Γ.linkCylinder ∅)
    (hreg : c.IsTransverse) {J' : Gram4} (hJ : j.IsOrthogonalPart c J')
    (hcr : (criticalSet Γ.complement a.metric M a.perturbation).Nonempty) :
    ∃ (K : FloerSlice) (cls : Form → K.Generator) (σ₀ ρ : Border PairPath PairPath → ℤ)
      (σ : Form → Border PairPath PairPath → ℤ) (ε : Set PairPath → ℤ)
      (m : Matrix K.Generator K.Generator ℤ),
      HasBaseSigns c j σ₀ σ₀ ρ ∧ IsOriented Γ.complement a.metric M a.perturbation
        (unitField a.metric J.toFun) a.basepoint cls σ₀ σ ∧ HasSolutionSigns c j cls cls σ σ ε m ∧
      (∃ f : FloerChain a J ≃+ (K.Generator →₀ ℤ),
        (∀ p : SingularInstanton.Generator _ _ _ _ _ _,
          f (QuotientAddGroup.mk (Finsupp.single p 1)) =
            Finsupp.single (cls p.1.1) (p.sign σ₀ σ)) ∧
        ∀ x, f (floerDifferential a J x) = K.boundary (f x)) ∧
      K.differential * m = m * K.differential ∧
        ∃ u : ℤˣ, FloerSlice.homologyMap m = (u : ℤ) • .id _ := by
  obtain ⟨-, -, hG, -, -, hM, -⟩ := a.isAdmissible
  obtain ⟨ζ, hζ, g, e⟩ := hG.exists_coneMetric
  obtain ⟨T₁, F₁, h⟩ := DoubleCover.exists_isSphere g (e.symm ▸ hG) hM
  have h' : IsSphere Γ.complement a.metric M g.frameMatrix F₁ fun x => x.1 := e ▸ h
  obtain ⟨N, hN', hN⟩ := h'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  obtain ⟨P, -, hP⟩ := h'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha.zero
  have hg := hc.isGeometry
  rw [← hc.sheet, ← hc.metric, ← hc.model] at hg
  obtain ⟨D, T, F, R, Z, i, hD, hF, his, hit, hia, hi, hin, hout⟩ := IsGeometry.exists_product
    (g := g) (by rw [e]; exact hg) hζ (fun t => rfl) (fun t => by rw [hc.sheet]; rfl)
    (fun t x _ _ => by rw [hc.metric, e]) (fun t x _ => by rw [hc.model]; exact ⟨rfl, fun _ => rfl⟩)
    hM h N
  have hZ₁ (p : ℝ × ConeSphere _) (hp : p.1 < 0) := (hin p hp).trans (hia p)
  have hZ₀ (p : ℝ × ConeSphere _) (hp : 0 < p.1) := (hout p hp).trans (hia _)
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h' h' hZ₁ hZ₀
  obtain ⟨K, s, e₀, hK⟩ := h'.exists_isComplexOf a hζ hN' (h'.isTermOf hN) J
  obtain ⟨cls, σ₀, σ, hK⟩ := hK hcr
  have : ConnectedSpace (sliceDatum N).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  obtain ⟨m, ε, hm, hd, hu⟩ := exists_hasSolutionSigns_homologyMap hJ hreg hD hF h' hk₁ hk₀
    (h'.isTermOf hN) (hc.secondary₁ ▸ h'.isTermOf hP) (hc.secondary₀ ▸ h'.isTermOf hP)
    (hD.meetStrata c.isSurface.1 hT) his hit
    ⟨hi.toIsIdentification.isPositive, hi.isCovered⟩ hin hout e₀ hK
  obtain ⟨ρ, hρ⟩ := hc.exists_hasBaseSigns ha j hJ
    ⟨hK.isOriented.isUnit_base, hK.isOriented.hasRelSign_base⟩
    ⟨hK.isOriented.isUnit_base, hK.isOriented.hasRelSign_base⟩
  exact ⟨K, cls, σ₀, ρ, _, ε, m, hρ, hK.isOriented, hm, hK.exists_equiv ha, hd, hu⟩

/-- **The map of a product cobordism** with regular data is the identity or its negative. -/
theorem _root_.SingularInstanton.CobordismData.IsProduct.exists_cobordismMap_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {c : CobordismData Γ.linkCylinder a a} (hc : c.IsProduct)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {J : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J J)
    (hT : IsClosedPart Γ.linkCylinder ∅) (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
    {J' : Gram4} (hJ : j.IsOrthogonalPart c J') (τ₁ τ₀ : baseFramings a J) :
    ∃ e : ℤˣ, cobordismMap c j hT hreg τ₁ τ₀ = (e : ℤ) • .id _ := by
  by_cases hcr : (criticalSet Γ.complement a.metric M a.perturbation).Nonempty
  swap
  · have : Subsingleton (FloerChain a J) := subsingleton_chain (by rwa [a.tame_eq ha])
    have : Subsingleton (homologyOfBoundary (floerDifferential a J)) :=
      (GaugeAnalysis.CubePages.classOf_surjective (floerDifferential a J)).subsingleton
    exact ⟨1, AddMonoidHom.ext fun x => Subsingleton.elim (α := homologyOfBoundary _) _ _⟩
  obtain ⟨K, cls, σ₀, ρ, σ, ε, m, hρ, hK, hm, ⟨f, hf, hf'⟩, hd, u, hu⟩ :=
    hc.exists_hasSolutionSigns ha j hT (hreg c (c.bundles_empty.ge rfl)) hJ hcr
  have h2 := hm.cobordismChainMap_apply hρ hK hK hf hf ha ha hT hreg τ₁ τ₀
  obtain ⟨-, ⟨⟨b₁, -, rfl⟩, -⟩, hb₁, -⟩ := id τ₁.2
  obtain ⟨-, ⟨⟨b₀, -, rfl⟩, -⟩, hb₀, -⟩ := id τ₀.2
  obtain ⟨v, hv⟩ := (hK.isUnit_base hb₁).mul (hK.isUnit_base hb₀)
  rw [← hv] at h2
  exact ⟨v * u, inducedHom_eq_smul f hf' (FloerSlice.isChainHom_ofMatrix hd) h2 hu⟩

end FurtherProofs.Orbifold
