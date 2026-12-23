/-
The map of the product cobordism of a link with an arc, with its sign.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ProductIdentity
import Canon.Lemmas.FurtherProofs.SingularCobordism.StaticForm
import Canon.Lemmas.FurtherProofs.SingularSigns.OrientedNumbers
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductMap

/-!
# The map of a product cobordism is the identity

The product of the line with a link with an arc is a cobordism from this link to itself.  If its
data are regular and its almost complex structure is the same at all times, then its map is the
identity of the singular instanton homology: the signs of the isolated solutions belong to a
two-form, and for this two-form the solutions which are the same at all times are positive.

## Main result

* `SingularInstanton.CobordismData.IsProduct.cobordismMap_eq_id`: **the map**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)
open SingularCube (exists_equiv_eq_inducedHom inducedHom_comp)

set_option maxSynthPendingDepth 3

section Numbers

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

private local instance : MeasurableSpace (ConeManifold D) := borel _

private local instance : BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {R : Gram4} {i : OpenPartialHomeomorph (ℝ × N.Slice) (ConeManifold D)}
  {u : N.Slice → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- At almost all points the two-form of a product is that of its slice. -/
private theorem ae_toFun_eq {V : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ : PairPath}
    {B : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 4) (Fin 4) ℝ} {v : N.UnitForm}
    {w : F.TwoForm} (hD : IsStructureOf D Z G) (hVZ : ∀ t, ∀ x ∈ V t, (t, x) ∉ Z)
    (h : IsCobordism V G A₀ R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hV : ∀ s t, V s = V t)
    (hw : T.IsFormOver sphereFrame.cylinder B (fun p => p) w.toFun
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ V p.1})
    (hB : ∀ s t x, toQuaternion x.1 ∈ V s → B (s, x) = B (t, x))
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v | .inr _ => v) w)
    (his : i.source = univ) (hit : i.target = univ)
    (hi : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle i)
    (hia : ∀ p, i p = (p.1, u p.2)) (hin : ∀ p, p.1 < 0 → (W.endAt (.inl 0)).map p = i p) :
    ∀ᵐ x ∂T.volume, w.toFun x = v.toFun (i.symm x).2 := by
  obtain ⟨a, ha⟩ := hwv
  filter_upwards [h.ae_mem] with x hx
  obtain ⟨⟨t, y⟩, -, rfl⟩ := i.surjOn (hit.ge (mem_univ x))
  have hs (p : ℝ × N.Slice) : p ∈ i.source := his.ge (mem_univ p)
  rw [i.left_inv (hs _)]
  let c := -(|a| + 1) - t
  let e := i.symm.trans ((InstantonKnot.translate N.Slice c).trans i)
  have he (p) : e (i p) = i (p.1 + c, p.2) := by
    simp only [e, OpenPartialHomeomorph.coe_trans, Function.comp_apply, i.left_inv (hs p)]
    rfl
  have hes (p) : i p ∈ e.source := ⟨i.map_source (hs p), mem_univ _, hs _⟩
  have h1 : T.IsIdentification T e := hi.toIsIdentification.symm.trans
    ((N.bundle.toMetricBundle.isIdentification_translate c).toIsIdentification.trans
      hi.toIsIdentification)
  have h2 : t + c = -(|a| + 1) := add_sub_cancel t _
  have h3 : t + c < 0 := by
    rw [h2]
    linarith [abs_nonneg a]
  have h4 := hw.apply_eq (c := c) (x := i (t, y))
    (fun y _ => (ConeManifold.contMDiff_toManifold y).mdifferentiableAt (by simp))
    (fun p hp => (hB _ _ _ hp).symm) h1 (fun x hx => ?_) (hes _) hx ?_ ?_
  · refine h4.symm.trans ((congrArg w.toFun ((he (t, y)).trans (hin (t + c, y) h3).symm)).trans
      (ha (.inl 0) (t + c, y) ?_))
    show a < -1 * (t + c)
    rw [h2]
    linarith [le_abs_self a]
  · obtain ⟨p, -, rfl⟩ := i.surjOn (hit.ge (mem_univ x))
    rw [he, hia, hia]
  · rw [he, hia]
    rw [hia] at hx
    exact (hV t (t + c)).le hx
  · refine hD.mem_regular_iff.2 fun h => hVZ _ _ hx ?_
    rwa [ConeManifold.toManifold, OrbifoldSpace.proj_lift] at h

variable [ConnectedSpace N.Slice] [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R₀ : Gram}
  {M : Form} {r : N.Slice → ℍ[ℝ]} {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {a : AuxData Γ M}
  {c : CobordismData Z a a} {S₁ S₀ : SliceTerm N.bundle} {J : TangentField Γ.link}
  {j : AlmostComplexStructure Z J J}

/-- The numbers of isolated solutions over a product induce the identity. -/
private theorem exists_hasSolutionSigns_homologyMap {J' : Gram4} (hJ : j.IsOrthogonalPart c J')
    (hj : ∀ t, J' t = J' 0) (hm : c.metric = fun _ x => productGram (a.metric x))
    (hV : ∀ s t, c.complement s = c.complement t) (hc : c.IsTransverse)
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
    (hW : QuaternionBundle.Ends.MeetStrata W) (his : i.source = univ) (hit : i.target = univ)
    (hi : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle i)
    (hia : ∀ p, i p = (p.1, u p.2))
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
      K.differential * n = n * K.differential ∧ FloerSlice.homologyMap n = .id _ := by
  cases e
  obtain ⟨Q, hQ, hQW, hQP, hQt, -⟩ := h.exists_family h₀ h₀ hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) hf hf hS₁ hS₀
  obtain ⟨D', hD', hσ⟩ := hK.exists_isFramedBy
  obtain ⟨hv, -⟩ := id hσ
  obtain ⟨w, hw, hwv, hwf⟩ := hD.exists_twoForm h (fun t x hx => hx.2.1)
    hJ.toIsOrbifoldComplex hJ.isometry
    zero_le_one hk₁ hk₀ (fun t ht x hx => c.metric_of_nonpos ht.le hx)
    (fun t ht x hx => c.metric_of_one_le ht.le hx) hv hv
    (fun t ht x hx u => hJ.ends₁ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
    (fun t ht x hx u => hJ.ends₀ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
  have hwe : QuaternionBundle.Ends.IsAtEnds W
      (fun k => (LongNeck.bothSigns (fun _ : Fin 1 => D') (fun _ : Fin 1 => D') k).unitForm) w :=
    hwv.imp fun _ h => Sum.rec (fun k => h (.inl k)) fun k => h (.inr k)
  have h0 : Function.Injective (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) :=
    (Function.injective_of_subsingleton _).sumElim (Function.injective_of_subsingleton _)
      fun _ _ => by norm_num
  obtain ⟨o, ho, how⟩ := hwe.exists_isOrientedBy (r := fun _ => 0)
    (Sum.rec (fun _ => K.isRegular) fun _ => K.isRegular) (fun _ _ h _ => h0 h) hQW
    (d := fun | .inl _ => K.degree | .inr _ => K.degree)
    (Sum.rec (fun _ => hD'.degree_inl) fun _ => hD'.degree_inl)
    (o₀ := fun | .inl _ => K.signs | .inr _ => K.signs)
    (Sum.rec (fun _ => hD'.isNormal.isGivenBy K.isRegular) fun _ =>
      hD'.isNormal.isGivenBy K.isRegular)
  obtain ⟨ε, hε⟩ := c.exists_hasFieldSigns_of_isOrientedBy hJ hc hD h h₀ h₀ hk₁ hk₀ hf hf hS₁
    hS₀ hW K.isMorse K.isMorse hK.cls_eq hK.cls_eq hD'.degree_inl hD'.degree_inl hσ hσ hQ hQW hQP
    hQt hw hwv ho how
  refine ⟨_, ε, hε.toHasSolutionSigns,
    QuaternionBundle.Cobordism.homologyMap_eq_id his hit hi hin hout hQW hQ ?_
    (fun x => c.isRegularTo hc hD h h₀ h₀ hk₁ hk₀ hf hf hS₁ hS₀ hQ hQW hQP hQt x 0) ho hD' ?_ how⟩
  · have h1 (x : ConeManifold D) : (i.symm x).1 = x.1 :=
      congrArg Prod.fst ((hia _).symm.trans (i.right_inv (hit.ge (mem_univ x))))
    exact fun A A' x hA hA' hAA' => hQt hA hA' fun y hy =>
      hAA' y ((h1 y).trans (hy.trans (h1 x).symm))
  · refine ae_toFun_eq hD (fun t x hx => hx.2.1) h hV hwf (fun s t x _ => ?_) hwv his hit hi hia hin
    rw [hm, hj s, hj t]

end Numbers

/-- A map of a complex which is the identity of the homology in an isomorphic complex. -/
private theorem inducedHom_eq_id {A B : Type} [AddCommGroup A] [AddCommGroup B] {D : A →+ A}
    {D' : B →+ B} {m : A →+ A} {m' : B →+ B} (f : A ≃+ B) (hf : ∀ x, f (D x) = D' (f x))
    (hm' : IsChainHom D' D' m') (hm : ∀ x, f (m x) = m' (f x))
    (hu : inducedHom D' D' m' = .id _) : inducedHom D D m = .id _ := by
  have h1 : IsChainHom D D' f.toAddMonoidHom := fun x => (hf x).symm
  have h2 : IsChainHom D D m := fun x => f.injective <| by rw [hf, hm, hm, hm', hf]
  obtain ⟨E, hE⟩ := exists_equiv_eq_inducedHom f h1
  refine AddMonoidHom.ext fun x => E.injective ?_
  have h3 : f.toAddMonoidHom.comp m = m'.comp f.toAddMonoidHom := AddMonoidHom.ext hm
  rw [hE, ← inducedHom_comp h2 h1, h3, inducedHom_comp h1 hm', ← hE, hu]
  rfl

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **The map of a product cobordism** with regular data, whose orthogonal almost complex structure
is the same at all times, is the identity for equal framings of the base point. -/
theorem _root_.SingularInstanton.CobordismData.IsProduct.cobordismMap_eq_id {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {c : CobordismData Γ.linkCylinder a a} (hc : c.IsProduct)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {J : TangentField Γ.link}
    (j : AlmostComplexStructure Γ.linkCylinder J J) (hT : IsClosedPart Γ.linkCylinder ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) {J' : Gram4} (hJ : j.IsOrthogonalPart c J')
    (hj : ∀ t, J' t = J' 0) (τ : baseFramings a J) : cobordismMap c j hT hreg τ τ = .id _ := by
  by_cases hcr : (criticalSet Γ.complement a.metric M a.perturbation).Nonempty
  swap
  · have : Subsingleton (FloerChain a J) := subsingleton_chain (by rwa [a.tame_eq ha])
    have : Subsingleton (homologyOfBoundary (floerDifferential a J)) :=
      (GaugeAnalysis.CubePages.classOf_surjective (floerDifferential a J)).subsingleton
    exact AddMonoidHom.ext fun x => Subsingleton.elim (α := homologyOfBoundary _) _ _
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
  have hV (t : ℝ) : c.complement t = Γ.complement :=
    (congrArg (sliceComplement _ · t) hc.sheet).trans (Γ.sliceComplement_cylinder t)
  obtain ⟨m, ε, hm, hd, hu⟩ := exists_hasSolutionSigns_homologyMap hJ hj hc.metric
    (fun s t => (hV s).trans (hV t).symm) (hreg c (c.bundles_empty.ge rfl)) hD hF h' hk₁ hk₀
    (h'.isTermOf hN) (hc.secondary₁ ▸ h'.isTermOf hP) (hc.secondary₀ ▸ h'.isTermOf hP)
    (hD.meetStrata c.isSurface.1 hT) his hit hi hia hin hout e₀ hK
  obtain ⟨ρ, hρ⟩ := hc.exists_hasBaseSigns ha j hJ
    ⟨hK.isOriented.isUnit_base, hK.isOriented.hasRelSign_base⟩
    ⟨hK.isOriented.isUnit_base, hK.isOriented.hasRelSign_base⟩
  obtain ⟨f, hf, hf'⟩ := hK.exists_equiv ha
  have h2 := hm.cobordismChainMap_apply hρ hK.isOriented hK.isOriented hf hf ha ha hT hreg τ τ
  obtain ⟨-, ⟨⟨b, -, rfl⟩, -⟩, hb, -⟩ := id τ.2
  rw [Int.isUnit_mul_self (hK.isOriented.isUnit_base hb)] at h2
  exact inducedHom_eq_id f hf' (FloerSlice.isChainHom_ofMatrix hd)
    (fun x => (h2 x).trans (one_smul ℤ _)) hu

end FurtherProofs.Orbifold
