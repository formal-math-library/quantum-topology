/-
Two closures of one genus of a sutured manifold are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.AuxiliarySurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Detecting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueJoined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# Closures of one genus

Two closures of one genus of a balanced sutured manifold differ by a regluing after a homeomorphism
of the surface, which is isotopic to a diffeomorphism that fixes the points of the curve. The curves
have the same values on all double covers that are trivial on the surface, if they have the same
class modulo two on the sutured manifold. So the closures are joined by moves.

## Main results

* `InstantonKnot.joined_of_genus_eq`: closures of one genus are joined.
-/

open scoped Manifold ContDiff
open Set Topology Function Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}

omit [T2Space Y] [CompactSpace Y] in
/-- The interior of the sutured manifold does not meet the surface of a closure. -/
theorem dual_inclM_ne_one (C : γ.Closure oY) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) :
    C.dual (C.inclM x) ≠ 1 := fun h => by
  have hb : ∀ y ∈ (𝓡∂ 3).boundary M, x ≠ y := fun y hy e =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1 (e ▸ hy) hx
  have hbd := γ.boundary_eq.superset
  have h1 : x ∉ γ.rMinus := fun h => hb x (hbd (.inl (.inl (.inr h)))) rfl
  obtain ⟨x', hx', e⟩ | ⟨⟨t, y⟩, ht, e⟩ := (C.dual_eq_one _).1 h
  · exact hb x' (hbd (.inl (.inl (.inl hx')))) (C.injOn_inclM_plus h1
      (disjoint_left.1 γ.disjoint_rPlus_rMinus hx') e.symm)
  · obtain ⟨i, z, -, e'⟩ := C.meet_plus x h1 t (by rw [ht]; norm_num) y e.symm
    exact hb _ (γ.collar_subset i ⟨_, rfl⟩) e'

omit [T2Space Y] [CompactSpace Y] in
/-- The image of the interior of the sutured manifold is open. -/
theorem isOpen_image_interior (C : γ.Closure oY) : IsOpen (C.inclM '' (𝓡∂ 3).interior M) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_inclM C hx
  have h1 : (𝓡∂ 3).interior M ∈ 𝓝 x :=
    (ModelWithCorners.isOpen_interior (n := ∞) (by simp)).mem_nhds hx
  have h2 := Φ.toOpenPartialHomeomorph.image_mem_nhds hxΦ
    (Filter.inter_mem h1 (Φ.open_source.mem_nhds hxΦ))
  rw [hΦ hxΦ]
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨x', hx', rfl⟩
  exact ⟨x', hx'.1, hΦ hx'.2⟩

omit [T2Space Y] [CompactSpace Y] [T2Space Z] [CompactSpace Z] in
/-- A map of closures that is given by a smooth map of the sutured manifolds is smooth there, and it
keeps the orientation if this map does. -/
theorem contMDiffAt_and_preservesAt_of_comp {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} (C : γ.Closure oY)
    (D : γ'.Closure oZ) {μ : M → M'} {Ψ : Y → Z} {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x)
    (hx' : (𝓡∂ 3).IsInteriorPoint (μ x)) (hμ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ μ x)
    (ho : o.PreservesAt o' μ x) (hΨ : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM (μ x)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ (C.inclM x) ∧ oY.PreservesAt oZ Ψ (C.inclM x) := by
  have h1 : Ψ ∘ C.inclM =ᶠ[𝓝 x] D.inclM ∘ μ := by
    filter_upwards [(ModelWithCorners.isOpen_interior (n := ∞) (by simp)).mem_nhds hx] with x' hx'
    exact hΨ x' fun h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x').1
      (γ.boundary_eq.superset (.inl (.inl (.inr h)))) hx'
  have h2 := isLocalDiffeomorphAt_inclM C hx
  have h3 := isLocalDiffeomorphAt_inclM D hx'
  have h4 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ (C.inclM x) := h2.contMDiffAt_comp_iff.1
    ((h3.contMDiffAt.comp x hμ).congr_of_eventuallyEq h1)
  exact ⟨h4, .of_comp_right (preservesAt_inclM C (notMem_corners hx))
    (((preservesAt_inclM D (notMem_corners hx')).comp ho (h3.mdifferentiableAt (by simp))
      (hμ.mdifferentiableAt (by simp))).congr_of_eventuallyEq h1.symm)
    (h4.mdifferentiableAt (by simp)) (h2.contMDiffAt.mdifferentiableAt (by simp))⟩

omit [T2Space Y] [CompactSpace Y] [T2Space Z] [CompactSpace Z] in
/-- A map of closures that is the inclusion on the sutured manifold is smooth and keeps the
orientation there. -/
theorem contMDiffAt_and_preservesAt (C : γ.Closure oY) (D : γ.Closure oZ) {Ψ : Y → Z} {x : M}
    (hx : (𝓡∂ 3).IsInteriorPoint x) (hΨ : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM x) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ (C.inclM x) ∧ oY.PreservesAt oZ Ψ (C.inclM x) :=
  contMDiffAt_and_preservesAt_of_comp C D (μ := id) hx hx contMDiffAt_id (o.preservesAt_id x) hΨ

omit [T2Space Y] [CompactSpace Y] in
/-- The genus of the surface of a closure is that of a surface with a collar to which it is dual. -/
theorem exists_isOfType_of_isDual {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (C : γ.Closure oY) {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) :
    ∃ g : ℕ, Surface.IsOfType S g 0 0 ∧ (g : ℤ) = C.genus := by
  obtain ⟨g, hg⟩ := PropertyP.exists_isOfType oS
  refine ⟨g, hg, ?_⟩
  have hi : IsEmbedding fun p : S => u (p, 0) := hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : range (fun p : S => u (p, 0)) = C.surface := by
    rw [← show {y | C.dual y = 1} = C.surface from Set.ext C.dual_eq_one]
    exact Set.ext fun y => (hd.eq_one_iff y).symm
  have hχ := hg.eulerCharacteristic_eq_of_compact.2
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (hi.toHomeomorph.trans (Homeomorph.setCongr hr))] at hχ
  rw [SuturedManifold.Closure.genus, hχ]
  omega

/-- A double cover is trivial on the middle of a collar if it is trivial on the middle of the image
of this collar under a homeomorphism that is homotopic to the identity. -/
theorem toFun_circleLoop_eq_one {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {v v' : S × ℝ → X} {G : X ≃ₜ X} (hG : (G : C(X, X)).Homotopic (.id X)) (hv : IsOpenEmbedding v)
    (hv0 : ∀ p, v' (p, 0) = G (v (p, 0))) {ρ : PathTransport X ℤˣ} {j : C(S, X)}
    (hj : ∀ p, j p = v' (p, 0))
    (hρ : ∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1)
    {c : C(Circle, X)} (hc : ∀ z, c z ∈ range fun p => v (p, 0)) :
    ρ.toFun (FundamentalGroup.circleLoop c) = 1 := by
  have hi : IsEmbedding fun p : S => v (p, 0) := hv.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨F⟩ := hG.comp (ContinuousMap.Homotopic.refl c)
  have h1 : (G : C(X, X)).comp c = j.comp ⟨fun z => hi.toHomeomorph.symm ⟨c z, hc z⟩,
      hi.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk hc)⟩ :=
    ContinuousMap.ext fun z => ((hj _).trans ((hv0 _).trans (congrArg G (congrArg Subtype.val
      (hi.toHomeomorph.apply_symm_apply ⟨c z, hc z⟩))))).symm
  have h2 : ρ.toFun (FundamentalGroup.circleLoop ((G : C(X, X)).comp c)) =
      ρ.toFun (FundamentalGroup.circleLoop c) := ρ.toFun_circleLoop_eq_of_homotopic F
  rw [← h2, h1]
  exact hρ _

variable [ConnectedSpace Y] [ConnectedSpace Z]

/-- **Closures of one genus are joined.** -/
theorem joined_of_genus_eq [Nonempty M] (hγ : γ.IsBalanced) {C : γ.Closure oY} {D : γ.Closure oZ}
    (hg : C.genus = D.genus) (h0 : 0 < C.genus) {w : Set Y} {w' : Set Z}
    (hw : MeetsOddly C.fibreSurface w) (hw' : MeetsOddly D.fibreSurface w')
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w D.inclM w') :
    (Marked.ofClosure C hw isCircleMap_neg_one).Joined
      (.ofClosure D hw' isCircleMap_neg_one) := by
  have hb := hγ.2.2
  have hγT := GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb
  obtain ⟨i⟩ : Nonempty (Fin γ.numAnnuli) := by
    obtain ⟨x, -, hx⟩ := hγ.1 (Classical.arbitrary M)
    obtain ⟨y, -, hy⟩ := hb x hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact ⟨i⟩
  obtain ⟨x₀, hx₀⟩ := (𝓡∂ 3).dense_interior (M := M) |>.nonempty
  obtain ⟨K, hK, hKM, hdet⟩ := exists_isCompact_detecting hγ C D hw hw' h
  obtain ⟨K₁, hK₁, hKK₁, hK₁M⟩ := exists_compact_between (hK.insert x₀)
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp))
    (insert_subset hx₀ hKM)
  have hc : {y | C.dual y = 1} = C.surface := Set.ext C.dual_eq_one
  obtain ⟨S, _, _, _, _, _, _, oS, u, P, hu, hue, hud, huo, hP, huK⟩ := exists_adaptedCollar oY
    ⟨C.contMDiff_dual, C.norm_dual⟩ C.dual_regular (hc ▸ C.isConnected_surface hb) hw.1
    (hK₁.image C.inclM.continuous).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      exact dual_inclM_ne_one C (hK₁M hx))
  obtain ⟨g, hS, hgC⟩ := exists_isOfType_of_isDual oS C hue hud
  obtain ⟨τ, hτ⟩ := exists_homeomorph_auxiliary hγ C D (by
    have := C.genus_eq
    have := D.genus_eq
    omega)
  obtain ⟨v, φ, Ψ, h1, hφ, hvd, hΨM, -⟩ :=
    exists_oriented_isReglued_closure hb i (.refl γ) C D (τ := τ) hτ oS hue hud
  replace hΨM : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM x := hΨM
  have hPf : P.Finite := finite_of_preimage_curve
    (A := .ofClosure C hw isCircleMap_neg_one) hud hue.injective hP
  obtain ⟨f, hf, hfP, H, hH0, hH1, hH⟩ := exists_diffeomorph_isotopic ⟨oS, hS⟩ hφ hPf
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hue.continuous).isClosed
  have hKU : C.inclM '' K₁ ⊆ C.inclM '' (𝓡∂ 3).interior M \ u '' (univ ×ˢ Icc 0 1) :=
    fun y hy => ⟨image_mono hK₁M hy, fun h => disjoint_right.1 huK hy (image_subset_range _ _ h)⟩
  have hx₀K : C.inclM x₀ ∈ C.inclM '' K₁ :=
    mem_image_of_mem _ (interior_subset (hKK₁ (mem_insert _ _)))
  obtain ⟨v', Ψ', G, h2, hG, hv0, hvq, hΨ', hΨK⟩ := h1.exists_isSmoothlyReglued hu huo hf hH0 hH1 hH
    ((isOpen_image_interior C).sdiff hcl) ⟨_, hKU hx₀K⟩ disjoint_sdiff_left
    (by
      rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact (contMDiffAt_and_preservesAt C D hx hΨM).1.contMDiffWithinAt)
    (by
      rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact (contMDiffAt_and_preservesAt C D hx hΨM).2)
    (hK₁.image C.inclM.continuous).isClosed hKU
  have hθ : IsDual (D.dual ∘ G.symm) v' :=
    hvd.comp_symm h1.isOpenEmbedding_target hv0 fun p t => by
      obtain ⟨q, rfl⟩ := (hH (projIcc 0 1 zero_le_one t)).2 p
      exact ⟨_, hvq q t⟩
  have hθD := SameClassOn.comp_symm_of_homotopic D.contMDiff_dual.continuous D.norm_dual hG
  refine h2.joined (A := .ofClosure C hw isCircleMap_neg_one)
    (B := .ofClosure D hw' isCircleMap_neg_one) (e := fun _ => -1) hS (by omega) hgC.symm
    (hg.symm.trans hgC.symm) huo hf hud hθ hθD hP hfP contMDiff_const (fun _ => rfl)
    (fun _ _ => rfl) (.refl _ _) (fun _ => by norm_num)
    (j := ⟨fun p => v' (p, 0), h2.isOpenEmbedding_target.continuous.comp
      (continuous_id.prodMk continuous_const)⟩) (fun _ => rfl) fun ρ hρ => ?_
  obtain ⟨θ, h3, h4, h5, -⟩ := exists_isDual h2.isOpenEmbedding_target h2.isLocalDiffeomorph_target
    one_pos
  obtain ⟨h6, -, h7⟩ := h2.isTransverseCurve h4 h5 hud h3 hw.1 hP hfP
  refine hdet θ (Ψ' '' w) h4 (hθD.trans (IsDual.sameClassOn h2.isOpenEmbedding_target hθ h3)) h6
    (by rw [h7]; exact hw.2) ⟨interior K₁, isOpen_interior, (subset_insert _ _).trans hKK₁,
      fun x hx => ?_⟩ ρ fun c hcD => ?_
  · have hx' := interior_subset hx
    rw [← hΨM x fun h => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (γ.boundary_eq.superset (.inl (.inl (.inr h)))) (hK₁M hx'),
      ← hΨK (mem_image_of_mem _ hx'), Ψ'.injective.mem_set_image]
  · exact toFun_circleLoop_eq_one hG h1.isOpenEmbedding_target (fun p => hv0 p 0 le_rfl)
      (fun _ => rfl) hρ fun z => (hvd.eq_one_iff _).1 ((D.dual_eq_one _).2 (hcD (mem_range_self z)))

end FurtherProofs.InstantonKnot
