/-
The surface of a bordered diagram as the middle level of a closed three-manifold.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Sutured.Nice.DualSystem
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Value
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport

/-!
# The surface of a bordered diagram as a middle level

The circles of a bordered diagram are completed to two maximal cut systems of its surface, and two
cut systems are realised by a closed three-manifold with a flow.  So the surface is the level
`3 / 2` of a self-indexing function with a gradient-like flow, in which the `β`-circles are what
runs into the zeros of index two and the `α`-circles what comes from some of those of index one.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedSides.Proofs.ClosedNode`, over fewer files.

## Main definitions

* `FloerTheory.BorderedSides.IsNodeLevel`: such a level.

## Main results

* `FloerTheory.BorderedSides.exists_isNodeLevel`: it exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Canon BorderedFloer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The map `ι` embeds the surface of `H` positively as the level `3 / 2` of the self-indexing
function `f`, whose gradient-like flow brings the `α`-circles from the zeros of index one in `A`
and takes the `β`-circles to all zeros of index two. -/
structure IsNodeLevel (H : AnalyticBorderedDiagram Z) {M : Canon.ClosedOrientedManifold 3}
    (G : HeegaardFlow M) (f : M.carrier → ℝ) (A : Finset M.carrier)
    (ι : H.Surface → M.carrier) : Prop where
  /-- The function is self-indexing. -/
  isSelfIndexing : IsSelfIndexing 3 f
  /-- The flow is gradient-like. -/
  isGradientLike : IsGradientLike f G.field
  /-- The zeros are critical, with their indices as values. -/
  zeros_spec : ∀ i, ∀ p ∈ G.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i
  /-- All critical points are zeros. -/
  critical : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ G.zeros i
  /-- The marked zeros have index one. -/
  subset_zeros : A ⊆ G.zeros 1
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι
  /-- The map is an embedding. -/
  isEmbedding : Topology.IsEmbedding ι
  /-- The surface is the level. -/
  range_eq : range ι = f ⁻¹' {3 / 2}
  /-- The field is the positive normal. -/
  positive : ∀ x, Canon.IsPositiveFrame (M.orientation.orient (ι x))
    (![G.field (ι x), differential 𝓘(ℝ, ℂ) (𝓡 3) ι x (1 : ℂ),
      differential 𝓘(ℝ, ℂ) (𝓡 3) ι x Complex.I] ∘ Fin.cast finrank_euclideanSpace_fin)
  /-- The `α`-circles come from the marked zeros. -/
  image_alpha : (ι '' ⋃ i, range (H.alpha i)) =
    {q | f q = 3 / 2 ∧ ∃ p ∈ A, Tendsto (fun t => G.flow t q) atBot (𝓝 p)}
  /-- The `β`-circles run into the zeros of index two. -/
  image_beta : (ι '' ⋃ j, range (H.beta j)) =
    {q | f q = 3 / 2 ∧ ∃ p ∈ G.zeros 2, Tendsto (fun t => G.flow t q) atTop (𝓝 p)}

/-- A subset of a set with dense preconnected complement has preconnected complement. -/
private theorem isPreconnected_compl_of_subset {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) (hd : Dense Bᶜ) (h : IsPreconnected Bᶜ) : IsPreconnected Aᶜ :=
  h.subset_closure (compl_subset_compl.2 hAB) (hd.closure_eq ▸ subset_univ _)

/-- A closed surface of genus `g` with circles that do not separate has a cut system of `g`
circles through them. -/
private theorem exists_cutVertex_castAdd {S : Canon.ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {a b : ℕ}
    (hχ : HasEulerChar S.carrier (2 - 2 * ((a + b : ℕ) : ℤ)))
    (hsys : ∃ x : Fin (a + b) → SimpleClosedCurve (𝓡 2) S.carrier, IsCutSystem x)
    {y : Fin a → SimpleClosedCurve (𝓡 2) S.carrier} (hy : IsCutSystem y) :
    ∃ v : CutVertex (a + b) S.carrier, ∀ i, (v.curve (i.castAdd b)).range = (y i).range := by
  obtain ⟨x, hx⟩ := hsys
  have hx' : IsCutSystem fun i : Fin a => x (i.castAdd b) := by
    refine ⟨fun i j hij => hx.1 ((Fin.castAdd_injective a b).ne hij),
      hx.2.nonempty.mono (compl_subset_compl.2 (iUnion_subset fun i =>
        subset_iUnion (fun j => (x j).range) _)), ?_⟩
    have h := hx.isPreconnected_compl (range fun i : Fin a => i.castAdd b)
    rwa [biUnion_range] at h
  obtain ⟨T, hT, hTy⟩ := exists_isTwistGenerated_image_eq S.orientation hy hx'
  obtain ⟨z, hz⟩ := FloerAnalysis.MinusParity.exists_range_eq_image hT x
  refine ⟨⟨z, FloerAnalysis.MinusParity.isCutSystem_image hT hx hz,
    (FloerAnalysis.MinusParity.isCutSystem_image hT hx hz).not_isPreconnected_compl_sdiff hχ⟩,
    fun i => ?_⟩
  exact (hz _).trans (hTy i)

/-- The surface of a diagram as a closed oriented surface with the systems of the circles. -/
private theorem exists_systems (H : AnalyticBorderedDiagram Z) :
    ∃ (S : Canon.ClosedOrientedManifold 2) (d : H.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S.carrier)
      (_ : ConnectedSpace S.carrier) (a b : CutVertex H.genus S.carrier)
      (I : Finset (Fin H.genus)),
      (∀ x, Canon.IsPositiveFrame (S.orientation.orient (d x))
        (![differential 𝓘(ℝ, ℂ) (𝓡 2) d x (1 : ℂ), differential 𝓘(ℝ, ℂ) (𝓡 2) d x Complex.I] ∘
          Fin.cast finrank_euclideanSpace_fin)) ∧
      (⋃ i ∈ I, (a.curve i).range) = d '' (⋃ i, range (H.alpha i)) ∧
      (⋃ j, (b.curve j).range) = d '' ⋃ j, range (H.beta j) := by
  let C : FloerAnalysis.MinusParity.Target := { Surface := H.Surface }
  obtain ⟨F, _, _, _, o, e, he⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  let S : Canon.ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  have hconn : ConnectedSpace S.carrier :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨h₀⟩ := H.genus_spec
  obtain ⟨h₁⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard H.genus
  obtain ⟨h₂⟩ := (Surface.isOfType_of_homeomorph_standard
    ((e.toHomeomorph.trans h₀).trans h₁ : S.carrier ≃ₜ Surface.standard H.genus)
    ).nonempty_homeomorph_standardCollar
  have hχ : HasEulerChar S.carrier (2 - 2 * (H.genus : ℤ)) :=
    (StandardSurface.hasEulerChar_surface H.genus).of_homeomorph h₂
  have himage : ∀ A : Set H.Surface, (⇑e.symm '' A)ᶜ = ⇑e.symm '' Aᶜ := fun A =>
    (Set.image_compl_eq (show Bijective ⇑e.symm from e.symm.bijective)).symm
  have hrange : ∀ {c : Circle → H.Surface}
      (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      (FloerAnalysis.MinusParity.circleCurve (C := C) e hc).range = ⇑e.symm '' range c := by
    intro c hc
    rw [← FloerAnalysis.MinusParity.image_range_circleCurve (C := C) e hc, ← image_comp]
    simp
  have hsys : ∀ {n : ℕ} (c : Fin n → Circle → H.Surface)
      (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {B : Set H.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) → (⋃ i, range (c i)) ⊆ B →
      B ⊆ H.alphaSet ∪ H.betaSet → IsConnected Bᶜ →
      IsCutSystem fun i => FloerAnalysis.MinusParity.circleCurve (C := C) e (hc i) := by
    intro n c hc B hd hsub hBsub hB
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [hrange]
      exact disjoint_image_of_injective e.symm.injective (hd hij)
    · simp only [hrange, ← image_iUnion, himage]
      exact (show IsConnected (⋃ i, range (c i))ᶜ from
        ⟨hB.nonempty.mono (compl_subset_compl.2 hsub),
          isPreconnected_compl_of_subset hsub ((interior_eq_empty_iff_dense_compl.1
            (Strips.interior_curves_eq_empty H)).mono (compl_subset_compl.2 hBsub))
            hB.isPreconnected⟩).image _ e.symm.continuous.continuousOn
  let a₀ : Fin H.alphaCount → SimpleClosedCurve (𝓡 2) S.carrier := fun i =>
    FloerAnalysis.MinusParity.circleCurve (C := C) e (H.circle_spec.2.1 i).1
  let b₀ : Fin H.genus → SimpleClosedCurve (𝓡 2) S.carrier := fun j =>
    FloerAnalysis.MinusParity.circleCurve (C := C) e (H.circle_spec.1 j).1
  have ha₀ : IsCutSystem a₀ :=
    hsys H.alpha _ (B := H.alphaSet) H.circle_spec.2.2.2
      (subset_union_of_subset_left subset_union_right _) subset_union_left H.connected.1
  have hb₀ : IsCutSystem b₀ :=
    hsys H.beta _ (B := {H.puncture} ∪ H.betaSet) H.circle_spec.2.2.1 subset_union_right
      (union_subset (singleton_subset_iff.2 (.inl (.inl (.inl rfl)))) subset_union_right)
      H.connected.2
  have hg : H.alphaCount + k = H.genus := add_comm _ _
  obtain ⟨v, hv⟩ := exists_cutVertex_castAdd (S := S) (a := H.alphaCount) (b := k)
    (by rw [hg]; exact hχ) (by rw [hg]; exact ⟨b₀, hb₀⟩) ha₀
  let σ : Fin H.genus ≃ Fin (H.alphaCount + k) := finCongr hg.symm
  have ha : IsCutSystem fun i => v.curve (σ i) :=
    ⟨fun i j hij => v.isCutSystem.1 (σ.injective.ne hij),
      (σ.surjective.iUnion_comp fun i => (v.curve i).range).symm ▸ v.isCutSystem.2⟩
  classical
  refine ⟨S, e.symm, hconn, ⟨_, ha, ha.not_isPreconnected_compl_sdiff hχ⟩,
    ⟨b₀, hb₀, hb₀.not_isPreconnected_compl_sdiff hχ⟩,
    Finset.univ.image fun i : Fin H.alphaCount => σ.symm (i.castAdd k), fun x => ?_, ?_, ?_⟩
  · set q := e.symm x
    set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e q
    set B := differential 𝓘(ℝ, ℂ) (𝓡 2) e.symm x
    have hAB : ∀ w, A (B w) = w := fun w => by
      have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑e ∘ ⇑e.symm) x = A.comp B :=
        mfderiv_comp x (e.mdifferentiable (by simp) q) (e.symm.mdifferentiable (by simp) x)
      rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, mfderiv_id] at h
      exact (DFunLike.congr_fun h w).symm
    set r := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    have harea : FloerAnalysis.MinusParity.area o q (B 1) (B Complex.I) =
        (o.orient q).someVector (![B 1, B Complex.I] ∘ r) := rfl
    rw [← Module.Ray.someVector_ray (S.orientation.orient (e.symm x)),
      isPositiveFrame_rayOfNeZero]
    show 0 < (o.orient q).someVector (![B 1, B Complex.I] ∘ r)
    rw [← harea]
    rcases lt_trichotomy (FloerAnalysis.MinusParity.area o q (B 1) (B Complex.I)) 0 with h | h | h
    · have hswap : FloerAnalysis.MinusParity.area o q (B Complex.I) (B 1) =
          -FloerAnalysis.MinusParity.area o q (B 1) (B Complex.I) := by
        simp only [FloerAnalysis.MinusParity.area]
        have := ((o.orient q).someVector.domDomCongr (finCongr finrank_euclideanSpace_fin)).map_swap
          ![B 1, B Complex.I] (show (0 : Fin 2) ≠ 1 by simp)
        rwa [show ![B 1, B Complex.I] ∘ Equiv.swap (0 : Fin 2) 1 = ![B Complex.I, B 1] from
          funext fun i => by fin_cases i <;> rfl] at this
      have h' := he q (B Complex.I) (B 1) (by rw [hswap]; linarith)
      rw [hAB, hAB] at h'
      simp at h'
      linarith
    · exfalso
      have hAsurj : LinearIndependent ℝ ![B 1, B Complex.I] := by
        refine LinearIndependent.pair_iff.2 fun s t hst => ?_
        have h0 := congrArg A hst
        rw [map_add, map_smul, map_smul, hAB, hAB, map_zero] at h0
        simpa [Complex.ext_iff] using h0
      refine (o.orient q).someVector_ne_zero ?_
      let bb := (basisOfLinearIndependentOfCardEqFinrank hAsurj (by simp)).reindex r.symm
      refine ((o.orient q).someVector.map_basis_eq_zero_iff bb).1 ?_
      rw [harea] at h
      convert h using 2
      ext i : 1
      simp [bb]
    · exact h
  · simp only [Finset.set_biUnion_finset_image, Finset.mem_univ, iUnion_true,
      Equiv.apply_symm_apply, hv, a₀, hrange, image_iUnion]
  · simp only [b₀, hrange, image_iUnion]

/-- A linear map which preserves orientations carries positive pairs to positive pairs. -/
private theorem isPositiveFrame_map {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (hA : PreservesOrientation A.toLinearMap o o') {u v : EuclideanSpace ℝ (Fin 2)}
    (h : Canon.IsPositiveFrame o (![u, v] ∘ Fin.cast finrank_euclideanSpace_fin)) :
    Canon.IsPositiveFrame o' (![A u, A v] ∘ Fin.cast finrank_euclideanSpace_fin) := by
  obtain ⟨hd, hiff⟩ := hA
  convert (hiff _).1 h using 1
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, Fin.cast finrank_euclideanSpace_fin.symm j = i :=
    ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
  fin_cases j <;> rfl

/-- A vector before a positive pair makes a positive triple when the map with the vector first
preserves orientations. -/
private theorem isPositiveFrame_normalFirst
    {T : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {o' : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    (hT : PreservesOrientation T.toLinearMap (prodOrientation realOrientation o) o')
    {u v : EuclideanSpace ℝ (Fin 2)}
    (h : Canon.IsPositiveFrame o (![u, v] ∘ Fin.cast finrank_euclideanSpace_fin)) :
    Canon.IsPositiveFrame o'
      (![T (1, 0), T (0, u), T (0, v)] ∘ Fin.cast finrank_euclideanSpace_fin) := by
  obtain ⟨hd, hiff⟩ := hT
  have h1 : Canon.IsPositiveFrame realOrientation (fun _ => (1 : ℝ)) := by
    have hb : ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm) :
        Fin (finrank ℝ ℝ) → ℝ) = fun _ => (1 : ℝ) := funext fun i => by simp
    exact hb ▸ isPositiveFrame_orientation_self _
  convert (hiff _).1 ((isPositiveFrame_prodOrientation_iff realOrientation o _ _).2
    (.inl ⟨h1, h⟩)) using 1
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast finrank_euclideanSpace_fin.symm j = i :=
    ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
  have hl : ((prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
      (Fin.cast hd (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3)))) =
        Sum.inl (Fin.cast (finrank_self ℝ).symm 0) :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]))
  have hr : ∀ l : Fin 2, (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm
      (Fin.cast hd (Fin.cast finrank_euclideanSpace_fin.symm l.succ)) =
        Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm l) := fun l =>
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [prodFrameEquiv]; omega))
  show _ = T (Sum.elim _ _ ((prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 2))).symm _))
  match j with
  | 0 => rw [hl]; rfl
  | 1 => rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hr 0]; rfl
  | 2 => rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, hr 1]; rfl

/-- **The surface of a diagram is a middle level.** -/
theorem exists_isNodeLevel (H : AnalyticBorderedDiagram Z) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (G : HeegaardFlow M) (f : M.carrier → ℝ)
      (A : Finset M.carrier) (ι : H.Surface → M.carrier), IsNodeLevel H G f A ι := by
  classical
  obtain ⟨S, d, _, a, b, I, hd, hI, hb⟩ := exists_systems H
  obtain ⟨M, N, φ, hφ, hgenus, ⟨eL, heL⟩, eH, heH⟩ := CutVertex.exists_splittingNode a b
  obtain ⟨f, hf, hg, hval, hcrit⟩ := N.middle.exists_isSelfIndexing
  obtain ⟨τ, hτ, hlevel⟩ := N.middle.exists_levelTime hf hg hval
  let ψ : H.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ N.middle.surface.carrier := d.trans φ
  set ι : H.Surface → M.carrier := fun x => N.middle.collar (ψ x, τ (ψ x))
  have hemb := N.middle.isSmoothEmbedding_graph hτ
  have hrange : range ι = f ⁻¹' {3 / 2} :=
    (ψ.surjective.range_comp fun p => N.middle.collar (p, τ p)).trans hlevel.symm
  have hcollar : ∀ x t, N.flow.flow t (ι x) = N.middle.collar (ψ x, t + τ (ψ x)) := fun x t =>
    N.middle.flow_collar _ _ _
  have hlow : ∀ x p, Tendsto (fun t => N.flow.flow t (ι x)) atBot (𝓝 p) ↔
      ψ x ∈ N.middle.comingFrom p := fun x p => by
    simp only [hcollar]
    exact ⟨fun h => (h.comp (tendsto_atBot_add_const_right atBot (-τ (ψ x)) tendsto_id)).congr
        fun t => by simp,
      fun h => h.comp (tendsto_atBot_add_const_right atBot (τ (ψ x)) tendsto_id)⟩
  have hhigh : ∀ x p, Tendsto (fun t => N.flow.flow t (ι x)) atTop (𝓝 p) ↔
      ψ x ∈ N.middle.reverse.comingFrom p := fun x p => by
    simp only [hcollar, HeegaardFlow.MiddleSurface.comingFrom]
    refine ⟨fun h => ((h.comp (tendsto_atTop_add_const_right atTop (-τ (ψ x)) tendsto_id)).comp
        tendsto_neg_atBot_atTop).congr fun t => ?_,
      fun h => ((h.comp tendsto_neg_atTop_atBot).comp
        (tendsto_atTop_add_const_right atTop (τ (ψ x)) tendsto_id)).congr fun t => ?_⟩
    · rw [N.middle.reverse_collar]
      simp
    · simp [N.middle.reverse_collar]
  refine ⟨M, N.flow, f, I.image fun i => (eL i).1, ι, hf, hg, hval, hcrit, ?_,
    hemb.contMDiff.comp ψ.contMDiff, hemb.isEmbedding.comp ψ.toHomeomorph.isEmbedding, hrange,
    fun x => ?_, ?_, ?_⟩
  · exact Finset.image_subset_iff.2 fun i _ => (eL i).2
  · have hψ : IsPositiveFrame (N.middle.surface.orientation.orient (ψ x))
        (![differential 𝓘(ℝ, ℂ) (𝓡 2) ψ x (1 : ℂ), differential 𝓘(ℝ, ℂ) (𝓡 2) ψ x Complex.I] ∘
          Fin.cast finrank_euclideanSpace_fin) := by
      rw [show differential 𝓘(ℝ, ℂ) (𝓡 2) ψ x =
          (differential (𝓡 2) (𝓡 2) φ (d x)).comp (differential 𝓘(ℝ, ℂ) (𝓡 2) d x) from
        mfderiv_comp x (φ.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _)]
      exact isPositiveFrame_map (hφ (d x)) (hd x)
    have h := isPositiveFrame_normalFirst
      (N.middle.preservesOrientation_normalFirstMap_graph hτ (ψ x)) hψ
    simp only [normalFirstMap, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, map_zero, add_zero,
      zero_add] at h
    rw [show differential 𝓘(ℝ, ℂ) (𝓡 3) ι x =
        (differential (𝓡 2) (𝓡 3) (fun p => N.middle.collar (p, τ p)) (ψ x)).comp
          (differential 𝓘(ℝ, ℂ) (𝓡 2) ψ x) from
      mfderiv_comp x (hemb.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) _)]
    exact h
  · have hset : ∀ x, x ∈ ⋃ i, range (H.alpha i) ↔ ∃ i ∈ I, d x ∈ (a.curve i).range := fun x => by
      rw [← Injective.mem_set_image (f := ⇑d) d.injective, ← hI, mem_iUnion₂]
      simp only [exists_prop]
    have key : ∀ x, x ∈ ⋃ i, range (H.alpha i) ↔ ∃ p ∈ I.image fun i => (eL i).1,
        Tendsto (fun t => N.flow.flow t (ι x)) atBot (𝓝 p) := fun x => by
      simp only [hset, Finset.mem_image, exists_exists_and_eq_and, hlow, heL]
      exact exists_congr fun i => and_congr_right fun _ =>
        (Injective.mem_set_image (f := ⇑φ) φ.injective).symm
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hrange.le (mem_range_self x), (key x).1 hx⟩
    · rintro ⟨hq, hp⟩
      obtain ⟨x, rfl⟩ := hrange.ge hq
      exact ⟨x, (key x).2 hp, rfl⟩
  · have hzeros : N.flow.reverse.zeros 1 = N.flow.zeros 2 :=
      N.flow.toLinearZeroFlow.reverse_zeros (by norm_num)
    have key : ∀ x, x ∈ ⋃ j, range (H.beta j) ↔ ∃ p ∈ N.flow.zeros 2,
        Tendsto (fun t => N.flow.flow t (ι x)) atTop (𝓝 p) := fun x => by
      rw [← Injective.mem_set_image (f := ⇑d) d.injective, ← hb, mem_iUnion]
      simp only [hhigh]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(eH i).1, hzeros.le (eH i).2, (heH i).ge (mem_image_of_mem φ hi)⟩
      · rintro ⟨p, hp, hx⟩
        obtain ⟨i, hi⟩ := eH.surjective ⟨p, hzeros.symm ▸ hp⟩
        rw [show p = (eH i).1 from (congrArg Subtype.val hi).symm, heH i] at hx
        exact ⟨i, (Injective.mem_set_image (f := ⇑φ) φ.injective).1 hx⟩
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hrange.le (mem_range_self x), (key x).1 hx⟩
    · rintro ⟨hq, hp⟩
      obtain ⟨x, rfl⟩ := hrange.ge hq
      exact ⟨x, (key x).2 hp, rfl⟩

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves
