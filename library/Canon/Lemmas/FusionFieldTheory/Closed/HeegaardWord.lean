/-
A closed three-manifold as two standard handlebodies glued along a diffeomorphism.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.OutgoingRegion.Transport
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.FusionFieldTheory.Closed.GluedCount
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyFree
import Canon.Lemmas.FusionFieldTheory.Closed.HandlebodyLoops
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar

/-!
# Heegaard splittings in the bordism category

For every genus one bordism from the empty surface to a surface serves as the standard handlebody:
a closed oriented three-manifold with a splitting of this genus is, as a morphism of the bordism
category, this bordism, the cylinder of a diffeomorphism of the surface, and this bordism read
backwards.  So a theory gives every connected closed manifold the pairing of the vector of a
standard handlebody with a translate of itself.  The bundles on the manifold are those on the
surface which extend over the handlebody, directly and along the diffeomorphism.

## Main results

* `FusionFieldTheory.exists_handlebodyWord`: the word of a splitting and its count of bundles.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module BordismB CategoryTheory Manifold3

noncomputable section

namespace FusionFieldTheory

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reflection of space in the plane of the first two coordinates. -/
private def planeReflection : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ (EuclideanSpace.single 2 1 : E3))ᗮ.reflection

/-- The reflection keeps the first two coordinates and changes the sign of the third. -/
private theorem planeReflection_apply (q : E3) (i : Fin 3) :
    planeReflection q i = if i = 2 then -q 2 else q i := by
  rw [planeReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [EuclideanSpace.inner_single_left, two_smul]

/-- The standard handlebody is symmetric in that plane. -/
private theorem planeReflection_mem_iff (g : ℕ) (q : E3) :
    planeReflection q ∈ smoothHandlebody g ↔ q ∈ smoothHandlebody g := by
  simp [smoothHandlebody, planeReflection_apply]

/-- An embedded handlebody has a parametrisation by the standard one which preserves
orientations, whatever the orientation of the manifold. -/
theorem exists_param_preservesAt {M : ClosedOrientedManifold 3}
    (o : Manifold.Orientation (𝓡 3) M.carrier) {g : ℕ} {H : Set M.carrier}
    (h : IsSmoothHandlebody g H) :
    ∃ f : E3 → M.carrier, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g) ∧
      InjOn f (smoothHandlebody g) ∧ f '' smoothHandlebody g = H ∧
      ∀ x ∈ smoothHandlebody g, (Manifold.Orientation.euclidean 3).PreservesAt o f x := by
  obtain ⟨f, hf, hinj, hH⟩ := h
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3)
      o (n := ∞) (by simp) (isPathConnected_smoothHandlebody g).isConnected.isPreconnected
      (fun x hx => hf ⟨x, hx⟩) with hp | hn
  · exact ⟨f, hf, hinj, hH, hp⟩
  set A : E3 ≃L[ℝ] E3 := planeReflection.toContinuousLinearEquiv
  have hA : (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3) A := by
    have h0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) ≠ 0 :=
      fun h => by simpa using congrArg (fun v : E3 => v 2) h
    refine fun x => ?_
    have h1 := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv A
      (_root_.Orientation.reindex ℝ E3
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) x
    have h2 := Manifold.Orientation.map_smul_reflection_eq_neg h0 one_ne_zero one_pos
      (_root_.Orientation.reindex ℝ E3
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
    have h3 : A.toLinearEquiv = (LinearEquiv.smulOfNeZero ℝ E3 (1 : ℝ) one_ne_zero).trans
        ((ℝ ∙ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3))ᗮ.reflection).toLinearEquiv := by
      ext v
      simp [A, planeReflection]
    rw [h3, h2, ← Manifold.Orientation.neg_ofModel] at h1
    exact h1
  have hmem : ∀ x ∈ smoothHandlebody g, A x ∈ smoothHandlebody g :=
    fun x hx => (planeReflection_mem_iff g x).2 hx
  refine ⟨f ∘ A, fun x => IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      (A.toDiffeomorph.isLocalDiffeomorph x.1) (hf ⟨A x.1, hmem _ x.2⟩),
    fun a ha b hb hab => A.injective (hinj (hmem a ha) (hmem b hb) hab), ?_, fun x hx => ?_⟩
  · rw [image_comp, ← hH]
    refine congrArg (f '' ·) (Subset.antisymm (image_subset_iff.2 hmem) fun x hx => ?_)
    refine ⟨A.symm x, (planeReflection_mem_iff g _).1 ?_, A.apply_symm_apply x⟩
    change A (A.symm x) ∈ _
    rw [A.apply_symm_apply]
    exact hx
  · have h1 := (hn (A x) (hmem x hx)).neg
    rw [Manifold.Orientation.neg_neg] at h1
    exact Manifold.Orientation.PreservesAt.comp h1 (hA x)
      ((hf ⟨A x, hmem x hx⟩).mdifferentiableAt (by simp))
      A.differentiableAt.mdifferentiableAt

/-- A parametrisation of an embedded handlebody which preserves orientations has a left inverse
which is an orientation-preserving local diffeomorphism at its points. -/
theorem exists_leftInverse_param {N : ClosedOrientedManifold 3}
    {o : Manifold.Orientation (𝓡 3) N.carrier} {g : ℕ} {e : E3 → N.carrier}
    (he : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e (smoothHandlebody g))
    (heinj : InjOn e (smoothHandlebody g))
    (heo : ∀ x ∈ smoothHandlebody g, (Manifold.Orientation.euclidean 3).PreservesAt o e x) :
    ∃ ψ : N.carrier → E3, ∀ q ∈ smoothHandlebody g, ψ (e q) = q ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (e q) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) ψ (e q) := by
  obtain ⟨T, hT, hTinj⟩ := heinj.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun x hx => (he ⟨x, hx⟩).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := he ⟨x, hx⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha c hc hac =>
        Φ.toPartialEquiv.injOn ha hc ((heq ha).symm.trans (hac.trans (heq hc)))⟩
  obtain ⟨O, hO, hWO, hOT⟩ := mem_nhdsSet_iff_exists.1 hT
  -- near the handlebody the inverse of `e` is a left inverse
  have hinv : ∀ q ∈ O, invFunOn e T (e q) = q := fun q hq =>
    hTinj (invFunOn_mem ⟨q, hOT hq, rfl⟩) (hOT hq) (invFunOn_eq ⟨q, hOT hq, rfl⟩)
  -- and it is a local diffeomorphism at the points of the image
  have hloc : ∀ q ∈ smoothHandlebody g,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn e T) (e q) := fun q hq => by
    obtain ⟨Φ, hqΦ, heq⟩ := he ⟨q, hq⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (⟨Φ.symm, by rw [heq hqΦ]; exact Φ.toPartialEquiv.map_source hqΦ, eqOn_refl _ _⟩ :
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ.toPartialEquiv.symm (e q)) ?_
    have himg : Φ '' (Φ.source ∩ O) ∈ 𝓝 (e q) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hO)
        inter_subset_left).mem_nhds ⟨q, ⟨hqΦ, hWO hq⟩, (heq hqΦ).symm⟩
    filter_upwards [himg] with y ⟨r, ⟨hrΦ, hrO⟩, hry⟩
    rw [← hry]
    exact (((congrArg (invFunOn e T) (heq hrΦ).symm).trans (hinv r hrO)).trans
      (Φ.toPartialEquiv.left_inv hrΦ).symm).symm
  refine ⟨invFunOn e T, fun q hq => ⟨hinv q (hWO hq), hloc q hq, ?_⟩⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right (heo q hq) ?_
    ((hloc q hq).mdifferentiableAt (by simp)) ((he ⟨q, hq⟩).mdifferentiableAt (by simp))
  refine (Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds (hWO hq)] with r hr
  exact (hinv r hr).symm

/-- Two embedded handlebodies of one genus correspond under an orientation-preserving map, for any
orientations of the two manifolds. -/
theorem exists_map_preservesAt {N M : ClosedOrientedManifold 3}
    (o : Manifold.Orientation (𝓡 3) M.carrier) {g : ℕ} {K : Set N.carrier} {H : Set M.carrier}
    (hK : IsSmoothHandlebody g K) (hH : IsSmoothHandlebody g H) :
    ∃ φ : N.carrier → M.carrier, (∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      (∀ x ∈ K, N.orientation.PreservesAt o φ x) ∧ InjOn φ K ∧ φ '' K = H := by
  obtain ⟨e, he, heinj, rfl, heo⟩ := exists_param_preservesAt N.orientation hK
  obtain ⟨f, hf, hfinj, rfl, hfo⟩ := exists_param_preservesAt o hH
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_param he heinj heo
  refine ⟨f ∘ ψ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (hψ q hq).2.1
      (by rw [(hψ q hq).1]; exact hf ⟨q, hq⟩)
  · rintro _ ⟨q, hq, rfl⟩
    exact Manifold.Orientation.PreservesAt.comp (by rw [(hψ q hq).1]; exact hfo q hq) (hψ q hq).2.2
      (by rw [(hψ q hq).1]; exact (hf ⟨q, hq⟩).mdifferentiableAt (by simp))
      ((hψ q hq).2.1.mdifferentiableAt (by simp))
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hqr
    simp only [Function.comp_apply, (hψ q hq).1, (hψ r hr).1] at hqr
    rw [hfinj hq hr hqr]
  · rw [image_image]
    exact image_congr fun q hq => congrArg f (hψ q hq).1

/-- **The word of a Heegaard splitting.**  For every genus there are a connected surface and a
bordism from the empty surface to it, which realises a handlebody of that genus and whose loops
come from the surface and freely from `g` loops at each point, such that a closed
oriented three-manifold with a smooth splitting of this genus is, in the bordism category, this
bordism, then the cylinder of an orientation-preserving diffeomorphism of the surface, then this
bordism read backwards; and for every finite group its partition function is the sum of the
masses of the bundles on the surface which extend over the bordism, directly and along the
diffeomorphism. -/
theorem exists_handlebodyWord (g : ℕ) :
    ∃ (L : ClosedOrientedManifold 2) (W : BordismB (ClosedOrientedManifold.empty 2) L),
      (PathConnectedSpace W.carrier ∧ PathConnectedSpace L.carrier ∧
        ∀ y, Surjective (FundamentalGroup.map W.outEnd y)) ∧
      (∀ w, ∃ γ : Fin g → FundamentalGroup W.carrier w, ∀ (G : Type) [Group G],
        Bijective fun (β : FundamentalGroup W.carrier w →* G) i => β (γ i)) ∧
      (∃ (D : ClosedOrientedManifold 3) (H : Set D.carrier)
          (j : W.carrier → D.toBordism.carrier), IsSmoothHandlebody g H ∧
        IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) ∧
      ∀ (M : ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier),
        IsSmoothHeegaardSplitting g H₁ H₂ →
          ∃ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
            ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom ≫ Hom.mk W.reverse) =
              Hom.mk M.toBordism ∧
            ∀ (G : Type) [Group G] [Finite G], FiniteGauge.partitionFunction G M.carrier =
              ∑ᶠ c ∈ {c : Quotient (isIsomorphicSetoid
                  (FiniteGauge.PrincipalBundleB G L.carrier)) |
                (∃ Q : FiniteGauge.PrincipalBundleB G W.carrier,
                  IsIsomorphic (Q.pullback W.outEnd) c.out) ∧
                ∃ Q : FiniteGauge.PrincipalBundleB G W.carrier,
                  IsIsomorphic
                    (Q.pullback (W.outEnd.comp (φ.toHomeomorph : C(L.carrier, L.carrier)))) c.out},
                c.out.mass := by
  set D := (GenusBound.isDefining_profileFun g Finset.univ).closedManifold
  obtain ⟨K, K', R, hK, -, -, -, -⟩ := GenusBound.exists_double_splitting g
  obtain ⟨L₀, β₀, hβ₀, hinj₀, ho₀, h₀K, h₀K', hmeet₀⟩ :=
    GenusBound.exists_bicollar_of_splitting (M := D) hK
  obtain ⟨W, -, j, -, hW, -⟩ := ClosedOrientedManifold.exists_outgoingRegions_isGluing D L₀
    β₀ one_pos (fun p _ => hβ₀ p) hinj₀.injOn (fun p _ => ho₀ p)
    hK.isSmoothHandlebody_fst.isCompact.isClosed hK.isSmoothHandlebody_snd.isCompact.isClosed
    hK.union_eq_univ (fun p _ => h₀K p) (fun p _ => h₀K' p) hmeet₀
  have hloops := loopsGenerate_of_isSmoothHandlebody hK.isSmoothHandlebody_fst hW
  refine ⟨L₀, W, hloops, exists_loops_of_isSmoothHandlebody hK.isSmoothHandlebody_fst hW,
    ⟨D, K, j, hK.isSmoothHandlebody_fst, hW⟩, fun M H₁ H₂ h => ?_⟩
  obtain ⟨L, β, hβ, hinj, ho, hβ₁, hβ₂, hmeet⟩ := GenusBound.exists_bicollar_of_splitting h
  obtain ⟨W₁, W₂, j₁, j₂, h₁, h₂, hg⟩ :=
    ClosedOrientedManifold.exists_outgoingRegions_isGluing M L β one_pos (fun p _ => hβ p)
      hinj.injOn (fun p _ => ho p) h.isSmoothHandlebody_fst.isCompact.isClosed
      h.isSmoothHandlebody_snd.isCompact.isClosed h.union_eq_univ (fun p _ => hβ₁ p)
      (fun p _ => hβ₂ p) hmeet
  -- the two sides are the standard region, each through a diffeomorphism of the surface
  have key : ∀ (o : Manifold.Orientation (𝓡 3) M.carrier) {H : Set M.carrier}
      {W' : BordismB (ClosedOrientedManifold.empty 2) L}
      {j' : W'.carrier → M.toBordism.carrier}, IsSmoothHandlebody g H →
      IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 o) H W' j' →
      ∃ (γ : L₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hγ : L₀.orientation.Preserves L.orientation γ),
        (W.relabelOut γ hγ).Equiv W' := by
    intro o H W' j' hH hR
    obtain ⟨φ, hd, hp, hi, hφH⟩ :=
      exists_map_preservesAt (N := D) o hK.isSmoothHandlebody_fst hH
    obtain ⟨γ, hγ, heq, -⟩ := hW.exists_equiv_relabelOut hR
      (φ := fun y => Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
        (φ ((Manifold.OverHalfSpace.diffeomorph 3 D.carrier ∞).symm y)))
      (fun x hx => ClosedOrientedManifold.isLocalDiffeomorphAt_toBordism (hd x hx))
      (fun x hx => ClosedOrientedManifold.preservesAt_toBordism (hp x hx)
        ((hd x hx).mdifferentiableAt (by simp))) hi hφH
    exact ⟨γ, hγ, heq⟩
  obtain ⟨γ₁, hγ₁, he₁⟩ := key M.orientation h.isSmoothHandlebody_fst h₁
  have hneg : Manifold.OverHalfSpace.orientation 3 (-M.orientation) =
      -M.toBordism.orientation := Manifold.ModelChange.orientation_neg _ _ _
  obtain ⟨γ₂, hγ₂, he₂⟩ := key (-M.orientation) h.isSmoothHandlebody_snd
    (j' := j₂) (hneg ▸ h₂)
  have hγ : L₀.orientation.Preserves L₀.orientation (γ₁.trans γ₂.symm) :=
    hγ₁.diffeomorph_trans hγ₂.diffeomorph_symm
  refine ⟨γ₁.trans γ₂.symm, hγ, ?_, fun G _ _ => ?_⟩
  swap
  · obtain ⟨hc₁, hcL, hs₁⟩ := loopsGenerate_of_isSmoothHandlebody h.isSmoothHandlebody_fst h₁
    obtain ⟨hc₂, -, hs₂⟩ := loopsGenerate_of_isSmoothHandlebody h.isSmoothHandlebody_snd
      (j := j₂) h₂
    have : PathConnectedSpace W₂.reverse.carrier := hc₂
    obtain ⟨y⟩ : Nonempty L.carrier := inferInstance
    obtain ⟨ψ₁, -, -, hψ₁⟩ := equiv_iff_exists_boundary.1 he₁
    obtain ⟨ψ₂, -, -, hψ₂⟩ := equiv_iff_exists_boundary.1 he₂
    have lpc : ∀ {B : ClosedOrientedManifold 2} (V : BordismB (ClosedOrientedManifold.empty 2) B),
        LocallyPathConnectedSpace V.carrier ∧ SemilocallySimplyConnected V.carrier := fun V =>
      ⟨ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) V.carrier,
        ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) V.carrier⟩
    have := (lpc W).1; have := (lpc W₁).1; have := (lpc W₂).1
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) L₀.carrier
    refine (FusionFieldTheory.partitionFunction_eq_finsum_of_isGluing (L₀ := L₀) hg γ₁.toHomeomorph
      y (hs₁ y) (hs₂ y)).trans ?_
    have key₁ : ∀ P, (∃ Q : FiniteGauge.PrincipalBundleB G W₁.carrier, IsIsomorphic
        (Q.pullback (W₁.outEnd.comp (γ₁.toHomeomorph : C(L₀.carrier, L.carrier)))) P) ↔
          ∃ Q : FiniteGauge.PrincipalBundleB G W.carrier,
            IsIsomorphic (Q.pullback W.outEnd) P := fun P =>
      exists_iso_pullback_homeomorph_iff (lpc W).2 (lpc W₁).2 ψ₁.toHomeomorph W.outEnd _
        (fun x => (hψ₁ (γ₁ x)).symm.trans (congrArg (fun z => ψ₁ (W.outEnd z))
          (γ₁.symm_apply_apply x))) P
    have key₂ : ∀ P, (∃ Q : FiniteGauge.PrincipalBundleB G W₂.carrier, IsIsomorphic
        (Q.pullback (W₂.outEnd.comp (γ₁.toHomeomorph : C(L₀.carrier, L.carrier)))) P) ↔
          ∃ Q : FiniteGauge.PrincipalBundleB G W.carrier, IsIsomorphic (Q.pullback
            (W.outEnd.comp ((γ₁.trans γ₂.symm).toHomeomorph : C(L₀.carrier, L₀.carrier)))) P :=
      fun P => exists_iso_pullback_homeomorph_iff (lpc W).2 (lpc W₂).2 ψ₂.toHomeomorph _ _
        (fun x => (hψ₂ (γ₁ x)).symm) P
    exact finsum_mem_congr (Set.ext fun c => and_congr (key₁ c.out) (key₂ c.out)) fun _ _ => rfl
  change (Hom.mk W).comp ((Hom.mk (ofDiffeo (γ₁.trans γ₂.symm) hγ)).comp (Hom.mk W.reverse)) = _
  have hrev : Hom.mk W₂.reverse =
      (Hom.mk (ofDiffeo γ₂.symm hγ₂.diffeomorph_symm)).comp (Hom.mk W.reverse) := by
    rw [Hom.mk_ofDiffeo_comp_mk]
    exact Hom.mk_eq_mk he₂.symm.reverse
  rw [← Hom.mk_comp_mk_eq_of_isGluing hg, ← Hom.mk_eq_mk he₁, hrev, ← Hom.mk_comp_mk_ofDiffeo,
    ← Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq γ₁ hγ₁ γ₂.symm hγ₂.diffeomorph_symm hγ]
  simp only [← BordismB.comp_def, Category.assoc]

end FusionFieldTheory
