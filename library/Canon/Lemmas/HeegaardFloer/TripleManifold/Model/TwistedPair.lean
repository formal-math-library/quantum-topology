/-
Almost complex structures of a Heegaard triple with shifted first Chern classes.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.FactorValue
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.RayTrajectory
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.PullbackFields
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.SideStructures
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.TwistedHandlebody
import Canon.Lemmas.Manifold3.HandlebodyUnionField

/-!
# Structures with shifted first Chern classes

The four-manifold of a Heegaard triple has an almost complex structure that can be changed in the
second and the third handlebody by maps of the surface to the circle.  The value of the first Chern
class on the two-cycle of a triply periodic domain then changes by twice the sum of the degrees of
these maps along the circles of the two families in the boundary of the domain.

## Main result

* `FloerAnalysis.TripleManifold.IsGluing.exists_shifted_pair`: the structures.
-/

open Set Function Topology VectorField AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3 TriangleSpinClass HeegaardFloer FloerAnalysis.SpinClass IsCobordismMap

variable {V : Fin 3 → Type} {X M N S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [∀ i, TopologicalSpace (V i)]
  [∀ i, T2Space (V i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X] [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X} {d : ℕ}
  {g : Fin 3 → Fin d → Circle → S} {z : S} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y} {c₀ : ∀ i, Option (Fin d) → V i}
  {e₀ : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))} {u : V 0 → M}
  {v : V 1 → M} {u' : V 0 → N} {v' : V 2 → N} {c : M × unitInterval → X} {e : N → X}
  {a : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ha : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ a univ}
  {b : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  {hb : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ b univ}

/-- The pull-back of a field to a handlebody that lies in the manifold with the opposite orientation
is a positive normal if the field is. -/
private theorem isPositiveNormalAt_of_mpullback {V M X : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) ∞ V] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {oV : Manifold.Orientation (𝓡 3) V}
    {o : Manifold.Orientation (𝓡 3) M} {v : V → M} (hv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ v)
    (ho : oV.Reverses o v) {j : M → X} (hj : IsBoundaryPiece j)
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {F : ∀ x : M, TangentSpace (𝓡 3) x} {y : V}
    (h : IsPositiveNormalAt (-oV) (fun y => j (v y)) J y (mpullback (𝓡 3) (𝓡 3) v F y)) :
    IsPositiveNormalAt o j J (v y) (F (v y)) := by
  have h1 := h.map (hv.contMDiff.mdifferentiable (by simp) y)
    (Manifold.Orientation.neg_preserves_iff.2 ho y) (hj.1.mdifferentiable (by simp) (v y))
  rwa [(hv y).mfderiv_mpullback F] at h1

/-- The first handlebody of a union does not meet the deep part of the second one. -/
private theorem notMem_image_deepPart {S V W M : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V] [IsManifold (𝓡 3) ∞ V] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : S × ℝ → V}
    {l : S × ℝ → W} {oV : Manifold.Orientation (𝓡 3) V} {oW : Manifold.Orientation (𝓡 3) W}
    {o : Manifold.Orientation (𝓡 3) M} {u : V → M} {v : W → M}
    (h : IsHandlebodyUnion k l oV oW o u v) (hk : Injective k) {y : V}
    (hy : y ∈ (k '' (univ ×ˢ Ioi 0))ᶜ) : u y ∉ v '' deepPart l := by
  rintro ⟨y', hy', he⟩
  obtain ⟨p, t, rfl, rfl⟩ := h.exists_end y y' he.symm
  have ht := (mem_compl_image_Ioi_iff hk p t).1 hy
  exact hy' ⟨_, ⟨trivial, (Real.artanh_nonpos (by norm_num)).trans (neg_nonneg.2 ht)⟩, rfl⟩

/-- **Structures with shifted first Chern classes.**  The maps `c` and `e` place the two ends `M`
and `N` of the four-manifold there, which the handlebodies cover by `u`, `v` and `u'`, `v'`. -/
theorem IsGluing.exists_shifted_pair (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i))
    (hw : ∀ i, IsHandlebodyField (g i) z (k i) (w i) (c₀ i) (e₀ i))
    (hM : IsHandlebodyUnion (k 0) (k 1) (oV 0) (oV 1) oM u v)
    (hN : IsHandlebodyUnion (k 0) (k 2) (oV 0) (oV 2) oN u' v')
    (hcu : ∀ y t, c (u y, t) = j 0 (t, y)) (hcv : ∀ y, c (v y, 0) = j 1 (1, y))
    (heu : ∀ y, e (u' y) = j 0 (1, y)) (hev : ∀ y, e (v' y) = j 2 (0, y))
    (hP : IsPlacement oM oN (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (u' '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
      (fun p => u (k 0 (p, 0))) (fun p => u' (k 0 (p, 0))) c e)
    (ho : IsRightHanded oM ha) (ho' : IsRightHanded oN hb) :
    ∃ J : AlmostComplexPair oX, ∀ t t' : C(S, Circle), ∃ J' : AlmostComplexPair oX,
      ∀ {φ φ' : relativeCocycles ℤ X ℤ (∅ : Set X) 2},
        J.IsChernClass (Submodule.Quotient.mk φ) → J'.IsChernClass (Submodule.Quotient.mk φ') →
        ∀ {b g' : Fin d → C(Circle, S)} {a' : Fin d → Circle → X} {ja jb jc : Fin d → ℤ}
          {ζ : singularChain X 2},
          IsClosedDomain (c '' (range (fun p => u (k 0 (p, 0))) ×ˢ univ))
            (c '' ((u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) ×ˢ univ))
            ((fun q => c (q, 0)) '' (v '' (k 1 '' (univ ×ˢ Ioi 0))ᶜ))
            (e '' (v' '' (k 2 '' (univ ×ˢ Ioi 0))ᶜ)) a'
            (fun i s => c (u (k 0 (b i s, 0)), 0)) (fun i s => c (u (k 0 (g' i s, 0)), 1))
            ja jb jc ζ →
          Finsupp.linearCombination ℤ φ'.1 ζ = Finsupp.linearCombination ℤ φ.1 ζ -
            2 * (∑ i, jb i * Circle.degree (t.comp (b i)) +
              ∑ i, jc i * Circle.degree (t'.comp (g' i))) := by
  have hki (i) := (hV i).injective
  have hk (i) := (hV i).isLocalDiffeomorph
  obtain ⟨P, hP'⟩ := h.exists_side_structures hj hjo hV
  obtain ⟨wM, hwM, -⟩ := hM.exists_isCompatibleField (hV 0) (hV 1) (hw 0) (hw 1)
  obtain ⟨wN, hwN, -⟩ := hN.exists_isCompatibleField (hV 0) (hV 2) (hw 0) (hw 2)
  have hMH := hM.union_eq_univ (hki 0) (hki 1)
  have hNH := hN.union_eq_univ (hki 0) (hki 2)
  obtain ⟨G₁, hG₁, -⟩ := exists_lowerFlow (isCompatibleField_neg hwM) ((union_comm _ _).trans hMH)
  obtain ⟨G₀, hG₀, -⟩ := exists_lowerFlow hwN hNH
  obtain ⟨G₂, hG₂, -⟩ := exists_lowerFlow (isCompatibleField_neg hwN) ((union_comm _ _).trans hNH)
  have hvo : IsOpenEmbedding v :=
    hM.isLocalDiffeomorph_snd.isLocalHomeomorph.isOpenEmbedding_of_injective hM.injective_snd
  have hvo' : IsOpenEmbedding v' :=
    hN.isLocalDiffeomorph_snd.isLocalHomeomorph.isOpenEmbedding_of_injective hN.injective_snd
  let FM (f : M → ℝ × ℂ) (x : M) : TangentSpace (𝓡 3) x := frameVector a x (f x)
  let FN (f : N → ℝ × ℂ) (x : N) : TangentSpace (𝓡 3) x := frameVector b x (f x)
  have hFM {f : M → ℝ × ℂ} (hf : Continuous f) :
      Continuous fun x => (⟨x, FM f x⟩ : TangentBundle (𝓡 3) M) :=
    continuousOn_univ.1 (continuousOn_frameVector ha continuousOn_id hf.continuousOn)
  have hFN {f : N → ℝ × ℂ} (hf : Continuous f) :
      Continuous fun x => (⟨x, FN f x⟩ : TangentBundle (𝓡 3) N) :=
    continuousOn_univ.1 (continuousOn_frameVector hb continuousOn_id hf.continuousOn)
  have hf₀ : Continuous fun _ : M => ((1, 0) : ℝ × ℂ) := continuous_const
  have hf₀0 (_ : M) : ((1, 0) : ℝ × ℂ) ≠ 0 := by simp
  obtain ⟨f₀', hf₀', hf₀0', hff₀⟩ := exists_mpullback_eq hb hN.isLocalDiffeomorph_fst
    hN.injective_fst G₀ hG₀ (continuous_mpullback hM.isLocalDiffeomorph_fst (hFM hf₀))
    (mpullback_ne_zero hM.isLocalDiffeomorph_fst fun x => frameVector_ne_zero ha (hf₀0 x))
  have hside {f : M → ℝ × ℂ} {f' : N → ℝ × ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
      (hf' : Continuous f') (hf0' : ∀ x, f' x ≠ 0)
      (hff' : ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ,
        mpullback (𝓡 3) (𝓡 3) u (FM f) y = mpullback (𝓡 3) (𝓡 3) u' (FN f') y) :
      IsSideFamily k fun _ => pullbackFields u v v' (FM f) (FN f') :=
    isSideFamily_pullbackFields hM hN hki hk (hFM hf) (fun x => frameVector_ne_zero ha (hf0 x))
      (hFN hf') (fun x => frameVector_ne_zero hb (hf0' x)) hff'
  let φ₀ : {φ : SideFields V // IsSideFamily k fun _ => φ} :=
    ⟨_, hside hf₀ hf₀0 hf₀' hf₀0' fun y hy => (hff₀ y hy).symm⟩
  have hnM (φ : {φ : SideFields V // IsSideFamily k fun _ => φ}) {f : M → ℝ × ℂ}
      (h : φ.1.snd = mpullback (𝓡 3) (𝓡 3) v (FM f)) (y : V 1) (hy : y ∈ deepPart (k 1)) :
      IsPositiveNormalAt oM (fun x => c (x, 0)) (P φ).J (v y) (frameVector a (v y) (f (v y))) := by
    refine isPositiveNormalAt_of_mpullback hM.isLocalDiffeomorph_snd hM.reverses_snd
      hP.isBoundaryPiece_zero (F := FM f) ?_
    rw [funext hcv, ← h]
    exact (hP' φ).2.2.1 y hy
  have hnN (φ : {φ : SideFields V // IsSideFamily k fun _ => φ}) {f : N → ℝ × ℂ}
      (h : φ.1.trd = mpullback (𝓡 3) (𝓡 3) v' (FN f)) (y : V 2) (hy : y ∈ deepPart (k 2)) :
      IsPositiveNormalAt oN e (P φ).J (v' y) (frameVector b (v' y) (f (v' y))) := by
    refine isPositiveNormalAt_of_mpullback hN.isLocalDiffeomorph_snd hN.reverses_snd
      hP.isBoundaryPiece (F := FN f) ?_
    rw [funext hev, ← h]
    exact (hP' φ).2.2.2 y hy
  have hn₀ := hnM φ₀ (f := fun _ => (1, 0)) rfl
  have hn₀' := hnN φ₀ (f := f₀') rfl
  refine ⟨P φ₀, fun t t' => ?_⟩
  obtain ⟨f₁, n₁, n₁', s₁, s₁', hf₁, hf₁0, hf₁e, hs₁, hs₁', hst₁⟩ :=
    exists_twisted_handlebody (J := P φ₀) (hV 1) hvo ho hP.isBoundaryPiece_zero G₁ hG₁ hf₀ hf₀0
      hn₀ t
  obtain ⟨f₂, n₂, n₂', s₂, s₂', hf₂, hf₂0, hf₂e, hs₂, hs₂', hst₂⟩ :=
    exists_twisted_handlebody (J := P φ₀) (hV 2) hvo' ho' hP.isBoundaryPiece G₂ hG₂ hf₀' hf₀0'
      hn₀' t'
  have hffM (y) (hy : y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ) :
      mpullback (𝓡 3) (𝓡 3) u (FM f₁) y = mpullback (𝓡 3) (𝓡 3) u (FM fun _ => (1, 0)) y :=
    congrArg (fun q => (mfderiv (𝓡 3) (𝓡 3) u y).inverse (frameVector a (u y) q))
      (hf₁e _ (notMem_image_deepPart hM (hki 0) hy))
  have hffN (y) (hy : y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ) :
      mpullback (𝓡 3) (𝓡 3) u' (FN f₂) y = mpullback (𝓡 3) (𝓡 3) u' (FN f₀') y :=
    congrArg (fun q => (mfderiv (𝓡 3) (𝓡 3) u' y).inverse (frameVector b (u' y) q))
      (hf₂e _ (notMem_image_deepPart hN (hki 0) hy))
  let φ₁ : {φ : SideFields V // IsSideFamily k fun _ => φ} :=
    ⟨_, hside hf₁ hf₁0 hf₂ hf₂0 fun y hy =>
      (hffM y hy).trans ((hff₀ y hy).symm.trans (hffN y hy).symm)⟩
  have hn₁ := hnM φ₁ (f := f₁) rfl
  have hn₂ := hnN φ₁ (f := f₂) rfl
  have hB' := hs₁' (P φ₁) (fun y hy he => ?_) hn₁
  have hC' := hs₂' (P φ₁) (fun y hy he => ?_) hn₂
  · refine ⟨P φ₁, fun {φ φ'} hφ hφ' {b₁ g' a' ja jb jc ζ} hζ => ?_⟩
    have hpc (φ) (x : X) : x ∉ (P φ).punctures := by
      rw [(hP' φ).1]
      exact Finset.notMem_empty x
    obtain ⟨nA, sA, hA, -⟩ := exists_isSheet_lower (S := P φ₀) hwM hMH ho hP.regular
      (fun _ _ _ => hpc _ _) isClosed_empty (by simp)
    have hJ (q) (hq : q ∈ u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (t : unitInterval) :
        (P φ₁).J (c (q, t)) = (P φ₀).J (c (q, t)) := by
      obtain ⟨y, hy, rfl⟩ := hq
      rw [hcu]
      exact (hP' φ₁).2.1 φ₀ 0 t (.inl rfl) y hy (hffM y hy)
    have hcl : IsClosed (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) :=
      ((hV 0).isCompact.image hM.isLocalDiffeomorph_fst.contMDiff.continuous).isClosed
    have h0 (i) (p : S) : k i (p, 0) ∈ (k i '' (univ ×ˢ Ioi 0))ᶜ :=
      (mem_compl_image_Ioi_iff (hki i) p 0).2 le_rfl
    have he₁ (p : S) : u (k 0 (p, 0)) = v (k 1 (p, 0)) := by
      simpa using hM.apply_end p 0
    have he₂ (p : S) : u' (k 0 (p, 0)) = v' (k 2 (p, 0)) := by
      simpa using hN.apply_end p 0
    refine hP.linearCombination_twist (V := v '' (k 1 '' (univ ×ˢ Ioi 0))ᶜ)
      (V' := v' '' (k 2 '' (univ ×ˢ Ioi 0))ᶜ) hcl ?_ ?_ (fun p => ⟨_, h0 0 p, rfl⟩)
      (fun p => ⟨_, h0 1 p, (he₁ p).symm⟩) (fun p => ⟨_, h0 2 p, (he₂ p).symm⟩)
      (fun p => (heu _).trans (hcu _ 1).symm) hφ hφ' hA hJ (fun _ _ _ => hpc _ _) hs₁ hB' hs₂ hC'
      (fun x p hx => hst₁ x p (hx.trans (he₁ p))) (fun x p hx => hst₂ x p (hx.trans (he₂ p)))
      (image_mono (prod_mono_left ?_)) subset_rfl subset_rfl subset_rfl hζ
    · exact hM.isLocalDiffeomorph_fst.contMDiff.continuous.comp
        ((hV 0).isOpenEmbedding.continuous.comp (by fun_prop))
    · exact hN.isLocalDiffeomorph_fst.contMDiff.continuous.comp
        ((hV 0).isOpenEmbedding.continuous.comp (by fun_prop))
    · exact range_subset_iff.2 fun p => ⟨_, h0 0 p, rfl⟩
  · have h1 := (hP' φ₁).2.1 φ₀ 2 0 (.inr (.inr ⟨rfl, rfl⟩)) y hy
      (congrArg (fun q => (mfderiv (𝓡 3) (𝓡 3) v' y).inverse (frameVector b (v' y) q)) he)
    rwa [← hev] at h1
  · have h1 := (hP' φ₁).2.1 φ₀ 1 1 (.inr (.inl ⟨rfl, rfl⟩)) y hy
      (congrArg (fun q => (mfderiv (𝓡 3) (𝓡 3) v y).inverse (frameVector a (v y) q)) he)
    rwa [← hcv] at h1

end FloerAnalysis.TripleManifold
