/-
The integral over the flat bundles on a union of two manifolds with the same boundary.
-/
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# Integrals over the flat bundles on a union

Let the closed manifold `X` be the union of `A` and the reverse of `B` along `S`, and let `G` be a
finite group.  The integral over the flat `G`-bundles on `X` of a function of the two restrictions
is the integral, over the bundles on `S`, of the double integral over the bundles on `A` and on `B`
with this restriction to `S`.

## Main results

* `UniversalPairing.exists_comap_union`, `UniversalPairing.eq_of_comap_union`: bundles that agree on
  `S` are restrictions of exactly one bundle.
* `UniversalPairing.bundleIntegral_union`: the integral over the bundles on a union.
* `UniversalPairing.finite_quotient_restriction`: finitely many classes of bundles on a manifold
  have a given restriction to its boundary.
-/

open scoped Manifold ContDiff
open Function Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {G : Type} [Group G]

section Union

variable {A B : SigmaManifold S} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}

/-- The inclusion of the first part of a union, as a continuous map. -/
def unionLeft (h : A.IsUnionAlong B a b X i j) : C(A.carrier, X.carrier) :=
  ⟨i, h.2.2.1.continuous⟩

/-- The inclusion of the second part of a union, as a continuous map. -/
def unionRight (h : A.IsUnionAlong B a b X i j) : C(B.carrier, X.carrier) :=
  ⟨j, h.2.2.2.1.continuous⟩

/-- A union is homeomorphic to the gluing of two bordisms, over the inclusions of the two parts. -/
theorem exists_homeomorph_glue (h : A.IsUnionAlong B a b X i j) :
    ∃ j₁ j₂, ∃ _ : IsGluing (A.toBordism a h.1) (B.toBordism b h.2.1).reverse
        (BordismB.glue (A.toBordism a h.1) (B.toBordism b h.2.1).reverse) j₁ j₂,
      ∃ e : X.carrier ≃ₜ
          (BordismB.glue (A.toBordism a h.1) (B.toBordism b h.2.1).reverse).carrier,
        (∀ x, e (i x) = j₁ x) ∧ ∀ y, e (j y) = j₂ y := by
  obtain ⟨ha, hb, hic, hjc, hi, hj, hcov, hmeet, -, -, -⟩ := id h
  have hgl := BordismB.isGluing_glue (A.toBordism a ha) (B.toBordism b hb).reverse
  obtain ⟨e, he₁, he₂⟩ := exists_homeomorph_of_covers hic.continuous hjc.continuous hgl.1.1
    hgl.1.2 hi hj hgl.injective_left hgl.injective_right hcov hgl.range_union fun x y => by
      refine (hmeet x y).trans (Iff.trans (exists_congr fun p => ?_) (hgl.eq_iff x y).symm)
      rw [← ha.2.2 p, ← hb.2.2 p]
      exact Iff.rfl
  exact ⟨_, _, hgl, e, he₁, he₂⟩

/-- Bundles on the two parts that agree on `S` are the restrictions of a bundle on the union. -/
theorem exists_comap_union (h : A.IsUnionAlong B a b X i j) {ρ : PathTransport A.carrier G}
    {σ : PathTransport B.carrier G}
    (hρσ : ρ.comap (boundaryInclusion A) = σ.comap (boundaryInclusion B)) :
    ∃ θ : PathTransport X.carrier G, θ.comap (unionLeft h) = ρ ∧ θ.comap (unionRight h) = σ := by
  obtain ⟨j₁, j₂, hgl, e, he₁, he₂⟩ := exists_homeomorph_glue h
  have hA : (A.toBordism a h.1).outEnd = boundaryInclusion A := ContinuousMap.ext h.1.2.2
  have hB : (B.toBordism b h.2.1).reverse.inEnd = boundaryInclusion B :=
    ContinuousMap.ext h.2.1.2.2
  have hs : PathTransport.comap ρ (A.toBordism a h.1).outEnd =
      PathTransport.comap σ (B.toBordism b h.2.1).reverse.inEnd := by
    rw [hA, hB]
    exact hρσ
  refine ⟨(hgl.glue ρ σ hs).comap (e : C(_, _)), ?_, ?_⟩
  · rw [← PathTransport.comap_comp]
    exact (congrArg _ (ContinuousMap.ext he₁)).trans (hgl.glue_comap_left ρ σ hs)
  · rw [← PathTransport.comap_comp]
    exact (congrArg _ (ContinuousMap.ext he₂)).trans (hgl.glue_comap_right ρ σ hs)

/-- Bundles on a union with the same restrictions to both parts are equal. -/
theorem eq_of_comap_union (h : A.IsUnionAlong B a b X i j) {θ θ' : PathTransport X.carrier G}
    (h₁ : θ.comap (unionLeft h) = θ'.comap (unionLeft h))
    (h₂ : θ.comap (unionRight h) = θ'.comap (unionRight h)) : θ = θ' := by
  obtain ⟨j₁, j₂, hgl, e, he₁, he₂⟩ := exists_homeomorph_glue h
  let f := ContinuousMap.mk e.symm e.symm.continuous
  have e₁ : f.comp hgl.left = unionLeft h :=
    ContinuousMap.ext fun x => e.symm_apply_eq.2 (he₁ x).symm
  have e₂ : f.comp hgl.right = unionRight h :=
    ContinuousMap.ext fun x => e.symm_apply_eq.2 (he₂ x).symm
  have hf : θ.comap f = θ'.comap f := by
    refine (hgl.eq_glue rfl rfl (hgl.comap_left_comap_outEnd _)).trans
      (hgl.eq_glue ?_ ?_ (hgl.comap_left_comap_outEnd _)).symm
    · rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, e₁]
      exact h₁.symm
    · rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, e₂]
      exact h₂.symm
  have key : ∀ σ : PathTransport X.carrier G, (σ.comap f).comap ⟨e, e.continuous⟩ = σ := fun σ =>
    PathTransport.ext' fun p => σ.toFun_congr _ _ fun t => e.symm_apply_apply (p t)
  rw [← key θ, hf, key]

/-- The integral over the bundles on `A` with the restriction to `S` of a given bundle on `B`, of a
function of both bundles, depends on the gauge class of the bundle on `B` alone. -/
theorem bundleIntegral_restriction_gauge
    {F : PathTransport A.carrier G → PathTransport B.carrier G → ℂ}
    (hF : ∀ ρ σ (k : A.carrier → G) (l : B.carrier → G),
      ρ.comap (boundaryInclusion A) = σ.comap (boundaryInclusion B) →
      (∀ p, k (A.boundaryMap p) = l (B.boundaryMap p)) → F (ρ.gauge k) (σ.gauge l) = F ρ σ)
    (σ : PathTransport B.carrier G) (l : B.carrier → G) :
    bundleIntegral (range (boundaryInclusion A))
        {ρ | ρ.comap (boundaryInclusion A) = (σ.gauge l).comap (boundaryInclusion B)}
        (fun ρ => F ρ (σ.gauge l)) =
      bundleIntegral (range (boundaryInclusion A))
        {ρ | ρ.comap (boundaryInclusion A) = σ.comap (boundaryInclusion B)} fun ρ => F ρ σ := by
  have hinj : Injective (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1.injective
  let k : A.carrier → G := Function.extend (boundaryInclusion A) (l ∘ boundaryInclusion B) 1
  have hk : ∀ p, k (boundaryInclusion A p) = (l ∘ boundaryInclusion B) p :=
    fun p => hinj.extend_apply _ _ p
  rw [PathTransport.comap_gauge, bundleIntegral_comap_eq_gauge (boundaryInclusion A)
    (σ.comap (boundaryInclusion B)) (l ∘ boundaryInclusion B) k hk]
  · exact bundleIntegral_congr_of_mem _ _ fun ρ hρ => hF ρ σ k l hρ hk
  · intro ρ n hρ hn
    have h := hF ρ (σ.gauge l) n (fun _ => 1) (by rw [hρ, PathTransport.comap_gauge])
      fun p => hn _ ⟨p, rfl⟩
    rwa [PathTransport.gauge_one] at h

variable [Finite G]

/-- **The integral over the flat bundles on a union** of a function of the restrictions to the two
parts: the integral over the bundles on `S` of the double integral over the bundles on the parts
with this restriction to `S`. -/
theorem bundleIntegral_union (h : A.IsUnionAlong B a b X i j)
    (F : PathTransport A.carrier G → PathTransport B.carrier G → ℂ)
    (hF : ∀ ρ σ (k : A.carrier → G) (l : B.carrier → G),
      ρ.comap (boundaryInclusion A) = σ.comap (boundaryInclusion B) →
      (∀ p, k (A.boundaryMap p) = l (B.boundaryMap p)) → F (ρ.gauge k) (σ.gauge l) = F ρ σ) :
    bundleIntegral ∅ univ (fun ρ : PathTransport X.carrier G =>
        F (ρ.comap (unionLeft h)) (ρ.comap (unionRight h))) =
      bundleIntegral ∅ univ fun τ : PathTransport S.carrier G =>
        bundleIntegral (range (boundaryInclusion B)) {σ | σ.comap (boundaryInclusion B) = τ}
          fun σ => bundleIntegral (range (boundaryInclusion A))
            {ρ | ρ.comap (boundaryInclusion A) = τ} fun ρ => F ρ σ := by
  have ha := h.1
  have hb := h.2.1
  set W₁ := A.toBordism a ha with hW₁
  set W₂ := (B.toBordism b hb).reverse with hW₂
  set W := BordismB.glue W₁ W₂ with hW
  obtain ⟨j₁, j₂, hgl, e, he₁, he₂⟩ : ∃ j₁ j₂, ∃ _ : IsGluing W₁ W₂ W j₁ j₂,
      ∃ e : X.carrier ≃ₜ W.carrier, (∀ x, e (i x) = j₁ x) ∧ ∀ y, e (j y) = j₂ y :=
    exists_homeomorph_glue h
  have hA : W₁.outEnd = boundaryInclusion A := ContinuousMap.ext ha.2.2
  have hB : W₂.inEnd = boundaryInclusion B := ContinuousMap.ext hb.2.2
  have hout₂ : range W₂.outEnd = ∅ := range_eq_empty _
  have houtW : range W.outEnd = ∅ := range_eq_empty _
  have hpt : ∀ τ τ' : PathTransport (ClosedOrientedManifold.empty m).carrier G, τ = τ' :=
    fun τ τ' => PathTransport.ext' fun {x} {_} _ => (IsEmpty.false x).elim
  let τ₀ : PathTransport (ClosedOrientedManifold.empty m).carrier G :=
    ((PathTransport.trivial W.carrier G).comap W.outEnd)
  have hallW : {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ₀} = univ :=
    eq_univ_of_forall fun _ => hpt _ _
  have hall₂ : {ρ : PathTransport W₂.carrier G | ρ.comap W₂.outEnd = τ₀} = univ :=
    eq_univ_of_forall fun _ => hpt _ _
  let L : C(A.carrier, W.carrier) := ⟨j₁, hgl.1.1⟩
  let R : C(B.carrier, W.carrier) := ⟨j₂, hgl.1.2⟩
  have hLR : L.comp (boundaryInclusion A) = R.comp (boundaryInclusion B) :=
    ContinuousMap.ext fun p => (hgl.eq_iff _ _).2 ⟨p, (ha.2.2 p).symm, (hb.2.2 p).symm⟩
  have hres : ∀ ρ : PathTransport W.carrier G,
      (ρ.comap L).comap (boundaryInclusion A) = (ρ.comap R).comap (boundaryInclusion B) := by
    intro ρ
    rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, hLR]
  have hFW : ∀ (ρ : PathTransport W.carrier G) (k : W.carrier → G),
      F ((ρ.gauge k).comap L) ((ρ.gauge k).comap R) = F (ρ.comap L) (ρ.comap R) := fun ρ k => by
    rw [PathTransport.comap_gauge, PathTransport.comap_gauge]
    exact hF _ _ _ _ (hres ρ) fun p => congrArg k (DFunLike.congr_fun hLR p)
  have hstep : bundleIntegral ∅ univ (fun ρ : PathTransport X.carrier G =>
      F (ρ.comap (unionLeft h)) (ρ.comap (unionRight h))) =
      bundleIntegral ∅ univ fun ρ : PathTransport W.carrier G => F (ρ.comap L) (ρ.comap R) := by
    have key := bundleIntegral_comap_homeomorph e ∅ (univ : Set (PathTransport W.carrier G))
      (fun ρ => F (ρ.comap L) (ρ.comap R)) fun ρ k _ _ _ => hFW ρ k
    rw [← key, preimage_empty]
    refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
    have hL : (e.symm : C(W.carrier, X.carrier)).comp L = unionLeft h :=
      ContinuousMap.ext fun x => e.symm_apply_eq.2 (he₁ x).symm
    have hR : (e.symm : C(W.carrier, X.carrier)).comp R = unionRight h :=
      ContinuousMap.ext fun y => e.symm_apply_eq.2 (he₂ y).symm
    rw [← hL, ← hR]
    rfl
  rw [hstep]
  have hfub := hgl.bundleIntegral_eq_bundleIntegral_bundleIntegral τ₀ F fun ρ₁ ρ₂ k₁ k₂ h₁ _ h₂ _ =>
    hF ρ₁ ρ₂ k₁ k₂ (by rw [← hA, ← hB]; exact h₁) fun p => by
      have h₃ := h₂ p
      rw [hA, hB] at h₃
      exact h₃
  rw [houtW, hallW, hout₂, hall₂] at hfub
  refine hfub.trans ?_
  rw [hA, hB]
  change (bundleIntegral ∅ univ fun σ : PathTransport B.carrier G =>
    bundleIntegral (range (boundaryInclusion A)) {ρ : PathTransport A.carrier G |
      ρ.comap (boundaryInclusion A) = σ.comap (boundaryInclusion B)} fun ρ => F ρ σ) = _
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) B.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  refine (bundleIntegral_univ_eq_bundleIntegral_bundleIntegral
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) B.carrier)
    (boundaryInclusion B) B.isBoundary_boundaryMap.2.1.injective _
    fun σ l => bundleIntegral_restriction_gauge hF σ l).trans ?_
  refine bundleIntegral_congr_of_mem _ _ fun τ _ => bundleIntegral_congr_of_mem _ _ fun σ hσ => ?_
  rw [show σ.comap (boundaryInclusion B) = τ from hσ]

end Union

/-- A manifold bounded by `S` has finitely many classes of flat bundles with a given restriction to
`S`, for a finite group. -/
theorem finite_quotient_restriction [Finite G] (A : SigmaManifold S)
    (τ : PathTransport S.carrier G) :
    Finite (Quotient (gaugeSetoid (range (boundaryInclusion A))
      {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ})) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  exact finite_quotient_gaugeSetoid
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier)
    (boundaryInclusion A) τ _ fun _ hρ => hρ

end UniversalPairing
