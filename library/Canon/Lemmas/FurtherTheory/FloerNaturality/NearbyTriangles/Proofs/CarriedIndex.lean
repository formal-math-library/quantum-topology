/-
The index of triangles is kept by orientation preserving diffeomorphisms of the surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Divisors
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Exists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameTriangle

/-!
# The index of carried triangles

An orientation preserving diffeomorphism of surfaces, which need not be holomorphic, keeps the
indices of the classes of triangles of three systems of circles pointed at one point.

## Main results

* `isTriangleIndex_mapTriangleClass`: the index is kept.
* `isTriangleIndex_comp_iff`: triangles and their images under the maps of a trivialised family.
-/

open scoped Manifold ContDiff Topology
open FurtherProofs.DInvariant
open Set Function Metric FloerAnalysis HeegaardFloer SymmetricProductSpace
open FloerTheory.AbsoluteGrading
open FloerAnalysis.SymFamily (symmetricMap mapsTo_symmetricMap symmetricMap_mk)

noncomputable section

namespace FurtherTheory.FloerNaturality

section Triple

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **The index of triangles is kept** by an orientation preserving diffeomorphism of surfaces. -/
theorem isTriangleIndex_mapTriangleClass (hd : 0 < d) (hT : IsPointedTriple a b c z)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (hφ : IsOrientationPreservingOn φ univ)
    {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) :
    IsTriangleIndex (range ∘ fun k => φ ∘ a k) (range ∘ fun k => φ ∘ b k)
      (range ∘ fun k => φ ∘ c k) (mapTriangleClass (symmetricMap φ) (mapsTo_torus_carried φ a)
        (mapsTo_torus_carried φ b) (mapsTo_torus_carried φ c) ψ) μ := by
  obtain ⟨hS, hTa, hTb, hTc, hab, hac, hbc, htri⟩ := id hT
  have hsys : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g z → IsPointedSystem z g := fun hg =>
    ⟨hS, hg.1, hg.2.1, fun i h => hg.2.2.2 (mem_iUnion.2 ⟨i, h⟩), ⟨z, hg.2.2.2⟩, hg.2.2.1⟩
  obtain ⟨M, -, hM⟩ := exists_gradingModel d hd
  obtain ⟨e, s, u, he, hG, rfl, ha, hb, hc⟩ := M.exists_generalTriple (hsys hTa) (hsys hTb)
    (hsys hTc) (SmallTranslate.crosses_of_isTransversePair hab)
    (SmallTranslate.crosses_of_isTransversePair hbc)
    (SmallTranslate.crosses_of_isTransversePair hac) htri hM.exists_round
  have hoff : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g (e M.base) →
      ∀ k, e M.base ∉ (range ∘ g) k := fun hg k h => hg.2.2.2 (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity (hoff hTa) (hoff hTb) (hoff hTc) ψ
  have hback : ∀ {g : Fin d → Circle → S} {g' : Fin d → Circle → M.Surface},
      (∀ i, range (e ∘ g' i) = range (g i)) →
      MapsTo (symmetricMap e.symm) (torus (range ∘ g)) (torus (range ∘ g')) := fun {g g'} h =>
    mapsTo_symmetricMap e.symm fun k => by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨t, rfl⟩ := (h k).ge hp
      exact ⟨t, (e.symm_apply_apply _).symm⟩
  have h1 := hG.hasShiftedIndex_pull (hα := hback ha) (hβ := hback hb) (hγ := hback hc) e he hT ha
    hb hc (F := μ - 2 * n) ⟨μ, n, hμ, hn, rfl⟩
  have heφ : IsOrientationPreservingOn (e.trans φ) univ := fun p _ => by
    have h := mfderiv_comp p (φ.mdifferentiable (by simp) (e p)) (e.mdifferentiable (by simp) p)
    have h' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.trans φ) p : ℂ →L[ℝ] ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (e p) : ℂ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ) := h
    have hdet : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
      LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)
    rw [h']
    exact lt_of_lt_of_eq (mul_pos (hφ (e p) (mem_univ _)) (he p (mem_univ p))) (hdet _ _).symm
  obtain ⟨μ', n', hμ', hn', hF⟩ := hG.hasShiftedIndex_push (e.trans φ) heφ h1
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep ψ
  -- both classes are that of one triangle
  have hmap : ∀ q : SymmetricProductSpace S d,
      symmetricMap (e.trans φ) (symmetricMap e.symm q) = symmetricMap φ q := fun q => by
    obtain ⟨p, rfl⟩ := mk_surjective q
    rw [symmetricMap_mk, symmetricMap_mk, symmetricMap_mk]
    exact congrArg _ (funext fun k => congrArg φ (e.apply_symm_apply (p k)))
  have hrange : ∀ {g : Fin d → Circle → S} {g' : Fin d → Circle → M.Surface},
      (∀ i, range (e ∘ g' i) = range (g i)) →
      (range ∘ fun k => e.trans φ ∘ g' k) = range ∘ fun k => φ ∘ g k := fun h => funext fun i => by
    show range ((φ ∘ e) ∘ _) = range (φ ∘ _)
    rw [comp_assoc, range_comp, h, ← range_comp]
  have key : ∀ {A B C A' B' C' : Fin d → Set S'} {x y v x' y' v' : SymmetricProductSpace S' d}
      {w w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
      (hw : IsWhitneyTriangle (torus A) (torus B) (torus C) x y v w)
      (hw' : IsWhitneyTriangle (torus A') (torus B') (torus C') x' y' v' w'),
      A = A' → B = B' → C = C' → x = x' → y = y' → v = v' → w = w' →
      IsTriangleIndex A B C (Quot.mk _ ⟨w, hw⟩ : TriangleClass _ _ _ x y v) μ' →
      IsTriangleMultiplicity (φ (e M.base)) (Quot.mk _ ⟨w, hw⟩ :
        TriangleClass (torus A) (torus B) (torus C) x y v) n' →
      IsTriangleIndex A' B' C' (Quot.mk _ ⟨w', hw'⟩ : TriangleClass _ _ _ x' y' v') μ' ∧
        IsTriangleMultiplicity (φ (e M.base)) (Quot.mk _ ⟨w', hw'⟩ :
          TriangleClass (torus A') (torus B') (torus C') x' y' v') n' := by
    rintro A B C _ _ _ x y v _ _ _ w _ hw hw' rfl rfl rfl rfl rfl rfl rfl h h'
    exact ⟨h, h'⟩
  obtain ⟨hμ₁, hn₁⟩ := key (isWhitneyTriangle_map _ (mapsTo_torus_carried (e.trans φ) _)
      (mapsTo_torus_carried (e.trans φ) _) (mapsTo_torus_carried (e.trans φ) _)
      (isWhitneyTriangle_map _ (hback ha) (hback hb) (hback hc) hw))
    (isWhitneyTriangle_map (symmetricMap φ) (mapsTo_torus_carried φ a) (mapsTo_torus_carried φ b)
      (mapsTo_torus_carried φ c) hw) (hrange ha) (hrange hb) (hrange hc) (hmap x) (hmap y) (hmap v)
    (ContinuousMap.ext fun z => hmap (w z)) hμ' hn'
  have hoff' : ∀ {g : Fin d → Circle → S}, IsAttachingFamily g (e M.base) →
      ∀ k, φ (e M.base) ∉ (range ∘ fun k => φ ∘ g k) k := fun hg k ⟨t, ht⟩ =>
    hoff hg k ⟨t, φ.injective ht⟩
  obtain rfl := (existsUnique_isTriangleMultiplicity (hoff' hTa) (hoff' hTb) (hoff' hTc) _).unique
    hn₁ (isTriangleMultiplicity_mapTriangleClass (fun q => hφ q (mem_univ q))
      (hα := mapsTo_torus_carried φ a) (hβ := mapsTo_torus_carried φ b)
      (hγ := mapsTo_torus_carried φ c) hn)
  obtain rfl : μ = μ' := by linarith
  exact hμ₁

end Triple

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- With one basepoint three families of a multi-diagram form a pointed triple. -/
theorem isPointedTriple_curve (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) : IsPointedTriple (D.curve i) (D.curve j) (D.curve l) (D.w m) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hfam : ∀ i, IsAttachingFamily (D.curve i) (D.w m) := fun i => by
    refine ⟨D.curve_isSmoothEmbedding i, D.curve_disjoint i, ?_, D.w_notMem m i⟩
    refine isPreconnected_of_forall (D.w m) fun p hp => ?_
    obtain ⟨m', hm', -⟩ := D.component i p hp
    exact ⟨_, connectedComponentIn_subset _ _, Subsingleton.elim m' m ▸ hm',
      mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  have htr : ∀ i j, i ≠ j → IsTransversePair (D.curve i) (D.curve j) := fun i j h k l s t e =>
    SmallTranslate.crossingSign_ne_zero (D.transverse i j h k l s t e)
  refine ⟨?_, hfam i, hfam j, hfam l, htr i j hij, htr i l hil, htr j l hjl,
    eq_empty_of_forall_notMem ?_⟩
  · rw [show D.d = D.genus by have := D.d_add_one; omega]
    exact D.isOfType
  · rintro p ⟨⟨h0, h1⟩, h2⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h0
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h1
    obtain ⟨k'', hk''⟩ := mem_iUnion.1 h2
    exact (D.no_triple_point i j l hij hjl hil k k' k'').le ⟨⟨hk, hk'⟩, hk''⟩

variable {Δ : MultiAnalyticData D} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : P → Type} [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)]
  [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)
  (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {x y v : SymmetricProductSpace D.Surface D.d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

include hWV in
/-- **The index on `T a`.**  A Whitney triangle and its image under `Φ a` have the same index. -/
theorem isTriangleIndex_comp_iff (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
      (torus (range ∘ (diagramAt hF (hr ha)).curve j))
      (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)
      (((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u)) (μ : ℤ) :
    IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
        (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
        (Quot.mk _ ⟨_, hu'⟩ : TriangleClass _ _ _ (Φ a x) (Φ a y) (Φ a v)) μ ↔
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass _ _ _ x y v) μ := by
  have m : Fin D.k := Fin.cast hk.symm 0
  have hT := isPointedTriple_curve hk m hij hjl hil
  have hT' := isPointedTriple_curve (D := diagramAt hF (hr ha)) hk m hij hjl hil
  have hex : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      {a b c : Fin D.d → Circle → S} {z : S} (_ : IsPointedTriple a b c z)
      {x y v : SymmetricProductSpace S D.d}
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v),
      ∃! μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ := fun hT x y v ψ =>
    Polygon.existsUnique_isTriangleIndex
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
      (SmallTranslate.crosses_of_isTransversePair hT.2.2.2.2.1)
      (SmallTranslate.crosses_of_isTransversePair hT.2.2.2.2.2.2.1)
      (SmallTranslate.crosses_of_isTransversePair hT.2.2.2.2.2.1) ψ
  have H := homotopicWith_comp hF hWV hr ha (ContinuousMap.HomotopicWith.refl u hu)
  have hw : IsWhitneyTriangle (torus (range ∘ (diagramAt hF (hr ha)).curve i))
      (torus (range ∘ (diagramAt hF (hr ha)).curve j))
      (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)
      ((symmetricMap (h a)).comp u) := by simpa using H.some.prop 0
  have hpush : ∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass _ _ _ x y v) μ →
      IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
        (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
        (Quot.mk _ ⟨_, hu'⟩ : TriangleClass _ _ _ (Φ a x) (Φ a y) (Φ a v)) μ := fun μ hμ => by
    rw [← show (Quot.mk _ ⟨_, hw⟩ : TriangleClass _ _ _ (Φ a x) (Φ a y) (Φ a v)) =
      Quot.mk _ ⟨_, hu'⟩ from Quot.sound H]
    have h1 := isTriangleIndex_mapTriangleClass D.d_pos hT (h a)
      (hF.isOrientationPreservingOn (hr ha) Δ.data_conditions.2.2.2) hμ
    have key : ∀ {x' y' v' : SymmetricProductSpace (T a) D.d} (hw' : IsWhitneyTriangle
        (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) x' y' v' ((symmetricMap (h a)).comp u)),
        IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
          (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
          (Quot.mk _ ⟨_, hw'⟩ : TriangleClass _ _ _ x' y' v') μ →
        IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
          (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l)
          (Quot.mk _ ⟨_, hw⟩ : TriangleClass _ _ _ (Φ a x) (Φ a y) (Φ a v)) μ :=
      fun {x' y' v'} hw' h => by
        obtain rfl := (hw'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hw.1 _ rfl)
        obtain rfl := (hw'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hw.2.1 _ rfl)
        obtain rfl := (hw'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hw.2.2.1 _ rfl)
        exact h
    exact key _ h1
  obtain ⟨μ₀, hμ₀, -⟩ := hex hT (Quot.mk _ ⟨u, hu⟩)
  exact ⟨fun hμ => (hex hT' _).unique (hpush μ₀ hμ₀) hμ ▸ hμ₀, hpush μ⟩

end FurtherTheory.FloerNaturality
