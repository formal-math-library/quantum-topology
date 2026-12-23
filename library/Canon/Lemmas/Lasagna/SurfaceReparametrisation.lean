/-
The surfaces of lasagna fillings are embedded surfaces up to reparametrisation.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Framed surfaces up to reparametrisation

A `Lasagna.Surface` consists of four sets that come from a smooth embedding of a compact oriented
surface with a field along it.  Two such embeddings give the same four sets exactly when an
orientation-preserving diffeomorphism carries the one to the other, together with the fields.

## Main results

* `Lasagna.Surface.eq_iff_exists_diffeomorph`: when two embedded surfaces are the same surface.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace Lasagna.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [CompactSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']

/-- A linear equivalence carries an orientation to another one exactly when it carries a positive
basis to a positive one. -/
private theorem reindex_map_eq_iff {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {n m m' : ℕ} (hm : m = n) (hm' : m' = n) (hmm : m = m') {b : Basis (Fin n) ℝ V}
    {b' : Basis (Fin n) ℝ V'} (A : V ≃ₗ[ℝ] V') (hA : ∀ i, b' i = A (b i))
    {o : _root_.Orientation ℝ V (Fin m)} {o' : _root_.Orientation ℝ V' (Fin m')}
    (hb : b.orientation = _root_.Orientation.reindex ℝ V (finCongr hm) o) :
    _root_.Orientation.reindex ℝ V' (finCongr hmm) (_root_.Orientation.map (Fin m) A o) = o' ↔
      b'.orientation = _root_.Orientation.reindex ℝ V' (finCongr hm') o' := by
  subst hm
  subst hmm
  obtain rfl : b' = b.map A := Basis.eq_of_apply_eq fun i => by simp [hA]
  simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply] at hb ⊢
  rw [← hb, Basis.orientation_map]

omit [CompactSpace S] [CompactSpace S'] in
/-- A diffeomorphism of oriented surfaces preserves orientation at a point exactly when it carries
a given positive basis of the tangent plane to a positive one. -/
private theorem preservesAt_iff {oS : Manifold.Orientation (𝓡∂ 2) S}
    {oS' : Manifold.Orientation (𝓡∂ 2) S'} (g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') {s : S}
    {b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)}
    (hb : b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s))
    {b' : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (g s))}
    (hb' : ∀ i, b' i = mfderiv (𝓡∂ 2) (𝓡∂ 2) g s (b i)) :
    oS.PreservesAt oS' g s ↔
      b'.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (g s))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun (g s)) := by
  have key : ∀ A : TangentSpace (𝓡∂ 2) s ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) (g s),
      (∀ v, A v = mfderiv (𝓡∂ 2) (𝓡∂ 2) g s v) → _ := fun A hA =>
    reindex_map_eq_iff finrank_euclideanSpace_fin finrank_euclideanSpace_fin A.finrank_eq
      (b := b) (b' := b') (o' := oS'.toFun (g s)) A (fun i => (hb' i).trans (hA _).symm) hb
  exact ⟨fun ⟨A, hA, h⟩ => (key A hA).1 h, fun h =>
    ⟨(g.mfderivToContinuousLinearEquiv (by simp) s).toLinearEquiv, fun v => rfl,
      (key _ fun v => rfl).2 h⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] [CompactSpace S] [CompactSpace S']
  [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- The tangent vectors of an embedded surface after a reparametrisation. -/
private theorem mk_mfderiv_eq {ι : S → W} {ι' : S' → W} (hι' : ContMDiff (𝓡∂ 2) I ∞ ι')
    (g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (hg : ι' ∘ g = ι) (s : S) (v : TangentSpace (𝓡∂ 2) s) :
    (⟨ι s, mfderiv (𝓡∂ 2) I ι s v⟩ : TangentBundle I W) =
      ⟨ι' (g s), mfderiv (𝓡∂ 2) I ι' (g s) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g s v)⟩ := by
  subst hg
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
    (⟨ι' (g s), L v⟩ : TangentBundle I W)) (mfderiv_comp s
      (hι'.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) s))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] [CompactSpace S] [CompactSpace S'] in
/-- A reparametrisation that preserves orientation keeps the positive bases of the tangent
planes. -/
private theorem frames_subset {oS : Manifold.Orientation (𝓡∂ 2) S}
    {oS' : Manifold.Orientation (𝓡∂ 2) S'} {ι : S → W} {ι' : S' → W}
    (hι' : ContMDiff (𝓡∂ 2) I ∞ ι') (g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (ho : oS.Preserves oS' g)
    (hg : ι' ∘ g = ι) :
    {p : TangentBundle I W × TangentBundle I W |
      ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
        p = (⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 1)⟩)} ⊆
    {p | ∃ (s : S') (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS'.toFun s) ∧
        p = (⟨ι' s, mfderiv (𝓡∂ 2) I ι' s (b 0)⟩, ⟨ι' s, mfderiv (𝓡∂ 2) I ι' s (b 1)⟩)} := by
  rintro _ ⟨s, b, hb, rfl⟩
  let A := (g.mfderivToContinuousLinearEquiv (by simp) s).toLinearEquiv
  exact ⟨g s, b.map A, (preservesAt_iff g hb fun i => Basis.map_apply b A i).1 (ho s),
    Prod.ext (mk_mfderiv_eq hι' g hg s (b 0)) (mk_mfderiv_eq hι' g hg s (b 1))⟩

/-- **A surface is an embedded surface up to reparametrisation.**  Let `T` and `T'` be given by two
compact oriented surfaces `S` and `S'` with boundary, smoothly embedded in `W` by `ι` and `ι'`, and
by smooth fields `ν` and `ν'` along them that are nowhere tangent to them.  Then `T = T'` exactly
when some orientation-preserving diffeomorphism of `S` to `S'` carries `ι` to `ι'` and `ν` to
`ν'`. -/
theorem eq_iff_exists_diffeomorph {T T' : Surface I W}
    {oS : Manifold.Orientation (𝓡∂ 2) S} {ι : S → W} {ν : S → TangentBundle I W}
    (hι : ContMDiff (𝓡∂ 2) I ∞ ι) (hinj : Injective ι)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) I ι s)) (hν : ∀ s, (ν s).proj = ι s)
    (hT : T.carrier = range ι ∧ T.boundary = ι '' (𝓡∂ 2).boundary S ∧
      T.frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (@finrank_euclideanSpace_fin ℝ _ 2)) (oS.toFun s) ∧
        p = (⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 1)⟩)} ∧
      T.normal = range ν)
    {oS' : Manifold.Orientation (𝓡∂ 2) S'} {ι' : S' → W} {ν' : S' → TangentBundle I W}
    (hι' : ContMDiff (𝓡∂ 2) I ∞ ι') (hinj' : Injective ι')
    (hd' : ∀ s, Injective (mfderiv (𝓡∂ 2) I ι' s)) (hν' : ∀ s, (ν' s).proj = ι' s)
    (hT' : T'.carrier = range ι' ∧ T'.boundary = ι' '' (𝓡∂ 2).boundary S' ∧
      T'.frames = {p | ∃ (s : S') (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (@finrank_euclideanSpace_fin ℝ _ 2)) (oS'.toFun s) ∧
        p = (⟨ι' s, mfderiv (𝓡∂ 2) I ι' s (b 0)⟩, ⟨ι' s, mfderiv (𝓡∂ 2) I ι' s (b 1)⟩)} ∧
      T'.normal = range ν') :
    T = T' ↔ ∃ g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', oS.Preserves oS' g ∧ ι' ∘ g = ι ∧ ν' ∘ g = ν := by
  obtain ⟨hc, hb, hf, hn⟩ := hT
  obtain ⟨hc', hb', hf', hn'⟩ := hT'
  constructor
  · rintro rfl
    obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_comp_eq hι hinj hd hι' hinj' hd'
      (Diffeomorph.refl I W ∞) (by simp [← hc, ← hc'])
    replace hg : ι' ∘ g = ι := funext hg
    refine ⟨g, fun s => ?_, hg, funext fun s => ?_⟩
    · have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
      let o := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s)
      have hcard : Fintype.card (Fin 2) = finrank ℝ (TangentSpace (𝓡∂ 2) s) :=
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
      let b := o.someBasis hcard
      have hb₀ : b.orientation = o := o.someBasis_orientation hcard
      obtain ⟨s', b', hb', hp⟩ := (Set.ext_iff.1 (hf.symm.trans hf') _).1 ⟨s, b, hb₀, rfl⟩
      obtain rfl : g s = s' := hinj' ((congrFun hg s).trans
        (congrArg (fun q : TangentBundle I W × TangentBundle I W => q.1.proj) hp))
      refine (preservesAt_iff g hb₀ fun i => hd' (g s) ?_).2 hb'
      have h := Prod.ext_iff.1 hp
      fin_cases i
      · exact Bundle.TotalSpace.mk_inj.1 (h.1.symm.trans (mk_mfderiv_eq hι' g hg s (b 0)))
      · exact Bundle.TotalSpace.mk_inj.1 (h.2.symm.trans (mk_mfderiv_eq hι' g hg s (b 1)))
    · obtain ⟨s', hs'⟩ : ν s ∈ range ν' := hn'.symm.trans hn ▸ mem_range_self s
      obtain rfl : s' = g s := hinj' (by rw [← hν', hs', hν, ← hg, comp_apply])
      exact hs'
  · rintro ⟨g, ho, hg, hgν⟩
    have hsurj : Surjective g := g.surjective
    refine Surface.ext ?_ ?_ ?_ ?_
    · rw [hc, hc', ← hg, hsurj.range_comp]
    · rw [hb, hb', ← hg, image_comp, ← g.isLocalDiffeomorph.preimage_boundary (by simp),
        image_preimage_eq _ hsurj]
    · rw [hf, hf']
      exact (frames_subset hι' g ho hg).antisymm
        (frames_subset hι g.symm ho.diffeomorph_symm (by rw [← hg]; funext s; simp))
    · rw [hn, hn', ← hgν, hsurj.range_comp]

end Lasagna.Surface
