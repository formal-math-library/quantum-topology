/-
Induced systems of orientations count on a decomposed diagram what the system counts.
-/
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsNear
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.MatchedPolygons
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.PolygonSigns
import Canon.Sutured.Floer.InducedOrientation

/-!
# The counts of induced systems

On a nice picture of an admissible adapted diagram the projection of the decomposed surface is one
to one on the points of every holomorphic disk that counts, and carries it to a disk that counts.
So a system of orientations of the decomposed diagram induced by one of the diagram has, near the
complex structure, the same signed counts between corresponding generators.

## Main results

* `FurtherNotions.InducedSystem.exists_image_disc`: the image of a disk.
* `FurtherNotions.InducedSystem.exists_compact_injOn_disc`: the projection is one to one on a disk.
* `FurtherNotions.InducedSystem.exists_common_counts`: the counts of all induced systems.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Cells Sutured SymmetricProductSpace
open _root_.Sutured.BalancedDiagram
open FarFloer FarFloer.Sutured

noncomputable section

namespace FurtherNotions.InducedSystem

/-- **The image of a disk** under a local biholomorphism that is one to one on a compact set with
the points of the disk and the support of its domain: its domain is the sum over the fibres. -/
theorem exists_image_disc {S' S : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d' d : ℕ} (hd : d' = d) {π : S' → S} (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π)
    {a' b' : Fin d' → Set S'} {a b : Fin d → Set S}
    (ha : ∀ k, π '' a' k ⊆ a (Fin.cast hd k)) (hb : ∀ k, π '' b' k ⊆ b (Fin.cast hd k))
    {x' y' : SymmetricProductSpace S' d'} {x y : SymmetricProductSpace S d}
    (hx : points x = (points x').map π) (hy : points y = (points y').map π)
    {φ' : WhitneyClass (torus a') (torus b') x' y'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath (d := d') _) (torus a')
      (torus b') x' y' φ') {K : Set S'} (hK : IsCompact K) (hinj : InjOn π K)
    (huK : ∀ z, ∀ p ∈ points (u z), p ∈ K) {f : S' → ℤ} (hf : IsDomain a' b' φ' f)
    (hfK : ∀ q, f q ≠ 0 → q ∈ K) :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (φ : WhitneyClass (torus a) (torus b) x y),
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) _) (torus a) (torus b) x y φ ∧
      (∀ z, points (v z) = (points (u z)).map π) ∧ IsDomain a b φ (Sheet.fibreSum π f) := by
  obtain ⟨E, hKE, -, rfl, hE, hEs⟩ :=
    exists_piece isOpen_univ (fun p => hπ p.1) hK (subset_univ K) hinj
  obtain ⟨v, φ, hv, hpts, hdom⟩ := exists_pushed_disc_cast hd hE hEs
    (fun k p hp _ => ha k ⟨p, hp, rfl⟩) (fun k p hp _ => hb k ⟨p, hp, rfl⟩) hx hy hu
    (fun z p hp => hKE (huK z p hp)) hf
  obtain ⟨F, hF⟩ := exists_isDomain φ
  refine ⟨v, φ, hv, hpts, hF.congr fun q hq => (hdom F hF hq).trans ?_⟩
  by_cases hqE : q ∈ E.target
  · rw [indicator_of_mem hqE]
    refine Eq.symm ((finsum_mem_inter_support_eq' _ _ {E.symm q} fun w hw => ?_).trans
      finsum_mem_singleton)
    refine ⟨fun hwq => E.injOn (hKE (hfK w hw)) (E.map_target hqE)
      (Eq.trans hwq (E.right_inv hqE).symm), fun hwq => ?_⟩
    rw [mem_singleton_iff.1 hwq]
    exact E.right_inv hqE
  · rw [indicator_of_notMem hqE]
    refine (Sheet.fibreSum_eq_zero fun w hw => by_contra fun hne => hqE ?_).symm
    exact hw ▸ E.map_source (hKE (hfK w hne))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  (e : D'.Surface ≃ₜ C.Decomposed) (N : D.NicePicture C)
  (hε : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ e)) (ha : D.IsAdaptedTo C S)
  {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
  {α β : D.Generator} {a b : D'.Generator} {a₀ b₀ : SymmetricProductSpace D'.Surface D.size}
  (hα : ∀ p ∈ points α.1, p ∉ C.region) (hβ : ∀ p ∈ points β.1, p ∉ C.region)
  (hpa : points a₀ = points a.1) (hpb : points b₀ = points b.1)
  (hαa : points α.1 = (points a.1).map fun p => C.proj (e p))
  (hβb : points β.1 = (points b.1).map fun p => C.proj (e p)) (h' : 0 < D'.size)

include N hε ha hel heu

include hα hβ hpa hpb hαa hβb h' in
omit [Nonempty D.Surface] in
/-- **The projection is one to one on the points of a counted disk**: they lie with the support of
its domain of index one in a compact set where it is. -/
theorem exists_compact_injOn_disc
    {φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) a.1 b.1}
    (hφ' : D'.IsCounted a b φ') {u : C(closedBall (0 : ℂ) 1, D'.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D'.size → ℂ) (complexStructurePath (d := D'.size) _)
      (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) a.1 b.1 φ') :
    ∃ f ∈ (decPair e N hε ha).indexOneDomains a₀ b₀,
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ' f ∧
      ∃ K : Set D'.Surface, IsCompact K ∧ InjOn (fun p => C.proj (e p)) K ∧
        (∀ z, ∀ p ∈ points (u z), p ∈ K) ∧ ∀ q, f q ≠ 0 → q ∈ K := by
  have : T2Space D'.Surface := D'.t2Space_surface
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  obtain ⟨hl', hu'⟩ := range_eq_decomposedPair e N hε ha hel heu
  have hout' := proj_notMem_closure_of_outer e N hα hβ hpa hpb hαa hβb
  have hsep' := N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper
  obtain ⟨f, hf, hφf, hpts⟩ := exists_mem_indexOneDomains_of_disc hl' hu' hpa hpb hout' hedge
    (Or.inl hsep') hfree h' hφ' hu
  obtain ⟨K, hK, hends, hsupp, hinj⟩ := exists_compact_injOn (mem_tori_of_points_eq hl' hu' hpa)
    (mem_tori_of_points_eq hl' hu' hpb) hout' hedge (Or.inl hsep') hfree hf.2
  refine ⟨f, hf, hφf, K, hK, fun p hp q hq h => hinj hp hq (congrArg N.inclusion h),
    fun z p hp => ?_, fun q hq => ?_⟩
  · rcases hpts z p hp with hcl | hm
    · exact closure_minimal (fun q hq => hsupp q hq.1 hq.2) hK.isClosed hcl
    · exact hends p (Or.inl (hpa ▸ hm))
  · refine hsupp q (by_contra fun hqo => hq ?_) hq
    rw [hf.1, indicator_of_notMem hqo]

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  (Φ : D'.Generator ≃ ↥(outerGenerators S D))
  (hΦ : ∀ a, points (Φ a).1.1 = (points a.1).map fun p => C.proj (e p))

include hΦ in
/-- On a nice picture the induced systems have the counts that the system has near the complex
structure. -/
theorem exists_common_counts_of_nicePicture (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : 0 < D.size) (or : T.Orientations) :
    ∃ c : D'.Generator → D'.Generator → ℤ,
      (∀ (P : T.Path → Prop) (R : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct → Prop),
        T.HoldsForGenericPath P → (∀ᶠ Q in 𝓝[{Q | IsNearlySymmetricPathFor
          SymmetricProductSpace.mk T.nearDiagonal T.metric Q}] complexStructurePath (d := D.size)
            D.SymProduct, R Q) → ∃ J Q, EqOn J.1 Q (Icc 0 1) ∧ P J ∧ R Q ∧ ∀ a b,
        or.signedCount J.1 (Φ a).1 (Φ b).1 (D.IsCounted (Φ a).1 (Φ b).1) = c a b) ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        IsInducedOrientation (fun p => C.proj (e p)) or or' →
        ∀ P : T'.Path → Prop, T'.HoldsForGenericPath P → ∃ J, P J ∧ ∀ a b,
          or'.signedCount J.1 a b (D'.IsCounted a b) = c a b := by
  classical
  have h' : 0 < D'.size := hd.symm ▸ h
  obtain ⟨hedge, hfree⟩ := freeEdge_facts N ha
  obtain ⟨hl', hu'⟩ := range_eq_decomposedPair e N hε ha hel heu
  have hsep' := N.sep_decomposedPair e hε ha.disjoint_lower ha.disjoint_upper
  obtain ⟨Ψ₀, hΨ₀, -⟩ := FloerAnalysis.exists_equiv_indexOneDomains (S := D'.Surface) hd hl' hu'
  have hα : ∀ a, ∀ p ∈ points (Φ a).1.1, p ∉ C.region := fun a =>
    (mem_outerGenerators_iff_forall ha _).1 (Φ a).2
  have hout' := fun a b => proj_notMem_closure_of_outer e N (hα a) (hα b) (hΨ₀ a) (hΨ₀ b) (hΦ a)
    (hΦ b)
  have hout : ∀ a b p, p ∈ points (Φ a).1.1 ∨ p ∈ points (Φ b).1.1 →
      N.surfacePair.proj p ∉ closure (N.inclusion '' C.region) := fun a b p hp hc =>
    hp.elim (fun hp => hα a p hp (N.mem_bounded_iff.1 hc))
      fun hp => hα b p hp (N.mem_bounded_iff.1 hc)
  have : Finite D'.Generator := finite_generator
  obtain ⟨Q, hQ, hσ⟩ := exists_polygonSigns (E := D) (L := N.surfacePair) (hd := rfl) (fun _ => rfl)
    (fun _ => rfl) hedge (Or.inr N.injective_surfacePair) hfree hD h or
  choose σ hc hs using fun a b => hσ (Φ a).1 (Φ b).1 (Φ a).1.1 (Φ b).1.1 rfl rfl (hout a b)
  refine ⟨fun a b => ∑ᶠ f ∈ N.surfacePair.indexOneDomains (Φ a).1.1 (Φ b).1.1, σ a b f,
    fun P R hP hR => ?_, fun T' or' hind P hP => ?_⟩
  · obtain ⟨J, L, hJL, ⟨hPJ, hQJ⟩, hRL, hL⟩ := (hP.and hQ).exists_near
      (hR.and (eventually_all.2 fun ab : D'.Generator × D'.Generator => hc ab.1 ab.2))
    exact ⟨J, L, hJL, hPJ, hRL, fun a b => hL (a, b) J hJL hQJ⟩
  obtain ⟨Q', hQ', hσ'⟩ := exists_polygonSigns hl' hu' hedge (Or.inl hsep') hfree hD' h' or'
  choose σ' hc' hs' using fun a b => hσ' a b (Ψ₀ a).1 (Ψ₀ b).1 (hΨ₀ a) (hΨ₀ b) (hout' a b)
  obtain ⟨J, R, hJR, ⟨hPJ, hQJ⟩, hR⟩ := (hP.and hQ').exists_near
    (eventually_all.2 fun ab : D'.Generator × D'.Generator => hc' ab.1 ab.2)
  refine ⟨J, hPJ, fun a b => (hR (a, b) J hJR hQJ).trans ?_⟩
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_bijOn_indexOneDomains e N hε ha (hα a) (hα b) (hΨ₀ a) (hΨ₀ b)
    (hΦ a) (hΦ b) (Ψ₀ a).2 (Ψ₀ b).2
  refine finsum_mem_eq_of_bijOn Ψ hΨ fun f hf => ?_
  -- the disk of the domain and its image
  obtain ⟨φ', u, hφ', hφf, hu⟩ := exists_disc_of_mem_indexOneDomains hl' hu' (hΨ₀ a) (hΨ₀ b)
    (hout' a b) hedge (Or.inl hsep') hfree h' hf
  obtain ⟨f₁, hf₁, hφf₁, K, hK, hinj, huK, hfK⟩ := exists_compact_injOn_disc e N hε ha hel heu
    (hα a) (hα b) (hΨ₀ a) (hΨ₀ b) (hΦ a) (hΦ b) h' hφ' hu
  obtain ⟨-, -, hoff'⟩ := union_eq_circleSet hl' hu'
  obtain rfl : f₁ = f := by
    rw [hf₁.1, hf.1]
    exact indicator_congr fun q hq => hφf₁.eqOn hφf (hoff' ▸ hq)
  obtain ⟨v, φ, hv, hvu, hφ⟩ := exists_image_disc hd hε (a := range ∘ D.lower)
    (b := range ∘ D.upper) (proj_image_lower e hel) (proj_image_upper e heu) (hΦ a) (hΦ b) hu hK
    hinj huK hφf hfK
  exact Orientation.hasDiskSign_unique or
    (hind _ _ _ _ φ φ' ((hφ'.1 1).2 rfl) v hv u hu hvu _ (hs' a b f₁ hf φ' u hφf hu))
    (hs a b (Ψ f₁) (hΨ.mapsTo hf) φ v (hφ.congr fun q hq => (hΨf f₁ hf q hq).symm) hv)

omit N hε in
include ha hel heu hΦ in
/-- **Common counts.**  The systems of the decomposed diagram induced by a system of the diagram
have, at some paths with given generic properties, the same signed counts, and the system has them
between the outer generators at such paths near the complex structure. -/
theorem exists_common_counts (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (or : T.Orientations) :
    ∃ c : D'.Generator → D'.Generator → ℤ,
      (∀ (P : T.Path → Prop) (R : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct → Prop),
        T.HoldsForGenericPath P → (∀ᶠ Q in 𝓝[{Q | IsNearlySymmetricPathFor
          SymmetricProductSpace.mk T.nearDiagonal T.metric Q}] complexStructurePath (d := D.size)
            D.SymProduct, R Q) → ∃ J Q, EqOn J.1 Q (Icc 0 1) ∧ P J ∧ R Q ∧ ∀ a b,
        or.signedCount J.1 (Φ a).1 (Φ b).1 (D.IsCounted (Φ a).1 (Φ b).1) = c a b) ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        IsInducedOrientation (fun p => C.proj (e p)) or or' →
        ∀ P : T'.Path → Prop, T'.HoldsForGenericPath P → ∃ J, P J ∧ ∀ a b,
          or'.signedCount J.1 a b (D'.IsCounted a b) = c a b := by
  by_cases hcase : Nonempty D.Generator ∧ 0 < D.size
  · obtain ⟨N⟩ := hpic hcase.1
    exact exists_common_counts_of_nicePicture e N (isLocalDiffeomorph_proj_comp e he) ha hel heu Φ
      hΦ hD hD' hcase.2 or
  refine ⟨0, fun P R hP hR => ?_, fun T' or' _ P hP => ?_⟩
  · obtain ⟨J, L, hJL, hJ, hRL⟩ := hP.exists_near hR
    refine ⟨J, L, hJL, hJ, hRL, fun a b => finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_⟩
    exact D.not_isCounted_of_size_eq_zero
      (Nat.eq_zero_of_not_pos fun h => hcase ⟨⟨(Φ a).1⟩, h⟩) _ _ φ
  · obtain ⟨J, -, -, hJ, -⟩ :=
      hP.exists_near (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
    refine ⟨J, hJ, fun a b => finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_⟩
    exact D'.not_isCounted_of_size_eq_zero
      (hd.trans (Nat.eq_zero_of_not_pos fun h => hcase ⟨⟨(Φ a).1⟩, h⟩)) _ _ φ

end FurtherNotions.InducedSystem

end
