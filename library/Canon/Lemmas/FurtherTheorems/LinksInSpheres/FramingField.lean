/-
The framings of links and surfaces as smooth fields along maps.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lasagna.Filling
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionLift
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings as fields along maps

A smooth map that runs in an embedded compact manifold near a point lifts to this manifold there.
So the framing of a link or a surface is a smooth field along every smooth map that runs in it.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_contMDiffAt_lift`: the lift.
* `FurtherTheorems.LinksInSpheres.exists_framing_along`,
  `FurtherTheorems.LinksInSpheres.exists_normal_along`: the framing of a link or a surface along a map.
* `FurtherTheorems.LinksInSpheres.exists_surface_of_forall_along`: framings of surfaces from fields
  along maps.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  [IsManifold I ∞ T] {q₀ : T}

/-- A smooth map that runs in an embedded compact manifold near a point lifts to this manifold
there. -/
theorem exists_contMDiffAt_lift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I' ∞ S] [CompactSpace S]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ V G} {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    [ChartedSpace G Q] [IsManifold J ∞ Q] {j : S → Q} {g : T → Q} (hj : ContMDiff I' J ∞ j)
    (hi : Injective j) (hd : ∀ x, Injective (mfderiv I' J j x))
    (h : ∀ᶠ q in 𝓝 q₀, ContMDiffAt I J ∞ g q ∧ g q ∈ range j) :
    ∃ Φ : T → S, ContMDiffAt I I' ∞ Φ q₀ ∧ ∀ᶠ q in 𝓝 q₀, j (Φ q) = g q := by
  obtain ⟨-, x₀, -⟩ := h.self_of_nhds
  have : Nonempty S := ⟨x₀⟩
  let O : TopologicalSpace.Opens T :=
    ⟨interior {q | ContMDiffAt I J ∞ g q ∧ g q ∈ range j}, isOpen_interior⟩
  have hO : q₀ ∈ O := mem_interior_iff_mem_nhds.2 h
  have hmem : ∀ q : O, ContMDiffAt I J ∞ g q ∧ g q ∈ range j := fun q =>
    interior_subset (s := {q | ContMDiffAt I J ∞ g q ∧ g q ∈ range j}) q.2
  have hΦ : ∀ q : O, j (invFun j (g q)) = g q := fun q => invFun_eq (hmem q).2
  have hg : ContMDiff I J ∞ fun q : O => g q := fun q => contMDiffAt_subtype_iff.2 (hmem q).1
  have hc : Continuous fun q : O => invFun j (g q) :=
    (hj.continuous.isClosedEmbedding hi).isEmbedding.continuous_iff.2
      (hg.continuous.congr fun q => (hΦ q).symm)
  refine ⟨fun q => invFun j (g q), (contMDiffAt_subtype_iff (x := (⟨q₀, hO⟩ : O))).1
    (contMDiff_of_immersion_comp hj hd hg hc hΦ _), ?_⟩
  filter_upwards [O.2.mem_nhds hO] with q hq using hΦ ⟨q, hq⟩

/-- The framing of a link has one vector at each point, off the direction of the link. -/
theorem eq_and_exists_of_mem_framing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {K : OrientedFramedLink J N} {p : TangentBundle J N}
    (hp : p ∈ K.framing) : (∀ p' ∈ K.framing, p'.proj = p.proj → p' = p) ∧
      ∃ v : TangentSpace J p.proj, (⟨p.proj, v⟩ : TangentBundle J N) ∈ K.tangents ∧
        ∀ c : ℝ, p.2 ≠ c • v := by
  obtain ⟨n, L, ν, -, hper, hproj, hoff, htan, hfr⟩ := K.exists_parametrization'
  rw [hfr, htan]
  obtain ⟨i, t, rfl⟩ := hfr.le hp
  refine ⟨?_, ?_⟩
  · rintro - ⟨j, s, rfl⟩ h
    rw [hproj, hproj] at h
    obtain ⟨rfl, k, hk⟩ := L.injective h
    rw [← sub_add_cancel s t, hk, add_comm]
    exact (hper j).int_mul k t
  · have key : ∀ p : TangentBundle J N, p.proj = L i t →
        (∀ c : ℝ, p ≠ ⟨L i t, c • mfderiv 𝓘(ℝ, ℝ) J (L i) t (1 : ℝ)⟩) →
        ∃ v : TangentSpace J p.proj, (⟨p.proj, v⟩ : TangentBundle J N) ∈
          {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) J (L i) t (1 : ℝ)⟩} ∧
          ∀ c : ℝ, p.2 ≠ c • v := by
      rintro ⟨x, n⟩ rfl h
      exact ⟨mfderiv 𝓘(ℝ, ℝ) J (L i) t (1 : ℝ), ⟨i, t, 1, one_pos, by rw [one_smul]⟩,
        fun c hc => h c (congrArg _ hc)⟩
    exact key _ (hproj i t) (hoff i t)

/-- The framing of a link is a smooth field along every smooth map that runs in the link. -/
theorem exists_framing_along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (K : OrientedFramedLink J N) {y : T → N}
    (h : ∀ᶠ q in 𝓝 q₀, ContMDiffAt I J ∞ y q ∧ y q ∈ K.carrier) :
    ∃ Ψ : T → TangentBundle J N, ContMDiffAt I J.tangent ∞ Ψ q₀ ∧
      ∀ᶠ q in 𝓝 q₀, Ψ q ∈ K.framing ∧ (Ψ q).proj = y q := by
  obtain ⟨n, L, ν, hν, hper, hproj, -, htan, hfr⟩ := K.exists_parametrization'
  have := L.t2Space
  have hcar : ∀ x, x ∈ K.carrier ↔ ∃ i t, L i t = x := fun x => by
    rw [OrientedFramedLink.carrier, htan]
    constructor
    · rintro ⟨-, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  obtain ⟨i, t₀, ht₀⟩ := (hcar _).1 h.self_of_nhds.2
  -- near the point the map runs in one component
  have hcl : IsClosed (⋃ k ∈ {k : Fin n | k ≠ i}, range (L k)) :=
    (toFinite _).isClosed_biUnion fun k _ => (L.isCompact_range_component k).isClosed
  have hev : ∀ᶠ q in 𝓝 q₀, ContMDiffAt I J ∞ y q ∧ y q ∈ range (circleDescent (L i)) := by
    filter_upwards [h, h.self_of_nhds.1.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds
      (show y q₀ ∈ _ by
        rw [← ht₀]
        rintro h
        obtain ⟨k, hk, s, hs⟩ := mem_iUnion₂.1 h
        exact hk (L.injective hs).1))] with q hq hq'
    refine ⟨hq.1, ?_⟩
    rw [range_circleDescent (L.periodic i)]
    obtain ⟨k, t, ht⟩ := (hcar _).1 hq.2
    by_cases hk : k = i
    · exact ⟨t, hk ▸ ht⟩
    · exact (hq' (mem_biUnion (show k ∈ {k : Fin n | k ≠ i} from hk) ⟨t, ht⟩)).elim
  have hsm : ContMDiff (𝓡 1) J ∞ (circleDescent (L i)) :=
    contMDiff_circleDescent (L.contMDiff i) (L.periodic i)
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  obtain ⟨Φ, hΦ, hΦy⟩ := exists_contMDiffAt_lift hsm
    (injective_circleDescent fun s t h => (L.injective h).2) (fun z => by
      have h1 := injective_mfderiv_of_comp_circleExp (e := circleDescent (L i))
        (t := Complex.arg z) (hsm.mdifferentiableAt (by simp))
        (by rw [show circleDescent (L i) ∘ Circle.exp = L i from
          funext (circleDescent_exp (L.periodic i))]; exact L.mfderiv_ne_zero i _)
      rwa [Circle.exp_arg] at h1) hev
  refine ⟨circleDescent (ν i) ∘ Φ,
    (contMDiff_circleDescent (hν i) (hper i)).contMDiffAt.comp q₀ hΦ, ?_⟩
  filter_upwards [hΦy] with q hq
  exact ⟨hfr.ge ⟨i, _, rfl⟩, (hproj i _).trans hq⟩

/-- The field of a framed surface is a smooth field along every smooth map that runs in the
surface. -/
theorem exists_normal_along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
    {W : Type*} [TopologicalSpace W] [ChartedSpace G W] [IsManifold J ∞ W] [T2Space W]
    (F : Surface J W) {y : T → W} (h : ∀ᶠ q in 𝓝 q₀, ContMDiffAt I J ∞ y q ∧ y q ∈ F.carrier) :
    ∃ Ψ : T → TangentBundle J W, ContMDiffAt I J.tangent ∞ Ψ q₀ ∧
      ∀ᶠ q in 𝓝 q₀, Ψ q ∈ F.normal ∧ (Ψ q).proj = y q := by
  obtain ⟨S, _, _, _, _, _, o, ι, ν, hι, hinj, hd, hν, hproj, -, hc, -, -, hn⟩ :=
    F.exists_parametrization'
  rw [hc] at h
  obtain ⟨Φ, hΦ, hΦy⟩ := exists_contMDiffAt_lift hι hinj hd h
  refine ⟨ν ∘ Φ, hν.contMDiffAt.comp q₀ hΦ, ?_⟩
  filter_upwards [hΦy] with q hq
  exact ⟨hn.ge (mem_range_self _), (hproj _).trans hq⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G}

omit [IsManifold I ∞ T] in
/-- A smooth field along the second factor of a product stays smooth under a map of the product. -/
theorem contMDiffAt_tangentMap_prod {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H' A] [IsManifold I' ∞ A] {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H'' W] [IsManifold I'' ∞ W] {β : A × N → W}
    (hβ : ContMDiff (I'.prod J) I'' ∞ β) {a : T → A} (ha : ContMDiffAt I I' ∞ a q₀)
    {Ψ : T → TangentBundle J N} (hΨ : ContMDiffAt I J.tangent ∞ Ψ q₀) :
    ContMDiffAt I I''.tangent ∞ (fun q => tangentMap (I'.prod J) I'' β
      ⟨(a q, (Ψ q).proj), ((0 : E'), (Ψ q).2)⟩) q₀ := by
  have : IsManifold I' 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  exact (hβ.contMDiff_tangentMap le_rfl).contMDiffAt.comp q₀
    (contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp q₀
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I' : A → Type _)).contMDiffAt.comp q₀
        ha).prodMk hΨ))

/-- The field of a framed surface has one vector at each point, off the tangent plane. -/
theorem eq_and_exists_of_mem_normal {W : Type*} [TopologicalSpace W] [ChartedSpace G W]
    [IsManifold J ∞ W] [T2Space W] {F : Surface J W} {p : TangentBundle J W} (hp : p ∈ F.normal) :
    (∀ p' ∈ F.normal, p'.proj = p.proj → p' = p) ∧ ∃ u v : TangentSpace J p.proj,
      ((⟨p.proj, u⟩, ⟨p.proj, v⟩) : TangentBundle J W × TangentBundle J W) ∈ F.frames ∧
        ∀ a b : ℝ, p.2 ≠ a • u + b • v := by
  obtain ⟨S, _, _, _, _, _, o, ι, ν, -, hinj, -, -, hproj, hoff, -, -, hf, hn⟩ :=
    F.exists_parametrization'
  rw [hn, hf]
  obtain ⟨s, rfl⟩ := hn.le hp
  refine ⟨?_, ?_⟩
  · rintro - ⟨s', rfl⟩ h
    rw [hproj, hproj] at h
    rw [hinj h]
  · have key : ∀ p : TangentBundle J W, p.proj = ι s →
        (∀ w : TangentSpace (𝓡∂ 2) s, p ≠ ⟨ι s, mfderiv (𝓡∂ 2) J ι s w⟩) →
        ∃ u v : TangentSpace J p.proj, ((⟨p.proj, u⟩, ⟨p.proj, v⟩) :
          TangentBundle J W × TangentBundle J W) ∈ {p | ∃ (s : S)
            (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
            b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
            p = (⟨ι s, mfderiv (𝓡∂ 2) J ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) J ι s (b 1)⟩)} ∧
          ∀ a b : ℝ, p.2 ≠ a • u + b • v := by
      rintro ⟨x, n⟩ rfl h
      have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
      let b := _root_.Orientation.someBasis (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s))
        ((Fintype.card_fin 2).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      refine ⟨_, _, ⟨s, b, _root_.Orientation.someBasis_orientation _ _, rfl⟩, fun c d hcd =>
        h (c • b 0 + d • b 1) (congrArg _ ?_)⟩
      rw [map_add, map_smul, map_smul]
      exact hcd
    exact key _ (hproj s) (hoff s)

/-- Vectors over a surface are a framing if along each smooth map into the surface they are a smooth
field that is off the tangent planes. -/
theorem exists_surface_of_forall_along {W : Type*} [TopologicalSpace W] [ChartedSpace G W]
    [IsManifold J ∞ W] [T2Space W] {F : OrientedSurface J W} {N : Set (TangentBundle J W)}
    (hu : ∀ p ∈ N, ∀ p' ∈ N, p.proj = p'.proj → p = p')
    (ht : ∀ p ∈ N, ∃ u v : TangentSpace J p.proj,
      ((⟨p.proj, u⟩, ⟨p.proj, v⟩) : TangentBundle J W × TangentBundle J W) ∈ F.frames ∧
        ∀ a b : ℝ, p.2 ≠ a • u + b • v)
    (h : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] {ι : S → W}, ContMDiff (𝓡∂ 2) J ∞ ι → (∀ s, ι s ∈ F.carrier) →
      ∀ s₀, ∃ Ψ : S → TangentBundle J W, ContMDiffAt (𝓡∂ 2) J.tangent ∞ Ψ s₀ ∧
        ∀ᶠ s in 𝓝 s₀, Ψ s ∈ N ∧ (Ψ s).proj = ι s) :
    ∃ S : Surface J W, S.carrier = F.carrier ∧ S.boundary = F.boundary ∧ S.frames = F.frames ∧
      S.normal = N := by
  obtain ⟨S, _, _, _, _, _, o, ι, hι, hinj, hd, hc, hb, hf⟩ := F.exists_parametrization'
  choose Ψ hΨ hΨN using h hι fun s => hc.ge (mem_range_self s)
  let ν : S → TangentBundle J W := fun s => Ψ s s
  have hν : ∀ s, ν s ∈ N ∧ (ν s).proj = ι s := fun s => (hΨN s).self_of_nhds
  have hoff : ∀ p ∈ N, ∀ s, p.proj = ι s → ∀ w : TangentSpace (𝓡∂ 2) s,
      p ≠ ⟨ι s, mfderiv (𝓡∂ 2) J ι s w⟩ := by
    rintro ⟨x, n⟩ hp s rfl w h0
    obtain ⟨u, v, huv, hne⟩ := ht _ hp
    rw [hf] at huv
    obtain ⟨s', b, -, hq⟩ := huv
    obtain rfl : s = s' := hinj (congrArg (fun q => q.1.proj) hq)
    have h1 : u = mfderiv (𝓡∂ 2) J ι s (b 0) :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp (congrArg Prod.fst hq)).2
    have h2 : v = mfderiv (𝓡∂ 2) J ι s (b 1) :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp (congrArg Prod.snd hq)).2
    have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
      rw [← Fin.sum_univ_two (f := fun j => b.repr w j • b j), b.sum_repr]
    refine hne (b.repr w 0) (b.repr w 1)
      ((eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h0).2).trans
        ((congrArg (mfderiv (𝓡∂ 2) J ι s) hw).trans ?_))
    rw [map_add, map_smul, map_smul, h1, h2]
  refine ⟨⟨F.carrier, F.boundary, F.frames, N, S, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, o, ι, ν, hι, hinj, hd, fun s => ?_, fun s => (hν s).2,
    fun s => hoff _ (hν s).1 s (hν s).2, hc, hb, hf, ?_⟩, rfl, rfl, rfl, rfl⟩
  · refine (hΨ s).congr_of_eventuallyEq ?_
    filter_upwards [hΨN s] with s' hs'
    exact hu _ (hν s').1 _ hs'.1 ((hν s').2.trans hs'.2.symm)
  · ext p
    constructor
    · intro hp
      obtain ⟨u, v, huv, -⟩ := ht p hp
      rw [hf] at huv
      obtain ⟨s, b, -, hq⟩ := huv
      exact ⟨s, hu _ (hν s).1 _ hp ((hν s).2.trans (congrArg (fun q => q.1.proj) hq).symm)⟩
    · rintro ⟨s, rfl⟩
      exact (hν s).1

end FurtherTheorems.LinksInSpheres

end
