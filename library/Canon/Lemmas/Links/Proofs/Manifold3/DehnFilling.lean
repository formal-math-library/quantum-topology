/-
Dehn fillings: the two definitions agree.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# Dehn filling along parametrised tori and along boundary components

`Canon.IsDehnFilling e s N` says that `N` is the space `M` with solid tori attached along embedded
tori `e i : S¹ × S¹ → M`, so that the meridians go to curves of the slopes `s i`.
`Manifold3.IsDehnFilling M T c N` says that `M` is a 3-manifold, that the `T i` are components of
its boundary, and that `N` is `M` with solid tori attached along them, so that the meridians go to
the parametrised curves `c i`.

The two agree when `M` is a 3-manifold and the tori are boundary components, for every choice of
curves of the given slopes.  The first one also makes sense for other spaces `M`: the solid torus is
the filling of its own boundary torus, which is a surface.

## Main results

* `Published.Links.DehnFilling.isDehnFilling_iff`: the agreement, for given tori and slopes.
* `Published.Links.DehnFilling.isDehnFilling_iff_exists`: the agreement, for given boundary
  components and curves; each of them comes from an embedded torus and a slope.
* `Published.Links.DehnFilling.isDehnFilling_solidTorus`,
  `Published.Links.DehnFilling.not_isDehnFilling_torus`: a filling of a surface.
-/

open Set Topology Function

noncomputable section

namespace Published.Links.DehnFilling

open Canon

/-- A parametrised curve that represents a slope is the image of the meridian under a homeomorphism
of the torus, with its parametrisation. -/
theorem exists_homeomorph_meridian {k : Circle → Torus} (hk : Continuous k) (hk' : Injective k)
    {s : Slope} (hs : s.IsRepresentedBy (range k)) :
    ∃ A : Torus ≃ₜ Torus, ∀ u, A (1, u) = k u := by
  obtain ⟨hC, -⟩ := hs
  obtain ⟨p, q, ⟨α, β, hαβ⟩, f, -, hf⟩ := exists_areAmbientIsotopic_torusCurve hC
  let B : Torus ≃ₜ Torus := (linearGluing p q α β hαβ).trans f.symm
  have hB : ∀ u, B (1, u) = f.symm (torusCurve p q u) := fun u => by
    simp [B, linearGluing, torusCurve]
  have hBe : IsEmbedding fun u : Circle => B (1, u) :=
    B.isEmbedding.comp (isEmbedding_prodMkRight (1 : Circle))
  have hke : IsEmbedding k := (hk.isClosedEmbedding hk').isEmbedding
  have hrange : range (fun u : Circle => B (1, u)) = range k := by
    rw [show (fun u : Circle => B (1, u)) = f.symm ∘ torusCurve p q from funext hB, range_comp,
      ← hf, ← image_comp, f.symm_comp_self, image_id]
  let ρ : Circle ≃ₜ Circle :=
    (hke.toHomeomorph.trans (Homeomorph.setCongr hrange.symm)).trans hBe.toHomeomorph.symm
  refine ⟨((Homeomorph.refl Circle).prodCongr ρ).trans B, fun u => ?_⟩
  exact congrArg Subtype.val (hBe.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr hrange.symm (hke.toHomeomorph u)))

/-- The curve `{1} × S¹` of the torus has the slope of the meridian. -/
theorem isRepresentedBy_meridian :
    Slope.meridian.IsRepresentedBy (range fun u : Circle => ((1, u) : Torus)) :=
  Slope.ofCoprime_isRepresentedBy isCoprime_one_left
    (congrArg range (funext fun u => by simp [torusCurve]))

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]

/-- `Manifold3.IsDehnFilling` agrees with `Canon.IsDehnFilling`.  Let the `e i` be embedded tori in
`M` and let the curves `k i` on the torus represent the slopes `s i`.  Then `N` is the filling of
`M` along the images of the `e i` with the curves `e i ∘ k i` exactly when `M` is a 3-manifold, the
image of each `e i` is a component of its boundary, and `N` is the filling of `M` along the
parametrised tori `e i` with the slopes `s i`. -/
theorem isDehnFilling_iff {e : ι → Torus → M} (he : ∀ i, IsEmbedding (e i)) {s : ι → Slope}
    {k : ι → Circle → Torus} (hk : ∀ i, Continuous (k i)) (hk' : ∀ i, Injective (k i))
    (hs : ∀ i, (s i).IsRepresentedBy (range (k i))) :
    Manifold3.IsDehnFilling M (fun i => range (e i)) (fun i u => e i (k i u)) N ↔
      TopManifold.IsTopologicalManifold 3 M ∧
        (∀ i, ∃ x ∈ TopManifold.boundary 3 M,
          range (e i) = connectedComponentIn (TopManifold.boundary 3 M) x) ∧
        Canon.IsDehnFilling e s N := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, g, hg⟩
    exact ⟨j, _, hg.isDehnFillingBy he (fun _ => rfl) (fun _ _ => rfl) hs⟩
  · rintro ⟨j, h, hf⟩
    choose A hA using fun i => exists_homeomorph_meridian (hk i) (hk' i) (hs i)
    have hm : ∀ i, A i '' SolidTorus.meridian = range (k i) := fun i => by
      ext x
      constructor
      · rintro ⟨⟨a, u⟩, ha, rfl⟩
        obtain rfl : a = 1 := ha
        exact ⟨u, (hA i u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(1, u), rfl, hA i u⟩
    obtain ⟨h', hf', hglue⟩ := hf.exists_gluing A fun i => by rw [hm]; exact hs i
    set σ := (Homeomorph.prodComm Circle ClosedDisc).symm
    have hrange : ∀ i, range (h' i ∘ σ) = range (h' i) := fun i => σ.surjective.range_comp _
    refine ⟨j, fun i => h' i ∘ σ, hf'.isClosedEmbedding,
      fun i => (hf'.isClosedEmbedding_solidTorus i).comp σ.isClosedEmbedding,
      fun i l hil => by simpa only [hrange, Function.onFun] using hf'.disjoint hil,
      by simpa only [hrange] using hf'.union_eq_univ,
      fun i => by rw [hrange, hf'.inter_eq i, hf'.image_torus i], fun i => ?_, fun i u => ?_⟩
    · rw [hf'.image_torus i, ← prodComm_image_boundary, ← image_comp]
      rfl
    · exact (hglue i (1, u)).symm.trans (congrArg (j ∘ e i) (hA i u))

/-- `Canon.IsDehnFilling` agrees with `Manifold3.IsDehnFilling`, starting from subsets `T i` of `M`
and curves `c i` on them.  The space `N` is the filling of `M` along the `T i` with the curves `c i`
exactly when `M` is a 3-manifold, the `T i` are components of its boundary, and there are
parametrisations `e i` of the `T i` by the torus, for which `c i` is a curve of some slope `s i`,
such that `N` is the filling of `M` along the `e i` with the slopes `s i`. -/
theorem isDehnFilling_iff_exists {T : ι → Set M} {c : ι → Circle → M} :
    Manifold3.IsDehnFilling M T c N ↔
      TopManifold.IsTopologicalManifold 3 M ∧
        (∀ i, ∃ x ∈ TopManifold.boundary 3 M,
          T i = connectedComponentIn (TopManifold.boundary 3 M) x) ∧
        ∃ (e : ι → Torus → M) (s : ι → Slope) (k : ι → Circle → Torus),
          (∀ i, range (e i) = T i) ∧ (∀ i, Continuous (k i) ∧ Injective (k i)) ∧
          (∀ i u, e i (k i u) = c i u) ∧ (∀ i, (s i).IsRepresentedBy (range (k i))) ∧
          Canon.IsDehnFilling e s N := by
  constructor
  · rintro ⟨hM, hT, j, g, hg⟩
    choose a ha using fun i => Manifold3.exists_homeomorph_of_range_eq_image
      ((hg.2.1 i).isEmbedding.comp Manifold3.isEmbedding_torusToSolidTorus) hg.1.isEmbedding
      (by rw [range_comp, Manifold3.range_torusToSolidTorus, hg.2.2.2.2.2.1])
    let e : ι → Torus → M := fun i p => a i p.swap
    have he : ∀ i, IsEmbedding (e i) := fun i =>
      IsEmbedding.subtypeVal.comp ((a i).isEmbedding.comp (Homeomorph.prodComm _ _).isEmbedding)
    have hr : ∀ i, range (e i) = T i := fun i => by
      rw [show e i = Subtype.val ∘ (a i ∘ Prod.swap) from rfl, range_comp,
        ((a i).surjective.comp Prod.swap_surjective).range_eq, image_univ, Subtype.range_coe]
    have hc : ∀ i u, e i (1, u) = c i u := fun i u =>
      hg.1.injective ((ha i (u, 1)).trans (hg.2.2.2.2.2.2 i u))
    exact ⟨hM, hT, e, fun _ => Slope.meridian, fun _ u => (1, u), hr,
      fun _ => ⟨by fun_prop, Prod.mk_right_injective 1⟩, hc, fun _ => isRepresentedBy_meridian,
      j, _, hg.isDehnFillingBy he (fun i => (hr i).symm) (fun i u => (hc i u).symm)
        fun _ => isRepresentedBy_meridian⟩
  · rintro ⟨hM, hT, e, s, k, he, hk, hc, hs, j, h, hf⟩
    obtain rfl : (fun i => range (e i)) = T := funext he
    obtain rfl : (fun i u => e i (k i u)) = c := funext fun i => funext (hc i)
    exact (isDehnFilling_iff hf.isEmbedding (fun i => (hk i).1) (fun i => (hk i).2) hs).2
      ⟨hM, hT, j, h, hf⟩

/-- The solid torus is the filling of its boundary torus along the meridian, in the sense of
`Canon.IsDehnFilling`. -/
theorem isDehnFilling_solidTorus :
    Canon.IsDehnFilling (fun _ : Unit => (id : Torus → Torus)) (fun _ => Slope.meridian)
      SolidTorus := by
  refine ⟨SolidTorus.boundaryMap, fun _ => id,
    { isEmbedding := fun _ => .id
      isClosedEmbedding :=
        SolidTorus.continuous_boundaryMap.isClosedEmbedding SolidTorus.boundaryMap_injective
      isClosedEmbedding_solidTorus := fun _ => .id
      disjoint := Subsingleton.pairwise
      union_eq_univ := by rw [range_id, iUnion_const, union_univ]
      inter_eq := fun _ => by simp [SolidTorus.boundary]
      image_torus := fun _ => by simp [SolidTorus.boundary]
      meridian_slope := fun _ => ?_ }⟩
  rw [comp_id, id_comp, preimage_image_eq _ SolidTorus.boundaryMap_injective]
  exact Slope.ofCoprime_isRepresentedBy isCoprime_one_left meridian_eq_range_torusCurve

/-- The torus is a surface, so it has no filling in the sense of `Manifold3.IsDehnFilling`. -/
theorem not_isDehnFilling_torus (T : ι → Set Torus) (c : ι → Circle → Torus) :
    ¬ Manifold3.IsDehnFilling Torus T c N := fun h =>
  absurd (h.1.dim_unique TopManifold.isTopologicalManifold_torus) (by decide)

end Published.Links.DehnFilling
