/-
Based diffeomorphisms of closed surfaces that keep every class of loops.
-/
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredIsotopy
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.SphereSimplyConnected
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.ModelChange
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.GenusZero
import Canon.Surface.Torus

/-!
# Based diffeomorphisms that keep every class of loops

A diffeomorphism of a closed connected surface that preserves orientation and the basepoint, and
acts trivially on the fundamental group there, is isotopic to the identity off the basepoint.

Route: it is isotopic to the identity by the theorem of Dehn, Nielsen and Baer. On the sphere the
track of the basepoint is null-homotopic, on the torus translations bring it back, and on the other
surfaces the track is central (`StableMappingClass.smoothIsotopicThrough_singleton_of_mapOfEq_eq`).

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.isTrivial_of_loops_eq`
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality.BasedSurface

variable {F : BasedSurface}

/-- A smooth family of diffeomorphisms that fix the point, from the identity to `f`. -/
private theorem isSmoothlyIsotopicToId_of_family {f : F → F} {p : F}
    (Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F))
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × F => Φ q.1 q.2)
    (hp : ∀ t, Φ t p = p) (h0 : ∀ x, Φ 0 x = x) (h1 : ∀ x, Φ 1 x = f x) :
    IsSmoothlyIsotopicToId (𝓡 2) {p} f :=
  ⟨fun q => Φ q.1 q.2, fun q => (Φ q.1).symm q.2, hΦ, contMDiff_symm_family Φ hΦ,
    fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x,
    fun t x hx => by rw [mem_singleton_iff.1 hx]; exact hp t, h0, h1⟩

/-- A smooth isotopy through diffeomorphisms that fix the point. -/
private theorem isSmoothlyIsotopicToId_of_isotopicThrough {o : Manifold.Orientation (𝓡 2) F}
    {f : F ≃ₜ F} {p : F}
    (h : Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup o ({p} : Set F)) f 1) :
    IsSmoothlyIsotopicToId (𝓡 2) {p} f := by
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := h.symm
  exact isSmoothlyIsotopicToId_of_family (fun t =>
    { toEquiv := (K t).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hK _)
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hK _) }) hKs
    (fun t => (Surface.mem_diffeoGroup_singleton_iff.1 (hK t)).2)
    (fun x => DFunLike.congr_fun hK0 x) fun x => DFunLike.congr_fun hK1 x

/-- A closed surface of genus one is diffeomorphic to the torus. -/
private theorem nonempty_diffeomorph_torus (o : Manifold.Orientation (𝓡 2) F)
    (h : Surface.IsOfType F 1 0 0) :
    Nonempty (F ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)) := by
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    .ofFinrankEq (by simp)
  let ψ : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    (EuclideanSpace ℝ (Fin 2)) := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ψ ψ.source := by
    rw [← modelWithCornersSelf_prod]
    exact L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ ψ.symm ψ.target := by
    rw [← modelWithCornersSelf_prod]
    exact L.symm.contDiff.contMDiff.contMDiffOn
  have hs : ∀ x : Circle × Circle, chartAt (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))) x x ∈ ψ.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold ((𝓡 1).prod (𝓡 1)) (𝓡 2) hψ hψ' (Circle × Circle) hs
  let d := Manifold.ModelChange.diffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) hψ hψ' (Circle × Circle) hs
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType o
    (Manifold.ModelChange.orientation (h := hs) (hψ.of_le (by simp)) (hψ'.of_le (by simp))
      Surface.torusOrientation) h (Surface.isOfType_torus.of_homeomorph d.toHomeomorph)
  exact ⟨e.trans d.symm⟩

/-- The image of a loop at a point that a map sends to `y`, read at `y`. -/
private theorem transport_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl)
      (FundamentalGroup.map f x a) = FundamentalGroup.mapOfEq f h a := by
  subst h
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).trans
    (by simp [FundamentalGroup.mapOfEq])

/-- On a surface of genus one, translations turn an isotopy from the identity to `f` into one that
fixes a fixed point of `f`. -/
private theorem isSmoothlyIsotopicToId_of_genus_one {o : Manifold.Orientation (𝓡 2) F}
    (h : Surface.IsOfType F 1 0 0) {f : F ≃ₜ F} {p : F} (hp : f p = p)
    (hf : Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup o (∅ : Set F)) f 1) :
    IsSmoothlyIsotopicToId (𝓡 2) {p} f := by
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := hf.symm
  obtain ⟨e⟩ := nonempty_diffeomorph_torus o h
  have hcont : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (K t) := fun t =>
    Surface.contMDiff_of_mem_diffeoGroup (hK t)
  have hsymm : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (K t).symm := fun t =>
    Surface.contMDiff_symm_of_mem_diffeoGroup (hK t)
  refine isSmoothlyIsotopicToId_of_family (fun t =>
    { toFun := fun x => e.symm (e p * (e (K t p))⁻¹ * e (K t x))
      invFun := fun x => (K t).symm (e.symm ((e p * (e (K t p))⁻¹)⁻¹ * e x))
      left_inv := fun x => by
        simp only [e.apply_symm_apply, inv_mul_cancel_left, e.symm_apply_apply,
          (K t).symm_apply_apply]
      right_inv := fun x => by
        simp only [(K t).apply_symm_apply, e.apply_symm_apply, mul_inv_cancel_left,
          e.symm_apply_apply]
      contMDiff_toFun :=
        e.symm.contMDiff.comp (contMDiff_const.mul (e.contMDiff.comp (hcont t)))
      contMDiff_invFun :=
        (hsymm t).comp (e.symm.contMDiff.comp (contMDiff_const.mul e.contMDiff)) })
    (e.symm.contMDiff.comp (((contMDiff_const (c := e p)).mul (e.contMDiff.comp
      (hKs.comp (contMDiff_fst.prodMk contMDiff_const))).inv).mul (e.contMDiff.comp hKs)))
    (fun t => ?_) (fun x => ?_) fun x => ?_
  · show e.symm (e p * (e (K t p))⁻¹ * e (K t p)) = p
    simp
  · show e.symm (e p * (e (K 0 p))⁻¹ * e (K 0 x)) = x
    simp [hK0]
  · show e.symm (e p * (e (K 1 p))⁻¹ * e (K 1 x)) = f x
    simp [hK1, hp]

/-- A based diffeomorphism that keeps every class of loops is trivial. -/
theorem Diffeo.isTrivial_of_loops_eq (g : F.Diffeo F) (h : g.loops = MonoidHom.id _) :
    g.IsTrivial := by
  obtain ⟨n, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  let S : Surface.ClosedOriented F n :=
    ⟨.ofOther F.surface.orientation,
      (StableMappingClass.isOfType_closedModel n).of_homeomorph e.toHomeomorph.symm⟩
  let f : F ≃ₜ F := g.toDiffeomorph.toHomeomorph
  have hf : f ∈ Surface.diffeoGroup S.orientation (∅ : Set F) :=
    ⟨⟨⟨g.toDiffeomorph.contMDiff, g.toDiffeomorph.symm.contMDiff,
      (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 g.isOrientationPreserving⟩,
      fun x hx => absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩,
      image_empty f⟩
  have hp : f F.point = F.point := g.map_point
  by_cases hn : 2 ≤ n
  · exact isSmoothlyIsotopicToId_of_isotopicThrough
      (StableMappingClass.smoothIsotopicThrough_singleton_of_mapOfEq_eq S hn ⟨f, hf⟩ hp
        fun a => DFunLike.congr_fun h a)
  have hiso : Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup S.orientation ∅) f 1 := by
    have key : (QuotientGroup.mk ⟨f, hf⟩ : Surface.Mod S.orientation (∅ : Set F)) = 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hg
      · obtain ⟨T, Φ, hΦ, hT⟩ := S.exists_model_other
        have := Canon.MappingClassGroup.subsingleton_of_genus_zero T.orientation hT
        exact (Surface.modEquivOtherOfDiffeomorph Φ hΦ).injective (Subsingleton.elim _ _)
      refine (S.bijective_toHomeoMod hg).1 ?_
      rw [map_one, Surface.toHomeoMod_mk]
      refine (QuotientGroup.eq_one_iff _).2 (Homeomorph.mem_isotopicToOne.2
        (Surface.isotopicThrough_homeoGroup_of_top
          (S.isOfType.isotopicThrough_one_of_conj hg f ((Path.refl _).cast hp rfl) 1 fun a => ?_)))
      rw [map_one]
      exact (transport_map (f : C(F, F)) hp a).trans (DFunLike.congr_fun h a)
    exact (Surface.Mod.mk_eq_mk_iff (g := 1)).1 key
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have := S.isOfType.subsingleton_fundamentalGroup_zero F.point
    obtain ⟨K, hK, hKs, hK0, hK1⟩ := hiso.symm
    refine isSmoothlyIsotopicToId_of_isotopicThrough (o := S.orientation) (f := f) ?_
    rw [← hK1]
    let q : Path F.point F.point :=
      { toFun := fun t => K t F.point
        continuous_toFun := hKs.continuous.comp (continuous_subtype_val.prodMk continuous_const)
        source' := by simp [hK0]
        target' := by simp [hK1, hp] }
    exact Surface.smoothIsotopicThrough_of_homotopic_tracks S.orientation F.point
      BoundarylessManifold.isInteriorPoint hK hKs hK0 (F' := fun _ => 1) (fun _ => one_mem _)
      contMDiff_snd rfl (p := q) (fun _ => rfl) (p' := Path.refl _) (fun _ => rfl)
      (FundamentalGroup.fromPath_mk_eq_iff.1 (Subsingleton.elim _ _))
  · exact isSmoothlyIsotopicToId_of_genus_one S.isOfType hp hiso

end FurtherProofs.FloerNaturality.BasedSurface

end
