/-
Classes modulo two of the product of a line and a plane, relative to the complement of the line.
-/
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.Excision
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Classes modulo two along a line

The product of the line and the plane has one class modulo two relative to the complement of the
line that is not zero.  An open embedding of the product into itself that keeps the line and its
complement does not kill it.

## Main results

* `RefinedNotions.eq_map_toPlane_of_ne_zero`: there is only one such class.
* `RefinedNotions.exists_smallBox`: small copies of the product in itself.
* `RefinedNotions.map_ne_zero_of_isOpenEmbedding`: open embeddings.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace RefinedNotions

/-- The projection of the product of the line and the plane to the plane. -/
def toPlane : C(ℝ × (Fin 2 → ℝ), Fin 2 → ℝ) := ⟨Prod.snd, continuous_snd⟩

/-- The plane through the origin in the product of the line and the plane. -/
def centralPlane : C(Fin 2 → ℝ, ℝ × (Fin 2 → ℝ)) := ⟨fun y => (0, y), by fun_prop⟩

theorem mapsTo_toPlane :
    MapsTo toPlane (Prod.snd ⁻¹' {0}ᶜ : Set (ℝ × (Fin 2 → ℝ))) {0}ᶜ := fun _ h => h

theorem mapsTo_centralPlane :
    MapsTo centralPlane {0}ᶜ (Prod.snd ⁻¹' {0}ᶜ : Set (ℝ × (Fin 2 → ℝ))) := fun _ h => h

/-- A class modulo two of the plane relative to the complement of the origin is zero or the
generator. -/
theorem eq_euclideanGenerator_of_ne_zero
    {c : relativeCohomology (ZMod 2) (Fin 2 → ℝ) (ZMod 2) {0}ᶜ 2} (hc : c ≠ 0) :
    c = relativeCohomology.euclideanGenerator (ZMod 2) 2 := by
  obtain ⟨r, hr, -⟩ := relativeCohomology.existsUnique_eq_smul_euclideanGenerator (ZMod 2) 2 c
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · exact (hc (hr.trans (zero_smul _ _))).elim
  · exact hr.trans (one_smul _ _)

/-- A class of the product comes from its restriction to the central plane. -/
theorem map_toPlane_map_centralPlane
    (c : relativeCohomology (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2) :
    relativeCohomology.map (ZMod 2) (ZMod 2) 2 toPlane mapsTo_toPlane
      (relativeCohomology.map (ZMod 2) (ZMod 2) 2 centralPlane mapsTo_centralPlane c) = c := by
  have hm : MapsTo (centralPlane.comp toPlane) (Prod.snd ⁻¹' {0}ᶜ : Set (ℝ × (Fin 2 → ℝ)))
    (Prod.snd ⁻¹' {0}ᶜ) := fun _ h => h
  have hid : MapsTo (ContinuousMap.id (ℝ × (Fin 2 → ℝ))) (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ) :=
    fun _ h => h
  rw [relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 _ _ _ _ c hm,
    relativeCohomology.map_eq_of_homotopy (ZMod 2) (ZMod 2) 2 hm hid
      ⟨fun p => ((p.1 : ℝ) * p.2.1, p.2.2), by fun_prop⟩ (fun z => Prod.ext (zero_mul _) rfl)
      (fun z => Prod.ext (one_mul _) rfl) fun _ _ h => h, relativeCohomology.map_id]
  rfl

/-- A class of the product that is not zero comes from the generator. -/
theorem eq_map_toPlane_of_ne_zero
    {c : relativeCohomology (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2}
    (hc : c ≠ 0) :
    c = relativeCohomology.map (ZMod 2) (ZMod 2) 2 toPlane mapsTo_toPlane
      (relativeCohomology.euclideanGenerator (ZMod 2) 2) := by
  rw [← eq_euclideanGenerator_of_ne_zero (c := relativeCohomology.map (ZMod 2) (ZMod 2) 2
    centralPlane mapsTo_centralPlane c) fun h => hc ?_, map_toPlane_map_centralPlane]
  rw [← map_toPlane_map_centralPlane c, h, map_zero]

/-- The generator of the plane does not vanish on the product. -/
theorem map_toPlane_euclideanGenerator_ne_zero :
    relativeCohomology.map (ZMod 2) (ZMod 2) 2 toPlane mapsTo_toPlane
      (relativeCohomology.euclideanGenerator (ZMod 2) 2) ≠ 0 := by
  intro h
  have hid : MapsTo (ContinuousMap.id (Fin 2 → ℝ)) {0}ᶜ {0}ᶜ := fun _ h => h
  have h1 : relativeCohomology.map (ZMod 2) (ZMod 2) 2 (ContinuousMap.id _) hid
      (relativeCohomology.euclideanGenerator (ZMod 2) 2) = 0 := by
    rw [← map_zero (relativeCohomology.map (ZMod 2) (ZMod 2) 2 centralPlane mapsTo_centralPlane),
      ← h, relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 toPlane centralPlane _ _ _ hid]
    rfl
  rw [relativeCohomology.map_id] at h1
  exact relativeCohomology.euclideanGenerator_ne_zero (ZMod 2) 2 h1

/-- Every neighbourhood of a point of the line contains a copy of the product, and the classes that
are not zero do not vanish there. -/
theorem exists_smallBox {a : ℝ} {U : Set (ℝ × (Fin 2 → ℝ))} (hU : U ∈ 𝓝 (a, 0)) :
    ∃ G : C(ℝ × (Fin 2 → ℝ), ℝ × (Fin 2 → ℝ)), IsOpenEmbedding G ∧ range G ⊆ U ∧
      (∀ y, (G (0, y)).1 = a) ∧ (∀ z, z.2 = 0 → (G z).2 = 0) ∧
        ∃ hG : MapsTo G (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ),
          ∀ c, c ≠ 0 → relativeCohomology.map (ZMod 2) (ZMod 2) 2 G hG c ≠ 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hemb : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E),
      IsOpenEmbedding (OpenPartialHomeomorph.univBall x r) := fun x =>
    OpenPartialHomeomorph.isOpenEmbedding _ (OpenPartialHomeomorph.univBall_source x r)
  have hball : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E),
      range (OpenPartialHomeomorph.univBall x r) = Metric.ball x r := fun x => by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source x r,
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univBall_target x hr]
  let κ : C(Fin 2 → ℝ, Fin 2 → ℝ) := ⟨OpenPartialHomeomorph.univBall 0 r, (hemb 0).continuous⟩
  have hκ0 : κ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have hκ : MapsTo κ {0}ᶜ {0}ᶜ := fun y hy h => hy ((hemb 0).injective (h.trans hκ0.symm))
  let G : C(ℝ × (Fin 2 → ℝ), ℝ × (Fin 2 → ℝ)) :=
    ⟨Prod.map (OpenPartialHomeomorph.univBall a r) κ, (hemb a).continuous.prodMap κ.continuous⟩
  have hG : MapsTo G (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ) := fun z hz => hκ hz
  refine ⟨G, (hemb a).prodMap (hemb 0), ?_, fun _ => OpenPartialHomeomorph.univBall_apply_zero a r,
    fun z hz => ?_, hG, fun c hc h => ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine hrU ?_
    rw [← ball_prod_same]
    exact ⟨hball a ▸ mem_range_self _, hball (0 : Fin 2 → ℝ) ▸ mem_range_self _⟩
  · show κ z.2 = 0
    rw [hz, hκ0]
  · have key : ∀ (S : Set (Fin 2 → ℝ)) (_ : κ ⁻¹' {0}ᶜ = S) (hm : MapsTo κ S {0}ᶜ),
        Function.Injective (relativeCohomology.map (ZMod 2) (ZMod 2) 2 κ hm) := by
      rintro _ rfl hm
      refine (relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) κ
        (hemb (0 : Fin 2 → ℝ)).isEmbedding {0}ᶜ (eq_univ_of_forall fun y => ?_) 2 hm).1
      by_cases hy : y = 0
      · exact .inl ((hemb (0 : Fin 2 → ℝ)).isOpen_range.subset_interior_iff.2 subset_rfl
          ⟨0, hκ0.trans hy.symm⟩)
      · exact .inr (by rwa [isOpen_compl_singleton.interior_eq])
    have hpre : κ ⁻¹' {0}ᶜ = {0}ᶜ :=
      Set.ext fun y => ⟨fun h hy => h (by rw [mem_singleton_iff.1 hy]; exact hκ0), fun h => hκ h⟩
    refine relativeCohomology.euclideanGenerator_ne_zero (ZMod 2) 2 (key _ hpre hκ ?_)
    have hm : MapsTo (toPlane.comp G) (Prod.snd ⁻¹' {0}ᶜ) {0}ᶜ := fun z hz => hκ hz
    have h1 := congrArg (relativeCohomology.map (ZMod 2) (ZMod 2) 2 centralPlane
      mapsTo_centralPlane) h
    rw [eq_map_toPlane_of_ne_zero hc, relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 toPlane G _ _ _
      hm, relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 (toPlane.comp G) centralPlane _ _ _ hκ,
      map_zero] at h1
    exact h1.trans (map_zero _).symm

/-- **Open embeddings** of the product into itself that keep the line and its complement do not
kill a class. -/
theorem map_ne_zero_of_isOpenEmbedding {G : C(ℝ × (Fin 2 → ℝ), ℝ × (Fin 2 → ℝ))}
    (hG : IsOpenEmbedding G) (h0 : ∀ z, (G z).2 = 0 ↔ z.2 = 0)
    (hG' : MapsTo G (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ))
    {c : relativeCohomology (ZMod 2) (ℝ × (Fin 2 → ℝ)) (ZMod 2) (Prod.snd ⁻¹' {0}ᶜ) 2}
    (hc : c ≠ 0) : relativeCohomology.map (ZMod 2) (ZMod 2) 2 G hG' c ≠ 0 := by
  have h1 : range G ∈ 𝓝 ((G 0).1, (0 : Fin 2 → ℝ)) := by
    refine hG.isOpen_range.mem_nhds ⟨0, Prod.ext rfl ((h0 0).2 rfl)⟩
  obtain ⟨K, hK, hKG, -, -, hK', h⟩ := exists_smallBox h1
  intro hz
  let F : C(ℝ × (Fin 2 → ℝ), ℝ × (Fin 2 → ℝ)) :=
    ⟨fun z => hG.toIsEmbedding.toHomeomorph.symm ⟨K z, hKG (mem_range_self z)⟩,
      hG.toIsEmbedding.toHomeomorph.symm.continuous.comp (K.continuous.subtype_mk _)⟩
  have hF : G.comp F = K := ContinuousMap.ext fun z =>
    congrArg Subtype.val (hG.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨K z, _⟩)
  have hF' : MapsTo F (Prod.snd ⁻¹' {0}ᶜ) (Prod.snd ⁻¹' {0}ᶜ) := fun z hz hFz =>
    hK' hz (by rw [← hF]; exact (h0 _).2 hFz)
  refine h c hc ?_
  rw [relativeCohomology.map_congr (ZMod 2) (ZMod 2) 2 hK' (by rwa [hF]) hF.symm,
    ← relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 G F hG' hF', hz, map_zero]

end RefinedNotions

end
