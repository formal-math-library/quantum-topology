/-
Classes of framed links in the skein modules of open sets, along isotopies of bands.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Defs
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# Classes of framed links in open sets

A framed link of a three-manifold `M` inside an open set `U` has a class in the skein module of
`U`.  The class does not change along an isotopy of bands whose cores stay in `U`, and a
diffeomorphism of `M` which carries an open set into another carries classes to classes.

## Main results

* `FurtherProofs.SkeinFloer.setClass_eq_of_family`: isotopies of bands.
* `FurtherProofs.SkeinFloer.setClass_image_of_isInteriorDiffeotopy`: ambient isotopies.
* `FurtherProofs.SkeinFloer.map_setClass`: the images of classes.
-/

open Set TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {U V : Opens M}
  {R : Type*} [CommRing R] {A : Rˣ} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The class of a set which is the image of a framed link of `U`. -/
theorem setClass_eq_mk {S : Set M} {K : FramedLink I U} (h : Subtype.val '' (K : Set U) = S) :
    setClass o U R A S = SkeinModule.mk (o.restrictOpens U) R A K := by
  rw [← h, setClass_image_val]

/-- The class in `U` does not change along an isotopy of bands whose cores stay in `U`. -/
theorem setClass_eq_of_family {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) (h0 : bandSet (G 0) ⊆ U)
    (h1 : bandSet (G 1) ⊆ U) (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) ∈ U) :
    setClass o U R A (bandSet (G 0)) = setClass o U R A (bandSet (G 1)) := by
  obtain ⟨K, hK⟩ := (hband 0 (left_mem_Icc.2 zero_le_one)).exists_framedLink_opens h0
  obtain ⟨K', hK'⟩ := (hband 1 (right_mem_Icc.2 zero_le_one)).exists_framedLink_opens h1
  rw [setClass_eq_mk hK, setClass_eq_mk hK']
  exact SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.isotopicB_opens_of_core_mem hG hband h0 h1 hcore hK hK')

omit [IsManifold I ∞ M] [T2Space M] in
/-- The bands moved by a map of an interior diffeotopy. -/
theorem isBandFamily_comp_of_isInteriorDiffeotopy {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy I Φ)
    (hb : IsBandFamily I b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily I fun i p => Φ u (b i p) :=
  hb.comp_of_injOn (hΦ.contMDiff_apply u) (hΦ.injective u hu).injOn
    (fun x _ => hΦ.injective_mfderiv u hu x) fun x hx => by
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact (hΦ.isInteriorPoint_apply_iff hu).2 (hb.2.2.2.2 i s t ht)

/-- The class in `U` does not change along an ambient isotopy which keeps the cores in `U`. -/
theorem setClass_image_of_isInteriorDiffeotopy {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy I Φ)
    (hb : IsBandFamily I b) (h0 : bandSet b ⊆ U) (h1 : Φ 1 '' bandSet b ⊆ U)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Φ u (b i (s, 0)) ∈ U) :
    setClass o U R A (Φ 1 '' bandSet b) = setClass o U R A (bandSet b) := by
  have e0 : bandSet (fun i p => Φ 0 (b i p)) = bandSet b := by
    rw [hΦ.zero]
    rfl
  have e1 : bandSet (fun i p => Φ 1 (b i p)) = Φ 1 '' bandSet b := bandSet_comp (Φ 1) b
  rw [← e1] at h1 ⊢
  rw [← e0] at h0 ⊢
  refine (setClass_eq_of_family (G := fun u i p => Φ u (b i p)) (fun i => ?_)
    (fun u hu => isBandFamily_comp_of_isInteriorDiffeotopy hΦ hb hu) h0 h1 hcore).symm
  exact hΦ.contMDiff.comp (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff))

/-- Thinner bands have the same class. -/
theorem setClass_thinBand (hb : IsBandFamily I b) (h : bandSet b ⊆ U) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : setClass o U R A (bandSet (thinBand w b)) = setClass o U R A (bandSet b) := by
  have hsub : bandSet (thinBand w b) ⊆ bandSet b := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    refine ⟨i, s, w * t, ?_, (thinBand_apply w b i s t).symm⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ hw1 (abs_nonneg t) ht
  obtain ⟨K, hK⟩ := hb.exists_framedLink_opens h
  obtain ⟨K', hK'⟩ := (hb.thinBand hw hw1).exists_framedLink_opens (hsub.trans h)
  rw [setClass_eq_mk hK, setClass_eq_mk hK']
  have h1 := thinBand_one b
  refine (SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.isotopicB_opens_thinBand_of_core_mem (G := fun _ => b) (a := 0) (b := 0)
      (fun i => (hb.1 i).comp contDiff_snd.contMDiff) (fun _ _ => hb) ⟨one_pos, le_rfl⟩ ⟨hw, hw1⟩
      (by rwa [h1]) (hsub.trans h) (fun _ _ i s => h ⟨i, s, 0, by simp, rfl⟩) (by rwa [h1])
      hK')).symm

/-- A smooth injective orientation-preserving map of `M` which carries the open set `V` into the
open set `U` carries classes to classes. -/
theorem map_setClass {τ : M → M} (hτ : ContMDiff I I ∞ τ) (hi : Injective τ)
    (ho : o.Preserves o τ) (hVU : ∀ x ∈ V, τ x ∈ U) (hb : IsBandFamily I b) (h : bandSet b ⊆ V) :
    SkeinModule.map (o.restrictOpens V) (o.restrictOpens U) R A
      (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) (setClass o V R A (bandSet b)) =
      setClass o U R A (τ '' bandSet b) := by
  obtain ⟨K, hK⟩ := hb.exists_framedLink_opens h
  have hs : ContMDiff I I ∞ (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) :=
    Manifold.contMDiff_opens_iff.2 (hτ.comp contMDiff_subtype_val)
  have hinj : Injective (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) := fun x y hxy =>
    Subtype.ext (hi (congrArg Subtype.val hxy))
  have hor : (o.restrictOpens V).Preserves (o.restrictOpens U)
      (fun x : V => (⟨τ x, hVU x x.2⟩ : U)) :=
    Manifold.Orientation.preserves_restrictOpens_of_eq (hτ.of_le (by simp)) (fun x => ho x)
      fun _ => rfl
  rw [setClass_eq_mk hK, SkeinModule.map_mk hs hinj hor]
  refine (setClass_eq_mk ?_).symm
  rw [FramedLink.coe_map hs hinj hor, image_image, ← hK, image_image]

end FurtherProofs.SkeinFloer
