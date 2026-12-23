/-
Isotopies of a punctured surface extend to the closed surface and fix the punctures.
-/
import Canon.Lemmas.Checks.MarkedSurface.AmbientIsotopy
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport

/-!
# Isotopic arcs in the closed surface

An isotopy of a punctured surface extends to the closed surface, where it fixes the punctures.  Isotopic arcs
therefore run to the same punctures.
-/

namespace Published2.ArcGraph

open Set Topology Teichmuller unitInterval

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [CompactSpace Sbar] [T2Space Sbar]
  [LocallyConnectedSpace Sbar] {ι : S → Sbar}

/-- A homeomorphism of the punctured surface that is isotopic to the identity is the end of an isotopy of the
closed surface that fixes the punctures. -/
theorem exists_isotopy_extension (hι : IsEmbedding ι) (hf : (range ι)ᶜ.Finite) {h : S ≃ₜ S}
    (hh : h.IsotopicB (Homeomorph.refl S)) :
    ∃ H : I → Sbar ≃ₜ Sbar, Continuous (fun x : I × Sbar => H x.1 x.2) ∧ H 0 = Homeomorph.refl Sbar ∧
      (∀ t, ∀ x ∉ range ι, H t x = x) ∧ ∀ x, H 1 (ι x) = ι (h x) := by
  obtain ⟨K⟩ := ContinuousMap.HomotopicWith.symm hh
  have hK : ∀ t, IsHomeomorph fun x => K (t, x) := K.prop'
  let e : S ≃ₜ ↥((range ι)ᶜ)ᶜ := hι.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  have he (x : S) : (e x : Sbar) = ι x := rfl
  let g := fun t : I => e.symm.trans ((hK t).homeomorph.trans e)
  have hg : Continuous fun x : I × ↥((range ι)ᶜ)ᶜ => g x.1 x.2 :=
    e.continuous.comp (K.continuous.comp (continuous_id.prodMap e.symm.continuous))
  obtain ⟨H, hH, h0, hfix, hHg⟩ := Checks.MarkedSurface.exists_isotopy_of_compl hf hg
    (Homeomorph.ext fun x => (congrArg e (K.apply_zero _)).trans (e.apply_symm_apply x))
  refine ⟨H, hH, h0, fun t x hx => hfix t x hx, fun x => ?_⟩
  rw [← he, hHg]
  show ι (K (1, e.symm (e x))) = _
  rw [e.symm_apply_apply, K.apply_one]
  rfl

/-- Isotopic arcs run to the same punctures. -/
theorem mem_closure_iff_of_mk_eq (hι : IsEmbedding ι) (hf : (range ι)ᶜ.Finite) {A B : Set S}
    (h : IsotopyClass.mk A = IsotopyClass.mk B) {q : Sbar} (hq : q ∉ range ι) :
    q ∈ closure (ι '' A) ↔ q ∈ closure (ι '' B) := by
  obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq h
  obtain ⟨H, -, -, hfix, hH⟩ := exists_isotopy_extension hι hf hk
  have h1 : ι '' (k '' A) = H 1 '' (ι '' A) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => (hH x).symm
  rw [h1, ← (H 1).image_closure]
  constructor
  · exact fun h => ⟨q, h, hfix 1 q hq⟩
  · rintro ⟨x, hx, hxq⟩
    rwa [← (H 1).injective (hxq.trans (hfix 1 q hq).symm)]

/-- A set isotopic to an ideal arc is an ideal arc. -/
theorem isIdealArc_of_mk_eq (hι : IsEmbedding ι) (hf : (range ι)ᶜ.Finite) {A B : Set S}
    (h : IsotopyClass.mk A = IsotopyClass.mk B) (hA : IsIdealArc ι A) : IsIdealArc ι B := by
  obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq h
  obtain ⟨H, -, -, hfix, hH⟩ := exists_isotopy_extension hι hf hk
  have hlim {a : ℝ → S} {l : Filter ℝ} : (∃ q, q ∉ range ι ∧ Filter.Tendsto (fun t => ι (a t)) l (𝓝 q)) →
      ∃ q, q ∉ range ι ∧ Filter.Tendsto (fun t => ι (k (a t))) l (𝓝 q) := by
    rintro ⟨q, hq, hl⟩
    have h1 := ((H 1).continuous.tendsto q).comp hl
    rw [hfix 1 q hq] at h1
    exact ⟨q, hq, h1.congr fun t => hH _⟩
  obtain ⟨a, ha, rfl, h0, h1, hd⟩ := hA
  refine ⟨(k : C(S, S)).comp a, k.isEmbedding.comp ha, range_comp k a, hlim h0, hlim h1, ?_⟩
  rintro ⟨d, hde, hdc, hdo⟩
  have himg : ι '' (k '' range a) = H 1 '' (ι '' range a) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => (hH x).symm
  refine hd ⟨((H 1).symm : C(Sbar, Sbar)).comp d, (H 1).symm.isEmbedding.comp hde, ?_, ?_⟩
  · have h2 : (H 1).symm '' (d '' {z | ‖(z : ℂ)‖ = 1}) = closure (ι '' range a) := by
      rw [hdc, himg, ← (H 1).image_closure, ← image_comp]
      simp
    rw [← h2, ← image_comp]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hdo ⟨z, hz, rfl⟩
    refine ⟨k.symm x, (H 1).injective ?_⟩
    rw [hH, k.apply_symm_apply, hx]
    exact ((H 1).apply_symm_apply _).symm

end Published2.ArcGraph
