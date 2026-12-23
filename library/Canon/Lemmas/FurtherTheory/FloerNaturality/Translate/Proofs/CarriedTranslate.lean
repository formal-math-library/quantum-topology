/-
Lemmas only: small translates under diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.CarriedWaves
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Supply
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Small translates under diffeomorphisms

An orientation preserving diffeomorphism that fixes the circles and the basepoints of a
multi-diagram carries further families to further families and small translates to small
translates, which need not be near the family any more.

## Main results

* `FurtherTheory.FloerNaturality.isFurtherFamily_diffeomorph_comp`: the further families.
* `FurtherTheory.FloerNaturality.isWaveTranslate_diffeomorph_comp`: the translates.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.Conjugation
  Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} (φ : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface)
  (hφ : ∀ i m t, φ (M.curve i m t) = M.curve i m t) (hw : ∀ m, φ (M.w m) = M.w m)

include hφ hw in
/-- **Further families are carried along.** -/
theorem isFurtherFamily_diffeomorph_comp {c : Fin M.d → Circle → M.Surface}
    (h : M.IsFurtherFamily c) : M.IsFurtherFamily fun m => φ ∘ c m := by
  have hinj : Injective ⇑φ := φ.injective
  have hbij : Bijective ⇑φ := φ.bijective
  have hc : circleSet (fun m => φ ∘ c m) = φ '' circleSet c := HS.circleSet_diffeomorph_comp φ c
  have hcurve : ∀ i, M.curve i = fun m => φ ∘ M.curve i m := fun i =>
    funext₂ fun m t => (hφ i m t).symm
  have hM : ∀ i, circleSet (M.curve i) = φ '' circleSet (M.curve i) := fun i => by
    rw [← HS.circleSet_diffeomorph_comp φ, ← hcurve]
  refine ⟨fun m => (h.isSmoothEmbedding m).diffeomorph_comp φ, fun m m' hm => ?_, fun m hm => ?_,
    fun p hp => ?_, fun i => ?_, fun i j hij => ?_⟩
  · simp only [range_comp]
    exact (disjoint_image_iff hinj).2 (h.disjoint hm)
  · rw [hc, ← hw m, hinj.mem_set_image] at hm
    exact h.w_notMem m hm
  · obtain ⟨q, rfl⟩ := hbij.surjective p
    rw [hc, hinj.mem_set_image] at hp
    have hq : φ '' connectedComponentIn (circleSet c)ᶜ q =
        connectedComponentIn (φ '' (circleSet c)ᶜ) (φ q) :=
      φ.toHomeomorph.image_connectedComponentIn hp
    rw [hc, ← image_compl_eq hbij, ← hq]
    refine (existsUnique_congr fun m => ?_).1 (h.component q hp)
    conv_rhs => rw [← hw m]
    exact hinj.mem_set_image.symm
  · rw [hcurve]
    exact MOV.crosses_comp φ (fun m => (M.curve_isSmoothEmbedding i m).contMDiff)
      (fun m => (h.isSmoothEmbedding m).contMDiff) (h.crosses i)
  · rw [hc, hM i, hM j, ← image_inter hinj, ← image_inter hinj, h.no_triple i j hij, image_empty]

section Surfaces

variable {S : Type} [TopologicalSpace S] {d : ℕ} (e : S ≃ₜ S) {a b : Fin d → Circle → S}

/-- The common points of the tori of two families and of their images. -/
def carriedGenerators {a' b' : Fin d → Circle → S} (ha : ∀ m, a' m = e ∘ a m)
    (hb : ∀ m, b' m = e ∘ b m) : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
      ↥(torus (range ∘ a') ∩ torus (range ∘ b')) :=
  (symHomeomorph e d).toEquiv.subtypeEquiv fun x => by
    have h : ∀ {c c' : Fin d → Circle → S}, (∀ m, c' m = e ∘ c m) →
        symHomeomorph e d '' torus (range ∘ c) = torus (range ∘ c') := fun {c c'} hc =>
      image_torus e (σ := Equiv.refl _) fun k => by
        rw [comp_apply, hc, range_comp]
        rfl
    rw [← h ha, ← h hb]
    exact and_congr (symHomeomorph e d).injective.mem_set_image.symm
      (symHomeomorph e d).injective.mem_set_image.symm

/-- Points in all components off a set are carried to points in all components off its image. -/
theorem exists_mem_component_image {Γ Q : Set S}
    (h : ∀ x ∉ Γ, ∃ z ∈ Q, z ∈ connectedComponentIn Γᶜ x) :
    ∀ x ∉ e '' Γ, ∃ z ∈ e '' Q, z ∈ connectedComponentIn (e '' Γ)ᶜ x := by
  intro x hx
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image] at hx
  obtain ⟨z, hz, hzx⟩ := h x hx
  refine ⟨e z, mem_image_of_mem e hz, ?_⟩
  rw [← image_compl_eq e.bijective, ← e.image_connectedComponentIn hx]
  exact mem_image_of_mem e hzx

/-- Points that see all regions are carried to such points. -/
theorem meetsEveryRegion_image {Q : Set S} (h : MeetsEveryRegion (range ∘ a) (range ∘ b) Q) :
    MeetsEveryRegion (range ∘ fun m => e ∘ a m) (range ∘ fun m => e ∘ b m) (e '' Q) := by
  have := exists_mem_component_image e h
  simp only [image_iUnion, image_union, comp_apply, ← range_comp] at this
  exact this

end Surfaces

/-- The copies of a translate for given families. -/
theorem IsWaveTranslate.exists_copies {D : MultiDiagram N} {G : Fin D.d → ℝ × ℝ → D.Surface}
    {v v' : ℝ × ℝ} {i j l : Fin N} (H : IsWaveTranslate D G v v' i j l)
    {a b c : Fin D.d → Circle → D.Surface} (hi : D.curve i = a) (hj : D.curve j = b)
    (hl : D.curve l = c) :
    ∃ ε > 0, ∃ e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
        ↥(torus (range ∘ a) ∩ torus (range ∘ c)), ∀ x,
      ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface), x.1 = SymmetricProductSpace.mk r ∧
        (e x).1 = SymmetricProductSpace.mk r' ∧
        ∀ k, HasWaveRegion' G a ε v v' k (τ k) (r k) (r' k) ∧
          HasWaveRegion' G a ε v' v k (τ k) (r' k) (r k) := by
  subst hi hj hl
  exact H.copies

variable (hpos : IsOrientationPreservingOn φ univ)

include hpos in
/-- **Small translates are carried along.** -/
theorem isWaveTranslate_diffeomorph_comp {c : Fin M.d → Circle → M.Surface}
    (h : M.IsFurtherFamily c) {G : Fin M.d → ℝ × ℝ → M.Surface} {v v' : ℝ × ℝ} {i j : Fin N}
    (H : IsWaveTranslate (M.addFamily h) G v v' i.castSucc j.castSucc (Fin.last N)) :
    IsWaveTranslate (M.addFamily (isFurtherFamily_diffeomorph_comp φ hφ hw h)) (fun m => φ ∘ G m)
      v v' i.castSucc j.castSucc (Fin.last N) := by
  have hinj : Injective ⇑φ := φ.injective
  have hcurve : ∀ i, M.curve i = fun m => φ ∘ M.curve i m := fun i =>
    funext₂ fun m t => (hφ i m t).symm
  have hj : M.curve j = bandCurve G v := by simpa using H.curve_eq
  have hl : c = bandCurve G v' := by simpa using H.curve_eq'
  obtain ⟨Q, hQ, hwQ, hG, hoff, h₁, h₂⟩ := H.marks
  obtain ⟨ε, hε, e, he⟩ := H.exists_copies (a := M.curve i) (by simp) H.curve_eq H.curve_eq'
  have hi : (M.addFamily h).curve i.castSucc = M.curve i := by simp
  rw [hi] at h₁ h₂ hoff
  rw [H.curve_eq] at h₁
  rw [H.curve_eq'] at h₂
  have hQw : range M.w ⊆ φ '' Q := by
    rintro _ ⟨m, rfl⟩
    exact ⟨M.w m, hwQ ⟨m, rfl⟩, hw m⟩
  have hv : ∀ m, Continuous (bandCurve G v m) := fun m =>
    hj ▸ (M.curve_isSmoothEmbedding j m).contMDiff.continuous
  have hv' : ∀ m, Continuous (bandCurve G v' m) := fun m =>
    hl ▸ (h.isSmoothEmbedding m).contMDiff.continuous
  have ha : ∀ k, (fun m => φ ∘ M.curve i m) k = φ.toHomeomorph ∘ M.curve i k := fun k => rfl
  have hb : ∀ u k, bandCurve (fun m => φ ∘ G m) u k = φ.toHomeomorph ∘ bandCurve G u k :=
    fun u k => rfl
  refine isWaveTranslate_of_copies (D := M.addFamily (isFurtherFamily_diffeomorph_comp φ hφ hw h))
    (G := fun m => φ ∘ G m) (i := i.castSucc) (j := j.castSucc) (l := Fin.last N)
    (a := fun m => φ ∘ M.curve i m) H.lt_one H.lt_one' H.ne (by simpa using hcurve i)
    ?_ ?_ (hQ.image φ) hQw (isBandFamily_diffeomorph_comp φ hG) ?_
    (meetsEveryRegion_image φ.toHomeomorph h₁) (meetsEveryRegion_image φ.toHomeomorph h₂) hε
    ⟨(carriedGenerators φ.toHomeomorph ha (hb v)).symm.trans
      (e.trans (carriedGenerators φ.toHomeomorph ha (hb v'))), fun x => ?_⟩
  · simp only [Fin.snoc_castSucc]
    exact hj ▸ hcurve j
  · simp only [Fin.snoc_last]
    exact hl ▸ rfl
  · rintro _ ⟨p, hp, rfl⟩ hm
    rw [HS.circleSet_diffeomorph_comp, hinj.mem_set_image] at hm
    exact hoff p hp hm
  · obtain ⟨y, rfl⟩ := (carriedGenerators φ.toHomeomorph ha (hb v)).surjective x
    obtain ⟨τ, r, r', hy, hy', hr⟩ := he y
    refine ⟨τ, φ ∘ r, φ ∘ r', ?_, ?_, fun k => ⟨?_, ?_⟩⟩
    · show symHomeomorph φ.toHomeomorph _ y.1 = _
      rw [hy]
      exact symHomeomorph_mk _ r
    · rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
      show symHomeomorph φ.toHomeomorph _ (e y).1 = _
      rw [hy']
      exact symHomeomorph_mk _ r'
    · exact hasWaveRegion_diffeomorph_comp φ hpos hG.isBand
        (fun k => (M.curve_isSmoothEmbedding i k).contMDiff.continuous) hε (hv _) (hv' _) (hr k).1
    · exact hasWaveRegion_diffeomorph_comp φ hpos hG.isBand
        (fun k => (M.curve_isSmoothEmbedding i k).contMDiff.continuous) hε (hv' _) (hv _) (hr k).2

end FurtherTheory.FloerNaturality

end
