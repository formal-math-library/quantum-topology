/-
Isotopic curve diagrams are joined by one smooth family.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Reparam

/-!
# Families of diagrams

Two curve diagrams are isotopic in the sense of the proofs if a chain of smooth families of diagrams
leads from one to the other, each ending at a diagram with the same points as the next one.  One
family is enough, and it can be chosen to end at the curves of the second diagram, up to their
numbering and directions.

## Main definitions and results

* `Published2.Links.MarkedSurface.IsDiagramFamily`: smooth families of transverse multicurves.
* `Published2.Links.MarkedSurface.IsJoined`: the diagrams are joined by one family.
* `Published2.Links.MarkedSurface.isIsotopic_iff_isJoined`: this is isotopy.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {m n : ℕ}

/-- A **smooth family of transverse multicurves** with the given arcs and loops. -/
structure IsDiagramFamily (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (a i))
  isTransverse : ∀ s, IsTransverseMulticurve S a fun i => Φ i s

/-- The families of diagrams of the proofs. -/
theorem isFamilyFrom_iff {D : CurveDiagram S} {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier} :
    D.IsFamilyFrom Φ ↔
      IsDiagramFamily D.isArc Φ ∧ ∀ i, EqOn (Φ i 0) (D.curve i) (paramDomain (D.isArc i)) := by
  have h : (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
      (univ ×ˢ paramDomain (D.isArc i))) ↔ ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => Φ i p.1 p.2) (univ ×ˢ paramDomain (D.isArc i)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact ⟨fun hΦ => ⟨⟨h.1 hΦ.1, hΦ.2.1⟩, hΦ.2.2⟩, fun hΦ => ⟨h.2 hΦ.1.1, hΦ.1.2, hΦ.2⟩⟩

/-- A family stays one when its times are changed, its curves are numbered anew and their parameters
are changed, differently at different times. -/
theorem IsDiagramFamily.comp {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
    (h : IsDiagramFamily a Φ) {a' : Fin m → Bool} (e : Fin m ≃ Fin n) (hA : ∀ i, a (e i) = a' i)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {r : Fin m → Bool} {w : Fin m → ℝ → ℝ → ℝ}
    (hw : ∀ i s, IsParamChange (a' i) (r i) (w i s))
    (hws : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => w i p.1 p.2) (univ ×ˢ paramDomain (a' i))) :
    IsDiagramFamily a' fun i s t => Φ (e i) (u s) (w i s t) := by
  refine ⟨fun i => ?_, fun s => isTransverseMulticurve_comp ((h.isTransverse (u s)).comp_equiv e hA)
    fun i => hw i s⟩
  have h1 := h.contMDiffOn (e i)
  rw [hA] at h1
  exact h1.comp ((hu.comp contDiff_fst).contDiffOn.prodMk (hws i)).contMDiffOn
    fun p hp => ⟨trivial, (hw i p.1).mapsTo_paramDomain hp.2⟩

/-- The diagrams are **joined by one smooth family**, which ends at the curves of the second one,
up to their numbering and directions. -/
def IsJoined (D D' : CurveDiagram S) : Prop :=
  ∃ (e : Fin D.numCurves ≃ Fin D'.numCurves) (r : Fin D.numCurves → Bool)
    (Φ : Fin D.numCurves → ℝ → ℝ → S.carrier), IsDiagramFamily D.isArc Φ ∧ ∀ i,
      D'.isArc (e i) = D.isArc i ∧ ∀ t ∈ paramDomain (D.isArc i),
        Φ i 0 t = D.curve i t ∧ Φ i 1 t = D'.curve (e i) (bif r i then 1 - t else t)

/-- The constant family of a diagram. -/
theorem isDiagramFamily_const (D : CurveDiagram S) :
    IsDiagramFamily D.isArc fun i _ => D.curve i :=
  ⟨fun i => (D.isTransverse.contMDiffOn i).comp contDiff_snd.contMDiff.contMDiffOn
    fun _ hp => hp.2, fun _ => D.isTransverse⟩

/-- The change of direction is smooth in time and parameter together. -/
theorem contDiffOn_turn (r : Bool) (s : Set (ℝ × ℝ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => bif r then 1 - p.2 else p.2) s := by
  cases r
  exacts [contDiff_snd.contDiffOn, (contDiff_const.sub contDiff_snd).contDiffOn]

/-- Diagrams with the same points are joined. -/
theorem isJoined_of_image_eq {D D' : CurveDiagram S} (h : D.image = D'.image) : IsJoined D D' := by
  obtain ⟨e, r, w, H⟩ := exists_paramChange_of_image_eq h
  refine ⟨e, r, _, (isDiagramFamily_const D').comp e (fun i => (H i).1) contDiff_id
    (w := fun i s t => (1 - Real.smoothTransition s) * w i t +
      Real.smoothTransition s * (bif r i then 1 - t else t))
    (fun i s => (H i).2.1.lerp (isParamChange_turn _ _)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩) fun i => ?_,
    fun i => ⟨(H i).1, fun t ht => ⟨?_, ?_⟩⟩⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).contDiffOn.mul ((H i).2.1.contDiffOn.comp
      contDiff_snd.contDiffOn fun p hp => hp.2)).add (h1.contDiffOn.mul (contDiffOn_turn _ _))
  · simpa using (H i).2.2 t ht
  · simp

/-- Joining is symmetric. -/
theorem IsJoined.symm {D D' : CurveDiagram S} (h : IsJoined D D') : IsJoined D' D := by
  obtain ⟨e, r, Φ, hΦ, H⟩ := h
  have hA : ∀ i, D.isArc (e.symm i) = D'.isArc i := fun i => by
    rw [← (H (e.symm i)).1, e.apply_symm_apply]
  refine ⟨e.symm, fun i => r (e.symm i), _, hΦ.comp e.symm hA (contDiff_const.sub contDiff_id)
    (u := fun s => 1 - s) (r := fun i => r (e.symm i))
    (w := fun i _ t => bif r (e.symm i) then 1 - t else t) (fun i s => isParamChange_turn _ _)
    fun i => contDiffOn_turn _ _, fun i => ⟨hA i, fun t ht => ⟨?_, ?_⟩⟩⟩
  · have h1 := (isParamChange_turn (D'.isArc i) (r (e.symm i))).mapsTo_paramDomain ht
    rw [sub_zero, ((H (e.symm i)).2 _ (by rw [hA]; exact h1)).2, e.apply_symm_apply]
    cases r (e.symm i) <;> simp
  · have h1 := (isParamChange_turn (D'.isArc i) (r (e.symm i))).mapsTo_paramDomain ht
    rw [sub_self, ((H (e.symm i)).2 _ (by rw [hA]; exact h1)).1]

/-- Two families that agree around the time one half make up one family. -/
theorem IsDiagramFamily.glue {a : Fin n → Bool} {Φ Ψ : Fin n → ℝ → ℝ → S.carrier}
    (hΦ : IsDiagramFamily a Φ) (hΨ : IsDiagramFamily a Ψ)
    (h : ∀ i, ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ t ∈ paramDomain (a i), Φ i s t = Ψ i s t) :
    IsDiagramFamily a fun i s => if s ≤ 1 / 2 then Φ i s else Ψ i s := by
  refine ⟨fun i => ?_, fun s => ?_⟩
  · rintro ⟨s, t⟩ ⟨-, ht⟩
    have hfst : ∀ {U : Set ℝ}, IsOpen U → s ∈ U →
        ∀ᶠ p : ℝ × ℝ in 𝓝[univ ×ˢ paramDomain (a i)] (s, t), p.1 ∈ U ∧ p.2 ∈ paramDomain (a i) :=
      fun hU hs => ((continuous_fst.continuousAt.eventually (hU.mem_nhds hs)).filter_mono
        nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin.mono fun p hp => hp.2)
    rcases lt_or_ge s (3 / 4) with hs | hs
    · have he : ∀ s' < (3 / 4 : ℝ), ∀ t ∈ paramDomain (a i),
          (if s' ≤ 1 / 2 then Φ i s' else Ψ i s') t = Φ i s' t := fun s' hs' t ht => by
        split_ifs with h'
        · rfl
        · exact (h i s' ⟨by linarith, hs'⟩ t ht).symm
      exact (hΦ.contMDiffOn i (s, t) ⟨trivial, ht⟩).congr_of_eventuallyEq
        ((hfst isOpen_Iio hs).mono fun p hp => he _ hp.1 _ hp.2) (he s hs t ht)
    · have he : ∀ s' > (1 / 4 : ℝ), ∀ t ∈ paramDomain (a i),
          (if s' ≤ 1 / 2 then Φ i s' else Ψ i s') t = Ψ i s' t := fun s' hs' t ht => by
        split_ifs with h'
        · exact h i s' ⟨hs', by linarith⟩ t ht
        · rfl
      exact (hΨ.contMDiffOn i (s, t) ⟨trivial, ht⟩).congr_of_eventuallyEq
        ((hfst isOpen_Ioi (by linarith : 1 / 4 < s)).mono fun p hp => he _ hp.1 _ hp.2)
        (he s (by linarith) t ht)
  · by_cases hs : s ≤ 1 / 2
    · simpa only [hs, if_true] using hΦ.isTransverse s
    · simpa only [hs, if_false] using hΨ.isTransverse s

/-- Joining is transitive. -/
theorem IsJoined.trans {D D' D'' : CurveDiagram S} (h : IsJoined D D') (h' : IsJoined D' D'') :
    IsJoined D D'' := by
  obtain ⟨e, r, Φ, hΦ, H⟩ := h
  obtain ⟨e', r', Ψ, hΨ, H'⟩ := h'
  have hσ : ∀ k : ℝ, ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (4 * s - k) := fun k =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h0 : ∀ s k : ℝ, 4 * s ≤ k → Real.smoothTransition (4 * s - k) = 0 := fun s k h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ s k : ℝ, k + 1 ≤ 4 * s → Real.smoothTransition (4 * s - k) = 1 := fun s k h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hturn := fun i => (isParamChange_turn (D.isArc i) (r i)).mapsTo_paramDomain
  refine ⟨e.trans e', fun i => r i ^^ r' (e i), _,
    (hΦ.comp (Equiv.refl _) (fun _ => rfl) (hσ 0) (r := fun _ => false)
      (w := fun _ _ t => bif false then 1 - t else t) (fun i s => isParamChange_turn _ _)
      fun i => contDiffOn_turn _ _).glue
    (hΨ.comp e (fun i => (H i).1) (hσ 3) (r := r) (w := fun i _ t => bif r i then 1 - t else t)
      (fun i s => isParamChange_turn _ _) fun i => contDiffOn_turn _ _) fun i s hs t ht => ?_,
    fun i => ⟨(H' (e i)).1.trans (H i).1, fun t ht => ⟨?_, ?_⟩⟩⟩
  · have ht' : (bif r i then 1 - t else t) ∈ paramDomain (D'.isArc (e i)) := by
      rw [(H i).1]; exact hturn i ht
    rw [h1 s 0 (by linarith [hs.1]), h0 s 3 (by linarith [hs.2]), ((H' (e i)).2 _ ht').1]
    exact ((H i).2 t ht).2
  · rw [if_pos (by norm_num), h0 0 0 (by norm_num)]
    exact ((H i).2 t ht).1
  · have ht' : (bif r i then 1 - t else t) ∈ paramDomain (D'.isArc (e i)) := by
      rw [(H i).1]; exact hturn i ht
    rw [if_neg (by norm_num), h1 1 3 (by norm_num), ((H' (e i)).2 _ ht').2]
    show D''.curve (e' (e i)) _ = D''.curve (e' (e i)) (bif r i ^^ r' (e i) then 1 - t else t)
    cases r i <;> cases r' (e i) <;> simp

/-- **Isotopic diagrams are joined by one smooth family** of diagrams. -/
theorem isIsotopic_iff_isJoined {D D' : CurveDiagram S} : D.IsIsotopic D' ↔ IsJoined D D' := by
  constructor
  · intro h
    induction h with
    | rel D D' h =>
      obtain ⟨Φ, hΦ, h1⟩ := h
      obtain ⟨hΦ, h0⟩ := isFamilyFrom_iff.1 hΦ
      let D₁ : CurveDiagram S := ⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.isTransverse 1⟩
      exact IsJoined.trans (D' := D₁) ⟨Equiv.refl _, fun _ => false, Φ, hΦ, fun i =>
        ⟨rfl, fun t ht => ⟨h0 i ht, rfl⟩⟩⟩ (isJoined_of_image_eq h1)
    | refl => exact isJoined_of_image_eq rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro ⟨e, r, Φ, hΦ, H⟩
    refine .rel _ _ ⟨Φ, isFamilyFrom_iff.2 ⟨hΦ, fun i t ht => ((H i).2 t ht).1⟩,
      iUnion_congr_of_surjective e e.surjective fun i => ?_⟩
    have hbij := isParamChange_turn (D.isArc i) (r i)
    show D'.curve (e i) '' paramDomain (D'.isArc (e i)) = Φ i 1 '' paramDomain (D.isArc i)
    rw [(H i).1]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, hbij.mapsTo_paramDomain ht, (((H i).2 _ (hbij.mapsTo_paramDomain ht)).2).trans ?_⟩
      congr 1
      cases r i <;> simp
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hbij.mapsTo_paramDomain ht, (((H i).2 t ht).2).symm⟩

end Published2.Links.MarkedSurface
