/-
Frames of curve bundles over model families whose discs avoid a compact set.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.RelativeTangent.TestPoint

/-!
# Model families with a compact set off the discs

The curves near a stable curve `C` are glued from `C` without discs at some critical points, at the
branches and at the marks.  These discs can be made small, so a compact set that contains none of
their centres lies off the discs.  The frames of a curve bundle over such a family are open at the
curve `C`, so vectors that tend to a vector over `C` come from parameters and coordinates that
converge.

## Main results

* `GromovWitten.exists_adapted_frame`.
-/

open Set Metric Filter Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- Small scaled discs lie in a given neighbourhood of their centre. -/
theorem eventually_scaledDisc_subset {s : Cut F.crit C.nodes ⊕ Fin n} {O : Set C.carrier}
    (hO : O ∈ 𝓝 (F.center s)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t, (F.scaledCoord ht s).symm '' closedBall 0 2 ⊆ O := by
  have h0 : (0 : ℂ) ∈ (F.coord s).target := F.closedBall_subset s (by simp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (((F.coord s).continuousAt_symm h0).preimage_mem_nhds hO)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))] with t ht' ht
  rintro _ ⟨z, hz, rfl⟩
  rw [scaledCoord_symm_apply]
  refine hsub (mem_ball_zero_iff.2 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [mem_Iio] at ht'
  nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]

/-- At the centre of the family stands the curve itself, and the isomorphism is the identity on the
core. -/
theorem exists_iso_curveFamily_zero_corePoint (hN : ∃ f P r, F.Normalises f P r) :
    ∃ e, IsNodalIso C (F.curveFamily hN 0) e ∧ ∀ x ∈ F.core,
      e.toEquiv x = F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x := by
  classical
  obtain ⟨e, he, h⟩ := F.exists_iso_curveFamily_zero hN
  let h₀ : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw :=
    fun w hw x => if h : w = 0 then by subst h; exact F.baseHomeomorph.symm x
      else F.corePoint w hw x
  have key : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), ∀ x ∈ F.core,
      h₀ w hw x = F.corePoint w hw x := fun w hw x hx => by
    by_cases h : w = 0
    · subst h
      simp only [h₀, dif_pos]
      rw [F.corePoint_eq _ hx, Homeomorph.symm_apply_eq]
      exact (F.baseHomeomorph_ofCore ⟨x, hx⟩).symm
    · simp only [h₀, dif_neg h]
  exact ⟨e, he, fun x hx => (h h₀ (fun x => by simp [h₀]) x).symm.trans (key _ _ x hx)⟩

end StableMappingClass.Moduli.CoverDiscs

namespace GromovWitten

variable {g n : ℕ}

open CurveBundle.Total in
/-- **Frames with a compact set off the discs.**  For every stable curve `C` there is a finite set
`S`, with all branches and marks, such that every compact set `K` that meets `S` in marks only lies
off the discs of a model family of `C`, except those of the marks in `K`.  The discs of the marks
lie in given neighbourhoods `O i`.  An isomorphism `e` of `C` with the centre of the family is the
identity on the core, and the frames of every curve bundle over this family are open at the
coordinates that `e` gives to a vector over `C`. -/
theorem exists_adapted_frame (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ S : Set C.carrier, S.Finite ∧ C.branchSet ∪ range C.mark ⊆ S ∧
      ∀ K : Set C.carrier, IsCompact K → K ∩ S ⊆ range C.mark →
        ∀ O : Fin n → Set C.carrier, (∀ i, O i ∈ 𝓝 (C.mark i)) →
        ∃ (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r),
          (∀ s, (∀ i, s = .inr i → C.mark i ∉ K) →
            Disjoint ((F.coord s).symm '' closedBall 0 2) K) ∧
          (∀ i, (F.coord (.inr i)).symm '' closedBall 0 2 ⊆ O i) ∧
          ∃ e, ∃ he : IsNodalIso C (F.curveFamily hN 0) e, (∀ x ∈ F.core,
            e.toEquiv x = F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x) ∧
          ∀ {ι : Type} [Finite ι] {w : ι → ℕ} (V : CurveBundle g n w) (v : V.fibre C),
            ofFrame V F hN (0, V.frame F hN 0 (V.map e he v)) = mk v ∧ 𝓝 (mk v) ≤
              Filter.map (ofFrame V F hN) (𝓝 (0, V.frame F hN 0 (V.map e he v))) := by
  classical
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * Module.finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  have := (hF.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F', r', hF', hsep⟩ := hF.exists_separate
  refine ⟨range F'.center, finite_range _, ?_, fun K hK hKS O hO => ?_⟩
  · rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, F'.coord_branch j false⟩, ⟨_, F'.coord_branch j true⟩, ⟨_, F'.coord_mark i⟩]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s, (∀ i, s = .inr i → C.mark i ∉ K) → ∀ ht : 0 < t,
      (F'.scaledCoord ht s).symm '' closedBall 0 2 ⊆ Kᶜ := eventually_all.2 fun s => by
    by_cases hs : ∀ i, s = .inr i → C.mark i ∉ K
    · refine (F'.eventually_scaledDisc_subset
        (hK.isClosed.isOpen_compl.mem_nhds fun hsK => ?_)).mono fun t ht _ => ht
      obtain ⟨i, hi⟩ := hKS ⟨hsK, mem_range_self s⟩
      exact hs i (F'.center_injective (hi.symm.trans (F'.coord_mark i).symm)) (hi ▸ hsK)
    · exact Eventually.of_forall fun t h => absurd h hs
  have hevO : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ∀ ht : 0 < t,
      (F'.scaledCoord ht (.inr i)).symm '' closedBall 0 2 ⊆ O i := eventually_all.2 fun i =>
    F'.eventually_scaledDisc_subset (by
      rw [show F'.center (.inr i) = C.mark i from F'.coord_mark i]
      exact hO i)
  obtain ⟨t, ⟨ht, ht1⟩, htK, htO⟩ :=
    ((eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun (t : ℝ) (h : t ∈ Ioc 0 1) => h).and
      (hev.and hevO)).exists
  have hsub := F'.testSet_subset_shrink ht ht1 (3 / 2)
  obtain ⟨k, h, Λ, U, H, hh, hU⟩ := ((hF'.shrink ht ht1).exists_isSliceData hf0 hg hmany).2
    fun γ hγ δ hδ hne => (hsep γ hγ δ hδ hne).imp fun x hx => ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩
  obtain ⟨c, h0, -, -, -, X, hX⟩ := exists_curveChart_of_isSliceData H hh hU
    (hF'.shrink ht ht1) hf0 ((hF'.shrink ht ht1).hasExpectedDimension_zero hf0 hmany)
  have hN : ∃ f P r, (F'.shrink ht ht1).Normalises f P r := ⟨_, _, _, hF'.shrink ht ht1⟩
  obtain ⟨e, he, hcore⟩ := (F'.shrink ht ht1).exists_iso_curveFamily_zero_corePoint hN
  refine ⟨F'.shrink ht ht1, hN, fun s hs => disjoint_left.2 fun x hx hxK => htK s hs ht hx hxK,
    fun i => htO i ht, e, he, hcore, fun {ι} _ {w} V v => ?_⟩
  let IsOpenFrame : (Σ C : StableNodalCurve g n, CoverDiscs C) → Prop := fun A =>
    ∀ (hN : ∃ f P r, A.2.Normalises f P r) (y : ι → ℂ),
      𝓝 (ofFrame V A.2 hN (0, y)) ≤ Filter.map (ofFrame V A.2 hN) (𝓝 (0, y))
  have hopen : IsOpenFrame ⟨C, F'.shrink ht ht1⟩ :=
    hX ▸ (fun _ y => nhds_le_map_ofFrame X y : IsOpenFrame ⟨X.centre, X.discs⟩)
  have hv : ofFrame V (F'.shrink ht ht1) hN (0, V.frame _ hN 0 (V.map e he v)) = mk v :=
    mk_eq_mk_iff.2 ⟨_, he.symm, by rw [LinearEquiv.symm_apply_apply, V.map_symm_map]⟩
  exact ⟨hv, hv ▸ hopen hN _⟩

end GromovWitten
