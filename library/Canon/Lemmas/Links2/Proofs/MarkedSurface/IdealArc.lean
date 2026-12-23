/-
The ideal arcs of the proofs and the official ideal arcs, and their isotopies.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Topology.RestrictEmbedding
import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Canon.Published2.MarkedSurface.IdealArc

/-!
# Ideal arcs

An ideal arc in the sense of the proofs (`Canon.IdealArc`) is a curve of which only the part over
the closed unit interval matters.  The official notions speak about continuous maps of the closed
unit interval.  Restriction to that interval (`arcPath`) takes the ideal arcs of the proofs to the
official smooth ideal arcs that are interior arcs or boundary segments, and to all of them.

The isotopies of the proofs see only the open arc, so that neither the parametrisation nor the
direction of an arc matters.  The official isotopies keep the two ends apart.  Two ideal arcs with
the same open arc differ by a homeomorphism of the closed interval; hence two arcs are isotopic in
the sense of the proofs exactly when one is officially isotopic to the other or to the other run
backwards.

## Main results

* `Published2.Links.MarkedSurface.exists_arcPath_eq_iff`
* `Published2.Links.MarkedSurface.isInterior_iff`
* `Published2.Links.MarkedSurface.isBoundary_iff`
* `Published2.Links.MarkedSurface.isIsotopic_iff`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Published2.MarkedSurface

section Paths

variable {X : Type*} [TopologicalSpace X] {M : Set X} {γ δ : C(unitInterval, X)}

/-- The path run backwards. -/
def reversed (γ : C(unitInterval, X)) : C(unitInterval, X) :=
  γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- A path run backwards twice is the path. -/
theorem reversed_reversed (γ : C(unitInterval, X)) : reversed (reversed γ) = γ :=
  ContinuousMap.ext fun t => congrArg γ (unitInterval.symm_symm t)

/-- Reversal maps the points between the ends to points between the ends. -/
theorem symm_mem_Ioo {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 :=
  ⟨by simpa using unitInterval.symm_lt_symm.2 ht.2, by simpa using unitInterval.symm_lt_symm.2 ht.1⟩

/-- A path and the path run backwards have the same image between the ends. -/
theorem image_reversed : reversed γ '' Ioo 0 1 = γ '' Ioo 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, symm_mem_Ioo ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, symm_mem_Ioo ht, congrArg γ (unitInterval.symm_symm t)⟩

/-- The projection of the line onto the closed unit interval maps the points strictly between `0`
and `1` to points strictly between the ends. -/
theorem projIcc_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    projIcc 0 1 zero_le_one t ∈ Ioo (0 : unitInterval) 1 := by
  rw [projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]
  exact ht

/-- The projection of the line onto the closed unit interval maps the open interval onto the open
interval. -/
theorem image_projIcc : projIcc (0 : ℝ) 1 zero_le_one '' Ioo 0 1 = Ioo (0 : unitInterval) 1 :=
  Subset.antisymm (image_subset_iff.2 fun _ => projIcc_mem_Ioo)
    fun t ht => ⟨t, ht, projIcc_val zero_le_one t⟩

/-- An ideal arc is injective between its ends. -/
theorem injOn_of_isIdealArc (h : IsIdealArc M γ) : InjOn γ (Ioo 0 1) := fun s hs t ht hst =>
  congrArg Subtype.val (h.isEmbedding.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) hst)

variable [T2Space X]

/-- In a Hausdorff space a path is an ideal arc as soon as its ends are marked and it is injective
and free of marked points between them. -/
theorem isIdealArc_of_injOn (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) (hinj : InjOn γ (Ioo 0 1))
    (hM : ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∉ M) : IsIdealArc M γ := by
  refine ⟨h0, h1, hM, isEmbedding_restrict_of_injOn γ.continuous hinj fun x hx u hu hxu =>
    hM u hu ?_⟩
  rw [← hxu]
  by_cases hx0 : x = 0
  · exact hx0 ▸ h0
  · by_cases hx1 : x = 1
    · exact hx1 ▸ h1
    · exact absurd ⟨unitInterval.pos_iff_ne_zero.2 hx0, unitInterval.lt_one_iff_ne_one.2 hx1⟩ hx

/-- An ideal arc run backwards is an ideal arc. -/
theorem isIdealArc_reversed (h : IsIdealArc M γ) : IsIdealArc M (reversed γ) :=
  isIdealArc_of_injOn (by simpa [reversed] using h.one_mem) (by simpa [reversed] using h.zero_mem)
    (fun _ hs _ ht hst => unitInterval.symm_bijective.injective
      (injOn_of_isIdealArc h (symm_mem_Ioo hs) (symm_mem_Ioo ht) hst))
    fun _ ht => h.notMem _ (symm_mem_Ioo ht)

/-- Isotopic ideal arcs run backwards are isotopic. -/
theorem arcIsotopic_reversed (h : ArcIsotopic M γ δ) :
    ArcIsotopic M (reversed γ) (reversed δ) := by
  obtain ⟨F⟩ := h
  exact ⟨⟨⟨⟨fun p => F (p.1, unitInterval.symm p.2), by fun_prop⟩, fun t => F.apply_zero _,
    fun t => F.apply_one _⟩, fun s => isIdealArc_reversed (F.prop s)⟩⟩

/-- An ideal arc and its composite with an increasing homeomorphism of the closed interval are
isotopic. -/
theorem arcIsotopic_comp (h : IsIdealArc M γ) {φ : C(unitInterval, unitInterval)}
    (hφ : StrictMono φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) : ArcIsotopic M (γ.comp φ) γ := by
  refine ⟨⟨⟨⟨fun p => γ (Icc.convexComb (φ p.2) p.2 p.1), by fun_prop⟩, fun t => ?_, fun t => ?_⟩,
    fun s => ?_⟩⟩
  · simp
  · simp
  · have hmono : StrictMono fun t => Icc.convexComb (φ t) t s := fun t u htu => by
      have h1 : (t : ℝ) < u := htu
      have h2 : (φ t : ℝ) < φ u := hφ htu
      rw [← Subtype.coe_lt_coe, Icc.coe_convexComb, Icc.coe_convexComb]
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs]; linarith
      · nlinarith [s.2.2]
    have hmem : ∀ t ∈ Ioo (0 : unitInterval) 1,
        Icc.convexComb (φ t) t s ∈ Ioo (0 : unitInterval) 1 := fun t ht =>
      ⟨by simpa [h0] using hmono ht.1, by simpa [h1] using hmono ht.2⟩
    refine isIdealArc_of_injOn ?_ ?_ (fun t ht u hu htu => hmono.injective
      (injOn_of_isIdealArc h (hmem t ht) (hmem u hu) htu)) fun t ht => h.notMem _ (hmem t ht)
    · simpa [h0] using h.zero_mem
    · simpa [h1] using h.one_mem

/-- Two ideal arcs that correspond under an increasing bijection of the open interval are
isotopic. -/
theorem arcIsotopic_of_strictMono (hδ : IsIdealArc M δ)
    {ψ : Ioo (0 : unitInterval) 1 → Ioo (0 : unitInterval) 1} (hψ : StrictMono ψ)
    (hs : Function.Surjective ψ) (h : ∀ t, δ (ψ t) = γ t) : ArcIsotopic M γ δ := by
  classical
  let φ : unitInterval → unitInterval := fun t => if ht : t ∈ Ioo 0 1 then ψ ⟨t, ht⟩ else t
  have hφ : ∀ t : Ioo (0 : unitInterval) 1, φ t = ψ t := fun t => dif_pos t.2
  have h0 : φ 0 = 0 := dif_neg fun h => lt_irrefl _ h.1
  have h1 : φ 1 = 1 := dif_neg fun h => lt_irrefl _ h.2
  have hcases : ∀ t : unitInterval, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : unitInterval) 1 := fun t => by
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · by_cases ht1 : t = 1
      · exact Or.inr (Or.inl ht1)
      · exact Or.inr (Or.inr
          ⟨unitInterval.pos_iff_ne_zero.2 ht0, unitInterval.lt_one_iff_ne_one.2 ht1⟩)
  have hmono : StrictMono φ := by
    intro s t hst
    rcases hcases s with rfl | rfl | hs
    · rcases hcases t with rfl | rfl | ht
      · exact absurd hst (lt_irrefl _)
      · rw [h0, h1]; exact zero_lt_one
      · rw [h0, hφ ⟨t, ht⟩]; exact (ψ ⟨t, ht⟩).2.1
    · exact absurd hst (not_lt.2 unitInterval.le_one')
    · rcases hcases t with rfl | rfl | ht
      · exact absurd hst (not_lt.2 unitInterval.nonneg')
      · rw [h1, hφ ⟨s, hs⟩]; exact (ψ ⟨s, hs⟩).2.2
      · rw [hφ ⟨s, hs⟩, hφ ⟨t, ht⟩]; exact hψ (a := ⟨s, hs⟩) (b := ⟨t, ht⟩) hst
  have hsurj : Function.Surjective φ := fun t => by
    rcases hcases t with rfl | rfl | ht
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · obtain ⟨s, hs⟩ := hs ⟨t, ht⟩
      exact ⟨s, (hφ s).trans (congrArg Subtype.val hs)⟩
  have hc : Continuous φ := hmono.monotone.continuous_of_surjective hsurj
  have hd : Dense (Ioo (0 : unitInterval) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo (zero_ne_one' unitInterval), unitInterval.univ_eq_Icc]
  have e : γ = δ.comp ⟨φ, hc⟩ := DFunLike.coe_injective <| Continuous.ext_on hd γ.continuous
    (δ.comp ⟨φ, hc⟩).continuous fun t ht =>
      (h ⟨t, ht⟩).symm.trans (congrArg δ (hφ ⟨t, ht⟩).symm)
  rw [e]
  exact arcIsotopic_comp hδ hmono h0 h1

/-- Two ideal arcs with the same image between their ends are isotopic, up to the direction. -/
theorem arcIsotopic_of_image_eq (hγ : IsIdealArc M γ) (hδ : IsIdealArc M δ)
    (h : γ '' Ioo 0 1 = δ '' Ioo 0 1) : ArcIsotopic M γ δ ∨ ArcIsotopic M γ (reversed δ) := by
  have hr : ∀ {c : C(unitInterval, X)},
      range (fun t : Ioo (0 : unitInterval) 1 => c t) = c '' Ioo 0 1 := fun {c} =>
    (image_eq_range c _).symm
  let e : Ioo (0 : unitInterval) 1 ≃ₜ Ioo (0 : unitInterval) 1 :=
    hγ.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans (h.trans hr.symm))).trans
      hδ.isEmbedding.toHomeomorph.symm)
  have he : ∀ t, δ (e t) = γ t := fun t =>
    congrArg Subtype.val (hδ.isEmbedding.toHomeomorph.apply_symm_apply _)
  have : Inhabited (Ioo (0 : unitInterval) 1) :=
    Classical.inhabited_of_nonempty (nonempty_Ioo_subtype zero_lt_one)
  rcases e.continuous.strictMono_of_inj e.injective with hmono | hanti
  · exact Or.inl (arcIsotopic_of_strictMono hδ hmono e.surjective he)
  · refine Or.inr (arcIsotopic_of_strictMono (isIdealArc_reversed hδ)
      (ψ := fun t => ⟨unitInterval.symm (e t), symm_mem_Ioo (e t).2⟩)
      (fun s t hst => unitInterval.symm_lt_symm.2 (hanti hst)) (fun t => ?_) fun t => ?_)
    · obtain ⟨s, hs⟩ := e.surjective ⟨unitInterval.symm t, symm_mem_Ioo t.2⟩
      exact ⟨s, Subtype.ext (by simp [hs])⟩
    · exact (congrArg δ (unitInterval.symm_symm _)).trans (he t)

end Paths

section Arcs

variable {S : Canon.MarkedSurface} {a b : Canon.IdealArc S} {γ : C(unitInterval, S.carrier)}

/-- The restriction of the curve of an ideal arc to the closed unit interval. -/
def arcPath (a : Canon.IdealArc S) : C(unitInterval, S.carrier) :=
  ⟨fun t => a t, a.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩

/-- Two ideal arcs have the same restriction exactly when their curves agree on the closed unit
interval, the only part of them that matters. -/
theorem arcPath_eq_iff : arcPath a = arcPath b ↔ EqOn a b (Icc 0 1) :=
  ⟨fun h t ht => DFunLike.congr_fun h ⟨t, ht⟩, fun h => ContinuousMap.ext fun t => h t.2⟩

/-- The restriction of an ideal arc of the proofs is an official ideal arc. -/
theorem isIdealArc_arcPath (a : Canon.IdealArc S) :
    IsIdealArc (S.marked : Set S.carrier) (arcPath a) :=
  isIdealArc_of_injOn a.zero_mem a.one_mem
    (fun _ hs _ ht hst => Subtype.ext (a.injOn hs ht hst)) fun t ht => a.notMem_marked t ht

/-- The restriction of an ideal arc has the open arc as its image between the ends. -/
theorem image_arcPath (a : Canon.IdealArc S) : arcPath a '' Ioo 0 1 = a.inner := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩

/-- The restriction of an ideal arc of the proofs is an official smooth ideal arc. -/
theorem isSmoothIdealArc_arcPath (a : Canon.IdealArc S) :
    IsSmoothIdealArc (𝓡∂ 2) (S.marked : Set S.carrier) (arcPath a) := by
  refine ⟨isIdealArc_arcPath a,
    a.contMDiffOn.comp contMDiff_subtypeVal_Icc.contMDiffOn fun t ht => ht, fun t ht => ?_⟩
  have ha : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) a (t : ℝ) :=
    ((a.contMDiffOn t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero
  change Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (a ∘ Subtype.val) t)
  rw [mfderiv_comp t ha hv]
  have hi : Function.Injective (mfderiv 𝓘(ℝ) (𝓡∂ 2) a (t : ℝ)) := by
    refine (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv => ?_
    have h1 : v • mfderiv 𝓘(ℝ) (𝓡∂ 2) a (t : ℝ) (1 : ℝ) = 0 :=
      ((mfderiv 𝓘(ℝ) (𝓡∂ 2) a (t : ℝ)).map_smul v (1 : ℝ)).symm.trans
        ((congrArg (mfderiv 𝓘(ℝ) (𝓡∂ 2) a (t : ℝ)) (mul_one v)).trans hv)
    exact (smul_eq_zero.1 h1).resolve_right (a.immersion t ht)
  exact hi.comp (Manifold.injective_mfderiv_subtypeVal_Icc t)

/-- **Interior arcs.**  The interior ideal arcs of the proofs are those whose restriction is an
official interior arc. -/
theorem isInterior_iff (a : Canon.IdealArc S) :
    a.IsInterior ↔ IsInteriorArc (𝓡∂ 2) (S.marked : Set S.carrier) (arcPath a) := by
  rw [IsInteriorArc, and_iff_right (isIdealArc_arcPath a), Canon.IdealArc.IsInterior,
    ← image_arcPath]
  exact image_subset_iff

/-- **Boundary segments.**  The boundary arcs of the proofs are those whose restriction is an
official boundary segment: with the open arc its ends lie on the boundary. -/
theorem isBoundary_iff (a : Canon.IdealArc S) :
    a.IsBoundary ↔ IsBoundarySegment (𝓡∂ 2) (S.marked : Set S.carrier) (arcPath a) := by
  rw [IsBoundarySegment, and_iff_right (isIdealArc_arcPath a), Canon.IdealArc.IsBoundary,
    ← image_arcPath, image_subset_iff]
  refine ⟨fun h t => ?_, fun h t _ => h t⟩
  have := closure_minimal h
    (((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).preimage (arcPath a).continuous)
  rw [closure_Ioo (zero_ne_one' unitInterval)] at this
  exact this ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- **Ideal arcs.**  The restrictions of the ideal arcs of the proofs to the closed unit interval
are the official smooth ideal arcs that are interior arcs or boundary segments. -/
theorem exists_arcPath_eq_iff :
    (∃ a : Canon.IdealArc S, arcPath a = γ) ↔
      IsSmoothIdealArc (𝓡∂ 2) (S.marked : Set S.carrier) γ ∧
        (IsInteriorArc (𝓡∂ 2) (S.marked : Set S.carrier) γ ∨
          IsBoundarySegment (𝓡∂ 2) (S.marked : Set S.carrier) γ) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨isSmoothIdealArc_arcPath a, ?_⟩
    rw [← isInterior_iff, ← isBoundary_iff]
    exact a.interior_or_boundary.imp image_subset_iff.2 image_subset_iff.2
  · rintro ⟨⟨h, hs, hi⟩, hb⟩
    refine ⟨⟨γ ∘ projIcc 0 1 zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (γ.continuous.comp continuous_projIcc).continuousOn
    · simpa using h.zero_mem
    · simpa using h.one_mem
    · exact (injOn_of_isIdealArc h).comp ((strictMonoOn_projIcc zero_le_one).injOn.mono
        Ioo_subset_Icc_self) fun t => projIcc_mem_Ioo
    · exact fun t ht => h.notMem _ (projIcc_mem_Ioo ht)
    · exact hs.comp (contMDiffOn_projIcc.mono Ioo_subset_Icc_self) fun t => projIcc_mem_Ioo
    · intro t ht h0
      have h1 : mfderiv (𝓡∂ 1) (𝓡∂ 2) γ ⟨t, ht.1.le, ht.2.le⟩ 1 = 0 := by
        rw [← mfderivWithin_comp_projIcc_one, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        exact h0
      have h2 := mfderiv_subtypeVal_Icc_one (⟨t, ht.1.le, ht.2.le⟩ : Icc (0 : ℝ) 1)
      rw [hi _ ht (h1.trans (map_zero _).symm), map_zero] at h2
      exact zero_ne_one (α := ℝ) h2
    · exact hb.imp (fun h t ht => h.2 _ (projIcc_mem_Ioo ht)) fun h t _ => h.2 _
    · exact ContinuousMap.ext fun t => congrArg γ (projIcc_val zero_le_one t)

/-- **Isotopies.**  Two ideal arcs are isotopic in the sense of the proofs exactly when the
restriction of the first is officially isotopic to the restriction of the second or to that
restriction run backwards. -/
theorem isIsotopic_iff :
    a.IsIsotopic b ↔ ArcIsotopic (S.marked : Set S.carrier) (arcPath a) (arcPath b) ∨
      ArcIsotopic (S.marked : Set S.carrier) (arcPath a) (reversed (arcPath b)) := by
  constructor
  · rintro ⟨H, hc, hH, h0, h1⟩
    let F : C(unitInterval × unitInterval, S.carrier) :=
      ⟨fun p => H (p.1, p.2), hc.comp_continuous (by fun_prop) fun p => ⟨trivial, p.2.2⟩⟩
    have hF : ∀ s, IsIdealArc (S.marked : Set S.carrier) (F.curry s) := fun s =>
      isIdealArc_of_injOn (hH s).1 (hH s).2.1
        (fun t ht u hu htu => Subtype.ext ((hH s).2.2.1 ht hu htu)) fun t ht => (hH s).2.2.2 ht
    have hi : ∀ s, F.curry s '' Ioo 0 1 = (fun t => H (s, t)) '' Ioo 0 1 := fun s => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
    have h01 : ArcIsotopic (S.marked : Set S.carrier) (F.curry 0) (F.curry 1) :=
      ⟨⟨⟨F, fun _ => rfl, fun _ => rfl⟩, hF⟩⟩
    have hb := arcIsotopic_of_image_eq (hF 1) (isIdealArc_arcPath b)
      ((hi 1).trans (h1.trans (image_arcPath b).symm))
    rcases arcIsotopic_of_image_eq (isIdealArc_arcPath a) (hF 0)
      ((image_arcPath a).trans (h0.symm.trans (hi 0).symm)) with ha | ha
    · exact hb.imp (ha.trans <| h01.trans ·) (ha.trans <| h01.trans ·)
    · refine (hb.imp (fun h => ha.trans (arcIsotopic_reversed (h01.trans h)))
        fun h => ?_).symm
      have := ha.trans (arcIsotopic_reversed (h01.trans h))
      rwa [reversed_reversed] at this
  · have key : ∀ {γ : C(unitInterval, S.carrier)}, γ '' Ioo 0 1 = b.inner →
        ArcIsotopic (S.marked : Set S.carrier) (arcPath a) γ → a.IsIsotopic b := by
      rintro γ hγ ⟨F⟩
      have hi : ∀ c : C(unitInterval, S.carrier),
          (fun t => c (projIcc 0 1 zero_le_one t)) '' Ioo 0 1 = c '' Ioo 0 1 := fun c => by
        rw [← image_projIcc, image_image]
      refine ⟨fun p => F (p.1, projIcc 0 1 zero_le_one p.2),
        (F.continuous.comp (by fun_prop)).continuousOn, fun s => ⟨?_, ?_,
          (injOn_of_isIdealArc (F.prop s)).comp ((strictMonoOn_projIcc zero_le_one).injOn.mono
            Ioo_subset_Icc_self) fun t => projIcc_mem_Ioo,
          fun t ht => (F.prop s).notMem _ (projIcc_mem_Ioo ht)⟩, ?_, ?_⟩
      · simpa using (F.prop s).zero_mem
      · simpa using (F.prop s).one_mem
      · exact (image_congr fun t _ => F.apply_zero _).trans ((hi _).trans (image_arcPath a))
      · exact (image_congr fun t _ => F.apply_one _).trans ((hi _).trans hγ)
    rintro (h | h)
    · exact key (image_arcPath b) h
    · exact key (image_reversed.trans (image_arcPath b)) h

end Arcs

end Published2.Links.MarkedSurface
