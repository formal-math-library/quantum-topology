/-
An arc through one side of a cell closes up to a curve of which the other side is a crosscut.
-/
import Canon.Lemmas.Jordan.ArcAccess
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Jordan.Subdivision

/-!
# Completing a bigon to a crosscut

Let two arcs `U` and `L` with common ends bound a cell of the plane and let `U` be the middle of an
arc `α` that meets the cell in `U` alone. The arc `α` and the cell do not separate the plane, so
the ends of `α` are joined by an arc `ρ` off the cell, and `α ∪ ρ` is a Jordan curve. The arc `L`
runs inside or outside it; in the second case the inversion about an inner point brings it inside.

## Main results

* `Jordan.exists_isCut_completion`
-/

open Set Metric

namespace Jordan

/-- The complement of the cell of a Jordan curve is its outside. -/
theorem compl_cell (J : Set ℂ) : (cell J)ᶜ = outside J := by
  ext z
  constructor
  · exact fun hz => (mem_inside_or_mem_outside fun h => hz (subset_cell J h)).resolve_left
      fun h => hz (inside_subset_cell J h)
  · exact fun hz h => (disjoint_cell_outside J).le_bot ⟨h, hz⟩

/-- The inversion about `p`, as an open partial homeomorphism of the plane less `p`. -/
noncomputable def inversionChart (p : ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun := PlaneCurve.inversion p
  invFun := PlaneCurve.inversion p
  source := {p}ᶜ
  target := {p}ᶜ
  map_source' _ hz h := hz ((PlaneCurve.inversion_involutive p).injective
    ((mem_singleton_iff.1 h).trans (PlaneCurve.inversion_self p).symm))
  map_target' _ hz h := hz ((PlaneCurve.inversion_involutive p).injective
    ((mem_singleton_iff.1 h).trans (PlaneCurve.inversion_self p).symm))
  left_inv' z _ := PlaneCurve.inversion_involutive p z
  right_inv' z _ := PlaneCurve.inversion_involutive p z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := PlaneCurve.continuousOn_inversion p
  continuousOn_invFun := PlaneCurve.continuousOn_inversion p

/-- **Completion to a crosscut.** The middle `U` of an arc that meets the cell of `U ∪ L` in `U`
alone becomes, after closing the arc up off the cell and possibly an inversion, one side of a
Jordan curve with the crosscut `L`. -/
theorem exists_isCut_completion {k : ℝ → ℂ} {A a b B : ℝ} (hAa : A < a) (hab : a < b)
    (hbB : b < B) (hk : ContinuousOn k (Icc A B)) (hki : InjOn k (Icc A B)) {L : Set ℂ}
    (hL : IsArc L (k a) (k b)) (hUL : k '' Icc a b ∩ L = {k a, k b})
    (hC : k '' Icc A B ∩ cell (k '' Icc a b ∪ L) = k '' Icc a b) :
    ∃ (g : OpenPartialHomeomorph ℂ ℂ) (ρ Γ₂ : Set ℂ), IsCompact ρ ∧
      Disjoint ρ (cell (k '' Icc a b ∪ L)) ∧ cell (k '' Icc a b ∪ L) ⊆ g.source ∧
      k '' Icc A B ∪ ρ ⊆ g.source ∧
      IsCut (g '' (k '' Icc A B ∪ ρ)) (g '' (k '' Icc a b)) Γ₂ (g '' L) (g (k a)) (g (k b)) ∧
      g '' cell (k '' Icc a b ∪ L) = cell (g '' (k '' Icc a b) ∪ g '' L) := by
  have hAB : A < B := hAa.trans (hab.trans hbB)
  have ha : a ∈ Icc A B := ⟨hAa.le, (hab.trans hbB).le⟩
  have hb : b ∈ Icc A B := ⟨(hAa.trans hab).le, hbB.le⟩
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc hAa.le hbB.le
  set α := k '' Icc A B with hαdef
  set U := k '' Icc a b with hUdef
  set C := cell (U ∪ L)
  have hα : IsArc α (k A) (k B) := IsArc.of_Icc hAB hk hki
  have hU : IsArc U (k a) (k b) := IsArc.of_Icc hab (hk.mono hsub) (hki.mono hsub)
  have hJ : IsJordanCurve (U ∪ L) := hU.isJordanCurve_union hL.symm hUL
  have hCc : IsCompact C := hJ.isCompact_cell
  have hCcompl : IsPreconnected Cᶜ := by
    obtain ⟨γ, hγ, -, hr⟩ := hJ
    rw [compl_cell, ← hr]
    exact (isConnected_outside_range hγ).isPreconnected
  -- the complement of the arc and the cell
  set W := (α ∪ C)ᶜ
  have hW : IsOpen W := (hα.isCompact.union hCc).isClosed.isOpen_compl
  have hWc : IsPreconnected W := by
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hx' : x ∈ αᶜ ∧ x ∈ Cᶜ := by simpa [W] using hx
    have hy' : y ∈ αᶜ ∧ y ∈ Cᶜ := by simpa [W] using hy
    exact ⟨connectedComponentIn W x, connectedComponentIn_subset _ _, mem_connectedComponentIn hx,
      mem_connectedComponentIn_union hα.isCompact hCc (hC ▸ hU.isPreconnected)
        (hα.isPreconnected_compl.subset_connectedComponentIn hx'.1 Subset.rfl hy'.1)
        (hCcompl.subset_connectedComponentIn hx'.2 Subset.rfl hy'.2),
      isPreconnected_connectedComponentIn⟩
  -- the ends of the arc are off the cell and accessible
  have hend : ∀ t ∈ Icc A B, t ∉ Icc a b → k t ∉ C := fun t ht ht' h => by
    obtain ⟨s, hs, hst⟩ := hC.le ⟨mem_image_of_mem k ht, h⟩
    exact ht' (hki ht (hsub hs) hst.symm ▸ hs)
  have hAC : k A ∉ C := hend A (left_mem_Icc.2 hAB.le) fun h => hAa.not_ge h.1
  have hBC : k B ∉ C := hend B (right_mem_Icc.2 hAB.le) fun h => hbB.not_ge h.2
  have haccess : ∀ {w w' : ℂ}, IsArc α w w' → w ∉ C →
      ∃ x ∈ W, ∃ S, IsArc S x w ∧ S ⊆ W ∪ {w} := by
    intro w w' hw hwC
    obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCc.isClosed.isOpen_compl w hwC
    obtain ⟨x, hx, S, hS, hSsub⟩ := hw.exists_isArc_compl hε
    refine ⟨x, fun h => h.elim hx (hεC (hSsub hS.left_mem).2), S, hS, fun z hz => ?_⟩
    rcases (hSsub hz).1 with h | h
    · exact Or.inl fun h' => h'.elim h (hεC (hSsub hz).2)
    · exact Or.inr h
  obtain ⟨ρ, hρ, hρW⟩ := exists_isArc_subset_union_pair hW hWc hα.ne
    (fun h => h (Or.inl hα.left_mem)) (haccess hα hAC) (haccess hα.symm hBC)
  have hρC : Disjoint ρ C := disjoint_left.2 fun z hz hzC => by
    rcases hρW hz with h | rfl | rfl
    exacts [h (Or.inr hzC), hAC hzC, hBC hzC]
  have hρα : ∀ z ∈ ρ, z ∈ α → z = k A ∨ z = k B := fun z hz hzα => by
    rcases hρW hz with h | h
    · exact absurd (Or.inl hzα) h
    · exact h
  -- the other side
  set N₁ := k '' Icc A a
  set N₂ := k '' Icc b B
  have hA1 : Icc A a ⊆ Icc A B := Icc_subset_Icc_right ha.2
  have hB1 : Icc b B ⊆ Icc A B := Icc_subset_Icc_left hb.1
  have hN₁ : IsArc N₁ (k A) (k a) := IsArc.of_Icc hAa (hk.mono hA1) (hki.mono hA1)
  have hN₂ : IsArc N₂ (k b) (k B) := IsArc.of_Icc hbB (hk.mono hB1) (hki.mono hB1)
  have h₁ρ : N₁ ∩ ρ = {k A} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hN₁.left_mem, hρ.left_mem⟩)
    rintro _ ⟨⟨t, ht, rfl⟩, hzρ⟩
    rcases hρα _ hzρ (mem_image_of_mem k (hA1 ht)) with h | h
    · exact h
    · exact absurd (hki (hA1 ht) (right_mem_Icc.2 hAB.le) h) (by linarith [ht.2])
  have hP : IsArc (N₁ ∪ ρ) (k a) (k B) := hN₁.symm.union hρ h₁ρ
  have hP₂ : (N₁ ∪ ρ) ∩ N₂ = {k B} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr hρ.right_mem, hN₂.right_mem⟩)
    rintro _ ⟨⟨s, hs, hst⟩ | hzρ, ⟨t, ht, rfl⟩⟩
    · have := hki (hA1 hs) (hB1 ht) hst
      linarith [hs.2, ht.1]
    · rcases hρα _ hzρ (mem_image_of_mem k (hB1 ht)) with h | h
      · exact absurd (hki (hB1 ht) (left_mem_Icc.2 hAB.le) h) (by linarith [ht.1])
      · exact h
  set Γ₂ := N₁ ∪ ρ ∪ N₂
  have hΓ₂ : IsArc Γ₂ (k a) (k b) := hP.union hN₂.symm hP₂
  have hun : U ∪ Γ₂ = α ∪ ρ := by
    rw [hαdef, ← Icc_union_Icc_eq_Icc hAa.le ha.2, ← Icc_union_Icc_eq_Icc hab.le hbB.le,
      image_union, image_union]
    ext z
    simp only [Γ₂, N₁, N₂, mem_union, hUdef]
    tauto
  have hint : U ∩ Γ₂ = {k a, k b} := by
    refine Subset.antisymm ?_ (insert_subset ⟨hU.left_mem, hΓ₂.left_mem⟩
      (singleton_subset_iff.2 ⟨hU.right_mem, hΓ₂.right_mem⟩))
    rintro z ⟨hz, (⟨t, ht, rfl⟩ | hzρ) | ⟨t, ht, rfl⟩⟩
    · obtain ⟨s, hs, hst⟩ := hz
      obtain rfl := hki (hsub hs) (hA1 ht) hst
      exact Or.inl (congrArg k (le_antisymm ht.2 hs.1))
    · exact absurd (subset_cell _ (Or.inl hz)) (hρC.notMem_of_mem_left hzρ)
    · obtain ⟨s, hs, hst⟩ := hz
      obtain rfl := hki (hsub hs) (hB1 ht) hst
      exact Or.inr (congrArg k (le_antisymm hs.2 ht.1))
  have hΓ : IsJordanCurve (α ∪ ρ) := hun ▸ hU.isJordanCurve_union hΓ₂.symm hint
  have hUα : U ⊆ α := image_mono hsub
  have hCΓ : (α ∪ ρ) ∩ C ⊆ U := by
    rintro z ⟨hz | hz, hzC⟩
    · exact hC.le ⟨hz, hzC⟩
    · exact absurd hzC (hρC.notMem_of_mem_left hz)
  have hLoff : Disjoint (L \ {k a, k b}) (α ∪ ρ) := disjoint_left.2 fun z hz hzΓ =>
    hz.2 (hUL.le ⟨hCΓ ⟨hzΓ, subset_cell _ (Or.inr hz.1)⟩, hz.1⟩)
  obtain ⟨w, hwL, hwa, hwb⟩ := hL.exists_mem_ne
  have hw : w ∈ L \ {k a, k b} := ⟨hwL, by simp [hwa, hwb]⟩
  rcases mem_inside_or_mem_outside (hLoff.notMem_of_mem_left hw) with hin | hout
  · refine ⟨OpenPartialHomeomorph.refl ℂ, ρ, Γ₂, hρ.isCompact, hρC, subset_univ _, subset_univ _,
      ?_, by simp [C]⟩
    simp only [OpenPartialHomeomorph.refl_apply, image_id]
    exact ⟨hΓ, hU, hΓ₂, hun, hint, hL, fun z hz => or_iff_not_imp_right.2 fun hne =>
      subset_inside_of_isPreconnected hL.isPreconnected_diff_endpoints hLoff hw hin ⟨hz, hne⟩⟩
  -- outside: invert about a point inside
  have hout' : L \ {k a, k b} ⊆ outside (α ∪ ρ) :=
    subset_outside_of_isPreconnected hL.isPreconnected_diff_endpoints hLoff hw hout
  have hinC : inside (U ∪ L) ⊆ outside (α ∪ ρ) := by
    have hoff : Disjoint (inside (U ∪ L)) (α ∪ ρ) := disjoint_left.2 fun z hz hzΓ =>
      (disjoint_inside (U ∪ L)).le_bot ⟨hz, Or.inl (hCΓ ⟨hzΓ, inside_subset_cell _ hz⟩)⟩
    have hwcl : w ∈ closure (inside (U ∪ L)) := hJ.cell_eq_closure ▸ subset_cell _ (Or.inr hwL)
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hwcl _ (isOpen_outside hΓ.isCompact.isClosed) hout
    exact subset_outside_of_isPreconnected hJ.isConnected_inside.isPreconnected hoff hy' hy
  obtain ⟨p, hp⟩ := hΓ.isConnected_inside.nonempty
  have hpC : p ∉ C := by
    rintro (h | h | h)
    · exact (disjoint_inside_outside _).le_bot ⟨hp, hinC h⟩
    · exact (disjoint_inside _).le_bot ⟨hp, Or.inl (hUα h)⟩
    · by_cases he : p ∈ ({k a, k b} : Set ℂ)
      · rcases he with rfl | rfl
        · exact (disjoint_inside _).le_bot ⟨hp, Or.inl (mem_image_of_mem k ha)⟩
        · exact (disjoint_inside _).le_bot ⟨hp, Or.inl (mem_image_of_mem k hb)⟩
      · exact (disjoint_inside_outside _).le_bot ⟨hp, hout' ⟨h, he⟩⟩
  set g := inversionChart p
  have hCg : C ⊆ g.source := fun z hz h => hpC (mem_singleton_iff.1 h ▸ hz)
  have hΓg : α ∪ ρ ⊆ g.source := fun z hz h =>
    (disjoint_inside _).le_bot ⟨hp, mem_singleton_iff.1 h ▸ hz⟩
  have hgi : Function.Injective g := (PlaneCurve.inversion_involutive p).injective
  have himg : ∀ {S : Set ℂ} {x y : ℂ}, IsArc S x y → S ⊆ g.source → IsArc (g '' S) (g x) (g y) :=
    fun hS hSs => hS.image (g.continuousOn.mono hSs) hgi.injOn
  refine ⟨g, ρ, g '' Γ₂, hρ.isCompact, hρC, hCg, hΓg, ⟨?_, himg hU (fun z hz => hΓg (Or.inl
      (hUα hz))), himg hΓ₂ (fun z hz => hΓg (hun ▸ Or.inr hz)), by rw [← image_union, hun],
    by rw [← image_inter hgi, hint, image_pair], himg hL (fun z hz => hCg (subset_cell _
      (Or.inr hz))), ?_⟩, ?_⟩
  · obtain ⟨γ, hγ, hγi, hr⟩ := hΓ
    exact ⟨g ∘ γ, g.continuousOn.comp_continuous hγ fun t => hΓg (hr ▸ mem_range_self t),
      hgi.comp hγi, by rw [range_comp, hr]⟩
  · obtain ⟨γ, hγ, hγi, hr⟩ := hΓ
    rintro _ ⟨z, hz, rfl⟩
    by_cases he : z ∈ ({k a, k b} : Set ℂ)
    · rcases he with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rw [← hr] at hp hout' ⊢
      exact Or.inl ((PlaneCurve.inside_inversion hγ hγi hp).ge
        (mem_insert_of_mem _ (mem_image_of_mem _ (hout' ⟨hz, he⟩))))
  · rw [← image_union]
    exact (image_cell_eq hJ (g.continuousOn.mono hCg) hgi.injOn).2

end Jordan
