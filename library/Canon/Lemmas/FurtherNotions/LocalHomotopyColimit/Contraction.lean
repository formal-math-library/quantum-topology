/-
Adding the blobs between given cuts contracts the chains on blob diagrams.
-/
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Chains

/-!
# Blob diagrams with given cuts

On the chains on the blob diagrams without elements of `S` in the interiors of blobs, adding a blob
between two successive elements of `S` is a homotopy from the identity to the removal of the cuts in
this blob.

## Main results

* `FurtherNotions.LocalHocolim.exists_diff_eq`: a cycle is homologous to one without blobs and with no
  cuts outside `S`.
-/

open CategoryTheory FurtherProofs.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  {F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

variable (F) in
/-- The removal of cuts on all coefficients. -/
abbrev glueAll (U : Set C) : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  mapSets id (glue U)

variable {z : Finset (Blob C) →₀ Total F}

theorem diff_glueAll (U : Set C) (z : Finset (Blob C) →₀ Total F) :
    diff F (glueAll F U z) = glueAll F U (diff F z) := by
  have h1 : mapSets id inner (glueAll F U z) = glueAll F U (mapSets id inner z) := by
    ext1 E
    simp only [mapSets_id_apply, inner_glue]
  have h2 : mapSets id sign (glueAll F U z) = glueAll F U (mapSets id sign z) := by
    ext1 E
    simp only [mapSets_id_apply, sign_glue]
  rw [diff_apply, diff_apply, map_add, h1, h2, setDiff_mapSets]

variable (F) in
/-- Adding the blob `B`, with coefficients that vanish if the cuts in `B` are removed. -/
def addBlob (B : Blob C) : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
  addPoint K (Total F) B ∘ₗ mapSets id sign ∘ₗ (LinearMap.id - glueAll F B.interior)

/-- Adding a blob is a homotopy from the identity to the removal of the cuts in the blob. -/
theorem diff_addBlob (B : Blob C) (z : Finset (Blob C) →₀ Total F) :
    diff F (addBlob F B z) + addBlob F B (diff F z) = z - glueAll F B.interior z := by
  set P : (Finset (Blob C) →₀ Total F) →ₗ[K] (Finset (Blob C) →₀ Total F) :=
    LinearMap.id - glueAll F B.interior with hP
  have h (z) : addBlob F B z = addPoint K (Total F) B (mapSets id sign (P z)) := rfl
  have hd : P (diff F z) = diff F (P z) := by
    simp only [hP, LinearMap.sub_apply, LinearMap.id_apply, map_sub, diff_glueAll]
  rw [h, h, hd, diff_apply, diff_apply, mapSets_addPoint, mapSets_addPoint, mapSets_inner_sign,
    mapSets_sign_sign, setDiff_addPoint, map_add, map_neg, ← setDiff_mapSets, mapSets_sign_sign]
  simp only [id, map_add]
  rw [hP, LinearMap.sub_apply, LinearMap.id_apply]
  abel

variable {S : Finset C} {s : WithBot C} {n : ℕ} {E : Finset (Blob C)}

/-- Removing the cuts in a gap keeps the coefficients. -/
theorem glue_mem_coefficients (hs : s ∈ starts S) (hE : E ∈ families S) {w : Total F}
    (hw : w ∈ coefficients F S n E) : glue (gap S s).interior w ∈ coefficients F S n E := by
  obtain ⟨h1, h2⟩ := mem_coefficients.1 hw
  refine mem_coefficients.2 ⟨?_, fun B hB => by rw [glue_comm, h2 B hB, map_zero]⟩
  by_cases h : ∃ B ∈ E, B.interior ⊆ (gap S s).interior
  · obtain ⟨B, hB, h⟩ := h
    rw [← glue_of_subset h, h2 B hB, map_zero]
    exact zero_mem _
  · push Not at h
    refine glue_mem_supportedOn (fun x q hx hi => ⟨hi.1, fun t ht => mem_outside.2 ⟨hi.2.1 ht,
      Set.disjoint_right.1 disjoint_gap ht⟩,
        fun B hB t ht => mem_outside.2 ⟨hi.2.2 B hB ht, ?_⟩⟩) h1
    obtain ⟨c, hc, hc'⟩ := Set.not_subset.1 (h B hB)
    exact notMem_gap_of_mem_ends hs (hE.1 B hB).2 hc hc' ht

theorem glueAll_mem_localChains (hs : s ∈ starts S) (hz : z ∈ localChains F S n) :
    glueAll F (gap S s).interior z ∈ localChains F S n :=
  map_mem_of_mem_chainsOn (fun E hE x hx => by
    rw [mapSets_id_single]
    exact single_mem_chainsOn hE (glue_mem_coefficients hs hE hx)) hz

theorem insert_mem_families (hS : S.Nonempty) (hs : s ∈ starts S) (hE : E ∈ families S) :
    insert (gap S s) E ∈ families S := by
  refine ⟨Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨ends_gap_nonempty hS s, disjoint_gap⟩, hE.1⟩, ?_⟩
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hE.2, fun B hB _ => ⟨compatible_gap hs (hE.1 B hB).2,
    (compatible_gap hs (hE.1 B hB).2).symm⟩⟩

/-- Adding the blob between two successive elements of `S`. -/
theorem addBlob_mem_localChains (hS : S.Nonempty) (hs : s ∈ starts S)
    (hz : z ∈ localChains F S n) : addBlob F (gap S s) z ∈ localChains F S (n + 1) := by
  refine map_mem_of_mem_chainsOn (fun E hE x hx => ?_) hz
  have h : addBlob F (gap S s) (Finsupp.single E x) = addPoint K (Total F) (gap S s)
      (Finsupp.single E (sign (x - glue (gap S s).interior x))) := by
    rw [addBlob, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, mapSets_id_single, ← Finsupp.single_sub, mapSets_id_single]
  rw [h]
  by_cases hg : gap S s ∈ E
  · rw [addPoint_single_of_mem hg]
    exact zero_mem _
  rw [addPoint_single_of_notMem hg]
  refine zsmul_mem (single_mem_chainsOn (insert_mem_families hS hs hE) (mem_coefficients.2 ⟨?_,
    Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun B hB => ?_⟩⟩)) _
  · refine sign_mem_supportedOn (supportedOn_mono (fun i hi => ⟨?_, hi.2.1,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨(ends_gap_subset hs).trans hi.2.1, hi.2.2⟩⟩)
        (mem_coefficients.1 (sub_mem hx (glue_mem_coefficients hs hE hx))).1)
    rw [Finset.card_insert_of_notMem hg, ← add_assoc, hi.1]
  · rw [← sign_glue, map_sub, glue_self, sub_self, map_zero]
  · rw [← sign_glue, (mem_coefficients.1 (sub_mem hx (glue_mem_coefficients hs hE hx))).2 B hB,
      map_zero]

theorem addBlob_empty (B : Blob C) (z : Finset (Blob C) →₀ Total F) : addBlob F B z ∅ = 0 := by
  by_contra h
  obtain ⟨E, -, -, hE⟩ := exists_insert_of_addPoint_ne_zero (R := K) h
  exact Finset.insert_ne_empty _ _ hE

/-- A cycle is homologous to its image under the removal of the cuts in given gaps. -/
theorem exists_diff_eq_sub (hS : S.Nonempty) (hz : z ∈ localChains F S n) (hd : diff F z = 0)
    (R : Finset (WithBot C)) (hR : R ⊆ starts S) :
    glueAll F (⋃ r ∈ R, (gap S r).interior) z ∈ localChains F S n ∧
      ∃ w ∈ localChains F S (n + 1), w ∅ = 0 ∧
        diff F w = z - glueAll F (⋃ r ∈ R, (gap S r).interior) z := by
  induction R using Finset.cons_induction with
  | empty =>
    have h : glueAll F (⋃ r ∈ (∅ : Finset (WithBot C)), (gap S r).interior) z = z := by
      ext1 E
      rw [mapSets_id_apply]
      exact glue_eq_self fun _ _ => by simp
    exact ⟨h.symm ▸ hz, 0, zero_mem _, rfl, by rw [h, map_zero, sub_self]⟩
  | cons s R hsR ih =>
    obtain ⟨hs, hR⟩ := Finset.cons_subset.1 hR
    obtain ⟨h1, w, hw, hw0, hwd⟩ := ih hR
    have h : glueAll F (⋃ r ∈ Finset.cons s R hsR, (gap S r).interior) z =
        glueAll F (gap S s).interior (glueAll F (⋃ r ∈ R, (gap S r).interior) z) := by
      ext1 E
      rw [mapSets_id_apply, mapSets_id_apply, mapSets_id_apply, glue_glue, Set.union_comm]
      simp [Set.iUnion_or, Set.iUnion_union_distrib]
    rw [h]
    refine ⟨glueAll_mem_localChains hs h1, w + addBlob F (gap S s) _,
      add_mem hw (addBlob_mem_localChains hS hs h1), ?_, ?_⟩
    · rw [Finsupp.add_apply, hw0, addBlob_empty, add_zero]
    · have h2 := diff_addBlob (gap S s) (glueAll F (⋃ r ∈ R, (gap S r).interior) z)
      rw [diff_glueAll, hd, map_zero, map_zero, add_zero] at h2
      rw [map_add, hwd, h2]
      abel

theorem iUnion_gap : ⋃ s ∈ starts S, (gap S s).interior = (S : Set C)ᶜ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_compl_iff, exists_prop]
  exact ⟨fun ⟨s, _, ht⟩ => Set.disjoint_left.1 disjoint_gap ht, exists_mem_gap⟩

/-- The coefficients on blobs vanish if all cuts outside `S` are removed. -/
theorem glue_compl_eq_zero (hE : E ∈ families S) (hne : E.Nonempty) {w : Total F}
    (hw : w ∈ coefficients F S n E) : glue (S : Set C)ᶜ w = 0 := by
  obtain ⟨B, hB⟩ := hne
  rw [← glue_of_subset (Set.subset_compl_iff_disjoint_right.2 (hE.1 B hB).2),
    (mem_coefficients.1 hw).2 B hB, map_zero]

/-- **A cycle is homologous to one without blobs and with no cuts outside** `S`. -/
theorem exists_diff_eq (hS : S.Nonempty) (hz : z ∈ localChains F S n) (hd : diff F z = 0) :
    ∃ w ∈ localChains F S (n + 1), w ∅ = 0 ∧
      diff F w = z - Finsupp.single ∅ (glue (S : Set C)ᶜ (z ∅)) := by
  obtain ⟨-, w, hw, hw0, hwd⟩ := exists_diff_eq_sub hS hz hd (starts S) subset_rfl
  refine ⟨w, hw, hw0, hwd.trans (congrArg (z - ·) ?_)⟩
  ext1 E
  rw [iUnion_gap, mapSets_id_apply, Finsupp.single_apply]
  split
  · next h => rw [h]
  · next h =>
    by_cases h0 : z E = 0
    · rw [h0, map_zero]
    exact glue_compl_eq_zero (hz E h0).1 (Finset.nonempty_iff_ne_empty.2 (Ne.symm h)) (hz E h0).2

end FurtherNotions.LocalHocolim

end
