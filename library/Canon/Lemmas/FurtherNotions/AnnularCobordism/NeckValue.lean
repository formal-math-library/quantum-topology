/-
The value of a closed dotted surface whose neck is cut.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Surface.TypeEuler

/-!
# Cutting a neck of a closed surface

Two closed surfaces of a three-dimensional space agree outside a closed set, and in an open
neighbourhood of it the first is connected and the second has two parts; the Euler characteristic
of the second is larger by two.  Then the value of the first is the sum of the values of the second
with one more dot on either of the parts.

## Main results

* `FurtherNotions.IsHypersurface.exists_isOfType`: the components of a compact hypersurface of a
  three-dimensional space are closed orientable surfaces.
* `FurtherNotions.eulerCharacteristic_union_of_isClosed`: the Euler characteristic of two disjoint
  closed sets.
* `FurtherNotions.dottedValue_neck`: the values.
-/

open Set Module AlgebraicTopology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions

section Euler

variable {E : Type} [TopologicalSpace E] {K O W : Set E}

/-- Inclusion and exclusion for a set covered by two open sets. -/
theorem isHomologyFinite_of_isOpen (hO : IsOpen O) (hW : IsOpen W) (hcov : K ⊆ O ∪ W) {N : ℕ}
    (fO : IsHomologyFinite ↥(K ∩ O) N) (fW : IsHomologyFinite ↥(K ∩ W) N)
    (fI : IsHomologyFinite ↥(K ∩ O ∩ W) N) : IsHomologyFinite K (N + 1) ∧ eulerCharacteristic K =
      eulerCharacteristic ↥(K ∩ O) + eulerCharacteristic ↥(K ∩ W) -
        eulerCharacteristic ↥(K ∩ O ∩ W) := by
  have e : ∀ V : Set E, ↥(Subtype.val ⁻¹' V : Set K) ≃ₜ ↥(K ∩ V) := fun V =>
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x =>
      ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have eI : ↥((Subtype.val ⁻¹' O : Set K) ∩ Subtype.val ⁻¹' W) ≃ₜ ↥(K ∩ O ∩ W) :=
    SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans inter_subset_left)
      fun x => ⟨fun h => ⟨⟨x.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have hUV : interior (Subtype.val ⁻¹' O : Set K) ∪ interior (Subtype.val ⁻¹' W) = univ := by
    rw [(hO.preimage continuous_subtype_val).interior_eq,
      (hW.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun x => hcov x.2
  have h := IsHomologyFinite.of_cover _ _ hUV (fO.of_homeomorph (e O).symm)
    (fW.of_homeomorph (e W).symm) (fI.of_homeomorph eI.symm)
  rwa [eulerCharacteristic_eq_of_homeomorph (e O), eulerCharacteristic_eq_of_homeomorph (e W),
    eulerCharacteristic_eq_of_homeomorph eI] at h

/-- If a set covered by two open sets and the intersection are of finite type, then so are the
parts. -/
theorem isHomologyFinite_inter_left (hO : IsOpen O) (hW : IsOpen W) (hcov : K ⊆ O ∪ W) {N : ℕ}
    (fK : IsHomologyFinite K N) (fI : IsHomologyFinite ↥(K ∩ O ∩ W) N) :
    IsHomologyFinite ↥(K ∩ O) N := by
  have e : ↥(Subtype.val ⁻¹' O : Set K) ≃ₜ ↥(K ∩ O) :=
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x =>
      ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have eI : ↥((Subtype.val ⁻¹' O : Set K) ∩ Subtype.val ⁻¹' W) ≃ₜ ↥(K ∩ O ∩ W) :=
    SingularHomology.subspaceHomeomorph _ (inter_subset_left.trans inter_subset_left)
      fun x => ⟨fun h => ⟨⟨x.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  refine (IsHomologyFinite.left_of_cover ?_ fK (fI.of_homeomorph eI.symm)).of_homeomorph e
  rw [(hO.preimage continuous_subtype_val).interior_eq,
    (hW.preimage continuous_subtype_val).interior_eq]
  exact eq_univ_of_forall fun x => hcov x.2

/-- The Euler characteristic of two disjoint closed sets. -/
theorem eulerCharacteristic_union_of_isClosed {L : Set E} (hK : IsClosed K) (hL : IsClosed L)
    (hd : Disjoint K L) {N : ℕ} (fK : IsHomologyFinite K N) (fL : IsHomologyFinite L N) :
    eulerCharacteristic ↥(K ∪ L) = eulerCharacteristic K + eulerCharacteristic L := by
  have e1 : (K ∪ L) ∩ Lᶜ = K := by
    rw [← sdiff_eq, union_sdiff_right, hd.sdiff_eq_left]
  have e2 : (K ∪ L) ∩ Kᶜ = L := by
    rw [← sdiff_eq, union_sdiff_left, hd.symm.sdiff_eq_left]
  have e3 : (K ∪ L) ∩ Lᶜ ∩ Kᶜ = ∅ := by rw [e1, inter_compl_self]
  have fI : IsHomologyFinite ↥((K ∪ L) ∩ Lᶜ ∩ Kᶜ) 0 := by
    rw [e3]
    exact isHomologyFinite_of_isEmpty
  have h := (isHomologyFinite_of_isOpen hL.isOpen_compl hK.isOpen_compl
    (fun x _ => (em (x ∈ L)).elim (fun h => Or.inr fun h' => hd.le_bot ⟨h', h⟩) Or.inl)
    (by rwa [e1]) (by rwa [e2]) (fI.mono (Nat.zero_le N))).2
  have h0 : eulerCharacteristic ↥((K ∪ L) ∩ Lᶜ ∩ Kᶜ) = 0 := by
    rw [e3]
    exact eulerCharacteristic_of_isEmpty
  rw [h, h0, e1, e2, sub_zero]

/-- Two sets agree outside a closed set, and in an open neighbourhood of it the Euler characteristic
of the second is larger by two; then so it is on the whole. -/
theorem eulerCharacteristic_eq_add_two {F F' B : Set E} (hW : IsOpen W) (hB : IsClosed B)
    (hBW : B ⊆ W) (hout : F \ B = F' \ B) {N N₁ : ℕ} (fF : IsHomologyFinite F N₁)
    (fA : IsHomologyFinite ↥(F ∩ W) N) (fD : IsHomologyFinite ↥(F' ∩ W) N)
    (fI : IsHomologyFinite ↥(F ∩ Bᶜ ∩ W) N)
    (hχ : eulerCharacteristic ↥(F' ∩ W) = eulerCharacteristic ↥(F ∩ W) + 2) :
    eulerCharacteristic F' = eulerCharacteristic F + 2 := by
  have hE' : F ∩ Bᶜ = F' ∩ Bᶜ := by rw [← sdiff_eq, ← sdiff_eq, hout]
  have hcov : ∀ K : Set E, K ⊆ Bᶜ ∪ W := fun K x _ =>
    (em (x ∈ B)).elim (fun h => Or.inr (hBW h)) Or.inl
  have fI' := fI.mono (by omega : N ≤ N + N₁)
  have fO := isHomologyFinite_inter_left hB.isOpen_compl hW (hcov F) (fF.mono (by omega)) fI'
  have h1 :=
    (isHomologyFinite_of_isOpen hB.isOpen_compl hW (hcov F) fO (fA.mono (by omega)) fI').2
  have h2 := (isHomologyFinite_of_isOpen hB.isOpen_compl hW (hcov F') (hE' ▸ fO)
    (fD.mono (by omega)) (hE' ▸ fI')).2
  rw [← hE'] at h2
  omega

end Euler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A part of a hypersurface that is apart from the rest is a hypersurface. -/
theorem IsHypersurface.left_of_union {S T : Set E} (h : IsHypersurface (S ∪ T)) (hT : IsClosed T)
    (hd : Disjoint S T) : IsHypersurface S := fun p hp => by
  obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := h p (Or.inl hp)
  refine ⟨U \ T, f, hU.sdiff hT, ⟨hpU, fun h => hd.le_bot ⟨hp, h⟩⟩, hf.mono sdiff_subset,
    fun x hx => ?_, hdf⟩
  rw [← hz x hx.1]
  exact (or_iff_left hx.2).symm

variable [FiniteDimensional ℝ E]

/-- **The components of a closed surface in a three-dimensional space** are closed orientable
surfaces. -/
theorem IsHypersurface.exists_isOfType (hE : finrank ℝ E = 3) {S : Set E} (hS : IsHypersurface S)
    (hc : IsCompact S) (x : S) : ∃ g : ℕ, Surface.IsOfType (connectedComponent x) g 0 0 := by
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc.isClosed
  have hE : finrank ℝ E = 2 + finrank ℝ ℝ := by rw [hE, finrank_self]
  let _ := hG.chartedSpace hE
  have := hG.isManifold hE
  have : IsManifold (𝓡 2) 1 S := .of_le (n := ∞) (by simp)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hc
  obtain ⟨o⟩ := hG.nonempty_orientation hE
  exact Knot.CassonGordon.exists_isOfType_connectedComponent o x

/-- A closed surface is locally connected. -/
theorem IsHypersurface.locallyConnectedSpace (hE : finrank ℝ E = 3) {S : Set E}
    (hS : IsHypersurface S) (hc : IsClosed S) : LocallyConnectedSpace S := by
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc
  let _ := hG.chartedSpace (n := 2) (by rw [hE, finrank_self])
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S

/-- A closed surface has finitely many components. -/
theorem IsHypersurface.finite_pieces (hE : finrank ℝ E = 3) {S : Set E} (hS : IsHypersurface S)
    (hc : IsCompact S) : (pieces S).Finite :=
  have := hS.locallyConnectedSpace hE hc.isClosed
  FurtherNotions.finite_pieces hc

/-- The homology of a closed surface is of finite type. -/
theorem IsHypersurface.exists_isHomologyFinite (hE : finrank ℝ E = 3) {S : Set E}
    (hS : IsHypersurface S) (hc : IsCompact S) : ∃ N, IsHomologyFinite S N := by
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc.isClosed
  let _ := hG.chartedSpace (n := 2) (by rw [hE, finrank_self])
  have := isCompact_iff_compactSpace.1 hc
  exact exists_isHomologyFinite_of_compactSpace (𝓡 2) S

/-- A connected closed surface has a genus. -/
theorem IsHypersurface.exists_genus (hE : finrank ℝ E = 3) {S : Set E} (hS : IsHypersurface S)
    (hc : IsCompact S) (hn : IsConnected S) : ∃ g : ℕ, (∃ N, IsHomologyFinite S N) ∧
      eulerCharacteristic S = 2 - 2 * g := by
  obtain ⟨x, hx⟩ := hn.nonempty
  obtain ⟨g, hg⟩ := hS.exists_isOfType hE hc ⟨x, hx⟩
  have := isConnected_iff_connectedSpace.1 hn
  have e : ↥(connectedComponent (⟨x, hx⟩ : S)) ≃ₜ S :=
    (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      (Homeomorph.Set.univ S)
  obtain ⟨hN, hχ⟩ := (hg.of_homeomorph e).eulerCharacteristic_eq_of_compact
  exact ⟨g, hN, by rw [hχ]; push_cast; ring⟩

/-- **Cutting a neck of a connected closed surface.** -/
theorem dottedValue_neck_of_isConnected (hE : finrank ℝ E = 3) {F F' W B D₀ D₁ P : Set E} {p q : E}
    (hF : IsHypersurface F) (hFc : IsCompact F) (hF' : IsHypersurface F') (hFc' : IsCompact F')
    (hW : IsOpen W) (hB : IsClosed B) (hBW : B ⊆ W) (hout : F \ B = F' \ B) (hFn : IsConnected F)
    (hA : (F ∩ W).Nonempty) (hD : F' ∩ W = D₀ ∪ D₁) (hD₀ : IsPreconnected D₀)
    (hD₁ : IsPreconnected D₁) (hp : p ∈ D₀) (hq : q ∈ D₁) {N : ℕ} (fA : IsHomologyFinite ↥(F ∩ W) N)
    (fD : IsHomologyFinite ↥(F' ∩ W) N) (fI : IsHomologyFinite ↥(F ∩ Bᶜ ∩ W) N)
    (hχ : eulerCharacteristic ↥(F' ∩ W) = eulerCharacteristic ↥(F ∩ W) + 2) (hP : P.Finite)
    (hPW : Disjoint P W) :
    dottedValue F P = dottedValue F' (insert p P) + dottedValue F' (insert q P) := by
  have hχF : eulerCharacteristic F' = eulerCharacteristic F + 2 := by
    obtain ⟨N₁, f₁⟩ := hF.exists_isHomologyFinite hE hFc
    exact eulerCharacteristic_eq_add_two hW hB hBW hout f₁ fA fD fI hχ
  have hpF : p ∈ F' ∩ W := hD.ge (Or.inl hp)
  have hqF : q ∈ F' ∩ W := hD.ge (Or.inr hq)
  have hpP : p ∉ P := fun h => hPW.le_bot ⟨h, hpF.2⟩
  have hqP : q ∉ P := fun h => hPW.le_bot ⟨h, hqF.2⟩
  have := hF'.locallyConnectedSpace hE hFc'.isClosed
  set L₀ := connectedComponentIn F' p
  set L₁ := connectedComponentIn F' q
  have hL₀ : L₀ ∈ pieces F' := mem_image_of_mem _ hpF.1
  have hL₁ : L₁ ∈ pieces F' := mem_image_of_mem _ hqF.1
  have hDL₀ : D₀ ⊆ L₀ := hD₀.subset_connectedComponentIn hp
    ((subset_union_left.trans hD.ge).trans inter_subset_left)
  have hDL₁ : D₁ ⊆ L₁ := hD₁.subset_connectedComponentIn hq
    ((subset_union_right.trans hD.ge).trans inter_subset_left)
  -- every component of the second surface meets the open set
  have hsub : F' ⊆ L₀ ∪ L₁ := by
    intro x hx
    by_contra hxL
    set L := connectedComponentIn F' x
    have hL : L ∈ pieces F' := mem_image_of_mem _ hx
    have hxL' : x ∈ L := mem_connectedComponentIn hx
    have hLW : Disjoint L W := disjoint_left.2 fun y hy hyW => by
      have hLy : L = connectedComponentIn F' y := connectedComponentIn_eq hy
      refine hxL ((hD.le ⟨connectedComponentIn_subset _ _ hy, hyW⟩).imp (fun h => ?_) fun h => ?_)
      · rwa [show L₀ = L from (connectedComponentIn_eq (hDL₀ h)).trans hLy.symm]
      · rwa [show L₁ = L from (connectedComponentIn_eq (hDL₁ h)).trans hLy.symm]
    have hc := isClosed_sdiff_of_mem_pieces hFc'.isClosed hL
    have hxB : x ∉ B := fun h => hLW.le_bot ⟨hxL', hBW h⟩
    have hcov' : F ⊆ L ∪ (F' \ L ∪ B) := fun y hy => by
      by_cases hyB : y ∈ B
      · exact Or.inr (Or.inr hyB)
      · by_cases hyL : y ∈ L
        · exact Or.inl hyL
        · exact Or.inr (Or.inl ⟨(hout.le ⟨hy, hyB⟩).1, hyL⟩)
    have hdis : F ∩ (L ∩ (F' \ L ∪ B)) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_union, mem_sdiff, mem_empty_iff_false, iff_false]
      rintro ⟨-, hyL, h | h⟩
      · exact h.2 hyL
      · exact hLW.le_bot ⟨hyL, hBW h⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hFn.isPreconnected L _
      (isClosed_of_mem_pieces hFc'.isClosed hL) (hc.union hB) hcov' hdis with h | h
    · obtain ⟨a, ha, haW⟩ := hA
      exact hLW.le_bot ⟨h ha, haW⟩
    · rcases h (hout.ge ⟨hx, hxB⟩).1 with h | h
      exacts [h.2 hxL', hxB h]
  have hPF : P ∩ F' = P ∩ F := by
    ext x
    refine and_congr_right fun hx => ?_
    have hxB : x ∉ B := fun h => hPW.le_bot ⟨hx, hBW h⟩
    exact ⟨fun h => (hout.ge ⟨h, hxB⟩).1, fun h => (hout.le ⟨h, hxB⟩).1⟩
  have hins : ∀ {r : E} {K : Set E}, r ∉ P → r ∈ K → (insert r P ∩ K).ncard = (P ∩ K).ncard + 1 :=
    fun hr hrK => by
      rw [insert_inter_of_mem hrK, ncard_insert_of_notMem (fun h => hr h.1) (hP.inter_of_left _)]
  have hins' : ∀ {r : E} {K : Set E}, r ∉ K → (insert r P ∩ K).ncard = (P ∩ K).ncard :=
    fun hr => by rw [insert_inter_of_notMem hr]
  obtain ⟨g, -, hg⟩ := hF.exists_genus hE hFc hFn
  rw [dottedValue_of_isConnected hFn, hg, dotFactor_genus]
  by_cases hq₀ : q ∈ L₀
  · -- the second surface is connected
    have h01 : L₁ = L₀ := (connectedComponentIn_eq hq₀).symm
    have hF'L : F' = L₀ :=
      (hsub.trans (by rw [h01, union_self])).antisymm (connectedComponentIn_subset _ _)
    have hFn' : IsConnected F' := by
      rw [hF'L]
      exact isConnected_connectedComponentIn_iff.2 hpF.1
    obtain ⟨g', -, hg'⟩ := hF'.exists_genus hE hFc' hFn'
    obtain rfl : g = g' + 1 := by omega
    rw [dottedValue_of_isConnected hFn', dottedValue_of_isConnected hFn', hg', dotFactor_genus,
      dotFactor_genus, hins hpP hpF.1, hins hqP hqF.1, hPF]
    by_cases h : g' + 1 + (P ∩ F).ncard = 1
    · rw [if_pos h, if_pos (by omega)]
      ring
    · rw [if_neg h, if_neg (by omega), add_zero]
  · -- it has two components
    have hd : Disjoint L₀ L₁ := disjoint_left.2 fun y h0 h1 => hq₀ (by
      rw [show L₀ = L₁ from (connectedComponentIn_eq h0).trans (connectedComponentIn_eq h1).symm]
      exact mem_connectedComponentIn hqF.1)
    have hU : F' = L₀ ∪ L₁ := hsub.antisymm
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    have hc₀ := isClosed_of_mem_pieces hFc'.isClosed hL₀
    have hc₁ := isClosed_of_mem_pieces hFc'.isClosed hL₁
    have hn₀ : IsConnected L₀ := isConnected_connectedComponentIn_iff.2 hpF.1
    have hn₁ : IsConnected L₁ := isConnected_connectedComponentIn_iff.2 hqF.1
    have hk₀ := hFc'.of_isClosed_subset hc₀ (connectedComponentIn_subset _ _)
    have hk₁ := hFc'.of_isClosed_subset hc₁ (connectedComponentIn_subset _ _)
    obtain ⟨g₀, ⟨N₀, f₀⟩, hg₀⟩ := ((hU ▸ hF').left_of_union hc₁ hd).exists_genus hE hk₀ hn₀
    obtain ⟨g₁, ⟨N₁, f₁⟩, hg₁⟩ :=
      ((union_comm _ _ ▸ hU ▸ hF').left_of_union hc₀ hd.symm).exists_genus
      hE hk₁ hn₁
    have hsum : eulerCharacteristic F' = eulerCharacteristic L₀ + eulerCharacteristic L₁ := by
      rw [hU]
      exact eulerCharacteristic_union_of_isClosed hc₀ hc₁ hd (f₀.mono (le_max_left N₀ N₁))
        (f₁.mono (le_max_right N₀ N₁))
    have hprod : ∀ Q : Set E, dottedValue F' Q = dottedValue L₀ Q * dottedValue L₁ Q := fun Q => by
      rw [hU]
      exact dottedValue_union hc₀ hc₁ hd
        (by rw [pieces_of_isConnected hn₀]; exact finite_singleton _)
        (by rw [pieces_of_isConnected hn₁]; exact finite_singleton _)
    have hcard : (P ∩ F).ncard = (P ∩ L₀).ncard + (P ∩ L₁).ncard := by
      rw [← hPF, hU, inter_union_distrib_left, ncard_union_eq (hd.mono inter_subset_right
        inter_subset_right) (hP.inter_of_left _) (hP.inter_of_left _)]
    obtain rfl : g = g₀ + g₁ := by omega
    have hp₀ : p ∈ L₀ := mem_connectedComponentIn hpF.1
    have hq₁ : q ∈ L₁ := mem_connectedComponentIn hqF.1
    simp only [hprod, dottedValue_of_isConnected hn₀, dottedValue_of_isConnected hn₁, hg₀, hg₁,
      dotFactor_genus, hins hpP hp₀, hins hqP hq₁, hins' hq₀,
      hins' fun h => hd.le_bot ⟨hp₀, h⟩, hcard]
    split_ifs <;> first | omega | simp [pow_add]

/-- **Cutting a neck of a closed surface.** -/
theorem dottedValue_neck (hE : finrank ℝ E = 3) {F F' W B D₀ D₁ P : Set E} {p q : E}
    (hF : IsHypersurface F) (hFc : IsCompact F) (hF' : IsHypersurface F') (hFc' : IsCompact F')
    (hW : IsOpen W) (hB : IsClosed B) (hBW : B ⊆ W) (hout : F \ B = F' \ B)
    (hA : IsConnected (F ∩ W)) (hD : F' ∩ W = D₀ ∪ D₁) (hD₀ : IsPreconnected D₀)
    (hD₁ : IsPreconnected D₁) (hp : p ∈ D₀) (hq : q ∈ D₁) {N : ℕ} (fA : IsHomologyFinite ↥(F ∩ W) N)
    (fD : IsHomologyFinite ↥(F' ∩ W) N) (fI : IsHomologyFinite ↥(F ∩ Bᶜ ∩ W) N)
    (hχ : eulerCharacteristic ↥(F' ∩ W) = eulerCharacteristic ↥(F ∩ W) + 2) (hP : P.Finite)
    (hPW : Disjoint P W) :
    dottedValue F P = dottedValue F' (insert p P) + dottedValue F' (insert q P) := by
  have := hF.locallyConnectedSpace hE hFc.isClosed
  obtain ⟨x, hxF, hxW⟩ := hA.nonempty
  -- the component with the neck, and the rest
  set K := connectedComponentIn F x
  have hK : K ∈ pieces F := mem_image_of_mem _ hxF
  have hKF : K ⊆ F := connectedComponentIn_subset F x
  have hKc := isClosed_of_mem_pieces hFc.isClosed hK
  have hRc := isClosed_sdiff_of_mem_pieces hFc.isClosed hK
  set R := F \ K
  have hAK : F ∩ W ⊆ K := hA.isPreconnected.subset_connectedComponentIn ⟨hxF, hxW⟩ inter_subset_left
  have hRW : Disjoint R W := disjoint_left.2 fun y hy hyW => hy.2 (hAK ⟨hy.1, hyW⟩)
  have hRB : Disjoint R B := hRW.mono_right hBW
  have hRF' : R ⊆ F' := fun y hy => (hout.le ⟨hy.1, fun h => hRB.le_bot ⟨hy, h⟩⟩).1
  set K' := F' \ R
  have hFU : F = K ∪ R := (union_sdiff_cancel hKF).symm
  have hFU' : F' = K' ∪ R := (sdiff_union_of_subset hRF').symm
  have hK'e : K' = F' ∩ (B ∪ K) := by
    ext y
    refine and_congr_right fun hy => ⟨fun h => ?_, fun h h' => ?_⟩
    · by_cases hyB : y ∈ B
      · exact Or.inl hyB
      · exact Or.inr (by_contra fun hyK => h ⟨(hout.ge ⟨hy, hyB⟩).1, hyK⟩)
    · exact h.elim (fun h => hRB.le_bot ⟨h', h⟩) h'.2
  have hK'c : IsClosed K' := hK'e ▸ hFc'.isClosed.inter (hB.union hKc)
  have hKR : Disjoint K R := disjoint_sdiff_right
  have hK'R : Disjoint K' R := disjoint_sdiff_left
  have hKk := hFc.of_isClosed_subset hKc hKF
  have hK'k := hFc'.of_isClosed_subset hK'c sdiff_subset
  have hRk := hFc.of_isClosed_subset hRc sdiff_subset
  have hKs := (hFU ▸ hF).left_of_union hRc hKR
  have hRs := (union_comm K R ▸ hFU ▸ hF).left_of_union hKc hKR.symm
  have hK's := (hFU' ▸ hF').left_of_union hRc hK'R
  have hKW : K ∩ W = F ∩ W := (inter_subset_inter_left W hKF).antisymm fun y hy => ⟨hAK hy, hy.2⟩
  have hK'W : K' ∩ W = F' ∩ W := (inter_subset_inter_left W sdiff_subset).antisymm fun y hy =>
    ⟨⟨hy.1, fun h => hRW.le_bot ⟨h, hy.2⟩⟩, hy.2⟩
  have hKB : K \ B = K' \ B := by
    ext y
    constructor
    · rintro ⟨hy, hyB⟩
      exact ⟨⟨(hout.le ⟨hKF hy, hyB⟩).1, fun h => h.2 hy⟩, hyB⟩
    · rintro ⟨⟨hy, hyR⟩, hyB⟩
      exact ⟨by_contra fun h => hyR ⟨(hout.ge ⟨hy, hyB⟩).1, h⟩, hyB⟩
  have hKI : K ∩ Bᶜ ∩ W = F ∩ Bᶜ ∩ W := by
    rw [inter_right_comm, hKW, inter_right_comm]
  have key := dottedValue_neck_of_isConnected hE hKs hKk hK's hK'k hW hB hBW hKB
    (isConnected_connectedComponentIn_iff.2 hxF) (hKW ▸ ⟨x, hxF, hxW⟩) (hK'W.trans hD) hD₀ hD₁ hp hq
    (by rwa [hKW]) (by rwa [hK'W]) (by rwa [hKI]) (by rwa [hKW, hK'W]) hP hPW
  have hprod : ∀ {L Q : Set E}, IsHypersurface L → IsCompact L → Disjoint L R →
      dottedValue (L ∪ R) Q = dottedValue L Q * dottedValue R Q := fun hL hLc hd =>
    dottedValue_union hLc.isClosed hRc hd (hL.finite_pieces hE hLc) (hRs.finite_pieces hE hRk)
  have hR : ∀ {r : E}, r ∈ W → dottedValue R (insert r P) = dottedValue R P := fun hr =>
    dottedValue_congr fun L hL => by
      rw [insert_inter_of_notMem fun h => hRW.le_bot ⟨subset_of_mem_pieces hL h, hr⟩]
  have hpW : p ∈ W := (hD.ge (Or.inl hp)).2
  have hqW : q ∈ W := (hD.ge (Or.inr hq)).2
  rw [hFU, hFU', hprod hKs hKk hKR, hprod hK's hK'k hK'R, hprod hK's hK'k hK'R, hR hpW, hR hqW, key,
    add_mul]

end FurtherNotions
