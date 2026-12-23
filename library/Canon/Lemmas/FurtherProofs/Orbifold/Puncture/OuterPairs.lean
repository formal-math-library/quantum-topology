/-
Pairs of solutions on the parts of a composite without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExtendedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterBoundary

/-!
# Composites without finitely many points

A four-orbifold may consist of two parts with a neck between them, and near some points of the parts
its metric may be a cone.  Without these points the orbifold has further cylindrical ends, where the
solutions are counted modulo all automorphisms.  Their number is homotopic to the number of pairs of
solutions on the two parts without the points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.isLate`: late terms.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_outerNumber_add`: **pairs of
  solutions on the parts**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M'] [OrbifoldSpace I M'] [MeasurableSpace M']
  [BorelSpace M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} {p : Puncture W' W j q K} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ} {R : ℝ}

/-- **Late terms** without the points. -/
theorem QuaternionBundle.Ends.Puncture.IsPulled.isLate (hP : p.IsPulled P' P) (hR : 0 < R)
    (hPR : P'.IsWithin (j ⁻¹' {x | R ≤ W.time x})) {l : Λ} (h : W.IsLate (P.term l) R) :
    W'.IsLate (P'.term l) R := by
  have hC : IsClosed {x | R ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have hCK : Disjoint {x | R ≤ W.time x} K :=
    disjoint_left.2 fun x hx hK => (hR.trans_le hx).not_ge (p.time_nonpos hK)
  have key {A'} (hA' : F'.IsConnection A') : ∃ A, F.IsConnection A ∧
      (∀ y, R ≤ W.time (j y) → A' y = A (j y)) ∧ ∀ y, P'.term l A' y = P.term l A (j y) :=
    let ⟨A, hA, h1⟩ := p.exists_isConnection hC hCK hA'
    ⟨A, hA, h1, hP.term_eq_of_eqOn hCK hPR hA' hA h1 l⟩
  have h0 {A'} (hA' : F'.IsConnection A') {y} (hy : W.time (j y) < R) : P'.term l A' y = 0 := by
    obtain ⟨A, hA, -, h1⟩ := key hA'
    exact (h1 y).trans (h.eq_zero hA hy)
  refine ⟨fun hA' hy => h0 hA' (not_le.1 fun h1 => (p.le_time hR h1).not_gt hy), ?_⟩
  rintro k A' B' y hA' hB' hy hAB
  by_cases hyR : W.time (j y) < R
  · rw [h0 hA' hyR, h0 hB' hyR]
  rcases k with k | i
  · obtain ⟨A, hA, hAA', h1⟩ := key hA'
    obtain ⟨B, hB, hBB', h2⟩ := key hB'
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := (W'.endAt (.inl k)).map.image_source_eq_target.superset hy
    have hs' : 0 < ε k * s := ((W'.endAt (.inl k)).mem_source_map _).1 hs
    have h3 (z : (N k).Slice) : j ((W'.endAt (.inl k)).map (s, z)) = (W.endAt k).map (s, z) :=
      p.apply_inl k (s, z) hs'
    have h4 (z : (N k).Slice) : (s, z) ∈ (W.endAt k).map.source :=
      ((W.endAt k).mem_source_map _).2 hs'
    have h5 (z : (N k).Slice) : W.time (j ((W'.endAt (.inl k)).map (s, z))) = ε k * s :=
      (congrArg W.time (h3 z)).trans (W.isEndSystem.apply_map k _ (h4 z))
    have h6 : R ≤ ε k * s := (not_lt.1 hyR).trans_eq (h5 y)
    have h7 (z : (N k).Slice) : (s, z) ∈ (W'.endAt (.inl k)).map.source :=
      ((W'.endAt (.inl k)).mem_source_map _).2 hs'
    refine (h1 _).trans (.trans ?_ (h2 _).symm)
    refine h.eq_of_slice k hA hB ((congrArg (· ∈ (W.endAt k).map.target) (h3 y)).mpr
      ((W.endAt k).map.map_source (h4 y))) fun z hz hzt => ?_
    obtain ⟨⟨s', z⟩, h8, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hz
    obtain rfl : s' = s := ((congrArg Prod.fst ((W.endAt k).map.left_inv h8)).symm.trans
      (hzt.trans (congrArg (fun x => ((W.endAt k).map.symm x).1) (h3 y)))).trans
        (congrArg Prod.fst ((W.endAt k).map.left_inv (h4 y)))
    have h9 := hAB ((W'.endAt (.inl k)).map (s', z)) ((W'.endAt (.inl k)).map.map_source (h7 z))
      ((congrArg Prod.fst ((W'.endAt (.inl k)).map.left_inv (h7 z))).trans
        (congrArg Prod.fst ((W'.endAt (.inl k)).map.left_inv (h7 y))).symm)
    rw [hAA' _ (h6.trans_eq (h5 z).symm), hBB' _ (h6.trans_eq (h5 z).symm)] at h9
    exact (congrArg A (h3 z)).symm.trans (h9.trans (congrArg B (h3 z)))
  · obtain ⟨x, hx, rfl⟩ := (W'.endAt (.inr i)).map.image_source_eq_target.superset hy
    refine (hyR ((p.time_nonpos (p.apply_inr_mem i x ?_)).trans_lt hR)).elim
    exact (one_mul x.1).subst (((W'.endAt (.inr i)).mem_source_map x).1 hx)

end Late

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M L R : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [TopologicalSpace L] [OrbifoldSpace I L] [TopologicalSpace R]
  [OrbifoldSpace I R] {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}
  (h : IsJoin F W' W'' a a' c) {k : η}
include h

/-- **The slices of an automorphism on a neck** lie in a group if the middle one does. -/
private theorem IsJoin.comp_map_mem {G : Subgroup ((K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : (K k).bundle.innerAutomorphisms ≤ G) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ F.automorphisms) (hU' : (fun y => U (c k (0, y))) ∈ G) {t : ℝ} (ht : 0 < t) :
    (fun y => U (a ((W'.endAt (.inl k)).map (t, y)))) ∈ G := by
  obtain ⟨u, -, h1, -, v, δ, hδ, h3⟩ := h.exists_hasSlice hU k
  have h4 (y) := h3 0 (abs_zero.trans_lt hδ) y
  have h5 : (fun y => U (c k (0, y))) / u ∈ (K k).bundle.innerAutomorphisms :=
    ⟨fun y => v (0, y), ⟨MetricBundle.isSmooth_iff.2 fun y => (h4 y).2.1.slice,
      fun y => (h4 y).2.2.1⟩, fun y q => ((h4 y).2.2.2 ((u y).symm q)).trans
        (by rw [LinearIsometryEquiv.apply_symm_apply])⟩
  have h6 : (fun y : (K k).Slice => U (a ((W'.endAt (.inl k)).map (t, y)))) / u ∈
      (K k).bundle.innerAutomorphisms :=
    h1.div_mem_of_pos (h.comp_left_mem_automorphisms hU) (ht.trans_eq (one_mul t).symm)
  have h7 := mul_mem (hG h6) (mul_mem (inv_mem (hG h5)) hU')
  rwa [inv_div, div_mul_cancel, div_mul_cancel] at h7

omit [I.Boundaryless] [J.Boundaryless] in
/-- The slices of the neck are separated from the other ends. -/
private theorem IsJoin.notMem_closure {φ : (K k).Slice → M}
    (hφ : φ ∈ neckSlices W' W'' a a' (fun k => c k) k) (y : (K k).Slice) :
    φ y ∉ closure (a '' (⋃ l, (W'.endAt (.inr l)).map.target) ∪
      a' '' ⋃ l, (W''.endAt (.inr l)).map.target) := by
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  have key {Z : Set M} (hZ : IsOpen Z) (hy : φ y ∈ Z)
      (h1 : ∀ x, x ∉ (W'.endAt (.inl k)).map.target → a x ∉ Z)
      (h2 : ∀ x, x ∉ (W''.endAt (.inl k)).map.target → a' x ∉ Z) :
      φ y ∉ closure (a '' (⋃ l, (W'.endAt (.inr l)).map.target) ∪
        a' '' ⋃ l, (W''.endAt (.inr l)).map.target) := fun h3 => by
    obtain ⟨_, hz, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩⟩ := mem_closure_iff.1 h3 Z hZ hy
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      exact h1 x (disjoint_left.1 (W'.isEndSystem.disjoint Sum.inr_ne_inl) hl) hz
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      exact h2 x (disjoint_left.1 (W''.isEndSystem.disjoint Sum.inr_ne_inl) hl) hz
  obtain rfl | ⟨t, ht, rfl | rfl⟩ := hφ
  · obtain ⟨δ, hδ, h3⟩ := h.exists_eq_map_left k 0
    obtain ⟨δ', hδ', h4⟩ := h.exists_eq_map_right k 0
    let e := (c k).restrOpen {p | |p.1| < min δ δ'} (isOpen_lt continuous_fst.abs continuous_const)
    refine key e.open_target (e.map_source (x := (0, y)) ⟨h.mem_source_neck k y,
      abs_zero.trans_lt (lt_min hδ hδ')⟩) (fun x hx hz => hx ?_) fun x hx hz => hx ?_
    · obtain ⟨⟨t, y'⟩, hp, h5⟩ : ∃ p ∈ e.source, e p = a x := ⟨_, e.map_target hz, e.right_inv hz⟩
      obtain ⟨s, hs, rfl⟩ := h3 t (lt_min_iff.1 hp.2).1 y' x h5.symm
      exact (W'.endAt (.inl k)).map.map_source
        (((W'.endAt (.inl k)).mem_source_map _).2 (hs.trans_eq (one_mul s).symm))
    · obtain ⟨⟨t, y'⟩, hp, h5⟩ : ∃ p ∈ e.source, e p = a' x := ⟨_, e.map_target hz, e.right_inv hz⟩
      obtain ⟨s, hs, rfl⟩ := h4 t (lt_min_iff.1 hp.2).2 y' x h5.symm
      exact (W''.endAt (.inl k)).map.map_source (((W''.endAt (.inl k)).mem_source_map _).2
        (hs.trans_eq ((neg_mul_neg 1 s).trans (one_mul s)).symm))
  · refine key (a.isOpen_image_of_subset_source (W'.endAt (.inl k)).map.open_target fun x _ => hl x)
      ⟨_, (W'.endAt (.inl k)).map.map_source (((W'.endAt (.inl k)).mem_source_map (t, y)).2
        (ht.trans_eq (one_mul t).symm)), rfl⟩ ?_ ?_
    · rintro x hx ⟨x', hx', h1⟩
      exact hx (a.injOn (hl _) (hl _) h1 ▸ hx')
    · rintro x hx ⟨x', hx', h1⟩
      exact disjoint_left.1 h.disjoint (a.map_source (hl x')) (h1 ▸ a'.map_source (hr x))
  · refine key (a'.isOpen_image_of_subset_source (W''.endAt (.inl k)).map.open_target
      fun x _ => hr x) ⟨_, (W''.endAt (.inl k)).map.map_source
        (((W''.endAt (.inl k)).mem_source_map (-t, y)).2
          (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm)), rfl⟩ ?_ ?_
    · rintro x hx ⟨x', hx', h1⟩
      exact disjoint_left.1 h.disjoint (a.map_source (hl x)) (h1 ▸ a'.map_source (hr x'))
    · rintro x hx ⟨x', hx', h1⟩
      exact hx (a'.injOn (hr _) (hr _) h1 ▸ hx')

end Neck

namespace ModTwoSlice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Part

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ κ₁ ι : Type} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}
  {N₁ : κ₁ → ModTwoSlice} {ε₁ : κ₁ → ℝ}
  {G₁ : ∀ k, Subgroup ((N₁ k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {U : F.Ends (fun k => (N₁ k).datum) ε₁} {σ : κ ≃ κ₁} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {j : OpenPartialHomeomorph O M} {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
  {V : F'.Ends (Sum.elim N fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The ends of an orbifold with conical points may be listed in another way. -/
theorem IsConical.of_isReindexed (h : IsConical F U G₁ N₀ q c r O C ν)
    {W : F.Ends (fun k => (N₁ (σ k)).datum) fun k => ε₁ (σ k)} (hW : W.time = U.time) :
    IsConical F W (N := fun k => N₁ (σ k)) (fun k => G₁ (σ k)) N₀ q c r O C ν :=
  { h with
    mem := fun x hx => h.mem x (hW ▸ hx)
    exists_time_pos := fun S hS hne => hW ▸ h.exists_time_pos S hS hne
    exists_time_pos_strata := fun S hS hne => hW ▸ h.exists_time_pos_strata S hS hne
    isSymmetryGroup := fun k => h.isSymmetryGroup (σ k) }

variable [Finite κ] [Finite ι] (h : IsConical F U G₁ N₀ q c r O C ν) (hU : W.IsReindexed U σ)
include h hU

omit [Finite κ] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The components without the points have ends. -/
private theorem exists_time_pos_aux (p : Puncture V W j q K) (hj : ∀ y, j y = y) :
    (∀ S : Set O, IsClopen S → S.Nonempty → ∃ y ∈ S, 0 < V.time y) ∧
      ∀ S : Set O, IsClopenOnStrata I S → (S ∩ p.outer C).Nonempty → ∃ y ∈ S, 0 < V.time y := by
  obtain ⟨h1, h2, h3, -⟩ := hU
  obtain rfl : N = fun k => (N₁ (σ k)).datum := funext h1
  obtain rfl : ε = fun k => ε₁ (σ k) := funext h2
  obtain ⟨h4, h5⟩ := (h.of_isReindexed h3).exists_time_pos_outer p hj
  exact ⟨fun S hS hne => let ⟨k, x, hx, hxS⟩ := h4 S hS hne
    ⟨_, hxS, hx.trans_eq (V.isEndSystem.apply_map (.inl k) x
      (((V.endAt (.inl k)).mem_source_map x).2 hx)).symm⟩, h5⟩

/-- The data without the points. -/
private theorem data_aux {p : Puncture V W j q K} (hCK : Disjoint C K) {κ' : Type}
    {N' : κ' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {V' : F'.Ends N' ε'} {τ : κ' ≃ κ ⊕ ι}
    (hV : V'.IsReindexed V τ) {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, (N k).IsSymmetryGroup (G k))
    {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG' : ∀ k, HEq (G' k) (outerGroups (fun _ => N₀.datum) G (τ k))) {R : ℝ} (hR : 0 < R)
    {P : Family F Unit} (hP : P.IsCylindrical W) (hP1 : P.metric () = 1)
    (hPl : W.IsLate (P.term ()) R) (hPs : W.IsSlicewise G (P.term ()))
    (hPr : P.IsRegularBelow W C univ 0) {P' : Family F' Unit} (hP' : p.IsPulled P' P)
    (hPc : P'.IsCylindrical V) (hPR : ∀ S, j ⁻¹' {x | R ≤ W.time x} ⊆ S → P'.IsWithin S) :
    P'.IsCylindrical V' ∧ P'.metric () = 1 ∧ P'.IsWithin {x | R ≤ V'.time x} ∧
      V'.IsLate (P'.term ()) R ∧ (P'.metric (), P'.term ()) ∈ F'.commutingData (V'.symmetries G') ∧
        P'.IsRegularBelow V' (p.outer C) univ 0 := by
  have := sigmaCompactSpace_quotient I O
  obtain ⟨h1, h2, h3, -⟩ := hU
  obtain rfl : N = fun k => (N₁ (σ k)).datum := funext h1
  obtain rfl : ε = fun k => ε₁ (σ k) := funext h2
  have h4 := h.of_isReindexed h3
  have h5 (k) : ConnectedSpace (N₁ (σ k)).datum.Slice := (N₁ (σ k)).connectedSpace
  have h6 : ConnectedSpace N₀.datum.Slice := N₀.connectedSpace
  have h7 (S) (hS : j ⁻¹' C ⊆ S) : P'.IsWithin S :=
    hPR S ((preimage_mono fun x hx => h4.mem x (hR.trans_le hx)).trans hS)
  refine ⟨hV.isCylindrical hPc, MetricFrame.Stretch.ext (funext fun y => ?_), hPR _ fun y hy => ?_,
    hV.isLate (hP'.isLate hR (hPR _ subset_rfl) hPl), ?_, hV.isRegularBelow
      (hP'.isRegularBelow (fun _ => h.isLink.term_eq_zero) (fun k => (N₁ (σ k)).isRegular)
        (fun _ => N₀.isRegular) (fun _ => h.isLink.subsingleton) h4.exists_time_pos hP hPc hCK h7
          hPr)⟩
  · rw [hP'.metric_eq, hP1]
    rfl
  · exact hV.time_eq ▸ p.le_time hR hy
  · rw [hV.symmetries_eq hG']
    exact hP'.mem_commutingData h.isClosed h4.mem hCK (h7 _ subset_rfl) hG
      (fun _ => h.isLink.isUniformGroup) hPs

end Part

section Boundary

variable {κ κ' ι₁ ι₂ : Type} {N : κ ⊕ κ' → ModTwoSlice} {N₀ : ModTwoSlice} {ε : κ ⊕ κ' → ℝ}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

variable (N N₀) (ι₁ ι₂) in
/-- The slices at the ends of the two parts. -/
private def partSlice : (κ ⊕ ι₁) ⊕ (κ' ⊕ ι₂) → ModTwoSlice :=
  Sum.elim (outerSlice (fun k => N (.inl k)) N₀) (outerSlice (fun k => N (.inr k)) N₀)

variable (N₀ G) (ι₁ ι₂) in
/-- The groups at the ends of the two parts. -/
private def partGroup (k : (κ ⊕ ι₁) ⊕ (κ' ⊕ ι₂)) :
    Subgroup ((partSlice ι₁ ι₂ N N₀ k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  k.rec (outerGroups (fun _ => N₀.datum) fun k => G (.inl k))
    (outerGroups (fun _ => N₀.datum) fun k => G (.inr k))

/-- The orbits at the ends of the two parts. -/
private def partOrbit (s : ∀ k, (N k).datum.Orbit (G k))
    (t : ∀ _ : ι₁ ⊕ ι₂, N₀.datum.Orbit N₀.datum.bundle.automorphisms)
    (k : (κ ⊕ ι₁) ⊕ (κ' ⊕ ι₂)) :
    (partSlice ι₁ ι₂ N N₀ k).datum.Orbit (partGroup ι₁ ι₂ N₀ G k) :=
  k.rec (fun k => k.rec (fun k => s (.inl k)) fun i => t (.inl i))
    fun k => k.rec (fun k => s (.inr k)) fun i => t (.inr i)

/-- Other orbits at the old ends. -/
private theorem update_partOrbit {_ : DecidableEq (κ ⊕ κ')}
    {_ : DecidableEq ((κ ⊕ ι₁) ⊕ (κ' ⊕ ι₂))} (s : ∀ k, (N k).datum.Orbit (G k))
    (t : ∀ _ : ι₁ ⊕ ι₂, N₀.datum.Orbit N₀.datum.bundle.automorphisms) :
    (∀ k (x : (N (.inl k)).datum.Orbit (G (.inl k))),
      Function.update (partOrbit s t) (.inl (.inl k)) x =
        partOrbit (Function.update s (.inl k) x) t) ∧
      ∀ k (x : (N (.inr k)).datum.Orbit (G (.inr k))),
        Function.update (partOrbit s t) (.inr (.inl k)) x =
          partOrbit (Function.update s (.inr k) x) t := by
  have h1 {k l : κ ⊕ κ'} (hl : l ≠ k) (x) : Function.update s k x l = s l :=
    Function.update_of_ne hl x s
  refine ⟨fun k x => funext ?_, fun k x => funext ?_⟩
  · rintro ((l | i) | (l | i))
    · by_cases hl : l = k
      · subst hl
        exact (Function.update_self _ _ _).trans (Function.update_self (.inl l) x s).symm
      · have h2 := h1 (k := .inl k) (l := .inl l) (by simpa) x
        exact (Function.update_of_ne (by simpa) _ _).trans h2.symm
    · exact Function.update_of_ne (by simp) _ _
    · have h2 := h1 (k := .inl k) (l := .inr l) (by simp) x
      exact (Function.update_of_ne (by simp) _ _).trans h2.symm
    · exact Function.update_of_ne (by simp) _ _
  · rintro ((l | i) | (l | i))
    · have h2 := h1 (k := .inr k) (l := .inl l) (by simp) x
      exact (Function.update_of_ne (by simp) _ _).trans h2.symm
    · exact Function.update_of_ne (by simp) _ _
    · by_cases hl : l = k
      · subst hl
        exact (Function.update_self _ _ _).trans (Function.update_self (.inr l) x s).symm
      · have h2 := h1 (k := .inr k) (l := .inr l) (by simpa) x
        exact (Function.update_of_ne (by simpa) _ _).trans h2.symm
    · exact Function.update_of_ne (by simp) _ _

/-- **The boundary**: the numbers of trajectories at the new ends cancel. -/
private theorem orbitBoundary_partGroup [Fintype κ] [Fintype κ'] [Fintype ι₁] [Fintype ι₂]
    (h : N₀.IsLink) (f : (∀ k, (partSlice ι₁ ι₂ N N₀ k).datum.Orbit (partGroup ι₁ ι₂ N₀ G k)) →
      ZMod 2) (s : ∀ k, (N k).datum.Orbit (G k))
    (t : ∀ _ : ι₁ ⊕ ι₂, N₀.datum.Orbit N₀.datum.bundle.automorphisms) :
    orbitBoundary (N := partSlice ι₁ ι₂ N N₀) (partGroup ι₁ ι₂ N₀ G)
        (Sum.elim (Sum.elim (fun k => ε (.inl k)) fun _ => 1)
          (Sum.elim (fun k => ε (.inr k)) fun _ => 1)) f (partOrbit s t) =
      orbitBoundary G ε (fun s => f (partOrbit s t)) s := by
  have h0 (t₀ : N₀.datum.Orbit N₀.datum.bundle.automorphisms)
      (g : N₀.datum.Orbit N₀.datum.bundle.automorphisms → ZMod 2) :
      ∑ᶠ t', (if (0 : ℝ) < 1 then N₀.orbitDifferential N₀.datum.bundle.automorphisms t' t₀ else
        N₀.orbitDifferential N₀.datum.bundle.automorphisms t₀ t') * g t' = 0 := by
    simp [h.orbitDifferential_eq_zero]
  refine (Fintype.sum_sum_type _).trans (.trans ?_ (Fintype.sum_sum_type _).symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Fintype.sum_sum_type _).trans ((add_eq_left.2 (Finset.sum_eq_zero fun i _ =>
      h0 (t (.inl i)) _)).trans (Finset.sum_congr rfl fun k _ => finsum_congr fun t' => ?_))
    exact congrArg₂ (· * ·) rfl (congrArg f ((update_partOrbit s t).1 k t'))
  · refine (Fintype.sum_sum_type _).trans ((add_eq_left.2 (Finset.sum_eq_zero fun i _ =>
      h0 (t (.inr i)) _)).trans (Finset.sum_congr rfl fun k _ => finsum_congr fun t' => ?_))
    exact congrArg₂ (· * ·) rfl (congrArg f ((update_partOrbit s t).2 k t'))

end Boundary

variable {M L R : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace L] [OrbifoldSpace I L]
  [T2Space L] [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L] [TopologicalSpace R]
  [OrbifoldSpace I R] [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T₁ : MetricFrame I L 4} {T₂ : MetricFrame I R 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {κ κ' κ₁ κ₂ ι₁ ι₂ : Type} [Fintype κ] [Fintype κ'] [Fintype ι₁] [Fintype ι₂]
  {N : κ ⊕ κ' → ModTwoSlice} {S N₀ : ModTwoSlice} {ε : κ ⊕ κ' → ℝ}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {GS : Subgroup (S.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {W : F.Ends (fun k => (N k).datum) ε}
  {W₁ : F₁.Ends (Sum.elim (fun _ : Fin 1 => S.datum) fun k => (N (.inl k)).datum)
    (Sum.elim (fun _ => 1) fun k => ε (.inl k))}
  {W₂ : F₂.Ends (Sum.elim (fun _ : Fin 1 => S.datum) fun k => (N (.inr k)).datum)
    (Sum.elim (fun _ => -1) fun k => ε (.inr k))}
  {a : OpenPartialHomeomorph L M} {a' : OpenPartialHomeomorph R M}
  {c : Fin 1 → OpenPartialHomeomorph (ℝ × S.datum.Slice) M} {C K : Set M} {C₁ K₁ : Set L}
  {C₂ K₂ : Set R} {ν : ℕ} {R₀ : ℝ} {q₁ : ι₁ → L} {q₂ : ι₂ → R}
  -- the points of the composite and of its parts
  {e : ι₁ ⊕ ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι₁ ⊕ ι₂ → ℝ}
  {e₁ : ι₁ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) L} {r₁ : ι₁ → ℝ}
  {e₂ : ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) R} {r₂ : ι₂ → ℝ}
  {O : Opens M} {O₁ : Opens L} {O₂ : Opens R} {N₁ : κ₁ → ModTwoSlice} {ε₁ : κ₁ → ℝ}
  {G₁ : ∀ k, Subgroup ((N₁ k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {U₁ : F₁.Ends (fun k => (N₁ k).datum) ε₁} {N₂ : κ₂ → ModTwoSlice} {ε₂ : κ₂ → ℝ}
  {G₂ : ∀ k, Subgroup ((N₂ k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {U₂ : F₂.Ends (fun k => (N₂ k).datum) ε₂} {σ₁ : Fin 1 ⊕ κ ≃ κ₁} {σ₂ : Fin 1 ⊕ κ' ≃ κ₂}
  -- the composite and its parts without the points
  {T' : MetricFrame I O 4} {T₁' : MetricFrame I O₁ 4} {T₂' : MetricFrame I O₂ 4}
  {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'} {F₂' : QuaternionBundle T₂'}
  {V : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ : ι₁ ⊕ ι₂ => N₀.datum)
    (Sum.elim ε fun _ => 1)}
  {V₁ : F₁'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => S.datum) fun k => (N (.inl k)).datum)
    fun _ : ι₁ => N₀.datum) (Sum.elim (Sum.elim (fun _ => 1) fun k => ε (.inl k)) fun _ => 1)}
  {V₂ : F₂'.Ends (Sum.elim (Sum.elim (fun _ : Fin 1 => S.datum) fun k => (N (.inr k)).datum)
    fun _ : ι₂ => N₀.datum) (Sum.elim (Sum.elim (fun _ => -1) fun k => ε (.inr k)) fun _ => 1)}
  {V₁' : F₁'.Ends (Sum.elim (fun _ : Fin 1 => S.datum)
    (Sum.elim (fun k => (N (.inl k)).datum) fun _ : ι₁ => N₀.datum))
      (Sum.elim (fun _ => 1) (Sum.elim (fun k => ε (.inl k)) fun _ => 1))}
  {V₂' : F₂'.Ends (Sum.elim (fun _ : Fin 1 => S.datum)
    (Sum.elim (fun k => (N (.inr k)).datum) fun _ : ι₂ => N₀.datum))
      (Sum.elim (fun _ => -1) (Sum.elim (fun k => ε (.inr k)) fun _ => 1))}
  {j : OpenPartialHomeomorph O M} {j₁ : OpenPartialHomeomorph O₁ L}
  {j₂ : OpenPartialHomeomorph O₂ R} {i₁ : OpenPartialHomeomorph O₁ O}
  {i₂ : OpenPartialHomeomorph O₂ O} {c' : Fin 1 → OpenPartialHomeomorph (ℝ × S.datum.Slice) O}
  {p : Puncture V W j (Sum.elim (a ∘ q₁) (a' ∘ q₂)) K} {p₁ : Puncture V₁ W₁ j₁ q₁ K₁}
  {p₂ : Puncture V₂ W₂ j₂ q₂ K₂}

/-- **The number of solutions without some points of a composite** is homotopic to the number of
pairs of solutions on the two parts without these points. -/
theorem exists_orbitBoundary_eq_outerNumber_add
    (hWa : ∀ k t y, 0 < ε (.inl k) * t →
      (W.endAt (.inl k)).map (t, y) = a ((W₁.endAt (.inr k)).map (t, y)))
    (hWa' : ∀ k t y, 0 < ε (.inr k) * t →
      (W.endAt (.inr k)).map (t, y) = a' ((W₂.endAt (.inr k)).map (t, y)))
    (hν : 1 < ν) (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hF : IsConical F W G N₀ (Sum.elim (a ∘ q₁) (a' ∘ q₂)) e r O C ν)
    (hF₁ : IsConical F₁ U₁ G₁ N₀ q₁ e₁ r₁ O₁ C₁ ν) (hU₁ : W₁.IsReindexed U₁ σ₁)
    (hF₂ : IsConical F₂ U₂ G₂ N₀ q₂ e₂ r₂ O₂ C₂ ν) (hU₂ : W₂.IsReindexed U₂ σ₂)
    (hGd : ∀ k, (N k).datum.IsDetected (G k)) (hGS : S.datum.IsSymmetryGroup GS)
    -- without the points
    (hj : ∀ y, j y = y) (hj₁ : ∀ y, j₁ y = y) (hj₂ : ∀ y, j₂ y = y) (hCK : Disjoint C K)
    (hCK₁ : Disjoint C₁ K₁) (hCK₂ : Disjoint C₂ K₂)
    (h : IsJoin F' V₁' V₂' i₁ i₂ c') (hV₁ : V₁'.IsReindexed V₁ (Equiv.sumAssoc _ _ _).symm)
    (hV₂ : V₂'.IsReindexed V₂ (Equiv.sumAssoc _ _ _).symm) (hi₁ : ∀ y, j (i₁ y) = a y)
    (hi₂ : ∀ y, j (i₂ y) = a' y) (hc' : ∀ k y, j (c' k (0, y)) = c k (0, y))
    (hVa : ∀ i x, 0 < x.1 →
      a (j₁ ((V₁.endAt (.inr i)).map x)) = j ((V.endAt (.inr (.inl i))).map x))
    (hVa' : ∀ i x, 0 < x.1 →
      a' (j₂ ((V₂.endAt (.inr i)).map x)) = j ((V.endAt (.inr (.inr i))).map x))
    (hVG : ∀ U ∈ V.symmetries (outerGroups (fun _ => N₀.datum) G),
      (fun y => U (c' 0 (0, y))) ∈ GS)
    -- the data
    {B : Set S.datum.Slice} (hCB : ∀ φ ∈ neckSlices W₁ W₂ a a' (fun k => c k) 0, φ ⁻¹' C = B)
    (hR₀ : 0 < R₀) {P : Family F Unit} (hP : IsRegularDatum P W G C) (hP1 : P.metric () = 1)
    (hPl : W.IsLate (P.term ()) R₀) (hPs : W.IsSlicewise G (P.term ()))
    {Q₁ : Family F₁ Unit} (hQ₁ : Q₁.IsCylindrical W₁) (hQ₁1 : Q₁.metric () = 1)
    (hQ₁l : W₁.IsLate (Q₁.term ()) R₀)
    (hQ₁s : W₁.IsSlicewise (Sum.rec (fun _ => GS) fun k => G (.inl k)) (Q₁.term ()))
    (hQ₁r : Q₁.IsRegularBelow W₁ C₁ univ 0) {Q₂ : Family F₂ Unit} (hQ₂ : Q₂.IsCylindrical W₂)
    (hQ₂1 : Q₂.metric () = 1) (hQ₂l : W₂.IsLate (Q₂.term ()) R₀)
    (hQ₂s : W₂.IsSlicewise (Sum.rec (fun _ => GS) fun k => G (.inr k)) (Q₂.term ()))
    (hQ₂r : Q₂.IsRegularBelow W₂ C₂ univ 0)
    -- the data without the points
    {P' : Family F' Unit} (hP' : p.IsPulled P' P) (hPc : P'.IsCylindrical V)
    (hPA : ∀ S, j ⁻¹' {x | R₀ ≤ W.time x} ⊆ S → P'.IsWithin S) {Q₁' : Family F₁' Unit}
    (hQ₁' : p₁.IsPulled Q₁' Q₁) (hQ₁c : Q₁'.IsCylindrical V₁)
    (hQ₁A : ∀ S, j₁ ⁻¹' ({x | R₀ ≤ W₁.time x} ∩ a ⁻¹' C) ⊆ S → Q₁'.IsWithin S)
    {Q₂' : Family F₂' Unit} (hQ₂' : p₂.IsPulled Q₂' Q₂) (hQ₂c : Q₂'.IsCylindrical V₂)
    (hQ₂A : ∀ S, j₂ ⁻¹' ({x | R₀ ≤ W₂.time x} ∩ a' ⁻¹' C) ⊆ S → Q₂'.IsWithin S)
    (t : ∀ _ : ι₁ ⊕ ι₂, N₀.datum.Orbit N₀.datum.bundle.automorphisms) :
    ∃ f, ∀ s, (V.outerNumber G P' s t : ZMod 2) +
        (LongNeck.orbitPairs V₁' V₂' Q₁' Q₂' GS
          (outerGroups (fun _ => N₀.datum) fun k => G (.inl k))
            (outerGroups (fun _ => N₀.datum) fun k => G (.inr k))
              (fun k => k.rec (fun k => s (.inl k)) fun i => t (.inl i))
                fun k => k.rec (fun k => s (.inr k)) fun i => t (.inr i)).ncard =
      orbitBoundary G ε f s := by
  have := sigmaCompactSpace_quotient I O
  have := sigmaCompactSpace_quotient I O₁
  have := sigmaCompactSpace_quotient I O₂
  -- the ends of the two parts
  obtain ⟨V', hV'⟩ := V.exists_isReindexed (Equiv.sumSumSumComm κ ι₁ κ' ι₂)
    (N' := fun k => (partSlice ι₁ ι₂ N N₀ k).datum)
    (ε' := Sum.elim (Sum.elim (fun k => ε (.inl k)) fun _ => 1)
      (Sum.elim (fun k => ε (.inr k)) fun _ => 1))
    (by rintro ((k | i) | (k | i)) <;> rfl) (by rintro ((k | i) | (k | i)) <;> rfl)
  have hG' (k) : HEq (partGroup ι₁ ι₂ N₀ G k)
      (outerGroups (fun _ => N₀.datum) G (Equiv.sumSumSumComm κ ι₁ κ' ι₂ k)) := by
    rcases k with (k | i) | (k | i) <;> rfl
  have hjj {x y : O} (h : j x = j y) : x = y := Subtype.ext ((hj x).symm.trans (h.trans (hj y)))
  have hL (k : κ ⊕ ι₁) (t) (y : (partSlice ι₁ ι₂ N N₀ (.inl k)).datum.Slice)
      (ht : 0 < (Sum.elim (fun k => ε (.inl k)) fun _ => 1 : κ ⊕ ι₁ → ℝ) k * t) :
      (V'.endAt (.inl k)).map (t, y) = i₁ ((V₁'.endAt (.inr k)).map (t, y)) := by
    refine hjj (.trans ?_ (hi₁ _).symm)
    rcases k with k | i
    · have h1 : V'.endAt (.inl (.inl k)) = V.endAt (.inl (.inl k)) := eq_of_heq (hV'.endAt_heq _)
      have h2 : V₁'.endAt (.inr (.inl k)) = V₁.endAt (.inl (.inr k)) := eq_of_heq (hV₁.endAt_heq _)
      rw [h1, h2, ← hj₁]
      exact (p.apply_inl (.inl k) (t, y) ht).trans ((hWa k t y ht).trans
        (congrArg a (p₁.apply_inl (.inr k) (t, y) ht)).symm)
    · have h1 : V'.endAt (.inl (.inr i)) = V.endAt (.inr (.inl i)) := eq_of_heq (hV'.endAt_heq _)
      have h2 : V₁'.endAt (.inr (.inr i)) = V₁.endAt (.inr i) := eq_of_heq (hV₁.endAt_heq _)
      rw [h1, h2, ← hj₁]
      exact (hVa i (t, y) (ht.trans_eq (one_mul t))).symm
  have hR (k : κ' ⊕ ι₂) (t) (y : (partSlice ι₁ ι₂ N N₀ (.inr k)).datum.Slice)
      (ht : 0 < (Sum.elim (fun k => ε (.inr k)) fun _ => 1 : κ' ⊕ ι₂ → ℝ) k * t) :
      (V'.endAt (.inr k)).map (t, y) = i₂ ((V₂'.endAt (.inr k)).map (t, y)) := by
    refine hjj (.trans ?_ (hi₂ _).symm)
    rcases k with k | i
    · have h1 : V'.endAt (.inr (.inl k)) = V.endAt (.inl (.inr k)) := eq_of_heq (hV'.endAt_heq _)
      have h2 : V₂'.endAt (.inr (.inl k)) = V₂.endAt (.inl (.inr k)) := eq_of_heq (hV₂.endAt_heq _)
      rw [h1, h2, ← hj₂]
      exact (p.apply_inl (.inr k) (t, y) ht).trans ((hWa' k t y ht).trans
        (congrArg a' (p₂.apply_inl (.inr k) (t, y) ht)).symm)
    · have h1 : V'.endAt (.inr (.inr i)) = V.endAt (.inr (.inr i)) := eq_of_heq (hV'.endAt_heq _)
      have h2 : V₂'.endAt (.inr (.inr i)) = V₂.endAt (.inr i) := eq_of_heq (hV₂.endAt_heq _)
      rw [h1, h2, ← hj₂]
      exact (hVa' i (t, y) (ht.trans_eq (one_mul t))).symm
  -- the data
  have hW : W.IsReindexed W (.refl _) := ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => .rfl⟩
  obtain ⟨hPc', hP1', hPR, hPl', hPG, hPr⟩ := data_aux hF hW hCK hV' hF.isSymmetryGroup hG' hR₀
    hP.isCylindrical hP1 hPl hPs hP.isRegularBelow hP' hPc hPA
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6⟩ := data_aux hF₁ hU₁ hCK₁ hV₁
    (Sum.rec (fun _ => hGS) fun k => hF.isSymmetryGroup (.inl k))
    (G' := Sum.rec (fun _ => GS) fun k => partGroup ι₁ ι₂ N₀ G (.inl k))
    (by rintro (k | k | i) <;> rfl) hR₀ hQ₁ hQ₁1 hQ₁l hQ₁s hQ₁r hQ₁' hQ₁c fun S hS =>
      hQ₁A S ((preimage_mono inter_subset_left).trans hS)
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩ := data_aux hF₂ hU₂ hCK₂ hV₂
    (Sum.rec (fun _ => hGS) fun k => hF.isSymmetryGroup (.inr k))
    (G' := Sum.rec (fun _ => GS) fun k => partGroup ι₁ ι₂ N₀ G (.inr k))
    (by rintro (k | k | i) <;> rfl) hR₀ hQ₂ hQ₂1 hQ₂l hQ₂s hQ₂r hQ₂' hQ₂c fun S hS =>
      hQ₂A S ((preimage_mono inter_subset_left).trans hS)
  have hs (k) : ConnectedSpace (partSlice ι₁ ι₂ N N₀ k).datum.Slice :=
    (partSlice ι₁ ι₂ N N₀ k).connectedSpace
  have hd : IsRegularDatum P' (N := partSlice ι₁ ι₂ N N₀) V' (partGroup ι₁ ι₂ N₀ G) (p.outer C) :=
    ⟨hPc', ⟨R₀, mem_slicedData_of_isLate hPl' (fun _ _ => by rw [hP1']; rfl) le_rfl hR₀⟩, hPG, hPr⟩
  -- the neck
  have hU (U) (hU : U ∈ V'.symmetries (partGroup ι₁ ι₂ N₀ G)) : (fun x => U (i₁ x)) ∈
      V₁'.symmetries (Sum.rec (fun _ => GS) fun k => partGroup ι₁ ι₂ N₀ G (.inl k)) := by
    have h1 := hVG U (hV'.symmetries_eq hG' ▸ hU)
    obtain ⟨hU, R, hR'⟩ := hU
    refine ⟨h.comp_left_mem_automorphisms hU, max R 0, ?_⟩
    rintro (k | k) t ht
    · obtain rfl := Subsingleton.elim k 0
      exact h.comp_map_mem hGS.innerAutomorphisms_le hU h1
        (((le_max_right R 0).trans_lt ht).trans_eq (one_mul t))
    · have h2 := hR' (.inl k) t ((le_max_left R 0).trans_lt ht)
      rwa [funext fun y => congrArg U (hL k t y ((le_max_right R 0).trans_lt ht))] at h2
  have hB (φ) (hφ : φ ∈ neckSlices V₁' V₂' i₁ i₂ (fun k => c' k) 0) : φ ⁻¹' (p.outer C) = B := by
    rw [← hCB (fun y => j (φ y)) ?_]
    · refine Subset.antisymm (fun y hy => hy.resolve_right fun h1 => ?_) fun y hy => .inl hy
      refine h.notMem_closure hφ y (closure_mono (iUnion_subset ?_) h1)
      rintro (i | i) z hz
      · obtain ⟨x, hx, rfl⟩ := (V.endAt (.inr (.inl i))).map.image_source_eq_target.superset hz
        have hx' : 0 < 1 * x.1 := ((V.endAt (.inr (.inl i))).mem_source_map x).1 hx
        have h2 : V'.endAt (.inl (.inr i)) = V.endAt (.inr (.inl i)) := eq_of_heq (hV'.endAt_heq _)
        exact .inl ⟨_, mem_iUnion.2 ⟨.inr i, (V₁'.endAt (.inr (.inr i))).map.map_source
          (((V₁'.endAt (.inr (.inr i))).mem_source_map x).2 hx')⟩,
            (hL (.inr i) x.1 x.2 hx').symm.trans (congrArg (fun e => e.map x) h2)⟩
      · obtain ⟨x, hx, rfl⟩ := (V.endAt (.inr (.inr i))).map.image_source_eq_target.superset hz
        have hx' : 0 < 1 * x.1 := ((V.endAt (.inr (.inr i))).mem_source_map x).1 hx
        have h2 : V'.endAt (.inr (.inr i)) = V.endAt (.inr (.inr i)) := eq_of_heq (hV'.endAt_heq _)
        exact .inr ⟨_, mem_iUnion.2 ⟨.inr i, (V₂'.endAt (.inr (.inr i))).map.map_source
          (((V₂'.endAt (.inr (.inr i))).mem_source_map x).2 hx')⟩,
            (hR (.inr i) x.1 x.2 hx').symm.trans (congrArg (fun e => e.map x) h2)⟩
    · obtain rfl | ⟨t, ht, rfl | rfl⟩ := hφ
      · exact .inl (funext (hc' 0))
      · have h2 : V₁'.endAt (.inl 0) = V₁.endAt (.inl (.inl 0)) := eq_of_heq (hV₁.endAt_heq _)
        refine .inr ⟨t, ht, .inl (funext fun y => (hi₁ _).trans ?_)⟩
        rw [h2, ← hj₁]
        exact congrArg a (p₁.apply_inl (.inl 0) (t, y) (ht.trans_eq (one_mul t).symm))
      · have h2 : V₂'.endAt (.inl 0) = V₂.endAt (.inl (.inl 0)) := eq_of_heq (hV₂.endAt_heq _)
        refine .inr ⟨t, ht, .inr (funext fun y => (hi₂ _).trans ?_)⟩
        rw [h2, ← hj₂]
        exact congrArg a' (p₂.apply_inl (.inl 0) (-t, y)
          (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm))
  -- the components have ends
  obtain ⟨h1, h2⟩ := hF.exists_time_pos_outer p hj
  obtain ⟨h3, h4⟩ := exists_time_pos_aux hF₁ hU₁ p₁ hj₁
  obtain ⟨h5, h6⟩ := exists_time_pos_aux hF₂ hU₂ p₂ hj₂
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_orbitPairs h (N := partSlice ι₁ ι₂ N N₀)
    (G := partGroup ι₁ ι₂ N₀ G) (W := V') hL hR hν (zero_lt_one.trans hν) (zero_lt_one.trans hν)
    hF.hasIndexStep hF₁.hasIndexStep hF₂.hasIndexStep hF.isSharp hF₁.isSharp hF₂.isSharp
    hF.hasSignChart hF₁.hasSignChart hF₂.hasSignChart hF.not_isClopenOnStrata
    hF₁.not_isClopenOnStrata hF₂.not_isClopenOnStrata
    (fun Z hZ hne => by
      obtain ⟨k, x, hx, hxZ⟩ := h1 Z hZ hne
      rcases k with k | k
      · have h7 : V'.endAt (.inl (.inl k)) = V.endAt (.inl (.inl k)) := eq_of_heq (hV'.endAt_heq _)
        exact ⟨.inl (.inl k), hF.isSymmetryGroup _, hGd _, x, hx, h7 ▸ hxZ⟩
      · have h7 : V'.endAt (.inr (.inl k)) = V.endAt (.inl (.inr k)) := eq_of_heq (hV'.endAt_heq _)
        exact ⟨.inr (.inl k), hF.isSymmetryGroup _, hGd _, x, hx, h7 ▸ hxZ⟩)
    (hV₁.time_eq ▸ h3) (hV₂.time_eq ▸ h5) (hV'.time_eq ▸ h2) (hV₁.time_eq ▸ h4)
    (hV₂.time_eq ▸ h6) (by
      rintro ((k | i) | (k | i))
      exacts [(hF.isSymmetryGroup _).isUniformGroup, hF.isLink.isUniformGroup,
        (hF.isSymmetryGroup _).isUniformGroup, hF.isLink.isUniformGroup])
    (by
      rintro ((k | i) | (k | i))
      exacts [hN _, hN₀, hN _, hN₀])
    hGS.isUniformGroup hGS.isStabilizer hU hB hR₀ hd hP1' hPR hPl' hL1 hL2 hL3 hL4
    (hQ₁A _ fun y hy => .inl (((hi₁ y).trans (congrArg a (hj₁ y).symm)).symm ▸ hy.2 : _ ∈ C))
    hL5 hL6 hR1 hR2 hR3 hR4
    (hQ₂A _ fun y hy => .inl (((hi₂ y).trans (congrArg a' (hj₂ y).symm)).symm ▸ hy.2 : _ ∈ C))
    hR5 hR6 (Family.liftsStabilizers_innerAutomorphisms _ _ _ _)
  refine ⟨fun s => f (partOrbit s t), fun s => ?_⟩
  rw [← orbitBoundary_partGroup hF.isLink, ← hf, hV'.symmetries_eq hG',
    hV'.withOrbits_eq hG' (s := fun k => k.rec s t) (by rintro ((k | i) | (k | i)) <;> rfl)]
  rfl

end ModTwoSlice

end FurtherProofs.Orbifold
