/-
A cocycle modulo two dual to a closed curve.
-/
import Canon.Lemmas.InstantonFloer.Admissible.LocalDuals

/-!
# A cocycle dual to a closed curve

Let every point of a closed subset of a 3-manifold have small boxes.  Local duals near two compact
parts of it that meet in finitely many points can be glued.  So there is a local dual near an arc, a
closed curve, and a disjoint union of closed curves, and then on the whole manifold.

## Main definitions

* `RefinedNotions.HasLocalDual`: there is a local dual near a subset.
* `RefinedNotions.HasBoxes`: every point of a subset has small boxes.

## Main results

* `RefinedNotions.HasLocalDual.union`: parts that meet in finitely many points.
* `RefinedNotions.HasBoxes.hasLocalDual_range`: closed curves.
* `RefinedNotions.HasLocalDual.exists_isLocalDual_univ`: the whole manifold.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] {Z K K' : Set Y}

/-- There is a local dual of `Z` near `K`. -/
def HasLocalDual (Z K : Set Y) : Prop := ∃ V φ, IsOpen V ∧ K ⊆ V ∧ IsLocalDual Z V φ

theorem HasLocalDual.mono (h : HasLocalDual Z K) (hK : K' ⊆ K) : HasLocalDual Z K' := by
  obtain ⟨V, φ, hV, hKV, hφ⟩ := h
  exact ⟨V, φ, hV, hK.trans hKV, hφ⟩

/-- Every point of `Z` has small boxes. -/
def HasBoxes (Z : Set Y) : Prop :=
  ∀ x ∈ Z, ∀ W ∈ 𝓝 x, ∃ P, IsBox Z P ∧ x ∈ range P ∧ range P ⊆ W

/-- Two local duals agree near a finite subset of `Z`, up to a coboundary. -/
private theorem HasBoxes.exists_isVanishingOn_sub [T2Space Y] (hZ : HasBoxes Z) {T V : Set Y}
    (hT : T.Finite) (hTZ : T ⊆ Z) (hV : IsOpen V) (hTV : T ⊆ V) {φ ψ : singularCochain Y (ZMod 2) 2}
    (hφ : IsLocalDual Z V φ) (hψ : IsLocalDual Z V ψ) :
    ∃ (O : Set Y) (η : singularCochain Y (ZMod 2) 1), IsOpen O ∧ T ⊆ O ∧ IsVanishingOn η Zᶜ ∧
      IsVanishingOn (φ - ψ - singularCoboundary (ZMod 2) Y (ZMod 2) 1 η) O := by
  classical
  obtain ⟨U, hU, hdisj⟩ := hT.t2_separation
  have h1 : ∀ x : T, ∃ (B : Set Y) (η : singularCochain Y (ZMod 2) 1), IsOpen B ∧ ↑x ∈ B ∧
      B ⊆ U x ∧ IsVanishingOn η Zᶜ ∧
        IsVanishingOn (φ - ψ - singularCoboundary (ZMod 2) Y (ZMod 2) 1 η) B := fun x => by
    obtain ⟨P, hP, hx, hPV⟩ := hZ x (hTZ x.2) (V ∩ U x)
      ((hV.inter (hU x).2).mem_nhds ⟨hTV x.2, (hU x).1⟩)
    obtain ⟨η, hη, h⟩ := hP.exists_isVanishingOn_sub (hφ.mono (hPV.trans inter_subset_left))
      (hψ.mono (hPV.trans inter_subset_left))
    exact ⟨range P, η, hP.1.isOpen_range, hx, hPV.trans inter_subset_right, hη, h⟩
  choose B η hB hxB hBU hη h using h1
  have hd : ∀ {x y : T} {z : Y}, z ∈ B x → z ∈ B y → x = y := fun {x y z} hx hy =>
    by_contra fun hxy => disjoint_left.1 (hdisj x.2 y.2 fun h => hxy (Subtype.ext h)) (hBU x hx)
      (hBU y hy)
  let ζ : singularCochain Y (ZMod 2) 1 := fun σ =>
    if h : ∃ x : T, ∀ t, SingularSimplex.toMap σ t ∈ B x then η h.choose σ else 0
  have hζ : ∀ x, IsVanishingOn (ζ - η x) (B x) := fun x σ hσ => by
    have h2 : ∃ x : T, ∀ t, SingularSimplex.toMap σ t ∈ B x := ⟨x, hσ⟩
    obtain ⟨t₀⟩ : Nonempty (stdSimplex ℝ (Fin (1 + 1))) := inferInstance
    show ζ σ - η x σ = 0
    rw [show ζ σ = η h2.choose σ from dif_pos h2, hd (h2.choose_spec t₀) (hσ t₀), sub_self]
  refine ⟨⋃ x, B x, ζ, isOpen_iUnion hB, fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxB _⟩, fun σ hσ => ?_,
    fun σ hσ => ?_⟩
  · by_cases h2 : ∃ x : T, ∀ t, SingularSimplex.toMap σ t ∈ B x
    · exact (dif_pos h2).trans (hη _ σ hσ)
    · exact dif_neg h2
  · obtain ⟨t₀⟩ : Nonempty (stdSimplex ℝ (Fin (1 + 1 + 1))) := inferInstance
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hσ t₀)
    have : PreconnectedSpace (stdSimplex ℝ (Fin (1 + 1 + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    have hclopen : IsClopen (SingularSimplex.toMap σ ⁻¹' B x) := by
      refine ⟨⟨?_⟩, (hB x).preimage (SingularSimplex.toMap σ).continuous⟩
      rw [show (SingularSimplex.toMap σ ⁻¹' B x)ᶜ = ⋃ y : {y // y ≠ x},
        SingularSimplex.toMap σ ⁻¹' B y from ?_]
      · exact isOpen_iUnion fun y => (hB y).preimage (SingularSimplex.toMap σ).continuous
      · ext t
        obtain ⟨y, hy⟩ := mem_iUnion.1 (hσ t)
        refine ⟨fun ht => mem_iUnion.2 ⟨⟨y, fun h => ht (h ▸ hy)⟩, hy⟩, fun ht ht' => ?_⟩
        obtain ⟨z, hz⟩ := mem_iUnion.1 ht
        exact z.2 (hd hz ht')
    have h2 : ∀ t, SingularSimplex.toMap σ t ∈ B x :=
      eq_univ_iff_forall.1 (hclopen.eq_univ ⟨t₀, hx⟩)
    have h3 := ((h x).sub ((hζ x).singularCoboundary (ZMod 2))) σ h2
    rwa [map_sub, sub_sub, add_sub_cancel] at h3

/-- **Local duals near two compact sets** that meet in finitely many points of `Z` can be glued. -/
theorem HasLocalDual.union [T2Space Y] (hZ : IsClosed Z) (hbox : HasBoxes Z) (hK : IsCompact K)
    (hK' : IsCompact K') (hfin : (K ∩ K').Finite) (hKZ : K ∩ K' ⊆ Z) (h : HasLocalDual Z K)
    (h' : HasLocalDual Z K') : HasLocalDual Z (K ∪ K') := by
  obtain ⟨V, φ, hV, hKV, hφ⟩ := h
  obtain ⟨V', φ', hV', hKV', hφ'⟩ := h'
  obtain ⟨O, η, hO, hKO, hη, hηO⟩ := hbox.exists_isVanishingOn_sub hfin hKZ (hV.inter hV')
    (inter_subset_inter hKV hKV') (hφ.mono inter_subset_left) (hφ'.mono inter_subset_right)
  obtain ⟨G, G', hG, hG', hKG, hKG', hd⟩ := SeparatedNhds.of_isCompact_isCompact hK (hK'.diff hO)
    (disjoint_left.2 fun x hx hx' => hx'.2 (hKO ⟨hx, hx'.1⟩))
  have hsub : V ∩ G ∩ (V' ∩ (G' ∪ O)) ⊆ O := by
    rintro x ⟨⟨-, hx⟩, -, hx' | hx'⟩
    · exact (disjoint_left.1 hd hx hx').elim
    · exact hx'
  obtain ⟨χ, hχ⟩ := (hφ.mono (U := V ∩ G) inter_subset_left).union hZ (hV.inter hG)
    (hV'.inter (hG'.union hO)) (hφ'.mono inter_subset_left) hη (hηO.mono hsub)
  refine ⟨_, χ, (hV.inter hG).union (hV'.inter (hG'.union hO)), union_subset_union
    (subset_inter hKV hKG) (subset_inter hKV' fun x hx => ?_), hχ⟩
  by_cases hxO : x ∈ O
  · exact .inr hxO
  · exact .inl (hKG' ⟨hx, hxO⟩)

/-- A local dual near all of `Z` comes from one on the whole space. -/
theorem HasLocalDual.exists_isLocalDual_univ (hZ : IsClosed Z) (h : HasLocalDual Z Z) :
    ∃ χ, IsLocalDual Z univ χ := by
  obtain ⟨V, φ, hV, hKV, hφ⟩ := h
  have h0 : IsLocalDual Z Zᶜ 0 := ⟨by rw [map_zero]; exact isVanishingOn_zero _ _,
    isVanishingOn_zero _ _, fun P hP hPZ => (hPZ (mem_range_self 0) ((hP.2 0).2 rfl)).elim⟩
  obtain ⟨χ, hχ⟩ := hφ.union hZ hV hZ.isOpen_compl h0 (isVanishingOn_zero 1 _) (by
    rw [map_zero, sub_zero, sub_zero, inter_comm]
    exact hφ.2.1)
  rw [← univ_subset_iff.1 (fun x _ => (em (x ∈ Z)).imp (@hKV x) id : univ ⊆ V ∪ Zᶜ)]
  exact ⟨χ, hχ⟩

/-- There is a local dual near an embedded closed curve in `Z`. -/
theorem HasBoxes.hasLocalDual_range [T2Space Y] (hbox : HasBoxes Z) (hZ : IsClosed Z) {γ : ℝ → Y}
    {c : ℝ} (hc : 0 < c) (hγ : Continuous γ) (hper : Function.Periodic γ c)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * c) (hγZ : range γ ⊆ Z) :
    HasLocalDual Z (range γ) := by
  have h1 : ∀ s : Icc (0 : ℝ) c, ∃ V φ, IsOpen V ∧ γ s ∈ V ∧ IsLocalDual Z V φ := fun s => by
    obtain ⟨P, hP, hs, -⟩ := hbox _ (hγZ (mem_range_self (s : ℝ))) _ Filter.univ_mem
    obtain ⟨φ, hφ⟩ := hP.exists_isLocalDual
    exact ⟨_, φ, hP.1.isOpen_range, hs, hφ⟩
  choose V φ hV hγV hφ using h1
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hc.le
    (c := fun s => (fun x : Icc (0 : ℝ) c => γ x) ⁻¹' V s)
    (fun s => (hV s).preimage (hγ.comp continuous_subtype_val))
    fun s _ => mem_iUnion.2 ⟨s, hγV s⟩
  have hstep : ∀ n, HasLocalDual Z (γ '' Icc (t n) (t (n + 1))) := fun n => by
    obtain ⟨s, hs⟩ := ht n
    refine ⟨V s, φ s, hV s, ?_, hφ s⟩
    rintro _ ⟨x, hx, rfl⟩
    exact @hs ⟨x, (t n).2.1.trans hx.1, hx.2.trans (t (n + 1)).2.2⟩ hx
  have h2 : ∀ n, HasLocalDual Z (γ '' Icc 0 (t n)) := fun n => by
    induction n with
    | zero =>
      refine (hstep 0).mono (image_mono (Icc_subset_Icc ht0.le (hmono zero_le_one)))
    | succ n ih =>
      have hle : (t n : ℝ) ≤ t (n + 1) := hmono n.le_succ
      have hsub : γ '' Icc 0 (t n) ∩ γ '' Icc (t n) (t (n + 1)) ⊆ {γ 0, γ (t n)} := by
        rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
        obtain ⟨k, hk⟩ := hinj y x hxy
        have hyc : y ≤ c := hy.2.trans (t (n + 1)).2.2
        have hk0 : (0 : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith [hx.2, hy.1]) hc
        have hk1 : (k : ℝ) ≤ 1 := le_of_mul_le_mul_right (by linarith [hx.1]) hc
        obtain rfl | rfl : k = 0 ∨ k = 1 := by
          norm_cast at hk0 hk1
          omega
        · rw [Int.cast_zero, zero_mul] at hk
          exact .inr (congrArg γ (le_antisymm hx.2 (by linarith [hy.1])))
        · rw [Int.cast_one, one_mul] at hk
          exact .inl (congrArg γ (le_antisymm (by linarith) hx.1))
      rw [← Icc_union_Icc_eq_Icc (t n).2.1 hle, image_union]
      exact ih.union hZ hbox (isCompact_Icc.image hγ) (isCompact_Icc.image hγ)
        ((toFinite _).subset hsub) (fun x hx => hγZ (image_subset_range _ _ hx.1)) (hstep n)
  have h3 := h2 m
  rwa [hm m le_rfl, ← zero_add c, hper.image_Icc hc] at h3

end RefinedNotions

end
