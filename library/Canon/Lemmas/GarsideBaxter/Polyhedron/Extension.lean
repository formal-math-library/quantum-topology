import Canon.Lemmas.GarsideBaxter.Polyhedron.Basic
import Canon.Lemmas.Topology.CompactlyNull

/-!
# Extension over cells with values in null families

A *null family* of subsets of a space is closed under finite unions, and a map of a compact
Hausdorff space into a member contracts in a larger member. Examples are the subsets of a compactly
null set and the sets inside polyhedra of finite subcomplexes of a finitely null complex. A map of
the base of a cone, times a compact space, into a null family extends over the cone. Induction over
finitely many pieces indexed by finite sets then extends maps that respect carriers.

* `GarsideBaxter.Polyhedron.IsNullFamily`: null families.
* `GarsideBaxter.Polyhedron.IsNullFamily.exists_extension_cone`: extension over a cone.
* `GarsideBaxter.Polyhedron.exists_of_pieces`: extension piece by piece.
* `GarsideBaxter.Polyhedron.exists_mapsTo_carrier`: maps of a polyhedron with given carriers.
* `GarsideBaxter.Polyhedron.exists_homotopy_carrier`: homotopies with given carriers.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A family of subsets, closed under finite unions, in which maps of compact Hausdorff spaces
contract. -/
structure IsNullFamily (𝒰 : Set (Set X)) : Prop where
  union_mem : ∀ T ∈ 𝒰, ∀ T' ∈ 𝒰, T ∪ T' ∈ 𝒰
  exists_nonempty : ∃ T ∈ 𝒰, T.Nonempty
  contract : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (T : Set X),
    T ∈ 𝒰 → ∀ f : C(Z, T), ∃ T', ∃ h : T ⊆ T', T' ∈ 𝒰 ∧
      ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(T, T')).comp f).Nullhomotopic

/-- The subsets of a compactly null set are a null family. -/
theorem isNullFamily_compactlyNull {U : Set X} (hU : IsCompactlyNull U) :
    IsNullFamily {T | T ⊆ U} where
  union_mem _ hT _ hT' := union_subset hT hT'
  exists_nonempty := ⟨U, Set.Subset.refl U, hU.1⟩
  contract Z _ _ _ _ hT f :=
    ⟨U, hT, Set.Subset.refl U, hU.2 Z
      ((⟨Set.inclusion hT, continuous_inclusion hT⟩ : C(_, U)).comp f)⟩

/-- The sets inside finite subcomplexes of a finitely null complex are a null family. -/
theorem isNullFamily_finitelyNull {V : Type*} {K : PreAbstractSimplicialComplex V}
    (hK : IsFinitelyNull K) :
    IsNullFamily {T : Set (V → ℝ) | ∃ L : PreAbstractSimplicialComplex V,
      L.faces.Finite ∧ L ≤ K ∧ T ⊆ carrier L} where
  union_mem := by
    rintro T ⟨L, hL, hLK, hT⟩ T' ⟨L', hL', hLK', hT'⟩
    exact ⟨L ⊔ L', hL.union hL', sup_le hLK hLK',
      union_subset (hT.trans (carrier_mono le_sup_left)) (hT'.trans (carrier_mono le_sup_right))⟩
  exists_nonempty := by
    classical
    obtain ⟨σ, hσ⟩ := hK.1
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    exact ⟨_, ⟨generated {σ}, finite_generated (finite_singleton σ),
      generated_le (singleton_subset_iff.2 hσ), subset_rfl⟩, Pi.single v 1,
      mem_carrier.2 ⟨σ, mem_generated rfl (K.isRelLowerSet_faces hσ).1, single_mem_simplex hv⟩⟩
  contract Z _ _ _ T := by
    rintro ⟨L, hL, hLK, hT⟩ f
    obtain ⟨L', h, hL', hLK', hnull⟩ :=
      hK.2 Z L hL hLK ((⟨Set.inclusion hT, continuous_inclusion hT⟩ : C(T, carrier L)).comp f)
    exact ⟨carrier L', hT.trans (carrier_mono h), ⟨L', hL', hLK', subset_rfl⟩, hnull⟩

/-- **Extension over a cone.** Let the rays from `c` to the points of `A` fill `C`, with `τ` the
parameter on them. A map of `A × Z` into a null family extends to `C × Z`. -/
theorem IsNullFamily.exists_extension_cone {𝒰 : Set (Set X)} (h𝒰 : IsNullFamily 𝒰)
    {E : Type} [TopologicalSpace E] [T2Space E] [AddCommGroup E] [Module ℝ E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {A C : Set E} {c : E} (τ : E → ℝ) (hA : IsCompact A)
    (hray : ∀ a ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • a + t • c ∈ C ∧ τ ((1 - t) • a + t • c) = t)
    (hfill : A.Nonempty → ∀ x ∈ C, ∃ a ∈ A, ∃ t ∈ Icc (0 : ℝ) 1, x = (1 - t) • a + t • c)
    {Z : Set K} (hZ : IsClosed Z) {f : E × K → X} (hf : ContinuousOn f (A ×ˢ Z)) {T : Set X}
    (hT : T ∈ 𝒰) (hfT : MapsTo f (A ×ˢ Z) T) :
    ∃ g : E × K → X, ContinuousOn g (C ×ˢ Z) ∧ EqOn g f (A ×ˢ Z) ∧
      ∃ T' ∈ 𝒰, MapsTo g (C ×ˢ Z) T' := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨T', hT', x, hx⟩ := h𝒰.exists_nonempty
    exact ⟨fun _ => x, continuousOn_const, by simp [EqOn], T', hT', fun _ _ => hx⟩
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  let F : C(A × Z, T) := ⟨fun p => ⟨f (p.1, p.2), hfT ⟨p.1.2, p.2.2⟩⟩, Continuous.subtype_mk
    (hf.comp_continuous (f := fun p : A × Z => ((p.1 : E), (p.2 : K))) (by fun_prop)
      fun p => ⟨p.1.2, p.2.2⟩) _⟩
  obtain ⟨T', hTT', hT', x₀, ⟨H⟩⟩ := h𝒰.contract (A × Z) T hT F
  let q : C(unitInterval × A × Z, ↥(C ×ˢ Z)) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) • (p.2.1 : E) + (p.1 : ℝ) • c, (p.2.2 : K)),
      (hray _ p.2.1.2 _ p.1.2).1, p.2.2.2⟩, by fun_prop⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨⟨x, z⟩, hx, hz⟩
    obtain ⟨a, ha, t, ht, rfl⟩ := hfill hne x hx
    exact ⟨(⟨t, ht⟩, ⟨a, ha⟩, ⟨z, hz⟩), rfl⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let G : C(unitInterval × A × Z, T') := H.toContinuousMap
  have hfac : Function.FactorsThrough G q := by
    rintro ⟨t, a, z⟩ ⟨t', a', z'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    obtain rfl : z = z' := Subtype.ext h2
    obtain rfl : t = t' := Subtype.ext <| by
      have := congrArg τ h1
      simpa only [q, ContinuousMap.coe_mk, (hray _ a.2 _ t.2).2, (hray _ a'.2 _ t'.2).2] using this
    by_cases ht : t = 1
    · subst ht
      change H (1, (a, z)) = H (1, (a', z))
      rw [H.apply_one, H.apply_one]
      rfl
    · have h0 : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 fun h => ht (Subtype.ext h.symm)
      obtain rfl : a = a' := Subtype.ext (smul_right_injective E h0 (add_right_cancel h1))
      rfl
  let g' := hq.lift G hfac
  refine ⟨fun p => if h : p ∈ C ×ˢ Z then (g' ⟨p, h⟩ : X) else (x₀ : X), ?_, fun p hp => ?_,
    T', hT', fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g'.continuous).congr fun p => by
      simp only [Set.domRestrict_apply, dif_pos p.2, Function.comp_apply]
  · have hpC : p ∈ C ×ˢ Z := ⟨by simpa using (hray _ hp.1 0 (by simp)).1, hp.2⟩
    have hp0 : q (0, ⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) = (⟨p, hpC⟩ : ↥(C ×ˢ Z)) := by ext <;> simp [q]
    simp only [dif_pos hpC]
    rw [← hp0, show g' (q _) = G _ from DFunLike.congr_fun (hq.lift_comp G hfac) _]
    exact congrArg Subtype.val (H.apply_zero (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))
  · simp only [dif_pos hp]
    exact (g' _).2

/-- **Extension piece by piece.** Closed pieces indexed by finite sets are such that two of them
meet in the starting set and in pieces of smaller index, and a map of the boundary of a piece into
the family of its index extends over it. Then a map of the starting set extends to all pieces, each
into its family. -/
theorem exists_of_pieces {ι W : Type*} [TopologicalSpace W] (S : Finset (Finset ι))
    (P : Finset ι → Set W) (hP : ∀ σ ∈ S, IsClosed (P σ)) {W₀ : Set W} (hW₀ : IsClosed W₀)
    (hmeet : ∀ σ ∈ S, ∀ ρ ∈ S, ¬σ ⊆ ρ →
      P σ ∩ P ρ ⊆ W₀ ∪ ⋃ π ∈ S, ⋃ (_ : π ⊂ σ), P π)
    (𝒰 : Finset ι → Set (Set X)) (hunion : ∀ σ ∈ S, ∀ T ∈ 𝒰 σ, ∀ T' ∈ 𝒰 σ, T ∪ T' ∈ 𝒰 σ)
    (hmono : ∀ σ ∈ S, ∀ π ∈ S, π ⊂ σ → 𝒰 π ⊆ 𝒰 σ)
    (f : W → X) (hf : ContinuousOn f W₀) (hf₀ : ∀ σ ∈ S, ∃ T ∈ 𝒰 σ, MapsTo f (P σ ∩ W₀) T)
    (hext : ∀ σ ∈ S, ∀ g : W → X,
      ContinuousOn g (P σ ∩ (W₀ ∪ ⋃ π ∈ S, ⋃ (_ : π ⊂ σ), P π)) →
      (∃ T ∈ 𝒰 σ, MapsTo g (P σ ∩ (W₀ ∪ ⋃ π ∈ S, ⋃ (_ : π ⊂ σ), P π)) T) →
      ∃ g' : W → X, ContinuousOn g' (P σ) ∧
        EqOn g' g (P σ ∩ (W₀ ∪ ⋃ π ∈ S, ⋃ (_ : π ⊂ σ), P π)) ∧
        ∃ T ∈ 𝒰 σ, MapsTo g' (P σ) T) :
    ∃ H : W → X, EqOn H f W₀ ∧ ContinuousOn H (W₀ ∪ ⋃ σ ∈ S, P σ) ∧
      ∀ σ ∈ S, ∃ T ∈ 𝒰 σ, MapsTo H (P σ) T := by
  classical
  let B : Finset ι → Set W := fun σ => P σ ∩ (W₀ ∪ ⋃ π ∈ S, ⋃ (_ : π ⊂ σ), P π)
  suffices h : ∀ n, ∃ H : W → X, EqOn H f W₀ ∧ ∀ σ ∈ S, σ.card < n →
      ContinuousOn H (P σ) ∧ ∃ T ∈ 𝒰 σ, MapsTo H (P σ) T by
    obtain ⟨H, hH, hσ⟩ := h (S.sup Finset.card + 1)
    have hall : ∀ σ ∈ S, σ.card < S.sup Finset.card + 1 := fun σ hσ =>
      Nat.lt_succ_of_le (Finset.le_sup (f := Finset.card) hσ)
    refine ⟨H, hH, ?_, fun σ h => (hσ σ h (hall σ h)).2⟩
    refine (hf.congr hH).union_of_isClosed ?_ hW₀
      (isClosed_biUnion_finset fun σ h => hP σ h)
    rw [show (⋃ σ ∈ S, P σ) = ⋃ σ : S, P σ by ext w; simp]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun σ => hP σ σ.2)
      fun σ => (hσ σ σ.2 (hall σ σ.2)).1
  intro n
  induction n with
  | zero => exact ⟨f, fun _ _ => rfl, fun σ _ h => absurd h (by simp)⟩
  | succ n ih =>
    obtain ⟨H, hH, hHS⟩ := ih
    have hB : ∀ σ : {σ // σ ∈ S ∧ σ.card = n}, ∃ g' : W → X, ContinuousOn g' (P σ) ∧
        EqOn g' H (B σ) ∧ ∃ T ∈ 𝒰 σ, MapsTo g' (P σ) T := by
      rintro ⟨σ, hσ, hn⟩
      refine hext σ hσ H ?_ ?_
      · have hsub : ∀ π : {π // π ∈ S ∧ π ⊂ σ}, ContinuousOn H (P π) := fun π =>
          (hHS π π.2.1 (hn ▸ Finset.card_lt_card π.2.2)).1
        have : Finite {π // π ∈ S ∧ π ⊂ σ} :=
          Finite.of_injective (fun π => (⟨π.1, π.2.1⟩ : S)) fun π π' h =>
            Subtype.ext (congrArg (fun x : S => x.1) h)
        have hu : ContinuousOn H (W₀ ∪ ⋃ π : {π // π ∈ S ∧ π ⊂ σ}, P π) :=
          (hf.congr hH).union_of_isClosed
            ((locallyFinite_of_finite _).continuousOn_iUnion (fun π => hP π π.2.1) hsub)
            hW₀ (isClosed_iUnion_of_finite fun π => hP π π.2.1)
        refine hu.mono (inter_subset_right.trans (union_subset_union_right _ ?_))
        exact iUnion₂_subset fun π hπ => iUnion_subset fun h =>
          subset_iUnion (fun π : {π // π ∈ S ∧ π ⊂ σ} => P π) ⟨π, hπ, h⟩
      · obtain ⟨T₀, hT₀, hfT₀⟩ := hf₀ σ hσ
        suffices h : ∀ Q : Finset (Finset ι), (∀ π ∈ Q, π ∈ S ∧ π ⊂ σ) →
            ∃ T ∈ 𝒰 σ, MapsTo H (P σ ∩ (W₀ ∪ ⋃ π ∈ Q, P π)) T by
          obtain ⟨T, hT, hHT⟩ := h (S.filter (· ⊂ σ)) fun π hπ => Finset.mem_filter.1 hπ
          exact ⟨T, hT, hHT.mono_left (inter_subset_inter_right _ (union_subset_union_right _
            (iUnion₂_subset fun π hπ => iUnion_subset fun h =>
              subset_biUnion_of_mem (u := P) (Finset.mem_filter.2 ⟨hπ, h⟩))))⟩
        intro Q
        induction Q using Finset.induction_on with
        | empty =>
          refine fun _ => ⟨T₀, hT₀, fun w hw => ?_⟩
          simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] at hw
          exact (hH hw.2).symm ▸ hfT₀ hw
        | insert π Q hπQ ihQ =>
          intro hQ
          obtain ⟨T, hT, hHT⟩ := ihQ fun π' h => hQ π' (Finset.mem_insert_of_mem h)
          obtain ⟨hπS, hπσ⟩ := hQ π (Finset.mem_insert_self _ _)
          obtain ⟨T', hT', hHT'⟩ := (hHS π hπS (hn ▸ Finset.card_lt_card hπσ)).2
          refine ⟨T ∪ T', hunion σ hσ T hT T' (hmono σ hσ π hπS hπσ hT'), fun w hw => ?_⟩
          simp only [Finset.set_biUnion_insert] at hw
          rcases hw with ⟨hw, hw' | hw' | hw'⟩
          · exact Or.inl (hHT ⟨hw, Or.inl hw'⟩)
          · exact Or.inr (hHT' hw')
          · exact Or.inl (hHT ⟨hw, Or.inr hw'⟩)
    choose g hg hgB hgT using hB
    let H' : W → X := fun w =>
      if h : ∃ σ : {σ // σ ∈ S ∧ σ.card = n}, w ∈ P σ ∧ w ∉ B σ then g h.choose w else H w
    have hnew : ∀ σ : {σ // σ ∈ S ∧ σ.card = n}, EqOn H' (g σ) (P σ) := by
      intro σ w hw
      by_cases h : ∃ σ' : {σ // σ ∈ S ∧ σ.card = n}, w ∈ P σ' ∧ w ∉ B σ'
      · simp only [H', dif_pos h]
        suffices hc : h.choose = σ by rw [hc]
        by_contra hne
        obtain ⟨h1, h2⟩ := h.choose_spec
        refine h2 ⟨h1, hmeet _ h.choose.2.1 _ σ.2.1 (fun hs => hne (Subtype.ext ?_)) ⟨h1, hw⟩⟩
        exact Finset.eq_of_subset_of_card_le hs (by rw [σ.2.2, h.choose.2.2])
      · simp only [H', dif_neg h]
        exact (hgB σ (by_contra fun hb => h ⟨σ, hw, hb⟩)).symm
    have hold : ∀ w, (∀ σ : {σ // σ ∈ S ∧ σ.card = n}, w ∈ P σ → w ∈ B σ) → H' w = H w :=
      fun w h => dif_neg fun ⟨σ, h1, h2⟩ => h2 (h σ h1)
    refine ⟨H', fun w hw => (hold w fun σ h => ⟨h, Or.inl hw⟩).trans (hH hw),
      fun σ hσ hcard => ?_⟩
    rcases (Nat.lt_succ_iff.1 hcard).lt_or_eq with hlt | heq
    · have : EqOn H' H (P σ) := fun w hw => hold w fun ρ hρ => ⟨hρ,
        hmeet _ ρ.2.1 σ hσ (fun hs => absurd (Finset.card_le_card hs) (by rw [ρ.2.2]; omega))
          ⟨hρ, hw⟩⟩
      obtain ⟨hc, T, hT, hHT⟩ := hHS σ hσ hlt
      exact ⟨hc.congr this, T, hT, hHT.congr this.symm⟩
    · have := hnew ⟨σ, hσ, heq⟩
      obtain ⟨T, hT, hgT'⟩ := hgT ⟨σ, hσ, heq⟩
      exact ⟨(hg ⟨σ, hσ, heq⟩).congr this, T, hT, hgT'.congr this.symm⟩

section Simplex

variable {ι : Type}

/-- The least weight on a face, times its size. -/
noncomputable def depth (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ) : ℝ :=
  s.card * s.inf' hs z

/-- The middle of a face. -/
noncomputable def centre (s : Finset ι) : ι → ℝ :=
  (s : Set ι).indicator fun _ => (s.card : ℝ)⁻¹

/-- The boundary of a simplex. -/
def simplexBoundary (s : Finset ι) : Set (ι → ℝ) := {z ∈ simplex s | ∃ v ∈ s, z v = 0}

/-- The middle of a face lies in its simplex. -/
theorem centre_mem {s : Finset ι} (hs : s.Nonempty) : centre s ∈ simplex s := by
  refine ⟨fun v => indicator_nonneg (fun _ _ => by positivity) _, fun v hv => ?_, ?_⟩
  · exact indicator_of_notMem hv _
  · rw [Finset.sum_congr rfl fun v (hv : v ∈ s) =>
        show centre s v = (s.card : ℝ)⁻¹ from indicator_of_mem (Finset.mem_coe.2 hv) _,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.card_ne_zero)]

/-- A value is the depth of a point once it bounds all weights below and is attained. -/
theorem depth_eq {s : Finset ι} (hs : s.Nonempty) {z : ι → ℝ} {t : ℝ}
    (hle : ∀ v ∈ s, t ≤ s.card * z v) (hex : ∃ v ∈ s, s.card * z v = t) : depth s hs z = t := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  obtain ⟨v, hv, rfl⟩ := hex
  refine le_antisymm (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) hn.le) ?_
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hs z
  rw [depth, he]
  exact hle w hw

/-- Every point of a simplex is on a ray from the middle at the time of its depth. -/
theorem depth_spec {s : Finset ι} (hs : s.Nonempty) {z : ι → ℝ} (hz : z ∈ simplex s) :
    depth s hs z ∈ Icc (0 : ℝ) 1 ∧ (depth s hs z = 1 → z = centre s) ∧
      (depth s hs z = 0 → ∃ v ∈ s, z v = 0) ∧ ∀ v ∈ s, depth s hs z ≤ s.card * z v := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hle : ∀ v ∈ s, depth s hs z ≤ s.card * z v := fun v hv =>
    mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) hn.le
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hs z
  have hsum : ∑ v ∈ s, (s.card * z v - depth s hs z) = s.card * (1 - depth s hs z) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz.2.2, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_, hle⟩
  · rw [depth, he]
    exact mul_nonneg hn.le (hz.1 w)
  · have := (Finset.sum_nonneg fun v hv => sub_nonneg.2 (hle v hv)).trans_eq hsum
    nlinarith
  · refine funext fun v => ?_
    by_cases hv : v ∈ s
    · rw [h, sub_self, mul_zero] at hsum
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v hv => sub_nonneg.2 (h ▸ hle v hv))).1 hsum v hv
      rw [centre, indicator_of_mem (Finset.mem_coe.2 hv)]
      field_simp
      linarith
    · rw [hz.2.1 v hv, centre, indicator_of_notMem (by simpa using hv)]
  · refine ⟨w, hw, ?_⟩
    rw [depth, he] at h
    exact (mul_eq_zero.1 h).resolve_left hn.ne'

/-- The depth of a point on a ray from the middle to the boundary. -/
theorem depth_ray {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ} (ha : a ∈ simplexBoundary s)
    {t : ℝ} (ht : t ≤ 1) : depth s hs ((1 - t) • a + t • centre s) = t := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hval : ∀ v ∈ s, (s.card : ℝ) * ((1 - t) • a + t • centre s) v =
      (1 - t) * (s.card * a v) + t := fun v hv => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre,
      indicator_of_mem (Finset.mem_coe.2 hv)]
    field_simp
  obtain ⟨v, hv, hv0⟩ := ha.2
  refine depth_eq hs (fun w hw => ?_) ⟨v, hv, by rw [hval v hv, hv0]; ring⟩
  rw [hval w hw]
  have := mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (Nat.cast_nonneg s.card) (ha.1.1 w))
  linarith

/-- A point not in the middle is on a ray from the middle to the boundary. -/
theorem exists_ray {s : Finset ι} (hs : s.Nonempty) (hne : (simplexBoundary s).Nonempty)
    {z : ι → ℝ} (hz : z ∈ simplex s) :
    ∃ a ∈ simplexBoundary s, z = (1 - depth s hs z) • a + depth s hs z • centre s := by
  obtain ⟨⟨h0, h1⟩, htop, -, hle⟩ := depth_spec hs hz
  rcases h1.lt_or_eq with hlt | heq
  · have hpos : (0 : ℝ) < 1 - depth s hs z := sub_pos.2 hlt
    set d := depth s hs z with hd
    have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    refine ⟨(1 - d)⁻¹ • (z - d • centre s), ⟨⟨fun v => ?_, fun v hv => ?_, ?_⟩, ?_⟩, ?_⟩
    · refine mul_nonneg (inv_nonneg.2 hpos.le) (sub_nonneg.2 ?_)
      by_cases hv : v ∈ s
      · simp only [Pi.smul_apply, smul_eq_mul, centre, indicator_of_mem (Finset.mem_coe.2 hv)]
        rw [← div_eq_mul_inv, div_le_iff₀ hn]
        linarith [hle v hv]
      · simp [hz.2.1 v hv, (centre_mem hs).2.1 v hv]
    · simp [hz.2.1 v hv, (centre_mem hs).2.1 v hv]
    · simp [← Finset.mul_sum, Finset.sum_sub_distrib, hz.2.2, (centre_mem hs).2.2, hpos.ne']
    · obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hs z
      refine ⟨w, hw, ?_⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, centre,
        indicator_of_mem (Finset.mem_coe.2 hw), hd, depth, he]
      field_simp
      ring
    · rw [smul_inv_smul₀ hpos.ne', sub_add_cancel]
  · obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, by rw [heq, htop heq]; simp⟩

/-- The boundary is made of the smaller simplices. -/
theorem mem_simplexBoundary_iff [DecidableEq ι] {s : Finset ι} {z : ι → ℝ} :
    z ∈ simplexBoundary s ↔ ∃ v ∈ s, z ∈ simplex (s.erase v) := by
  constructor
  · rintro ⟨hz, v, hv, hv0⟩
    refine ⟨v, hv, hz.1, fun w hw => ?_, by rw [Finset.sum_erase s hv0, hz.2.2]⟩
    by_cases h : w = v
    · rw [h, hv0]
    · exact hz.2.1 w fun h' => hw (Finset.mem_erase.2 ⟨h, h'⟩)
  · rintro ⟨v, hv, hz⟩
    exact ⟨simplex_mono (Finset.erase_subset v s) hz, v, hv, hz.2.1 v (by simp)⟩

/-- The boundary of a simplex is compact. -/
theorem isCompact_simplexBoundary (s : Finset ι) : IsCompact (simplexBoundary s) := by
  classical
  rw [show simplexBoundary s = ⋃ v ∈ s, simplex (s.erase v) by
    ext z; simp [mem_simplexBoundary_iff]]
  exact s.finite_toSet.isCompact_biUnion fun v _ => isCompact_simplex _

/-- A point common to two simplices lies on that of the common face, which is not empty. -/
theorem mem_simplex_inter [DecidableEq ι] {s r : Finset ι} {z : ι → ℝ} (hs : z ∈ simplex s)
    (hr : z ∈ simplex r) : z ∈ simplex (s ∩ r) ∧ (s ∩ r).Nonempty := by
  have h0 : ∀ v ∉ s ∩ r, z v = 0 := fun v hv => by
    by_cases h : v ∈ s
    · exact hr.2.1 v fun h' => hv (Finset.mem_inter.2 ⟨h, h'⟩)
    · exact hs.2.1 v h
  have hsum : ∑ v ∈ s ∩ r, z v = 1 :=
    (Finset.sum_subset Finset.inter_subset_left fun v _ hv => h0 v hv).trans hs.2.2
  exact ⟨⟨hs.1, h0, hsum⟩, Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)⟩

/-- **Maps with given carriers**: monotone null families on the faces of a finite complex admit a
continuous map that takes each simplex into its family. -/
theorem exists_mapsTo_carrier {L : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite)
    (𝒰 : Finset ι → Set (Set X)) (h𝒰 : ∀ s ∈ L.faces, IsNullFamily (𝒰 s))
    (hmono : ∀ s ∈ L.faces, ∀ π ∈ L.faces, π ⊂ s → 𝒰 π ⊆ 𝒰 s) (x₀ : X) :
    ∃ h : (ι → ℝ) → X, ContinuousOn h (carrier L) ∧
      ∀ s ∈ L.faces, ∃ T ∈ 𝒰 s, MapsTo h (simplex s) T := by
  classical
  have hmem : ∀ s, s ∈ hL.toFinset ↔ s ∈ L.faces := fun s => hL.mem_toFinset
  obtain ⟨H, -, hH, hHT⟩ := exists_of_pieces (X := X) hL.toFinset simplex
    (fun s _ => (isCompact_simplex s).isClosed) isClosed_empty
    (fun s hs r _ hsr z ⟨hz, hz'⟩ => by
      obtain ⟨h1, h2⟩ := mem_simplex_inter hz hz'
      refine Or.inr (mem_iUnion₂.2 ⟨s ∩ r, ?_, mem_iUnion.2
        ⟨(Finset.inter_subset_left).ssubset_of_ne fun h => hsr (Finset.inter_eq_left.1 h), h1⟩⟩)
      exact (hmem _).2 ((L.isRelLowerSet_faces ((hmem s).1 hs)).2 Finset.inter_subset_left h2))
    𝒰 (fun s hs => (h𝒰 s ((hmem s).1 hs)).union_mem)
    (fun s hs π hπ => hmono s ((hmem s).1 hs) π ((hmem π).1 hπ))
    (fun _ => x₀) (continuousOn_empty _)
    (fun s hs => by
      obtain ⟨T, hT, -⟩ := (h𝒰 s ((hmem s).1 hs)).exists_nonempty
      exact ⟨T, hT, fun z hz => hz.2.elim⟩)
    (fun s hs g hg hgT => by
      obtain ⟨T, hT, hgT⟩ := hgT
      have hs' := (hmem s).1 hs
      have hne := (L.isRelLowerSet_faces hs').1
      have hB : simplex s ∩ (∅ ∪ ⋃ π ∈ hL.toFinset, ⋃ (_ : π ⊂ s), simplex π) =
          simplexBoundary s := by
        ext z
        simp only [empty_union, mem_inter_iff, mem_iUnion, exists_prop]
        refine ⟨fun ⟨hz, π, _, hlt, hπ⟩ => ?_, fun hz => ⟨hz.1, ?_⟩⟩
        · obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset hlt
          exact ⟨hz, v, hv, hπ.2.1 v hv'⟩
        · obtain ⟨v, hv, hz'⟩ := mem_simplexBoundary_iff.1 hz
          exact ⟨s.erase v, (hmem _).2 ((L.isRelLowerSet_faces hs').2 (Finset.erase_subset v s)
            (Finset.nonempty_of_sum_ne_zero (hz'.2.2.trans_ne one_ne_zero))),
            Finset.erase_ssubset hv, hz'⟩
      rw [hB] at hg hgT ⊢
      obtain ⟨g', hg', hgg', T', hT', hgT'⟩ :=
        (h𝒰 s hs').exists_extension_cone (K := Unit) (depth s hne)
          (C := simplex s) (c := centre s) (isCompact_simplexBoundary s)
          (fun a ha t ht => ⟨convex_simplex s ha.1 (centre_mem hne) (sub_nonneg.2 ht.2) ht.1
            (sub_add_cancel _ _), depth_ray hne ha ht.2⟩)
          (fun hne' z hz => by
            obtain ⟨a, ha, he⟩ := exists_ray hne hne' hz
            exact ⟨a, ha, _, (depth_spec hne hz).1, he⟩)
          isClosed_univ (f := g ∘ Prod.fst)
          (hg.comp continuous_fst.continuousOn fun p hp => hp.1) hT (fun p hp => hgT hp.1)
      exact ⟨fun z => g' (z, ()),
        hg'.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, trivial⟩,
        fun z hz => hgg' (x := (z, ())) ⟨hz, trivial⟩, T', hT',
        fun z hz => hgT' (x := (z, ())) ⟨hz, trivial⟩⟩)
  refine ⟨H, hH.mono (fun z hz => Or.inr ?_), fun s hs => hHT s ((hmem s).2 hs)⟩
  simpa [carrier] using hz

/-- The parameter on the rays from the middle of a prism. -/
noncomputable def prismDepth (s : Finset ι) (hs : s.Nonempty) (q : (ι → ℝ) × ℝ) : ℝ :=
  min (depth s hs q.1) (min (2 * q.2) (2 * (1 - q.2)))

/-- The rays from the middle of a prism to its boundary stay inside, with the depth as
parameter. -/
theorem prism_ray {s : Finset ι} (hs : s.Nonempty) {p : (ι → ℝ) × ℝ}
    (hp : p ∈ simplexBoundary s ×ˢ Icc 0 1 ∪ simplex s ×ˢ {0, 1}) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • p + t • (centre s, (1 / 2 : ℝ)) ∈ simplex s ×ˢ Icc (0 : ℝ) 1 ∧
      prismDepth s hs ((1 - t) • p + t • (centre s, (1 / 2 : ℝ))) = t := by
  have hp1 : p.1 ∈ simplex s ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.1, h2⟩
    · exact ⟨h1, by rcases h2 with h2 | h2 <;> rw [show p.2 = _ from h2] <;> simp⟩
  have hz := convex_simplex s hp1.1 (centre_mem hs) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  refine ⟨⟨hz, convex_Icc (0 : ℝ) 1 hp1.2 (by norm_num) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel _ _)⟩, ?_⟩
  simp only [prismDepth, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hlo : t ≤ 2 * ((1 - t) * p.2 + t * (1 / 2)) := by nlinarith [hp1.2.1, ht.2]
  have hhi : t ≤ 2 * (1 - ((1 - t) * p.2 + t * (1 / 2))) := by nlinarith [hp1.2.2, ht.2]
  rcases hp with ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [depth_ray hs h1 ht.2]
    exact min_eq_left (le_min hlo hhi)
  · have hdt : t ≤ depth s hs ((1 - t) • p.1 + t • centre s) := by
      obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hs ((1 - t) • p.1 + t • centre s)
      rw [depth, he]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre,
        indicator_of_mem (Finset.mem_coe.2 hw)]
      rw [mul_add, mul_left_comm _ t, mul_inv_cancel₀ (by exact_mod_cast hs.card_ne_zero),
        mul_one]
      have := mul_nonneg (Nat.cast_nonneg s.card) (mul_nonneg (sub_nonneg.2 ht.2) (hp1.1.1 w))
      linarith
    rcases h2 with h2 | h2 <;> rw [show p.2 = _ from h2] at hlo hhi ⊢
    · rw [min_eq_left (by nlinarith [ht.2] : 2 * ((1 - t) * 0 + t * (1 / 2)) ≤ _)]
      exact (min_eq_right (by linarith)).trans (by ring)
    · rw [min_eq_right
        (by nlinarith [ht.2] : 2 * (1 - ((1 - t) * 1 + t * (1 / 2))) ≤ _)]
      exact (min_eq_right (by linarith)).trans (by ring)

/-- Every point of a prism is on a ray from the middle to the boundary. -/
theorem exists_prism_ray {s : Finset ι} (hs : s.Nonempty) {q : (ι → ℝ) × ℝ}
    (hq : q ∈ simplex s ×ˢ Icc (0 : ℝ) 1) :
    ∃ p ∈ simplexBoundary s ×ˢ Icc 0 1 ∪ simplex s ×ˢ {0, 1}, ∃ t ∈ Icc (0 : ℝ) 1,
      q = (1 - t) • p + t • (centre s, (1 / 2 : ℝ)) := by
  obtain ⟨⟨hd0, hd1⟩, htop, -, hle⟩ := depth_spec hs hq.1
  set τ := prismDepth s hs q with hτdef
  obtain ⟨hd, hlo, hhi⟩ : τ ≤ depth s hs q.1 ∧ τ ≤ 2 * q.2 ∧ τ ≤ 2 * (1 - q.2) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hτ0 : 0 ≤ τ := le_min hd0 (le_min (by linarith [hq.2.1]) (by linarith [hq.2.2]))
  rcases (hd.trans hd1).lt_or_eq with hlt | heq
  · have hpos : (0 : ℝ) < 1 - τ := sub_pos.2 hlt
    refine ⟨(1 - τ)⁻¹ • (q - τ • (centre s, (1 / 2 : ℝ))), ?_, τ, ⟨hτ0, hlt.le⟩,
      by rw [smul_inv_smul₀ hpos.ne', sub_add_cancel]⟩
    have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have hz : (1 - τ)⁻¹ • (q.1 - τ • centre s) ∈ simplex s := by
      refine ⟨fun v => mul_nonneg (inv_nonneg.2 hpos.le) (sub_nonneg.2 ?_),
        fun v hv => by simp [hq.1.2.1 v hv, (centre_mem hs).2.1 v hv],
        by simp [← Finset.mul_sum, Finset.sum_sub_distrib, hq.1.2.2, (centre_mem hs).2.2,
          hpos.ne']⟩
      by_cases hv : v ∈ s
      · simp only [Pi.smul_apply, smul_eq_mul, centre, indicator_of_mem (Finset.mem_coe.2 hv)]
        rw [← div_eq_mul_inv, div_le_iff₀ hn]
        linarith [hle v hv]
      · simp [hq.1.2.1 v hv, (centre_mem hs).2.1 v hv]
    have hs2 : (1 - τ)⁻¹ * (q.2 - τ * (1 / 2)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (inv_nonneg.2 hpos.le) (by linarith), ?_⟩
      rw [inv_mul_le_one₀ hpos]
      linarith
    rcases min_choice (depth s hs q.1) (min (2 * q.2) (2 * (1 - q.2))) with hc | hc
    · obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hs q.1
      refine Or.inl ⟨⟨hz, w, hw, ?_⟩, hs2⟩
      have hτw : τ = s.card * q.1 w := by rw [hτdef, prismDepth, hc, depth, he]
      simp only [Prod.smul_fst, Prod.fst_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, centre,
        indicator_of_mem (Finset.mem_coe.2 hw)]
      rw [hτw]
      field_simp
      ring
    · refine Or.inr ⟨hz, ?_⟩
      simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, mem_insert_iff, mem_singleton_iff]
      have hτm : τ = min (2 * q.2) (2 * (1 - q.2)) := hc
      rcases min_choice (2 * q.2) (2 * (1 - q.2)) with hm | hm <;> rw [hm] at hτm
      · left
        rw [hτm]
        ring
      · right
        rw [inv_mul_eq_one₀ hpos.ne']
        linarith
  · refine ⟨(centre s, 0), Or.inr ⟨centre_mem hs, by simp⟩, 1, by simp, ?_⟩
    ext1
    · simp [htop (le_antisymm hd1 (heq ▸ hd))]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith

/-- **Homotopies of carried maps**: two maps defined on the products of the simplices with
closed sets belonging to their faces are homotopic there when both take each product into the
null family of its face. -/
theorem exists_homotopy_pieces {L : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite)
    (𝒰 : Finset ι → Set (Set X)) (h𝒰 : ∀ s ∈ L.faces, IsNullFamily (𝒰 s))
    (hmono : ∀ s ∈ L.faces, ∀ π ∈ L.faces, π ⊂ s → 𝒰 π ⊆ 𝒰 s)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (Zs : Finset ι → Set K) (hZs : ∀ s ∈ L.faces, IsClosed (Zs s))
    (hanti : ∀ s ∈ L.faces, ∀ π ∈ L.faces, π ⊂ s → Zs s ⊆ Zs π)
    (f g₁ : (ι → ℝ) × K → X)
    (hf : ∀ s ∈ L.faces, ContinuousOn f (simplex s ×ˢ Zs s) ∧
      ∃ T ∈ 𝒰 s, MapsTo f (simplex s ×ˢ Zs s) T)
    (hg₁ : ∀ s ∈ L.faces, ContinuousOn g₁ (simplex s ×ˢ Zs s) ∧
      ∃ T ∈ 𝒰 s, MapsTo g₁ (simplex s ×ˢ Zs s) T) :
    ∃ H : ((ι → ℝ) × ℝ) × K → X,
      ContinuousOn H (⋃ s ∈ L.faces, (simplex s ×ˢ Icc 0 1) ×ˢ Zs s) ∧
      ∀ s ∈ L.faces, ∀ z ∈ simplex s, ∀ k ∈ Zs s,
        H ((z, 0), k) = f (z, k) ∧ H ((z, 1), k) = g₁ (z, k) := by
  classical
  have hmem : ∀ s, s ∈ hL.toFinset ↔ s ∈ L.faces := fun s => hL.mem_toFinset
  let C₀ : ℝ → Set (((ι → ℝ) × ℝ) × K) := fun t => ⋃ s ∈ L.faces, (simplex s ×ˢ {t}) ×ˢ Zs s
  let W₀ : Set (((ι → ℝ) × ℝ) × K) := C₀ 0 ∪ C₀ 1
  let P : Finset ι → Set (((ι → ℝ) × ℝ) × K) := fun s => (simplex s ×ˢ Icc 0 1) ×ˢ Zs s
  have hPc : ∀ s ∈ L.faces, IsClosed (P s) := fun s hs =>
    ((isCompact_simplex s).isClosed.prod isClosed_Icc).prod (hZs s hs)
  have hC₀ : ∀ t, IsClosed (C₀ t) := fun t => hL.isClosed_biUnion fun s hs =>
    ((isCompact_simplex s).isClosed.prod isClosed_singleton).prod (hZs s hs)
  let F : ((ι → ℝ) × ℝ) × K → X := fun p =>
    if p.1.2 = 0 then f (p.1.1, p.2) else g₁ (p.1.1, p.2)
  have hcont : ∀ (t : ℝ) (φ : (ι → ℝ) × K → X),
      (∀ s ∈ L.faces, ContinuousOn φ (simplex s ×ˢ Zs s)) →
      ContinuousOn (fun p : ((ι → ℝ) × ℝ) × K => φ (p.1.1, p.2)) (C₀ t) := by
    intro t φ hφ
    have := hL.to_subtype
    simp only [C₀, biUnion_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun s => ((isCompact_simplex _).isClosed.prod isClosed_singleton).prod (hZs _ s.2))
      fun s => (hφ _ s.2).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨hp.1.1, hp.2⟩
  have hsnd : ∀ (t : ℝ) (p : ((ι → ℝ) × ℝ) × K), p ∈ C₀ t → p.1.2 = t := fun t p hp => by
    obtain ⟨s, -, hp⟩ := mem_iUnion₂.1 hp
    exact hp.1.2
  have hF : ContinuousOn F W₀ := by
    refine ((hcont 0 f fun s hs => (hf s hs).1).congr fun p hp => if_pos (hsnd 0 p hp))
      |>.union_of_isClosed ((hcont 1 g₁ fun s hs => (hg₁ s hs).1).congr fun p hp => if_neg ?_)
        (hC₀ 0) (hC₀ 1)
    rw [hsnd 1 p hp]
    exact one_ne_zero
  have hbase : ∀ s ∈ hL.toFinset, ∃ T ∈ 𝒰 s, MapsTo F (P s ∩ W₀) T := by
    intro s hs
    have hs' := (hmem s).1 hs
    obtain ⟨-, T, hT, hfT⟩ := hf s hs'
    obtain ⟨-, T', hT', hgT⟩ := hg₁ s hs'
    refine ⟨T ∪ T', (h𝒰 s hs').union_mem T hT T' hT', fun p hp => ?_⟩
    simp only [F]
    split_ifs with h0
    · exact Or.inl (hfT ⟨hp.1.1.1, hp.1.2⟩)
    · exact Or.inr (hgT ⟨hp.1.1.1, hp.1.2⟩)
  obtain ⟨H, hHF, hH, -⟩ := exists_of_pieces (X := X) hL.toFinset P
    (fun s hs => hPc s ((hmem s).1 hs))
    (W₀ := W₀) ((hC₀ 0).union (hC₀ 1))
    (fun s hs r hr hsr p ⟨hp, hp'⟩ => by
      obtain ⟨h1, h2⟩ := mem_simplex_inter hp.1.1 hp'.1.1
      have hlt : s ∩ r ⊂ s :=
        Finset.inter_subset_left.ssubset_of_ne fun h => hsr (Finset.inter_eq_left.1 h)
      have hF' := (L.isRelLowerSet_faces ((hmem s).1 hs)).2 Finset.inter_subset_left h2
      exact Or.inr (mem_iUnion₂.2 ⟨s ∩ r, (hmem _).2 hF', mem_iUnion.2 ⟨hlt, ⟨⟨h1, hp.1.2⟩,
        hanti s ((hmem s).1 hs) _ hF' hlt hp.2⟩⟩⟩))
    𝒰 (fun s hs => (h𝒰 s ((hmem s).1 hs)).union_mem)
    (fun s hs π hπ => hmono s ((hmem s).1 hs) π ((hmem π).1 hπ)) F hF hbase
    (fun s hs g hg hgT => by
      obtain ⟨T, hT, hgT⟩ := hgT
      have hs' := (hmem s).1 hs
      have hne := (L.isRelLowerSet_faces hs').1
      let A : Set ((ι → ℝ) × ℝ) := simplexBoundary s ×ˢ Icc 0 1 ∪ simplex s ×ˢ {0, 1}
      have hB : P s ∩ (W₀ ∪ ⋃ π ∈ hL.toFinset, ⋃ (_ : π ⊂ s), P π) = A ×ˢ Zs s := by
        ext p
        simp only [mem_inter_iff, mem_union, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hp, hp' | ⟨π, -, hlt, hπ⟩⟩
          · refine ⟨Or.inr ⟨hp.1.1, ?_⟩, hp.2⟩
            rcases hp' with h | h
            · exact Or.inl (hsnd 0 p h)
            · exact Or.inr (hsnd 1 p h)
          · obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset hlt
            exact ⟨Or.inl ⟨⟨hp.1.1, v, hv, hπ.1.1.2.1 v hv'⟩, hp.1.2⟩, hp.2⟩
        · rintro ⟨⟨hz, ht⟩ | ⟨hz, ht⟩, hk⟩
          · refine ⟨⟨⟨hz.1, ht⟩, hk⟩, Or.inr ?_⟩
            obtain ⟨v, hv, hz'⟩ := mem_simplexBoundary_iff.1 hz
            have hπ := (L.isRelLowerSet_faces hs').2 (Finset.erase_subset v s)
              (Finset.nonempty_of_sum_ne_zero (hz'.2.2.trans_ne one_ne_zero))
            exact ⟨s.erase v, (hmem _).2 hπ, Finset.erase_ssubset hv, ⟨hz', ht⟩,
              hanti s hs' _ hπ (Finset.erase_ssubset hv) hk⟩
          · refine ⟨⟨⟨hz, ?_⟩, hk⟩, Or.inl ?_⟩
            · rcases ht with ht | ht <;> rw [show p.1.2 = _ from ht] <;> simp
            · rcases ht with ht | ht
              · exact Or.inl (mem_iUnion₂.2 ⟨s, hs', ⟨hz, ht⟩, hk⟩)
              · exact Or.inr (mem_iUnion₂.2 ⟨s, hs', ⟨hz, ht⟩, hk⟩)
      rw [hB] at hg hgT ⊢
      obtain ⟨g', hg', hgg', T', hT', hgT'⟩ :=
        (h𝒰 s hs').exists_extension_cone (prismDepth s hne) (c := (centre s, (1 / 2 : ℝ)))
          (C := simplex s ×ˢ Icc (0 : ℝ) 1)
          (((isCompact_simplexBoundary s).prod isCompact_Icc).union
            ((isCompact_simplex s).prod (Set.toFinite _).isCompact))
          (fun p hp t ht => prism_ray hne hp ht)
          (fun _ q hq => exists_prism_ray hne hq)
          (hZs s hs') hg hT hgT
      exact ⟨g', hg', hgg', T', hT', hgT'⟩)
  refine ⟨H, hH.mono fun p hp => Or.inr ?_, fun s hs z hz k hk => ⟨?_, ?_⟩⟩
  · simpa [P] using hp
  · exact (hHF (x := ((z, 0), k))
      (Or.inl (mem_iUnion₂.2 ⟨s, hs, ⟨hz, rfl⟩, hk⟩))).trans (if_pos rfl)
  · exact (hHF (x := ((z, 1), k))
      (Or.inr (mem_iUnion₂.2 ⟨s, hs, ⟨hz, rfl⟩, hk⟩))).trans (if_neg one_ne_zero)

/-- **Homotopies with given carriers**: a map `f` and the composite of `a` with a map `h` are
homotopic when, on each of the closed sets belonging to the faces, both land in the null family of
the face. -/
theorem exists_homotopy_carrier {L : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite)
    (𝒰 : Finset ι → Set (Set X)) (h𝒰 : ∀ s ∈ L.faces, IsNullFamily (𝒰 s))
    (hmono : ∀ s ∈ L.faces, ∀ π ∈ L.faces, π ⊂ s → 𝒰 π ⊆ 𝒰 s)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (a : C(K, carrier L))
    (Zs : Finset ι → Set K) (hZs : ∀ s ∈ L.faces, IsClosed (Zs s))
    (hanti : ∀ s ∈ L.faces, ∀ π ∈ L.faces, π ⊂ s → Zs s ⊆ Zs π)
    (hsupp : ∀ k, ∀ s ∈ L.faces, (a k : ι → ℝ) ∈ simplex s → (∀ v ∈ s, 0 < (a k : ι → ℝ) v) →
      k ∈ Zs s)
    (f : C(K, X)) (hf : ∀ s ∈ L.faces, ∃ T ∈ 𝒰 s, MapsTo f (Zs s) T)
    (h : C(carrier L, X))
    (hh : ∀ s ∈ L.faces, ∃ T ∈ 𝒰 s, ∀ z : carrier L, (z : ι → ℝ) ∈ simplex s → h z ∈ T) :
    f.Homotopic (h.comp a) := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · rw [show f = h.comp a from ContinuousMap.ext fun k => isEmptyElim k]
  obtain ⟨k₀⟩ := hK
  let h' : (ι → ℝ) → X := fun z => if hz : z ∈ carrier L then h ⟨z, hz⟩ else f k₀
  have hh' : ContinuousOn h' (carrier L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact h.continuous.congr fun z => by simp only [Set.domRestrict_apply, h', dif_pos z.2]
  have hsub : ∀ s ∈ L.faces, simplex s ⊆ carrier L := fun s hs z hz => mem_carrier.2 ⟨s, hs, hz⟩
  obtain ⟨H, hH, hH01⟩ := exists_homotopy_pieces hL 𝒰 h𝒰 hmono Zs hZs hanti (fun p => f p.2)
    (fun p => h' p.1)
    (fun s hs => ⟨(f.continuous.comp continuous_snd).continuousOn, by
      obtain ⟨T, hT, hfT⟩ := hf s hs
      exact ⟨T, hT, fun p hp => hfT hp.2⟩⟩)
    (fun s hs => ⟨hh'.comp continuous_fst.continuousOn fun p hp => hsub s hs hp.1, by
      obtain ⟨T, hT, hhT⟩ := hh s hs
      refine ⟨T, hT, fun p hp => ?_⟩
      simp only [h', dif_pos (hsub s hs hp.1)]
      exact hhT ⟨p.1, hsub s hs hp.1⟩ hp.1⟩)
  have hmemP : ∀ (k : K), ∃ s ∈ L.faces, (a k : ι → ℝ) ∈ simplex s ∧ k ∈ Zs s := fun k => by
    obtain ⟨s, hs, hz, hpos⟩ := exists_support (a k).2
    exact ⟨s, hs, hz, hsupp k s hs hz hpos⟩
  refine ⟨⟨⟨fun p => H (((a p.2 : ι → ℝ), (p.1 : ℝ)), p.2),
    hH.comp_continuous (by fun_prop) fun p => ?_⟩, fun k => ?_, fun k => ?_⟩⟩
  · obtain ⟨s, hs, hz, hk⟩ := hmemP p.2
    exact mem_iUnion₂.2 ⟨s, hs, ⟨hz, p.1.2⟩, hk⟩
  · obtain ⟨s, hs, hz, hk⟩ := hmemP k
    exact (hH01 s hs _ hz k hk).1
  · obtain ⟨s, hs, hz, hk⟩ := hmemP k
    refine (hH01 s hs _ hz k hk).2.trans ?_
    simp only [h', dif_pos (a k).2, ContinuousMap.comp_apply]

end Simplex

end GarsideBaxter.Polyhedron
