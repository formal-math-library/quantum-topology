import Canon.Lemmas.GarsideBaxter.Polyhedron.Chains
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Covers of the same shape

Let a space be covered by open compactly null sets indexed monotonically by an ordered set, such
that two indices of sets through a point have a greatest common lower bound through the point. Let
a finitely null complex be covered by finitely null subcomplexes with the same indices, each face
lying in a least one. Then the space is compactly null. A map of a compact space is compared with a
map into the chain complex of the indices, and the latter is contracted through the complex.

* `GarsideBaxter.Polyhedron.isCompactlyNull_of_cover`: the statement.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

universe u

variable {X : Type u} [TopologicalSpace X] {P : Type*} [PartialOrder P] (U : P → Set X)

/-- The greatest common lower bound through `x` of a family of indices. -/
def IsMeetAt (x : X) {ι : Type*} (p : ι → P) (S : Finset ι) (r : P) : Prop :=
  (∀ i ∈ S, r ≤ p i) ∧ x ∈ U r ∧ ∀ r', (∀ i ∈ S, r' ≤ p i) → x ∈ U r' → r' ≤ r

variable {U}

omit [TopologicalSpace X] in
/-- Meets of finite families exist. -/
theorem exists_isMeetAt (hmeet : ∀ x p q, x ∈ U p → x ∈ U q →
      ∃ r, r ≤ p ∧ r ≤ q ∧ x ∈ U r ∧ ∀ r', r' ≤ p → r' ≤ q → x ∈ U r' → r' ≤ r)
    {x : X} {ι : Type*} {p : ι → P} {S : Finset ι} (hS : S.Nonempty)
    (hx : ∀ i ∈ S, x ∈ U (p i)) : ∃ r, IsMeetAt U x p S r := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨p a, fun i hi => (congrArg p (Finset.mem_singleton.1 hi)).ge, hx a (by simp),
      fun r' hr' _ => hr' a (by simp)⟩
  | cons a t ha ht ih =>
    obtain ⟨r, hr, hxr, hmax⟩ := ih fun i hi => hx i (Finset.mem_cons_of_mem hi)
    obtain ⟨r₁, h1, h2, h3, h4⟩ := hmeet x (p a) r (hx a (Finset.mem_cons_self a t)) hxr
    refine ⟨r₁, fun i hi => ?_, h3, fun r' hr' hx' =>
      h4 r' (hr' a (Finset.mem_cons_self a t))
        (hmax r' (fun i hi => hr' i (Finset.mem_cons_of_mem hi)) hx') hx'⟩
    rcases Finset.mem_cons.1 hi with rfl | hi
    · exact h1
    · exact h2.trans (hr i hi)

omit [TopologicalSpace X] in
/-- A meet is one at all nearby points. -/
theorem IsMeetAt.eq_of_mem (hmono : Monotone U) {x x' : X} {ι : Type*} {p : ι → P} {S : Finset ι}
    {r r' : P} (h : IsMeetAt U x p S r) (h' : IsMeetAt U x' p S r') (hx' : x' ∈ U r) :
    r' = r := by
  have hle : r ≤ r' := h'.2.2 r h.1 hx'
  exact le_antisymm (h.2.2 r' h'.1 (hmono hle h.2.1)) hle

/-- The chain complex of a finite family is finite. -/
theorem finite_faces {ι : Type*} [Finite ι] (L : PreAbstractSimplicialComplex ι) :
    L.faces.Finite :=
  have := Fintype.ofFinite ι
  Set.toFinite _

/-- A map into the space is followed by weights on a finite family of indices with totally
ordered supports, which on closed sets belonging to the members lie below the map. -/
theorem exists_chain_weights (hopen : ∀ p, IsOpen (U p)) (hmono : Monotone U)
    (hcov : ∀ x, ∃ p, x ∈ U p)
    (hmeet : ∀ x p q, x ∈ U p → x ∈ U q →
      ∃ r, r ≤ p ∧ r ≤ q ∧ x ∈ U r ∧ ∀ r', r' ≤ p → r' ≤ q → x ∈ U r' → r' ≤ r)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (F : C(K, X)) :
    ∃ (N : ℕ) (ρ : Fin N → P) (a : C(K, carrier (chainComplex ρ))) (C : Fin N → Set K),
      (∀ v, IsClosed (C v) ∧ MapsTo F (C v) (U (ρ v))) ∧
        ∀ k v, 0 < (a k : Fin N → ℝ) v → k ∈ C v := by
  classical
  choose pick hpick using fun k : K => hcov (F k)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k : K => F ⁻¹' U (pick k))
    (fun k => (hopen _).preimage F.continuous) fun k _ => mem_iUnion.2 ⟨k, hpick k⟩
  let n := Fintype.card t
  let p : Fin n → P := fun i => pick ((Fintype.equivFin t).symm i)
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i => F ⁻¹' U (p i))
    (fun i => (hopen _).preimage F.continuous) fun k _ => by
      obtain ⟨j, hj, hk⟩ := mem_iUnion₂.1 (ht (mem_univ k))
      exact mem_iUnion.2 ⟨Fintype.equivFin t ⟨j, hj⟩, by simpa [p] using hk⟩
  let wv : K → Fin n → ℝ := fun k i => w i k
  have hwv : Continuous wv := continuous_pi fun i => (w i).continuous
  have hw0 : ∀ k i, 0 ≤ wv k i := fun k i => w.nonneg i k
  have hw1 : ∀ k, ∑ i, wv k i = 1 := fun k =>
    (finsum_eq_sum_of_fintype _).symm.trans (w.sum_eq_one (mem_univ k))
  let CS : Finset (Fin n) → Set K := fun S => ⋂ i ∈ S, tsupport (w i)
  have hCS : ∀ S, IsClosed (CS S) := fun S =>
    isClosed_biInter fun i _ => isClosed_tsupport _
  have hex : ∀ (S : {S : Finset (Fin n) // S.Nonempty}) (k : CS S),
      ∃ r, IsMeetAt U (F k) p S.1 r := fun S k =>
    exists_isMeetAt hmeet S.2 fun i hi => hw i (mem_iInter₂.1 k.2 i hi)
  choose m hm using hex
  have hloc : ∀ S, IsLocallyConstant (m S) := fun S =>
    (IsLocallyConstant.iff_exists_open _).2 fun k =>
      ⟨(fun k' : CS S => F k') ⁻¹' U (m S k),
        (hopen _).preimage (F.continuous.comp continuous_subtype_val), (hm S k).2.1,
        fun k' hk' => (hm S k).eq_of_mem hmono (hm S k') hk'⟩
  have hfin : ∀ S, Finite (range (m S)) := fun S => by
    have : CompactSpace (CS S) := isCompact_iff_compactSpace.1 (hCS S).isCompact
    exact (hloc S).range_finite.to_subtype
  let V := Σ S : {S : Finset (Fin n) // S.Nonempty}, range (m S)
  let _ : ∀ S, Fintype (range (m S)) := fun S => Fintype.ofFinite _
  let _ : Fintype V :=
    inferInstanceAs (Fintype (Σ S : {S : Finset (Fin n) // S.Nonempty}, range (m S)))
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let ρ : Fin N → P := fun v => (e.symm v).2
  let part : V → Set K := fun v => {k | ∃ hk : k ∈ CS v.1, m v.1 ⟨k, hk⟩ = v.2}
  have hpart : ∀ v, IsClosed (part v) := fun v => by
    have : part v = Subtype.val '' (m v.1 ⁻¹' {(v.2 : P)}) := by
      ext k
      simp [part]
    rw [this]
    exact (hCS _).isClosedEmbedding_subtypeVal.isClosedMap _
      ((hloc v.1).isClopen_fiber (v.2 : P)).1
  let b : Fin N → K → ℝ := fun v k =>
    if k ∈ part (e.symm v) then gapWeight (e.symm v).1.1 (wv k) else 0
  have hgapC : ∀ (S : Finset (Fin n)) (k), 0 < gapWeight S (wv k) → k ∈ CS S := fun S k hk =>
    mem_iInter₂.2 fun i hi =>
      subset_tsupport _ (((lt_of_gapWeight_pos hk).2 i hi).1.ne' : w i k ≠ 0)
  have hb : ∀ v, Continuous (b v) := fun v => by
    set S := (e.symm v).1
    have hg : Continuous fun k => gapWeight S.1 (wv k) := (continuous_gapWeight _).comp hwv
    let D : Set K := {k | gapWeight S.1 (wv k) = 0} ∪
      Subtype.val '' (m S ⁻¹' {((e.symm v).2 : P)}ᶜ)
    have hD : IsClosed D := (isClosed_eq hg continuous_const).union
      ((hCS _).isClosedEmbedding_subtypeVal.isClosedMap _
        ((hloc S).isClopen_fiber ((e.symm v).2 : P)).2.isClosed_compl)
    have huniv : part (e.symm v) ∪ D = univ := eq_univ_of_forall fun k => by
      by_cases h0 : gapWeight S.1 (wv k) = 0
      · exact Or.inr (Or.inl h0)
      have hk := hgapC _ k ((gapWeight_nonneg _ _).lt_of_ne' h0)
      by_cases h : m S ⟨k, hk⟩ = (e.symm v).2
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr (Or.inr ⟨⟨k, hk⟩, h, rfl⟩)
    rw [← continuousOn_univ, ← huniv]
    refine ContinuousOn.union_of_isClosed (hg.continuousOn.congr fun k hk => if_pos hk)
      (continuousOn_const (c := (0 : ℝ)) |>.congr fun k hk => ?_) (hpart _) hD
    simp only [b]
    split_ifs with hkp
    · rcases hk with hk | ⟨k', hk', rfl⟩
      · exact hk
      · obtain ⟨_, h⟩ := hkp
        exact absurd h hk'
    · rfl
  have hb0 : ∀ v k, 0 ≤ b v k := fun v k => by
    simp only [b]
    split_ifs
    exacts [gapWeight_nonneg _ _, le_rfl]
  have hbpos : ∀ v k, 0 < b v k →
      k ∈ part (e.symm v) ∧ 0 < gapWeight (e.symm v).1.1 (wv k) := fun v k h => by
    simp only [b] at h
    split_ifs at h with hk
    exacts [⟨hk, h⟩, absurd h (lt_irrefl 0)]
  have hbsum : ∀ k, ∑ v, b v k = 1 := fun k => by
    calc ∑ v, b v k
        = ∑ x : V, if k ∈ part x then gapWeight x.1.1 (wv k) else 0 :=
          Fintype.sum_equiv e.symm _ _ fun v => rfl
      _ = ∑ S : {S : Finset (Fin n) // S.Nonempty}, gapWeight S.1 (wv k) := by
          rw [show (∑ x : V, if k ∈ part x then gapWeight x.1.1 (wv k) else 0) =
            ∑ S, ∑ r : range (m S), if k ∈ part ⟨S, r⟩ then gapWeight S.1 (wv k) else 0 by
              rw [← Fintype.sum_sigma']]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hk : k ∈ CS S
          · rw [Finset.sum_eq_single ⟨m S ⟨k, hk⟩, mem_range_self _⟩ (fun r _ hr => if_neg
              fun ⟨_, h⟩ => hr (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h)]
            exact if_pos ⟨hk, rfl⟩
          · rw [(le_antisymm (not_lt.1 fun h => hk (hgapC _ _ h)) (gapWeight_nonneg _ _) :
              gapWeight S.1 (wv k) = 0)]
            simp
      _ = ∑ S : Finset (Fin n), gapWeight S (wv k) := by
          rw [← Finset.sum_subtype (Finset.univ.filter Finset.Nonempty) (by simp)
            (fun S => gapWeight S (wv k))]
          refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
          rw [Finset.mem_filter, not_and, Finset.not_nonempty_iff_eq_empty] at hS
          simp [hS (Finset.mem_univ _), gapWeight]
      _ = 1 := (sum_gapWeight (hw0 k)).trans (hw1 k)
  have hchain : ∀ k, ((Finset.univ.filter fun v => 0 < b v k) : Finset (Fin N)) ∈
      (chainComplex ρ).faces := fun k => by
    refine ⟨?_, fun v hv v' hv' => ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ v, b v k = 0 :=
        Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.1 (h hv)) (hb0 v k)
      exact one_ne_zero ((hbsum k).symm.trans this)
    · obtain ⟨⟨hk, hv₁⟩, hg⟩ := hbpos v k (Finset.mem_filter.1 hv).2
      obtain ⟨⟨hk', hv₁'⟩, hg'⟩ := hbpos v' k (Finset.mem_filter.1 hv').2
      simp only [ρ, ← hv₁, ← hv₁']
      rcases subset_or_subset_of_gapWeight_pos hg hg' with h | h
      · exact Or.inr ((hm _ ⟨k, hk⟩).2.2 _ (fun i hi => (hm _ ⟨k, hk'⟩).1 i (h hi))
          (hm _ ⟨k, hk'⟩).2.1)
      · exact Or.inl ((hm _ ⟨k, hk'⟩).2.2 _ (fun i hi => (hm _ ⟨k, hk⟩).1 i (h hi))
          (hm _ ⟨k, hk⟩).2.1)
  refine ⟨N, ρ, ⟨fun k => ⟨fun v => b v k, mem_carrier.2 ⟨_, hchain k, fun v => hb0 v k,
      fun v hv => le_antisymm (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩))
        (hb0 v k), ?_⟩⟩, Continuous.subtype_mk (continuous_pi hb) _⟩,
    fun v => part (e.symm v), fun v => ⟨hpart _, ?_⟩, fun k v h => (hbpos v k h).1⟩
  · rw [← hbsum k]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => le_antisymm
      (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)) (hb0 v k)
  · rintro k ⟨hk, h⟩
    simpa [ρ, h] using (hm _ ⟨k, hk⟩).2.1

/-- A finite complex maps to the chain complex of indices of its faces, each point to indices below
that of any face holding it. -/
theorem exists_chain_projection {V : Type*} {L : PreAbstractSimplicialComplex V}
    (hL : L.faces.Finite) (idx : Finset V → P)
    (hidx : ∀ s ∈ L.faces, ∀ t ∈ L.faces, t ⊆ s → idx t ≤ idx s) :
    ∃ (N : ℕ) (ρ : Fin N → P) (a : C(carrier L, carrier (chainComplex ρ))),
      ∀ (z : carrier L) (s), s ∈ L.faces → (z : V → ℝ) ∈ simplex s → ∀ v,
        0 < (a z : Fin N → ℝ) v → ρ v ≤ idx s := by
  classical
  let verts := hL.toFinset.biUnion id
  have hvert : ∀ s ∈ L.faces, s ⊆ verts := fun s hs =>
    Finset.subset_biUnion_of_mem id (hL.mem_toFinset.2 hs)
  let lift : Finset verts → Finset V := fun S => S.map (Function.Embedding.subtype _)
  let W := {S : Finset verts // lift S ∈ L.faces}
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let ρ : Fin N → P := fun v => idx (lift (e.symm v).1)
  let wv : carrier L → verts → ℝ := fun z i => (z : V → ℝ) i
  have hwv : Continuous wv :=
    continuous_pi fun i => (continuous_apply (i : V)).comp continuous_subtype_val
  let b : Fin N → carrier L → ℝ := fun v z => gapWeight (e.symm v).1 (wv z)
  have hsub : ∀ (z : carrier L) (s), s ∈ L.faces → (z : V → ℝ) ∈ simplex s →
      ∀ S, 0 < gapWeight S (wv z) → lift S ⊆ s := by
    intro z s _ hz S hS x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    by_contra h
    exact ((lt_of_gapWeight_pos hS).2 i hi).1.ne' (hz.2.1 _ h)
  have hface : ∀ (z : carrier L) (S : Finset verts), 0 < gapWeight S (wv z) →
      lift S ∈ L.faces := fun z S hS => by
    obtain ⟨s, hs, hz⟩ := mem_carrier.1 z.2
    exact (L.isRelLowerSet_faces hs).2 (hsub z s hs hz S hS)
      ((lt_of_gapWeight_pos hS).1.map)
  have hbsum : ∀ z, ∑ v, b v z = 1 := fun z => by
    obtain ⟨s, hs, hz⟩ := mem_carrier.1 z.2
    have hone : ∑ i, wv z i = 1 := by
      refine (Finset.sum_coe_sort verts (z : V → ℝ)).trans ?_
      rw [← hz.2.2]
      exact (Finset.sum_subset (hvert s hs) fun i _ hi => hz.2.1 i hi).symm
    have h0 : ∀ i, 0 ≤ wv z i := fun i => hz.1 _
    rw [← hone, ← sum_gapWeight h0]
    refine (Fintype.sum_equiv e.symm _ (fun S : W => gapWeight S.1 (wv z)) fun v => rfl).trans ?_
    rw [← Finset.sum_subtype (Finset.univ.filter fun S => lift S ∈ L.faces) (by simp)
      (fun S => gapWeight S (wv z))]
    exact Finset.sum_subset (Finset.subset_univ _) fun S _ hS => le_antisymm
      (not_lt.1 fun h => hS (Finset.mem_filter.2 ⟨Finset.mem_univ S, hface z S h⟩))
      (gapWeight_nonneg _ _)
  have hchain : ∀ z, ((Finset.univ.filter fun v => 0 < b v z) : Finset (Fin N)) ∈
      (chainComplex ρ).faces := fun z => by
    refine ⟨?_, fun v hv v' hv' => ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact one_ne_zero ((hbsum z).symm.trans
        (Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.1 (h hv)) (gapWeight_nonneg _ _)))
    · rcases subset_or_subset_of_gapWeight_pos (Finset.mem_filter.1 hv).2
        (Finset.mem_filter.1 hv').2 with h | h
      · exact Or.inl (hidx _ (e.symm v').2 _ (e.symm v).2 (Finset.map_subset_map.2 h))
      · exact Or.inr (hidx _ (e.symm v).2 _ (e.symm v').2 (Finset.map_subset_map.2 h))
  refine ⟨N, ρ, ⟨fun z => ⟨fun v => b v z, mem_carrier.2 ⟨_, hchain z,
      fun v => gapWeight_nonneg _ _,
      fun v hv => le_antisymm (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩))
        (gapWeight_nonneg _ _), ?_⟩⟩,
      Continuous.subtype_mk (continuous_pi fun v => (continuous_gapWeight _).comp hwv) _⟩,
    fun z s hs hz v hv => hidx s hs _ (e.symm v).2 (hsub z s hs hz _ hv)⟩
  rw [← hbsum z]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => le_antisymm
    (not_lt.1 fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)) (gapWeight_nonneg _ _)

/-- **Covers of the same shape**: a space with an open cover by compactly null sets, indexed like
the finitely null subcomplexes covering a finitely null complex, is compactly null. -/
theorem isCompactlyNull_of_cover (hopen : ∀ p, IsOpen (U p)) (hnull : ∀ p, IsCompactlyNull (U p))
    (hmono : Monotone U) (hcov : ∀ x, ∃ p, x ∈ U p)
    (hmeet : ∀ x p q, x ∈ U p → x ∈ U q →
      ∃ r, r ≤ p ∧ r ≤ q ∧ x ∈ U r ∧ ∀ r', r' ≤ p → r' ≤ q → x ∈ U r' → r' ≤ r)
    {V : Type*} (Y : PreAbstractSimplicialComplex V) (hY : IsFinitelyNull Y)
    (Yp : P → PreAbstractSimplicialComplex V) (hYmono : Monotone Yp) (hYle : ∀ p, Yp p ≤ Y)
    (hYnull : ∀ p, IsFinitelyNull (Yp p))
    (hleast : ∀ s ∈ Y.faces, ∃ p, s ∈ (Yp p).faces ∧ ∀ q, s ∈ (Yp q).faces → p ≤ q) :
    IsCompactlyNull (univ : Set X) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hY.1
  obtain ⟨p₀, -⟩ := hleast s₀ hs₀
  have : Nonempty P := ⟨p₀⟩
  choose! idx hidx hidxle using hleast
  obtain ⟨x₀, -⟩ := (hnull p₀).1
  refine ⟨⟨x₀, trivial⟩, fun K _ _ _ f => ?_⟩
  obtain ⟨N, ρ, a, C, hC, haC⟩ := exists_chain_weights hopen hmono hcov hmeet
    (⟨fun k => f k, by fun_prop⟩ : C(K, X))
  have hLfin : (chainComplex ρ).faces.Finite := finite_faces _
  let top : Finset (Fin N) → P := chainTop ρ p₀
  let 𝒰 : Finset (Fin N) → Set (Set X) := fun s => {T | T ⊆ U (top s)}
  have h𝒰 : ∀ s ∈ (chainComplex ρ).faces, IsNullFamily (𝒰 s) := fun s _ =>
    isNullFamily_compactlyNull (hnull _)
  have h𝒰mono : ∀ s ∈ (chainComplex ρ).faces, ∀ π ∈ (chainComplex ρ).faces, π ⊂ s → 𝒰 π ⊆ 𝒰 s :=
    fun s hs π hπ hlt T hT => hT.trans (hmono (chainTop_mono p₀ hπ hs hlt.1))
  obtain ⟨hX, hXc, hXT⟩ := exists_mapsTo_carrier hLfin 𝒰 h𝒰 h𝒰mono x₀
  let hXm : C(carrier (chainComplex ρ), X) := ⟨_, hXc.domRestrict⟩
  -- the map is homotopic to the weights followed by the map of the chain complex
  have h1 : (⟨fun k => f k, by fun_prop⟩ : C(K, X)).Homotopic (hXm.comp a) := by
    refine exists_homotopy_carrier hLfin 𝒰 h𝒰 h𝒰mono a (fun s => ⋂ v ∈ s, C v)
      (fun s _ => isClosed_biInter fun v _ => (hC v).1)
      (fun s _ π _ hlt => biInter_subset_biInter_left hlt.1)
      (fun k s _ _ hpos => mem_iInter₂.2 fun v hv => haC k v (hpos v hv)) _
      (fun s hs => ?_) hXm (fun s hs => ?_)
    · refine ⟨U (top s), Set.Subset.refl _, fun k hk => ?_⟩
      obtain ⟨v, hv, he⟩ := exists_eq_chainTop p₀ hs
      exact hmono (le_chainTop p₀ hs hv) ((hC v).2 (mem_iInter₂.1 hk v hv))
    · obtain ⟨T, hT, hXT⟩ := hXT s hs
      exact ⟨T, hT, fun z hz => hXT hz⟩
  -- a map of the chain complex into the complex, and its contraction
  let 𝒱 : Finset (Fin N) → Set (Set (V → ℝ)) := fun s =>
    {T | ∃ M : PreAbstractSimplicialComplex V, M.faces.Finite ∧ M ≤ Yp (top s) ∧ T ⊆ carrier M}
  obtain ⟨hYmap, hYc, hYT⟩ := exists_mapsTo_carrier hLfin 𝒱
    (fun s _ => isNullFamily_finitelyNull (hYnull _))
    (by
      rintro s hs π hπ hlt T ⟨M, hM, hMle, hT⟩
      exact ⟨M, hM, hMle.trans (hYmono (chainTop_mono p₀ hπ hs hlt.1)), hT⟩) (fun _ => 0)
  choose! T hT hhT using hYT
  choose! M hM hMle hTM using hT
  let M₀ : PreAbstractSimplicialComplex V := generated (⋃ s ∈ (chainComplex ρ).faces, (M s).faces)
  have hM₀ : M₀.faces.Finite := finite_generated (hLfin.biUnion fun s hs => hM s hs)
  have hM₀le : M₀ ≤ Y := generated_le
    (iUnion₂_subset fun s hs => ((hMle s hs).trans (hYle _) : M s ≤ Y))
  have hsM : ∀ s ∈ (chainComplex ρ).faces, M s ≤ M₀ := fun s hs t ht =>
    mem_generated (mem_iUnion₂.2 ⟨s, hs, ht⟩) ((M s).isRelLowerSet_faces ht).1
  have hgmem : ∀ z : carrier (chainComplex ρ), hYmap z ∈ carrier M₀ := fun z => by
    obtain ⟨s, hs, hz⟩ := mem_carrier.1 z.2
    exact carrier_mono (hsM s hs) (hTM s hs (hhT s hs hz))
  let g : C(carrier (chainComplex ρ), carrier M₀) :=
    ⟨fun z => ⟨hYmap z, hgmem z⟩, hYc.domRestrict.subtype_mk hgmem⟩
  have : CompactSpace (carrier (chainComplex ρ)) :=
    isCompact_iff_compactSpace.1 (isCompact_carrier hLfin)
  obtain ⟨M₁, hM₀₁, hM₁, hM₁le, hgnull⟩ := hY.2 (carrier (chainComplex ρ)) M₀ hM₀ hM₀le g
  obtain ⟨N', ρ', a', ha'⟩ := exists_chain_projection hM₁ idx fun s hs t ht hts =>
    hidxle t (hM₁le ht) _
      (((Yp (idx s)).isRelLowerSet_faces (hidx s (hM₁le hs))).2 hts (M₁.isRelLowerSet_faces ht).1)
  let 𝒰' : Finset (Fin N') → Set (Set X) := fun s => {T | T ⊆ U (chainTop ρ' p₀ s)}
  obtain ⟨hX', hX'c, hX'T⟩ := exists_mapsTo_carrier (finite_faces (chainComplex ρ')) 𝒰'
    (fun s _ => isNullFamily_compactlyNull (hnull _))
    (fun s hs π hπ hlt T hT => hT.trans (hmono (chainTop_mono p₀ hπ hs hlt.1))) x₀
  let q : C(carrier (chainComplex ρ), X) :=
    (⟨_, hX'c.domRestrict⟩ : C(carrier (chainComplex ρ'), X)).comp
      (a'.comp ((inclusion hM₀₁).comp g))
  -- the two maps of the chain complex are carried by the same sets
  have h2 : hXm.Homotopic q := by
    let G : (Fin N → ℝ) × Unit → X := fun p =>
      if hp : p.1 ∈ carrier (chainComplex ρ) then q ⟨p.1, hp⟩ else x₀
    have hsub : ∀ s ∈ (chainComplex ρ).faces, simplex s ⊆ carrier (chainComplex ρ) :=
      fun s hs z hz => mem_carrier.2 ⟨s, hs, hz⟩
    have hGc : ContinuousOn G (carrier (chainComplex ρ) ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (q.continuous.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun p : ↥(carrier (chainComplex ρ) ×ˢ (univ : Set Unit)) => p.2.1)).congr fun p => ?_
      simp only [Set.domRestrict_apply, G, dif_pos p.2.1, Function.comp_apply]
    have hGU : ∀ s ∈ (chainComplex ρ).faces,
        MapsTo G (simplex s ×ˢ (univ : Set Unit)) (U (top s)) := by
      intro s hs p hp
      simp only [G, dif_pos (hsub s hs hp.1)]
      set z : carrier (chainComplex ρ) := ⟨p.1, hsub s hs hp.1⟩
      set y := inclusion hM₀₁ (g z)
      obtain ⟨t, ht, hyt, -⟩ := exists_support (hTM s hs (hhT s hs hp.1) : (g z).1 ∈ carrier (M s))
      have ht1 : t ∈ M₁.faces := hM₀₁ (hsM s hs ht)
      obtain ⟨t', ht', hzt', hpos⟩ := exists_support (a' y).2
      obtain ⟨T, hT, hX'T⟩ := hX'T t' ht'
      obtain ⟨v, hv, he⟩ := exists_eq_chainTop p₀ ht'
      have hle : chainTop ρ' p₀ t' ≤ top s :=
        he ▸ (ha' y t ht1 hyt v (hpos v hv)).trans (hidxle t (hM₁le ht1) _ (hMle s hs ht))
      exact hmono hle (hT (hX'T hzt'))
    obtain ⟨H, hH, hH01⟩ := exists_homotopy_pieces hLfin 𝒰 h𝒰 h𝒰mono
      (fun _ => (univ : Set Unit)) (fun _ _ => isClosed_univ) (fun _ _ _ _ _ => subset_rfl)
      (fun p => hX p.1) G
      (fun s hs => ⟨hXc.comp continuous_fst.continuousOn fun p hp => hsub s hs hp.1, by
        obtain ⟨T, hT, hXT⟩ := hXT s hs
        exact ⟨T, hT, fun p hp => hXT hp.1⟩⟩)
      (fun s hs => ⟨hGc.mono (prod_mono (hsub s hs) subset_rfl), U (top s), Set.Subset.refl _,
        hGU s hs⟩)
    refine ⟨⟨⟨fun p => H (((p.2 : Fin N → ℝ), (p.1 : ℝ)), ()),
      hH.comp_continuous (by fun_prop) fun p => ?_⟩, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨s, hs, hz⟩ := mem_carrier.1 p.2.2
      exact mem_iUnion₂.2 ⟨s, hs, ⟨hz, p.1.2⟩, trivial⟩
    · obtain ⟨s, hs, hz⟩ := mem_carrier.1 z.2
      exact (hH01 s hs _ hz () trivial).1
    · obtain ⟨s, hs, hz⟩ := mem_carrier.1 z.2
      refine (hH01 s hs _ hz () trivial).2.trans ?_
      simp only [G, dif_pos z.2]
  have h3 : q.Nullhomotopic := (hgnull.comp_right a').comp_right ⟨_, hX'c.domRestrict⟩
  obtain ⟨x, hx⟩ := h3
  refine ⟨⟨x, trivial⟩, ?_⟩
  have h4 : (⟨fun k => f k, by fun_prop⟩ : C(K, X)).Homotopic (ContinuousMap.const K x) :=
    h1.trans (((h2.trans hx).comp (ContinuousMap.Homotopic.refl a)))
  obtain ⟨H⟩ := h4
  exact ⟨⟨⟨fun p => ⟨H p, trivial⟩, H.continuous.subtype_mk _⟩,
    fun k => Subtype.ext (H.apply_zero k), fun k => Subtype.ext (H.apply_one k)⟩⟩

end GarsideBaxter.Polyhedron
