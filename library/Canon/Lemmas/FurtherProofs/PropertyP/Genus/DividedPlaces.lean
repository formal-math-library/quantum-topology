/-
Surfaces which are divided, and insertions in one of several necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SplitNecks

/-!
# Divided surfaces

The surfaces of the other insertions are divided into the parts in two disjoint open sets.  The
numbers with copies in one neck are compared with those for several necks.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_neckForm_ne_zero`: surfaces in two open sets.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_neckForm_ne_zero_of_isPreconnected`: surfaces over
  connected sets.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_sequenceForm_ne_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **A surface in two disjoint open sets** is divided. -/
theorem Place.exists_isPartition {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {V W : Set X}
    (hV : IsOpen V) (hW : IsOpen W) (hVG : ∀ (g : G), ∀ x ∈ V, g • x ∈ V)
    (hWG : ∀ (g : G), ∀ x ∈ W, g • x ∈ W) (hVW : Disjoint V W) {p : Place X}
    (hp : p.zeros ⊆ V ∪ W) :
    ∃ p₁ p₂ : Place X, p.IsPartition p₁ p₂ ∧ p₁.zeros = p.zeros ∩ V ∧ p₂.zeros = p.zeros ∩ W := by
  have h1 {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) (hVG : ∀ (g : G), ∀ x ∈ V, g • x ∈ V)
      (hVW : Disjoint V W) (hp : p.zeros ⊆ V ∪ W) :
      ∃ p' : Place X, p'.region = p.region ∩ V ∧ p'.toFun = p.toFun := by
    refine ⟨Slab.restrictPlace p (p.isOpen_region.inter hV) (fun g x hx => ⟨p.smul_mem g hx.1,
      hVG g x hx.2⟩) inter_subset_left ?_, rfl, rfl⟩
    convert p.isCompact.diff hW using 1
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, disjoint_left.1 hVW hx.1.2⟩,
      fun hx => ⟨⟨hx.1.1, (hp hx.1).resolve_right hx.2⟩, hx.1.2⟩⟩
  obtain ⟨p₁, h2, h3⟩ := h1 hV hW hVG hVW hp
  obtain ⟨p₂, h4, h5⟩ := h1 hW hV hWG hVW.symm (union_comm V W ▸ hp)
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, fun x _ => congrFun h3 x, fun x _ => congrFun h5 x, fun x hx => ?_⟩,
    ?_, ?_⟩
  · rw [h2, h4]
    exact hVW.mono inter_subset_right inter_subset_right
  · exact h2.trans_subset inter_subset_left
  · exact h4.trans_subset inter_subset_left
  · rw [h2, h4]
    exact (hp hx).imp (⟨hx.1, ·⟩) (⟨hx.1, ·⟩)
  · rw [zeros, h2, h3]
    ext x
    exact and_right_comm
  · rw [zeros, h4, h5]
    ext x
    exact and_right_comm

namespace SurfaceNeck

variable {K : SurfaceNeck} {T : Type} [Fintype T] {X : TwistedSpace} {d : T → K.piece → X.toPiece}
  (hd : ∀ t, Piece.IsPart (d t)) (hdd : Pairwise (Disjoint on fun t => range (d t))) {n : Counting}
  (hn : IsInvariant n) (hX : X.IsConnected)

include hdd hn hX

theorem neckForm_perm {l l' : List (Place X.toPiece)} (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ t, Disjoint p.zeros (range (d t))) (h : l.Perm l') :
    neckForm hd l n = neckForm hd l' n := by
  refine (MvPolynomial.basisMonomials T ℂ).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, neckForm_monomial, neckForm_monomial,
    hn.perm hX (isSeparated_allPlaces hd hdd hl hle m) (h.append_left _)]

/-- The numbers for a surface which is divided. -/
theorem neckForm_of_isPartition {l : List (Place X.toPiece)} {p p₁ p₂ : Place X.toPiece}
    (hp : p.IsPartition p₁ p₂) (hl : IsSeparated (p :: l))
    (hle : ∀ q ∈ p :: l, ∀ t, Disjoint q.zeros (range (d t))) :
    neckForm hd (p :: l) n = neckForm hd (p₁ :: l) n + neckForm hd (p₂ :: l) n := by
  obtain ⟨h2, h3⟩ := List.pairwise_cons.1 hl
  have h1 (p') (hp' : p'.zeros ⊆ p.zeros) (m : T → ℕ) :
      IsSeparated (p' :: (K.allPlaces hd m ++ l)) ∧
        n X (K.allPlaces hd m ++ p' :: l) = n X (p' :: (K.allPlaces hd m ++ l)) := by
    have h4 := isSeparated_allPlaces hd hdd (List.pairwise_cons.2
      ⟨fun q hq => (h2 q hq).mono_left hp', h3⟩) (List.forall_mem_cons.2
        ⟨fun t => (hle p List.mem_cons_self t).mono_left hp', fun q hq =>
          hle q (List.mem_cons_of_mem _ hq)⟩) m
    exact ⟨(List.perm_middle.pairwise_iff fun h => h.symm).1 h4, hn.perm hX h4 List.perm_middle⟩
  refine (MvPolynomial.basisMonomials T ℂ).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, LinearMap.add_apply, neckForm_monomial, neckForm_monomial,
    neckForm_monomial, (h1 p subset_rfl m).2, hn.partition hX (h1 p subset_rfl m).1 hp,
    (h1 p₁ (fun x hx => ⟨hp.subset_left hx.1, (hp.apply_left x hx.1).symm.trans hx.2⟩) m).2,
    (h1 p₂ (fun x hx => ⟨hp.subset_right hx.1, (hp.apply_right x hx.1).symm.trans hx.2⟩) m).2,
    Int.cast_add]

/-- **Every surface is divided** into parts in one of many disjoint open sets each. -/
theorem exists_neckForm_ne_zero_of_sUnion {𝒢 : Set (Set X.toPiece)} (h𝒢 : 𝒢.Nonempty)
    (hG : ∀ V ∈ 𝒢, IsOpen V ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (hGd : 𝒢.PairwiseDisjoint id)
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ t, Disjoint p.zeros (range (d t))) (hlG : ∀ p ∈ l, p.zeros ⊆ ⋃₀ 𝒢)
    {P : MvPolynomial T ℂ} (h0 : neckForm hd l n P ≠ 0) :
    ∃ l' : List (Place X.toPiece), IsSeparated l' ∧
      (∀ p ∈ l', (∃ V ∈ 𝒢, p.zeros ⊆ V) ∧ ∃ p' ∈ l, p.zeros ⊆ p'.zeros) ∧
      neckForm hd l' n P ≠ 0 := by
  -- one surface
  have hone : ∀ (p : Place X.toPiece) (l : List (Place X.toPiece)), IsSeparated (p :: l) →
      (∀ q ∈ p :: l, ∀ t, Disjoint q.zeros (range (d t))) → p.zeros ⊆ ⋃₀ 𝒢 →
      neckForm hd (p :: l) n P ≠ 0 → ∃ p' : Place X.toPiece, (∃ V ∈ 𝒢, p'.zeros ⊆ V) ∧
        p'.zeros ⊆ p.zeros ∧ neckForm hd (p' :: l) n P ≠ 0 := by
    intro p l hs hle hpG h
    obtain ⟨t, ht, htf, hpt⟩ := IsCompact.elim_finite_subcover_image (s := p.zeros) p.isCompact
      (fun V hV => (hG V hV).1) (sUnion_eq_biUnion ▸ hpG)
    rw [← sUnion_eq_biUnion] at hpt
    clear hpG
    induction t, htf using Set.Finite.induction_on generalizing p with
    | empty => exact ⟨p, h𝒢.imp fun V hV => ⟨hV, hpt.trans (by simp)⟩, subset_rfl, h⟩
    | @insert V t hVt htf ih =>
      obtain ⟨hV, ht⟩ := insert_subset_iff.1 ht
      rw [sUnion_insert] at hpt
      obtain ⟨p₁, p₂, hp, h1, h2⟩ := p.exists_isPartition (hG V hV).1
        (isOpen_sUnion fun W hW => (hG W (ht hW)).1) (hG V hV).2
        (fun g x ⟨W, hW, hx⟩ => ⟨W, hW, (hG W (ht hW)).2 g x hx⟩)
        (disjoint_sUnion_right.2 fun W hW => hGd hV (ht hW) fun h => hVt (h ▸ hW)) hpt
      by_cases h3 : neckForm hd (p₁ :: l) n P = 0
      · rw [neckForm_of_isPartition hd hdd hn hX hp hs hle, LinearMap.add_apply, h3, zero_add] at h
        have h4 : p₂.zeros ⊆ p.zeros := h2 ▸ inter_subset_left
        obtain ⟨h5, h6⟩ := List.pairwise_cons.1 hs
        obtain ⟨h7, h8⟩ := List.forall_mem_cons.1 hle
        obtain ⟨p', h9, h10, h11⟩ := ih p₂ (List.pairwise_cons.2
          ⟨fun q hq => (h5 q hq).mono_left h4, h6⟩) (List.forall_mem_cons.2
            ⟨fun t => (h7 t).mono_left h4, h8⟩) h ht (h2 ▸ inter_subset_right)
        exact ⟨p', h9, h10.trans h4, h11⟩
      · exact ⟨p₁, ⟨V, hV, h1 ▸ inter_subset_right⟩, h1 ▸ inter_subset_left, h3⟩
  have h1 : ∀ l m : List (Place X.toPiece), IsSeparated (l ++ m) →
      (∀ p ∈ l ++ m, ∀ t, Disjoint p.zeros (range (d t))) → (∀ p ∈ l, p.zeros ⊆ ⋃₀ 𝒢) →
      neckForm hd (l ++ m) n P ≠ 0 → ∃ l' : List (Place X.toPiece), IsSeparated (l' ++ m) ∧
        (∀ p ∈ l', (∃ V ∈ 𝒢, p.zeros ⊆ V) ∧ ∃ p' ∈ l, p.zeros ⊆ p'.zeros) ∧
        neckForm hd (l' ++ m) n P ≠ 0 := fun l => by
    induction l with
    | nil => exact fun m hm _ _ h => ⟨[], hm, by simp, h⟩
    | cons p l ih =>
      intro m hm hme hlG h
      rw [List.cons_append] at hm hme h
      obtain ⟨p', h3, h4, h5⟩ := hone p (l ++ m) hm hme (hlG p List.mem_cons_self) h
      obtain ⟨h6, h7⟩ := List.pairwise_cons.1 hm
      obtain ⟨h8, h9⟩ := List.forall_mem_cons.1 hme
      have h10 : IsSeparated (p' :: (l ++ m)) :=
        List.pairwise_cons.2 ⟨fun q hq => (h6 q hq).mono_left h4, h7⟩
      have h11 : ∀ q ∈ p' :: (l ++ m), ∀ t, Disjoint q.zeros (range (d t)) :=
        List.forall_mem_cons.2 ⟨fun t => (h8 t).mono_left h4, h9⟩
      have h12 : (p' :: (l ++ m)).Perm (l ++ p' :: m) := List.perm_middle.symm
      obtain ⟨l', h13, h14, h15⟩ := ih (p' :: m) ((h12.pairwise_iff fun h => h.symm).1 h10)
        (fun q hq => h11 q (h12.mem_iff.2 hq)) (fun q hq => hlG q (List.mem_cons_of_mem _ hq))
        (neckForm_perm hd hdd hn hX h10 h11 h12 ▸ h5)
      refine ⟨l' ++ [p'], by simpa using h13, List.forall_mem_append.2 ⟨fun q hq => ?_, ?_⟩,
        by simpa using h15⟩
      · obtain ⟨h16, q', hq', h17⟩ := h14 q hq
        exact ⟨h16, q', List.mem_cons_of_mem _ hq', h17⟩
      · rw [List.forall_mem_singleton]
        exact ⟨h3, p, List.mem_cons_self, h4⟩
  obtain ⟨l', h2, h3, h4⟩ := h1 l [] (by simpa) (by simpa using hle) hlG (by simpa)
  rw [List.append_nil] at h2 h4
  exact ⟨l', h2, h3, h4⟩

/-- **Every surface is divided** into the part in `V` and the part in `W`. -/
theorem exists_neckForm_ne_zero {V W : Set X.toPiece} (hV : IsOpen V) (hW : IsOpen W)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hVW : Disjoint V W) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ t, Disjoint p.zeros (range (d t))) (hlV : ∀ p ∈ l, p.zeros ⊆ V ∪ W)
    {P : MvPolynomial T ℂ} (h0 : neckForm hd l n P ≠ 0) :
    ∃ l₀ l₁ : List (Place X.toPiece), IsSeparated (l₀ ++ l₁) ∧ (∀ p ∈ l₀, p.zeros ⊆ W) ∧
      (∀ p ∈ l₁, p.zeros ⊆ V) ∧ (∀ p ∈ l₀ ++ l₁, ∃ p' ∈ l, p.zeros ⊆ p'.zeros) ∧
      neckForm hd (l₀ ++ l₁) n P ≠ 0 := by
  classical
  obtain ⟨l', h2, h3, h4⟩ := exists_neckForm_ne_zero_of_sUnion hd hdd hn hX (𝒢 := {V, W})
    (insert_nonempty _ _) (by rintro _ (rfl | rfl); exacts [⟨hV, hVG⟩, ⟨hW, hWG⟩])
    (pairwise_pair.2 fun _ => ⟨hVW, hVW.symm⟩) hl hle (by simpa using hlV) h0
  have h5 := (List.filter_append_perm (fun p : Place X.toPiece => decide (p.zeros ⊆ W)) l').symm
  have h6 := neckForm_perm hd hdd hn hX h2 (fun p hp t => by
    obtain ⟨-, p', hp', h6⟩ := h3 p hp
    exact (hle p' hp' t).mono_left h6) h5
  refine ⟨_, _, (h5.pairwise_iff fun h => h.symm).1 h2,
    fun p hp => by simpa using (List.mem_filter.1 hp).2, fun p hp => ?_,
    fun p hp => (h3 p (h5.mem_iff.2 hp)).2, h6 ▸ h4⟩
  obtain ⟨h7, h8⟩ := List.mem_filter.1 hp
  obtain ⟨U, rfl | rfl, hU⟩ := (h3 p h7).1
  · exact hU
  · exact absurd hU (by simpa using h8)

/-- **Every surface is divided** into parts which lie over connected sets. -/
theorem exists_neckForm_ne_zero_of_isPreconnected {W : Set X.toPiece} (hW : IsOpen W)
    (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hle : ∀ p ∈ l, ∀ t, Disjoint p.zeros (range (d t))) (hlW : ∀ p ∈ l, p.zeros ⊆ W)
    {P : MvPolynomial T ℂ} (h0 : neckForm hd l n P ≠ 0) :
    ∃ l' : List (Place X.toPiece), IsSeparated l' ∧ (∀ p ∈ l', (∃ p' ∈ l, p.zeros ⊆ p'.zeros) ∧
      ∃ C ⊆ W, IsPreconnected C ∧ ∀ x ∈ p.zeros, ∃ g : Fin 2 → ℤˣ, g • x ∈ C) ∧
      neckForm hd l' n P ≠ 0 := by
  have hc (g : Fin 2 → ℤˣ) : Continuous fun x : X.toPiece => g • x :=
    (X.toPiece.isTwist.contMDiff_smul g).continuous
  have : LocallyConnectedSpace X.toPiece :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  let S (x : X.toPiece) : Set X.toPiece := {y | ∃ g : Fin 2 → ℤˣ, g • y ∈ connectedComponentIn W x}
  have hS {x y z : X.toPiece} (hx : z ∈ S x) (hy : z ∈ S y) : S x ⊆ S y := by
    rintro w ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    refine ⟨h * g⁻¹ * k, connectedComponentIn_eq hh ▸ ((isPreconnected_connectedComponentIn.image
      (fun x => (h * g⁻¹) • x) (hc _).continuousOn).subset_connectedComponentIn
        ⟨_, hg, (mul_smul _ _ _).trans (congrArg _ (inv_smul_smul g z))⟩ ?_)
          ⟨_, hk, (mul_smul _ _ _).symm⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hWG _ _ (connectedComponentIn_subset _ _ hx)
  have hSG : ∀ V ∈ range S, IsOpen V ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, fun g y ⟨k, hk⟩ => ⟨k * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
    simp only [S, ofPred_exists]
    exact isOpen_iUnion fun g => hW.connectedComponentIn.preimage (hc g)
  have hSd : (range S).PairwiseDisjoint id := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact disjoint_left.2 fun z hx hy => hxy ((hS hx hy).antisymm (hS hy hx))
  obtain ⟨l', h1, h2, h3⟩ := exists_neckForm_ne_zero_of_sUnion hd hdd hn hX
    ⟨_, mem_range_self ((X.ends ⟨0, hX.1⟩).toFun (0, 0))⟩ hSG hSd hl hle (fun p hp x hx =>
      ⟨S x, mem_range_self x, 1, by
        rw [one_smul]
        exact mem_connectedComponentIn (hlW p hp hx)⟩) h0
  refine ⟨l', h1, fun p hp => ⟨(h2 p hp).2, ?_⟩, h3⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (h2 p hp).1
  exact ⟨_, connectedComponentIn_subset W x, isPreconnected_connectedComponentIn, fun y hy => hx hy⟩

section Sequence

open scoped Polynomial

variable {l : List (Place X.toPiece)} (hl : IsSeparated l)
  (hle : ∀ p ∈ l, ∀ t, Disjoint p.zeros (range (d t)))

include hl hle

/-- Insertions in one neck, if those in the others are fixed. -/
theorem sequenceForm_eq_neckForm {t : T} {v : T →₀ ℕ} (hv : v t = 0) (P : ℂ[X]) :
    sequenceForm (fun m => n X (K.places (hd t) m ++ (K.allPlaces hd v ++ l))) P =
      neckForm hd l n (Polynomial.aeval (MvPolynomial.X t) P * MvPolynomial.monomial v 1) := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, map_add, hp, hq]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      sequenceForm_X_pow, map_pow, Polynomial.aeval_X, smul_mul_assoc, map_smul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, neckForm_monomial]
    have h1 : ⇑(Finsupp.single t m + v) = update v t m := by
      ext s
      by_cases hs : s = t
      · subst hs
        simp [hv]
      · simp [hs]
    have h2 := number_update hd hdd hl hle hn hX v t m
    rw [← hv, update_eq_self] at h2
    rw [h1, h2]

/-- Insertions in two necks. -/
theorem sequenceForm_sequenceForm {t t' : T} (ht : t ≠ t') (P Q : ℂ[X]) :
    sequenceForm (fun i => sequenceForm (fun j =>
      n X (K.places (hd t) i ++ (K.places (hd t') j ++ l))) Q) P =
      neckForm hd l n
        (Polynomial.aeval (MvPolynomial.X t) P * Polynomial.aeval (MvPolynomial.X t') Q) := by
  classical
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, map_add, hp, hq]
  | monomial i a =>
    have h1 : (K.allPlaces hd (Finsupp.single t i)).Perm (K.places (hd t) i) := by
      have h2 := allPlaces_perm hd (Finsupp.single t i) t
      rwa [Finsupp.single_eq_same, show update (Finsupp.single t i) t 0 = (0 : T → ℕ) by
        ext s
        by_cases hs : s = t <;> simp [hs], show K.allPlaces hd 0 = [] by
          simp [allPlaces, places, Slab.places], List.append_nil] at h2
    have h2 (j) : n X (K.places (hd t) i ++ (K.places (hd t') j ++ l)) =
        n X (K.places (hd t') j ++ (K.allPlaces hd (Finsupp.single t i) ++ l)) :=
      hn.perm hX (isSeparated_append (hd t)
        (isSeparated_append (hd t') hl (fun p hp => hle p hp t') j)
        (List.forall_mem_append.2 ⟨fun p hp => (hdd ht).symm.mono_left
          (zeros_subset_of_mem_places _ hp), fun p hp => hle p hp t⟩) i)
        ((List.perm_append_comm_assoc _ _ _).trans ((h1.symm.append_right l).append_left _))
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
      sequenceForm_X_pow, map_pow, Polynomial.aeval_X, smul_mul_assoc, map_smul,
      MvPolynomial.X_pow_eq_monomial, mul_comm (MvPolynomial.monomial _ _)]
    simp only [h2]
    rw [sequenceForm_eq_neckForm hd hdd hn hX hl hle (Finsupp.single_eq_of_ne ht.symm)]

/-- **Insertions in one neck** contribute if they do together with those in the others. -/
theorem exists_sequenceForm_ne_zero (t : T) {P : ℂ[X]}
    (h : neckForm hd l n (∏ s, Polynomial.aeval (MvPolynomial.X s) P) ≠ 0) :
    ∃ v : T →₀ ℕ, v t = 0 ∧
      sequenceForm (fun m => n X (K.places (hd t) m ++ (K.allPlaces hd v ++ l))) P ≠ 0 := by
  classical
  by_contra! h1
  refine h ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  have h2 : ∏ s ∈ Finset.univ.erase t, Polynomial.aeval (MvPolynomial.X s) P ∈
      MvPolynomial.supported ℂ {t}ᶜ := Subalgebra.prod_mem _ fun s hs =>
    Algebra.adjoin_le (singleton_subset_iff.2 (MvPolynomial.X_mem_supported.2
      (Finset.ne_of_mem_erase hs))) (Polynomial.aeval_mem_adjoin_singleton ℂ _)
  rw [← (∏ s ∈ _, Polynomial.aeval (MvPolynomial.X s) P).support_sum_monomial_coeff,
    Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hvt : v t = 0 := by
    by_contra h3
    exact MvPolynomial.mem_supported.1 h2 ((MvPolynomial.mem_vars_iff_mem_support t).2
      ⟨v, hv, Finsupp.mem_support_iff.2 h3⟩) rfl
  have h4 (a : ℂ) : MvPolynomial.monomial v a = a • MvPolynomial.monomial v 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h4, mul_smul_comm, map_smul, ← sequenceForm_eq_neckForm hd hdd hn hX hl hle hvt, h1 v hvt,
    smul_zero]

end Sequence

end SurfaceNeck

end FurtherProofs.PropertyP
