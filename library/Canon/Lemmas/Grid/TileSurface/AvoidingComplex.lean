/-
Lemmas only: the complex of the empty rectangles that avoid a set of cells.
-/
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.BlockedSq
import Canon.Lemmas.Grid.SignedCountOp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The complex of rectangles avoiding a set of cells

For a set `Q` of cells that contains the decorations, the grid states with the signed count of the
empty rectangles avoiding `Q` form a complex, graded by the Maslov function.  For `Q` the
decorations alone it is the tilde complex.  A closed set of states (`Grid.IsClosedUnder`) spans a
direct summand, which may be exact in a degree (`Grid.Diagram.IsExactAt`).

* `Grid.avoidingBoundary_avoidingBoundary`: the square of the differential is zero.
* `Grid.Diagram.avoidingBoundary_mem`: the differential keeps a closed set and lowers the degree.
* `Grid.Diagram.subsingleton_gridHomology_univ_iff`: tilde homology vanishes in a bidegree exactly
  when the complex of the decorations is exact there.
-/

open Finsupp

namespace Grid

variable {n : ℕ}

/-- The rectangle contains no cell of `Q`. -/
def RectB.Avoids (r : RectB n) (Q : Set (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Q, r.chain p = 0

/-- A rectangle avoiding two sets of cells avoids their union. -/
theorem RectB.avoids_union {r : RectB n} {Q Q' : Set (Fin n × Fin n)} :
    r.Avoids (Q ∪ Q') ↔ r.Avoids Q ∧ r.Avoids Q' :=
  ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- A set of states is closed under the rectangles avoiding `Q`: none of them enters or leaves
it. -/
def IsClosedUnder (Q : Set (Fin n × Fin n)) (C : Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ r : EmptyRectB n, r.rect.Avoids Q → (r.src ∈ C ↔ r.tgt ∈ C)

open Classical in
/-- The signed count of the empty rectangles avoiding `Q`. -/
noncomputable def avoidingBoundary (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Q : Set (Fin n × Fin n)) :
    (Equiv.Perm (Fin n) →₀ k) →ₗ[k] (Equiv.Perm (Fin n) →₀ k) :=
  Finsupp.linearCombination k fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      if r.rect.Avoids Q then single r.tgt (((S r : ℤ) : k)) else 0

variable {k : Type*} [CommRing k]

open Classical in
/-- The value of the differential on a state. -/
theorem avoidingBoundary_single (S : EmptyRectB n → ℤˣ) (Q : Set (Fin n × Fin n))
    (x : Equiv.Perm (Fin n)) :
    avoidingBoundary k S Q (single x 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.rect.Avoids Q),
        single r.tgt (((S r : ℤ) : k)) := by
  rw [avoidingBoundary, Finsupp.linearCombination_single, one_smul, ← Finset.sum_filter,
    Finset.filter_filter]

/-- **The square of the differential is zero.** -/
theorem avoidingBoundary_avoidingBoundary (G : Diagram n) {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) {Q : Set (Fin n × Fin n)} (hX : ∀ i, (i, G.X i) ∈ Q)
    (z : Equiv.Perm (Fin n) →₀ k) : avoidingBoundary k S Q (avoidingBoundary k S Q z) = 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single x a =>
    rw [show single x a = a • single x (1 : k) by rw [smul_single, smul_eq_mul, mul_one],
      map_smul, map_smul]
    suffices h : avoidingBoundary k S Q (avoidingBoundary k S Q (single x (1 : k))) = 0 by
      rw [h, smul_zero]
    let F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → (Equiv.Perm (Fin n) →₀ k) :=
      fun ch y => if ∀ p ∈ Q, ch p = 0 then single y 1 else 0
    have hjuxt : ∀ r₁ r₂ : EmptyRectB n, (∀ p ∈ Q, juxt r₁ r₂ p = 0) ↔
        r₁.rect.Avoids Q ∧ r₂.rect.Avoids Q := by
      intro r₁ r₂
      constructor
      · intro h
        have hs : ∀ p ∈ Q, r₁.rect.chain p + r₂.rect.chain p = 0 := h
        exact ⟨fun p hp => by
            have := hs p hp
            have := r₁.rect.chain_nonneg p
            have := r₂.rect.chain_nonneg p
            omega, fun p hp => by
            have := hs p hp
            have := r₁.rect.chain_nonneg p
            have := r₂.rect.chain_nonneg p
            omega⟩
      · intro h p hp
        change r₁.rect.chain p + r₂.rect.chain p = 0
        rw [h.1 p hp, h.2 p hp, add_zero]
    have hsq : avoidingBoundary k S Q (avoidingBoundary k S Q (single x (1 : k))) =
        ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
          ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
            ((S r₁ * S r₂ : ℤˣ) : ℤ) • F (juxt r₁ r₂) r₂.tgt := by
      rw [avoidingBoundary_single, map_sum, ← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      by_cases h1 : r₁.rect.Avoids Q
      · rw [if_pos h1, show single r₁.tgt (((S r₁ : ℤ) : k)) =
            ((S r₁ : ℤ) : k) • single r₁.tgt (1 : k) by rw [smul_single, smul_eq_mul, mul_one],
          map_smul, avoidingBoundary_single, Finset.smul_sum, ← Finset.filter_filter,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        by_cases h2 : r₂.rect.Avoids Q
        · simp only [F]
          rw [if_pos h2, if_pos ((hjuxt r₁ r₂).2 ⟨h1, h2⟩), smul_single, smul_eq_mul,
            smul_single, zsmul_eq_mul, mul_one, Units.val_mul, Int.cast_mul]
        · simp only [F]
          rw [if_neg h2, if_neg fun h => h2 ((hjuxt r₁ r₂).1 h).2, smul_zero]
      · rw [if_neg h1]
        try rw [map_zero]
        symm
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        simp only [F]
        rw [if_neg fun h => h1 ((hjuxt r₁ r₂).1 h).1, smul_zero]
    rw [hsq, sum_juxt_of_add_self_or_signAssignment S ?_ F x]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [F]
      rw [if_neg fun h => G.not_chainCond_zero_hAnnulus ∅ i
          ⟨funext fun j => h _ (hX j), fun j hj => absurd hj (Finset.notMem_empty j)⟩,
        if_neg fun h => G.not_chainCond_zero_vAnnulus ∅ i
          ⟨funext fun j => h _ (hX j), fun j hj => absurd hj (Finset.notMem_empty j)⟩,
        sub_zero]
    · rcases hS with h | h
      · exact Or.inl fun m => by rw [← two_smul k m, h, zero_smul]
      · exact Or.inr h

namespace Diagram

variable {G : Diagram n}

/-- The set `Q` contains all decorations. -/
def ContainsMarks (G : Diagram n) (Q : Set (Fin n × Fin n)) : Prop :=
  ∀ i, (i, G.X i) ∈ Q ∧ (i, G.O i) ∈ Q

/-- The cells of the decorations. -/
def markCells (G : Diagram n) : Set (Fin n × Fin n) :=
  {p | G.X p.1 = p.2 ∨ G.O p.1 = p.2}

/-- The decorations contain all decorations. -/
theorem containsMarks_markCells (G : Diagram n) : G.ContainsMarks G.markCells :=
  fun _ => ⟨Or.inl rfl, Or.inr rfl⟩

/-- A rectangle avoiding a set with all decorations lowers the Maslov grading by one and keeps
the Alexander grading. -/
theorem ContainsMarks.grading_tgt {Q : Set (Fin n × Fin n)} (hQ : G.ContainsMarks Q)
    (r : EmptyRectB n) (h : r.rect.Avoids Q) :
    G.maslov r.tgt = G.maslov r.src - 1 ∧ G.alexander r.tgt = G.alexander r.src := by
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => h _ (hQ i).1
  have hd := G.generatorDegree_tgt r hX 0
  have h0 : G.rectExponent r.rect = 0 :=
    funext fun i => G.rectExponent_eq_zero (h _ (hQ i).2)
  rw [h0, add_zero, G.generatorDegree_zero, G.generatorDegree_zero, Prod.ext_iff] at hd
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hd
  exact ⟨by linarith [hd.1], hd.2⟩

variable (G) in
/-- The states of `C` of Maslov grading `d`. -/
def degreePart (C : Set (Equiv.Perm (Fin n))) (d : ℤ) : Set (Equiv.Perm (Fin n)) :=
  {x | x ∈ C ∧ G.maslov x = d}

/-- The differential maps the chains of one set into chains of another, one degree lower, as soon
as the rectangles avoiding `Q` do. -/
theorem avoidingBoundary_mem {Q : Set (Fin n × Fin n)} (hQ : G.ContainsMarks Q)
    (S : EmptyRectB n → ℤˣ) {C C' : Set (Equiv.Perm (Fin n))}
    (hC : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ C → r.tgt ∈ C') {d : ℤ}
    {z : Equiv.Perm (Fin n) →₀ k} (hz : z ∈ supported k k (G.degreePart C d)) :
    avoidingBoundary k S Q z ∈ supported k k (G.degreePart C' (d - 1)) := by
  classical
  rw [supported_eq_span_single] at hz
  refine Submodule.span_induction
    (p := fun z _ => avoidingBoundary k S Q z ∈ supported k k (G.degreePart C' (d - 1)))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, ⟨hxC, hxd⟩, rfl⟩
    rw [avoidingBoundary_single]
    refine Submodule.sum_mem _ fun r hr' => single_mem_supported k _ ?_
    obtain ⟨hs, hr⟩ := (Finset.mem_filter.1 hr').2
    subst hs
    exact ⟨hC r hr hxC, by rw [(hQ.grading_tgt r hr).1, hxd]⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

variable (G) in
/-- The closed set `C` spans a complex that is exact in degree `d`. -/
def IsExactAt (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (Q : Set (Fin n × Fin n))
    (C : Set (Equiv.Perm (Fin n))) (d : ℤ) : Prop :=
  ∀ z ∈ supported k k (G.degreePart C d), avoidingBoundary k S Q z = 0 →
    ∃ w ∈ supported k k (G.degreePart C (d + 1)), avoidingBoundary k S Q w = z

/-- The tilde complex, on the states, is the complex of rectangles avoiding the decorations. -/
theorem blockedBoundary_univ_mapDomain (S : EmptyRectB n → ℤˣ) (z : Equiv.Perm (Fin n) →₀ k) :
    G.blockedBoundary k S Finset.univ (Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ))) z) =
      Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ))) (avoidingBoundary k S G.markCells z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add]
  | single x a =>
    rw [Finsupp.mapDomain_single, blockedBoundary_single,
      show single x a = a • single x (1 : k) by rw [smul_single, smul_eq_mul, mul_one],
      map_smul, avoidingBoundary_single, Finset.smul_sum, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr ?_ fun r hr => ?_
    · ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun p hp => hp.elim (fun e => by rw [← h2 p.1, e])
          fun e => by rw [← h3 p.1, e]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i => h2 _ (Or.inl rfl), fun i => h2 _ (Or.inr rfl)⟩
    · rw [smul_single, smul_eq_mul, Finsupp.mapDomain_single]
      have h0 : G.rectExponent r.rect = 0 := funext fun i =>
        G.rectExponent_eq_zero ((Finset.mem_filter.1 hr).2.2 _ (Or.inr rfl))
      dsimp only
      rw [h0, add_zero]

/-- **Tilde homology and exactness**: the tilde homology vanishes in a bidegree exactly when the
complex of the decorations is exact there. -/
theorem subsingleton_gridHomology_univ_iff {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (d : ℤ) (s : G.Component → ℚ) :
    Subsingleton (G.gridHomology k S Finset.univ d s) ↔
      G.IsExactAt k S G.markCells {x | G.alexander x = s} d := by
  classical
  have hinj : Function.Injective fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ)) :=
    fun a b h => congrArg Prod.fst h
  have hpiece : ∀ e, G.gradedPiece k Finset.univ e s = supported k k
      ((fun x => (x, (0 : Fin n → ℕ))) '' G.degreePart {x | G.alexander x = s} e) := by
    intro e
    unfold gradedPiece
    congr 1
    ext g
    constructor
    · rintro ⟨h0, h1⟩
      have hg : g = (g.1, 0) := Prod.ext rfl (funext fun i => h0 i (Finset.mem_univ i))
      rw [hg, G.generatorDegree_zero, Prod.mk.injEq] at h1
      exact ⟨g.1, ⟨h1.2, h1.1⟩, hg.symm⟩
    · rintro ⟨x, ⟨hxs, hxd⟩, rfl⟩
      exact ⟨fun i _ => rfl, by rw [G.generatorDegree_zero, hxs, hxd]⟩
  have hlift : ∀ e v, v ∈ G.gradedPiece k Finset.univ e s ↔
      ∃ z ∈ supported k k (G.degreePart {x | G.alexander x = s} e),
        Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ))) z = v := by
    intro e v
    rw [hpiece, ← Finsupp.lmapDomain_supported (M := k) (R := k)
      (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))), Submodule.mem_map]
    rfl
  rw [G.gridHomology_eq k S Finset.univ hS]
  unfold blockedHomology IsExactAt
  refine Submodule.Quotient.subsingleton_iff.trans ?_
  rw [eq_top_iff]
  constructor
  · intro h z hz hdz
    obtain ⟨v, hv, hvz⟩ := h (x := ⟨Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ))) z,
      Submodule.mem_inf.2 ⟨by
        rw [LinearMap.mem_ker, blockedBoundary_univ_mapDomain, hdz, Finsupp.mapDomain_zero],
        (hlift d _).2 ⟨z, hz, rfl⟩⟩⟩) Submodule.mem_top
    obtain ⟨w, hw, rfl⟩ := (hlift (d + 1) v).1 hv
    refine ⟨w, hw, Finsupp.mapDomain_injective hinj ?_⟩
    rw [← blockedBoundary_univ_mapDomain]
    exact hvz
  · intro h v _
    obtain ⟨hvk, hvs⟩ := Submodule.mem_inf.1 v.2
    obtain ⟨z, hz, hzv⟩ := (hlift d _).1 hvs
    obtain ⟨w, hw, hwz⟩ := h z hz (Finsupp.mapDomain_injective hinj (by
      rw [← blockedBoundary_univ_mapDomain, hzv, LinearMap.mem_ker.1 hvk, Finsupp.mapDomain_zero]))
    refine ⟨Finsupp.mapDomain (fun x => (x, (0 : Fin n → ℕ))) w, (hlift (d + 1) _).2 ⟨w, hw, rfl⟩,
      ?_⟩
    rw [blockedBoundary_univ_mapDomain, hwz, hzv]
    rfl

end Diagram

end Grid
