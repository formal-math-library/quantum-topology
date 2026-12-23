/-
Cutting a plane map into prime pieces: the result does not depend on the cuts.
-/
import Canon.Lemmas.Combinatorics.ForestCount
import Canon.Lemmas.CombinatorialMap.GenusZeroSplit
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# The prime pieces of a plane map

Let `σ` walk round the faces of a map of genus zero whose edges are the two-element cycles of `τ`,
so that `σ * τ` turns round its vertices.  Two darts on one face and at one vertex are a closed
curve that cuts the map in two; the face walk is then composed with their transposition.  After
as many cuts as possible the face walk is the same, whatever cuts have been made.

The pieces of a map that has been cut make a forest with the vertices of the first map.  In a map
without further cuts each face meets a vertex once, so it cannot pass from one piece of the other
map to the next one: it would have to come back through the same vertex.

## Main definitions

* `FurtherTheory.IsPrimeCut`: one cut.
* `FurtherTheory.IsCutFrom`: what cuts keep.

## Main results

* `FurtherTheory.existsUnique_primeWalk`: the prime face walk exists and is unique.
-/

open Equiv Equiv.Perm Relation

namespace FurtherTheory

variable {S : Type*} {σ₀ σ σ' τ : Perm S}

/-- The darts of one piece of a map with face walk `σ` and edges `τ`. -/
abbrev mapPieces (σ τ : Perm S) : Setoid S :=
  SameCycle.setoid σ ⊔ SameCycle.setoid τ

/-- The face walk `σ'` is `σ` cut along two darts of one face and one vertex. -/
def IsPrimeCut [DecidableEq S] (τ σ σ' : Perm S) : Prop :=
  ∃ p q, p ≠ q ∧ σ.SameCycle p q ∧ (σ * τ).SameCycle p q ∧ σ' = swap p q * σ

/-- No cut is left: a face meets a vertex once. -/
def IsPrimeWalk (τ σ : Perm S) : Prop :=
  ∀ p q, σ.SameCycle p q → (σ * τ).SameCycle p q → p = q

/-- What cuts of the map `σ₀` keep: genus zero, faces and vertices are those of the first map met
with the pieces, and the vertices of the first map and the pieces make a forest. -/
structure IsCutFrom (σ₀ τ σ : Perm S) : Prop where
  genusZero : CombinatorialMapB.IsGenusZero σ τ
  faces : SameCycle.setoid σ = SameCycle.setoid σ₀ ⊓ mapPieces σ τ
  vertices : SameCycle.setoid (σ * τ) = SameCycle.setoid (σ₀ * τ) ⊓ mapPieces σ τ
  sameCycle_apply : ∀ x, (σ₀ * τ).SameCycle (σ x) (σ₀ x)
  card_vertices : Nat.card (Quotient (SameCycle.setoid (σ₀ * τ))) +
      Nat.card (Quotient (mapPieces σ τ)) =
    Nat.card (Quotient (SameCycle.setoid (σ * τ))) +
      Nat.card (Quotient (SameCycle.setoid (σ₀ * τ) ⊔ mapPieces σ τ))

namespace IsCutFrom

/-- A map of genus zero is cut from itself. -/
theorem refl [Finite S] (h : CombinatorialMapB.IsGenusZero σ₀ τ) : IsCutFrom σ₀ τ σ₀ := by
  have hle : SameCycle.setoid (σ₀ * τ) ≤ mapPieces σ₀ τ := sameCycle_setoid_mul_le _ _
  exact ⟨h, (inf_eq_left.2 le_sup_left).symm, (inf_eq_left.2 hle).symm, fun _ => .rfl,
    by rw [sup_eq_right.2 hle]⟩

/-- **A cut keeps the invariants.** -/
theorem cut [Finite S] [DecidableEq S] (h : IsCutFrom σ₀ τ σ) (hcut : IsPrimeCut τ σ σ') :
    IsCutFrom σ₀ τ σ' := by
  obtain ⟨p, q, hne, hpq, hν, rfl⟩ := hcut
  obtain ⟨hg, hn, hk'⟩ := h.genusZero.swap_mul_split hne hpq hν
  have hk : Nat.card (Quotient (mapPieces (swap p q * σ) τ)) =
      Nat.card (Quotient (mapPieces σ τ)) + 1 := hk'
  have hR : mapPieces (swap p q * σ) τ ≤ mapPieces σ τ :=
    sup_le_sup_right (setoid_swap_mul_le hpq) _
  have hlo : (σ₀ * τ).SameCycle p q := (h.vertices.le hν).1
  have hsup : SameCycle.setoid (σ₀ * τ) ⊔ mapPieces (swap p q * σ) τ =
      SameCycle.setoid (σ₀ * τ) ⊔ mapPieces σ τ := by
    set r := SameCycle.setoid (σ₀ * τ)
    have hle : mapPieces (swap p q * σ) τ ≤ r ⊔ mapPieces (swap p q * σ) τ := le_sup_right
    have hr' : (r ⊔ mapPieces (swap p q * σ) τ) p q :=
      (le_sup_left : r ≤ r ⊔ mapPieces (swap p q * σ) τ) hlo
    refine le_antisymm (sup_le_sup_left hR _) (sup_le le_sup_left (sup_le ?_ ?_))
    · intro u v huv
      rcases sameCycle_of_swap_mul (mapPieces (swap p q * σ) τ) le_sup_left huv with
        e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hle e
      · exact Setoid.trans' _ (hle e₁) (Setoid.trans' _ hr' (Setoid.symm' _ (hle e₂)))
      · exact Setoid.trans' _ (hle e₁)
          (Setoid.trans' _ (Setoid.symm' _ hr') (Setoid.symm' _ (hle e₂)))
    · exact (le_sup_right : SameCycle.setoid τ ≤ mapPieces (swap p q * σ) τ).trans le_sup_right
  refine ⟨hg, setoid_swap_mul_eq_inf h.faces hpq hR le_sup_left hn, ?_, fun x => ?_, ?_⟩
  · rw [mul_assoc]
    exact setoid_swap_mul_eq_inf h.vertices hν hR
      (by rw [← mul_assoc]; exact sameCycle_setoid_mul_le _ _) hn
  · rw [mul_apply, swap_apply_def]
    split_ifs with e₁ e₂
    · exact hlo.symm.trans (e₁ ▸ h.sameCycle_apply x)
    · exact hlo.trans (e₂ ▸ h.sameCycle_apply x)
    · exact h.sameCycle_apply x
  · have := card_cycles_swap_mul_of_sameCycle (σ * τ) hν hne
    rw [← mul_assoc] at this
    rw [hsup, hk, this]
    have := h.card_vertices
    omega

/-- Any number of cuts keeps the invariants. -/
theorem of_reflTransGen [Finite S] [DecidableEq S] (h : CombinatorialMapB.IsGenusZero σ₀ τ)
    (hσ : ReflTransGen (IsPrimeCut τ) σ₀ σ) : IsCutFrom σ₀ τ σ := by
  induction hσ with
  | refl => exact .refl h
  | tail _ hcut ih => exact ih.cut hcut

end IsCutFrom

/-- In a forest two neighbours of a vertex joined by a walk that avoids it are equal. -/
theorem eq_of_isAcyclic_of_notMem_support {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (p : G.Walk a b) (hp : v ∉ p.support) :
    a = b := by
  classical
  by_contra hab
  have h1 : ((SimpleGraph.Walk.cons hb .nil : G.Walk v b)).IsPath := by simp [hb.ne]
  have h2 : (SimpleGraph.Walk.cons ha p.bypass).IsPath :=
    p.bypass_isPath.cons fun h => hp (p.support_bypass_subset_support h)
  have h3 := congrArg (fun q : G.Path v b => q.1.support)
    ((hG.subsingleton_path v b).elim ⟨_, h1⟩ ⟨_, h2⟩)
  have h4 : a ∈ (SimpleGraph.Walk.cons hb .nil : G.Walk v b).support :=
    h3.symm ▸ (by simp : a ∈ (SimpleGraph.Walk.cons ha p.bypass).support)
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at h4
  rcases h4 with h | h
  exacts [ha.ne h.symm, hab h]

/-- The faces of a prime map do not leave the pieces of another one that is cut from the same
map. -/
theorem IsPrimeWalk.mapPieces_le [Finite S] (hτ : ∀ x, τ (τ x) = x) (h : IsCutFrom σ₀ τ σ)
    (hp : IsPrimeWalk τ σ) (h' : IsCutFrom σ₀ τ σ') : mapPieces σ τ ≤ mapPieces σ' τ := by
  refine sup_le (sameCycle_setoid_le_of_step _ _ fun x => ?_) le_sup_right
  set V := SameCycle.setoid (σ₀ * τ)
  set R := mapPieces σ' τ
  have hcard := h'.card_vertices
  rw [h'.vertices] at hcard
  have hG := Setoid.isAcyclic_fromRel_of_card hcard (Quotient.mk V) (Quotient.mk R)
    (T := Set.univ) (fun _ _ _ _ => Quotient.eq) fun _ _ _ _ => Quotient.eq
  set G := SimpleGraph.fromRel fun u v : Quotient V ⊕ Quotient R =>
    ∃ a, a ∈ Set.univ ∧ u = Sum.inl (Quotient.mk V a) ∧ v = Sum.inr (Quotient.mk R a)
  have hadj : ∀ a, G.Adj (Sum.inl (Quotient.mk V a)) (Sum.inr (Quotient.mk R a)) := fun a =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, Or.inl ⟨a, trivial, rfl, rfl⟩⟩
  -- a step of the face passes the vertex of the next dart
  have hstep : ∀ y, G.Adj (Sum.inl (Quotient.mk V (σ y))) (Sum.inr (Quotient.mk R y)) := by
    intro y
    have h₁ : V (σ y) (τ y) := by
      refine (h.sameCycle_apply y).trans ?_
      have : (σ₀ * τ) (τ y) = σ₀ y := by rw [mul_apply, hτ]
      rw [← this]
      exact sameCycle_apply_left.2 .rfl
    have h₂ : R y (τ y) := (le_sup_right : SameCycle.setoid τ ≤ R) (sameCycle_apply_right.2 .rfl)
    have := hadj (τ y)
    rwa [← Quotient.sound h₁, ← Quotient.sound h₂] at this
  by_contra hne
  -- the rest of the face avoids that vertex
  have hwalk : ∀ k : ℕ, (∀ i, 1 ≤ i → i ≤ k → (σ ^ i) (σ x) ≠ σ x) → ∀ z, (σ ^ k) (σ x) = z →
      ∃ w : G.Walk (Sum.inr (Quotient.mk R (σ x))) (Sum.inr (Quotient.mk R z)),
        Sum.inl (Quotient.mk V (σ x)) ∉ w.support := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      obtain rfl : σ x = z := hz
      exact ⟨.nil, by simp⟩
    | succ k ih =>
      rintro hk z hz
      obtain ⟨w, hw⟩ := ih (fun i h₁ h₂ => hk i h₁ (by omega)) _ rfl
      have hc : σ.SameCycle (σ x) z := ⟨(k + 1 : ℕ), by rw [zpow_natCast, hz]⟩
      have hlast : Quotient.mk V (σ x) ≠ Quotient.mk V z := fun e =>
        hk (k + 1) (by omega) le_rfl (hz.trans (hp _ _ hc
          (h.vertices.ge ⟨Quotient.exact e, (le_sup_left : _ ≤ mapPieces σ τ) hc⟩)).symm)
      have hz' : σ ((σ ^ k) (σ x)) = z := by rw [← hz, pow_succ', mul_apply]
      have hadj' := hstep ((σ ^ k) (σ x))
      rw [hz'] at hadj'
      refine ⟨w.append (.cons hadj'.symm (.cons (hadj z) .nil)), ?_⟩
      rw [SimpleGraph.Walk.mem_support_append_iff]
      simpa [hw] using hlast
  have hex : ∃ n : ℕ, (σ ^ n) (σ x) = x :=
    (sameCycle_apply_left.2 .rfl : σ.SameCycle (σ x) x).exists_nat_pow_eq
  classical
  obtain ⟨w, hw⟩ := hwalk (Nat.find hex) (fun i h₁ h₂ e => by
    refine Nat.find_min hex (m := i - 1) (by omega) (σ.injective ?_)
    rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel h₁, e]) _ (Nat.find_spec hex)
  exact hne (Quotient.exact (Sum.inr_injective
    (eq_of_isAcyclic_of_notMem_support hG (hadj _) (hstep x) w hw)).symm)

/-- **Prime maps cut from one map have one face walk.** -/
theorem IsPrimeWalk.eq [Finite S] (hτ : ∀ x, τ (τ x) = x) (h : IsCutFrom σ₀ τ σ)
    (hp : IsPrimeWalk τ σ) (h' : IsCutFrom σ₀ τ σ') (hp' : IsPrimeWalk τ σ') : σ = σ' := by
  have hR : mapPieces σ τ = mapPieces σ' τ :=
    le_antisymm (hp.mapPieces_le hτ h h') (hp'.mapPieces_le hτ h' h)
  have hF : SameCycle.setoid σ = SameCycle.setoid σ' := by rw [h.faces, h'.faces, hR]
  refine Equiv.ext fun x => ?_
  have hc : σ.SameCycle (σ x) (σ' x) :=
    (sameCycle_apply_left.2 .rfl).trans (hF.ge (sameCycle_apply_right.2 .rfl : σ'.SameCycle x _))
  exact hp _ _ hc (h.vertices.ge
    ⟨(h.sameCycle_apply x).trans (h'.sameCycle_apply x).symm, (le_sup_left : _ ≤ mapPieces σ τ) hc⟩)

/-- Cutting comes to an end. -/
theorem exists_isPrimeWalk [Finite S] [DecidableEq S] (σ : Perm S) :
    ∃ σ', ReflTransGen (IsPrimeCut τ) σ σ' ∧ IsPrimeWalk τ σ' := by
  have hle : ∀ π : Perm S, Nat.card (Quotient (SameCycle.setoid π)) ≤ Nat.card S := fun π =>
    Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  induction hn : Nat.card S - Nat.card (Quotient (SameCycle.setoid σ)) using
    Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  subst hn
  by_cases hσ : IsPrimeWalk τ σ
  · exact ⟨σ, .refl, hσ⟩
  obtain ⟨p, q, hpq, hν, hne⟩ : ∃ p q, σ.SameCycle p q ∧ (σ * τ).SameCycle p q ∧ p ≠ q := by
    simpa [IsPrimeWalk] using hσ
  have := card_cycles_swap_mul_of_sameCycle σ hpq hne
  obtain ⟨σ', h₁, h₂⟩ := ih _ (by have := hle (swap p q * σ); omega) (swap p q * σ) rfl
  exact ⟨σ', .head ⟨p, q, hne, hpq, hν, rfl⟩ h₁, h₂⟩

/-- **The prime face walk exists and is unique**: a map of genus zero that is cut as long as
possible ends up with one face walk, whatever cuts are made. -/
theorem existsUnique_primeWalk [Finite S] [DecidableEq S]
    (h : CombinatorialMapB.IsGenusZero σ₀ τ) (hτ : ∀ x, τ (τ x) = x) :
    ∃! σ, ReflTransGen (IsPrimeCut τ) σ₀ σ ∧ IsPrimeWalk τ σ := by
  obtain ⟨σ, h₁, h₂⟩ := exists_isPrimeWalk (τ := τ) σ₀
  exact ⟨σ, ⟨h₁, h₂⟩, fun σ' h' => h'.2.eq hτ (.of_reflTransGen h h'.1) (.of_reflTransGen h h₁) h₂⟩

end FurtherTheory
