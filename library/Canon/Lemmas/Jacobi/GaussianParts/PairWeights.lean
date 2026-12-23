import Canon.Lemmas.Jacobi.GaussianParts.Glued

/-!
# Weights of pairings

The weight of a pairing does not depend on the names of the legs, and summing over a pairing
followed by a pairing of the legs that it leaves free is summing over one pairing with the sum of
the weights.

## Main results

* `Jacobi.GaussianParts.pairWeight_congr`: renaming the legs.
* `Jacobi.GaussianParts.sum_joinPairs`: two stages.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

variable {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- A pair of an involution consists of two different legs that it exchanges. -/
theorem mk_mem_movedPairs_iff (m : LegPairs L) (a b : L) :
    s(a, b) ∈ movedPairs m.1 ↔ m.1 a = b ∧ a ≠ b := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    rw [Finset.mem_filter] at hl
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, hl.2.symm⟩
    · exact ⟨m.2 _, hl.2⟩
  · rintro ⟨rfl, h⟩
    exact mk_mem_movedPairs h.symm

/-- An involution that has the same pairs is the same involution. -/
theorem legPairs_ext_of_movedPairs {m m' : LegPairs L}
    (h : movedPairs m.1 = movedPairs m'.1) : m = m' :=
  Subtype.ext <| funext fun l => by
    by_cases hl : m.1 l = l
    · by_contra hne
      have hne' : m'.1 l ≠ l := fun e => hne (hl.trans e.symm)
      exact hne' (((mk_mem_movedPairs_iff m l _).mp
        (h.symm ▸ mk_mem_movedPairs hne')).1.symm.trans hl)
    · exact ((mk_mem_movedPairs_iff m' l _).mp (h ▸ mk_mem_movedPairs hl)).1.symm

/-- The pairs of the image of an involution under a renaming of the legs. -/
theorem movedPairs_congr (g : L ≃ M) (m : LegPairs L) (m' : LegPairs M)
    (h : ∀ l, m'.1 (g l) = g (m.1 l)) :
    movedPairs m'.1 = (movedPairs m.1).image (Sym2.map g) := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    obtain ⟨a, rfl⟩ := g.surjective a
    obtain ⟨b, rfl⟩ := g.surjective b
    rw [mk_mem_movedPairs_iff, h, ← Sym2.map_mk, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, (mk_mem_movedPairs_iff m a b).mpr ⟨g.injective h1, fun e => h2 (congrArg g e)⟩,
        rfl⟩
    · rintro ⟨z, hz, hzab⟩
      rw [(Sym2.map.injective g.injective) hzab, mk_mem_movedPairs_iff] at hz
      exact ⟨congrArg g hz.1, fun e => hz.2 (g.injective e)⟩

/-- Renaming the legs does not change the weight. -/
theorem pairWeight_congr {k : Type*} [CommMonoid k] (g : L ≃ M) (w : Sym2 L → k)
    (w' : Sym2 M → k) (hw : ∀ z, w' (Sym2.map g z) = w z) (m : LegPairs L) (m' : LegPairs M)
    (h : ∀ l, m'.1 (g l) = g (m.1 l)) : pairWeight w' m'.1 = pairWeight w m.1 := by
  rw [pairWeight, movedPairs_congr g m m' h,
    Finset.prod_image fun a _ b _ e => Sym2.map.injective g.injective e]
  exact Finset.prod_congr rfl fun z _ => hw z

/-- The pairs of two stages. -/
theorem movedPairs_joinPairs (m₁ : LegPairs L) (m₂ : LegPairs {l : L // m₁.1 l = l}) :
    movedPairs (joinPairs m₁ m₂).1 =
      movedPairs m₁.1 ∪ (movedPairs m₂.1).image (Sym2.map Subtype.val) := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mk_mem_movedPairs_iff, Finset.mem_union, mk_mem_movedPairs_iff, Finset.mem_image]
    constructor
    · rintro ⟨hab, hne⟩
      by_cases ha : m₁.1 a = a
      · obtain ⟨x, rfl⟩ : ∃ x : {l : L // m₁.1 l = l}, x.1 = a := ⟨⟨a, ha⟩, rfl⟩
        rw [joinPairs_of_fixed] at hab
        subst hab
        exact Or.inr ⟨s(x, m₂.1 x), (mk_mem_movedPairs_iff m₂ x _).mpr
          ⟨rfl, fun e => hne (congrArg Subtype.val e)⟩, rfl⟩
      · rw [joinPairs_of_ne m₁ m₂ ha] at hab
        exact Or.inl ⟨hab, hne⟩
    · rintro (⟨hab, hne⟩ | ⟨z, hz, hzab⟩)
      · exact ⟨(joinPairs_of_ne m₁ m₂ (hab.trans_ne hne.symm)).trans hab, hne⟩
      · induction z using Sym2.ind with
        | _ x y =>
          obtain ⟨hxy, hne⟩ := (mk_mem_movedPairs_iff m₂ x y).mp hz
          rw [Sym2.map_mk] at hzab
          have h1 : (joinPairs m₁ m₂).1 x.1 = y.1 := by rw [joinPairs_of_fixed, hxy]
          have h2 : x.1 ≠ y.1 := fun e => hne (Subtype.ext e)
          rcases Sym2.eq_iff.mp hzab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h1, h2⟩
          · exact ⟨by rw [← h1, (joinPairs m₁ m₂).2], h2.symm⟩

/-- The pairs of the two stages are different. -/
theorem disjoint_movedPairs_joinPairs (m₁ : LegPairs L) (m₂ : LegPairs {l : L // m₁.1 l = l}) :
    Disjoint (movedPairs m₁.1) ((movedPairs m₂.1).image (Sym2.map Subtype.val)) :=
  Finset.disjoint_left.mpr fun z hz hz' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    induction y using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, mk_mem_movedPairs_iff] at hz
      exact hz.2 ((x.2).symm.trans hz.1)

open Classical in
/-- The first stage cut out of a pairing by some of its pairs. -/
def firstPairs (u : LegPairs L) (t : Finset (Sym2 L)) : LegPairs L :=
  ⟨fun l => if s(l, u.1 l) ∈ t then u.1 l else l, fun l => by
    by_cases h : s(l, u.1 l) ∈ t
    · have h' : s(u.1 l, u.1 (u.1 l)) ∈ t := by rwa [u.2, Sym2.eq_swap]
      simp only [if_pos h]
      rw [if_pos h', u.2]
    · simp [h]⟩

omit [Fintype L] in
/-- The original pairing keeps the legs free in the chosen first pairs. -/
theorem firstPairs_apply_fixed (u : LegPairs L) (t : Finset (Sym2 L))
    {l : L} (h : (firstPairs u t).1 l = l) : (firstPairs u t).1 (u.1 l) = u.1 l := by
  classical
  simp only [firstPairs] at h ⊢
  split_ifs at h with hl
  · rw [h, if_pos hl]
    exact h
  · rw [if_neg (by rwa [u.2, Sym2.eq_swap])]

/-- The second stage that is left of a pairing. -/
def secondPairs (u : LegPairs L) (t : Finset (Sym2 L)) :
    LegPairs {l : L // (firstPairs u t).1 l = l} :=
  ⟨fun x => ⟨u.1 x.1, firstPairs_apply_fixed u t x.2⟩, fun x => Subtype.ext (u.2 x.1)⟩

omit [Fintype L] in
/-- A pairing is the join of its chosen first pairs and the rest. -/
theorem joinPairs_firstPairs (u : LegPairs L) (t : Finset (Sym2 L)) :
    joinPairs (firstPairs u t) (secondPairs u t) = u := by
  classical
  refine Subtype.ext (funext fun l => ?_)
  by_cases h : (firstPairs u t).1 l = l
  · rw [joinPairs_of_fixed (firstPairs u t) (secondPairs u t) ⟨l, h⟩]
    rfl
  · rw [joinPairs_of_ne _ _ h]
    simp only [firstPairs] at h ⊢
    split_ifs at h ⊢ with hl
    · rfl
    · exact absurd rfl h

/-- The first pairing moves exactly the chosen pairs. -/
theorem movedPairs_firstPairs (u : LegPairs L) {t : Finset (Sym2 L)}
    (ht : t ⊆ movedPairs u.1) : movedPairs (firstPairs u t).1 = t := by
  classical
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mk_mem_movedPairs_iff]
    constructor
    · rintro ⟨h, hne⟩
      simp only [firstPairs] at h
      split_ifs at h with ha
      · subst h
        exact ha
      · exact absurd h hne
    · intro hab
      obtain ⟨h1, h2⟩ := (mk_mem_movedPairs_iff u a b).mp (ht hab)
      refine ⟨?_, h2⟩
      simp only [firstPairs]
      rw [h1, if_pos hab]

/-- **Summing over two stages is summing over one pairing with the sum of the weights.** -/
theorem sum_joinPairs {k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
    (w₁ w₂ : Sym2 L → k) (F : LegPairs L → N) :
    ∑ m₁ : LegPairs L, pairWeight w₁ m₁.1 •
        ∑ m₂ : LegPairs {l : L // m₁.1 l = l},
          pairWeight (fun z => w₂ (Sym2.map Subtype.val z)) m₂.1 • F (joinPairs m₁ m₂) =
      ∑ u : LegPairs L, pairWeight (fun z => w₁ z + w₂ z) u.1 • F u := by
  classical
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  have hR : ∀ u : LegPairs L, pairWeight (fun z => w₁ z + w₂ z) u.1 • F u =
      ∑ t ∈ (movedPairs u.1).powerset,
        ((∏ z ∈ t, w₁ z) * ∏ z ∈ movedPairs u.1 \ t, w₂ z) • F u := fun u => by
    rw [pairWeight, Finset.prod_add, Finset.sum_smul]
  simp only [hR]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨joinPairs x.1 x.2, movedPairs x.1.1⟩) (fun x _ => ?_)
    (fun x _ y _ hxy => ?_) (fun y hy => ?_) fun x _ => ?_
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr
      ((movedPairs_joinPairs x.1 x.2).symm ▸ Finset.subset_union_left)⟩
  · obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
    obtain rfl : x₁ = y₁ := legPairs_ext_of_movedPairs hxy.2
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun z => Subtype.ext ?_)))
    rw [← joinPairs_of_fixed x₁ x₂ z, hxy.1, joinPairs_of_fixed]
  · obtain ⟨u, t⟩ := y
    rw [Finset.mem_sigma, Finset.mem_powerset] at hy
    exact ⟨⟨firstPairs u t, secondPairs u t⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Sigma.ext (joinPairs_firstPairs u t) (heq_of_eq (movedPairs_firstPairs u hy.2))⟩
  · rw [pairWeight, pairWeight, movedPairs_joinPairs,
      Finset.union_sdiff_cancel_left (disjoint_movedPairs_joinPairs x.1 x.2),
      Finset.prod_image fun a _ b _ e => Sym2.map.injective Subtype.val_injective e]

end GaussianParts

end Jacobi

end
