/-
The algebra of the twisted surgery triangle on the levels of a flavour.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.KnotFloer.SurgeryFormula.TriangularComparison
import Mathlib.Data.Fintype.Order

/-!
# The algebra of the twisted surgery triangle

In the twisted surgery triangle the generators of the middle diagram are copies of those of the
first diagram and of the labelled generators `Q` of the third.  The counts of triangles with each
multiplicity at the basepoint give a first map, a second one to the labelled complex and, by
associativity, a null homotopy of their composite.  Where the multiplicity is zero the two maps
lead each generator to its copy and otherwise lower a weight, which may stay equal only from the
first kind of copies towards the second.  The identities
are asked in a set `D` of multiplicities only.  Then on every interval of levels bounded below
whose differences lie in `D`, so for the kernel of a power of `U` once they hold below that
power and for `+` when they hold throughout, the first map and the
homotopy give a map to the mapping cone of the second that is bijective on homology and keeps the
relative grading when the second map is homogeneous (Ozsváth and Szabó, Theorem 3.1, by the
ordering of generators instead of counts of quadrilaterals).

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedTriangle`: the hypotheses on the counts.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedTriangle.nonempty_linearEquiv`: the homology of the first
  complex is that of the cone.
* `KnotFloer.SurgeryFormula.IsTwistedTriangle.hasRelativelyGradedEquiv`: with relative gradings.
-/

noncomputable section

open scoped Polynomial
open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord {G : Type*} {L : Set ℤ} (v : G × L →₀ ZMod 2) (x : G) (k : L) :
    lowerLevel (ZMod 2) G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

variable {G₁ G₂ Q : Type*} {P : Type*} [LinearOrder P]

/-- *The counts of a twisted surgery triangle*: differentials `c₁`, `c₂`, `cQ`, maps `f₁`, `f₂`
and a null homotopy `H` of their composite, by multiplicity, with their identities at the
multiplicities in `D`, a matching `g` of the middle
generators and a weight `A` of them along which all entries of multiplicity zero other than the
leading ones go down, or stay level where the kinds of copies decide. -/
structure IsTwistedTriangle (D : Set ℤ) (g : G₁ ⊕ Q ≃ G₂) (c₁ : G₁ → G₁ → ℤ → ZMod 2)
    (c₂ : G₂ → G₂ → ℤ → ZMod 2) (cQ : Q → Q → ℤ → ZMod 2) (f₁ : G₁ → G₂ → ℤ → ZMod 2)
    (f₂ : G₂ → Q → ℤ → ZMod 2) (H : G₁ → Q → ℤ → ZMod 2) (A : G₂ → P) : Prop where
  /-- The counts of the first differential vanish for negative multiplicities. -/
  neg₁ : ∀ x y n, n < 0 → c₁ x y n = 0
  /-- Those of the second differential. -/
  neg₂ : ∀ x y n, n < 0 → c₂ x y n = 0
  /-- Those of the labelled differential. -/
  negQ : ∀ x y n, n < 0 → cQ x y n = 0
  /-- Those of the first map. -/
  neg_first : ∀ x y n, n < 0 → f₁ x y n = 0
  /-- Those of the second map. -/
  neg_second : ∀ x y n, n < 0 → f₂ x y n = 0
  /-- Those of the homotopy. -/
  neg_null : ∀ x y n, n < 0 → H x y n = 0
  /-- The first differential squares to zero. -/
  sq₁ : ∀ x y n, n ∈ D → convolve c₁ c₁ x y n = 0
  /-- The second one does. -/
  sq₂ : ∀ x y n, n ∈ D → convolve c₂ c₂ x y n = 0
  /-- The labelled one does. -/
  sqQ : ∀ x y n, n ∈ D → convolve cQ cQ x y n = 0
  /-- The first map commutes with the differentials. -/
  comm_first : ∀ x y n, n ∈ D → convolve c₁ f₁ x y n = convolve f₁ c₂ x y n
  /-- The second one does. -/
  comm_second : ∀ x y n, n ∈ D → convolve c₂ f₂ x y n = convolve f₂ cQ x y n
  /-- The composite of the two maps is null homotopic by `H`. -/
  null : ∀ x q n, n ∈ D → convolve f₁ f₂ x q n = convolve c₁ H x q n + convolve H cQ x q n
  /-- The first map leads to the copy. -/
  lead_first : ∀ x, f₁ x (g (Sum.inl x)) 0 = 1
  /-- Its other entries of multiplicity zero at copies of the first kind go down. -/
  lower_first : ∀ x x', x' ≠ x → f₁ x (g (Sum.inl x')) 0 ≠ 0 →
    A (g (Sum.inl x')) < A (g (Sum.inl x))
  /-- Those at copies of the second kind do not go up. -/
  first_le : ∀ x q, f₁ x (g (Sum.inr q)) 0 ≠ 0 → A (g (Sum.inr q)) ≤ A (g (Sum.inl x))
  /-- The second map leads back from the copy. -/
  lead_second : ∀ q, f₂ (g (Sum.inr q)) q 0 = 1
  /-- Its other entries at the copies go down. -/
  lower_second : ∀ q q', q' ≠ q → f₂ (g (Sum.inr q)) q' 0 ≠ 0 →
    A (g (Sum.inr q')) < A (g (Sum.inr q))
  /-- The differential goes down from the second kind of copies to the first. -/
  lower_middle : ∀ q x, c₂ (g (Sum.inr q)) (g (Sum.inl x)) 0 ≠ 0 →
    A (g (Sum.inl x)) < A (g (Sum.inr q))
  /-- It does not go up among those of the second kind. -/
  middle_le : ∀ q q', c₂ (g (Sum.inr q)) (g (Sum.inr q')) 0 ≠ 0 →
    A (g (Sum.inr q')) ≤ A (g (Sum.inr q))
  /-- The homotopy does not go up. -/
  null_le : ∀ x q, H x q 0 ≠ 0 → A (g (Sum.inr q)) ≤ A (g (Sum.inl x))

variable {L : Set ℤ} [L.OrdConnected]

omit [LinearOrder P] in
/-- On an interval of levels, maps given by counts that vanish for negative multiplicities commute
with `U`. -/
theorem lowerLevel_levelMap_of_ordConnected {G G' : Type*} [Finite G'] (hL : BddBelow L)
    {c : G → G' → ℤ → ZMod 2} (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    lowerLevel (ZMod 2) G' L ∘ₗ levelMap c L = levelMap c L ∘ₗ lowerLevel (ZMod 2) G L := by
  classical
  have hfin := isSummable_of_bddBelow hneg hL
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  have hR : levelMap c L (lowerLevel (ZMod 2) G L (single (x, i) r)) (y, k) =
      if (i : ℤ) - 1 ∈ L then r * c x y ((i : ℤ) - 1 - k) else 0 := by
    simp only [lowerLevel, linearCombination_single]
    split_ifs with h
    · rw [smul_single, smul_eq_mul, mul_one, levelMap_single_apply hfin]
    · simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hR, lowerLevel_coord]
  by_cases hk : (k : ℤ) ≤ (i : ℤ) - 1
  · have h₁ : (i : ℤ) - 1 ∈ L := Set.OrdConnected.out ‹_› k.2 i.2 ⟨hk, by omega⟩
    have h₂ : (k : ℤ) + 1 ∈ L := Set.OrdConnected.out ‹_› k.2 i.2 ⟨by omega, by omega⟩
    rw [dif_pos h₂, if_pos h₁, levelMap_single_apply hfin]
    congr 2
    show (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k
    ring
  · have hn : (i : ℤ) - 1 - k < 0 := by omega
    rw [hneg x y _ hn, mul_zero, ite_self]
    split_ifs with h₂
    · rw [levelMap_single_apply hfin, hneg x y _ (by simp only; omega), mul_zero]
    · rfl

omit [LinearOrder P] in
/-- The composite of two maps given by counts, on an interval of levels bounded below. -/
theorem levelMap_comp_of_bddBelow {G G' G'' : Type*} [Finite G'] [Finite G''] (hL : BddBelow L)
    {c : G → G' → ℤ → ZMod 2} {d : G' → G'' → ℤ → ZMod 2} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hd : ∀ x y n, n < 0 → d x y n = 0) :
    levelMap d L ∘ₗ levelMap c L = levelMap (convolve c d) L :=
  levelMap_comp hc hd (isSummable_of_bddBelow hc hL) (isSummable_of_bddBelow hd hL)
    (isSummable_of_bddBelow (fun x z n hn => finsum_eq_zero_of_forall_eq_zero fun y => by
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]) hL)

omit [LinearOrder P] [L.OrdConnected] in
/-- On levels, maps given by counts depend only on the multiplicities at differences of levels. -/
theorem levelMap_congr {G G' : Type*} {D : Set ℤ} (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D)
    {c c' : G → G' → ℤ → ZMod 2} (h : ∀ x y n, n ∈ D → c x y n = c' x y n) :
    levelMap c L = levelMap c' L := by
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  have h' : ∀ (q : G' × L), c x q.1 ((i : ℤ) - q.2) = c' x q.1 ((i : ℤ) - q.2) := fun q =>
    h x q.1 _ (hD i i.2 q.2 q.2.2)
  simp only [levelMap, linearCombination_single, h']

omit [LinearOrder P] [L.OrdConnected] in
/-- A chain of levels with an ordering of the generators is ordered well, levels first. -/
theorem wellFounded_lt_of_levels {Z W : Type*} [Finite Z] [Preorder W] (hL : BddBelow L)
    (v : Z → W) :
    WellFounded fun a b : Z × L =>
      toLex ((a.2 : ℤ), v a.1) < toLex ((b.2 : ℤ), v b.1) := by
  obtain ⟨m, hm⟩ := hL
  have : IsTrans Z (fun a b => v a < v b) := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl (fun a b : Z => v a < v b) := ⟨fun _ => lt_irrefl _⟩
  have hwf : WellFounded fun a b : Z => v a < v b := Finite.wellFounded_of_trans_of_irrefl _
  refine Subrelation.wf (fun {a b} h => ?_)
    (InvImage.wf (fun p : Z × L => (((p.2 : ℤ) - m).toNat, p.1))
      (Nat.lt_wfRel.wf.prod_lex hwf))
  have ha := hm a.2.2
  have hb := hm b.2.2
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ (show ((a.2 : ℤ) - m).toNat < ((b.2 : ℤ) - m).toNat by omega)
  · show Prod.Lex _ _ (((a.2 : ℤ) - m).toNat, a.1) (((b.2 : ℤ) - m).toNat, b.1)
    rw [show (a.2 : ℤ) = b.2 from h]
    exact Prod.Lex.right _ h'

omit [LinearOrder P] [L.OrdConnected] in
/-- On levels that count twice `U` has degree `-2`. -/
theorem lowerLevel_isHomogeneous {G : Type*} (gr : G → ℤ) :
    IsHomogeneous (fun p : G × L => gr p.1 + 2 * (p.2 : ℤ))
      (fun p : G × L => gr p.1 + 2 * (p.2 : ℤ)) (-2) (lowerLevel (ZMod 2) G L) := by
  intro p p' hp
  classical
  simp only [lowerLevel, linearCombination_single, one_smul] at hp
  split_ifs at hp with hi
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
    simp only
    ring
  · simp at hp

/-- An entry of a map given by counts outside a set vanishes, so it is supported there. -/
theorem mem_supported_of_entries {Z : Type*} {v : Z →₀ ZMod 2} {S : Set Z}
    (h : ∀ z, v z ≠ 0 → z ∈ S) : v ∈ supported (ZMod 2) (ZMod 2) S :=
  (mem_supported _ v).2 fun z hz => h z (mem_support_iff.1 (Finset.mem_coe.1 hz))

omit [LinearOrder P] in
/-- The differential of a cone squares to zero on the levels when the counts do at the
multiplicities that occur. -/
theorem coneDifferential_sq_of_convolve {G G' : Type*} [Finite G] [Finite G'] {D : Set ℤ}
    (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hsq : ∀ x y n, n ∈ D → convolve c c x y n = 0)
    (hsq' : ∀ x y n, n ∈ D → convolve c' c' x y n = 0)
    (hcomm : ∀ x y n, n ∈ D → convolve c f x y n = convolve f c' x y n) :
    levelDifferential (coneCoeff c c' f) L ∘ₗ levelDifferential (coneCoeff c c' f) L = 0 := by
  refine LinearMap.ext fun u => ?_
  refine cone_sq (isSummable_of_bddBelow hc hL) (isSummable_of_bddBelow hc' hL)
    (isSummable_of_bddBelow hf hL) (fun v => ?_) (fun v => ?_) (fun v => ?_) u
  · rw [← LinearMap.comp_apply, levelMap_comp_of_bddBelow hL hc hc,
      levelMap_congr hD (c' := 0) hsq]
    simp [levelMap, linearCombination_apply]
  · rw [← LinearMap.comp_apply, levelMap_comp_of_bddBelow hL hc' hc',
      levelMap_congr hD (c' := 0) hsq']
    simp [levelMap, linearCombination_apply]
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      levelMap_comp_of_bddBelow hL hf hc', levelMap_comp_of_bddBelow hL hc hf,
      levelMap_congr hD hcomm]

namespace IsTwistedTriangle

variable {g : G₁ ⊕ Q ≃ G₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {cQ : Q → Q → ℤ → ZMod 2} {f₁ : G₁ → G₂ → ℤ → ZMod 2} {f₂ : G₂ → Q → ℤ → ZMod 2}
  {H : G₁ → Q → ℤ → ZMod 2} {A : G₂ → P} {D : Set ℤ}

/-- The counts of the map to the cone: the first map and the homotopy. -/
def comparison (f₁ : G₁ → G₂ → ℤ → ZMod 2) (H : G₁ → Q → ℤ → ZMod 2) :
    G₁ → G₂ ⊕ Q → ℤ → ZMod 2 :=
  fun x => Sum.elim (f₁ x) (H x)

/-- The generators on levels of the cone: copies of those of the first complex, the middle copies
of the labelled ones and these themselves. -/
def coneMatching (g : G₁ ⊕ Q ≃ G₂) (L : Set ℤ) :
    (G₁ × L) ⊕ ((Q × L) ⊕ (Q × L)) ≃ (G₂ ⊕ Q) × L where
  toFun := Sum.elim (fun p => (Sum.inl (g (Sum.inl p.1)), p.2))
    (Sum.elim (fun p => (Sum.inl (g (Sum.inr p.1)), p.2)) fun p => (Sum.inr p.1, p.2))
  invFun p := Sum.elim
    (fun y => Sum.elim (fun x => Sum.inl (x, p.2)) (fun q => Sum.inr (Sum.inl (q, p.2))) (g.symm y))
    (fun q => Sum.inr (Sum.inr (q, p.2))) p.1
  left_inv := by rintro (p | p | p) <;> simp
  right_inv := by
    rintro ⟨y | q, i⟩
    · obtain ⟨x | q, rfl⟩ := g.surjective y <;> simp
    · simp

/-- The kind of a generator of the cone, breaking the ties of the weight. -/
def coneKind (g : G₁ ⊕ Q ≃ G₂) : G₂ ⊕ Q → ℕ :=
  Sum.elim (fun y => Sum.elim (fun _ => 2) (fun _ => 0) (g.symm y)) fun _ => 1

/-- The weight of a generator of the cone, with its kind. -/
def coneWeight (g : G₁ ⊕ Q ≃ G₂) (A : G₂ → P) (z : G₂ ⊕ Q) : P ×ₗ ℕ :=
  toLex (Sum.elim A (fun q => A (g (Sum.inr q))) z, coneKind g z)

variable (h : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A)
include h

theorem comparison_neg : ∀ x z n, n < 0 → comparison f₁ H x z n = 0 := by
  rintro x (y | q) n hn
  exacts [h.neg_first x y n hn, h.neg_null x q n hn]

variable [Finite G₁] [Finite G₂] [Finite Q]

omit [Finite G₁] in
/-- The differential of the cone squares to zero. -/
theorem cone_differential_sq (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) :
    levelDifferential (coneCoeff c₂ cQ f₂) L ∘ₗ levelDifferential (coneCoeff c₂ cQ f₂) L = 0 :=
  coneDifferential_sq_of_convolve hL hD h.neg₂ h.negQ h.neg_second h.sq₂ h.sqQ h.comm_second

/-- The map to the cone is a chain map. -/
theorem comparison_comm (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) :
    levelMap (comparison f₁ H) L ∘ₗ levelDifferential c₁ L =
      levelDifferential (coneCoeff c₂ cQ f₂) L ∘ₗ levelMap (comparison f₁ H) L := by
  change levelMap (comparison f₁ H) L ∘ₗ levelMap c₁ L =
    levelMap (coneCoeff c₂ cQ f₂) L ∘ₗ levelMap (comparison f₁ H) L
  rw [levelMap_comp_of_bddBelow hL h.neg₁ h.comparison_neg,
    levelMap_comp_of_bddBelow hL h.comparison_neg
      (coneCoeff_neg h.neg₂ h.negQ h.neg_second)]
  refine levelMap_congr hD fun x z n hn => ?_
  have := Fintype.ofFinite G₁
  have := Fintype.ofFinite G₂
  have := Fintype.ofFinite Q
  have hnull := fun q => h.null x q n hn
  have hfirst := fun y => h.comm_first x y n hn
  simp only [convolve, finsum_eq_sum_of_fintype] at hnull hfirst ⊢
  rw [Fintype.sum_sum_type]
  rcases z with y | q
  · simp only [comparison, coneCoeff, Sum.elim_inl, Sum.elim_inr, mul_zero, mul_neg,
      Finset.sum_const_zero, add_zero, hfirst y]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      (ZModModule.neg_eq_self _).symm
  · simp only [comparison, coneCoeff, Sum.elim_inl, Sum.elim_inr, hnull q, add_assoc,
      ZModModule.add_self, add_zero]

omit [Finite G₁] [Finite G₂] [Finite Q] in
/-- On an entry of multiplicity zero of the map, other than the leading one, the weight goes
down. -/
theorem comparison_lower {x : G₁} {z : G₂ ⊕ Q} (hne : z ≠ Sum.inl (g (Sum.inl x)))
    (hz : comparison f₁ H x z 0 ≠ 0) :
    coneWeight g A z < coneWeight g A (Sum.inl (g (Sum.inl x))) := by
  rcases z with y | q
  · obtain ⟨x' | q, rfl⟩ := g.surjective y
    · exact Prod.Lex.toLex_lt_toLex.2
        (Or.inl (h.lower_first x x' (fun e => hne (by rw [e])) hz))
    · rcases (h.first_le x q hz).lt_or_eq with hlt | heq
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq, by simp [coneKind]⟩)
  · rcases (h.null_le x q hz).lt_or_eq with hlt | heq
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq, by simp [coneKind]⟩)

omit [Finite G₁] [Finite G₂] [Finite Q] in
/-- On an entry of multiplicity zero of the cone at a middle copy of a labelled generator, other
than the leading one, the weight stays below that of the labelled generator. -/
theorem cone_lower {q : Q} {z : G₂ ⊕ Q} (hne : z ≠ Sum.inr q)
    (hz : coneCoeff c₂ cQ f₂ (Sum.inl (g (Sum.inr q))) z 0 ≠ 0) :
    coneWeight g A z < coneWeight g A (Sum.inr q) := by
  rcases z with y | q'
  · simp only [coneCoeff, ne_eq, neg_eq_zero] at hz
    obtain ⟨x | q', rfl⟩ := g.surjective y
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (h.lower_middle q x hz))
    · rcases (h.middle_le q q' hz).lt_or_eq with hlt | heq
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq, by simp [coneKind]⟩)
  · exact Prod.Lex.toLex_lt_toLex.2
      (Or.inl (h.lower_second q q' (fun e => hne (congrArg _ e)) hz))

omit [L.OrdConnected] [Finite G₁] in
/-- The map to the cone is triangular, levels first. -/
theorem comparison_triangular (hL : BddBelow L) :
    (∀ b : G₁ × L, levelMap (comparison f₁ H) L (single b 1) -
        single (coneMatching g L (Sum.inl b)) 1 ∈
      supported (ZMod 2) (ZMod 2) {p : (G₂ ⊕ Q) × L |
        toLex ((p.2 : ℤ), coneWeight g A p.1) <
          toLex ((b.2 : ℤ), coneWeight g A (Sum.inl (g (Sum.inl b.1))))}) ∧
    ∀ q : Q × L, levelDifferential (coneCoeff c₂ cQ f₂) L
        (single (coneMatching g L (Sum.inr (Sum.inl q))) 1) -
        single (coneMatching g L (Sum.inr (Sum.inr q))) 1 ∈
      supported (ZMod 2) (ZMod 2) {p : (G₂ ⊕ Q) × L |
        toLex ((p.2 : ℤ), coneWeight g A p.1) <
          toLex ((q.2 : ℤ), coneWeight g A (Sum.inr q.1))} := by
  classical
  have hnegC := coneCoeff_neg h.neg₂ h.negQ h.neg_second
  constructor
  · rintro ⟨x, i⟩
    refine mem_supported_of_entries fun ⟨z, k⟩ hp => ?_
    rw [Finsupp.sub_apply, levelMap_single_apply (isSummable_of_bddBelow h.comparison_neg hL),
      one_mul] at hp
    simp only [coneMatching, Equiv.coe_fn_mk, Sum.elim_inl, single_apply, Prod.mk.injEq] at hp
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases lt_trichotomy (k : ℤ) i with hk | hk | hk
    · exact Or.inl hk
    · obtain rfl : k = i := Subtype.ext hk
      refine Or.inr ⟨rfl, ?_⟩
      rw [sub_self] at hp
      by_cases hz : z = Sum.inl (g (Sum.inl x))
      · subst hz
        simp [comparison, h.lead_first] at hp
      · exact h.comparison_lower hz (by simpa [Ne.symm hz] using hp)
    · rw [h.comparison_neg _ _ _ (by omega), if_neg fun e => by
        simp only [e.2] at hk; exact lt_irrefl _ hk, sub_zero] at hp
      exact absurd rfl hp
  · rintro ⟨q, i⟩
    refine mem_supported_of_entries fun ⟨z, k⟩ hp => ?_
    rw [Finsupp.sub_apply, show levelDifferential (coneCoeff c₂ cQ f₂) L =
        levelMap (coneCoeff c₂ cQ f₂) L from rfl] at hp
    simp only [coneMatching, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] at hp
    rw [levelMap_single_apply (isSummable_of_bddBelow hnegC hL), one_mul] at hp
    simp only [single_apply, Prod.mk.injEq] at hp
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases lt_trichotomy (k : ℤ) i with hk | hk | hk
    · exact Or.inl hk
    · obtain rfl : k = i := Subtype.ext hk
      refine Or.inr ⟨rfl, ?_⟩
      rw [sub_self] at hp
      by_cases hz : z = Sum.inr q
      · subst hz
        simp [coneCoeff, h.lead_second] at hp
      · exact h.cone_lower hz (by simpa [Ne.symm hz] using hp)
    · rw [hnegC _ _ _ (by omega), if_neg fun e => by
        simp only [e.2] at hk; exact lt_irrefl _ hk, sub_zero] at hp
      exact absurd rfl hp

/-- **The twisted surgery triangle.**  On an interval of levels bounded below the homology of the
first complex is that of the cone of the second map, over the polynomials. -/
theorem nonempty_linearEquiv (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D) :
    Nonempty (levelHomology c₁ L ≃ₗ[(ZMod 2)[X]] levelHomology (coneCoeff c₂ cQ f₂) L) := by
  obtain ⟨hf, hq⟩ := h.comparison_triangular hL
  have hwf : WellFounded fun a b : (G₂ ⊕ Q) × L =>
      toLex ((a.2 : ℤ), coneWeight g A a.1) < toLex ((b.2 : ℤ), coneWeight g A b.1) :=
    wellFounded_lt_of_levels hL _
  obtain ⟨hinj, hsurj⟩ := quasiIso_of_triangular
    (w := fun p : (G₂ ⊕ Q) × L => toLex ((p.2 : ℤ), coneWeight g A p.1)) (coneMatching g L)
    (d := levelDifferential c₁ L) _ hwf (h.cone_differential_sq hL hD)
    (fun v => LinearMap.congr_fun (h.comparison_comm hL hD) v) hf hq
  obtain ⟨Φ, -⟩ := exists_linearEquiv_of_quasiIso (U := lowerLevel (ZMod 2) G₁ L)
    (U' := lowerLevel (ZMod 2) (G₂ ⊕ Q) L)
    (lowerLevel_levelMap_of_ordConnected hL h.neg₁)
    (lowerLevel_levelMap_of_ordConnected hL (coneCoeff_neg h.neg₂ h.negQ h.neg_second))
    (levelMap (comparison f₁ H) L) (fun v => LinearMap.congr_fun (h.comparison_comm hL hD) v)
    (fun v => LinearMap.congr_fun
      (lowerLevel_levelMap_of_ordConnected hL h.comparison_neg).symm v) hinj hsurj
  exact ⟨Φ⟩

/-- **The twisted surgery triangle with gradings.**  If the differentials on the levels are
homogeneous of degree `-1`, the levels counting twice, and the copies have one shift of degree,
then the isomorphism keeps the relative grading. -/
theorem hasRelativelyGradedEquiv (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D)
    (gr : G₁ → ℤ) (gr' : G₂ ⊕ Q → ℤ) (c : ℤ)
    (hgr : ∀ x y, ∀ i ∈ L, ∀ j ∈ L, c₁ x y (i - j) ≠ 0 → gr y + 2 * j = gr x + 2 * i - 1)
    (hgr' : ∀ x y, ∀ i ∈ L, ∀ j ∈ L, coneCoeff c₂ cQ f₂ x y (i - j) ≠ 0 →
      gr' y + 2 * j = gr' x + 2 * i - 1)
    (hlead : ∀ x, gr' (Sum.inl (g (Sum.inl x))) = gr x + c) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G₁ L) (levelDifferential c₁ L)
        fun p => gr p.1 + 2 * (p.2 : ℤ))
      (homologyPiece (lowerLevel (ZMod 2) (G₂ ⊕ Q) L)
        (levelDifferential (coneCoeff c₂ cQ f₂) L) fun p => gr' p.1 + 2 * (p.2 : ℤ)) := by
  obtain ⟨hf, hq⟩ := h.comparison_triangular hL
  have hnegC := coneCoeff_neg h.neg₂ h.negQ h.neg_second
  refine hasRelativelyGradedEquiv_of_triangular
    (w := fun p : (G₂ ⊕ Q) × L => toLex ((p.2 : ℤ), coneWeight g A p.1)) (c := c)
    (coneMatching g L) (levelMap (comparison f₁ H) L) (wellFounded_lt_of_levels hL _)
    (h.cone_differential_sq hL hD) (lowerLevel_levelMap_of_ordConnected hL h.neg₁)
    (lowerLevel_levelMap_of_ordConnected hL hnegC) ?_ ?_ (lowerLevel_isHomogeneous gr)
    (lowerLevel_isHomogeneous gr')
    (h.comparison_comm hL hD) (lowerLevel_levelMap_of_ordConnected hL h.comparison_neg).symm
    (fun b => ?_) hf hq
  · rintro ⟨x, i⟩ ⟨y, j⟩ hp
    rw [mem_support_iff, show levelDifferential c₁ L = levelMap c₁ L from rfl,
      levelMap_single_apply (isSummable_of_bddBelow h.neg₁ hL), one_mul] at hp
    have := hgr x y i i.2 j j.2 hp
    simp only
    omega
  · rintro ⟨x, i⟩ ⟨y, j⟩ hp
    rw [mem_support_iff, show levelDifferential (coneCoeff c₂ cQ f₂) L =
      levelMap (coneCoeff c₂ cQ f₂) L from rfl,
      levelMap_single_apply (isSummable_of_bddBelow hnegC hL), one_mul] at hp
    have := hgr' x y i i.2 j j.2 hp
    simp only
    omega
  · simp only [coneMatching, Equiv.coe_fn_mk, Sum.elim_inl, hlead]
    ring

end IsTwistedTriangle

end KnotFloer.SurgeryFormula

end
