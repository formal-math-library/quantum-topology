/-
Counting surfaces with open and closed boundaries in chains.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.EvenPowers
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected

/-!
# Counting surfaces in chains

A property of oriented surfaces counts the surfaces that have it in the chains on a moduli space.
If it does not change in families, the count of a boundary is zero.  So the thinnest strips and
annuli are no boundary, nor are discs without outgoing boundaries, nor, for even powers of the
determinant lines, any surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_count`
* `FurtherNotions.OpenClosedModuli.boundary_ne_thin`
* `FurtherNotions.OpenClosedModuli.boundary_ne_of_even`
* `FurtherNotions.OpenClosedModuli.surfaceChain_ne_thin`
* `FurtherNotions.OpenClosedModuli.exists_boundary_ne_of_simplyConnected`
-/

open AlgebraicTopology CategoryTheory ChainFactorization Module Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions SurfaceChains PairOrientation
open FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily (inPoint outPoint)

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L}

/-- The count of the surfaces that have the property `P`.  Surfaces with the opposite orientation
count with the sign `(-1)^d`. -/
theorem exists_count (P : OrientedFamily α β 0 → Prop) (hP : ∀ x y, x.IsIso y → (P x ↔ P y))
    (hneg : ∀ x, P x → ¬ P ⟨x.1, -x.2⟩) :
    ∃ f : SurfaceChains (det K d α β) →ₗ[K] K,
      (∀ x, P x → f (surfaceChain (ofOriented x)) = 1) ∧
      (∀ x, ¬ P x → ¬ P ⟨x.1, -x.2⟩ → f (surfaceChain (ofOriented x)) = 0) ∧
      ((∀ x : OrientedFamily α β 1,
        P (x.comap (Fin.succAbove 0)) ↔ P (x.comap (Fin.succAbove 1))) →
          ∀ c, f (SurfaceChains.boundary (det K d α β) c) = 0) := by
  classical
  let s : OrientedFamily α β 0 → K := fun x =>
    if P x then 1 else if P ⟨x.1, -x.2⟩ then ((d.negOnePow : ℤ) : K) else 0
  have hs : ∀ x y, (P x ↔ P y) → (P ⟨x.1, -x.2⟩ ↔ P ⟨y.1, -y.2⟩) → s x = s y := fun x y h h' => by
    simp only [s, h, h']
  have hs' : ∀ x : OrientedFamily α β 0, s ⟨x.1, -x.2⟩ = ((d.negOnePow : ℤ) : K) * s x := by
    rintro ⟨X, o⟩
    by_cases h : P ⟨X, o⟩
    · simp [s, h, hneg _ h, PairOrientation.neg_neg]
    · by_cases h' : P ⟨X, -o⟩
      · simp only [s, h, h', if_true, if_false]
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      · simp [s, h, h', PairOrientation.neg_neg]
  obtain ⟨f, hf, h0⟩ := exists_functional (d := d) s
    (fun x y h => hs x y (hP x y h) (hP _ _ h.neg)) hs'
  refine ⟨f, fun x h => (hf x).trans (if_pos h), fun x h h' =>
    (hf x).trans ((if_neg h).trans (if_neg h')), fun h => h0 fun x => hs _ _ (h x) ?_⟩
  exact h ⟨x.1, -x.2⟩

/-- The thinnest strips and annuli are no boundary. -/
theorem boundary_ne_thin [Nontrivial K] (e : BoundaryIso α β) (c : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d α β) c ≠ thin K d e := fun h => by
  obtain ⟨x, hx⟩ := OrientedFamily.exists_isThin 0 e
  obtain ⟨f, h1, -, h0⟩ := exists_count (K := K) (d := d) (α := α) (β := β) (fun x => x.2.IsOne)
    (fun x y h => (OrientedFamily.isIso_iff.1 h).choose_spec.choose_spec.isOne_iff)
    fun x h => h.not_neg
  refine one_ne_zero (α := K) ((h1 x hx.2).symm.trans ?_)
  rw [surfaceChain_ofOriented_of_isThin hx, ← h]
  exact h0 (fun x => (x.isPullback_pull _).isOne_iff.trans (x.isPullback_pull _).isOne_iff.symm) c

/-- For even `d` the chain of a surface is no boundary. -/
theorem boundary_ne_of_even [Nontrivial K] (hd : Even d) (x : OrientedFamily α β 0)
    (c : SurfaceChains (det K d α β)) :
    SurfaceChains.boundary (det K d α β) c ≠ surfaceChain (ofOriented x) := by
  obtain ⟨φ, hφ, h0⟩ := exists_trivialisation K hd α β
  refine boundary_ne_surfaceChain_of_map (E := det K d α β) (v := φ) hφ (x := ofOriented x)
    (fun h => one_ne_zero (α := K) ?_) c
  have h1 : (endEquiv x.1).symm (x.2.power K d) = 0 := congrArg Subtype.val (h0 _ _ _ h)
  exact eq_of_smul_power_eq (d := d) (o := x.2)
    (by rw [one_smul, zero_smul, (LinearEquiv.map_eq_zero_iff _).1 h1])

/-- A surface is not the chain of the thinnest strips and annuli unless its incoming collars are its
outgoing ones. -/
theorem surfaceChain_ne_thin [Nontrivial K] {x : OrientedFamily α α 0} {b : ExtendedSimplex 0}
    {p : EndPoint α} (h : outPoint x.1 b p ≠ inPoint x.1 b p) :
    surfaceChain (ofOriented x) ≠ thin K d (.refl α) := fun he => by
  let P : OpenClosedFamily α α 0 → Prop := fun Y => ∀ b q, outPoint Y b q = inPoint Y b q
  have hP : ∀ {Y Y' φ}, OpenClosedFamily.IsIso Y Y' φ → (P Y ↔ P Y') := fun {Y Y' φ} hφ => by
    refine forall_congr' fun b => forall_congr' fun q => ?_
    rw [← (hφ.isEmbeddingFamily.injective b).eq_iff]
    exact (congrArg₂ (· = ·) (hφ.outgoing _ b _) (hφ.incoming _ b _)).to_iff
  obtain ⟨f, h1, h0, -⟩ := exists_count (K := K) (d := d) (α := α) (β := α)
    (fun x => P x.1 ∧ x.2.IsOne) (fun x y h => by
      obtain ⟨φ, hφ, H⟩ := OrientedFamily.isIso_iff.1 h
      exact and_congr (hP hφ) H.isOne_iff) fun x h h' => h.2.not_neg h'.2
  obtain ⟨y, hy⟩ := OrientedFamily.exists_isThin 0 (.refl α)
  refine one_ne_zero (α := K) ((h1 y ⟨fun b q => ?_, hy.2⟩).symm.trans ?_)
  · exact (congrArg _ (EndPoint.map_refl q).symm).trans (hy.1.1 b q)
  · rw [surfaceChain_ofOriented_of_isThin hy, ← he]
    exact h0 _ (fun H => h (H.1 b p)) fun H => h (H.1 b p)

section Discs

variable {m n : ℕ}

/-- The unit class is a positive basis of the cohomology of the oriented pair `(S, A)`. -/
def IsPositive {S : Type} [TopologicalSpace S] {A : Set S} (o : PairOrientation A) : Prop :=
  ∃ (h : A = ∅) (b : Basis (Fin 1) ℤ _) (c : Basis (Fin 0) ℤ _),
    b 0 = relativeCohomology.unitClass ℤ h ∧ o.1 1 0 b c = 1

theorem IsPositive.not_neg {S : Type} [TopologicalSpace S] {A : Set S} {o : PairOrientation A}
    (h : IsPositive o) : ¬ IsPositive (-o) := fun ⟨_, b', c', hb', h'⟩ => by
  obtain ⟨_, b, c, hb, h⟩ := h
  obtain rfl : b = b' := Basis.eq_of_apply_eq fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact hb.trans hb'.symm
  obtain rfl : c = c' := Basis.eq_of_apply_eq fun i => i.elim0
  exact absurd ((congrArg Neg.neg h).symm.trans h') (by decide)

theorem isPositive_or_neg {S : Type} [TopologicalSpace S] [SimplyConnectedSpace S] {A : Set S}
    (h : A = ∅) (o : PairOrientation A) : IsPositive o ∨ IsPositive (-o) := by
  have : Subsingleton (relativeCohomology ℤ S ℤ A 1) :=
    h.symm ▸ (finrank_zero_of_simplyConnected S).2
  let e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ℤ _ (relativeCohomology.unitClass ℤ h))
    ((Function.bijective_iff_existsUnique _).2 fun c =>
      (relativeCohomology.existsUnique_eq_smul_unitClass ℤ h c).imp fun _ => by simp [eq_comm])
  let b := (Basis.singleton (Fin 1) ℤ).map e
  have hb : b 0 = relativeCohomology.unitClass ℤ h := by simp [b, e]
  rcases Int.units_eq_one_or (o.1 1 0 b (Basis.empty _)) with h1 | h1
  · exact .inl ⟨h, b, _, hb, h1⟩
  · exact .inr ⟨h, b, _, hb, (congrArg Neg.neg h1).trans (neg_neg 1)⟩

variable [IsEmpty (Fin β.numClosed ⊕ Fin β.numOpen)]

theorem outgoingEnds_eq_empty (X : OpenClosedFamily α β n) : outgoingEnds X = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => isEmptyElim k

theorem isPositive_pull_iff {y : OrientedFamily α β n} {X : OpenClosedFamily α β m}
    (f : X.simplex ⟶ y.1.simplex) : IsPositive (y.pull f).2 ↔ IsPositive y.2 := by
  have hf := bijective_total f
  constructor
  · rintro ⟨h, b, c, hb, ho⟩
    refine ⟨outgoingEnds_eq_empty _, _, _, ?_, ho⟩
    rw [Basis.map_apply, hb, LinearEquiv.symm_apply_eq]
    rfl
  · rintro ⟨h, b, c, hb, ho⟩
    refine ⟨outgoingEnds_eq_empty _, b.map (.ofBijective _ (hf 0 two_pos)),
      c.map (.ofBijective _ (hf 1 one_lt_two)), ?_, ?_⟩
    · rw [Basis.map_apply, hb]
      rfl
    · refine (congrArg₂ (y.2.1 1 0) (Basis.eq_of_apply_eq fun i => ?_)
        (Basis.eq_of_apply_eq fun i => i.elim0)).trans ho
      simp

variable (K d) in
/-- A disc without outgoing boundaries is no boundary. -/
theorem exists_boundary_ne_of_simplyConnected [Nontrivial K] (X : OpenClosedFamily α β 0)
    [SimplyConnectedSpace X.carrier] : ∃ o : PairOrientation (outgoingEnds X),
      ∀ c, SurfaceChains.boundary (det K d α β) c ≠ surfaceChain (ofOriented ⟨X, o⟩) := by
  have : SimplyConnectedSpace (ExtendedSimplex 0 × X.carrier) := SimplyConnectedSpace.prod
  obtain ⟨f, h1, -, h0⟩ := exists_count (K := K) (d := d) (α := α) (β := β)
    (fun x => IsPositive x.2) (fun x y ⟨g, _, h⟩ => h ▸ isPositive_pull_iff g) fun x h => h.not_neg
  have key : ∀ o : PairOrientation (outgoingEnds X), IsPositive o →
      ∀ c, SurfaceChains.boundary (det K d α β) c ≠ surfaceChain (ofOriented ⟨X, o⟩) := by
    intro o ho c hc
    have h2 := h0 (fun x => (isPositive_pull_iff _).trans (isPositive_pull_iff _).symm) c
    rw [hc, h1 ⟨X, o⟩ ho] at h2
    exact one_ne_zero h2
  exact (nonempty_orientation X).elim fun o =>
    (isPositive_or_neg (outgoingEnds_eq_empty X) o).elim (fun h => ⟨_, key _ h⟩)
      fun h => ⟨_, key _ h⟩

end Discs

end FurtherNotions.OpenClosedModuli

end
