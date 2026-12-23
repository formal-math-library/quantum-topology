/-
The cabled homology of `gl₂` homology as Sullivan and Zhang define it.
-/
import Canon.Lasagna.SphereProduct.Proofs.CabledColimit
import Canon.Lasagna.SphereProduct.Proofs.CablingSystem
import Canon.Lemmas.FloerLinks.CabledHomology.LowDots
import Canon.Lemmas.Lasagna.CablingSystem.Homogeneous

/-!
# The cabled homology at `N = 2`

`Lasagna.CabledHomology` takes the homologies of all cables `L(k⁺, k⁻)` of a class `α`, of any
lasagna algebra, and divides by the braids of equally directed parallels, by the annuli with
`N - 1` dots and by the annuli with fewer dots.  For `KhR₂` Sullivan and Zhang define another
quotient.

* They sum over the cables `L(r - α⁻, r + α⁺)` for tuples `r` of positive integers only.
* They identify a class with its images under the symmetric group of all `2 rᵢ + |αᵢ|` parallels
  of a component, whatever their directions, and under the dotted annuli.
* They do not mention the undotted annuli.

This file writes their quotient down and proves that it is isomorphic to the cabled homology, by
the map that keeps the class of every cable and its bidegree.  An undotted annulus is turned into
its negative by the exchange of its two ends, so the symmetric group kills it.  A class of a cable
without parallels of one direction is that of its image under dotted annuli.

## Main definitions and results

* `FurtherNotions.CabledKhovanov.Positive.ofTuple`: the cables `L(r - α⁻, r + α⁺)`; their numbers of
  parallels are those of the source by `FurtherNotions.CabledKhovanov.Positive.ofTuple_apply`.
* `FurtherNotions.CabledKhovanov.SymmetricQuotient K T α`: the quotient of Sullivan and Zhang.
* `FurtherNotions.CabledKhovanov.exists_symmetricQuotient_equiv`: it is the cabled homology.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna StatementNotions Equiv

noncomputable section

namespace FurtherNotions.CabledKhovanov

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The numbers `(k⁺, k⁻)` of parallels of class `α` with at least one parallel of either direction
of each component. -/
abbrev Positive (α : Fin m → ℤ) : Type :=
  {c : (Fin m → ℕ) × (Fin m → ℕ) // (∀ i, (c.1 i : ℤ) - c.2 i = α i) ∧ ∀ i, 0 < c.1 i ∧ 0 < c.2 i}

namespace Positive

variable {α : Fin m → ℤ}

/-- A further pair of parallels of the `i`-th component. -/
def addPair (c : Positive α) (i : Fin m) : Positive α :=
  ⟨Lasagna.addPair c.1 i, (Multiplicity.addPair ⟨c.1, c.2.1⟩ i).2,
    fun j => ⟨Nat.add_pos_left (c.2.2 j).1 _, Nat.add_pos_left (c.2.2 j).2 _⟩⟩

variable (α) in
/-- The cables of the source are the `L(r - α⁻, r + α⁺)` for the tuples `r` of positive integers:
they have `rᵢ + max (0, αᵢ)` parallels directed like the `i`-th component and `rᵢ - min (0, αᵢ)`
against it. -/
def ofTuple : (Fin m → ℕ+) ≃ Positive α where
  toFun r := ⟨(fun i => r i + (α i).toNat, fun i => r i + (-α i).toNat), fun i => by
      push_cast
      omega, fun i => ⟨Nat.add_pos_left (r i).pos _, Nat.add_pos_left (r i).pos _⟩⟩
  invFun c i := ⟨min (c.1.1 i) (c.1.2 i), lt_min (c.2.2 i).1 (c.2.2 i).2⟩
  left_inv r := funext fun i => PNat.eq (by
    show min ((r i : ℕ) + (α i).toNat) (r i + (-α i).toNat) = r i
    omega)
  right_inv c := by
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      have h := c.2.1 i
    · show min (c.1.1 i) (c.1.2 i) + (α i).toNat = _
      omega
    · show min (c.1.1 i) (c.1.2 i) + (-α i).toNat = _
      omega

/-- The numbers of parallels of the `i`-th component: `rᵢ + αᵢ⁺`, `rᵢ - αᵢ⁻` and `2 rᵢ + |αᵢ|`. -/
theorem ofTuple_apply (r : Fin m → ℕ+) (i : Fin m) :
    ((ofTuple α r).1.1 i : ℤ) = r i + max 0 (α i) ∧
      ((ofTuple α r).1.2 i : ℤ) = r i - min 0 (α i) ∧
      (Fintype.card (Fin ((ofTuple α r).1.1 i) ⊕ Fin ((ofTuple α r).1.2 i)) : ℤ) =
        2 * r i + |α i| := by
  have h₁ : (ofTuple α r).1.1 i = r i + (α i).toNat := rfl
  have h₂ : (ofTuple α r).1.2 i = r i + (-α i).toNat := rfl
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, h₁, h₂]
  push_cast
  refine ⟨by omega, by omega, ?_⟩
  rcases abs_cases (α i) with h | h <;> omega

end Positive

variable {k : Type} [Field k] [CharZero k] (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
  (T : Knot.Tube L) (α : Fin m → ℤ)

/-- The direct sum of the homologies of the cables of the source, of all bidegrees. -/
abbrev PositiveSum : Type :=
  ⨁ q : Positive α × (ℤ × ℤ), K.1.space (cable T q.1.1) q.2

variable {K T α} in
/-- A class of a cable in the sum. -/
def sumClass (c : Positive α) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d) : PositiveSum K T α :=
  DirectSum.of (fun q : Positive α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2) (c, d) v

/-- What the source sets to zero: the differences of a class and

* its images under the permutations `b` of all parallels of one component, `2 rᵢ + |αᵢ|` in number,
* its images under the dotted annuli. -/
def symmetricRelators : Set (PositiveSum K T α) :=
  {x | ∃ (c : Positive α) (i : Fin m) (b : Perm (Fin (c.1.1 i) ⊕ Fin (c.1.2 i)))
      (f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c.1) d)),
    IsStrandPermutation K T (Pi.mulSingle i b) f ∧
      ∃ d v, x = sumClass c d v - sumClass c d (f d v)} ∪
  {x | ∃ (c : Positive α) (i : Fin m) (φ : ∀ d : ℤ × ℤ, K.1.space (cable T c.1) d →ₗ[k]
      K.1.space (cable T (c.1.1 + Pi.single i 1, c.1.2 + Pi.single i 1)) (d + (0, 2))),
    IsPairInsertion K T i φ ∧ ∃ d v, x = sumClass c d v - sumClass (c.addPair i) _ (φ d v)}

/-- **The cabled Khovanov homology of Sullivan and Zhang** at the class `α`. -/
def SymmetricQuotient : Type :=
  PositiveSum K T α ⧸ Submodule.span k (symmetricRelators K T α)

instance : AddCommGroup (SymmetricQuotient K T α) :=
  Submodule.Quotient.addCommGroup _

instance : Module k (SymmetricQuotient K T α) :=
  Submodule.Quotient.module _

variable {K T α}

/-- The class in the quotient of a class of a cable. -/
def quotientClass (c : Positive α) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d) :
    SymmetricQuotient K T α :=
  Submodule.Quotient.mk (sumClass c d v)

variable (K T α) in
/-- The part of bidegree `p` of the quotient: the homology of a cable is shifted down in quantum
degree by the number of its parallels, which is `2|r| + |α|`. -/
def gradedPiece (p : ℤ × ℤ) : Submodule k (SymmetricQuotient K T α) :=
  Submodule.span k {y | ∃ (c : Positive α) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d),
    d - (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)) = p ∧ y = quotientClass c d v}

/-- All classes of a cable in the quotient together. -/
def cableClass (c : Positive α) :
    (⨁ d, K.1.space (cable T c.1) d) →ₗ[k] SymmetricQuotient K T α :=
  (show PositiveSum K T α →ₗ[k] SymmetricQuotient K T α from
    Submodule.mkQ (Submodule.span k (symmetricRelators K T α))).comp
    (DirectSum.toModule k (ℤ × ℤ) _ fun d => DirectSum.lof k (Positive α × (ℤ × ℤ))
      (fun q : Positive α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2) (c, d))

/-- A homogeneous class of a cable goes to its class in the quotient. -/
theorem cableClass_of (c : Positive α) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d) :
    cableClass c (DirectSum.of (fun d => K.1.space (cable T c.1) d) d v) = quotientClass c d v := by
  rw [cableClass, LinearMap.comp_apply, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  rfl

/-- The trivial permutation acts by the identity only. -/
theorem eq_one_of_isStrandPermutation {c : (Fin m → ℕ) × (Fin m → ℕ)}
    {f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d)}
    (hf : IsStrandPermutation K T 1 f) : f = 1 := by
  obtain ⟨g, b, E, hb, hE, hg⟩ := exists_isBraidMap K.1 T (c := c) 1
  obtain ⟨act, hact⟩ := (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2).factorsThroughSymmetricGroups T c
  have hg1 : g = 1 := funext fun d => LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun p => K.1.space (cable T c) p) d <| by
      rw [← hg d v, hact b E hE d v, hb, map_one]
      rfl
  have h1 : IsStrandPermutation K T (c := c) 1 g := by
    have h := IsStrandPermutation.InTheory.braid hE hg
    rw [hb] at h
    have e : (fun i => sumCongr ((1 : CablePerm c) i).1 ((1 : CablePerm c) i).2) = 1 :=
      funext fun i => Perm.sumCongr_one
    rw [e] at h
    exact h
  rw [← hg1]
  exact (existsUnique_isStrandPermutation K T 1).unique hf h1

/-- **All permutations of the parallels keep a class**, not only those of one component. -/
theorem quotientClass_permutation {c : Positive α} {σ : ∀ i, Perm (Fin (c.1.1 i) ⊕ Fin (c.1.2 i))}
    {f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c.1) d)}
    (hf : IsStrandPermutation K T σ f) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d) :
    quotientClass c d (f d v) = quotientClass c d v := by
  suffices ∀ (s : Finset (Fin m)) f,
      IsStrandPermutation K T (fun i => if i ∈ s then σ i else 1) f →
        ∀ v, quotientClass c d (f d v) = quotientClass c d v from
    this Finset.univ f (by simpa using hf) v
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf v
    rw [eq_one_of_isStrandPermutation (f := f) hf]
    rfl
  | insert i s hi ih =>
    intro f hf v
    obtain ⟨g, hg, -⟩ := existsUnique_isStrandPermutation K T (c := c.1) (Pi.mulSingle i (σ i))
    obtain ⟨h, hh, -⟩ := existsUnique_isStrandPermutation K T (c := c.1)
      (fun i => if i ∈ s then σ i else 1)
    have e : (Pi.mulSingle i (σ i) * fun i => if i ∈ s then σ i else 1) =
        fun j => if j ∈ insert i s then σ j else 1 := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · simp [hj]
    have hgh : IsStrandPermutation K T _ (g * h) := hg.mul hh
    rw [e] at hgh
    rw [(existsUnique_isStrandPermutation K T _).unique hf hgh]
    refine Eq.trans ?_ (ih h hh v)
    exact ((Submodule.Quotient.eq _).2
      (Submodule.subset_span (.inl ⟨c, i, σ i, g, hg, d, h d v, rfl⟩))).symm

/-- **The symmetric group kills the undotted annuli.** -/
theorem cableClass_bareMap {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    (hc : (∀ j, ((addPair c i).1 j : ℤ) - (addPair c i).2 j = α j) ∧
      ∀ j, 0 < (addPair c i).1 j ∧ 0 < (addPair c i).2 j) (w : ⨁ d, K.1.space (cable T c) d) :
    cableClass (K := K) (T := T) (α := α) ⟨addPair c i, hc⟩ (K.1.bareMap T c i w) = 0 := by
  obtain ⟨E, hE⟩ := exists_capCupDiagram T c i
  obtain ⟨f, hf⟩ := exists_actsBy K.1 E fun d => hE.degree_eq 2 d
  have hmem : K.1.bareMap T c i w ∈ LinearMap.range (K.1.totalMap E) :=
    hE.range_totalMap (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2) ▸ LinearMap.mem_range_self _ _
  obtain ⟨u, hu⟩ := hmem
  rw [← hu]
  clear hu
  induction u using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | of d v =>
    have h := quotientClass_permutation (K := K) (T := T) (c := ⟨addPair c i, hc⟩)
      (IsStrandPermutation.InTheory.exchange hE hf) d v
    rw [K.1.totalMap_of, hf d v]
    have e : v = (1 - f) d v + f d v := (sub_add_cancel v (f d v)).symm
    have h' := congrArg (fun v => cableClass (K := K) (T := T) (α := α) ⟨addPair c i, hc⟩
      (DirectSum.of (fun d => K.1.space (cable T (addPair c i)) d) d v)) e
    simp only [map_add] at h'
    rw [cableClass_of ⟨addPair c i, hc⟩, cableClass_of ⟨addPair c i, hc⟩, ← h] at h'
    exact left_eq_add.1 h'

/-- The class in the quotient of a symmetrised class of a cable. -/
def symmetrizedClass (c : Positive α) :
    SymmetrizedCable K.1 T c.1 →ₗ[k] SymmetricQuotient K T α :=
  Submodule.liftQ _ (cableClass c) (by
    rw [Submodule.span_le]
    rintro r ⟨b, E, d, v, hE, rfl⟩
    obtain ⟨f, hf⟩ := exists_actsBy K.1 E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf d v, cableClass_of, cableClass_of,
      quotientClass_permutation (IsStrandPermutation.InTheory.braid hE hf), sub_self])

/-- The classes of a cable have the bidegree of its symmetrised homology. -/
theorem symmetrizedClass_mem {c : Positive α} {p : ℤ × ℤ} {z : SymmetrizedCable K.1 T c.1}
    (hz : z ∈ SymmetrizedCable.gradedPiece K.1 T c.1 p) :
    symmetrizedClass c z ∈ gradedPiece K T α p := by
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hz
  refine Submodule.subset_span ⟨c, _, v, ?_, cableClass_of c _ v⟩
  refine Prod.ext (sub_zero _) ?_
  simp only [Prod.snd_sub]
  push_cast
  ring

/-- Dotted annuli keep the classes in the quotient. -/
theorem symmetrizedClass_annulus {c : Positive α} {i : Fin m}
    {g : SymmetrizedCable K.1 T c.1 →ₗ[k] SymmetrizedCable K.1 T (addPair c.1 i)}
    (hg : IsAnnulusMap i g) (z : SymmetrizedCable K.1 T c.1) :
    symmetrizedClass (c.addPair i) (g z) = symmetrizedClass c z := by
  obtain ⟨E, x, hx, hE, hg⟩ := hg
  obtain ⟨φ, hφ, h⟩ := IsPairInsertion.exists_inTheory (A := K.1) (T := T) ⟨hx, hE⟩
  refine symmetrizedCable_induction
    (P := fun z => symmetrizedClass (c.addPair i) (g z) = symmetrizedClass c z) ?_ ?_ ?_ z
  · exact (congrArg _ (map_zero g)).trans ((map_zero _).trans (map_zero _).symm)
  · intro a b ha hb
    exact (congrArg _ (map_add g a b)).trans
      ((map_add (symmetrizedClass (c.addPair i)) _ _).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm))
  · intro d v
    refine (congrArg (symmetrizedClass (c.addPair i)) (hg d v)).trans ?_
    refine (congrArg (cableClass (c.addPair i)) (h d v)).trans ?_
    refine (cableClass_of (c.addPair i) _ _).trans (Eq.trans ?_ (cableClass_of c d v).symm)
    exact ((Submodule.Quotient.eq _).2
      (Submodule.subset_span (.inr ⟨c, i, φ, hφ, d, v, rfl⟩))).symm

variable (K T α) in
/-- The class in the quotient of a symmetrised class of a cable of the source, and `0` for the
other cables. -/
def collapse : CableClasses K.1 T →ₗ[k] SymmetricQuotient K T α :=
  DirectSum.toModule k _ _ fun c =>
    if h : (∀ i, (c.1 i : ℤ) - c.2 i = α i) ∧ ∀ i, 0 < c.1 i ∧ 0 < c.2 i then
      symmetrizedClass ⟨c, h⟩ else 0

/-- A symmetrised class of a cable with positive numbers of parallels goes to its class in the
quotient. -/
theorem collapse_of (c : Positive α) (z : SymmetrizedCable K.1 T c.1) :
    collapse K T α (DirectSum.of _ c.1 z) = symmetrizedClass c z := by
  rw [collapse, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, dif_pos c.2]

/-- Maps that agree with dotted annuli agree with all maps of the cabling system. -/
theorem eq_of_isCablingMap {M : Type*} {p : (Fin m → ℕ) × (Fin m → ℕ) → Prop}
    (hp : ∀ c i, p c → p (addPair c i)) (s : ∀ c, p c → SymmetrizedCable K.1 T c → M)
    (hs : ∀ c (h : p c) i (g : SymmetrizedCable K.1 T c →ₗ[k] SymmetrizedCable K.1 T (addPair c i)),
      IsAnnulusMap i g → ∀ z, s _ (hp c i h) (g z) = s c h z)
    {c c' : (Fin m → ℕ) × (Fin m → ℕ)}
    {f : SymmetrizedCable K.1 T c →ₗ[k] SymmetrizedCable K.1 T c'} (hf : IsAnnulusComposite f)
    (h : p c) (h' : p c') (z : SymmetrizedCable K.1 T c) : s c' h' (f z) = s c h z := by
  suffices ∃ h' : p c', ∀ z, s c' h' (f z) = s c h z from this.elim fun _ h => h z
  clear h' z
  induction hf with
  | refl => exact ⟨h, fun _ => rfl⟩
  | annulus _ hg ih =>
    obtain ⟨h', e⟩ := ih
    exact ⟨hp _ _ h', fun z => (hs _ h' _ _ hg _).trans (e z)⟩

omit [CharZero k] in
/-- Dotted annuli keep the classes in the cabled homology. -/
theorem symClass_annulus {A : Theory.{0} k 2} {c : Multiplicity α} {i : Fin m}
    {g : SymmetrizedCable A T c.1 →ₗ[k] SymmetrizedCable A T (addPair c.1 i)}
    (hg : IsAnnulusMap i g) (z : SymmetrizedCable A T c.1) :
    FloerLinks.CabledHomology.symClass A T (c.addPair i) (g z) =
      FloerLinks.CabledHomology.symClass A T c z := by
  obtain ⟨E, x, hx, hE, hg⟩ := hg
  have h : (FloerLinks.CabledHomology.symClass A T (c.addPair i)).comp g =
      FloerLinks.CabledHomology.symClass A T c := by
    refine FloerLinks.CabledHomology.symmetrized_ext fun d v => ?_
    refine (congrArg (FloerLinks.CabledHomology.symClass A T (c.addPair i)) (hg d v)).trans
      ((FloerLinks.CabledHomology.symClass_mk_of (c.addPair i) _ _).trans ?_)
    exact ((Submodule.Quotient.eq (Submodule.span k (cabledRelators A T α))).2
      (Submodule.subset_span (Or.inr (Or.inl ⟨c, i, E, x, d, v, hx, hE, rfl⟩)))).symm.trans
        (FloerLinks.CabledHomology.symClass_mk_of c d v).symm
  exact LinearMap.congr_fun h z

/-- What commutes with the dotted annuli commutes with their composites. -/
theorem commute_iterateUp (O : CablingOperators K.1 T) (r : Fin m → ℕ)
    {P : Module.End k (CableClasses K.1 T)} (h : ∀ i, Commute (O.up i) P) :
    Commute (O.iterateUp r) P :=
  (Finset.noncommProd_commute _ _ _ _ fun i _ => ((h i).pow_left _).symm).symm

/-- **The quotient of Sullivan and Zhang is the cabled homology** at `N = 2`, with the same classes
of the cables and the same bidegrees. -/
theorem exists_symmetricQuotient_equiv
    (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L) (α : Fin m → ℤ) :
    ∃ e : SymmetricQuotient K T α ≃ₗ[k] Lasagna.CabledHomology K.1 T α,
      (∀ (c : Positive α) (d : ℤ × ℤ) (v : K.1.space (cable T c.1) d),
        e (quotientClass c d v) = Lasagna.CabledHomology.mk c.1 c.2.1 d v) ∧
      ∀ p : ℤ × ℤ, (gradedPiece K T α p).map e.toLinearMap =
        Lasagna.CabledHomology.gradedPiece K.1 T α p := by
  have hfac := fun c => (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2).factorsThroughSymmetricGroups T c
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2)
  obtain ⟨O, hO⟩ := exists_cablingOperators K.1 T (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2) hfac hx
  -- the map to the cabled homology
  let Φ₀ : PositiveSum K T α →ₗ[k] CableSum K.1 T α :=
    DirectSum.toModule k _ _ fun q => DirectSum.lof k (Multiplicity α × (ℤ × ℤ))
      (fun q : Multiplicity α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2) (⟨q.1.1, q.1.2.1⟩, q.2)
  have hΦ₀ : ∀ (c : Positive α) d v,
      Φ₀ (sumClass c d v) = CabledColimit.cableClass K.1 T ⟨c.1, c.2.1⟩ d v := fun c d v => by
    show Φ₀ (DirectSum.of _ (c, d) v) = _
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    rfl
  let Φ : SymmetricQuotient K T α →ₗ[k] Lasagna.CabledHomology K.1 T α :=
    Submodule.mapQ _ _ Φ₀ (by
      rw [← span_relators_eq (GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2), Submodule.span_le]
      rintro _ (⟨c, i, b, f, hf, d, v, rfl⟩ | ⟨c, i, φ, hφ, d, v, rfl⟩)
      · exact Submodule.subset_span (.inl ⟨⟨c.1, c.2.1⟩, _, f, hf, d, v, by
          rw [map_sub, hΦ₀, hΦ₀]⟩)
      · exact Submodule.subset_span (.inr ⟨⟨c.1, c.2.1⟩, i, φ, hφ, d, v,
          (map_sub Φ₀ _ _).trans (congrArg₂ (· - ·) (hΦ₀ c d v) (hΦ₀ (c.addPair i) _ _))⟩))
  have hΦ : ∀ (c : Positive α) d v,
      Φ (quotientClass c d v) = Lasagna.CabledHomology.mk c.1 c.2.1 d v :=
    fun c d v => congrArg (Submodule.mkQ (Submodule.span k (cabledRelators K.1 T α))) (hΦ₀ c d v)
  -- the annuli in the quotient
  have hup : ∀ (c : Positive α) i (z : SymmetrizedCable K.1 T c.1),
      collapse K T α (O.up i (DirectSum.of _ c.1 z)) = collapse K T α (DirectSum.of _ c.1 z) :=
    fun c i z => by
      rw [raiseMap_of, collapse_of]
      exact (collapse_of (c.addPair i) _).trans
        (symmetrizedClass_annulus (O.isAnnulusMap_born i c.1) z)
  have hbare : ∀ (c : Positive α) i (z : SymmetrizedCable K.1 T c.1),
      collapse K T α (raiseMap K.1 T (O.bare i) (DirectSum.of _ c.1 z)) = 0 := fun c i z => by
    rw [raiseMap_of, (hO i c.1).2.1]
    refine (collapse_of (c.addPair i) _).trans ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (Submodule.span k (cableBraidRelators K.1 T _)) z
    exact (congrArg (symmetrizedClass (c.addPair i)) (SymmetrizedCable.descend_mk (hfac _)
      (K.1.isEquivariant_bareMap i) w)).trans (cableClass_bareMap (c.addPair i).2 w)
  -- one more pair along every component
  let U := O.iterateUp 1
  have hU : ∀ (c : Multiplicity α) (z : SymmetrizedCable K.1 T c.1), ∃ (c' : Positive α)
      (f : SymmetrizedCable K.1 T c.1 →ₗ[k] SymmetrizedCable K.1 T c'.1), IsAnnulusComposite f ∧
        U (DirectSum.of _ c.1 z) = DirectSum.of _ c'.1 (f z) := fun c z => by
    obtain ⟨f, hf, h⟩ := O.exists_isCablingMap_iterateUp c.1 1
    refine ⟨⟨(c.1.1 + 1, c.1.2 + 1), fun i => ?_, fun i => ⟨Nat.succ_pos _, Nat.succ_pos _⟩⟩,
      f, hf, h z⟩
    have := c.2 i
    simp only [Pi.add_apply, Pi.one_apply, Nat.cast_add, Nat.cast_one]
    omega
  -- the map back
  let Ψ₀ : CableSum K.1 T α →ₗ[k] SymmetricQuotient K T α :=
    DirectSum.toModule k _ _ fun q => (collapse K T α).comp (U.comp
      ((DirectSum.lof k _ (fun c => SymmetrizedCable K.1 T c) q.1.1).comp
        ((SymmetrizedCable.mk K.1 T q.1.1).comp
          (DirectSum.lof k _ (fun p => K.1.space (cable T q.1.1) p) q.2))))
  have hΨ₀ : ∀ (c : Multiplicity α) d (v : K.1.space (cable T c.1) d),
      Ψ₀ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2)
        (c, d) v) = collapse K T α (U (DirectSum.of _ c.1
          (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v)))) := fun c d v => by
    simp only [Ψ₀, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.comp_apply]
  let Ψ : Lasagna.CabledHomology K.1 T α →ₗ[k] SymmetricQuotient K T α :=
    Submodule.liftQ _ Ψ₀ (by
      rw [Submodule.span_le]
      rintro r (⟨c, b, E, d, v, hE, rfl⟩ | ⟨c, i, E, y, d, v, hy, hE, rfl⟩ |
        ⟨c, i, E, j, y, d, v, hj, hE, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΨ₀, hΨ₀, sub_eq_zero]
        congr 3
        exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, E, d, v, hE, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΨ₀]
        refine sub_eq_zero.2 (Eq.trans ?_ (hΨ₀ (c.addPair i) _ _).symm)
        refine Eq.trans ?_ (congrArg (fun z => collapse K T α (U (DirectSum.of
          (fun n => SymmetrizedCable K.1 T n) (addPair c.1 i) z)))
            (O.eq_born i c.1 E y hy hE d v)).symm
        have h := LinearMap.congr_fun (commute_iterateUp O 1 fun j => O.commute_up j i).eq
          (DirectSum.of _ c.1 (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v)))
        simp only [Module.End.mul_apply, raiseMap_of] at h
        obtain ⟨c', f, hf, e⟩ := hU c (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v))
        refine Eq.trans ?_ (congrArg (collapse K T α) h).symm
        show collapse K T α (U _) = collapse K T α (O.up i (U _))
        rw [e, hup]
      · obtain ⟨z, hz⟩ := O.mem_range_bare i c.1 E j y hj hE d v
        refine LinearMap.mem_ker.2 ((hΨ₀ (c.addPair i) _ _).trans ?_)
        refine (congrArg (fun z => collapse K T α (U (DirectSum.of
          (fun n => SymmetrizedCable K.1 T n) (addPair c.1 i) z))) hz).symm.trans ?_
        have h := LinearMap.congr_fun (commute_iterateUp O 1 fun j => O.born_bare j i).eq
          (DirectSum.of _ c.1 z)
        simp only [Module.End.mul_apply, raiseMap_of] at h
        obtain ⟨c', f, hf, e⟩ := hU c z
        refine (congrArg (collapse K T α) h).trans ?_
        show collapse K T α (raiseMap K.1 T (O.bare i) (U _)) = 0
        rw [e, hbare])
  have hΨ : ∀ (c : Multiplicity α) d (v : K.1.space (cable T c.1) d),
      Ψ (Lasagna.CabledHomology.mk c.1 c.2 d v) = collapse K T α (U (DirectSum.of _ c.1
          (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v)))) := hΨ₀
  -- both composites keep the classes of the cables
  have hΨΦ : ∀ (c : Positive α) d v, Ψ (Φ (quotientClass c d v)) = quotientClass c d v :=
    fun c d v => by
      obtain ⟨c', f, hf, e⟩ := hU ⟨c.1, c.2.1⟩ (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v))
      rw [hΦ, hΨ ⟨c.1, c.2.1⟩, e, collapse_of]
      exact (eq_of_isCablingMap
        (p := fun c => (∀ i, (c.1 i : ℤ) - c.2 i = α i) ∧ ∀ i, 0 < c.1 i ∧ 0 < c.2 i)
        (fun c i h => (Positive.addPair ⟨c, h⟩ i).2)
        (fun c h => symmetrizedClass (K := K) (T := T) (α := α) ⟨c, h⟩)
        (fun c h i g hg => symmetrizedClass_annulus (c := ⟨c, h⟩) hg) hf c.2 c'.2 _).trans
          (cableClass_of c d v)
  have hΦΨ : ∀ (c : Multiplicity α) d v,
      Φ (Ψ (Lasagna.CabledHomology.mk c.1 c.2 d v)) = Lasagna.CabledHomology.mk c.1 c.2 d v :=
    fun c d v => by
      obtain ⟨c', f, hf, e⟩ := hU c (SymmetrizedCable.mk K.1 T c.1 (DirectSum.of _ d v))
      have hc : Φ.comp (symmetrizedClass c') =
          FloerLinks.CabledHomology.symClass K.1 T ⟨c'.1, c'.2.1⟩ :=
        FloerLinks.CabledHomology.symmetrized_ext fun d v =>
          (congrArg Φ (cableClass_of c' d v)).trans ((hΦ c' d v).trans
            (FloerLinks.CabledHomology.symClass_mk_of ⟨c'.1, c'.2.1⟩ d v).symm)
      rw [hΨ, e, collapse_of]
      exact (LinearMap.congr_fun hc _).trans ((eq_of_isCablingMap
        (p := fun c => ∀ i, (c.1 i : ℤ) - c.2 i = α i)
        (fun c i h => (Multiplicity.addPair ⟨c, h⟩ i).2)
        (fun c h => FloerLinks.CabledHomology.symClass K.1 T ⟨c, h⟩)
        (fun c h i g hg => symClass_annulus (c := ⟨c, h⟩) hg) hf c.2 c'.2.1 _).trans
          (FloerLinks.CabledHomology.symClass_mk_of c d v))
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ ?_ ?_, hΦ, fun p => le_antisymm ?_ ?_⟩
  · refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v => ?_)
    exact hΦΨ q.1 q.2 v
  · refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v => ?_)
    exact hΨΦ q.1 q.2 v
  · rw [gradedPiece, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, d, v, hp, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨c.1, c.2.1, d, v, (Prod.ext ?_ ?_).trans hp, hΦ c d v⟩
    · simp
    · simp only [Prod.snd_add, Prod.snd_sub]
      push_cast
      ring
  · rw [Lasagna.CabledHomology.gradedPiece, Submodule.span_le]
    rintro _ ⟨c, hc, d, v, hp, rfl⟩
    obtain ⟨c', f, hf, e⟩ := hU ⟨c, hc⟩ (SymmetrizedCable.mk K.1 T c (DirectSum.of _ d v))
    refine ⟨Ψ (Lasagna.CabledHomology.mk c hc d v), ?_, hΦΨ ⟨c, hc⟩ d v⟩
    rw [hΨ ⟨c, hc⟩, e, collapse_of]
    exact symmetrizedClass_mem (hf.map_gradedPiece_le p
      (Submodule.mem_map_of_mem (SymmetrizedCable.mk_of_mem_gradedPiece c v hp)))

end FurtherNotions.CabledKhovanov

end
