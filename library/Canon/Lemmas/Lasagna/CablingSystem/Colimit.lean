/-
The colimit of a cabling system under commuting operators.
-/
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.Lemmas.LinearAlgebra.WeylOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The colimit of the cabling system

The cabled homology kills the images of annuli with too few dots, the cabling system does not.
Yet a vanishing cabled homology makes the system null.  On the colimit of the system let `Tᵢ` be
the bare annulus along the `i`-th component and `Xᵢ` the sum of the dots on the copies directed
like it.  Then `Xᵢ Tⱼ - Tⱼ Xᵢ = δᵢⱼ`, the `Xᵢ` are locally nilpotent and the cabled homology is
the cokernel of all `Tᵢ`, so both vanish together.

Route: Ren–Willis and Sullivan–Zhang pass through unoriented symmetrisation; the operators `Xᵢ`
replace it.

## Main definitions and results

* `Lasagna.CableClasses`: all symmetrised groups of the cables together.
* `Lasagna.CablingOperators`: the three families of maps and their relations.
* `Lasagna.CablingOperators.exists_isCablingMap`: the maps of the system.
* `Lasagna.CablingOperators.exists_killing`: with zero cabled homology, every class is killed.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

universe v w

variable {R : Type w} {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Ring

variable [CommRing R] (A : Theory.{v} R N) (T : Knot.Tube L)

/-- The symmetrised groups of all cables together. -/
abbrev CableClasses : Type _ :=
  ⨁ k : (Fin m → ℕ) × (Fin m → ℕ), SymmetrizedCable A T k

/-- A family of maps that add a pair of copies, as an endomorphism of all groups together. -/
def raiseMap {i : Fin m}
    (f : ∀ k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)) :
    Module.End R (CableClasses A T) :=
  DirectSum.toModule R _ _ fun k => (DirectSum.lof R _ _ (addPair k i)).comp (f k)

/-- A family of endomorphisms, as an endomorphism of all groups together. -/
def levelMap (f : ∀ k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k) :
    Module.End R (CableClasses A T) :=
  DirectSum.toModule R _ _ fun k => (DirectSum.lof R _ _ k).comp (f k)

/-- The maps of dotted annuli, of bare annuli and of dots on the positively directed copies,
with the relations among them that the colimit uses. -/
structure CablingOperators where
  /-- The annulus with dots. -/
  born : ∀ (i : Fin m) k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)
  /-- The annulus without dots. -/
  bare : ∀ (i : Fin m) k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i)
  /-- The dots on the copies directed like the component. -/
  dot : ∀ (_ : Fin m) k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k
  /-- The first family consists of annulus maps. -/
  isAnnulusMap_born : ∀ i k, IsAnnulusMap i (born i k)
  /-- Every dotted annulus induces the map of the first family. -/
  eq_born : ∀ i k (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)),
    A.IsDot x → E.IsDottedAnnulus T i → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      SymmetrizedCable.mk A T (addPair k i)
          (DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v)) =
        born i k (SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d v))
  /-- An annulus with fewer dots factors through the bare one. -/
  mem_range_bare : ∀ i k (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (j : ℤ) (x : A.space roundUnknot (0, j)),
    j < (N : ℤ) - 1 → E.IsDottedAnnulus T i → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      SymmetrizedCable.mk A T (addPair k i)
          (DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
            (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
            (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d)
              fun b => match b with
              | none => x
              | some () => v)) ∈ LinearMap.range (bare i k)
  /-- Dotted annuli commute. -/
  born_born : ∀ i j, i ≠ j → Commute (raiseMap A T (born i)) (raiseMap A T (born j))
  /-- A dotted and a bare annulus commute. -/
  born_bare : ∀ i j, Commute (raiseMap A T (born i)) (raiseMap A T (bare j))
  /-- Bare annuli along different components commute. -/
  bare_bare : ∀ i j, i ≠ j → Commute (raiseMap A T (bare i)) (raiseMap A T (bare j))
  /-- Dots commute with dotted annuli. -/
  dot_born : ∀ i j, Commute (levelMap A T (dot i)) (raiseMap A T (born j))
  /-- A dot moves through a bare annulus at the cost of putting it on the annulus. -/
  dot_bare : ∀ i j, levelMap A T (dot i) * raiseMap A T (bare j) =
    raiseMap A T (bare j) * levelMap A T (dot i) + if i = j then raiseMap A T (born i) else 0
  /-- Dots are nilpotent on each cable. -/
  dot_nilpotent : ∀ i k (v : SymmetrizedCable A T k), ∃ n, (dot i k)^[n] v = 0

variable {A T}

/-- A raising map on one summand. -/
theorem raiseMap_of {i : Fin m}
    (f : ∀ k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (addPair k i))
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (v : SymmetrizedCable A T k) :
    raiseMap A T f (DirectSum.of _ k v) = DirectSum.of _ (addPair k i) (f k v) := by
  rw [raiseMap, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of R]

/-- A level map on one summand. -/
theorem levelMap_of (f : ∀ k, SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (v : SymmetrizedCable A T k) :
    levelMap A T f (DirectSum.of _ k v) = DirectSum.of _ k (f k v) := by
  rw [levelMap, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of R]

/-- The classes of homogeneous labels generate a symmetrised group. -/
theorem symmetrizedCable_induction {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {P : SymmetrizedCable A T k → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hof : ∀ d v, P (SymmetrizedCable.mk A T k (DirectSum.of _ d v))) (x : SymmetrizedCable A T k) :
    P x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Submodule.span R (cableBraidRelators A T k)) x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | of d v => exact hof d v
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

namespace CablingOperators

variable (O : CablingOperators A T)

/-- The dotted annulus along a component as an endomorphism. -/
abbrev up (i : Fin m) : Module.End R (CableClasses A T) := raiseMap A T (O.born i)

/-- Dotted annuli commute pairwise. -/
theorem commute_up (i j : Fin m) : Commute (O.up i) (O.up j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact O.born_born i j h

/-- The composite of `r i` dotted annuli along each component. -/
def iterateUp (r : Fin m → ℕ) : Module.End R (CableClasses A T) :=
  Finset.univ.noncommProd (fun i => O.up i ^ r i)
    fun i _ j _ _ => (O.commute_up i j).pow_pow _ _

/-- No annuli give the identity. -/
theorem iterateUp_zero : O.iterateUp 0 = 1 := by
  refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i _ => ?_).trans (one_pow _)
  simp

/-- One more annulus. -/
theorem iterateUp_add_single (r : Fin m → ℕ) (i : Fin m) :
    O.iterateUp (r + Pi.single i 1) = O.up i * O.iterateUp r := by
  classical
  let f : Fin m → Module.End R (CableClasses A T) := fun j => O.up j ^ r j
  let g : Fin m → Module.End R (CableClasses A T) :=
    fun j => O.up j ^ (Pi.single i 1 : Fin m → ℕ) j
  have hf : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Function.onFun Commute f) :=
    fun a _ b _ _ => (O.commute_up a b).pow_pow _ _
  have hg : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Function.onFun Commute g) :=
    fun a _ b _ _ => (O.commute_up a b).pow_pow _ _
  have hgf : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      fun a b => Commute (f a) (g b) := fun a _ b _ _ => (O.commute_up a b).pow_pow _ _
  have hsingle : Finset.univ.noncommProd g hg = O.up i := by
    rw [← Finset.insert_erase (Finset.mem_univ i)] at hg
    have := Finset.noncommProd_insert_of_notMem (Finset.univ.erase i) i g hg
      (Finset.notMem_erase i _)
    simp only [Finset.insert_erase (Finset.mem_univ i)] at this
    rw [this, Finset.noncommProd_eq_pow_card _ g _ 1 fun j hj => by
      simp [g, Finset.ne_of_mem_erase hj], one_pow, mul_one]
    simp [g]
  have hsplit := Finset.noncommProd_mul_distrib (s := Finset.univ) f g hf hg
    fun a ha b hb h => (hgf hb ha h.symm).symm
  have hcomm : Commute (O.up i) (Finset.univ.noncommProd f hf) :=
    Finset.noncommProd_commute _ _ _ _ fun a _ => (O.commute_up i a).pow_right _
  refine Eq.trans ?_ (hsplit.trans ?_)
  · refine Finset.noncommProd_congr rfl (fun j _ => ?_) _
    simp [f, g, pow_add]
  · rw [hsingle, ← hcomm.eq]
    rfl

/-- A composite of annuli along prescribed components, on one summand. -/
theorem exists_isCablingMap_iterateUp (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : Fin m → ℕ) :
    ∃ f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (k.1 + r, k.2 + r),
      IsAnnulusComposite f ∧
        ∀ v, O.iterateUp r (DirectSum.of _ k v) = DirectSum.of _ (k.1 + r, k.2 + r) (f v) := by
  suffices ∀ n, ∀ r : Fin m → ℕ, ∑ i, r i = n → ∃ k', k' = (k.1 + r, k.2 + r) ∧
      ∃ f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k', IsAnnulusComposite f ∧
        ∀ v, O.iterateUp r (DirectSum.of _ k v) = DirectSum.of _ k' (f v) by
    obtain ⟨k', rfl, h⟩ := this _ r rfl
    exact h
  intro n
  induction n with
  | zero =>
    intro r hr
    have hr0 : r = 0 := funext fun i => Finset.sum_eq_zero_iff.1 hr i (Finset.mem_univ i)
    subst hr0
    exact ⟨k, by simp, LinearMap.id, IsAnnulusComposite.refl k, fun v => by
      rw [iterateUp_zero]; rfl⟩
  | succ n ih =>
    intro r hr
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra! h
      rw [Finset.sum_eq_zero fun i _ => h i] at hr
      omega
    obtain ⟨r', rfl⟩ : ∃ r' : Fin m → ℕ, r = r' + Pi.single i 1 := by
      refine ⟨Function.update r i (r i - 1), funext fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp; omega
      · simp [hj]
    have hr' : ∑ j, r' j = n := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true] at hr
      omega
    obtain ⟨k', rfl, f, hf, hv⟩ := ih r' hr'
    refine ⟨addPair (k.1 + r', k.2 + r') i, by simp [addPair, add_assoc], (O.born i _).comp f,
      hf.annulus (O.isAnnulusMap_born i _), fun v => ?_⟩
    rw [iterateUp_add_single, Module.End.mul_apply, hv, raiseMap_of]
    rfl

/-- The maps of the system go from every cable to all cables with further pairs. -/
theorem exists_isCablingMap (O : CablingOperators A T) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (r : Fin m → ℕ) :
    ∃ f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T (k.1 + r, k.2 + r),
      IsAnnulusComposite f :=
  (O.exists_isCablingMap_iterateUp k r).imp fun _ h => h.1

/-- The relations of the colimit: a class is identified with its images. -/
def colimitRelations : Submodule R (CableClasses A T) :=
  ⨆ i, LinearMap.range (1 - O.up i)

open Classical in
/-- The map to the cable with negative copies `K.2` of the same class, `0` on the other cables. -/
def truncate (K : (Fin m → ℕ) × (Fin m → ℕ)) : Module.End R (CableClasses A T) :=
  DirectSum.toModule R _ _ fun k =>
    if k.2 ≤ K.2 ∧ k.1 + (K.2 - k.2) = K.1 then
      (O.iterateUp (K.2 - k.2)).comp (DirectSum.lof R _ _ k) else 0

open Classical in
/-- The truncation on one summand. -/
theorem truncate_of (K k : (Fin m → ℕ) × (Fin m → ℕ)) (v : SymmetrizedCable A T k) :
    O.truncate K (DirectSum.of _ k v) = if k.2 ≤ K.2 ∧ k.1 + (K.2 - k.2) = K.1 then
      O.iterateUp (K.2 - k.2) (DirectSum.of _ k v) else 0 := by
  rw [truncate, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  split_ifs <;> rfl

/-- A relation dies in all sufficiently large cables. -/
theorem exists_truncate_eq_zero {x : CableClasses A T} (hx : x ∈ O.colimitRelations) :
    ∃ r₀ : Fin m → ℕ, ∀ K : (Fin m → ℕ) × (Fin m → ℕ), r₀ ≤ K.2 → O.truncate K x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => ∃ r₀ : Fin m → ℕ,
    ∀ K : (Fin m → ℕ) × (Fin m → ℕ), r₀ ≤ K.2 → O.truncate K x = 0) hx ?_ ⟨0, fun K _ => map_zero _⟩
    fun a b ⟨ra, ha⟩ ⟨rb, hb⟩ => ⟨ra ⊔ rb, fun K hK => by
      rw [map_add, ha K (le_sup_left.trans hK), hb K (le_sup_right.trans hK), add_zero]⟩
  rintro i _ ⟨y, rfl⟩
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, fun K _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨ra, ha⟩ := ha
    obtain ⟨rb, hb⟩ := hb
    exact ⟨ra ⊔ rb, fun K hK => by
      rw [map_add, map_add, ha K (le_sup_left.trans hK), hb K (le_sup_right.trans hK), add_zero]⟩
  | of k v =>
    refine ⟨(addPair k i).2, fun K hK => ?_⟩
    have hk : k.2 ≤ K.2 := fun j => le_trans (Nat.le_add_right _ _) (hK j)
    have hr : K.2 - k.2 = K.2 - (addPair k i).2 + Pi.single i 1 := funext fun j => by
      have := hK j
      simp only [addPair, Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    have hiff : k.1 + (K.2 - k.2) = K.1 ↔
        (addPair k i).1 + (K.2 - (addPair k i).2) = K.1 := by
      rw [hr, add_comm _ (Pi.single i 1), ← add_assoc]
      rfl
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, raiseMap_of, truncate_of, truncate_of]
    by_cases h : k.1 + (K.2 - k.2) = K.1
    · rw [if_pos ⟨hk, h⟩, if_pos ⟨hK, hiff.1 h⟩, hr, iterateUp_add_single, sub_eq_zero,
        Module.End.mul_apply]
      have hc : Commute (O.up i) (O.iterateUp (K.2 - (addPair k i).2)) :=
        Finset.noncommProd_commute _ _ _ _ fun a _ => (O.commute_up i a).pow_right _
      rw [← raiseMap_of]
      exact LinearMap.congr_fun hc.eq _
    · rw [if_neg fun e => h e.2, if_neg fun e => h (hiff.2 e.2), sub_zero]

/-- A class that is zero in the colimit is killed by a map of the system. -/
theorem exists_killing_of_mem {k : (Fin m → ℕ) × (Fin m → ℕ)} {v : SymmetrizedCable A T k}
    (h : DirectSum.of _ k v ∈ O.colimitRelations) :
    ∃ (k' : (Fin m → ℕ) × (Fin m → ℕ))
      (f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'),
      IsAnnulusComposite f ∧ f v = 0 := by
  obtain ⟨r₀, hr₀⟩ := O.exists_truncate_eq_zero h
  obtain ⟨f, hf, hv⟩ := O.exists_isCablingMap_iterateUp k r₀
  refine ⟨_, f, hf, DirectSum.of_injective (β := fun l => SymmetrizedCable A T l) _ ?_⟩
  rw [map_zero, ← hv]
  have := hr₀ (k.1 + r₀, k.2 + r₀) le_add_self
  rwa [truncate_of, if_pos ⟨le_self_add, by simp⟩, add_tsub_cancel_left] at this

/-- A class that is zero in the cabled homology lies in the relations and the images of the bare
annuli. -/
theorem of_mem_relations_sup_range {α : Fin m → ℤ} {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) {d : ℤ × ℤ} {v : A.space (cable T k) d}
    (h : (CabledHomology.mk k hk d v : CabledHomology A T α) = 0) :
    DirectSum.of _ k (SymmetrizedCable.mk A T k (DirectSum.of _ d v)) ∈ O.colimitRelations ⊔
      Finset.univ.sup (fun i => LinearMap.range (raiseMap A T (O.bare i))) := by
  classical
  set D : Submodule R (CableClasses A T) := O.colimitRelations ⊔
    Finset.univ.sup (fun i => LinearMap.range (raiseMap A T (O.bare i))) with hD
  let Φ : CableSum A T α →ₗ[R] CableClasses A T ⧸ D :=
    D.mkQ.comp (DirectSum.toModule R _ _ fun q : Multiplicity α × (ℤ × ℤ) =>
      (DirectSum.lof R _ (fun l => SymmetrizedCable A T l) q.1.1).comp
        ((SymmetrizedCable.mk A T q.1.1).comp
          (DirectSum.lof R _ (fun p => A.space (cable T q.1.1) p) q.2)))
  have hΦ : ∀ (l : Multiplicity α) (e : ℤ × ℤ) (u : A.space (cable T l.1) e),
      Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (l, e) u) =
        D.mkQ (DirectSum.of _ l.1 (SymmetrizedCable.mk A T l.1 (DirectSum.of _ e u))) := by
    intro l e u
    simp only [Φ, LinearMap.comp_apply, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  have hker : cabledRelators A T α ⊆ LinearMap.ker Φ := by
    rintro r (⟨l, σ, E, e, u, hE, rfl⟩ | ⟨l, i, E, x, e, u, hx, hE, rfl⟩ |
      ⟨l, i, E, j, x, e, u, hj, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero]
      congr 2
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨σ, E, e, u, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ]
      refine sub_eq_zero.2 (Eq.trans ?_ (hΦ (l.addPair i) _ _).symm)
      show _ = D.mkQ (DirectSum.of _ (addPair l.1 i) _)
      refine Eq.trans ?_ (congrArg
        (fun z => D.mkQ (DirectSum.of (fun n => SymmetrizedCable A T n) (addPair l.1 i) z))
        (O.eq_born i l.1 E x hx hE e u)).symm
      show D.mkQ (DirectSum.of _ l.1 _) = D.mkQ (DirectSum.of _ (addPair l.1 i) _)
      rw [← raiseMap_of]
      refine (Submodule.Quotient.eq _).2 (le_sup_left (b := Finset.univ.sup fun i =>
        LinearMap.range (raiseMap A T (O.bare i))) (le_iSup (fun i => LinearMap.range (1 - O.up i))
          i ⟨DirectSum.of _ l.1 (SymmetrizedCable.mk A T l.1 (DirectSum.of _ e u)), ?_⟩))
      rw [LinearMap.sub_apply, Module.End.one_apply]
    · obtain ⟨z, hz⟩ := O.mem_range_bare i l.1 E j x hj hE e u
      refine LinearMap.mem_ker.2 ((hΦ (l.addPair i) _ _).trans ?_)
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      show DirectSum.of _ (addPair l.1 i) _ ∈ D
      refine Eq.subst (motive := fun w => DirectSum.of (fun n => SymmetrizedCable A T n)
        (addPair l.1 i) w ∈ D) hz ?_
      rw [← raiseMap_of]
      exact le_sup_right (a := O.colimitRelations)
        (Finset.le_sup (f := fun i => LinearMap.range (raiseMap A T (O.bare i)))
          (Finset.mem_univ i) (LinearMap.mem_range_self _ _))
  have := Submodule.span_le.2 hker ((Submodule.Quotient.mk_eq_zero _).1 h)
  rw [LinearMap.mem_ker, hΦ ⟨k, hk⟩, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- The relations and the images of the bare annuli make up everything when the cabled homology
vanishes at every class. -/
theorem relations_sup_range_eq_top (h : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α)) :
    O.colimitRelations ⊔ Finset.univ.sup (fun i => LinearMap.range (raiseMap A T (O.bare i))) =
      ⊤ := by
  classical
  set D : Submodule R (CableClasses A T) := O.colimitRelations ⊔
    Finset.univ.sup (fun i => LinearMap.range (raiseMap A T (O.bare i))) with hD
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact D.zero_mem
  | add a b ha hb => exact D.add_mem ha hb
  | of k y =>
  refine symmetrizedCable_induction (P := fun y => DirectSum.of _ k y ∈ D)
    (by rw [map_zero]; exact D.zero_mem) (fun a b ha hb => by rw [map_add]; exact D.add_mem ha hb)
    (fun d v => ?_) y
  exact O.of_mem_relations_sup_range (fun _ => rfl)
    (@Subsingleton.elim _ (h fun i => (k.1 i : ℤ) - k.2 i) (CabledHomology.mk k _ d v) 0)

/-- Operators that commute with the dotted annuli keep the relations. -/
theorem mapsTo_colimitRelations {P : Module.End R (CableClasses A T)}
    (h : ∀ i, Commute P (O.up i)) : O.colimitRelations ≤ O.colimitRelations.comap P := by
  refine iSup_le fun i => ?_
  rintro _ ⟨y, rfl⟩
  refine le_iSup (fun i => LinearMap.range (1 - O.up i)) i ⟨P y, ?_⟩
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
  exact congrArg _ (LinearMap.congr_fun (h i).eq y).symm

end CablingOperators

end Ring

namespace CablingOperators

variable [Field R] [CharZero R] {A : Theory.{v} R N} {T : Knot.Tube L}

/-- **A vanishing cabled homology makes the system null.** -/
theorem exists_killing (O : CablingOperators A T)
    (h : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α))
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (v : SymmetrizedCable A T k) :
    ∃ (k' : (Fin m → ℕ) × (Fin m → ℕ))
      (f : SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k'),
      IsAnnulusComposite f ∧ f v = 0 := by
  classical
  set Z := O.colimitRelations with hZ
  have hB : ∀ i, Z ≤ Z.comap (raiseMap A T (O.bare i)) := fun i =>
    O.mapsTo_colimitRelations fun j => (O.born_bare j i).symm
  have hD : ∀ i, Z ≤ Z.comap (levelMap A T (O.dot i)) := fun i =>
    O.mapsTo_colimitRelations fun j => O.dot_born i j
  let t : Fin m → CableClasses A T ⧸ Z →ₗ[R] CableClasses A T ⧸ Z := fun i => Z.mapQ Z _ (hB i)
  let x : Fin m → CableClasses A T ⧸ Z →ₗ[R] CableClasses A T ⧸ Z := fun i => Z.mapQ Z _ (hD i)
  have hx : ∀ i, Function.Semiconj Z.mkQ (levelMap A T (O.dot i)) (x i) := fun i y => rfl
  have key : (⊥ : Submodule R (CableClasses A T ⧸ Z)) = ⊤ := by
    refine Submodule.eq_top_of_weyl_family (T := t) (X := x) (fun i => ?_) (fun i j hij => ?_)
      (fun i j => ?_) (fun i => ?_) Finset.univ (fun i _ y hy => by simp_all)
      (fun i _ y hy => by simp_all) ?_
    · intro q
      obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
      have e := LinearMap.congr_fun (O.dot_bare i i) y
      rw [if_pos rfl, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply] at e
      simp only [t, x, Submodule.mkQ_apply, Submodule.mapQ_apply]
      rw [e, Submodule.Quotient.mk_add, add_right_inj, eq_comm, Submodule.Quotient.eq]
      exact le_iSup (fun i => LinearMap.range (1 - O.up i)) i
        ⟨y, by rw [LinearMap.sub_apply, Module.End.one_apply]⟩
    · intro q
      obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
      have e := LinearMap.congr_fun (O.dot_bare i j) y
      rw [if_neg hij, add_zero] at e
      exact congrArg Z.mkQ e
    · intro q
      obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · exact congrArg Z.mkQ (LinearMap.congr_fun (O.bare_bare i j hij).eq y)
    · intro q
      obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
      have hlev : ∀ n l u, (levelMap A T (O.dot i))^[n] (DirectSum.of _ l u) =
          DirectSum.of _ l ((O.dot i l)^[n] u) := fun n l u => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            levelMap_of]
      obtain ⟨n, hn⟩ : ∃ n, (levelMap A T (O.dot i))^[n] y = 0 := by
        induction y using DirectSum.induction_on with
        | zero => exact ⟨0, rfl⟩
        | of l u =>
          obtain ⟨n, hn⟩ := O.dot_nilpotent i l u
          exact ⟨n, by rw [hlev, hn, map_zero]⟩
        | add a b ha hb =>
          obtain ⟨na, ha⟩ := ha
          obtain ⟨nb, hb⟩ := hb
          refine ⟨nb + na, ?_⟩
          rw [iterate_map_add, Function.iterate_add_apply, ha, iterate_map_zero, zero_add,
            add_comm nb, Function.iterate_add_apply, hb, iterate_map_zero]
      exact ⟨n, by rw [← ((hx i).iterate_right n).eq, hn, map_zero]⟩
    · rw [bot_sup_eq, eq_top_iff]
      have himage : ∀ i, (LinearMap.range (raiseMap A T (O.bare i))).map Z.mkQ ≤
          LinearMap.range (t i) := by
        rintro i _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨Z.mkQ y, rfl⟩
      intro q _
      obtain ⟨y, rfl⟩ := Z.mkQ_surjective q
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
        ((O.relations_sup_range_eq_top h).symm ▸ Submodule.mem_top :
          y ∈ Z ⊔ Finset.univ.sup fun i => LinearMap.range (raiseMap A T (O.bare i)))
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).2 ha, zero_add]
      rw [Finset.sup_eq_iSup] at hb ⊢
      have := Submodule.mem_map_of_mem (f := Z.mkQ) hb
      simp only [Submodule.map_iSup] at this
      exact iSup₂_mono (fun i _ => himage i) this
  refine O.exists_killing_of_mem ((Submodule.Quotient.mk_eq_zero Z).1 ?_)
  exact (Submodule.mem_bot R).1 (key.symm ▸ Submodule.mem_top)

end CablingOperators

end Lasagna

end
