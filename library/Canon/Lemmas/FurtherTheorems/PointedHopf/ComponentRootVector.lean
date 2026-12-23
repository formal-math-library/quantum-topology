import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Form
import Canon.Lemmas.FurtherTheorems.PointedHopf.ComponentQuantumGroup
import Canon.Lemmas.FurtherTheorems.PointedHopf.Letters
import Canon.Lemmas.FurtherTheorems.PointedHopf.Subword
import Canon.Lemmas.QuantumGroup.RootVectorMap

/-!
# The root vectors of a component

Let a set of vertices of a Cartan datum have no edges to the other vertices.  The root vector of a
position of a word, whose letter lies in this set, is the root vector for the Cartan datum of the
set and the letters of the word there.

## Main statements

* `FurtherTheorems.PointedHopf.rootVectorE_subword`: in any algebra.
* `FurtherTheorems.PointedHopf.toSpec_incl_eq_posRootVector_iff`,
  `FurtherTheorems.PointedHopf.lift_E_incl_eq_posRootVector_iff`: its preimages in the free algebra.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra
open GarsideBaxter.FiniteGeneration.Pointed (toSpec)

namespace FurtherTheorems.PointedHopf

variable {ι k : Type*} {p : ι → Prop}

section Symbols

variable [CommRing k]

variable (k p) in
/-- The symbols of the vertices with the property among all symbols. -/
def symbolIncl : FreeAlgebra k ({i // p i} ⊕ {i // p i} ⊕ {i // p i} ⊕ {i // p i}) →ₐ[k]
    FreeAlgebra k (ι ⊕ ι ⊕ ι ⊕ ι) :=
  lift k (FreeAlgebra.ι k ∘
    Sum.map Subtype.val (Sum.map Subtype.val (Sum.map Subtype.val Subtype.val)))

variable [DecidableEq ι] {C : CartanDatum ι} (hp : ∀ i j, p i → ¬p j → C.cartan i j = 0) (v : kˣ)
  {w : List ι}

/-- The substitution of a vertex with the property. -/
theorem braidSubst_symbolIncl (i : {i // p i}) (x) :
    braidSubst k v C i (symbolIncl k p x) =
      symbolIncl k p (braidSubst k v (restrictCartan C p) i x) := by
  refine DFunLike.congr_fun (f := (braidSubst k v C i).comp (symbolIncl k p))
    (g := (symbolIncl k p).comp (braidSubst k v (restrictCartan C p) i))
    (FreeAlgebra.hom_ext (funext fun y => ?_)) x
  rcases y with j | j | j | j
  · by_cases hj : j = i
    · simp [braidSubst, symbolIncl, hj]
    · have hj' : (j : ι) ≠ i := fun e => hj (Subtype.ext e)
      simp [braidSubst, symbolIncl, hj, hj', map_dividedPower_of_commRing]
  · by_cases hj : j = i
    · simp [braidSubst, symbolIncl, hj]
    · have hj' : (j : ι) ≠ i := fun e => hj (Subtype.ext e)
      simp [braidSubst, symbolIncl, hj, hj', map_dividedPower_of_commRing]
  · simp [braidSubst, symbolIncl]
  · simp [braidSubst, symbolIncl]

include hp in
/-- The substitution of a vertex without the property. -/
theorem braidSubst_symbolIncl_of_not {i : ι} (hi : ¬p i) (x) :
    braidSubst k v C i (symbolIncl k p x) = symbolIncl k p x := by
  refine DFunLike.congr_fun (f := (braidSubst k v C i).comp (symbolIncl k p))
    (FreeAlgebra.hom_ext (funext fun y => ?_)) x
  have h0 : ∀ j : {i // p i}, C.cartan i j = 0 := fun j =>
    C.cartan_eq_zero_symm (hp j i j.2 hi)
  have hne : ∀ j : {i // p i}, (j : ι) ≠ i := fun j e => hi (e ▸ j.2)
  rcases y with j | j | j | j <;> simp [braidSubst, symbolIncl, h0, hne, dividedPower_zero]

variable [DecidablePred p]
include hp

/-- The substitutions of a word are those of its letters with the property. -/
theorem foldr_braidSubst_symbolIncl (u : List ι) (x) :
    u.foldr (fun i x => braidSubst k v C i x) (symbolIncl k p x) =
      symbolIncl k p
        ((subword p u).foldr (fun i x => braidSubst k v (restrictCartan C p) i x) x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.foldr_cons, ih]
    by_cases hi : p i
    · rw [subword_cons_of_pos p hi, List.foldr_cons, ← braidSubst_symbolIncl]
    · rw [subword_cons_of_neg p hi, braidSubst_symbolIncl_of_not hp v hi]

/-- **The root vector of a letter with the property only sees such letters.** -/
theorem rootVectorE_subword {B : Type*} [Ring B] [Algebra k B] (e f g ginv : ι → B)
    (r : Fin w.length) (h : p (w.get r)) :
    rootVectorE v C e f g ginv w r =
      rootVectorE v (restrictCartan C p) (fun i => e i) (fun i => f i) (fun i => g i)
        (fun i => ginv i) (subword p w) (subPos r h) := by
  have hl : (lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))).comp (symbolIncl k p) =
      lift k (Sum.elim (fun i : {i // p i} => e i) (Sum.elim (fun i : {i // p i} => f i)
        (Sum.elim (fun i : {i // p i} => g i) fun i : {i // p i} => ginv i))) :=
    FreeAlgebra.hom_ext (funext fun y => by rcases y with j | j | j | j <;> simp [symbolIncl])
  have hs : FreeAlgebra.ι k (Sum.inl (w.get r)) =
      symbolIncl k p (FreeAlgebra.ι k (Sum.inl ⟨w.get r, h⟩)) := by simp [symbolIncl]
  rw [rootVectorE, rootVectorE, hs, foldr_braidSubst_symbolIncl hp, ← AlgHom.comp_apply, hl,
    take_subPos, get_subPos]

end Symbols

variable [Field k] [DecidableEq ι] [DecidablePred p] {C : CartanDatum ι}
  (hp : ∀ i j, p i → ¬p j → C.cartan i j = 0) (ζ : kˣ) {w : List ι}
  (u : FreeAlgebra k {i // p i}) (r : Fin w.length) (h : p (w.get r))
include hp

/-- The preimages of the root vector of a letter with the property only see such letters, in an
algebra with a retract that contains the generators of these letters. -/
theorem lift_incl_eq_rootVectorE_iff {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
    {e f g ginv : ι → B} {e' f' g' ginv' : {i // p i} → B'} (φ : B' →ₐ[k] B) (ψ : B →ₐ[k] B')
    (hφ : ∀ i, φ (e' i) = e i ∧ φ (f' i) = f i ∧ φ (g' i) = g i ∧ φ (ginv' i) = ginv i)
    (hψ : ∀ i : {i // p i}, ψ (e i) = e' i ∧ ψ (f i) = f' i ∧ ψ (g i) = g' i ∧
      ψ (ginv i) = ginv' i) :
    lift k e (incl u) = rootVectorE ζ C e f g ginv w r ↔
      lift k e' u = rootVectorE ζ (restrictCartan C p) e' f' g' ginv' (subword p w)
        (subPos r h) := by
  have h1 : φ (lift k e' u) = lift k e (incl u) := by
    refine DFunLike.congr_fun (f := φ.comp (lift k e')) (g := (lift k e).comp incl) ?_ u
    exact FreeAlgebra.hom_ext (funext fun i => by simp [hφ])
  have h2 : ψ (lift k e (incl u)) = lift k e' u := by
    refine DFunLike.congr_fun (f := ψ.comp ((lift k e).comp incl)) (g := lift k e') ?_ u
    exact FreeAlgebra.hom_ext (funext fun i => by simp [hψ])
  rw [rootVectorE_subword hp ζ e f g ginv r h]
  refine ⟨fun h0 => h2.symm.trans ((congrArg ψ h0).trans ?_),
    fun h0 => h1.symm.trans ((congrArg φ h0).trans ?_)⟩
  · rw [map_rootVectorE]
    simp only [hψ]
  · rw [map_rootVectorE]
    simp only [hφ]

/-- **The preimages of a root vector only depend on the component of its letter.** -/
theorem toSpec_incl_eq_posRootVector_iff :
    toSpec C ζ (incl u) = deConciniKacSpecialization.posRootVector k C ζ w r ↔
      toSpec (restrictCartan C p) ζ u = deConciniKacSpecialization.posRootVector k
        (restrictCartan C p) ζ (subword p w) (subPos r h) := by
  obtain ⟨φ, hE, hF, hK⟩ := exists_specIncl (k := k) hp ζ
  obtain ⟨ψ, hE', hF', hK'⟩ := exists_specRestr (k := k) hp ζ
  exact lift_incl_eq_rootVectorE_iff hp ζ u r h φ ψ
    (fun i => by simp only [hE, hF, hK, Finsupp.mapDomain_single, and_self])
    fun i => by simp [hE', hF', hK', subtypeDomain_single, i.2]

/-- The same for the quantized enveloping algebra at `ζ` that is given by generators and
relations. -/
theorem lift_E_incl_eq_posRootVector_iff :
    lift k (Uq.E k ζ (RootDatum.rootLattice C)) (incl u) = Uq.posRootVector k ζ C w r ↔
      lift k (Uq.E k ζ (RootDatum.rootLattice (restrictCartan C p))) u =
        Uq.posRootVector k ζ (restrictCartan C p) (subword p w) (subPos r h) := by
  obtain ⟨φ, hE, hF, hK⟩ := exists_uqIncl hp k ζ
  obtain ⟨ψ, hE', hF', hK'⟩ := exists_uqRestr hp k ζ
  exact lift_incl_eq_rootVectorE_iff hp ζ u r h φ ψ
    (fun i => by simp only [hE, hF, hK, Finsupp.mapDomain_single, and_self])
    fun i => by simp [hE', hF', hK', subtypeDomain_single, i.2]

end FurtherTheorems.PointedHopf
