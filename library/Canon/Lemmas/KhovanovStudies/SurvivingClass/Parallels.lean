/-
Classes of parallels that survive in the cabled homology, for every level.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.KhovanovStudies.SurvivingClass.Theory
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.EmptyFilling

/-!
# Surviving classes of parallels

In the product of the shifted product algebra with its part on empty surfaces no label of the
round unknot is a dot: that part tells the empty surface from a sphere, whatever the label.
So the cabled homology has no relators of dotted annuli, and those of annuli with fewer dots land
in cables with a pair of copies of opposite directions.  A cable without such a pair keeps all
its classes of the second factor, for every level `N`, every tube and every class `α`.

## Main results

* `KhovanovStudies.SurvivingClass.not_isDot`: the product has no dots.
* `KhovanovStudies.SurvivingClass.exists_functional`: the value at one bidegree of one such cable
  vanishes on all relators.
* `KhovanovStudies.SurvivingClass.mk_ne_zero`: a class with such a value is not zero.
* `KhovanovStudies.SurvivingClass.mk_not_mem_span_others`: it is no combination of classes of other
  cables and bidegrees.
* `KhovanovStudies.SurvivingClass.exists_mk_ne_zero`: in every bidegree the parallels of a class `α`
  have a class that is not zero.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace KhovanovStudies.SurvivingClass

attribute [local instance] optionOrder

variable (R : Type) [CommRing R] (N : ℕ)

/-- **No label is a dot**: the empty surface has the value `1` in the first factor, and a sphere
with a ball has the value `0`. -/
theorem not_isDot [Nontrivial R] (x : (theory R N).space roundUnknot (0, (N : ℤ) - 1)) :
    ¬ (theory R N).IsDot x := by
  intro hx
  obtain ⟨C, hC, -⟩ := CapDiagram.exists_cap
  let Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink :=
    { ball := fun e => e.elim
      surface := Surface.empty
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := Set.empty_subset _
      crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
        by simp [OrientedFramedLink.empty]⟩
      boundary_eq' := by simp [Surface.empty] }
  exact cap_ne_empty R N C Z rfl _ _ (hx C hC Z rfl)

variable {R N} {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) {α : Fin m → ℤ}

/-- **The value at one bidegree of a cable without opposite copies** vanishes on the relators of
the cabled homology and on the classes of the other cables and bidegrees. -/
theorem exists_functional [Nontrivial R] (k : Multiplicity α)
    (hk : ∀ i, k.1.1 i = 0 ∨ k.1.2 i = 0) (d : ℤ × ℤ) :
    ∃ φ : CableSum (theory R N) T α →ₗ[R] R,
      (∀ r ∈ cabledRelators (theory R N) T α, φ r = 0) ∧
      (∀ v : (theory R N).space (cable T k.1) d,
        φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
          (theory R N).space (cable T q.1.1) q.2) (k, d) v) = v.2) ∧
      ∀ q, q ≠ (k, d) → ∀ v, φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
        (theory R N).space (cable T q.1.1) q.2) q v) = 0 := by
  classical
  let value : ∀ q : Multiplicity α × (ℤ × ℤ),
      (theory R N).space (cable T q.1.1) q.2 →ₗ[R] R := fun q =>
    if q = (k, d) then
      LinearMap.snd R ((EmptySurfaces.restrict (ShiftedTheory.shiftedTheory R N)).space (cable T q.1.1) q.2) R
    else 0
  let φ : CableSum (theory R N) T α →ₗ[R] R := DirectSum.toModule R _ R value
  have hof : ∀ q v, φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
      (theory R N).space (cable T q.1.1) q.2) q v) = if q = (k, d) then v.2 else 0 := by
    intro q v
    refine (DirectSum.toModule_lof (φ := value) R q v).trans ?_
    by_cases h : q = (k, d)
    · exact (LinearMap.congr_fun (if_pos h) v).trans (if_pos h).symm
    · exact (LinearMap.congr_fun (if_neg h) v).trans (if_neg h).symm
  have hpair : ∀ (l : Multiplicity α) (i : Fin m) (q : ℤ × ℤ), (l.addPair i, q) ≠ (k, d) := by
    intro l i q h
    have e : (l.addPair i).1 = k.1 := congrArg Subtype.val (congrArg Prod.fst h)
    rcases hk i with h0 | h0
    · exact absurd ((congrFun (congrArg Prod.fst e) i).trans h0)
        (by simp [Multiplicity.addPair, Lasagna.addPair])
    · exact absurd ((congrFun (congrArg Prod.snd e) i).trans h0)
        (by simp [Multiplicity.addPair, Lasagna.addPair])
  refine ⟨φ, ?_, fun v => (hof (k, d) v).trans (if_pos rfl), fun q hq v => (hof q v).trans (if_neg hq)⟩
  rintro r (⟨l, b, E, p, v, hE, rfl⟩ | ⟨l, i, E, x, p, v, hx, -, rfl⟩ |
    ⟨l, i, E, j, x, p, v, -, -, rfl⟩)
  · have hdeg : (E.surface.degree N fun _ : Unit => p) = p := by
      simp [Surface.degree, hE.eulerCharacteristic_eq]
    refine (map_sub φ _ _).trans (sub_eq_zero.2 ((hof (l, p) v).trans
      (Eq.trans ?_ (hof (l, E.surface.degree N fun _ : Unit => p) _).symm)))
    exact if_congr (by rw [hdeg]) (snd_evaluate (R := R) E p v.1 v.2).symm rfl
  · exact absurd hx (not_isDot R N x)
  · exact (hof (l.addPair i, _) _).trans (if_neg (hpair l i _))

/-- **The class survives**: a class of a cable without opposite copies whose second component is
not zero is not zero in the cabled homology. -/
theorem mk_ne_zero [Nontrivial R] (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hkα : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) (d : ℤ × ℤ)
    (v : (theory R N).space (cable T k) d) (hv : v.2 ≠ (0 : R)) :
    (CabledHomology.mk k hkα d v : CabledHomology (theory R N) T α) ≠ 0 := by
  obtain ⟨φ, hφ, heq, -⟩ := exists_functional (R := R) (N := N) T ⟨k, hkα⟩ hk d
  intro h
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 h
  exact hv ((heq v).symm.trans ((Submodule.span_le (p := LinearMap.ker φ)).2 hφ hmem))

/-- **The bidegree and cable are its own**: such a class is no combination of the classes of the
other cables and bidegrees. -/
theorem mk_not_mem_span_others [Nontrivial R] (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hkα : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) (d : ℤ × ℤ)
    (v : (theory R N).space (cable T k) d) (hv : v.2 ≠ (0 : R)) :
    (CabledHomology.mk k hkα d v : CabledHomology (theory R N) T α) ∉
      Submodule.span R {y | ∃ k' hk' d' v', (k', d') ≠ (k, d) ∧
        y = CabledHomology.mk (A := theory R N) (T := T) (α := α) k' hk' d' v'} := by
  obtain ⟨φ, hφ, heq, hne⟩ := exists_functional (R := R) (N := N) T ⟨k, hkα⟩ hk d
  let ψ : CabledHomology (theory R N) T α →ₗ[R] R :=
    Submodule.liftQ _ φ ((Submodule.span_le (p := LinearMap.ker φ)).2 hφ)
  intro h
  refine hv ((heq v).symm.trans ?_)
  refine ((Submodule.span_le (p := LinearMap.ker ψ)).2 ?_ h : ψ _ = 0)
  rintro y ⟨k', hk', d', v', hne', rfl⟩
  refine hne (⟨k', hk'⟩, d') (fun e => hne' ?_) v'
  exact congrArg (fun q : Multiplicity α × (ℤ × ℤ) => (q.1.1, q.2)) e

/-- **In every bidegree** the parallels of a class `α`, all directed alike on each component,
have a class that is not zero in the cabled homology. -/
theorem exists_mk_ne_zero [Nontrivial R] (α : Fin m → ℤ) (d : ℤ × ℤ) :
    ∃ v : (theory R N).space (cable T (fun i => (α i).toNat, fun i => (-α i).toNat)) d,
      (CabledHomology.mk (fun i => (α i).toNat, fun i => (-α i).toNat)
          (fun _ => Int.toNat_sub_toNat_neg _) d v :
        CabledHomology (theory R N) T α) ≠ 0 := by
  let w : R := 1
  let v : (theory R N).space (cable T (fun i => (α i).toNat, fun i => (-α i).toNat)) d := (0, w)
  exact ⟨v, mk_ne_zero T (fun i => (α i).toNat, fun i => (-α i).toNat)
    (fun i => Int.toNat_sub_toNat_neg _) (fun i => by dsimp only; omega) d v (one_ne_zero (α := R))⟩

end KhovanovStudies.SurvivingClass

end
