/-
The double bracket and the self-intersection map in the coordinates of rays.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.KappaIdentities

/-!
# Based loops in ray coordinates

Free coordinates on the fundamental group of a planar surface whose letters are loops around the
holes, in any order, and whose product is the outer circle, differ from those of a standard system
by an automorphism that commutes with the double bracket and the self-intersection map of words.
So both maps of the surface are those of words in these coordinates, too.

## Main results

* `FurtherTheory.GoldmanTuraev.kappa_symm_eq`, `FurtherTheory.GoldmanTuraev.mu_symm_eq`.
-/

open FreeGroup (of)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]

/-- An equivariant homomorphism commutes with the double bracket of the self-intersection map. -/
theorem intersectionBracket_map {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (hφ : IsEquivariant K φ) (a b : FreeGroup (Fin n)) :
    intersectionBracket K (φ a) (φ b) = push K (Prod.map φ φ) (intersectionBracket K a b) := by
  simp only [intersectionBracket, swappedBracket, hφ.doubleBracket, push_swap_map, map_add,
    map_sub, map_neg, map_smul, push_single, Prod.map_apply, map_mul, map_one]

/-- An equivariant homomorphism commutes with the self-intersection map. -/
theorem selfIntersection_map {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (hφ : IsEquivariant K φ) (a : FreeGroup (Fin n)) :
    selfIntersection K (φ a) =
      push K (Prod.map (ConjClasses.map φ) φ) (selfIntersection K a) := by
  have h : ∀ a, ConjClasses.map φ (ConjClasses.mk a) = ConjClasses.mk (φ a) := fun _ => rfl
  simp only [selfIntersection, hφ.basedCobracket, map_add, map_sub, map_neg, map_smul,
    push_single, Prod.map_apply, h, map_one]

variable [CharZero K] {P : PlanarSurface n} {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ)
  {σ : Fin n → Fin n} {e : P.Pi ≃* FreeGroup (Fin n)}
  (hhole : ∀ i, P.classOf (e.symm (of (σ i))) = P.holeClass i)
  (houter : e.symm (List.ofFn of).prod = P.outerLoop)

include hγ hhole houter

variable (K) in
omit [CharZero K] in
/-- The change of coordinates is equivariant. -/
theorem isEquivariant_change : IsEquivariant K (e.toMonoidHom.comp (FreeGroup.lift γ)) := by
  refine isEquivariant_of_prod_eq K
    (exists_isConj_change hγ hhole (congrArg P.classOf houter)).1 ?_
  rw [MonoidHom.comp_apply, map_list_prod, List.map_ofFn,
    show ⇑(FreeGroup.lift γ) ∘ of = γ from funext fun i => FreeGroup.lift_apply_of, hγ.2.2,
    ← houter]
  exact e.apply_symm_apply _

variable {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)

include hl hr hof

/-- **The double bracket in ray coordinates.** -/
theorem kappa_symm_eq (a b : FreeGroup (Fin n)) :
    κ (e.symm a) (e.symm b) =
      Finsupp.mapDomain (Prod.map e.symm e.symm) (intersectionBracket K a b) := by
  have hsymm : ∀ a, e.symm ((e.toMonoidHom.comp (FreeGroup.lift γ)) a) = FreeGroup.lift γ a :=
    fun a => e.symm_apply_apply _
  obtain ⟨a, rfl⟩ : ∃ a', (e.toMonoidHom.comp (FreeGroup.lift γ)) a' = a :=
    (e.surjective.comp hγ.1.2) a
  obtain ⟨b, rfl⟩ : ∃ b', (e.toMonoidHom.comp (FreeGroup.lift γ)) b' = b :=
    (e.surjective.comp hγ.1.2) b
  rw [intersectionBracket_map (isEquivariant_change K hγ hhole houter), hsymm, hsymm,
    kappa_eq hγ hl hr hof, push, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f _) (funext fun q =>
    Prod.ext (hsymm q.1).symm (hsymm q.2).symm)

/-- **The self-intersection map in ray coordinates.** -/
theorem mu_symm_eq {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
    (hμ : ∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
      Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
        Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y))
    (hμ0 : ∀ i, μ (γ i) = 0) (a : FreeGroup (Fin n)) :
    μ (e.symm a) = Finsupp.mapDomain (Prod.map (classMap e.symm.toMonoidHom) e.symm)
      (selfIntersection K a) := by
  have hval := kappa_symm_eq hγ hhole houter hl hr hof
  have heq := isEquivariant_change K hγ hhole houter
  set φ := e.toMonoidHom.comp (FreeGroup.lift γ)
  have hof' : ∀ i, e.symm (φ (of i)) = γ i := fun i =>
    (e.symm_apply_apply _).trans FreeGroup.lift_apply_of
  set c := classMap (P := P) e.symm.toMonoidHom
  have hc : ∀ a, c (ConjClasses.mk a) = P.classOf (e.symm a) := fun _ => rfl
  obtain ⟨a, rfl⟩ : ∃ a', φ a' = a := (e.surjective.comp hγ.1.2) a
  refine sub_eq_zero.1 (eq_zero_of_mul_rule
    (fun a => μ (e.symm (φ a)) - Finsupp.mapDomain (Prod.map c e.symm) (selfIntersection K (φ a)))
    (fun a => Finsupp.mapDomain.addMonoidHom fun q => (q.1, e.symm (φ a) * q.2))
    (fun b => Finsupp.mapDomain.addMonoidHom fun q => (q.1, q.2 * e.symm (φ b)))
    (fun a b => ?_) (fun m => ?_) (fun a => ?_) (fun i => ?_) a)
  · simp only [map_mul, hμ, hval, selfIntersection_mul, joinTerm_eq, Finsupp.mapDomain_add, push,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, map_sub,
      Finsupp.mapDomain.addMonoidHom_apply]
    unfold loopL loopR
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, Prod.map_snd, map_mul, hc]
    abel
  · show Finsupp.mapDomain (fun q => (q.1, q.2 * e.symm (φ 1))) m = m
    simp only [map_one, mul_one]
    exact Finsupp.mapDomain_id
  · exact Finsupp.mapDomain_injective fun p q h => by simpa [Prod.ext_iff] using h
  · rw [selfIntersection_map heq, selfIntersection_of, map_zero, Finsupp.mapDomain_zero, hof',
      hμ0, sub_self]

end FurtherTheory.GoldmanTuraev

end
