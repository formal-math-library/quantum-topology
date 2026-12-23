import Canon.Lemmas.GeometricCanonicalBasis.AcyclicFrame
import Canon.Lemmas.GeometricCanonicalBasis.RepeatedLetters
import Canon.Lemmas.GeometricCanonicalBasis.WordAction
import Canon.Lemmas.GeometricCanonicalBasis.WordDimension

/-!
# Frames exist for quivers without oriented cycles

The complexes `L_w` of complete flags on the spaces of representations of a quiver without oriented
cycles are inverse images of complexes on schemes of representations with a subrepresentation, on
which the algebra of the quiver acts. So they are direct sums of shifts of complexes that belong to
the members of the canonical basis.

## Main results

* `exists_isFrame_of_lt`: the frames.
-/

universe u

open CategoryTheory CategoryTheory.Limits QuantumGroup KLRAlgebra

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {d : I → ℕ}

omit [Finite I] [Finite Ω] in
/-- In the Cartan datum of a graph without loops every vertex pairs with itself to two. -/
theorem pairing_graphCartanDatum_self (hloop : ∀ h, out h ≠ inn h) (i : I) :
    (graphCartanDatum out inn hloop).pairing i i = 2 := by
  rw [CartanDatum.pairing, CartanDatum.cartan_diag]
  rfl

omit [Finite I] in
/-- The pairing of the Cartan datum of a graph in terms of the numbers of arrows. -/
theorem pairing_graphCartanDatum_of_ne (hloop : ∀ h, out h ≠ inn h) {i j : I} (h : i ≠ j) :
    (graphCartanDatum out inn hloop).pairing i j =
      -((Nat.card {h // out h = j ∧ inn h = i} + Nat.card {h // out h = i ∧ inn h = j} : ℕ) :
        ℤ) := by
  classical
  have := Fintype.ofFinite Ω
  have hcard : Nat.card {h // s(out h, inn h) = s(i, j)} =
      Nat.card {h // out h = j ∧ inn h = i} + Nat.card {h // out h = i ∧ inn h = j} := by
    simp only [Sym2.eq_iff, Nat.card_eq_fintype_card, or_comm (a := _ = i ∧ _)]
    refine Fintype.card_subtype_or_disjoint _ _ (Pi.disjoint_iff.2 fun e => ?_)
    exact Prop.disjoint_iff.2 fun h' => h (h'.2.1.symm.trans h'.1.1)
  rw [← hcard, CartanDatum.pairing, graphCartanDatum]
  simp [h]

open Classical in
/-- For a quiver whose arrows increase a linear order of its vertices there are frames. -/
theorem exists_isFrame_of_forall_lt {O : Type*} [LinearOrder O] {r : I → O} {C : CartanDatum I}
    (hℓ : (ℓ : k) ≠ 0) (hloop : ∀ h, out h ≠ inn h) (hC : C = graphCartanDatum out inn hloop)
    (hlt : ∀ h, r (out h) < r (inn h)) (d : I → ℕ) :
    ∃ M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d), IsFrame C M := by
  subst hC
  let ν : Multiset I := Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm d)
  have hν : Multiset.toFinsupp ν = Finsupp.equivFunOnFinite.symm d := Finsupp.toMultiset_toFinsupp _
  have : Fact (∀ i, (graphCartanDatum out inn hloop).pairing i i = 2) :=
    ⟨pairing_graphCartanDatum_self hloop⟩
  have hw (i : Seq ν) : ∑ r, flagType (fun r => (i.1 r, 1)) r = d := by
    ext j
    have h := DFunLike.congr_fun hν j
    rw [Multiset.toFinsupp_apply, ← i.2, Multiset.count_map] at h
    refine Eq.trans ?_ h
    simp [flagType, Pi.single_apply, Finset.card_def, Finset.sum_apply]
  obtain ⟨M, hM⟩ := exists_iso_flagComplex (k := k) (ℓ := ℓ) (out := out) (inn := inn)
    (C := graphCartanDatum out inn hloop) (Γ := reverseQuiver out inn) (r := OrderDual.toDual ∘ r)
    (fun i j _ h => by
      obtain ⟨e, rfl, rfl⟩ := (Nat.card_ne_zero.1 h).1
      exact hlt e)
    (fun i j => pairing_graphCartanDatum_of_ne hloop) hν fun D => by
      obtain ⟨N, hN⟩ : ∃ N, ∀ i, d i ≤ N := ⟨_, fun i => Finite.le_ciSup d i⟩
      let N' := N + 3 + Multiset.card ν + D
      have hd : (fun i => N' - d i) + d = fun _ => N' :=
        funext fun i => Nat.sub_add_cancel ((hN i).trans (by omega))
      choose q hq using fun i : Seq ν => exists_isWordMap (out := out) (inn := inn) (k := k)
        (N := fun _ => N') (t := fun i => N' - d i) (hw i)
      obtain ⟨φ, hφ, hφ'⟩ := exists_isQuiverAction_wordComplex (D := D) hℓ hloop
        (pairing_graphCartanDatum_self hloop) (fun i j => pairing_graphCartanDatum_of_ne hloop) hw
        (by omega) (fun i => (hN i).trans (by omega)) (by omega) hq
      obtain ⟨f, c, hf⟩ := exists_pullback_wordComplex (out := out) (inn := inn) hℓ hd
      exact ⟨_, f, c, _, _, φ, fun _ => N', hφ, hφ', fun i j s => (finrank_hom_wordComplex hℓ hloop
        (hw i) (hw j) hd (hq i) (hq j) s).imp id le_of_eq, fun i => hf (hw i) (hq i)⟩
  exact ⟨M, isFrame_of_iso_flagComplex (fun _ => rfl) hM
    (fun w w' hw hw' => finrank_hom_flagComplex hℓ hloop hw hw') fun ν =>
      exists_flagComplex_iso hℓ (fun _ => rfl) hloop ν⟩

/-- For a quiver without oriented cycles there are frames. -/
theorem exists_isFrame_of_lt [LinearOrder I] {C : CartanDatum I} (hℓ : (ℓ : k) ≠ 0)
    (hloop : ∀ h, out h ≠ inn h) (hC : C = graphCartanDatum out inn hloop)
    (hlt : ∀ h, out h < inn h) (d : I → ℕ) :
    ∃ M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d), IsFrame C M :=
  exists_isFrame_of_forall_lt (r := id) hℓ hloop hC hlt d

end ComparisonTheorems.GeometricCanonicalBasis
