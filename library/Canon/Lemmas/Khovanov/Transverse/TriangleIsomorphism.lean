/-
Lee's isomorphism of the third move in Khovanov homology with its shifts.
-/
import Canon.Diagram.Reidemeister
import Canon.Diagram.TriangleMove
import Canon.Khovanov.CycleClass
import Canon.Lemmas.KhovanovR3.LeeSplitting
import Canon.Lemmas.Khovanov.Transverse.SplittingClass

/-!
# Lee's isomorphism of the third move, on cycles of `H^{i,j}`

Lee's splitting at a third move whose three crossings come last gives an isomorphism of Khovanov
homology with the shifts of the orientations, with its value on the classes of the cycles of the
first part.

## Main results

* `KhovanovB.exists_triangleEquiv`: the isomorphism.
-/

namespace KhovanovB

open Diagram KhovanovR3

universe u

attribute [local instance 2000] ConditionallyCompletePartialOrderSup.toSupSet

/-- **The isomorphism of a third move at the last three crossings.**  In Lee's configuration, with
corresponding crossings of equal signs, the class of a cycle `v + t (δ v) + v'` goes to that of
`J v + t' (δ' (J v)) + J v'`, and every class contains such a cycle; here `J` carries the enhanced
states of the two parts to the states that agree with them outside the triangle, keeps the height
and degree of those of the 1-smoothing of the third crossing and maps these chains onto those of
the other diagram. -/
theorem exists_triangleEquiv (R : Type u) [CommRing R] {D D' : PD} (o : D.Orientation)
    (o' : D'.Orientation)
    (a b c : D.Crossing) (ha : (a : ℕ) + 3 = D.numCrossings) (hb : (b : ℕ) + 2 = D.numCrossings)
    (hc : (c : ℕ) + 1 = D.numCrossings) (x y w : D.Dart) (hx : x.1 = b)
    (hyw : y.1 = a ∧ w.1 = c ∨ y.1 = c ∧ w.1 = a) (hox : D.isOver x = true)
    (hoy : D.isOver y = false) (how : D.isOver w = false) (f : D.Crossing ≃ D'.Crossing)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (r : D.Crossing → ZMod 4)
    (Ψ : D.Dart → D'.Dart) (hΨ : D.IsOmega3At D' x y w f r Ψ)
    (b₁ : (D.resolve c false).Crossing) (hb₁ : (b₁ : ℕ) = b)
    (a₂ : ((D.resolve c false).resolve b₁ false).Crossing) (ha₂ : (a₂ : ℕ) = a)
    (hs : ∀ k, D'.sign o' (f k) = D.sign o k) (i j : ℤ) :
    ∃ (J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
      (e : homology R D o i j ≃ₗ[R] homology R D' o' i j),
      (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
        ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
          (∀ k, S'.state (f k) =
            S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
          (∀ u, u ≠ x → u ≠ y → u ≠ w → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ w →
            S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
          ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
            S'.labelAt (.inr l') = S.labelAt (.inr l)) ∧
      (∀ p q : ℤ, ∀ v ∈ LinearMap.range (resolveIncl R D c true) ⊓ bracketPiece R D p q,
        J v ∈ bracketPiece R D' p q) ∧
      LinearMap.range (resolveIncl R D' (f c) true) ≤
        (LinearMap.range (resolveIncl R D c true)).map J ∧
      (∀ z : shiftedCycles R D o i j, ∃ (z₀ : shiftedCycles R D o i j)
        (v v' : EnhancedState D → R),
        v ∈ LinearMap.range (resolveIncl R D c false ∘ₗ
            resolveIncl R (D.resolve c false) b₁ false ∘ₗ
            resolveIncl R ((D.resolve c false).resolve b₁ false) a₂ true) ∧
        v' ∈ LinearMap.range (resolveIncl R D c true) ∧
        z₀.1 = v + splitOff R D a x false (edgeMap R D b v) + v' ∧
        cycleClass R D o i j z₀ = cycleClass R D o i j z) ∧
      ∀ z : shiftedCycles R D o i j,
        ∀ v ∈ LinearMap.range (resolveIncl R D c false ∘ₗ
            resolveIncl R (D.resolve c false) b₁ false ∘ₗ
            resolveIncl R ((D.resolve c false).resolve b₁ false) a₂ true),
        ∀ v' ∈ LinearMap.range (resolveIncl R D c true),
          z.1 = v + splitOff R D a x false (edgeMap R D b v) + v' →
          ∃ h, e (cycleClass R D o i j z) = cycleClass R D' o' i j
            ⟨J v + splitOff R D' (f a) (f b, x.2 + 2 + r b) false (edgeMap R D' (f b) (J v)) +
              J v', h⟩ := by
  obtain ⟨hxy, hyw', hxw, h1, h2, h3, -, hover, hΨ', hedge', hl⟩ := hΨ
  have hT : IsTriangle D x y w := isTriangle_of_edge hxy hyw' hxw h1 h2 h3
  have hedge : ∀ u, D'.edge (dartEquiv f r u) =
      dartEquiv f r (D.trianglePerm x y w (D.edge (D.trianglePerm x y w u))) := by
    intro u
    have h := hedge' (D.trianglePerm x y w u)
    rw [hΨ', hΨ', trianglePerm_trianglePerm hT] at h
    exact h
  have hL := isLeePosition_of_swaps D.isPlanar D'.isPlanar ha hb hc hx hyw h1 h2 h3 hox hoy how hf
    (Φ := dartEquiv f r) (fun _ => rfl) rfl hedge hover hl
  obtain rfl : Ψ = fun u => dartEquiv f r (D.trianglePerm x y w u) := funext hΨ'
  have hn : D'.numCrossings = D.numCrossings := by
    simpa using (Fintype.card_congr f).symm
  have hfa : (f a : ℕ) = b := (hf a).trans (if_pos rfl)
  have hfb : (f b : ℕ) = a := by
    rw [hf, if_neg (fun h => by rw [h] at hb; omega), if_pos rfl]
  have ht' : splitOff R D' (f a) (f b, x.2 + 2 + r b) false =
      splitOff R D' (f a) (dartEquiv f r (D.opp x)) false := by
    rw [← hx]
    rfl
  obtain ⟨X, Y, J, ρ, hX₀, -, hX, hY, hXi, hYi, hXa, hYa, -, hPQ, hJ, hρ, hmap, hinj, hdeg,
      hcomm⟩ := hL.exists_splitting
    (LinearMap.range (resolveIncl R D c false ∘ₗ resolveIncl R (D.resolve c false) b₁ false ∘ₗ
      resolveIncl R ((D.resolve c false).resolve b₁ false) a₂ true))
    (LinearMap.range (resolveIncl R D c true))
    (LinearMap.range (resolveIncl R D' (f c) false ∘ₗ
      resolveIncl R (D'.resolve (f c) false) ⟨b, by show _ < D'.numCrossings - 1; omega⟩ true ∘ₗ
      resolveIncl R ((D'.resolve (f c) false).resolve
        ⟨b, by show _ < D'.numCrossings - 1; omega⟩ true)
        ⟨a, by show _ < D'.numCrossings - 1 - 1; omega⟩ false))
    (LinearMap.range (resolveIncl R D' (f c) true))
    (fun u => mem_range_resolveIncl_last_three D a b c ha hb hc b₁ hb₁ false a₂ ha₂ true u)
    (fun u => mem_range_resolveIncl R)
    (fun u => mem_range_resolveIncl_last_three D' (f b) (f a) (f c) hL.pos_e_b hL.pos_e_a
      hL.pos_e_c _ hfa.symm true _ hfb.symm false u)
    (fun u => mem_range_resolveIncl R)
    _ _ _ rfl rfl rfl _ _ _ rfl rfl ht'
  have hρJ : ∀ v ∈ LinearMap.range (resolveIncl R D c true), ρ v = J v := fun v hv => by
    simpa using hρ 0 (Submodule.zero_mem _) v hv
  have hle : LinearMap.range (resolveIncl R D c true) ≤ X 0 := hX₀ ▸ le_sup_right
  have hcard : ∀ ε : ℤ, (Finset.univ.filter fun k => D'.sign o' k = ε).card =
      (Finset.univ.filter fun k => D.sign o k = ε).card := fun ε => by
    rw [← Finset.card_map f.toEmbedding]
    congr 1
    ext k
    obtain ⟨k, rfl⟩ := f.surjective k
    simp [hs]
  have key : ∀ p q p' q' : ℤ, p' = p → q' = q →
      ∃ e : bracketHomology R D p q ≃ₗ[R] bracketHomology R D' p' q',
        ∀ (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D p q))
          (y : EnhancedState D' → R), z.1 ∈ X 0 → ρ z.1 = y →
          ∃ h, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨y, h⟩ := by
    rintro p q p' q' rfl rfl
    obtain ⟨e, he⟩ := exists_bracketHomologyEquiv_of_splitting hX hY hXi hYi hXa hYa ρ hmap hinj
      hdeg hcomm p' q'
    refine ⟨e, fun z y hz hr => ?_⟩
    subst hr
    have hmem : ρ z.1 ∈ LinearMap.ker (differential R D') ⊓ bracketPiece R D' p' q' := by
      refine ⟨?_, hdeg p' q' _ ⟨hz, z.2.2⟩⟩
      refine LinearMap.mem_ker.2 ?_
      rw [← hcomm _ hz, LinearMap.mem_ker.1 z.2.1, map_zero]
    exact ⟨hmem, he z hmem hz⟩
  obtain ⟨e, he⟩ := key
    (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (i + (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card)
    (j - (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card)
    (by rw [hcard]) (by rw [hcard, hcard])
  refine ⟨J, e, hJ, fun p q v hv => hρJ v hv.1 ▸ hdeg p q v ⟨hle hv.1, hv.2⟩, hPQ.ge,
    fun z => ?_, fun z v hv v' hv' hz => he z _ ?_ ?_⟩
  · obtain ⟨z₀, hz₀, hcls⟩ := exists_mem_first_of_splitting hX hXi hXa z
    obtain ⟨u, hu, v', hv', huv⟩ := Submodule.mem_sup.1 (hX₀ ▸ hz₀)
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨z₀, v, v', hv, hv', huv.symm, hcls⟩
  · rw [hX₀, hz]
    exact Submodule.add_mem_sup ⟨v, hv, rfl⟩ hv'
  · rw [hz, hρ v hv v' hv']

end KhovanovB
