/-
The power of a Reidemeister move with one pigment, read off a move map with two.
-/
import Canon.Lemmas.FloerLinks.Locality.RootPowers
import Canon.Lemmas.FloerLinks.RootValue.DiscEuler
import Canon.Lemmas.FloerLinks.RootValue.MovePowers

/-!
# Powers of moves with one pigment

The normalised piece of a move map fixes the power of the value of a sphere by its Euler
characteristic.  Pieces of discs between the oriented resolutions have one Euler characteristic
whatever the number of pigments, and with two pigments the degree fixes that power.  So a move
with one pigment between diagrams that have one with two has the power of degree zero.

## Main results

* `FloerLinks.RootValue.exists_isRootNormal_piecePower`: the power of a normalised move.
* `FloerLinks.RootValue.exists_two_mul_eq_of_moveMap_two`: **the power with one pigment.**
-/

open GlFoam FoamCat

namespace FloerLinks.RootValue

open TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a k k' : ℕ}

/-- A move read backwards is a move. -/
theorem isMoveKind_swap (h : IsMoveKind a k k') : IsMoveKind a k' k := by
  unfold IsMoveKind at h ⊢
  omega

/-- A balanced map has every power with which it is root normal. -/
theorem isRootBalanced_of_isRootNormal {f : GradedChainMap N D D' 0} {p q : ℤ}
    (hq : IsRootBalanced q f) (hp : IsRootNormal p f) : IsRootBalanced p f := fun hD hD' b => by
  have e : rootFactor p D D' b = rootFactor q D D' b :=
    (hp hD b).symm.trans (hq.isRootNormal hD' hD b)
  rw [e]
  exact hq hD hD' b

/-- **The power of a normalised move**: that of a foam that realises a piece of discs between the
oriented resolutions. -/
theorem exists_isRootNormal_piecePower {φ : GradedChainMap N D D' 0}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hA : AgreeOutside D D' U m)
    (hk : IsMoveKind a k k') (hs : IsMoveShape D U m a k) (hs' : IsMoveShape D' U m a k')
    (hf : IsLocalMapWith U m tf φ) (hn : IsNormalized U m (a = 3) φ) :
    ∃ (T : LocalTerm N)
      (W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))),
      IsDiscFoam U T W ∧ IsRootNormal (piecePower W) φ := by
  obtain ⟨T, W, hT, hW, hcomp⟩ := exists_foam_of_isNormalized hn
  obtain ⟨hU, hUc, hne, hD, hD', hfit, hfit', -, -⟩ := id hA
  have h1 := thickness_orientedState hD
  have h1' := thickness_orientedState hD'
  refine ⟨T, W, ⟨hU, hUc.isClosed, hW, fun x hx => (hT.2.2 x hx).1,
    Locality.isArcEnd_orientedState hU hne hfit hD,
    Locality.isArcEnd_orientedState hU hne hfit' hD', h1, h1',
    outerSegments_resolution_congr hA _ _ sameOuter_orientedState⟩, ?_⟩
  obtain ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (a = 1 ∧ k = 0 ∧ k' = 1) ∨ (a = 1 ∧ k = 1 ∧ k' = 0) ∨ (a = 2 ∧ k = 0 ∧ k' = 2) ∨
        (a = 2 ∧ k = 2 ∧ k' = 0) ∨ (a = 3 ∧ k = 3 ∧ k' = 3) := by
    unfold IsMoveKind at hk
    omega
  case inl | inr.inr.inl =>
    exact isRootNormal_of_carriesFunctional
      (carriesFunctional_piecePower hA hf (isRankedInside_of_crossingless hU hne hfit hs) hT hW
        hcomp)
  case inr.inl | inr.inr.inr.inl =>
    exact isRootNormal_of_carriesVector hD' fun _ =>
      carriesVector_piecePower hA hf (isRankedInside_of_crossingless hU hne hfit' hs') hT hW hcomp
  rw [show ((3 : ℕ) = 3) = True from eq_self 3] at hT
  exact isRootNormal_of_carriesFunctional (carriesFunctional_piecePower hA hf
    (isRankedInside_of_thirdMove hU hne hD hfit hs (exists_linked_bottom_of_through hU hW hT h1))
    hT hW hcomp)

/-- The writhes differ in parity as the numbers of crossings do. -/
theorem even_sum_crossingSign_sub (h : Even ((D'.numCrossings : ℤ) - D.numCrossings)) :
    Even ((∑ c, D'.crossingSign c) - ∑ c, D.crossingSign c) := by
  have key : ∀ X : DrawnDiagram, Even (∑ c, X.crossingSign c) ↔ Even (X.numCrossings : ℤ) :=
    fun X => by
      have h₂ : Even (∑ c, (X.crossingSign c + 1)) := Finset.even_sum _ fun c _ => by
        unfold DrawnDiagram.crossingSign
        split_ifs <;> decide
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one] at h₂
      exact Int.even_add.1 h₂
  rwa [Int.even_sub, key, key, ← Int.even_sub]

/-- The plain direction of a first move is one of the two. -/
theorem false_of_plain_both (hk : IsMoveKind 1 k k') (hs : IsMoveShape D U m 1 k)
    (hs' : IsMoveShape D' U m 1 k') (h : IsPlainDirection D D' m 1 k)
    (h' : IsPlainDirection D' D m 1 k') : False := by
  have := hs.1
  have := hs'.1
  unfold IsMoveKind at hk
  rcases h rfl with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases h' rfl with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩
  · omega
  · exact hp' ⟨m, by omega⟩ le_rfl (hp _ le_rfl)
  · exact hp ⟨m, by omega⟩ le_rfl (hp' _ le_rfl)
  · omega

/-- An even power of the value of a sphere is one with one pigment. -/
theorem rootFactor_eq_of_even {p q : ℤ} (h : Even (p - q)) (b : Fin 1) :
    rootFactor p D D' b = rootFactor q D D' b := by
  obtain ⟨j, hj⟩ := h
  have hroot : sphereRoot b = -1 := by simp [sphereRoot, Subsingleton.elim b 0]
  rw [rootFactor, rootFactor, hroot, show p = q + 2 * j by omega,
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
  simp

/-- **The power with one pigment.**  A move map with one pigment, between diagrams that have a
move map with two, is balanced with half the growth of circles and writhe. -/
theorem exists_two_mul_eq_of_moveMap_two {f : GradedChainMap 1 D D' 0}
    (hf : IsReidemeisterMap U f) {g : GradedChainMap 2 D D' 0} (hg : IsReidemeisterMap U g) :
    ∃ p, 2 * p = (((D'.resolution (orientedState D')).circlesOf Finset.univ : ℤ) +
        ∑ c, D'.crossingSign c) - (((D.resolution (orientedState D)).circlesOf Finset.univ : ℤ) +
        ∑ c, D.crossingSign c) ∧ IsRootBalanced p f := by
  obtain ⟨q, hq⟩ := exists_isRootBalanced_of_isReidemeisterMap hf
  obtain ⟨m, a, k, k', f', tf, tf', hA, hk, hs, hs', hloc, hloc', hinv, -, hn⟩ := hf.exists_pieces
  obtain ⟨m₂, a₂, k₂, k₂', g', tg, tg', hA₂, hk₂, hs₂, hs₂', hlo₂, hlo₂', -, -, hn₂⟩ :=
    hg.exists_pieces
  have hD := hA.2.2.2.1
  have hD' := hA.2.2.2.2.1
  have hkind := isMoveKind_swap hk
  have hkind₂ := isMoveKind_swap hk₂
  have hn₁ := hs.1
  have hn₁' := hs'.1
  have hn₂₁ := hs₂.1
  have hn₂₁' := hs₂'.1
  -- opposite directions are no first moves
  have even_of_opposite : (IsPlainDirection D D' m a k ∧ IsPlainDirection D' D m₂ a₂ k₂') ∨
      (IsPlainDirection D' D m a k' ∧ IsPlainDirection D D' m₂ a₂ k₂) →
      Even ((∑ c, D'.crossingSign c) - ∑ c, D.crossingSign c) := by
    intro hopp
    refine even_sum_crossingSign_sub (Int.even_iff.2 ?_)
    by_contra hodd
    have first : ∀ {b l l' n : ℕ}, IsMoveKind b l l' → D.numCrossings = n + l →
        D'.numCrossings = n + l' → b = 1 ∧ (D.numCrossings + 1 = D'.numCrossings ∧ l = 0 ∧ l' = 1 ∨
          D.numCrossings = D'.numCrossings + 1 ∧ l = 1 ∧ l' = 0) := by
      intro b l l' n hb h h'
      rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> omega
    obtain ⟨rfl, h₀⟩ := first hk hn₁ hn₁'
    obtain ⟨rfl, h₀'⟩ := first hk₂ hn₂₁ hn₂₁'
    obtain ⟨rfl, rfl, rfl⟩ : m₂ = m ∧ k₂ = k ∧ k₂' = k' := by omega
    rcases hopp with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · exact false_of_plain_both hk hs hs' h₁ h₂
    · exact false_of_plain_both hk hs hs' h₁ h₂
  have two : (2 : ℕ) ≤ 2 := le_rfl
  rcases hn with ⟨hdir, hnf⟩ | ⟨hdir, hnf⟩
  · obtain ⟨T, W, hT, he⟩ := exists_isRootNormal_piecePower hA hk hs hs' hloc hnf
    have hb := isRootBalanced_of_isRootNormal hq he
    rcases hn₂ with ⟨hdir₂, hn₂⟩ | ⟨hdir₂, hn₂⟩
    · obtain ⟨T₂, W₂, hT₂, he₂⟩ :=
        exists_isRootNormal_piecePower hA₂ hk₂ hs₂ hs₂' hlo₂ hn₂
      have h2 := two_mul_eq_of_isRootNormal two hD hD' (d := 0) (by simp) he₂
      refine ⟨piecePower W, ?_, hb⟩
      simp only [piecePower, hT.eulerChar_eq hT₂] at h2 ⊢
      omega
    · obtain ⟨T₂, W₂, hT₂, he₂⟩ :=
        exists_isRootNormal_piecePower hA₂.symm hkind₂ hs₂' hs₂ hlo₂' hn₂
      have h2 := two_mul_eq_of_isRootNormal two hD' hD (d := 0) (by simp) he₂
      obtain ⟨j, hj⟩ := even_of_opposite (.inl ⟨hdir, hdir₂⟩)
      refine ⟨-piecePower W₂, by omega, fun h h' b => ?_⟩
      rw [rootFactor_eq_of_even (q := piecePower W) ?_ b]
      · exact hb h h' b
      · refine ⟨j, ?_⟩
        simp only [piecePower, hT.eulerChar_eq_reverse hT₂] at h2 ⊢
        omega
  · obtain ⟨T, W, hT, he⟩ := exists_isRootNormal_piecePower hA.symm hkind hs' hs hloc' hnf
    have hb := (isRootBalanced_of_isRootNormal (hq.inverse hinv) he).inverse hinv.symm
    rcases hn₂ with ⟨hdir₂, hn₂⟩ | ⟨hdir₂, hn₂⟩
    · obtain ⟨T₂, W₂, hT₂, he₂⟩ :=
        exists_isRootNormal_piecePower hA₂ hk₂ hs₂ hs₂' hlo₂ hn₂
      have h2 := two_mul_eq_of_isRootNormal two hD hD' (d := 0) (by simp) he₂
      obtain ⟨j, hj⟩ := even_of_opposite (.inr ⟨hdir, hdir₂⟩)
      refine ⟨piecePower W₂, by omega, fun h h' b => ?_⟩
      rw [rootFactor_eq_of_even (q := -piecePower W) ?_ b]
      · exact hb h h' b
      · refine ⟨j, ?_⟩
        simp only [piecePower, hT.eulerChar_eq_reverse hT₂] at h2 ⊢
        omega
    · obtain ⟨T₂, W₂, hT₂, he₂⟩ :=
        exists_isRootNormal_piecePower hA₂.symm hkind₂ hs₂' hs₂ hlo₂' hn₂
      have h2 := two_mul_eq_of_isRootNormal two hD' hD (d := 0) (by simp) he₂
      refine ⟨-piecePower W, ?_, hb⟩
      simp only [piecePower, hT.eulerChar_eq hT₂] at h2 ⊢
      omega

end FloerLinks.RootValue
