/-
The graded involutive homology is invariant under equivalences natural with respect to `ι`.
-/
import Canon.HeegaardFloer.InvolutiveGraded
import Canon.Lemmas.HeegaardFloer.Conjugation.System
import Canon.Lemmas.HeegaardFloer.Involutive.Equivalence
import Canon.Lemmas.HeegaardFloer.Involutive.HomogeneousHomotopy

/-!
# Invariance of the graded involutive homology

A homogeneous chain map with an equivariant homotopy inverse, of no given degree, that commutes
with the maps `ι` up to an equivariant homotopy, of no given degree, gives an isomorphism of the
rationally graded involutive homologies when the shifts differ by its degree.  With the
conjugation maps of a transitive system this is invariance along moves.

## Main results

* `HeegaardFloer.Involutive.areGradedIsomorphic_of_equivalence`: from an involutive equivalence.
* `HeegaardFloer.Involutive.areGradedIsomorphic_of_homotopyInverse`: from equivariant homotopies.
* `FloerAnalysis.IsConjugationSystem.areGradedIsomorphic`: the involutive homology along moves.
-/

open scoped Polynomial
open KnotFloer (IsHomogeneous)
open FloerAnalysis

namespace HeegaardFloer.Involutive

open LocalMap

variable {B B' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {c c' q : ℚ} {s : ℤ}

/-- The part of the rational degree `k + c` is that of the integral degree `k`. -/
theorem degreePiece_eq {k : ℤ} (hk : (k : ℚ) + c = q) :
    degreePiece U δ ι gr c q = homologyPiece (coneU U) (differential δ ι) (grading gr) k := by
  refine le_antisymm (iSup₂_le fun j hj => ?_) (le_iSup₂ (f := fun j (_ : ((j : ℤ) : ℚ) + c = q) =>
    homologyPiece (coneU U) (differential δ ι) (grading gr) j) k hk)
  rw [show j = k by exact_mod_cast add_right_cancel (hj.trans hk.symm)]

/-- A rational degree that is no integral one shifted has the part zero. -/
theorem degreePiece_eq_bot (h : ∀ k : ℤ, (k : ℚ) + c ≠ q) :
    degreePiece U δ ι gr c q = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun k hk => absurd hk (h k))

/-- An involutive equivalence gives isomorphic graded involutive homologies, for shifts that
differ by its degree. -/
theorem areGradedIsomorphic_of_equivalence (hU : Commute U δ) (hU' : Commute U' δ')
    (hιU : Commute U ι) (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι')
    (hδ : δ * δ = 0) (hδ' : δ' * δ' = 0) (hι : IsHomogeneous gr gr 0 ι)
    (hι' : IsHomogeneous gr' gr' 0 ι') {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {h : Module.End (ZMod 2) (B →₀ ZMod 2)}
    {h' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) (hc : c = c' + s) :
    AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι' := by
  obtain ⟨φ, hQ, hP⟩ := e.exists_homologyEquiv hU hU' hιU hιU' hιδ hιδ' hδ hδ' hι hι'
  refine ⟨φ, hQ, fun q v => ?_⟩
  by_cases hq : ∃ k : ℤ, (k : ℚ) + c = q
  · obtain ⟨k, hk⟩ := hq
    rw [degreePiece_eq hk, degreePiece_eq (k := k + s) (by rw [← hk, hc]; push_cast; ring)]
    exact hP k v
  · rw [degreePiece_eq_bot (fun k hk => hq ⟨k, hk⟩),
      degreePiece_eq_bot (fun k hk => hq ⟨k - s, by rw [← hk, hc]; push_cast; ring⟩),
      AddSubgroup.mem_bot, AddSubgroup.mem_bot, map_eq_zero_iff _ φ.injective]

/-- An equivariant homotopy between maps of one degree can be taken of one degree more. -/
theorem exists_homotopy_of_areEquivariantlyHomotopic (hUgr : IsHomogeneous gr gr (-2) U)
    (hU'gr : IsHomogeneous gr' gr' (-2) U') (hδgr : IsHomogeneous gr gr (-1) δ)
    (hδ'gr : IsHomogeneous gr' gr' (-1) δ')
    {φ ψ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hφ : IsHomogeneous gr gr' s φ)
    (hψ : IsHomogeneous gr gr' s ψ)
    (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    ∃ K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2), IsHomogeneous gr gr' (s + 1) K ∧
      (∀ v, K (U v) = U' (K v)) ∧ ∀ v, φ v + ψ v = δ' (K v) + K (δ v) := by
  obtain ⟨-, -, H, hHU, hH⟩ := h
  have hsum : φ + ψ = δ' ∘ₗ H + H ∘ₗ δ :=
    LinearMap.ext fun v => (ZModModule.sub_eq_add (φ v) (ψ v)).symm.trans
      (LinearMap.congr_fun hH v)
  obtain ⟨K, hK, hKU, hKe⟩ := exists_homogeneous_homotopy hUgr hU'gr hδgr hδ'gr
    (isHomogeneous_add hφ hψ) hHU hsum
  exact ⟨K, hK, LinearMap.congr_fun hKU, LinearMap.congr_fun hKe⟩

/-- **Invariance of the graded involutive homology**: a homogeneous map with an equivariant
homotopy inverse that commutes with the maps `ι` up to equivariant homotopy. -/
theorem areGradedIsomorphic_of_homotopyInverse (hUgr : IsHomogeneous gr gr (-2) U)
    (hU'gr : IsHomogeneous gr' gr' (-2) U') (hδgr : IsHomogeneous gr gr (-1) δ)
    (hδ'gr : IsHomogeneous gr' gr' (-1) δ') (hU : Commute U δ) (hU' : Commute U' δ')
    (hδ : δ * δ = 0) (hδ' : δ' * δ' = 0) (hιc : IsEquivariantChainMap U δ U δ ι)
    (hιc' : IsEquivariantChainMap U' δ' U' δ' ι') (hι : IsHomogeneous gr gr 0 ι)
    (hι' : IsHomogeneous gr' gr' 0 ι') {φ : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {ψ : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} (hφ : IsHomogeneous gr gr' s φ)
    (hinv : IsEquivariantHomotopyInverse U δ U' δ' φ ψ)
    (hnat : AreEquivariantlyHomotopic U δ U' δ' (φ ∘ₗ ι) (ι' ∘ₗ φ)) (hc : c = c' + s) :
    AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι' := by
  obtain ⟨⟨hφU, hφδ⟩, ⟨hψU, hψδ⟩, ⟨-, -, H, hHU, hH⟩, ⟨-, -, H', hH'U, hH'⟩⟩ := hinv
  -- only the part of degree `-s` of the inverse is needed
  set ψ₀ := degreePart gr' gr (-s) ψ with hψ₀
  have hψ₀U : ψ₀ ∘ₗ U' = U ∘ₗ ψ₀ := by
    rw [hψ₀, ← degreePart_comp_right hU'gr, ← degreePart_comp_left hUgr, hψU, add_comm]
  have hψ₀δ : ψ₀ ∘ₗ δ' = δ ∘ₗ ψ₀ := by
    rw [hψ₀, ← degreePart_comp_right hδ'gr, ← degreePart_comp_left hδgr, hψδ, add_comm]
  have hsum : ψ ∘ₗ φ + LinearMap.id = δ ∘ₗ H + H ∘ₗ δ :=
    LinearMap.ext fun v => (ZModModule.sub_eq_add (ψ (φ v)) v).symm.trans
      (LinearMap.congr_fun hH v)
  have hsum' : φ ∘ₗ ψ + LinearMap.id = δ' ∘ₗ H' + H' ∘ₗ δ' :=
    LinearMap.ext fun v => (ZModModule.sub_eq_add (φ (ψ v)) v).symm.trans
      (LinearMap.congr_fun hH' v)
  have hH₀ : ∀ v, ψ₀ (φ v) + v =
      δ (degreePart gr gr 1 H v) + degreePart gr gr 1 H (δ v) := fun v => by
    have e := congrArg (degreePart gr gr 0) hsum
    rw [degreePart_add, degreePart_add, degreePart_eq_self (isHomogeneous_id gr)] at e
    have e₁ := degreePart_comp_right (gr' := gr) (d := -s) hφ ψ
    have e₂ := degreePart_comp_left (gr := gr) (d := 1) hδgr H
    have e₃ := degreePart_comp_right (gr' := gr) (d := 1) hδgr H
    rw [show s + -s = 0 by ring] at e₁
    rw [show (1 : ℤ) + -1 = 0 from rfl] at e₂
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at e₃
    rw [e₁, e₂, e₃] at e
    exact LinearMap.congr_fun e v
  have hH₀' : ∀ v, φ (ψ₀ v) + v =
      δ' (degreePart gr' gr' 1 H' v) + degreePart gr' gr' 1 H' (δ' v) := fun v => by
    have e := congrArg (degreePart gr' gr' 0) hsum'
    rw [degreePart_add, degreePart_add, degreePart_eq_self (isHomogeneous_id gr')] at e
    have e₁ := degreePart_comp_left (gr := gr') (d := -s) hφ ψ
    have e₂ := degreePart_comp_left (gr := gr') (d := 1) hδ'gr H'
    have e₃ := degreePart_comp_right (gr' := gr') (d := 1) hδ'gr H'
    rw [show -s + s = 0 by ring] at e₁
    rw [show (1 : ℤ) + -1 = 0 from rfl] at e₂
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at e₃
    rw [e₁, e₂, e₃] at e
    exact LinearMap.congr_fun e v
  have hHU₀ : ∀ v, degreePart gr gr 1 H (U v) = U (degreePart gr gr 1 H v) :=
    LinearMap.congr_fun (show degreePart gr gr 1 H ∘ₗ U = U ∘ₗ degreePart gr gr 1 H by
      rw [← degreePart_comp_right hUgr, ← degreePart_comp_left hUgr, hHU, add_comm])
  have hH'U₀ : ∀ v, degreePart gr' gr' 1 H' (U' v) = U' (degreePart gr' gr' 1 H' v) :=
    LinearMap.congr_fun (show degreePart gr' gr' 1 H' ∘ₗ U' = U' ∘ₗ degreePart gr' gr' 1 H' by
      rw [← degreePart_comp_right hU'gr, ← degreePart_comp_left hU'gr, hH'U, add_comm])
  obtain ⟨K, hK, hKU, hKe⟩ := exists_homotopy_of_areEquivariantlyHomotopic hUgr hU'gr hδgr hδ'gr
    (by simpa using isHomogeneous_comp hι hφ) (by simpa using isHomogeneous_comp hφ hι') hnat
  exact areGradedIsomorphic_of_equivalence hU hU' hιc.1.symm hιc'.1.symm hιc.2 hιc'.2 hδ hδ' hι hι'
    (f := φ) (g := ψ₀) (h := degreePart gr gr 1 H) (h' := degreePart gr' gr' 1 H') (K := K)
    { map_U := LinearMap.congr_fun hφU
      inv_U := LinearMap.congr_fun hψ₀U
      left_U := hHU₀
      right_U := hH'U₀
      homotopy_U := hKU
      map_δ := LinearMap.congr_fun hφδ
      inv_δ := LinearMap.congr_fun hψ₀δ
      left_inv := hH₀
      right_inv := hH₀'
      homotopy := hKe
      homogeneous := hφ
      homogeneous_inv := isHomogeneous_degreePart ψ
      homogeneous_left := isHomogeneous_degreePart H
      homogeneous_right := isHomogeneous_degreePart H'
      homogeneous_homotopy := hK } hc

end HeegaardFloer.Involutive

namespace FloerAnalysis.IsConjugationSystem

open HeegaardFloer

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Involutive homology along moves**: for homogeneous conjugation maps at two vertices and a
homogeneous composite between them the graded involutive homologies are isomorphic. -/
theorem areGradedIsomorphic (S : IsConjugationSystem Flavour.minus s)
    (n m : FloerVertex X Flavour.minus s)
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ}
    {gr' : m.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c c' : ℚ} {t : ℤ}
    (hUgr : IsHomogeneous gr gr (-2) n.chainU) (hU'gr : IsHomogeneous gr' gr' (-2) m.chainU)
    (hδgr : IsHomogeneous gr gr (-1) n.chainDifferential)
    (hδ'gr : IsHomogeneous gr' gr' (-1) m.chainDifferential)
    (hU : Commute n.chainU n.chainDifferential) (hU' : Commute m.chainU m.chainDifferential)
    (hδ : n.chainDifferential * n.chainDifferential = 0)
    (hδ' : m.chainDifferential * m.chainDifferential = 0)
    {ι : n.Chains →ₗ[ZMod 2] n.Chains} {ι' : m.Chains →ₗ[ZMod 2] m.Chains}
    (hιm : n.IsConjugationMap ι) (hι'm : m.IsConjugationMap ι')
    (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    {Φ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦc : IsChainMoveComposite n m Φ)
    (hΦ : IsHomogeneous gr gr' t Φ) (hc : c = c' + t) :
    Involutive.AreGradedIsomorphic n.chainU n.chainDifferential gr c ι
      m.chainU m.chainDifferential gr' c' ι' := by
  obtain ⟨Ψ, hΨ⟩ := S.exists_composite m n
  exact Involutive.areGradedIsomorphic_of_homotopyInverse hUgr hU'gr hδgr hδ'gr hU hU' hδ hδ'
    (S.homotopic_of_isConjugationMap hιm hιm).1 (S.homotopic_of_isConjugationMap hι'm hι'm).1
    hι hι' hΦ (S.isHomotopyInverse hΦc hΨ) (S.natural hιm hι'm hΦc) hc

end FloerAnalysis.IsConjugationSystem
