import Canon.Lemmas.LatticeConjectures.Skein.Reflection.LocalLabels
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.RootContraction
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels

/-!
# The vertices of reflected curves have conjugate entries

Where `σ` holds, a fusion vertex becomes a splitting vertex and vice versa, so the entries of its
kernel are conjugated. The other vertices keep their entries.

## Main definitions

* `LatticeConjectures.Reflection.conjIf`: conjugation where a flag holds.

## Main results

* `LatticeConjectures.Reflection.rootDiag_netKernels_curves`: the diagonals of reflected curves.
* `LatticeConjectures.Reflection.rootDiag_netKernels_congr_side`: they see their part alone.
-/

open FusionTheory CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

/-- A number, or its conjugate when `b` holds. -/
def conjIf (b : Bool) (z : ℂ) : ℂ :=
  bif b then star z else z

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Families that are the same have the same diagonals, and so have their mirrors. -/
theorem rootDiag_of_heq {Zr Z₁ Z₂ Zr' Z₁' Z₂' : T.Obj} (hr : Zr' = Zr) (h₁ : Z₁' = Z₁)
    (h₂ : Z₂' = Z₂) {ν : SplitFamily Zr Z₁ Z₂} {ν' : SplitFamily Zr' Z₁' Z₂'} (hν : ν' ≍ ν)
    {a : Junction T Zr} {b : Junction T Z₁} {c : Junction T Z₂} {a' : Junction T Zr'}
    {b' : Junction T Z₁'} {c' : Junction T Z₂'} (ha : a' ≍ a) (hb : b' ≍ b) (hc : c' ≍ c) :
    rootDiag ν'.kernel a' b' c' = rootDiag ν.kernel a b c ∧
      rootDiag ν'.mirror.kernel a' b' c' = star (rootDiag ν.kernel a b c) := by
  subst hr h₁ h₂
  cases hν; cases ha; cases hb; cases hc
  exact ⟨rfl, by simp only [rootDiag, SplitFamily.kernelEntry_mirror, star_sum]⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {σ : V → Bool} {P : Type*} {L : PlaquetteCurves Γ P}
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (act : P → Bool) (B : T.Braiding)
  [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  (b : {dir : E → D // Γ.IsBranching dir})
include hσ

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- **The diagonal at a root of the reflected curves** is that of the curves, conjugated where
`σ` holds. -/
theorem rootDiag_netKernels_curves (lab : P → M) {r : D} (hr : Γ.IsRoot b.1 r)
    {a' : Junction T (netBundle (curves σ L hσ) act (branch Γ σ b.1) T lab (Γ.edge r))}
    {b' : Junction T (netBundle (curves σ L hσ) act (branch Γ σ b.1) T lab
      (Γ.edge ((map Γ σ).firstLeg (branch Γ σ b.1) r)))}
    {c' : Junction T (netBundle (curves σ L hσ) act (branch Γ σ b.1) T lab
      (Γ.edge ((map Γ σ).secondLeg (branch Γ σ b.1) r)))}
    {a : Junction T (netBundle L act b.1 T lab (Γ.edge r))}
    {c : Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.firstLeg b.1 r)))}
    {e : Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.secondLeg b.1 r)))}
    (ha : a' ≍ a) (hb : b' ≍ c) (hc : c' ≍ e) :
    rootDiag (netKernels (curves σ L hσ) act lab B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩ r) a' b' c' =
      conjIf (σ (Γ.vert r)) (rootDiag (netKernels L act lab B b r) a c e) := by
  have hl := legs_branch b.2 L.trivalent hσ r
  have e₀ := netBundle_curves T σ L hσ act lab b.1 (Γ.edge r)
  have e₁ := (congrArg (fun d => netBundle (curves σ L hσ) act (branch Γ σ b.1) T lab (Γ.edge d))
    hl.1).trans (netBundle_curves T σ L hσ act lab b.1 _)
  have e₂ := (congrArg (fun d => netBundle (curves σ L hσ) act (branch Γ σ b.1) T lab (Γ.edge d))
    hl.2).trans (netBundle_curves T σ L hσ act lab b.1 _)
  have hb' : (branch Γ σ b.1 ((map Γ σ).edge r) = r) ↔ _ := branch_edge_eq_iff Γ σ b.2.1 hσ r
  have key : ∀ out : Bool, (b.1 (Γ.edge r) = r ↔ out = true) →
      netFamily (curves σ L hσ) act (branch Γ σ b.1) lab B r (xor out (σ (Γ.vert r))) ≍
        netFamily L act b.1 lab B r out := fun out ho =>
    netFamily_curves σ L hσ act lab B b.2 hr ho
  simp only [netKernels]
  cases hs : σ (Γ.vert r) <;> by_cases ho : b.1 (Γ.edge r) = r
  · rw [if_pos (hb'.2 (by simp [hs, ho])), if_pos ho]
    have k := key true (by simp [ho])
    rw [hs] at k
    obtain ⟨-, h⟩ := rootDiag_of_heq e₀ e₁ e₂ k ha hb hc
    exact h.trans (by simp [conjIf, rootDiag, SplitFamily.kernelEntry_mirror])
  · rw [if_neg (fun h => by simpa [hs, ho] using hb'.1 h), if_neg ho]
    have k := key false (by simp [ho])
    rw [hs] at k
    exact (rootDiag_of_heq e₀ e₁ e₂ k ha hb hc).1
  · rw [if_neg (fun h => by simpa [hs, ho] using hb'.1 h), if_pos ho]
    have k := key true (by simp [ho])
    rw [hs] at k
    exact ((rootDiag_of_heq e₀ e₁ e₂ k ha hb hc).1).trans
      (by simp [conjIf, rootDiag, SplitFamily.kernelEntry_mirror])
  · rw [if_pos (hb'.2 (by simp [hs, ho])), if_neg ho]
    have k := key false (by simp [ho])
    rw [hs] at k
    exact (rootDiag_of_heq e₀ e₁ e₂ k ha hb hc).2

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- **The diagonal at a root sees the labels of its part alone.** -/
theorem rootDiag_netKernels_congr_side {lab lab' : P → M} {i : Bool}
    (h : ∀ p, curveSide σ L p = i → lab p = lab' p) {r : D} (hr : σ (Γ.vert r) = i)
    {a : Junction T (netBundle L act b.1 T lab (Γ.edge r))}
    {c : Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.firstLeg b.1 r)))}
    {e : Junction T (netBundle L act b.1 T lab (Γ.edge (Γ.secondLeg b.1 r)))}
    {a' : Junction T (netBundle L act b.1 T lab' (Γ.edge r))}
    {c' : Junction T (netBundle L act b.1 T lab' (Γ.edge (Γ.firstLeg b.1 r)))}
    {e' : Junction T (netBundle L act b.1 T lab' (Γ.edge (Γ.secondLeg b.1 r)))}
    (ha : a ≍ a') (hc : c ≍ c') (he : e ≍ e') :
    rootDiag (netKernels L act lab B b r) a c e =
      rootDiag (netKernels L act lab' B b r) a' c' e' := by
  have hd : ∀ d, σ (Γ.vert d) = i → netBundle L act b.1 T lab (Γ.edge d) =
      netBundle L act b.1 T lab' (Γ.edge d) := fun d hd =>
    netBundle_congr_side (T := T) hσ h act ((vert_dir hσ b.2 d).trans hd)
  have k := fun out => rootDiag_of_heq (hd r hr)
    (hd _ ((congrArg σ (vert_legs (dir := b.1) r).1).trans hr))
    (hd _ ((congrArg σ (vert_legs (dir := b.1) r).2).trans hr))
    (netFamily_congr_side hσ h act B b.2 hr out) ha hc he
  simp only [netKernels]
  split_ifs
  · exact (k true).2.trans (by simp [rootDiag, SplitFamily.kernelEntry_mirror])
  · exact (k false).1

end LatticeConjectures.Reflection
