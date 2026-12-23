/-
Isomorphisms of Seifert vertices from marked sets with a common completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.CutVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.ExceptionalMarks

/-!
# Seifert vertices and marked sets

Let two groups with trees of tori act on marked sets with a common completion, such that Seifert
vertices are points of these sets, and so are their exceptional fibres.  Two corresponding Seifert
vertices with a visible torus have an isomorphism of their groups that respects the matching.

## Main results

* `UniversalPairing.IsMarkedCompletion.exists_respectsMatching_of_seesTorus`
-/

open Function MulAction LowDimensionalTopology LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ}
  {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ} {v : V} {v' : V'} {a : Fin n → V}
  {a' : Fin n' → V'} {p q : permLimit X}

/-- All elements that match two Seifert vertices take the fibre to the fibre, up to its sign. -/
theorem IsVertexMatching.exists_sign (h : IsVertexMatching j T T' S S' N) (hj : Injective j)
    {e : stabilizer X v ≃* BorderedGroup ε g n α β}
    {e' : stabilizer Y v' ≃* BorderedGroup ε' g' n' α' β'}
    (hL' : SeifertBordered.IsLarge ε' g' n' α') (hv : v ∈ S)
    (ha : IsSeifertChart T v e a) (ha' : IsSeifertChart T' v' e' a') {l : Fin n} {m : Fin n'}
    (hp : MatchesDarts j T T' N (v, a l) (v', a' m) p) (hq : N v v' q) :
    ∃ s : ℤˣ, j (e'.symm (fibre ^ (s : ℤ))) = q * toPermLimit X (e.symm fibre) * q⁻¹ := by
  obtain ⟨s, -, -, hs, -⟩ := h.exists_signs hj hL' hv ha ha' hp
  have h1 : q * toPermLimit X (e.symm fibre) * q⁻¹ =
      q * p⁻¹ * j (e'.symm (fibre ^ (s : ℤ))) * (q * p⁻¹)⁻¹ := by
    rw [hs]
    group
  rw [h1]
  refine (conj_eq_or_of_mem_limitClosure (t := j (e'.symm (fibre ^ (s : ℤ))))
    (h.mem_right ((h.mem_iff hq).1 hv) hp.2.2.1 hq) fun z hz => ?_).elim
    (fun h2 => ⟨s, h2.symm⟩) fun h2 => ⟨-s, ?_⟩
  · have h2 := congrArg (fun y => j (e'.symm y) ^ (s : ℤ)) (conj_fibre_bordered (e' ⟨z, hz⟩))
    simp only [map_mul, map_inv, map_zpow, Subgroup.coe_mul, Subgroup.coe_inv,
      SubgroupClass.coe_zpow, e'.symm_apply_apply, conj_zpow] at h2 ⊢
    rw [h2]
    rcases Int.units_eq_one_or (sign (e' ⟨z, hz⟩)) with h3 | h3 <;> simp [h3]
  · rw [h2, Units.val_neg, zpow_neg, map_inv, Subgroup.coe_inv, map_inv]

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {W W' : Type} [MulAction X W]
  [MulAction Y W'] {A : Marking O Q C X W} {B : Marking O Q C Y W'} {θ : ∀ i, L i →* X}
  {θ' : ∀ i, L i →* Y} {m : ∀ i, M i → W} {m' : ∀ i, M i → W'} {k : ι → permLimit X}
  {γ : ∀ k, W' → OrbitQuotient W (permKernel X k)} {w : W} {w' : W'} {c : C} {o : O} {x : Q}

/-- **Corresponding Seifert vertices with a visible torus**: if their exceptional fibres are points
of the marked sets, the groups of the vertices have an isomorphism that respects the matching. -/
theorem IsMarkedCompletion.exists_respectsMatching_of_seesTorus [Group.FG X]
    [Finite (orbitRel.Quotient X W)] [Group.ResiduallyFinite X] [Group.ResiduallyFinite Y]
    (h : IsMarkedCompletion A θ m B θ' m' j k γ) (hV : IsVertexMatching j T T' S S' N)
    (hd : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    {e : stabilizer X v ≃* BorderedGroup ε g n α β}
    {e' : stabilizer Y v' ≃* BorderedGroup ε' g' n' α' β'}
    (hL : SeifertBordered.IsLarge ε g n α) (hL' : SeifertBordered.IsLarge ε' g' n' α')
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i)) (hv : v ∈ S)
    (hp : N v v' p) (hp' : Corresponds γ w' w p) (ha : IsSeifertChart T v e a)
    (ha' : IsSeifertChart T' v' e' a') (hP : SeesLargePrimes X T v) (hP' : SeesLargePrimes Y T' v')
    (hw : stabilizer X w = stabilizer X v) (hw' : stabilizer Y w' = stabilizer Y v')
    (hA : MarksExceptional A c o x ((MulEquiv.subgroupCongr hw).trans e))
    (hB : MarksExceptional B c o x ((MulEquiv.subgroupCongr hw').trans e')) {b : V'}
    (hb : T'.Adj v' b) (hvis : SeesTorus Y T' v' b (e'.symm fibre : Y)) :
    ∃ φ : stabilizer X v ≃* stabilizer Y v',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  have hj := h.isCompletionMap.injective
  obtain ⟨σ, q, hσ⟩ := hV.exists_equiv_tori hadj hadj' hex hex' hv hp ha ha'
  obtain ⟨t, ht⟩ := hV.exists_sign hj hL' hv ha ha' (hσ ⟨0, hL.bordered⟩) hp
  choose x hx using fun i => exists_isConeRoot (ε := ε) (g := g) (n := n) (hco i)
  choose x' hx' using fun i => exists_isConeRoot (ε := ε') (g := g') (n := n') (hco' i)
  obtain ⟨τ, s, hτ, hs⟩ := h.exists_equiv_roots hA hB hp' ht hL hL' hco hco' hx hx'
  exact hV.exists_respectsMatching_of_seesTorus hd hadj hadj' h.isCompletionMap hj hex hex' hL hL'
    hco' hv hp ha ha' hP hP' hx hx' hτ hs hb hvis

end UniversalPairing
