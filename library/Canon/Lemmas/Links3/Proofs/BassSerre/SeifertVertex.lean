import Canon.Lemmas.Links3.Proofs.Seifert.MarkedIsomorphism
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds
import Canon.Published3.BassSerre.SeifertVertex

/-!
# Seifert vertices in the proofs

The proofs describe the edges at a Seifert vertex by one edge for every boundary torus.  For a group
that acts on the tree these vertices are the official ones.

## Main results

* `Published3.Links.SeifertVertex.isSeifertVertex_iff`: Seifert vertices.
-/

namespace Published3.Links.SeifertVertex

open MulAction Seifert BorderedGroup SeifertBordered MarkedIsomorphism

variable {ε : Bool} {g n r : ℕ}

/-- Two cosets of boundary subgroups are equal. -/
theorem coset_eq_iff {p : Fin r → ℕ × ℤ} {j j' : Fin n} {x x' : BorderedGroup ε g n p} :
    (⟨j, x⟩ : Σ j : Fin n, BorderedGroup ε g n p ⧸ boundarySubgroup j) = ⟨j', x'⟩ ↔
      j = j' ∧ x⁻¹ * x' ∈ boundarySubgroup j := by
  rw [Sigma.mk.injEq]
  refine and_congr_right fun h => ?_
  subst h
  rw [heq_iff_eq, QuotientGroup.eq]

/-- The isomorphism of the groups respects the subgroups of the boundary tori. -/
theorem borderedGroupEquiv_mem_iff {α : Fin r → ℕ} {β : Fin r → ℤ} {j : Fin n}
    {x : LowDimensionalTopology.SeifertBordered.BorderedGroup ε g n α β} :
    borderedGroupEquiv α β ε g n x ∈ boundarySubgroup j ↔
      x ∈ LowDimensionalTopology.SeifertBordered.peripheralSubgroup j := by
  rw [← map_peripheralSubgroup]
  exact Subgroup.mem_map_iff_mem (borderedGroupEquiv α β ε g n).injective

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} {v : V} {t : G}

/-- **Seifert vertices.**  For a group that acts on the tree, the Seifert vertices of the proofs and
their fibres are the official ones. -/
theorem isSeifertVertex_iff (hadj : ∀ (g : G) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)) :
    UniversalPairing.IsSeifertVertex T v t ↔ BassSerre.IsSeifertVertex T v t := by
  constructor
  · rintro ⟨ε, g, r, n, α, β, e, a, hL, hβ, ht, ha, hfix, hinj, hsurj⟩
    obtain ⟨⟨hn, hα, hg⟩, hχ⟩ := isLarge_iff.1 hL
    let E : stabilizer G v ≃* BorderedGroup ε g n (fun i => (α i, β i)) :=
      e.trans (borderedGroupEquiv α β ε g n)
    have key : ∀ {j j'} {k k' : stabilizer G v}, (k : G) • a j = (k' : G) • a j' ↔
        (⟨j, E k⟩ : Σ j : Fin n, BorderedGroup ε g n (fun i => (α i, β i)) ⧸ boundarySubgroup j) =
          ⟨j', E k'⟩ := fun {j j' k k'} => by
      have h : (k : G) • a j = (k' : G) • a j' ↔
          ((k⁻¹ * k' : stabilizer G v) : G) • a j' = a j := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff, eq_comm]
      rw [coset_eq_iff, ← map_inv, ← map_mul, MulEquiv.trans_apply, borderedGroupEquiv_mem_iff,
        ← hfix, h]
      exact ⟨fun h => have hj := hinj _ _ _ h; ⟨hj.symm, hj ▸ h⟩, fun ⟨hj, h⟩ => hj ▸ h⟩
    choose i k hk using fun w : T.neighborSet v => hsurj w w.2
    let c : T.neighborSet v →
        Σ j : Fin n, BorderedGroup ε g n (fun i => (α i, β i)) ⧸ boundarySubgroup j :=
      fun w => ⟨i w, E (k w)⟩
    have hc : Function.Bijective c := by
      refine ⟨fun w w' h => Subtype.ext ?_, fun ⟨j, x⟩ => ?_⟩
      · rw [← hk w, ← hk w']
        exact key.2 h
      · induction x using QuotientGroup.induction_on with | H x =>
        obtain ⟨y, rfl⟩ := E.surjective x
        refine ⟨⟨(y : G) • a j, ?_⟩, key.1 (hk _)⟩
        have := hadj y (ha j)
        rwa [mem_stabilizer_iff.1 y.2] at this
    refine ⟨ε, g, n, r, fun i => (α i, β i), E, .ofBijective c hc, hn.ne', fun h => (hg h).ne', hχ,
      fun i => ⟨⟨hα i⟩, hβ i⟩, ?_, fun x w w' => ?_⟩
    · rw [← ht, ← borderedGroupEquiv_fibre]
      exact congrArg (fun x => (e.symm x : G)) (MulEquiv.symm_apply_apply _ _)
    · have h : (⟨i w, E (x * k w)⟩ : Σ j : Fin n, BorderedGroup ε g n (fun i => (α i, β i)) ⧸
          boundarySubgroup j) = E x • c w := congrArg _ (congrArg _ (map_mul E x (k w)))
      refine .trans ?_ (key.trans (Eq.congr_left h))
      rw [Subgroup.coe_mul, mul_smul, hk, hk]
      rfl
  · rintro ⟨ε, g, n, r, p, e, c, hn, hg, hχ, hp, ht, hc⟩
    have key : ∀ {w w' : T.neighborSet v} {j j'} {y y' : BorderedGroup ε g n p}
        {x : stabilizer G v}, c w = ⟨j, y⟩ → c w' = ⟨j', y'⟩ →
        ((x : G) • (w : V) = w' ↔ j = j' ∧ (e x * y)⁻¹ * y' ∈ boundarySubgroup j) :=
      fun {w w' j j' y y' x} h h' => by
        rw [← coset_eq_iff]
        exact (hc x w w').trans (by rw [h, h']; rfl)
    let a (j : Fin n) : T.neighborSet v := c.symm ⟨j, (1 : BorderedGroup ε g n p)⟩
    have ha : ∀ j, c (a j) = ⟨j, (1 : BorderedGroup ε g n p)⟩ := fun j => c.apply_symm_apply _
    refine ⟨ε, g, r, n, fun i => (p i).1, fun i => (p i).2,
      e.trans (borderedGroupEquiv _ _ ε g n).symm, fun j => a j,
      isLarge_iff.2 ⟨⟨hn.bot_lt, fun i => (hp i).1.prop, fun h => (hg h).bot_lt⟩, hχ⟩,
      fun i => (hp i).2, ?_, fun j => (a j).2, fun j x => ?_,
      fun j j' x h => ((key (ha j) (ha j')).1 h).1, fun w hw => ?_⟩
    · rw [← ht, ← borderedGroupEquiv_fibre]
      rfl
    · rw [key (ha j) (ha j), ← borderedGroupEquiv_mem_iff]
      simp
    · obtain ⟨⟨j, y⟩, h⟩ : ∃ q, c ⟨w, hw⟩ = q := ⟨_, rfl⟩
      induction y using QuotientGroup.induction_on with | H y =>
      exact ⟨j, e.symm y, (key (ha j) h).2 ⟨rfl, by simp⟩⟩

end Published3.Links.SeifertVertex
