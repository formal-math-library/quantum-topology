/-
The union of two surfaces that turn closed boundaries into open ones.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Sieves

/-!
# Unions of capping surfaces

## Main results

* `FurtherNotions.CircleCapping.IsCapping.union`
-/

open Set Function Manifold StatementNotions.OpenModuli ChainFactorization
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L}
  {A : OpenClosedFamily α β.1 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier}

/-- The union of two capping surfaces is a capping surface. -/
theorem IsCapping.union {α' : OpenClosedBoundary L} {β' : OpenBoundary L}
    {A' : OpenClosedFamily α' β'.1 0}
    {e' : Fin α'.numClosed ⊕ Fin α'.numOpen ≃ Fin β'.1.numOpen}
    {g' : Fin α'.numClosed → EuclideanHalfSpace 2 → A'.carrier} (hA : IsCapping A e g)
    (hA' : IsCapping A' e' g') {Z : OpenClosedFamily (α.union α') (β.union β').1 0}
    {i : ExtendedSimplex 0 → A.carrier → Z.carrier} {j : ExtendedSimplex 0 → A'.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion A A' Z i j) : ∃ e'' g'', IsCapping Z e'' g'' ∧
      range (fun k => e'' (.inl k)) =
        unionRims (range fun k => e (.inl k)) (range fun k => e' (.inl k)) := by
  have hb : ∀ b b' : ExtendedSimplex 0, b = b' := Subsingleton.elim
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  let E : Fin (α.numClosed + α'.numClosed) ⊕ Fin (α.numOpen + α'.numOpen) ≃
      Fin (β.1.numOpen + β'.1.numOpen) :=
    (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans <|
      (Equiv.sumSumSumComm _ _ _ _).trans <| (e.sumCongr e').trans finSumFinEquiv
  let G : Fin (α.numClosed + α'.numClosed) → EuclideanHalfSpace 2 → Z.carrier :=
    Fin.append (fun k => i b₀ ∘ g k) fun k => j b₀ ∘ g' k
  have hE1 : ∀ k, E (.inl (Fin.castAdd _ k)) = Fin.castAdd _ (e (.inl k)) := fun k => by simp [E]
  have hE2 : ∀ k, E (.inl (Fin.natAdd _ k)) = Fin.natAdd _ (e' (.inl k)) := fun k => by simp [E]
  have hE3 : ∀ k, E (.inr (Fin.castAdd _ k)) = Fin.castAdd _ (e (.inr k)) := fun k => by simp [E]
  have hE4 : ∀ k, E (.inr (Fin.natAdd _ k)) = Fin.natAdd _ (e' (.inr k)) := fun k => by simp [E]
  have hG1 : ∀ k b x, G (Fin.castAdd _ k) x = i b (g k x) := fun k b x => by
    rw [hb b b₀]
    exact congrFun (Fin.append_left _ _ k) x
  have hG2 : ∀ k b x, G (Fin.natAdd _ k) x = j b (g' k x) := fun k b x => by
    rw [hb b b₀]
    exact congrFun (Fin.append_right _ _ k) x
  have hZ : ∀ {m m' : Fin (β.1.numOpen + β'.1.numOpen)}, m = m' → ∀ b (z : halfAnnulus),
      Z.outgoing (.inr m) b z = Z.outgoing (.inr m') b z := by
    rintro m _ rfl b z
    rfl
  refine ⟨E, G, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun k x hx => ?_) fun k x hx => ?_
    · rw [show G (Fin.castAdd _ k) = i b₀ ∘ g k from funext (hG1 k b₀)]
      exact (hA.isLocalDiffeomorphAt k x hx).comp _ _ (h.left.1.1.isLocalDiffeomorph_apply b₀ _)
    · rw [show G (Fin.natAdd _ k) = j b₀ ∘ g' k from funext (hG2 k b₀)]
      exact (hA'.isLocalDiffeomorphAt k x hx).comp _ _ (h.right.1.1.isLocalDiffeomorph_apply b₀ _)
  · intro b
    refine Fin.addCases (fun k x hx v => ?_) fun k x hx v => ?_
    · rw [show G (Fin.castAdd _ k) = i b ∘ g k from funext (hG1 k b)]
      have h1 := mfderiv_comp x (h.left.1.1.mdifferentiableAt b (g k x))
        ((hA.isLocalDiffeomorphAt k x hx).mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun h1 _).trans (((congrArg _ (hA.holomorphic b k x hx v)).trans
        (h.left.2 b _ _)).trans (congrArg _ (DFunLike.congr_fun h1 v).symm))
    · rw [show G (Fin.natAdd _ k) = j b ∘ g' k from funext (hG2 k b)]
      have h1 := mfderiv_comp x (h.right.1.1.mdifferentiableAt b (g' k x))
        ((hA'.isLocalDiffeomorphAt k x hx).mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun h1 _).trans (((congrArg _ (hA'.holomorphic b k x hx v)).trans
        (h.right.2 b _ _)).trans (congrArg _ (DFunLike.congr_fun h1 v).symm))
  · refine Fin.addCases (fun k => Fin.addCases (fun k' x hx x' hx' e => ?_)
      fun k' x hx x' hx' e => ?_) fun k => Fin.addCases (fun k' x hx x' hx' e => ?_)
        fun k' x hx x' hx' e => ?_
    · rw [hG1 k b₀, hG1 k' b₀] at e
      exact (hA.eq_of_eq k k' x hx x' hx' (h.left.1.1.injective b₀ e)).imp_left (congrArg _)
    · rw [hG1 k b₀, hG2 k' b₀] at e
      exact (h.ne _ _ _ e).elim
    · rw [hG2 k b₀, hG1 k' b₀] at e
      exact (h.ne _ _ _ e.symm).elim
    · rw [hG2 k b₀, hG2 k' b₀] at e
      exact (hA'.eq_of_eq k k' x hx x' hx' (h.right.1.1.injective b₀ e)).imp_left (congrArg _)
  · refine Fin.addCases (fun k x hx => Fin.addCases (fun k' b z e => ?_) fun k' b z e => ?_)
      fun k x hx => Fin.addCases (fun k' b z e => ?_) fun k' b z e => ?_
    · exact hA.ne_incoming k x hx k' b _ (h.left.1.1.injective b
        ((hG1 k b x).symm.trans (e.trans (h.incoming_left (.inr k') b ⟨z.1, z.2⟩ z rfl))))
    · exact h.ne _ _ _ ((hG1 k b x).symm.trans
        (e.trans (h.incoming_right (.inr k') b ⟨z.1, z.2⟩ z rfl)))
    · exact h.ne _ _ _ ((hG2 k b x).symm.trans
        (e.trans (h.incoming_left (.inr k') b ⟨z.1, z.2⟩ z rfl))).symm
    · exact hA'.ne_incoming k x hx k' b _ (h.right.1.1.injective b
        ((hG2 k b x).symm.trans (e.trans (h.incoming_right (.inr k') b ⟨z.1, z.2⟩ z rfl))))
  · intro b p
    rcases h.mem_range b p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rcases hA.mem_range b p with ⟨k, x, hx, rfl⟩ | ⟨k, z, rfl⟩
      · exact .inl ⟨Fin.castAdd _ k, x, hx, hG1 k b x⟩
      · exact .inr ⟨Fin.castAdd _ k, ⟨z.1, z.2⟩, h.incoming_left (.inr k) b z ⟨z.1, z.2⟩ rfl⟩
    · rcases hA'.mem_range b p with ⟨k, x, hx, rfl⟩ | ⟨k, z, rfl⟩
      · exact .inl ⟨Fin.natAdd _ k, x, hx, hG2 k b x⟩
      · exact .inr ⟨Fin.natAdd _ k, ⟨z.1, z.2⟩, h.incoming_right (.inr k) b z ⟨z.1, z.2⟩ rfl⟩
  · refine Fin.addCases (fun k b z => ?_) fun k b z => ?_
    · exact (h.incoming_left (.inl k) b ⟨z.1, z.2⟩ z rfl).trans
        ((congrArg (i b) (hA.incoming_closed k b _)).trans (hG1 k b z.1).symm)
    · exact (h.incoming_right (.inl k) b ⟨z.1, z.2⟩ z rfl).trans
        ((congrArg (j b) (hA'.incoming_closed k b _)).trans (hG2 k b z.1).symm)
  · refine Fin.addCases (fun k b z => ?_) fun k b z => ?_
    · exact (hZ (hE1 k) b z).trans ((h.outgoing_left (.inr (e (.inl k))) b z z rfl).trans
        ((congrArg (i b) (hA.outgoing_closed k b z)).trans (hG1 k b _).symm))
    · exact (hZ (hE2 k) b z).trans ((h.outgoing_right (.inr (e' (.inl k))) b z z rfl).trans
        ((congrArg (j b) (hA'.outgoing_closed k b z)).trans (hG2 k b _).symm))
  · refine Fin.addCases (fun k b z => ?_) fun k b z => ?_
    · exact (hZ (hE3 k) b z).trans ((h.outgoing_left (.inr (e (.inr k))) b z z rfl).trans
        ((congrArg (i b) (hA.outgoing_open k b z)).trans (h.incoming_left (.inr k) b z z rfl).symm))
    · exact (hZ (hE4 k) b z).trans ((h.outgoing_right (.inr (e' (.inr k))) b z z rfl).trans
        ((congrArg (j b) (hA'.outgoing_open k b z)).trans
          (h.incoming_right (.inr k) b z z rfl).symm))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact Fin.addCases (fun k => .inl ⟨_, ⟨k, rfl⟩, (hE1 k).symm⟩)
        (fun k => .inr ⟨_, ⟨k, rfl⟩, (hE2 k).symm⟩) k
    · rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
      exacts [⟨_, hE1 k⟩, ⟨_, hE2 k⟩]

end FurtherNotions.CircleCapping

end
