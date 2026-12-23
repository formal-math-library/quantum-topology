import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.Checks.Plumbing.AttachedChain
import Canon.Lemmas.GukovManolescu.PlumbedUnimodular
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.ChainedLink
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.SplitFraming

/-!
# Unrolling a rational coefficient into a chain

A surgery on the plumbing link of a tree with integral framings on all components but a leaf, and a
rational coefficient there, is the surgery on the plumbing link of the tree with a chain in the
place of the leaf, for every expansion of the coefficient as a continued fraction.

## Main results

* `FurtherTheorems.PlumbedSurgery.exists_chain`
-/

open Metric Knot Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PlumbedSurgery

variable {s k : ℕ} {Γ : Plumbing.Graph s} {v : Fin s} {u : Fin (k + 1) → ℤ}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (k + 1))} {T : Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {P Q : ℤ}

/-- The framing of the last vertex of a chain can be changed, with the coefficient there. -/
theorem exists_twist_last (hL : Plumbing.IsPlumbingLink (Γ.attachChain v u) T)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T
      (Pi.single (Fin.last (s + k)) (P - u (Fin.last k) * Q))
      (Function.update 1 (Fin.last (s + k)) Q) o g) (c : ℤ) :
    ∃ T' : Tube L, Plumbing.IsPlumbingLink
        (Γ.attachChain v (Function.update u (Fin.last k) c)) T' ∧
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T' (Pi.single (Fin.last (s + k)) (P - c * Q))
        (Function.update 1 (Fin.last (s + k)) Q) o g := by
  refine ⟨T.twist (Pi.single (Fin.last (s + k)) (c - u (Fin.last k))), ⟨hL.1, fun i => ?_⟩,
    fun i => (Tube.twist_preserves_iff _).2 (hT i), ?_⟩
  · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, hL.2]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Plumbing.Graph.weight_attachChain_castAdd, Plumbing.Graph.weight_attachChain_castAdd,
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)), add_zero]
    · rw [Plumbing.Graph.weight_attachChain_natAdd, Plumbing.Graph.weight_attachChain_natAdd]
      rcases eq_or_ne i (Fin.last k) with rfl | hi
      · rw [show Fin.natAdd s (Fin.last k) = Fin.last (s + k) from rfl, Pi.single_eq_same,
          Function.update_self, add_sub_cancel]
      · have hi' : Fin.natAdd s i ≠ Fin.last (s + k) := fun e =>
          hi (Fin.natAdd_injective (k + 1) s e)
        rw [Function.update_of_ne hi, Pi.single_eq_of_ne hi', add_zero]
  · convert hg.twist (Pi.single (Fin.last (s + k)) (c - u (Fin.last k))) using 1
    funext i
    rcases eq_or_ne i (Fin.last (s + k)) with rfl | hi
    · simp only [Pi.single_eq_same, Function.update_self]
      ring
    · simp [Pi.single_eq_of_ne hi]

/-- **One slam dunk.**  The coefficient of the last vertex of a chain becomes its framing, and the
rest of the coefficient goes to one more vertex. -/
theorem exists_snoc (hΓ : Γ.graph.IsTree) (hL : Plumbing.IsPlumbingLink (Γ.attachChain v u) T)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T
      (Pi.single (Fin.last (s + k)) (P - u (Fin.last k) * Q))
      (Function.update 1 (Fin.last (s + k)) Q) o g) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (k + 1 + 1))) (T' : Tube L')
      (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Plumbing.IsPlumbingLink (Γ.attachChain v (Fin.snoc u 0 : Fin (k + 1 + 1) → ℤ)) T' ∧
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T' (Pi.single (Fin.last (s + (k + 1))) Q)
        (Function.update 1 (Fin.last (s + (k + 1))) (u (Fin.last k) * Q - P)) o g' := by
  set j : Fin (s + (k + 1)) := Fin.last (s + k)
  obtain ⟨g', hg', -⟩ := hg.exists_split j 0
  refine ⟨T.withMeridianLink j, T.splitTube j 0 hT, g', ⟨?_, fun i => ?_⟩,
    T.preservesOrientation_splitTube j 0 hT, ?_⟩
  · refine isChainedLink_withMeridianLink hL.1 T j
      (Checks.AttachedChain.isTree_attachChain Γ v _ hΓ) (fun a b => ?_) ?_
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
        refine Fin.addCases (fun b => ?_) (fun b => ?_) b
      · exact fun h => (Plumbing.Graph.adj_attachChain_castAdd_castAdd ..).2
          ((Plumbing.Graph.adj_attachChain_castAdd_castAdd ..).1 h)
      · intro h
        obtain ⟨rfl, rfl⟩ := (Plumbing.Graph.adj_attachChain_castAdd_natAdd ..).1 h
        exact (Plumbing.Graph.adj_attachChain_castAdd_natAdd Γ a _ a 0).2 ⟨rfl, rfl⟩
      · intro h
        obtain ⟨rfl, rfl⟩ := (Plumbing.Graph.adj_attachChain_castAdd_natAdd ..).1 h.symm
        exact ((Plumbing.Graph.adj_attachChain_castAdd_natAdd Γ b _ b 0).2 ⟨rfl, rfl⟩).symm
      · exact fun h => (Plumbing.Graph.adj_attachChain_natAdd_natAdd Γ v _ a.castSucc b.castSucc).2
          (by simpa using (Plumbing.Graph.adj_attachChain_natAdd_natAdd ..).1 h)
    · exact (Plumbing.Graph.adj_attachChain_natAdd_natAdd Γ v _ (Fin.last k).castSucc
        (Fin.last (k + 1))).2 (Or.inl (by simp))
  · refine Fin.lastCases ?_ (fun a => ?_) i
    · refine (Disproofs.GukovManolescu.framing_splitTube_last T hT j).trans ?_
      exact ((Plumbing.Graph.weight_attachChain_natAdd Γ v _ (Fin.last (k + 1))).trans
        (Fin.snoc_last (α := fun _ => ℤ) _ _)).symm
    · refine (Disproofs.GukovManolescu.framing_splitTube_castSucc T hT j a).trans
        ((hL.2 a).trans ?_)
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · exact (Plumbing.Graph.weight_attachChain_castAdd ..).trans
          (Plumbing.Graph.weight_attachChain_castAdd Γ v
            (Fin.snoc u 0 : Fin (k + 1 + 1) → ℤ) a).symm
      · exact (Plumbing.Graph.weight_attachChain_natAdd ..).trans
          ((Plumbing.Graph.weight_attachChain_natAdd Γ v _ a.castSucc).trans
            (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ _)).symm
  · have h := hg' _ (T.splitTube j 0 hT) (fun a x => T.splitTube_castSucc j 0 hT a x)
      (fun x => T.splitTube_last j 0 hT x) (T.preservesOrientation_splitTube j 0 hT)
    have h1 : (Pi.single (Fin.last (s + (k + 1))) Q : Fin (s + (k + 1) + 1) → ℤ) =
        Fin.snoc (Function.update (Pi.single j (P - u (Fin.last k) * Q)) j 0)
          (Function.update (1 : Fin (s + (k + 1)) → ℤ) j Q j) := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp
      · rcases eq_or_ne a j with rfl | ha
        · simp
        · simp [ha]
    have h2 : (Function.update 1 (Fin.last (s + (k + 1))) (u (Fin.last k) * Q - P) :
        Fin (s + (k + 1) + 1) → ℤ) = Fin.snoc (Function.update (Function.update 1 j Q) j 1)
          (0 * Function.update (1 : Fin (s + (k + 1)) → ℤ) j Q j -
            Pi.single (M := fun _ => ℤ) j (P - u (Fin.last k) * Q) j) := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i <;> simp
    rw [← h1, ← h2] at h
    exact h

/-- **Unrolling a coefficient.**  The rational coefficient `P / Q` of a leaf becomes a chain with
this continued fraction. -/
theorem exists_chain {n : ℕ} (w : Fin (n + 1) → ℤ) {m : ℤ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)} {T : Tube L}
    (hL : Plumbing.IsPlumbingLink (Γ.attachChain v ![m]) T)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T (Pi.single (Fin.last s) (P - m * Q))
      (Function.update 1 (Fin.last s) Q) o g) (hPQ : IsCoprime P Q)
    (hw : P * (Plumbing.chainPair (List.ofFn w)).2 = Q * (Plumbing.chainPair (List.ofFn w)).1) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (n + 1))) (T' : Tube L')
      (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Plumbing.IsPlumbingLink (Γ.attachChain v w) T' ∧
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 o g' := by
  have hΓ : Γ.graph.IsTree := Plumbing.Graph.isTree_of_attachChain hL.1.1
  have key : ∀ k (hk : k < n + 1),
      ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + (k + 1))) (T' : Tube L')
        (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (P' Q' : ℤ), IsCoprime P' Q' ∧
        P' * (Plumbing.chainPair ((List.ofFn w).drop k)).2 =
          Q' * (Plumbing.chainPair ((List.ofFn w).drop k)).1 ∧
        Plumbing.IsPlumbingLink (Γ.attachChain v fun i : Fin (k + 1) => w (Fin.castLE hk i)) T' ∧
        T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T'
          (Pi.single (Fin.last (s + k)) (P' - w ⟨k, hk⟩ * Q'))
          (Function.update 1 (Fin.last (s + k)) Q') o g' := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨T', hL', hT', hg'⟩ := exists_twist_last hL hT hg (w 0)
      refine ⟨L, T', g, P, Q, hPQ, hw, ?_, hT', hg'⟩
      convert hL' using 2
      funext i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    | succ k ih =>
      intro hk
      obtain ⟨L₁, T₁, g₁, P₁, Q₁, hPQ₁, hw₁, hL₁, hT₁, hg₁⟩ := ih (by omega)
      obtain ⟨L₂, T₂, g₂, hL₂, hT₂, hg₂⟩ := exists_snoc hΓ hL₁ hT₁ hg₁
      obtain ⟨T₃, hL₃, hT₃, hg₃⟩ := exists_twist_last (P := Q₁) hL₂ hT₂ (by
        simpa using hg₂) (w ⟨k + 1, hk⟩)
      refine ⟨L₂, T₃, g₂, Q₁, w ⟨k, by omega⟩ * Q₁ - P₁, ?_, ?_, ?_, hT₃, hg₃⟩
      · have := hPQ₁.symm.neg_right.add_mul_left_right (w ⟨k, by omega⟩)
        rwa [neg_add_eq_sub, mul_comm Q₁] at this
      · rw [List.drop_eq_getElem_cons (by simpa using Nat.lt_of_succ_lt hk), List.getElem_ofFn,
          Plumbing.chainPair] at hw₁
        linear_combination hw₁
      · convert hL₃ using 2
        funext i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · rw [Function.update_self]
          rfl
        · rw [Function.update_of_ne (Fin.castSucc_ne_last a), Fin.snoc_castSucc]
          rfl
  obtain ⟨L', T', g', P', Q', hPQ', hw', hL', hT', hg'⟩ := key n (by omega)
  have hd : (List.ofFn w).drop n = [w (Fin.last n)] := by
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn, List.drop_eq_nil_of_le (by simp)]
    rfl
  rw [hd, Plumbing.chainPair, Plumbing.chainPair, mul_one, mul_one, sub_zero] at hw'
  have hP : P' - w (Fin.last n) * Q' = 0 := by rw [hw']; ring
  have hQ : Q' = 1 ∨ Q' = -1 := Int.isUnit_iff.1 (hPQ'.isUnit_of_dvd' ⟨_, hw'⟩ dvd_rfl)
  rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hP, Pi.single_zero] at hg'
  refine ⟨L', T', ?_⟩
  rcases hQ with rfl | rfl
  · exact ⟨g', hL', hT', by simpa using hg'⟩
  · refine ⟨g', hL', hT', ?_⟩
    have := hg'.neg_coefficient (Fin.last (s + n))
    simpa using this

end FurtherTheorems.PlumbedSurgery

end
