/-
The meridians of the framed link of a clasper with null-homologous leaves.
-/
import Canon.Lemmas.StatementNotions.NullType.Meridians

/-!
# The meridians of a null clasper

Surgery along the solid tori at some edges of a clasper kills the parallels at these edges.  When
the leaves of the clasper are null-homologous, the meridians at these edges become null-homologous
in the new manifold.

The proof corrects a homomorphism to a commutative group by winding numbers round the components at
the nodes, such that it kills the meridians there.

## Main results

* `FurtherNotions.NullClaspers.killsLoop_meridian_of_edges`: the statement for homomorphisms from the
  group of the framed link.
-/

open Set Clasper FundamentalGroup
open StatementNotions.NullType
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} [PathConnectedSpace M]

/-- **Meridians of a null clasper.**  Consider the framed link of a connected clasper with a node
and with null-homologous leaves, and a set of edges.  A homomorphism to a commutative group which
kills the parallels at these edges and the meridians at the other ones kills all meridians. -/
theorem killsLoop_meridian_of_edges (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) (hχ : HasNullLeaves χ)
    {c : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {b : L.complementOf Finset.univ} {A : Type*} [CommGroup A]
    {ψ : FundamentalGroup (L.complementOf Finset.univ) b →* A} (Z : Set (Fin ne))
    (hm : ∀ j, (e j).1 ∉ Z → KillsLoop ψ (T.meridianOf Finset.univ j))
    (hp : ∀ j, (e j).1 ∈ Z → ∀ ℓ : C(Circle, L.complementOf Finset.univ),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) (j : Fin c) :
    KillsLoop ψ (T.meridianOf Finset.univ j) := by
  classical
  obtain ⟨N, partner, m, l, I, τ, hmr, hlr, hpartner, hNp, hIm, hIl, hN, hep⟩ :=
    h.exists_winding_data hcon hd hn T e hT b
  have hep1 : ∀ j, (e (partner j)).1 = (e j).1 := fun j => by rw [hep]
  have hm' : ∀ j, (e j).1 ∉ Z → ψ (m j) = 1 := fun j hj => hm j hj _ (hmr j)
  have hp' : ∀ j, (e j).1 ∈ Z → ψ (l j) = 1 := fun j hj => by
    obtain ⟨ℓ, hℓ, hl⟩ := hlr j
    exact hp j hj ℓ hℓ _ hl
  -- the homomorphism which agrees with `ψ` up to powers of its values on the meridians at the nodes
  -- and kills these meridians
  let φ : FundamentalGroup (L.complementOf Finset.univ) b →* A :=
    ψ * ∏ x ∈ N, (zpowersHom A (ψ (m x))⁻¹).comp (I x)
  have hφm : ∀ j, φ (m j) = if j ∈ N then 1 else ψ (m j) := fun j => by
    refine (SurgeryAlgebra.mul_prod_zpowersHom_comp_apply_of_ite ψ N _ I (fun _ => 1) j (m j)
      fun x hx => hIm x hx j).trans ?_
    split_ifs <;> simp
  have hφl : ∀ j, φ (l j) = ψ (l j) *
      if partner j ∈ N then (ψ (m (partner j)))⁻¹ ^ (τ (partner j) : ℤ) else 1 := fun j => by
    refine SurgeryAlgebra.mul_prod_zpowersHom_comp_apply_of_ite ψ N _ I (fun x => (τ x : ℤ))
      (partner j) (l j) fun x hx => ?_
    rw [hIl x hx j]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h, hpartner]
    · rw [← h, hpartner]
  have hφ : ∀ j, KillsLoop φ (T.meridianOf Finset.univ j) := fun j => by
    by_cases hj : j ∈ N
    · exact KillsLoop.of_representsLoop (hmr j) (by rw [hφm, if_pos hj])
    by_cases hjZ : (e j).1 ∈ Z
    · obtain ⟨l', hl'⟩ : ∃ l', e j = ends (Sum.inl l') := by
        rcases hx : ends.symm (e j) with l' | d | ⟨v, k⟩
        · exact ⟨l', by rw [← hx, ends.apply_symm_apply]⟩
        · exact (hd ▸ d).elim0
        · exact absurd ((hN j).2 ⟨v, k, by rw [← hx, ends.apply_symm_apply]⟩) hj
      obtain ⟨v, k, hvk⟩ := exists_ends_node hcon hd hn l'
      refine killsLoop_meridian_leaf h T e hT hd (fun i v k hi =>
        KillsLoop.of_representsLoop (hmr i) (by rw [hφm, if_pos ((hN i).2 ⟨v, k, hi⟩)])) hvk
        (fun i hi ℓ hℓ => ?_) hl'
      obtain rfl : i = partner j := e.injective (by rw [hi, hep, hl'])
      obtain ⟨ℓ', hℓ', hr⟩ := hlr (partner j)
      obtain rfl : ℓ = ℓ' := ContinuousMap.ext fun z => Subtype.ext ((hℓ z).trans (hℓ' z).symm)
      exact KillsLoop.of_representsLoop hr (by
        rw [hφl, hpartner, if_neg hj, mul_one, hp' _ (by rwa [hep1])])
    · exact KillsLoop.of_representsLoop (hmr j) (by rw [hφm, if_neg hj, hm' j hjZ])
  by_cases hjZ : (e j).1 ∈ Z
  · by_cases hj : j ∈ N
    · obtain ⟨ℓ, hℓ, hr⟩ := hlr (partner j)
      have h1 := killsLoop_parallel h T e hT hd hχ (fun _ _ => mul_comm _ _) hφ _ hℓ _ hr
      rw [hφl, hpartner, if_pos hj, hp' _ (by rwa [hep1]), one_mul] at h1
      exact KillsLoop.of_representsLoop (hmr j)
        (inv_eq_one.1 (SurgeryAlgebra.eq_one_of_zpow_units_eq_one h1))
    · have h1 := hφ j _ (hmr j)
      rw [hφm, if_neg hj] at h1
      exact KillsLoop.of_representsLoop (hmr j) h1
  · exact hm j hjZ

end FurtherNotions.NullClaspers

end
