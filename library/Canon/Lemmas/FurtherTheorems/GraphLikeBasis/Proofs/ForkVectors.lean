/-
Graph-like vectors of lollipop trees with and without a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkColourings
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# Graph-like vectors under the maps of forks

A linear map that adds the two edges of a fork to flat vectors carries graph-like vectors to
graph-like vectors.  In the sum over the diagrams on these two edges the identity alone counts, as
the other diagrams turn back at a coloured point.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsForkCut.isFlatGraphVector`
-/

open scoped Manifold ContDiff
open Set Function BordismB WRT TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool}

/-- Families on the edges left extend to families on all edges with given values on the two edges
that are cut off. -/
theorem IsForkCut.exists_extend {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
    {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE} (hc : IsForkCut G loop h₁ h₂ G' loop' f k)
    {X : Fin nE → Type*} (a : ∀ e, X e) :
    ∃ φ : (∀ e, X (k e)) → ∀ e, X e, Injective φ ∧ (∀ D e, φ D (k e) = D e) ∧
      (∀ D, ∀ e ∉ range k, φ D e = a e) ∧
      ∀ D, D ∉ range φ → D h₁.1 ≠ a h₁.1 ∨ D h₂.1 ≠ a h₂.1 := by
  have h : ∀ (D : ∀ e, X (k e)) (e : Fin nE), ∃ x : X e, (∀ e' (he : k e' = e), he ▸ D e' = x) ∧
      (e ∉ range k → x = a e) := fun D e => by
    by_cases he : e ∈ range k
    · obtain ⟨e, rfl⟩ := he
      refine ⟨D e, fun e' he' => ?_, fun h => (h ⟨e, rfl⟩).elim⟩
      obtain rfl := k.injective he'
      rfl
    · exact ⟨a e, fun e' he' => (he ⟨e', he'⟩).elim, fun _ => rfl⟩
  choose φ hk ha using h
  have hφ : ∀ D e, φ D (k e) = D e := fun D e => (hk D (k e) e rfl).symm
  refine ⟨φ, fun D D' h => funext fun e => by rw [← hφ D, h, hφ], hφ, ha, fun D hD => ?_⟩
  by_contra! h
  refine hD ⟨fun e => D (k e), funext fun e => ?_⟩
  by_cases he : e ∈ range k
  · obtain ⟨e, rfl⟩ := he
    exact hφ _ e
  · rw [ha _ e he]
    rw [hc.edges, notMem_compl_iff] at he
    rcases he with rfl | rfl
    exacts [h.1.symm, h.2.symm]

variable {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {P Q : BandedPoints S} {p : ℕ} {A : ℂˣ} {H : ExtendedBordismB E S}
  {κ κ' : H.toBordismB.carrier → F × ℝ}

/-- The vector `v` is `c` times the expansion in flat vectors of the graph with the colours `colour`
on its edges and `n i` circles round the hole `i`, each with two added. -/
def IsExpansion (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) (colour : Fin nE → ℕ) (n : Fin g → ℕ) (c : ℂ)
    (v : PointStateSpace p A P) : Prop :=
  ∃ w : (∀ e, Diagram (colour e) (colour e)) → Finset (Σ i, Fin (n i)) → PointStateSpace p A P,
    (∀ D s, IsFlatVector G loop H κ colour D s (w D s)) ∧
    v = c • ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, n i) * 2 ^ sᶜ.card *
      ∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (colour e)).repr
        (jonesWenzl ℂ _ (colour e)) (D e)) • w D s

/-- A sum over families runs over those with a given value at an index, changed there. -/
theorem sum_eq_sum_update {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (i : ι) (a : X i)
    (u : (∀ i, X i) → M) :
    ∑ D, u D = ∑ D, if D i = a then ∑ E, u (update D i E) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun D => (update D i a, D i)) (fun D => update D.1 i D.2) (fun D _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun D _ => ?_) (fun D hD => ?_) fun D _ => ?_
  · simp
  · simp
  · have h : D.1 i = a := by simpa using hD
    ext1 <;> simp [← h]
  · simp

/-- A product over a family with a factor `1` changed at its index. -/
theorem prod_update_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] {X : ι → Type*}
    (r : ∀ i, X i → M) (D : ∀ i, X i) {i : ι} (E : X i) (h : r i (D i) = 1) :
    ∏ j, r j (update D i E j) = (∏ j, r j (D j)) * r i E := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h, one_mul, update_self, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Forks on graph-like vectors.**  Let a linear map `t` kill the flat vectors of the graph
without the fork that have another diagram than the identity on the edge `e₃`, and carry those with
the identity to the sum of the flat vectors of the graph with the idempotent on this edge and the
identity on the two edges of the fork.  If the flat vectors with other diagrams there vanish, then
`t` carries graph-like vectors to graph-like vectors. -/
theorem IsForkCut.isFlatGraphVector {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
    {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE} (hc : IsForkCut G loop h₁ h₂ G' loop' f k)
    (hf : IsFork G h₁ h₂ h₃) (hl : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (t : PointStateSpace p A Q →ₗ[ℂ] PointStateSpace p A P) (σ : Fin nE → ℕ) (e₃ : Fin nE')
    (ht : ∀ (D : ∀ e, Diagram (halfStickColouring G loop σ e) (halfStickColouring G loop σ e))
      (s : Finset (Σ i, Fin (loopExponent G loop σ i))) (w : PointStateSpace p A Q),
      D h₁.1 = Diagram.id _ → D h₂.1 = Diagram.id _ → D (k e₃) = Diagram.id _ →
        IsFlatVector G' loop' H κ' (halfStickColouring G loop σ ∘ k) (fun e => D (k e)) s w →
          ∃ x : Diagram (halfStickColouring G loop σ (k e₃)) (halfStickColouring G loop σ (k e₃)) →
              PointStateSpace p A P,
            (∀ E, IsFlatVector G loop H κ (halfStickColouring G loop σ) (update D (k e₃) E) s
              (x E)) ∧ t w = ∑ E, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) _).repr
                (jonesWenzl ℂ _ _) E • x E)
    (h0 : ∀ (D : ∀ e, Diagram (halfStickColouring G loop σ e) (halfStickColouring G loop σ e))
      (s : Finset (Σ i, Fin (loopExponent G loop σ i))),
      D h₁.1 ≠ Diagram.id _ ∨ D h₂.1 ≠ Diagram.id _ →
        IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (0 : PointStateSpace p A P))
    (h0' : ∀ (D : ∀ e, Diagram (halfStickColouring G loop σ (k e))
        (halfStickColouring G loop σ (k e)))
      (s : Finset (Σ i, Fin (loopExponent G loop σ i))) (w : PointStateSpace p A Q),
      D e₃ ≠ Diagram.id _ →
        IsFlatVector G' loop' H κ' (halfStickColouring G loop σ ∘ k) D s w → t w = 0)
    {v : PointStateSpace p A Q} (hv : IsFlatGraphVector G' loop' H κ' (σ ∘ k) v) :
    IsFlatGraphVector G loop H κ σ (t v) := by
  classical
  replace hv : IsExpansion G' loop' H κ' (halfStickColouring G' loop' (σ ∘ k))
    (loopExponent G' loop' (σ ∘ k)) (relLollipopFactor G' loop' A (σ ∘ k)) v := hv
  change IsExpansion G loop H κ (halfStickColouring G loop σ) (loopExponent G loop σ)
    (relLollipopFactor G loop A σ) (t v)
  rw [hc.halfStickColouring_comp hf hl, hc.relLollipopFactor_comp hf hl,
    show loopExponent G' loop' (σ ∘ k) = loopExponent G loop σ from
      funext (hc.loopExponent_comp hf hl σ)] at hv
  set colour := halfStickColouring G loop σ
  set n := loopExponent G loop σ
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨φ, hφ, hk, ha, hrange⟩ := hc.exists_extend fun e => Diagram.id (colour e)
  have hid : ∀ D, φ D h₁.1 = Diagram.id _ ∧ φ D h₂.1 = Diagram.id _ := fun D =>
    ⟨ha D _ fun ⟨e, he⟩ => (hc.apply_ne e).1 he, ha D _ fun ⟨e, he⟩ => (hc.apply_ne e).2 he⟩
  have hupd : ∀ D E, update (φ D) (k e₃) E = φ (update D e₃ E) := fun D E => by
    refine funext fun e => ?_
    by_cases he : e ∈ range k
    · obtain ⟨e, rfl⟩ := he
      rw [hk]
      rcases eq_or_ne e e₃ with rfl | h
      · simp
      · rw [update_of_ne h, update_of_ne (k.injective.ne h), hk]
    · rw [ha _ e he, update_of_ne fun h => he ⟨_, h.symm⟩, ha _ e he]
  have key : ∀ D s, ∃ x : Diagram (colour (k e₃)) (colour (k e₃)) → PointStateSpace p A P,
      D e₃ = Diagram.id _ → (∀ E, IsFlatVector G loop H κ colour (φ (update D e₃ E)) s (x E)) ∧
        t (w D s) = ∑ E, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) _).repr
          (jonesWenzl ℂ _ _) E • x E := fun D s => by
    by_cases h : D e₃ = Diagram.id _
    · obtain ⟨x, hx, hx'⟩ := ht (φ D) s (w D s) (hid D).1 (hid D).2 ((hk D e₃).trans h)
        (by rw [show (fun e => φ D (k e)) = D from funext (hk D)]; exact hw D s)
      exact ⟨x, fun _ => ⟨fun E => hupd D E ▸ hx E, hx'⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using key
  refine ⟨extend φ (fun D s => x (update D e₃ (Diagram.id _)) s (D e₃)) 0, fun D s => ?_, ?_⟩
  · by_cases hD : D ∈ range φ
    · obtain ⟨D, rfl⟩ := hD
      rw [hφ.extend_apply]
      simpa using (hx (update D e₃ (Diagram.id _)) s (update_self ..)).1 (D e₃)
    · rw [extend_apply' _ _ _ hD]
      exact h0 D s (not_and_or.1 fun h => not_and_or.2 (hrange D hD) h)
  rw [map_smul, map_sum]
  refine congrArg _ (Eq.trans ?_ (Fintype.sum_of_injective φ hφ
    (fun D => ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, n i) * 2 ^ sᶜ.card *
      ∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (colour (k e))).repr
        (jonesWenzl ℂ _ (colour (k e))) (D e)) • x (update D e₃ (Diagram.id _)) s (D e₃)) _
    (fun D hD => ?_) fun D => ?_))
  · rw [sum_eq_sum_update e₃ (Diagram.id _) fun D => ∑ s, _ • x (update D e₃ _) s (D e₃)]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_sum]
    split_ifs with h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, (hx D s h).2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [update_idem, show update D e₃ (Diagram.id (colour (k e₃))) = D from
        h ▸ update_eq_self .., update_self, smul_smul, mul_assoc]
      refine congrArg (· • _) (congrArg (HMul.hMul _) ?_)
      exact (prod_update_eq (fun e => (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
        (colour (k e))).repr (jonesWenzl ℂ _ (colour (k e)))) D E (h ▸ eps_jonesWenzl _ _)).symm
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_smul, h0' D s _ h (hw D s), smul_zero]
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [extend_apply' _ _ _ hD]
    exact smul_zero _
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφ.extend_apply]
    refine congrArg (· • _) (congrArg (HMul.hMul _) ?_)
    refine Fintype.prod_of_injective k k.injective _ _ (fun e he => ?_) fun e => ?_
    · rw [ha D e he]
      exact eps_jonesWenzl _ _
    · rw [hk]

end FurtherTheorems.GraphLikeBasis
