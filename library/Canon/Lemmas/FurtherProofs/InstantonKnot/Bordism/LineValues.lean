/-
Values of four-manifolds with a line which are cut, for families without empty parts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineCut
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Values of manifolds with a line which are cut

The general formula for the values of a manifold with a line which is cut along slices has families
of ends which are sums of two families.  If one of these is empty, the ends are numbered anew.  This
gives the formulas for a part without ends of its own, for a composite and for a disjoint union.

## Main results

* `FurtherProofs.InstantonKnot.IsLineCut.exists_value_cap`: a part with no other ends is cut off.
* `FurtherProofs.InstantonKnot.IsLineCut.exists_value_comp`: composites.
* `FurtherProofs.InstantonKnot.IsLineCut.exists_value_union`: disjoint unions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {U V : Set M}

/-! ### Other numberings of the ends -/

section Reindex

variable {ι κ ι' κ' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {e : ∀ i, ℝ × (N i).Space → M} {e' : ∀ k, ℝ × (N' k).Space → M} {f : ι' ≃ ι} {f' : κ' ≃ κ}

/-- The ends may be numbered in another way. -/
theorem Bordism.IsLined.reindex {X : Bordism N N'} {a S} (h : X.IsLined T P U e e' a S)
    (f : ι' ≃ ι) (f' : κ' ≃ κ) :
    (X.reindex f f').IsLined T P U (fun i => e (f i)) (fun k => e' (f' k)) a S where
  source_eq := h.source_eq
  target_eq := h.target_eq
  isPositive := h.isPositive
  isLineBy := h.isLineBy
  incoming i := h.incoming (f i)
  outgoing k := h.outgoing (f' k)
  turn_incoming i := h.turn_incoming (f i)
  turn_outgoing k := h.turn_outgoing (f' k)

/-- The values, if the ends are numbered in another way. -/
theorem Bordism.IsLined.exists_value_eq [Finite ι] [Finite κ] (F : Values) {X : Bordism N N'}
    {X' : Bordism (fun i => N (f i)) fun k => N' (f' k)} {a a' S S'} (h : X.IsLined T P U e e' a S)
    (h' : X'.IsLined T P U (fun i => e (f i)) (fun k => e' (f' k)) a' S') :
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x ξ p q,
      FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        F.value X' (fun i => x (f i)) (fun k => ξ (f' k)) = σ p q * F.value X x ξ := by
  have := Finite.of_equiv ι f.symm
  have := Finite.of_equiv κ f'.symm
  obtain ⟨c, hc, hc'⟩ := F.value_isIsomorphism ((h.reindex f f').isIsomorphism h')
  obtain ⟨σ, hσ, hσ'⟩ := F.value_reindex X f f'
  refine ⟨fun p q => c * σ p q, fun p q => mul_ne_zero hc (hσ p q), fun x ξ p q hx hξ => ?_⟩
  rw [hc', hσ' x ξ p q hx hξ, mul_assoc]

end Reindex

section Cut

variable {ι₁ ι₂ κ₁ κ₂ η : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice}
  {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N₁ N₂ i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim N₁' N₂' k).Space) M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}

/-- The values of a manifold with necks, if the ends are numbered in another way. -/
theorem IsLineCut.exists_value_reindex (F : Values) [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] [Fintype η] [DecidableEq η] [T2Space M] [SigmaCompactSpace M]
    (h : IsLineCut T P e e' c U V) {A A' B B' C C' : Type} {f : A ≃ ι₁ ⊕ ι₂} {f' : A' ≃ κ₁ ⊕ κ₂}
    {g : B ≃ ι₁ ⊕ Empty} {g' : B' ≃ κ₁ ⊕ η} {k : C ≃ ι₂ ⊕ η} {k' : C' ≃ κ₂ ⊕ Empty}
    {X : Bordism (fun i => Sum.elim N₁ N₂ (f i)) fun i => Sum.elim N₁' N₂' (f' i)}
    {L : Bordism (fun i => Sum.elim N₁ noSlice (g i)) fun i => Sum.elim N₁' K (g' i)}
    {R : Bordism (fun i => Sum.elim N₂ K (k i)) fun i => Sum.elim N₂' noSlice (k' i)}
    {a a₁ a₂ S S₁ S₂} (hX : X.IsLined T P univ (fun i => e (f i)) (fun i => e' (f' i)) a S)
    (hL : L.IsLined T P U
      (fun i => Sum.rec (motive := fun i => ℝ × (Sum.elim N₁ noSlice i).Space → M)
        (fun i => e (.inl i)) (fun k => k.elim) (g i))
      (fun i => Sum.rec (motive := fun i => ℝ × (Sum.elim N₁' K i).Space → M)
        (fun k => e' (.inl k)) (fun k => lateEnd (c k)) (g' i)) a₁ S₁)
    (hR : R.IsLined T P V
      (fun i => Sum.rec (motive := fun i => ℝ × (Sum.elim N₂ K i).Space → M)
        (fun i => e (.inr i)) (fun k => earlyEnd (c k)) (k i))
      (fun i => Sum.rec (motive := fun i => ℝ × (Sum.elim N₂' noSlice i).Space → M)
        (fun k => e' (.inr k)) (fun k => k.elim) (k' i)) a₂ S₂) :
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → (η → ZMod 2) → ℂ, (∀ p q d, σ p q d ≠ 0) ∧
      ∀ {β : η → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ (K k).homology)
        (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ (K k).part (d k i)) →
        (∀ k i, ∀ v ∈ (K k).part (d k i + 1), (b k).coord i v = 0) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          F.value X (fun i => x (f i)) (fun i => ξ (f' i)) =
            ∑ i : ∀ k, β k, σ p q (fun k => d k (i k)) *
              F.value L
                (fun j => Sum.rec (motive := fun j => (Sum.elim N₁ noSlice j).homology)
                  (fun k => x (.inl k)) (fun k => k.elim) (g j))
                (fun j => Sum.rec (motive := fun j => Dual ℂ (Sum.elim N₁' K j).homology)
                  (fun k => ξ (.inl k)) (fun k => (b k).coord (i k)) (g' j)) *
              F.value R
                (fun j => Sum.rec (motive := fun j => (Sum.elim N₂ K j).homology)
                  (fun k => x (.inr k)) (fun k => b k (i k)) (k j))
                (fun j => Sum.rec (motive := fun j => Dual ℂ (Sum.elim N₂' noSlice j).homology)
                  (fun k => ξ (.inr k)) (fun k => k.elim) (k' j)) := by
  refine by_contra fun hn => ?_
  obtain ⟨X₀, L₀, R₀, _, _, _, _, _, _, _, _, _, _, -, hX₀, hL₀, hR₀⟩ := h.exists_isComposite
  obtain ⟨σ, hσ, hσ'⟩ := F.exists_value_eq_sum h hX₀ hL₀ hR₀
  obtain ⟨σX, hσX, hX'⟩ := hX₀.exists_value_eq F hX
  obtain ⟨σL, hσL, hL'⟩ := hL₀.exists_value_eq F hL
  obtain ⟨σR, hσR, hR'⟩ := hR₀.exists_value_eq F hR
  let pL (p : ι₁ ⊕ ι₂ → ZMod 2) : ι₁ ⊕ Empty → ZMod 2 := Sum.elim (fun i => p (.inl i)) Empty.elim
  let qL (q : κ₁ ⊕ κ₂ → ZMod 2) : (η → ZMod 2) → κ₁ ⊕ η → ZMod 2 := Sum.elim fun k => q (.inl k)
  let pR (p : ι₁ ⊕ ι₂ → ZMod 2) : (η → ZMod 2) → ι₂ ⊕ η → ZMod 2 := Sum.elim fun i => p (.inr i)
  let qR (q : κ₁ ⊕ κ₂ → ZMod 2) : κ₂ ⊕ Empty → ZMod 2 := Sum.elim (fun k => q (.inr k)) Empty.elim
  refine hn ⟨fun p q d => σX p q * σ p q d * (σL (pL p) (qL q d))⁻¹ * (σR (pR p d) (qR q))⁻¹,
    fun p q d => mul_ne_zero (mul_ne_zero (mul_ne_zero (hσX _ _) (hσ _ _ _))
      (inv_ne_zero (hσL _ _))) (inv_ne_zero (hσR _ _)),
    fun {β} _ b d hb hb' x ξ p q hx hξ => ?_⟩
  let xL : ∀ j, (Sum.elim N₁ noSlice j).homology := Sum.rec (fun k => x (.inl k)) fun k => k.elim
  let ξL (i : ∀ k, β k) : ∀ j, Dual ℂ (Sum.elim N₁' K j).homology :=
    Sum.rec (fun k => ξ (.inl k)) fun k => (b k).coord (i k)
  let xR (i : ∀ k, β k) : ∀ j, (Sum.elim N₂ K j).homology :=
    Sum.rec (fun k => x (.inr k)) fun k => b k (i k)
  let ξR : ∀ j, Dual ℂ (Sum.elim N₂' noSlice j).homology :=
    Sum.rec (fun k => ξ (.inr k)) fun k => k.elim
  have hL₁ (i : ∀ k, β k) := hL' xL (ξL i) (pL p) (qL q fun k => d k (i k))
    (Sum.rec (fun i => hx (.inl i)) fun k => k.elim)
    (Sum.rec (fun i => hξ (.inl i)) fun k => hb' k (i k))
  have hR₁ (i : ∀ k, β k) := hR' (xR i) ξR (pR p fun k => d k (i k)) (qR q)
    (Sum.rec (fun i => hx (.inr i)) fun k => hb k (i k))
    (Sum.rec (fun i => hξ (.inr i)) fun k => k.elim)
  have h1 {l r : ℂ} (hl : l ≠ 0) (hr : r ≠ 0) (s t u v : ℂ) :
      s * (t * u * v) = s * t * l⁻¹ * r⁻¹ * (l * u) * (r * v) := by
    field_simp
  refine (hX' x ξ p q hx hξ).trans ((congrArg (σX p q * ·) (hσ' b d hb x ξ p q hx hξ)).trans
    ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)))
  exact (h1 (hσL _ _) (hσR _ _) _ _ _ _).trans
    (congrArg₂ (· * ·) (congrArg (_ * ·) (hL₁ i).symm) (hR₁ i).symm)

end Cut

/-! ### Families without empty parts -/

section Plain

variable {ι κ η : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}

/-- **A part without ends of its own is cut off**: it is a bordism from the empty family to the
slices of the cut, and the rest has them as incoming ends. -/
theorem IsLineCut.exists_value_cap (F : Values) [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η]
    [T2Space M] [SigmaCompactSpace M]
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N' k).Space) M}
    (h : IsLineCut T P e e' c U V) :
    (∃ (X : Bordism N N') (a : _) (S : _),
      X.IsLined T P univ (fun i => e (.inr i)) (fun k => e' (.inr k)) a S) ∧
    (∃ (L : Bordism noSlice K) (a : _) (S : _),
      L.IsLined T P U (fun k => k.elim) (fun k => lateEnd (c k)) a S) ∧
    (∃ (R : Bordism (Sum.elim N K) N') (a : _) (S : _),
      R.IsLined T P V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (fun k => e' (.inr k)) a S) ∧
    ∀ {X : Bordism N N'} {L : Bordism noSlice K} {R : Bordism (Sum.elim N K) N'} {a a₁ a₂ S S₁ S₂},
      X.IsLined T P univ (fun i => e (.inr i)) (fun k => e' (.inr k)) a S →
      L.IsLined T P U (fun k => k.elim) (fun k => lateEnd (c k)) a₁ S₁ →
      R.IsLined T P V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (fun k => e' (.inr k)) a₂ S₂ →
      ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → (η → ZMod 2) → ℂ, (∀ p q d, σ p q d ≠ 0) ∧
        ∀ {β : η → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ (K k).homology)
          (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ (K k).part (d k i)) →
          (∀ k i, ∀ v ∈ (K k).part (d k i + 1), (b k).coord i v = 0) →
          ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
            F.value X x ξ = ∑ i : ∀ k, β k, σ p q (fun k => d k (i k)) *
              F.value L (fun k => k.elim) (fun k => (b k).coord (i k)) *
              F.value R (Sum.rec x fun k => b k (i k)) ξ := by
  obtain ⟨X₀, L₀, R₀, _, _, _, _, _, _, _, _, _, _, -, hX₀, hL₀, hR₀⟩ := h.exists_isComposite
  refine ⟨⟨X₀.reindex (Equiv.emptySum Empty ι).symm (Equiv.emptySum Empty κ).symm, _, _,
    hX₀.reindex _ _⟩, ⟨L₀.reindex (Equiv.emptySum Empty Empty).symm (Equiv.emptySum Empty η).symm,
      _, _, hL₀.reindex _ _⟩, ⟨R₀.reindex (.refl _) (Equiv.sumEmpty κ Empty).symm, _, _,
        hR₀.reindex _ _⟩, fun {X L R _ _ _ _ _ _} hX hL hR => ?_⟩
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_value_reindex F (X := X) (L := L) (R := R)
    (f := (Equiv.emptySum Empty ι).symm) (f' := (Equiv.emptySum Empty κ).symm)
    (g := (Equiv.emptySum Empty Empty).symm) (g' := (Equiv.emptySum Empty η).symm)
    (k := .refl _) (k' := (Equiv.sumEmpty κ Empty).symm) hX hL hR
  refine ⟨fun p q d => σ (Sum.elim Empty.elim p) (Sum.elim Empty.elim q) d,
    fun _ _ _ => hσ _ _ _, fun {β} _ b d hb hb' x ξ p q hx hξ => ?_⟩
  have h1 := hσ' b d hb hb' (Sum.rec (fun k => k.elim) x) (Sum.rec (fun k => k.elim) ξ)
    (Sum.elim Empty.elim p) (Sum.elim Empty.elim q)
    (Sum.rec (fun k => k.elim) hx) (Sum.rec (fun k => k.elim) hξ)
  rw [Subsingleton.elim (fun k : Empty => _) fun k => k.elim] at h1
  exact h1

/-- **Composites**: the manifold is cut into a part with the incoming ends and one with the outgoing
ends. -/
theorem IsLineCut.exists_value_comp (F : Values) [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η]
    [T2Space M] [SigmaCompactSpace M]
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N noSlice i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim noSlice N' k).Space) M}
    (h : IsLineCut T P e e' c U V) :
    (∃ (L : Bordism N K) (a : _) (S : _),
      L.IsLined T P U (fun i => e (.inl i)) (fun k => lateEnd (c k)) a S) ∧
    (∃ (R : Bordism K N') (a : _) (S : _),
      R.IsLined T P V (fun k => earlyEnd (c k)) (fun k => e' (.inr k)) a S) ∧
    ∀ {X : Bordism N N'} {L : Bordism N K} {R : Bordism K N'} {a a₁ a₂ S S₁ S₂},
      X.IsLined T P univ (fun i => e (.inl i)) (fun k => e' (.inr k)) a S →
      L.IsLined T P U (fun i => e (.inl i)) (fun k => lateEnd (c k)) a₁ S₁ →
      R.IsLined T P V (fun k => earlyEnd (c k)) (fun k => e' (.inr k)) a₂ S₂ →
      ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → (η → ZMod 2) → ℂ, (∀ p q d, σ p q d ≠ 0) ∧
        ∀ {β : η → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ (K k).homology)
          (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ (K k).part (d k i)) →
          (∀ k i, ∀ v ∈ (K k).part (d k i + 1), (b k).coord i v = 0) →
          ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
            F.value X x ξ = ∑ i : ∀ k, β k, σ p q (fun k => d k (i k)) *
              F.value L x (fun k => (b k).coord (i k)) *
              F.value R (fun k => b k (i k)) ξ := by
  obtain ⟨-, L₀, R₀, _, _, _, _, _, _, _, _, _, _, -, -, hL₀, hR₀⟩ := h.exists_isComposite
  refine ⟨⟨L₀.reindex (Equiv.sumEmpty ι Empty).symm (Equiv.emptySum Empty η).symm, _, _,
    hL₀.reindex _ _⟩, ⟨R₀.reindex (Equiv.emptySum Empty η).symm (Equiv.sumEmpty κ Empty).symm, _, _,
      hR₀.reindex _ _⟩, fun {X L R _ _ _ _ _ _} hX hL hR => ?_⟩
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_value_reindex F (X := X) (L := L) (R := R)
    (f := (Equiv.sumEmpty ι Empty).symm) (f' := (Equiv.emptySum Empty κ).symm)
    (g := (Equiv.sumEmpty ι Empty).symm) (g' := (Equiv.emptySum Empty η).symm)
    (k := (Equiv.emptySum Empty η).symm) (k' := (Equiv.sumEmpty κ Empty).symm) hX hL hR
  refine ⟨fun p q d => σ (Sum.elim p Empty.elim) (Sum.elim Empty.elim q) d,
    fun _ _ _ => hσ _ _ _, fun {β} _ b d hb hb' x ξ p q hx hξ => ?_⟩
  have h1 := hσ' b d hb hb' (Sum.rec x fun k => k.elim) (Sum.rec (fun k => k.elim) ξ)
    (Sum.elim p Empty.elim) (Sum.elim Empty.elim q)
    (Sum.rec hx fun k => k.elim) (Sum.rec (fun k => k.elim) hξ)
  exact h1

/-- **Disjoint unions**: without slices to cut along, the values are products. -/
theorem IsLineCut.exists_value_union (F : Values) {ι' κ' : Type} {N₂ : ι' → FloerSlice}
    {N₂' : κ' → FloerSlice} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [T2Space M]
    [SigmaCompactSpace M] {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N N₂ i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim N' N₂' k).Space) M}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) M} (h : IsLineCut T P e e' c U V)
    {X : Bordism (Sum.elim N N₂) (Sum.elim N' N₂')} {L : Bordism N N'} {R : Bordism N₂ N₂'}
    {a a₁ a₂ S S₁ S₂} (hX : X.IsLined T P univ (fun i => e i) (fun k => e' k) a S)
    (hL : L.IsLined T P U (fun i => e (.inl i)) (fun k => e' (.inl k)) a₁ S₁)
    (hR : R.IsLined T P V (fun i => e (.inr i)) (fun k => e' (.inr k)) a₂ S₂) :
    ∃ σ : (ι ⊕ ι' → ZMod 2) → (κ ⊕ κ' → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        F.value X x ξ = σ p q * F.value L (fun i => x (.inl i)) (fun k => ξ (.inl k)) *
          F.value R (fun i => x (.inr i)) fun k => ξ (.inr k) := by
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_value_reindex F (X := X) (L := L) (R := R)
    (f := .refl _) (f' := .refl _)
    (g := (Equiv.sumEmpty ι Empty).symm) (g' := (Equiv.sumEmpty κ Empty).symm)
    (k := (Equiv.sumEmpty ι' Empty).symm) (k' := (Equiv.sumEmpty κ' Empty).symm) hX hL hR
  refine ⟨fun p q => σ p q fun k => k.elim, fun _ _ => hσ _ _ _, fun x ξ p q hx hξ => ?_⟩
  have h1 := hσ' (β := fun _ => Empty) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) x ξ p q hx hξ
  rw [Fintype.sum_unique, Subsingleton.elim (fun k : Empty => _) fun k => k.elim] at h1
  exact h1

end Plain

end FurtherProofs.InstantonKnot
