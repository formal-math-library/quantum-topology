/-
Four-manifolds with a line, cut along closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Action
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Lined
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Cutting four-manifolds with a line

A four-manifold with ends and a line is cut along slices on which the line does not depend on the
time.  The values of its bordism are sums of products of those of the two parts.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLineSpace T P e e'`: four-manifolds with a line and ends.
* `FurtherProofs.InstantonKnot.IsLineSpace.IsCut`: necks and the two parts.

## Main results

* `FurtherProofs.InstantonKnot.Values.exists_value_eq_sum`: the values.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ}

/-- The oriented four-manifold with the line `P` has the ends `e` at negative times and `e'` at
positive times, on which the line does not depend on the time. -/
structure IsLineSpace {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (P : M → Matrix (Fin 2) (Fin 2) ℂ)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M) : Prop where
  isLineField : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) P
  source_incoming (i : ι) : (e i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (e' k).source = {p | 0 < p.1}
  isLineMark_incoming (i : ι) : IsLineMark T P (N i) (e i)
  isLineMark_outgoing (k : κ) : IsLineMark T P (N' k) (e' k)
  isClosed_incoming (i : ι) : IsClosed (e i '' {p | p.1 ≤ -1})
  isClosed_outgoing (k : κ) : IsClosed (e' k '' {p | 1 ≤ p.1})
  disjoint : Pairwise (onFun Disjoint (Sum.elim (fun i => (e i).target) fun k => (e' k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact ((⋃ i, e i '' {p | p.1 < -r}) ∪
    ⋃ k, e' k '' {p | r < p.1})ᶜ
  exists_mem_target (x : M) : ∃ y ∈ connectedComponent x,
    (∃ i, y ∈ (e i).target) ∨ ∃ k, y ∈ (e' k).target

variable {ι₁ ι₂ κ₁ κ₂ η : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice}

/-- The manifold with a line has necks `c` which lead from the open part `U` to the open part `V`.
The slices in their middles are the rest, and the line does not depend on the time of the necks. -/
structure IsLineCut (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (P : M → Matrix (Fin 2) (Fin 2) ℂ)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N₁ N₂ i).Space) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim N₁' N₂' k).Space) M)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M) (U V : Set M) : Prop
    extends IsLineSpace T P e e' where
  isCut : Join.IsCut c
    (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) M) U V
  nonempty_left : U.Nonempty
  nonempty_right : V.Nonempty
  isLineMark (k : η) : IsLineMark T P (K k) (c k)
  /-- The necks and the ends are disjoint. -/
  disjoint_neck : Pairwise (onFun Disjoint (Sum.elim (fun k => (c k).target)
    (Sum.elim (fun i => (e i).target) fun k => (e' k).target)))
  incoming_inl (i : ι₁) : (e (.inl i)).target ⊆ U
  incoming_inr (i : ι₂) : (e (.inr i)).target ⊆ V
  outgoing_inl (k : κ₁) : (e' (.inl k)).target ⊆ U
  outgoing_inr (k : κ₂) : (e' (.inr k)).target ⊆ V

section Composite

variable {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N₁ N₂ i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim N₁' N₂' k).Space) M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M} {U V : Set M}

/-- **The bordism of a manifold with necks is a composite** of those of the two parts. -/
theorem IsLineCut.exists_isComposite [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [T2Space M] [SigmaCompactSpace M] (h : IsLineCut T P e e' c U V) :
    ∃ (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)) (left : _) (right : _) (n : _) (n' : _)
      (a : _) (a₁ : _) (a₂ : _) (S : _) (S₁ : _) (S₂ : _), X.IsComposite L R left right n n' ∧
      X.IsLined T P univ (fun i => e i) (fun k => e' k) a S ∧
      L.IsLined T P U (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
        (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) a₁ S₁ ∧
      R.IsLined T P V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
        (Sum.rec (fun k => e' (.inr k)) fun k => k.elim) a₂ S₂ := by
  obtain ⟨T₁, F, S, hT, hF, hS⟩ := h.isLineField.exists_bundle T
    (K := Sum.elim K (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')))
    (c := Sum.rec c (Sum.rec e e'))
    (Sum.rec h.isLineMark (Sum.rec h.isLineMark_incoming h.isLineMark_outgoing)) (by
      rintro (i | i | i) (j | j | j) hij <;> exact h.disjoint_neck hij)
  let X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') :=
    { Space := M
      frame := T₁
      bundle := F
      incoming := e
      outgoing := e'
      source_incoming := h.source_incoming
      source_outgoing := h.source_outgoing
      agreesAlong_incoming := fun i => (hS (.inr (.inl i))).1
      agreesAlong_outgoing := fun k => (hS (.inr (.inr k))).1
      isClosed_incoming := h.isClosed_incoming
      isClosed_outgoing := h.isClosed_outgoing
      disjoint := h.disjoint
      isCompact := h.isCompact
      exists_mem_target := h.exists_mem_target }
  have hX : X.IsCut c (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (noSlice k).Space) M)
      U V := by
    refine ⟨h.isCut, h.nonempty_left, h.nonempty_right, fun k => (hS (.inl k)).1,
      fun k => k.elim, ?_, h.incoming_inl, h.incoming_inr, h.outgoing_inl, h.outgoing_inr⟩
    have hf : Injective (Sum.map (Equiv.sumEmpty η Empty) id :
        (η ⊕ Empty) ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂)) → η ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂))) :=
      Sum.map_injective.2 ⟨(Equiv.sumEmpty η Empty).injective, injective_id⟩
    rintro i j hij
    have h1 := h.disjoint_neck (hf.ne hij)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      first | exact i.elim | exact j.elim | exact h1
  obtain ⟨L, R, left, right, hl, hr, hc⟩ := hX.exists_isComposite
  have hin (i : ι₁ ⊕ ι₂) (p : ℝ × (Sum.elim N₁ N₂ i).Space) (hp : p.1 < -1) :
      S (e i p) = (Sum.elim N₁ N₂ i).turn (fun y => P (e i (p.1, y))) p.2 :=
    (hS (.inr (.inl i))).2 p.1 (fun y => (h.source_incoming i).ge
      (show p.1 < 0 from hp.trans neg_one_lt_zero)) p.2
  have hout (k : κ₁ ⊕ κ₂) (p : ℝ × (Sum.elim N₁' N₂' k).Space) (hp : 1 < p.1) :
      S (e' k p) = (Sum.elim N₁' N₂' k).turn (fun y => P (e' k (p.1, y))) p.2 :=
    (hS (.inr (.inr k))).2 p.1 (fun y => (h.source_outgoing k).ge
      (show 0 < p.1 from one_pos.trans hp)) p.2
  have hneck (k : η) {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : (K k).Space) :
      S (c k (t, y)) = (K k).turn (fun y => P (c k (t, y))) y :=
    (hS (.inl k)).2 t (fun y => (h.isCut.source_eq k).ge ⟨ht, mem_univ y⟩) y
  have hlate (k : η) (p : ℝ × (K k).Space) (hp : 1 < p.1) :
      left (L.outgoing (.inr k) p) = lateEnd (c k) p := by
    have h1 : 0 < 1 + p.1 := by linarith
    have h2 := (hc.isNeck k).apply_neg (1 + p.1)⁻¹ p.2 (inv_pos.2 h1)
      (inv_lt_one_of_one_lt₀ (by linarith))
    rw [one_div, inv_inv, add_sub_cancel_left] at h2
    exact h2.symm
  have hearly (k : η) (p : ℝ × (K k).Space) (hp : p.1 < -1) :
      right (R.incoming (.inr k) p) = earlyEnd (c k) p := by
    have h1 : 0 < 1 - p.1 := by linarith
    have h2 := (hc.isNeck k).apply_pos (1 - p.1)⁻¹ p.2 (inv_pos.2 h1)
      (inv_lt_one_of_one_lt₀ (by linarith))
    rw [one_div, inv_inv, sub_sub_cancel] at h2
    exact h2.symm
  refine ⟨X, L, R, left, right, _, _, .refl M, left, right, S, fun x => S (left x),
    fun x => S (right x), hc, ⟨rfl, rfl, hT, hF, fun _ _ _ => rfl, fun _ _ _ => rfl, hin, hout⟩,
    ⟨hc.source_left, hl, ?_, hF.of_agreesAlong hc.source_left hc.agreesAlong_left, ?_, ?_, ?_, ?_⟩,
    ⟨hc.source_right, hr, ?_, hF.of_agreesAlong hc.source_right hc.agreesAlong_right, ?_, ?_, ?_,
      ?_⟩⟩
  · have h1 := hc.agreesAlong_left.isPositive.trans hT
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  · rintro (i | k) p hp
    · exact (hc.incoming_inl i p (hp.trans neg_one_lt_zero)).symm
    · exact k.elim
  · rintro (k | k) p hp
    · exact (hc.outgoing_inl k p (one_pos.trans hp)).symm
    · exact hlate k p hp
  · rintro (i | k) p hp
    · exact (congrArg S (hc.incoming_inl i p (hp.trans neg_one_lt_zero)).symm).trans
        (hin (.inl i) p hp)
    · exact k.elim
  · rintro (k | k) p hp
    · exact (congrArg S (hc.outgoing_inl k p (one_pos.trans hp)).symm).trans
        (hout (.inl k) p hp)
    · have h1 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact (congrArg S (hlate k p hp)).trans (hneck k ⟨neg_lt_neg h2, by linarith⟩ p.2)
  · have h1 := hc.agreesAlong_right.isPositive.trans hT
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  · rintro (i | k) p hp
    · exact (hc.incoming_inr i p (hp.trans neg_one_lt_zero)).symm
    · exact hearly k p hp
  · rintro (k | k) p hp
    · exact (hc.outgoing_inr k p (one_pos.trans hp)).symm
    · exact k.elim
  · rintro (i | k) p hp
    · exact (congrArg S (hc.incoming_inr i p (hp.trans neg_one_lt_zero)).symm).trans
        (hin (.inr i) p hp)
    · have h1 : 0 < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (1 - p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact (congrArg S (hearly k p hp)).trans (hneck k ⟨by linarith, h2⟩ p.2)
  · rintro (k | k) p hp
    · exact (congrArg S (hc.outgoing_inr k p (one_pos.trans hp)).symm).trans
        (hout (.inr k) p hp)
    · exact k.elim

/-- **The values of a manifold with necks** are sums of products of those of the two parts. -/
theorem Values.exists_value_eq_sum (F : Values) [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [Fintype η] [DecidableEq η] [T2Space M] [SigmaCompactSpace M] (h : IsLineCut T P e e' c U V)
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' K)}
    {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' noSlice)} {a a₁ a₂ S S₁ S₂}
    (hX : X.IsLined T P univ (fun i => e i) (fun k => e' k) a S)
    (hL : L.IsLined T P U (Sum.rec (fun i => e (.inl i)) fun k => k.elim)
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) a₁ S₁)
    (hR : R.IsLined T P V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => k.elim) a₂ S₂) :
    ∃ σ : (ι₁ ⊕ ι₂ → ZMod 2) → (κ₁ ⊕ κ₂ → ZMod 2) → (η → ZMod 2) → ℂ, (∀ p q d, σ p q d ≠ 0) ∧
      ∀ {β : η → Type} [∀ k, Fintype (β k)] (b : ∀ k, Basis (β k) ℂ (K k).homology)
        (d : ∀ k, β k → ZMod 2), (∀ k i, b k i ∈ (K k).part (d k i)) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          F.value X x ξ = ∑ i : ∀ k, β k, σ p q (fun k => d k (i k)) *
            F.value L (Sum.rec (fun k => x (.inl k)) fun k => k.elim)
              (Sum.rec (fun k => ξ (.inl k)) fun k => (b k).coord (i k)) *
            F.value R (Sum.rec (fun k => x (.inr k)) fun k => b k (i k))
              (Sum.rec (fun k => ξ (.inr k)) fun k => k.elim) := by
  refine by_contra fun hn => ?_
  obtain ⟨X', L', R', _, _, _, _, _, l, r, _, _, _, hc, hX', hL', hR'⟩ := h.exists_isComposite
  obtain ⟨cX, hcX, hX⟩ := F.value_isIsomorphism (hX'.isIsomorphism hX)
  obtain ⟨cL, hcL, hL⟩ := F.value_isIsomorphism (hL.isIsomorphism hL')
  obtain ⟨cR, hcR, hR⟩ := F.value_isIsomorphism (hR.isIsomorphism hR')
  have : Nonempty L'.Space := h.nonempty_left.elim fun x _ => ⟨l.symm x⟩
  have : Nonempty R'.Space := h.nonempty_right.elim fun x _ => ⟨r.symm x⟩
  obtain ⟨σ, hσ, hσ'⟩ := F.value_composite hc
  refine hn ⟨fun p q d => cX * σ p q d (fun k => k.elim) * cL * cR, fun p q d =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero hcX (hσ _ _ _ _)) hcL) hcR,
    fun {β} _ b d hd x ξ p q hx hξ => ?_⟩
  refine (hX x ξ).trans ((congrArg (cX * ·) (hσ' (β' := fun _ => Empty) b (fun k => k.elim) d
    (fun k => k.elim) hd (fun k => k.elim) x ξ p q hx hξ)).trans ?_)
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fintype.sum_unique, hL, hR]
  have h1 (s l r : ℂ) : cX * s * cL * cR * l * r = cX * (s * (cL * l) * (cR * r)) := by ring
  refine Eq.trans ?_ (h1 _ _ _).symm
  exact congrArg (cX * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg (σ p q _) (funext fun k => k.elim)) (congrArg (cL * ·)
      (congrArg (fun m => F.value L m _) (funext (Sum.rec (fun _ => rfl) fun k => k.elim)))))
    (congrArg (cR * ·) (congrArg (F.value R _) (funext (Sum.rec (fun _ => rfl) fun k => k.elim)))))

end Composite

end FurtherProofs.InstantonKnot
