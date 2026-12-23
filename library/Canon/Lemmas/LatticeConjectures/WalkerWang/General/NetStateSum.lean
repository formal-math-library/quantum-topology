/-
The sum over rings and labels of the weights of all roots.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CornerUnitary
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetExponent
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetExtract
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetPassWeight
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetVertexValue
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.RootFactors

/-!
# The state sum of the nets of all curves

Rings on the edges with chains on the corners of the roots are labels of the pieces with junctions
at the entries of the curves. The weights of the roots are then the weight of the labelling times
the weights with which the curves pass, so the sum over rings and over labels of the curves is
the state sum of the pieces, a power of `D²`.

## Main results

* `LatticeConjectures.Modular.sum_netWeight_eq`: the state sum.
* `LatticeConjectures.Modular.sum_trace_netOperator_all_eq`: the trace of the nets of all curves.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.Modular

open CombinatorialMapB FusionTheory
open scoped ComplexConjugate

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {M : Type u} [Fintype M] [DecidableEq M]
  {T : FusionTheory M}

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {act : P → Bool} {dir : E → D}

omit [DecidableEq V] in
open Classical in
/-- With fixed labels of the curves the rings and corners are labels of the pieces and junctions
at the entries. -/
theorem sum_prod_netWeight_eq (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (hL : L.IsCellulation) (B : T.Braiding) (u : Junction T → Junction T → ℂ)
    (hflip : ∀ Jb Jt : Junction T, u Jb.flip Jt.flip = conj (u Jb Jt))
    (hzero : ∀ Jb Jt : Junction T, ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) →
      u Jb Jt = 0)
    [Fintype (Quot L.AreAdjacent)] (lab : P → M) :
    let W : (Quot L.AreAdjacent → M) → ℝ := fun m =>
      (∏ x : {x // IsInnerEnd L (rootGap L hdir) x},
          √(T.qdim (m (gapPiece L (gapAfter L x.1))) /
            T.qdim (m (gapPiece L (gapBefore L x.1))))) *
        (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
          ∏ d, T.qdim (m (rimPiece L d))
    ∑ σ : ∀ e, NetRingIndex L act dir T lab e,
        ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
          (if dir (Γ.edge r) = r then
            star (netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u)
          else netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u) =
      ∑ m : Quot L.AreAdjacent → M, ∑ K : entryJunctions L T lab m,
        (W m : ℂ) * ∏ x, passWeight u K x := by
  intro W
  let t : ∀ (σ : ∀ e, NetRingIndex L act dir T lab e) (r : {r // Γ.IsRoot dir r}),
      CornerChains L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ → ℂ := fun σ r χ =>
    if dir (Γ.edge r.1) = r.1
    then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u χ)
    else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ B u χ
  calc _ = ∑ X : NetStates L act dir T lab, ∏ r, t X.1 r (X.2 r) := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun σ _ => prod_roots_netWeight L act lab σ B u
    _ = ∑ x : Σ m : Quot L.AreAdjacent → M, entryJunctions L T lab m,
        (W x.1 : ℂ) * ∏ y, passWeight u x.2 y := by
        have hval : ∀ (m : Quot L.AreAdjacent → M) (K : entryJunctions L T lab m)
            (X : NetStates L act dir T lab), CarriesJunctions L act dir lab X m (junctionOf K) →
            MidsFlip L (junctionOf K) →
              ∏ r, t X.1 r (X.2 r) = (W m : ℂ) * ∏ x, passWeight u K x := by
          intro m K X hX hmid
          rw [prod_passWeight u K, if_pos hmid]
          refine prod_rootTerm hdir hact hL hX (fitsPieces_junctionOf K) hmid (fun x => ?_) B
            hflip
          by_cases hx : (sideFace L x).2 = true
          · rw [junctionOf_chord_entry K ⟨x, hx⟩, junctionOf_entry K ⟨x, hx⟩]
          · have h := junctionOf_chord_entry K ⟨L.chord x, sideFace_chord_of_not_entry L hx⟩
            rw [L.chord_chord, ← junctionOf_entry] at h
            rw [h, Junction.flip_flip]
        have hne : ∀ (m : Quot L.AreAdjacent → M) (K : entryJunctions L T lab m),
            ∏ x, passWeight u K x ≠ 0 → MidsFlip L (junctionOf K) := fun m K h => by
          by_contra hK
          rw [prod_passWeight, if_neg hK] at h
          exact h rfl
        choose Φ hΦ using fun x : Σ m : Quot L.AreAdjacent → M, entryJunctions L T lab m =>
          exists_carriesJunctions (act := act) hact hdir hL (fitsPieces_junctionOf x.2)
        refine (Finset.sum_bij_ne_zero (fun x _ _ => Φ x) (fun x _ _ => Finset.mem_univ _)
          ?_ ?_ ?_).symm
        · rintro ⟨m, K⟩ _ h ⟨m', K'⟩ _ h' e
          have h1 := hne m K (right_ne_zero_of_mul h)
          have h2 := hne m' K' (right_ne_zero_of_mul h')
          obtain ⟨rfl, hJ⟩ := (hΦ ⟨m, K⟩).eq_of_carries hact hdir hL
            (e ▸ hΦ ⟨m', K'⟩) (fitsPieces_junctionOf K) (fitsPieces_junctionOf K') h1 h2
          congr 1
          funext x
          refine stepJunction_injective ?_
          rw [← junctionOf_entry, ← junctionOf_entry]
          exact congrFun hJ x.1
        · intro X _ hX0
          have hterm : ∀ r, t X.1 r (X.2 r) ≠ 0 := fun r =>
            Finset.prod_ne_zero_iff.1 hX0 r (Finset.mem_univ _)
          obtain ⟨m, K, hX, hmid⟩ := exists_entryJunctions_of_matched hact hdir hL hzero X
            (fun r => by
              by_contra hcon
              have h := hterm r
              simp only [t, rootTerm, if_neg hcon] at h
              split_ifs at h <;> simp at h)
            (fun r => by
              have h := hterm r
              simp only [t, rootTerm] at h
              refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at h)
          have hne' : (W m : ℂ) * ∏ x, passWeight u K x ≠ 0 := hval m K X hX hmid ▸ hX0
          refine ⟨⟨m, K⟩, Finset.mem_univ _, hne', ?_⟩
          exact (hΦ ⟨m, K⟩).unique hX
        · intro x _ h
          exact (hval x.1 x.2 _ (hΦ x)
            (hne x.1 x.2 (right_ne_zero_of_mul h))).symm
    _ = _ := Fintype.sum_sigma _

omit [DecidableEq V] in
open Classical in
/-- **The state sum of the nets of all curves.** Over the labels of the curves and the rings of
the edges, the products of the weights of the roots, conjugate at fusion roots, add up to the
power of `D²` to the number of pieces. -/
theorem sum_netWeight_eq (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (hL : L.IsCellulation) (B : T.Braiding) (u : Junction T → Junction T → ℂ)
    (hflip : ∀ Jb Jt : Junction T, u Jb.flip Jt.flip = conj (u Jb Jt))
    (hcol : ∀ (q : M × Bool) (g k : M) (t t' : Step T (opposite q) g k),
      ∑ b : Step T q (T.dual g) (T.dual k),
        u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t⟩ * conj (u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t'⟩) =
          if t = t' then 1 else 0)
    (hrow : ∀ (q : M × Bool) (g k : M) (b b' : Step T q (T.dual g) (T.dual k)),
      ∑ t : Step T (opposite q) g k,
        u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t⟩ * conj (u ⟨q, _, _, b'⟩ ⟨opposite q, _, _, t⟩) =
          if b = b' then 1 else 0)
    (hzero : ∀ Jb Jt : Junction T, ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) →
      u Jb Jt = 0) :
    ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        ∑ σ : ∀ e, NetRingIndex L act dir T lab e,
          ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
            (if dir (Γ.edge r) = r then
              star (netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u)
            else netWeight L act dir lab r (decide (dir (Γ.edge r) = r)) σ B u) =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ Nat.card (Quot L.AreAdjacent) := by
  have : Fintype (Quot L.AreAdjacent) := Fintype.ofFinite _
  let W : (Quot L.AreAdjacent → M) → ℝ := fun m =>
    (∏ x : {x // IsInnerEnd L (rootGap L hdir) x},
        √(T.qdim (m (gapPiece L (gapAfter L x.1))) / T.qdim (m (gapPiece L (gapBefore L x.1))))) *
      (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
        ∏ d, T.qdim (m (rimPiece L d))
  -- the rings and corners are labels of the pieces and junctions
  have key := fun lab => sum_prod_netWeight_eq (act := act) (lab := lab) hact hdir hL B u hflip
    hzero
  simp only [key]
  rw [Nat.card_eq_fintype_card, ← Complex.ofReal_pow,
    ← sum_labellings_eq L (rootGap L hdir) (rootGap_mem L hdir) hL T fun _ => false]
  rw [Finset.sum_congr rfl fun lab _ => Finset.mul_sum _ _ _, Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  calc _ = (W m : ℂ) * ∑ lab : P → M, ∏ p, ((T.qdim (lab p) : ℂ) * (Fintype.card
        (T.V (lab p) (m (sidePiece L (p, false))) (m (sidePiece L (p, true)))) : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lab _ => ?_
        rw [← Finset.mul_sum,
          sum_entryJunctions_eq u hL (fun q g k b t => hflip _ _) hcol hrow,
          Finset.prod_mul_distrib]
        ring
    _ = _ := by
        rw [← Fintype.prod_sum fun p s => (T.qdim s : ℂ) *
          (Fintype.card (T.V s (m (sidePiece L (p, false))) (m (sidePiece L (p, true)))) : ℂ)]
        simp only [W, Bool.not_false, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod,
          Complex.ofReal_sum, Complex.ofReal_natCast]
        ring

/-- **The trace of the nets of all curves**, over their labels with the dimensions, is the power
of `D²` to the number of curves. -/
theorem sum_trace_netOperator_all_eq [DecidableEq P] {b : {dir : E → D // Γ.IsBranching dir}}
    {B : T.Braiding} (hB : B.IsNondegenerate) (hL : L.IsCellulation) :
    ∑ lab : P → M, (∏ p, (T.qdim (lab p) : ℂ)) *
        LinearMap.trace ℂ _ (netOperator L (fun _ => true) lab B b).toLinearMap =
      ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ^ Fintype.card P := by
  convert sum_trace_netOperator_eq (fun _ => true) hB hL
    (fun lab r σ => netWeight L (fun _ => true) b.1 lab r (decide (b.1 (Γ.edge r) = r)) σ B
      (junctionCoupling B))
    (fun lab r σ hr => netVertexSum_eq_netWeight hB b.2 hr (by simp) σ) ?_
  convert sum_netWeight_eq (fun _ => rfl) b.2 hL B _ (fun Jb Jt => junctionCoupling_flip B Jb Jt)
    (fun q g k t t' => sum_junctionCoupling_mul_star_left B rfl g k t t')
    (fun q g k x y => sum_junctionCoupling_mul_star B rfl g k x y) (junctionCoupling_eq_zero B)

end LatticeConjectures.Modular
