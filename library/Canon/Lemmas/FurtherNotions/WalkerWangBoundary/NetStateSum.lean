/-
The state sum of the nets of all curves over any plaquette curves.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetStateSum
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.CarriedJunctions

/-!
# The state sum of the nets of all curves

The weights of the roots of a branching multiply to the weight of a labelling of the pieces, so for
fixed labels of the curves the sum over rings and corners is a sum over the labellings of the pieces
and the junctions of the curves between them.

## Main results

* `FurtherNotions.WalkerWang.prod_rootTerm`: the terms of all roots.
* `FurtherNotions.WalkerWang.sum_prod_netWeight_eq`: the state sum.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Modular
open scoped ComplexConjugate

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {m : Quot L.AreAdjacent → M} {J : Γ.SidePoint L.mid L.corner → Junction T} [Fintype V]

/-- **The rim factors of all roots** leave the outer gaps over the rims. -/
theorem prod_rimFactor (hdir : Γ.IsBranching dir)
    (σ : ∀ e, NetRingIndex L act dir T lab e)
    (hg : ∀ e, (σ e).1 = m (rimPiece L (dir e)))
    (hh : ∀ e, (σ e).2.1 = m (rimPiece L (Γ.flip (dir e)))) :
    ∏ r : {r // Γ.IsRoot dir r}, rimFactor L act dir lab r.1 σ =
      (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
        ∏ d, T.qdim (m (rimPiece L d)) := by
  set q : D → ℝ := fun d => T.qdim (m (rimPiece L d)) with hq
  have hq0 : ∀ d, 0 < q d := fun d => T.qdim_pos _
  have hpair : ∀ d, T.qdim (σ (Γ.edge d)).1 * T.qdim (σ (Γ.edge d)).2.1 =
      q d * q (Γ.flip d) := fun d => by
    rw [congrArg T.qdim (hg _), congrArg T.qdim (hh _)]
    by_cases hd : dir (Γ.edge d) = d
    · rw [hd]
    · rw [hdir.dir_edge_eq_flip hd, Γ.flip_flip, mul_comm]
  have houter : ∀ r : {r // Γ.IsRoot dir r}, T.qdim (σ (Γ.edge r.1)).2.1 ^ 2 =
      ∏ t, T.qdim (m (gapPiece L (rootGap L hdir (Γ.vert r.1) t))) := fun r => by
    rw [congrArg T.qdim (hh _), Fintype.prod_bool, rootGap_vert L hdir r.2, rootGap_vert L hdir r.2,
      gapPiece_outerGap L, gapPiece_outerGap L, sq]
    by_cases ho : dir (Γ.edge r.1) = r.1
    · simp [ho]
    · rw [decide_eq_false ho, hdir.dir_edge_eq_flip ho]
      simp [Γ.flip_flip]
  have hnum : ∏ r : {r // Γ.IsRoot dir r},
      ∏ t, T.qdim (m (gapPiece L (rootGap L hdir (Γ.vert r.1) t))) =
      ∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2))) := by
    rw [Fintype.prod_prod_type]
    exact Fintype.prod_equiv (Equiv.ofBijective _ (bijective_vert_root L hdir)) _ _ fun _ => rfl
  simp only [rimFactor, hpair, houter]
  rw [Finset.prod_div_distrib, hnum, ← Real.sqrt_prod]
  swap
  · intro r _
    have h := fun d => (hq0 d).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (h _) (h _)) (mul_nonneg (h _) (h _)))
      (mul_nonneg (h _) (h _))
  congr 1
  rw [Finset.prod_congr rfl fun r _ => mul_legs dir (fun d => q d * q (Γ.flip d)) r.1,
    prod_roots_darts L hdir fun d => q d * q (Γ.flip d), Finset.prod_mul_distrib,
    show ∏ d, q (Γ.flip d) = ∏ d, q d from Equiv.prod_comp Γ.flip q,
    Real.sqrt_mul_self (Finset.prod_nonneg fun d _ => (hq0 d).le)]

variable [Fintype E]

open Classical in
/-- **The terms of all roots.** The roots of the ratios at the inner ends times the outer gaps over
the rims, and a coupling for each point of a corner in the bottom sheet. -/
theorem prod_rootTerm (hdir : Γ.IsBranching dir) (hact : ∀ p, act p = true)
    {X : NetStates L act dir T lab} (hX : CarriesJunctions L act dir lab X m J)
    (hfit : FitsPieces L lab m J) (hmid : MidsFlip L J)
    (hchord : ∀ x, J (L.chord x) = Junction.flip (J x)) (B : T.Braiding)
    {u : Junction T → Junction T → ℂ} (hflip : ∀ Jb Jt, u (Junction.flip Jb) (Junction.flip Jt) =
      conj (u Jb Jt)) :
    ∏ r : {r // Γ.IsRoot dir r},
        (if dir (Γ.edge r.1) = r.1
          then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r))
          else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r)) =
      (((∏ x : {x // IsInnerEnd L (rootGap L hdir) x},
            √(T.qdim (m (gapPiece L (gapAfter L x.1))) /
              T.qdim (m (gapPiece L (gapBefore L x.1))))) *
          (∏ k : V × Bool, T.qdim (m (gapPiece L (rootGap L hdir k.1 k.2)))) /
          ∏ d, T.qdim (m (rimPiece L d)) : ℝ) : ℂ) *
        ∏ y ∈ Finset.univ.filter
            (fun y : Γ.SidePoint L.mid L.corner => y.2.1 = true ∧ y.2.2.1 = false),
          u (J y) (J (joinPoint y)) := by
  set Q : Γ.SidePoint L.mid L.corner → ℝ := fun x =>
    √(T.qdim (m (gapPiece L (gapAfter L x))) / T.qdim (m (gapPiece L (gapBefore L x))))
  set I : {r // Γ.IsRoot dir r} → Bool → ℝ := fun r t =>
    ∏ x ∈ (hexagonWord L r.1 (decide (dir (Γ.edge r.1) = r.1)) t).toFinset.filter
      (IsInnerEnd L (rootGap L hdir)), Q x
  set C : D → ℂ := fun d => ∏ k : Fin (L.corner d),
    u (J ⟨d, true, false, k⟩) (J ⟨d, true, true, k⟩)
  have hterm : ∀ r : {r // Γ.IsRoot dir r},
      (if dir (Γ.edge r.1) = r.1
          then star (rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r))
          else rootTerm L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) X.1 B u (X.2 r)) =
        (rimFactor L act dir lab r.1 X.1 : ℂ) *
          (if dir (Γ.edge r.1) = r.1 then star (rimPhase L act dir lab r.1 X.1 B)
            else rimPhase L act dir lab r.1 X.1 B) * (∏ t, (I r t : ℂ)) *
          (C r.1 * C (Γ.rot r.1) * C (Γ.rot (Γ.rot r.1))) := by
    intro r
    have h := rootTerm_eq hdir hact hfit hmid hchord hflip r.2
      (out := decide (dir (Γ.edge r.1) = r.1)) (by simp) B (rootGap L hdir)
      (rootGap_vert L hdir r.2) (hX.hasJunctions_wordChain hdir hmid r).1
      (hX.hasJunctions_wordChain hdir hmid r).2 (hX.2 r)
    simpa only [Bool.cond_decide] using h
  rw [Finset.prod_congr rfl fun r _ => hterm r, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, prod_rimPhase hdir, mul_one, prod_roots_darts L hdir C]
  congr 1
  · have hinner : ∏ r : {r // Γ.IsRoot dir r}, ∏ t, I r t =
        ∏ x : {x // IsInnerEnd L (rootGap L hdir) x}, Q x.1 := by
      let e := Equiv.ofBijective _ (bijective_vert_root L hdir)
      refine Eq.trans ?_ (prod_hexagons_innerEnds (rootGap L hdir) (fun v => (e.symm v).1)
        (fun v => congrArg id (e.apply_symm_apply v))
        (fun v => decide (dir (Γ.edge (e.symm v).1) = (e.symm v).1)) Q)
      rw [Fintype.prod_prod_type]
      exact Fintype.prod_equiv e _ _ fun r => by
        simp only [e.symm_apply_apply]
        rfl
    rw [← hinner, mul_div_assoc, ← prod_rimFactor hdir X.1 (fun e => (hX.1 e).1)
      fun e => (hX.1 e).2.1]
    push_cast
    ring
  · simp [C, Fintype.prod_sigma, Finset.prod_filter, joinPoint]

variable [DecidableEq E]

open Classical in
/-- **The state sum.** With fixed labels of the curves the rings and corners are labels of the
pieces and junctions at the entries. -/
theorem sum_prod_netWeight_eq (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (B : T.Braiding) (u : Junction T → Junction T → ℂ)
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
          refine prod_rootTerm hdir hact hX (fitsPieces_junctionOf K) hmid (fun x => ?_) B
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
          exists_carriesJunctions (act := act) hact hdir (fitsPieces_junctionOf x.2)
        refine (Finset.sum_bij_ne_zero (fun x _ _ => Φ x) (fun x _ _ => Finset.mem_univ _)
          ?_ ?_ ?_).symm
        · rintro ⟨m, K⟩ _ h ⟨m', K'⟩ _ h' e
          have h1 := hne m K (right_ne_zero_of_mul h)
          have h2 := hne m' K' (right_ne_zero_of_mul h')
          obtain ⟨rfl, hJ⟩ := eq_of_carries hact hdir (hΦ ⟨m, K⟩)
            (e ▸ hΦ ⟨m', K'⟩) (fitsPieces_junctionOf K) (fitsPieces_junctionOf K') h1 h2
          congr 1
          funext x
          refine stepJunction_injective ?_
          rw [← junctionOf_entry, ← junctionOf_entry]
          exact congrFun hJ x.1
        · intro X _ hX0
          have hterm : ∀ r, t X.1 r (X.2 r) ≠ 0 := fun r =>
            Finset.prod_ne_zero_iff.1 hX0 r (Finset.mem_univ _)
          obtain ⟨m, K, hX, hmid⟩ := exists_entryJunctions_of_matched hact hdir hzero X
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

end FurtherNotions.WalkerWang
