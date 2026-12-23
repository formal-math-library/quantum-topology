/-
Every closed connected oriented 3-manifold as surgery on an evenly framed pure braid.
-/
import Canon.Bridge.Proofs.Surgery.EvenBraid
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureBraid
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.DualTubes
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureSurgery

/-!
# Evenly framed pure braids

Every closed connected oriented 3-manifold is the result of surgery on the closure of a pure braid
all of whose strands have even framings.  A manifold is surgery on a link with even framings, and
the steps that turn a framed closed braid into a framed pure braid keep the framings even: they
add strands framed zero, delete strands, and change a framing by twice a linking number.

## Main results

* `KuperbergHennings.mem_presented_split`: a crossing of a component with itself is exchanged for
  two pure strands framed zero.
* `KuperbergHennings.exists_pure_even`: every manifold presented by an evenly framed braid is
  presented by an evenly framed pure braid.
* `KuperbergHennings.exists_even_pure_presented`: every closed connected oriented 3-manifold is
  presented by an evenly framed pure braid.
-/

open Canon Canon.BraidGroup Export.ClosureSurgery FurtherProofs.PureSurgery

namespace FurtherProofs.KuperbergHennings

variable {k n : ℕ} {X : ClosedOrientedManifold 3}

/-- A framed braid whose stabilisation presents a manifold presents it. -/
theorem mem_of_stabilization {β : Canon.BraidGroup (n + 1)} {o : Bool} {φ : Fin (n + 2) → ℤ}
    (h : X ∈ presented (stabilization n.succ_pos β o) φ) : X ∈ presented β (φ ∘ Fin.castSucc) := by
  rw [← presented_stabilization β _ o]
  convert h using 2
  funext p
  induction p using Fin.lastCases with
  | cast p => simp
  | last =>
    rw [Fin.snoc_last, Function.comp_apply, ← apply_toPerm h (Fin.last n).castSucc,
      (toPerm_stabilization_apply β o).1]

open Classical in
/-- The component of the position beside the last strand, running parallel to the last strand,
which is framed zero, slides off it. -/
theorem mem_outerLoop (Z : Canon.BraidGroup (n + 1)) (u : FreeGroup (Fin n)) {φ : Fin (n + 2) → ℤ}
    (h0 : φ (Fin.last (n + 1)) = 0)
    (h : X ∈ presented (inclusion (n + 1).le_succ Z * pairLoop n u) φ) :
    X ∈ presented (inclusion (n + 1).le_succ Z * outerLoop n u) (Fin.snoc (fun p => φ p.castSucc -
      if (toPerm Z).SameCycle (Fin.last n) p then 2 * (loopWinding Z u).toAdd else 0) 0) := by
  rw [← presented_pairSlide, Fin.snoc_last, mul_zero, zpow_zero, mul_one]
  convert h using 2
  funext p
  induction p using Fin.lastCases with
  | last => rw [slideFraming, Fin.lastCases_last, Fin.snoc_last, h0]
  | cast p =>
    rw [slideFraming, Fin.lastCases_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
    split_ifs <;> ring

open Classical in
/-- **A crossing of two passes of one component, exchanged for two pure strands** framed zero: the
component loses twice the number of times that it runs around itself. -/
theorem mem_presented_split (Y : Canon.BraidGroup (k + 1)) (v : FreeGroup (Fin (k + 1)))
    {φ : Fin (k + 2) → ℤ}
    (h : X ∈ presented (FreeGroup.lift (lastLoop (k + 1)) v * inclusion (k + 1).le_succ Y *
      (natGen (k + 2) k)⁻¹) φ) :
    let u := FreeGroup.map Fin.castSucc v * FreeGroup.of (Fin.last (k + 1))
    let Z := inclusion (show k + 1 ≤ k + 3 by omega) Y *
      (natGen (k + 3) (k + 1) * natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹
    X ∈ presented (FreeGroup.lift (lastLoop (k + 2)) u *
        (inclusion (show k + 1 ≤ k + 3 by omega) Y * (natGen (k + 3) k ^ 2)⁻¹))
      (Fin.snoc (Fin.snoc (fun p => φ p.castSucc -
        if (toPerm Z).SameCycle (Fin.last (k + 2)) p.castSucc.castSucc then
          2 * (loopWinding Z u).toAdd else 0) 0) 0) := by
  intro u Z₁
  -- the generators on four more strands
  set a := natGen (k + 4) k with ha
  set b := natGen (k + 4) (k + 1) with hb
  set d := natGen (k + 4) (k + 2) with hd
  set c := inclusion (show k + 1 ≤ k + 4 by omega) Y with hc
  have hab : a * b * a = b * a * b := natGen_braid (by omega)
  have hbd : b * d * b = d * b * d := natGen_braid (by omega)
  have had : Commute a d := commute_natGen (Or.inl le_rfl)
  have hcb : Commute c b := inclusion_commute_natGen _ le_rfl Y
  have hcd : Commute c d := inclusion_commute_natGen _ (by omega) Y
  have ia : ∀ N (hN : N ≤ k + 4), k < N - 1 → inclusion hN (natGen N k) = a := fun N hN h =>
    inclusion_natGen hN h
  have ib : inclusion (k + 3).le_succ (natGen (k + 3) (k + 1)) = b :=
    inclusion_natGen _ (by omega)
  -- a strand framed zero parallel to the last one, with a meridian framed zero
  set P := inclusion (k + 3).le_succ (pairLoop (k + 1) v) with hP
  have h1 : X ∈ presented (P * (c * a⁻¹) * d ^ 2) (Fin.snoc (Fin.snoc φ 0) 0) := by
    obtain ⟨w, hw⟩ := exists_pairLoop_eq v
    set Z := inclusion (k + 1).le_succ Y * (natGen (k + 2) k)⁻¹ with hZ
    rw [mul_assoc, ← hZ, ← presented_pair _ φ (loopAction Z⁻¹ w) (.inl rfl) 0] at h
    convert h using 2
    rw [inclusion_conj, hP, hw, mul_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    congr 1
    rw [show c * a⁻¹ = inclusion (k + 3).le_succ (inclusion (k + 2).le_succ Z) by
      rw [hZ, map_mul, map_mul, map_inv, map_inv, inclusion_inclusion, inclusion_inclusion,
        inclusion_inclusion, ia _ _ (by omega)], ← map_mul]
    congr 1
    simp only [map_mul (inclusion (k + 2).le_succ), map_inv (inclusion (k + 2).le_succ)]
    group
  -- the meridian moved before the two parallel strands
  have hZ₁' : inclusion (k + 3).le_succ Z₁ = c * (b * a * b)⁻¹ := by
    rw [map_mul, map_inv, map_mul, map_mul, inclusion_inclusion, ib, ia _ _ (by omega)]
  have hpair : pairLoop (k + 2) u = b * d * P * (b * d)⁻¹ * (b ^ 2 * (d * b ^ 2 * d⁻¹)) := by
    rw [map_mul, pairLoop_map_castSucc, pairLoop_of, lastLoop_castSucc,
      lastLoop_of_succ_eq (k := Fin.last (k + 1)) rfl]
    simp only [Fin.val_last, map_pow, ib]
    rfl
  have h2 := conj_meridian (P := P) hbd had hcb hcd
  have hPp : toPerm P = 1 := toPerm_inclusion _ _ (toPerm_pairLoop _)
  have hbp : toPerm b = Equiv.swap (Fin.last (k + 1)).castSucc.castSucc
      (Fin.last (k + 2)).castSucc := toPerm_natGen (k + 3) (by omega)
  have hdp : toPerm d = Equiv.swap (Fin.last (k + 2)).castSucc (Fin.last (k + 3)) :=
    toPerm_natGen (k + 3) (by omega)
  have hval : ∀ {M : ℕ} {i j : Fin M}, (i : ℕ) ≠ j → i ≠ j := Fin.ne_of_val_ne
  have hdb : ∀ q, toPerm (P * (d * b)) q = toPerm d (toPerm b q) := fun q => by
    rw [map_mul, map_mul, hPp, one_mul, Equiv.Perm.mul_apply]
  have hlast : toPerm (P * (d * b)) (Fin.last (k + 3)) = (Fin.last (k + 2)).castSucc := by
    rw [hdb, hbp, Equiv.swap_apply_of_ne_of_ne (hval (by simp)) (hval (by simp)), hdp,
      Equiv.swap_apply_right]
  set φ₁ : Fin (k + 4) → ℤ := (Fin.snoc (Fin.snoc φ 0) 0 : Fin (k + 4) → ℤ) ∘
    toPerm (P * (d * b)) with hφ₁
  have h3 := mem_outerLoop (X := X) Z₁ u (φ := φ₁) (by
      rw [hφ₁, Function.comp_apply, hlast]
      exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ (Fin.last (k + 2))).trans
        (Fin.snoc_last (α := fun _ => ℤ) _ _)) (by
      rw [hZ₁', hpair, h2, presented_conj]
      exact h1)
  set ψ₁ : Fin (k + 4) → ℤ := Fin.snoc (fun p => φ₁ p.castSucc -
    if (toPerm Z₁).SameCycle (Fin.last (k + 2)) p then 2 * (loopWinding Z₁ u).toAdd else 0) 0
    with hψ₁
  -- the freed strand moved to the last place and removed
  rw [hZ₁', outerLoop_eq_conj] at h3
  set l := inclusion (k + 3).le_succ (FreeGroup.lift (lastLoop (k + 2)) u) with hl
  set g := d * (b⁻¹ * a⁻¹ * l)⁻¹ with hg
  have h5 := (presented_conj _ g ψ₁).symm ▸ h3
  rw [← hd, conj_freed hbd hab had hcd] at h5
  set W : Canon.BraidGroup (k + 3) := (natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹ *
    FreeGroup.lift (lastLoop (k + 2)) u * (inclusion (show k + 1 ≤ k + 3 by omega) Y *
      (natGen (k + 3) k)⁻¹ * natGen (k + 3) (k + 1)) with hW
  have h6 : X ∈ presented W ((ψ₁ ∘ toPerm g) ∘ Fin.castSucc) := by
    refine mem_of_stabilization (o := false) ?_
    convert h5 using 2
    rw [stabilization, hW]
    simp only [map_mul, map_inv, inclusion_inclusion, ib, ia _ _ (show k < k + 3 - 1 by omega),
      cond_false, ← hl]
    rw [← natGen_val]
    rfl
  have h7 := (presented_conj _ ((natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹) _).symm ▸ h6
  convert h7 using 2
  · rw [hW]
    group
  -- the framings
  have hdg : ∀ q : Fin (k + 3), ((ψ₁ ∘ toPerm g) ∘ Fin.castSucc)
      (toPerm ((natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹) q) =
        ψ₁ (toPerm d q.castSucc) := fun q => by
    have hba : inclusion (k + 3).le_succ ((natGen (k + 3) (k + 1))⁻¹ * (natGen (k + 3) k)⁻¹) =
        b⁻¹ * a⁻¹ := by rw [map_mul, map_inv, map_inv, ib, ia _ _ (by omega)]
    rw [Function.comp_apply, Function.comp_apply, ← toPerm_inclusion_castSucc, hba,
      ← Equiv.Perm.mul_apply, ← map_mul, hg, show d * (b⁻¹ * a⁻¹ * l)⁻¹ * (b⁻¹ * a⁻¹) =
        d * l⁻¹ by group, map_mul, map_inv, toPerm_inclusion _ _ (toPerm_lift_lastLoop _), inv_one,
      mul_one]
  funext q
  rw [Function.comp_apply, hdg, hdp]
  induction q using Fin.lastCases with
  | last => rw [Equiv.swap_apply_left, hψ₁, Fin.snoc_last, Fin.snoc_last]
  | cast q =>
    rw [Equiv.swap_apply_of_ne_of_ne (hval (by simp; omega)) (hval (by simp; omega)), hψ₁,
      Fin.snoc_castSucc, Fin.snoc_castSucc, hφ₁, Function.comp_apply, hdb, hbp]
    induction q using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_left, hdp, Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_last, if_neg,
        sub_zero]
      refine fun h => hval (by simp) (h.eq_of_right ?_)
      rw [Function.IsFixedPt, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2]
      · exact (toPerm_inclusion_apply _ Y).2 _ (by simp)
      · rw [map_mul, map_mul, toPerm_natGen (k + 2) (by omega), toPerm_natGen (k + 2) (by omega)]
        simp [Equiv.swap_apply_def, Fin.ext_iff, show ¬k + 1 + 1 = k by omega]
    | cast p =>
      rw [Equiv.swap_apply_of_ne_of_ne (hval (by simp; omega)) (hval (by simp; omega)), hdp,
        Equiv.swap_apply_of_ne_of_ne (hval (by simp; omega)) (hval (by simp; omega)),
        Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Every manifold presented by an evenly framed braid is presented by an evenly framed pure
braid. -/
theorem exists_pure_even {β : Canon.BraidGroup n} {φ : Fin n → ℤ} (hφ : ∀ i, Even (φ i))
    (h : X ∈ presented β φ) :
    ∃ (m : ℕ) (γ : Canon.BraidGroup (m + 1)) (ψ : Fin (m + 1) → ℤ),
      toPerm γ = 1 ∧ (∀ i, Even (ψ i)) ∧ X ∈ presented γ ψ := by
  generalize hN : (toPerm β).support.card = N
  induction N using Nat.strong_induction_on generalizing n β φ with
  | _ N ih =>
    by_cases hβ : ∀ i, toPerm β i = i
    · obtain _ | n := n
      · have h' := h
        rw [← presented_pair β φ 1 (.inl rfl) 0] at h'
        refine ⟨1, _, _, ?_, fun i => ?_, h'⟩
        · have h2 : toPerm (natGen 2 0 ^ (2 * 1 : ℤ)) = 1 := by
            rw [mul_one, zpow_ofNat]
            exact toPerm_natGen_sq 2 0
          rw [map_mul, h2, mul_one, map_one, mul_one]
          exact toPerm_inclusion _ _ (toPerm_inclusion _ _ (Equiv.ext hβ))
        · fin_cases i
          · exact Even.zero
          · exact Even.zero
      · exact ⟨n, β, φ, Equiv.ext hβ, hφ, h⟩
    push Not at hβ
    obtain ⟨j, hj⟩ := hβ
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
      have h1 := j.isLt
      have h2 := (toPerm β j).isLt
      have h3 : (toPerm β j : ℕ) ≠ j := fun h => hj (Fin.ext h)
      omega⟩
    -- a conjugate that moves the last position but one to the last
    obtain ⟨π, hπ₁, hπ₂⟩ : ∃ π : Equiv.Perm (Fin (k + 2)), π (Fin.last k).castSucc = j ∧
        π (Fin.last (k + 1)) = toPerm β j := by
      set a := (Fin.last k).castSucc
      have hab : a ≠ Fin.last (k + 1) := Fin.castSucc_ne_last _
      refine ⟨Equiv.swap (Equiv.swap a j (Fin.last (k + 1))) (toPerm β j) * Equiv.swap a j,
        ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => hab ?_) hj.symm
        exact (Equiv.swap a j).injective ((Equiv.swap_apply_left a j).trans h)
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    obtain ⟨g, rfl⟩ := toPerm_surjective (k + 2) π
    have h' := (presented_conj β g φ).symm ▸ h
    have hs : toPerm (natGen (k + 2) k) = Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) :=
      toPerm_natGen (k + 1) (by omega)
    obtain ⟨x, hx⟩ := exists_ofCombed_of_fixes_last (n := k + 1)
      (g := g⁻¹ * β * g * natGen (k + 2) k) (by
        simp only [map_mul, map_inv, hs, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ₁]
        rw [← hπ₂, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
    rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, ofCombed_inl, ofCombed_inr] at hx
    have hψ := mem_presented_split (X := X) x.right x.left (φ := φ ∘ toPerm g) (by
      rw [hx, mul_inv_cancel_right]
      exact h')
    refine ih _ ?_ (fun i => ?_) hψ rfl
    swap
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Even.zero
      | cast i =>
        rw [Fin.snoc_castSucc]
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact Even.zero
        | cast i =>
          rw [Fin.snoc_castSucc]
          refine (hφ _).sub ?_
          split_ifs
          exacts [even_two_mul _, Even.zero]
    have hsq : toPerm (natGen (k + 3) k ^ 2)⁻¹ = 1 := by rw [map_inv, toPerm_natGen_sq, inv_one]
    rw [← hN, map_mul toPerm, toPerm_lift_lastLoop, one_mul, map_mul toPerm, hsq, mul_one]
    refine (card_support_inclusion_lt x.right).trans_eq ?_
    have e : toPerm (inclusion (k + 1).le_succ x.right * natGen (k + 2) k) =
        (toPerm g)⁻¹ * toPerm β * (toPerm g)⁻¹⁻¹ := by
      rw [inv_inv, ← map_inv, ← map_mul, ← map_mul,
        ← mul_inv_cancel_right (g⁻¹ * β * g) (natGen (k + 2) k), ← hx, map_mul, map_mul, map_mul,
        toPerm_lift_lastLoop, one_mul, map_inv, hs, Equiv.swap_inv]
    rw [e, Equiv.Perm.card_support_conj]

/-- **Every closed connected oriented 3-manifold is presented by an evenly framed pure braid.** -/
theorem exists_even_pure_presented (X : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] :
    ∃ (n : ℕ) (γ : Canon.BraidGroup (n + 1)) (ψ : Fin (n + 1) → ℤ),
      toPerm γ = 1 ∧ (∀ i, Even (ψ i)) ∧ X.toOther ∈ presented γ ψ := by
  obtain ⟨n, β, φ, hφ, h⟩ := exists_even_presented X
  exact exists_pure_even hφ h

end FurtherProofs.KuperbergHennings
