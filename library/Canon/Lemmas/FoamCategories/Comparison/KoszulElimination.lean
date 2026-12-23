/-
Elimination of a Koszul factor with exact right entries.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Canon.Lemmas.FoamCategories.Comparison.KoszulHead

/-!
# Elimination of a Koszul factor

A first factor that is a Koszul factorization whose right entries are exact can be left out: the
homology is that of the other factors over the quotient by those entries, whatever the left
entries are.

* `FoamCat.ColouredKR.exists_preimage_totalD`: a cycle whose values at the empty set lie in the
  ideal of the right entries is a boundary of an element without values there.
* `FoamCat.ColouredKR.transfer_elimination`: the elimination.
-/

namespace FoamCat.ColouredKR

open MvPolynomial Koszul

variable {k σ τ : Type} [CommRing k] {m c : ℕ} {F : Fin (m + 1) → Factor k σ}
  {a b : Fin c → MvPolynomial σ k} {e : (F 0).Gen ≃ Finset (Fin c)}

/-- A cycle of at least the size `i`, at `i = 0` with values at the empty set in the ideal of
the right entries, is a boundary of an element of at least the size `i + 1`. -/
theorem exists_preimage_totalD_atLeast (h : IsKoszulHead F a b e) (hexact : IsExact b)
    (hsq : ∀ x, totalD F (totalD F x) = 0) : ∀ (n i : ℕ), i + n = c + 1 → ∀ z,
      totalD F z = 0 → (∀ g, AtLeast i (peel e z g)) →
        (i = 0 → ∀ g, peel e z g ∅ ∈ Ideal.span (Set.range b)) →
        ∃ u, (∀ g, AtLeast (i + 1) (peel e u g)) ∧ totalD F u = z
  | 0, i, hi, z, _, hz, _ => by
    refine ⟨0, fun g S _ => by simp, ?_⟩
    have h0 : peel e z = 0 := Finsupp.ext fun g => (hz g).eq_zero (by omega)
    rw [map_zero]
    exact ((LinearEquiv.map_eq_zero_iff _).1 h0).symm
  | n + 1, i, hi, z, hcyc, hz, hbase => by
    classical
    have hcoord : ∀ {j : ℕ} (x : Total F), (∀ g, AtLeast j (peel e x g)) →
        ∀ S : Finset (Fin c), S.card < j → coordAt e S x = 0 := fun x hx S hS =>
      Finsupp.ext fun g => hx g S hS
    have hsolve : ∀ g, ∃ v, lowering b v = cardPart i (peel e z g) := fun g => by
      rcases i with _ | i
      · obtain ⟨v, -, hv⟩ := exists_lowering_eq_single b (T := Finset.univ)
          (p := peel e z g ∅) (by simpa using hbase rfl g)
        refine ⟨v, ?_⟩
        rw [hv, (inCard_cardPart 0 (peel e z g)).eq_single, cardPart_apply,
          if_pos Finset.card_empty]
      · refine hexact _ (by rw [cardPart_apply, if_neg (by simp)]) ?_
        rw [← cardPart_lowering]
        refine Finsupp.ext fun S => ?_
        rw [cardPart_apply, Finsupp.zero_apply]
        split_ifs with hS
        · have e₁ := (peel_totalD h z S).1 g
          rw [hcyc, map_zero, Finsupp.zero_apply, Finsupp.zero_apply,
            hcoord z hz S (by omega), map_zero, Finsupp.zero_apply, mul_zero, add_zero,
            differential_eq, LinearMap.add_apply, Finsupp.add_apply,
            (hz g).raising a S (by omega), zero_add] at e₁
          exact e₁.symm
        · rfl
    choose v hv using hsolve
    let w : (∀ j : Fin m, (F j.succ).Gen) →₀ Finset (Fin c) →₀ MvPolynomial σ k :=
      Finsupp.onFinset (peel e z).support
        (fun g => if peel e z g = 0 then 0 else cardPart (i + 1) (v g))
        (fun g hg => Finsupp.mem_support_iff.2 fun e₀ => hg (if_pos e₀))
    set u : Total F := (peel e).symm w with hu_def
    have hu : ∀ g, InCard (i + 1) (peel e u g) := fun g => by
      rw [hu_def, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
      split_ifs
      · exact fun _ _ => rfl
      · exact inCard_cardPart _ _
    have hlow : ∀ g, lowering b (peel e u g) = cardPart i (peel e z g) := fun g => by
      rw [hu_def, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
      split_ifs with h0
      · rw [h0, map_zero, map_zero]
      · rw [← cardPart_lowering, hv, (inCard_cardPart i _).cardPart_eq]
    have hrest : ∀ g, AtLeast (i + 1) (peel e (z - totalD F u) g) := fun g S hS => by
      rw [map_sub, Finsupp.sub_apply, Finsupp.sub_apply, (peel_totalD h u S).1 g,
        hcoord u (fun g => (hu g).atLeast le_rfl) S hS, map_zero, Finsupp.zero_apply, mul_zero,
        add_zero, differential_eq, LinearMap.add_apply, Finsupp.add_apply,
        ((hu g).raising a).atLeast (Nat.le_succ _) S hS, zero_add, hlow, cardPart_apply]
      split_ifs with hc
      · exact sub_self _
      · rw [hz g S (by omega), sub_zero]
    obtain ⟨u', hu', hu'z⟩ := exists_preimage_totalD_atLeast h hexact hsq n (i + 1) (by omega)
      (z - totalD F u) (by rw [map_sub, hcyc, hsq, sub_zero]) hrest (by simp)
    refine ⟨u + u', fun g S hS => ?_, by rw [map_add, hu'z, add_sub_cancel]⟩
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hu g S (by omega),
      hu' g S (by omega), add_zero]

/-- A cycle whose values at the empty set lie in the ideal of the right entries is a boundary of
an element without values there. -/
theorem exists_preimage_totalD (h : IsKoszulHead F a b e) (hexact : IsExact b)
    (hsq : ∀ x, totalD F (totalD F x) = 0) {z : Total F} (hz : totalD F z = 0)
    (hmem : ∀ g, coordAt e ∅ z g ∈ Ideal.span (Set.range b)) :
    ∃ u, coordAt e ∅ u = 0 ∧ totalD F u = z := by
  obtain ⟨u, hu, huz⟩ := exists_preimage_totalD_atLeast h hexact hsq (c + 1) 0 (by omega) z hz
    (fun _ S hS => absurd hS (by omega)) (fun _ => hmem)
  exact ⟨u, Finsupp.ext fun g => hu g ∅ (by simp), huz⟩

variable {wt : σ → ℤ} {wt' : τ → ℤ} {γ : ℤ}

/-- **A first factor with exact right entries can be left out**, passing to the quotient by
those entries. -/
theorem transfer_elimination (hT : IsTotalComplex F wt γ) (h : IsKoszulHead F a b e)
    (hexact : IsExact b) (hq : (F 0).qDegree (e.symm ∅) = 0)
    (ψ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hψ : Function.Surjective ψ)
    (hker : RingHom.ker ψ.toRingHom = Ideal.span (Set.range b))
    (hdeg : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j) :
    IsTotalComplex (fun i : Fin m => (F i.succ).map ψ.toRingHom) wt' γ ∧
      ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k]
        totalHomology (fun i : Fin m => (F i.succ).map ψ.toRingHom) wt' ε i j) := by
  classical
  let T := totalMap (fun i : Fin m => F i.succ) ψ.toRingHom
  let π : Total F →ₗ[k] Total fun i : Fin m => (F i.succ).map ψ.toRingHom :=
    { toFun := fun x => T (coordAt e ∅ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, LinearMap.map_smul_of_tower (coordAt e ∅) r,
          ← algebraMap_smul (MvPolynomial σ k) r (coordAt e ∅ x), map_smulₛₗ,
          ← algebraMap_smul (MvPolynomial τ k) r (T _)]
        exact congrArg (· • _) (ψ.commutes r) }
  have hT0 : ∀ (y : Total fun i : Fin m => F i.succ),
      (∀ g, y g ∈ Ideal.span (Set.range b)) ↔ T y = 0 := fun y => by
    simp only [← hker, RingHom.mem_ker]
    exact ⟨fun H => Finsupp.ext H, fun H g => DFunLike.congr_fun H g⟩
  have hsurjT : Function.Surjective T :=
    Finsupp.mapRange_surjective _ (map_zero ψ.toRingHom) hψ
  have hd : ∀ x, π (totalD F x) =
      totalD (fun i : Fin m => (F i.succ).map ψ.toRingHom) (π x) := fun x => by
    change T _ = totalD _ (T _)
    rw [← (totalMap_totalD _ _ _).1, ← sub_eq_zero, ← map_sub, ← hT0]
    intro g
    rw [Finsupp.sub_apply, coordAt_apply, ← peel_apply, (peel_totalD h x ∅).1 g, differential_eq,
      LinearMap.add_apply, Finsupp.add_apply]
    have e₀ : raising a (peel e x g) ∅ = 0 :=
      AtLeast.raising (i := 0) (fun _ hS => absurd hS (by omega)) a ∅ (by simp)
    rw [e₀, zero_add, Finset.card_empty, pow_zero, one_mul, add_sub_cancel_right]
    exact lowering_apply_empty_mem b _
  have hlift : ∀ x, (∀ g, coordAt e ∅ x g ∈ Ideal.span (Set.range b)) ↔ π x = 0 := fun x =>
    hT0 _
  have hsurj : Function.Surjective π := fun y => by
    obtain ⟨y₀, hy₀⟩ := hsurjT y
    refine ⟨(peel e).symm (y₀.mapRange (Finsupp.single ∅) (Finsupp.single_zero _)), ?_⟩
    change T _ = y
    rw [← hy₀]
    refine congrArg T (Finsupp.ext fun g => ?_)
    rw [coordAt_apply, ← peel_apply, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply,
      Finsupp.single_eq_same]
  refine transfer_totalHomology hT π hd (fun x => ?_) (fun ε i j x hx => ?_) hsurj ?_ ?_
  · change T _ = totalDelta _ (T _)
    rw [(peel_totalD h x ∅).2, (totalMap_totalD _ _ _).2]
  · refine totalMap_mem_totalPiece _ _ hdeg fun g => ?_
    obtain ⟨h₁, h₂⟩ := hx (join e g ∅)
    rw [coordAt_apply]
    simp only [Fin.sum_univ_succ, h.parity_eq, h.homDegree_eq] at h₁ h₂
    simp only [join, Fin.cons_zero, Fin.cons_succ, e.apply_symm_apply, Finset.card_empty,
      Nat.cast_zero, zero_add, hq] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← hd, ← hlift] at hy
    obtain ⟨u, hu, hux⟩ := exists_preimage_totalD h hexact hT.sq (hT.sq x) hy
    refine ⟨x - u, by rw [map_sub, hux, sub_self], ?_⟩
    rw [map_sub, sub_eq_self]
    exact (congrArg T hu).trans (map_zero T)
  · rintro x hx ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := hsurj y
    rw [← hd, ← sub_eq_zero, ← map_sub, ← hlift] at hy
    obtain ⟨u, -, hu⟩ := exists_preimage_totalD h hexact hT.sq
      (z := totalD F y - x) (by rw [map_sub, hT.sq, hx, sub_zero]) hy
    exact ⟨y - u, by rw [map_sub, hu, sub_sub_cancel]⟩

end FoamCat.ColouredKR
