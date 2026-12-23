/-
The Dehn group of a necklace of bigons.
-/
import Canon.Lemmas.Knot.Menasco.DehnPeripheral
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# The Dehn group of a necklace of bigons

When the black regions are bigons the white edges at the two ends of a bigon are the same all
round the chain, so a power of the quotient of the two meridians at a bigon commutes with both,
and the two meridians generate the group.

## Main results

* `Knot.Menasco.ArcData.exists_generators`: in a necklace two values of corners generate and a
  power of their quotient commutes with both;
* `Knot.DehnGroup.exists_generators_of_isNecklace`.
-/

namespace Knot

open Diagram

namespace Menasco.ArcData

variable {H V K : Type*} (S : ArcData H V K) [Finite K] {G : Type*} [Group G]

/-- In a chain of black bigons the values at two corners generate the quotients of all the values,
and a power of their quotient commutes with both. -/
theorem exists_generators (hb : S.BlackBigons) {q : H ⊕ V → G}
    (hq : S.toSquareData.IsSquareRelation q) (k₀ : K) (hk₀ : S.side k₀ = false) :
    ∃ p : ℕ, 0 < p ∧
      (∀ k, q (.inl (S.wh k)) * (q (.inl (S.wh k₀)))⁻¹ ∈
          Subgroup.closure {q (.inl (S.wh k₀)) * (q (.inr (S.bl k₀)))⁻¹,
            q (.inl (S.wh (S.nb k₀))) * (q (.inr (S.bl k₀)))⁻¹} ∧
        q (.inr (S.bl k)) * (q (.inl (S.wh k₀)))⁻¹ ∈
          Subgroup.closure {q (.inl (S.wh k₀)) * (q (.inr (S.bl k₀)))⁻¹,
            q (.inl (S.wh (S.nb k₀))) * (q (.inr (S.bl k₀)))⁻¹}) ∧
      Commute ((q (.inl (S.wh (S.nb k₀))) * (q (.inl (S.wh k₀)))⁻¹) ^ p)
        (q (.inl (S.wh k₀)) * (q (.inr (S.bl k₀)))⁻¹) := by
  set a := q (.inl (S.wh k₀)) with ha
  set c := q (.inl (S.wh (S.nb k₀))) with hc
  set β := q (.inr (S.bl k₀))
  -- the step along the chain
  let τ : K → K := fun k => S.mate (S.nw k)
  have hτside : ∀ k, S.side (τ k) = S.side k := fun k => by simp [τ, S.side_mate, S.side_nw]
  have hτwh : ∀ k, S.wh (τ k) = S.wh k := fun k => by simp [τ, S.wh_mate, S.wh_nw]
  have hτwh' : ∀ k, S.wh (S.nb (τ k)) = S.wh (S.nb k) := fun k => by
    simp only [τ]
    rw [← hb, S.wh_mate, S.nb_nw, S.wh_nw]
  have hτbl : ∀ k, S.side k = false → q (.inr (S.bl (τ k))) =
      q (.inl (S.wh (S.nb k))) * (q (.inr (S.bl k)))⁻¹ * q (.inl (S.wh k)) := fun k hk => by
    have h := hq k hk
    simp only [τ, S.bl_mate]
    rw [mul_inv_eq_iff_eq_mul] at h
    calc q (.inr (S.bl (S.nw k)))
        = q (.inl (S.wh (S.nb k))) * (q (.inr (S.bl k)))⁻¹ *
            (q (.inr (S.bl k)) * (q (.inl (S.wh (S.nb k))))⁻¹ * q (.inr (S.bl (S.nw k)))) := by
          group
      _ = _ := by rw [← h]
  let orb : ℕ → K := fun j => τ^[j] k₀
  have horb : ∀ j, S.side (orb j) = false ∧ q (.inl (S.wh (orb j))) = a ∧
      q (.inl (S.wh (S.nb (orb j)))) = c := fun j => by
    induction j with
    | zero => exact ⟨hk₀, rfl, rfl⟩
    | succ j ih =>
      simp only [orb, Function.iterate_succ_apply']
      exact ⟨(hτside _).trans ih.1, by rw [hτwh]; exact ih.2.1, by rw [hτwh']; exact ih.2.2⟩
  -- two steps multiply by the quotient of the white values on either side
  have htwo : ∀ m, q (.inr (S.bl (orb (2 * m)))) =
      (c * a⁻¹) ^ m * β * a⁻¹ * ((c * a⁻¹) ^ m)⁻¹ * a := fun m => by
    induction m with
    | zero => simp [orb, β]
    | succ m ih =>
      have h1 := hτbl (orb (2 * m)) (horb _).1
      have h2 := hτbl (orb (2 * m + 1)) (horb _).1
      simp only [show τ (orb (2 * m)) = orb (2 * m + 1) from
        (Function.iterate_succ_apply' τ _ k₀).symm, (horb _).2.1, (horb _).2.2] at h1
      simp only [show τ (orb (2 * m + 1)) = orb (2 * (m + 1)) from
        (Function.iterate_succ_apply' τ _ k₀).symm, (horb _).2.1, (horb _).2.2] at h2
      rw [h2, h1, ih, pow_succ']
      group
  have hinj : Function.Injective τ := fun x y h => by
    have := congrArg (fun k => S.nw (S.mate k)) h
    simpa [τ, S.mate_mate, S.nw_nw] using this
  obtain ⟨p, hp, hper⟩ : ∃ p, 0 < p ∧ τ^[p] k₀ = k₀ := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => τ^[n] k₀
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    refine ⟨j - i, by omega, (hinj.iterate i) ?_⟩
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact e.symm
  have hz : Commute ((c * a⁻¹) ^ p) (a * β⁻¹) := by
    have h := htwo p
    rw [show orb (2 * p) = k₀ by
      simp only [orb, two_mul, Function.iterate_add_apply, hper]] at h
    change β = _ at h
    have h' : (c * a⁻¹) ^ p * (β * a⁻¹) = β * a⁻¹ * (c * a⁻¹) ^ p := by
      conv_rhs => rw [h]
      group
    simpa using (Commute.inv_right h')
  refine ⟨p, hp, ?_, hz⟩
  set W := Subgroup.closure ({a * β⁻¹, c * β⁻¹} : Set G)
  have hx : a * β⁻¹ ∈ W := Subgroup.subset_closure (by simp)
  have hy : c * β⁻¹ ∈ W := Subgroup.subset_closure (by simp)
  have hca : c * a⁻¹ ∈ W := by
    have : c * a⁻¹ = c * β⁻¹ * (a * β⁻¹)⁻¹ := by group
    rw [this]
    exact mul_mem hy (inv_mem hx)
  have hwhite : ∀ {g : G}, g = a ∨ g = c → g * a⁻¹ ∈ W := by
    rintro g (rfl | rfl)
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hca
  have key : ∀ k, (q (.inl (S.wh k)) = a ∨ q (.inl (S.wh k)) = c) ∧
      (q (.inl (S.wh (S.nb k))) = a ∨ q (.inl (S.wh (S.nb k))) = c) ∧
        q (.inr (S.bl k)) * a⁻¹ ∈ W := fun k => by
    have h := S.walk k₀ k
    induction h with
    | refl =>
      refine ⟨.inl rfl, .inr rfl, ?_⟩
      have : β * a⁻¹ = (a * β⁻¹)⁻¹ := by group
      rw [show q (.inr (S.bl k₀)) = β from rfl, this]
      exact inv_mem hx
    | @tail k k' _ e ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rcases e with rfl | rfl | rfl
      · exact ⟨h2, by rw [S.nb_nb]; exact h1, by rw [S.bl_nb]; exact h3⟩
      · refine ⟨by rw [S.wh_nw]; exact h1, by rw [S.nb_nw, S.wh_nw]; exact h2, ?_⟩
        -- the square relation at one of the two vertices
        have hsq : q (.inl (S.wh k)) * (q (.inr (S.bl (S.nw k))))⁻¹ =
            q (.inr (S.bl k)) * (q (.inl (S.wh (S.nb k))))⁻¹ ∨
            q (.inl (S.wh (S.nb k))) * (q (.inr (S.bl (S.nw k))))⁻¹ =
            q (.inr (S.bl k)) * (q (.inl (S.wh k)))⁻¹ := by
          cases hs : S.side k
          · exact .inl (hq k hs)
          · refine .inr ?_
            have h := hq (S.nb k) (by rw [S.side_nb, hs]; rfl)
            rwa [S.nb_nb, S.bl_nb, ← S.nb_nw, S.bl_nb] at h
        rcases hsq with h | h <;> rw [mul_inv_eq_iff_eq_mul] at h
        · have : q (.inr (S.bl (S.nw k))) * a⁻¹ = q (.inl (S.wh (S.nb k))) * a⁻¹ *
              (q (.inr (S.bl k)) * a⁻¹)⁻¹ * (q (.inl (S.wh k)) * a⁻¹) := by
            rw [h]; group
          rw [this]
          exact mul_mem (mul_mem (hwhite h2) (inv_mem h3)) (hwhite h1)
        · have : q (.inr (S.bl (S.nw k))) * a⁻¹ = q (.inl (S.wh k)) * a⁻¹ *
              (q (.inr (S.bl k)) * a⁻¹)⁻¹ * (q (.inl (S.wh (S.nb k))) * a⁻¹) := by
            rw [h]; group
          rw [this]
          exact mul_mem (mul_mem (hwhite h1) (inv_mem h3)) (hwhite h2)
      · exact ⟨by rw [S.wh_mate]; exact h1, by rw [← hb, S.wh_mate]; exact h2,
          by rw [S.bl_mate]; exact h3⟩
  exact fun k => ⟨hwhite (key k).1, (key k).2.2⟩

end Menasco.ArcData

namespace DehnGroup

variable {D : PD} {d₀ : D.Dart}

/-- **A necklace is generated by two meridians.**  If the regions of one colour of a connected
reduced prime alternating code are all bigons, two elements that are meridians or inverses of
meridians generate the Dehn group and a positive power of their quotient commutes with both. -/
theorem exists_generators_of_isNecklace (hc : D.IsConnected) (hr : D.IsReduced)
    (ha : D.IsAlternating) (hp : D.IsPrime)
    (hN : (Menasco.arcData D hc hr ha hp d₀).IsNecklace) :
    ∃ (x y : DehnGroup D d₀) (k : ℕ), (∃ d, x = meridian D d₀ d ∨ x = (meridian D d₀ d)⁻¹) ∧
      (∃ d, y = meridian D d₀ d ∨ y = (meridian D d₀ d)⁻¹) ∧
      Subgroup.closure {x, y} = ⊤ ∧ 0 < k ∧ Commute ((y * x⁻¹) ^ k) x ∧
      Commute ((y * x⁻¹) ^ k) y := by
  open Menasco in
  set S := arcData D hc hr ha hp d₀
  set Q := regionValue D d₀ with hQ
  have hq : S.toSquareData.IsSquareRelation Q := isSquareRelation_regionValue D d₀ hp
  have hval : ∀ d : D.Dart,
      (D.isOver d = true → Q (.inl (S.wh d)) = of D d₀ d ∧ Q (.inr (S.bl d)) = of D d₀ (D.rot d)) ∧
      (D.isOver d = false →
        Q (.inl (S.wh d)) = of D d₀ (D.rot d) ∧ Q (.inr (S.bl d)) = of D d₀ d) := fun d =>
    ⟨fun h => by simp [S, Q, Menasco.arcData, Menasco.squareData, Menasco.regionValue, h],
      fun h => by simp [S, Q, Menasco.arcData, Menasco.squareData, Menasco.regionValue, h]⟩
  have hmer : ∀ k, ∃ d, Q (.inl (S.wh k)) * (Q (.inr (S.bl k)))⁻¹ = meridian D d₀ d ∨
      Q (.inl (S.wh k)) * (Q (.inr (S.bl k)))⁻¹ = (meridian D d₀ d)⁻¹ := fun k => ⟨k, by
    cases h : D.isOver k
    · right; rw [((hval k).2 h).1, ((hval k).2 h).2, meridian, mul_inv_rev, inv_inv]
    · left; rw [((hval k).1 h).1, ((hval k).1 h).2]; rfl⟩
  -- turn the colours so that the black regions are bigons
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : D.Dart, S.side k₀ = false := by
    cases h : D.isOver d₀
    · exact ⟨d₀, h⟩
    · exact ⟨D.rot d₀, by show D.isOver _ = false; rw [PD.isOver_rot_eq_not, h]; rfl⟩
  have main : ∀ (a b β : DehnGroup D d₀) (p : ℕ), 0 < p →
      (∀ d, of D d₀ d * a⁻¹ ∈ Subgroup.closure {a * β⁻¹, b * β⁻¹}) →
      Commute ((b * a⁻¹) ^ p) (a * β⁻¹) →
      (∃ d, a * β⁻¹ = meridian D d₀ d ∨ a * β⁻¹ = (meridian D d₀ d)⁻¹) →
      (∃ d, b * β⁻¹ = meridian D d₀ d ∨ b * β⁻¹ = (meridian D d₀ d)⁻¹) →
      ∃ (x y : DehnGroup D d₀) (k : ℕ), (∃ d, x = meridian D d₀ d ∨ x = (meridian D d₀ d)⁻¹) ∧
        (∃ d, y = meridian D d₀ d ∨ y = (meridian D d₀ d)⁻¹) ∧
        Subgroup.closure {x, y} = ⊤ ∧ 0 < k ∧ Commute ((y * x⁻¹) ^ k) x ∧
        Commute ((y * x⁻¹) ^ k) y := by
    intro a b β p hp' hgen hcm hx hy
    have e : b * β⁻¹ * (a * β⁻¹)⁻¹ = b * a⁻¹ := by group
    refine ⟨_, _, p, hx, hy, ?_, hp', by rw [e]; exact hcm, ?_⟩
    · set W := Subgroup.closure ({a * β⁻¹, b * β⁻¹} : Set (DehnGroup D d₀))
      have ha' : a⁻¹ ∈ W := by simpa [of_base] using hgen d₀
      refine eq_top_iff.2 fun g _ => ?_
      have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := dehnRels D d₀))) := by
        rw [PresentedGroup.closure_range_of]; trivial
      refine (Subgroup.closure_le W).2 ?_ hg
      rintro _ ⟨d, rfl⟩
      have := mul_mem (hgen d) (inv_mem ha')
      rwa [inv_inv, inv_mul_cancel_right] at this
    · rw [e, show b * β⁻¹ = b * a⁻¹ * (a * β⁻¹) by group]
      exact ((Commute.refl (b * a⁻¹)).pow_left p).mul_right hcm
  rcases hN with hN | hN
  · obtain ⟨p, hp', hgen, hcm⟩ := S.exists_generators hN hq k₀ hk₀
    refine main _ _ _ p hp' (fun d => ?_) hcm (hmer k₀)
      (by have := hmer (S.nb k₀); rwa [S.bl_nb] at this)
    cases h : D.isOver d
    · rw [← ((hval d).2 h).2]; exact (hgen d).2
    · rw [← ((hval d).1 h).1]; exact (hgen d).1
  · have hq' : S.transpose.toSquareData.IsSquareRelation (fun r => Q r.swap) := fun k hk =>
      (hq k hk).symm
    obtain ⟨p, hp', hgen, hcm⟩ := S.transpose.exists_generators hN hq' k₀ hk₀
    have hinv : ∀ k, ∃ d, Q (.inr (S.bl k)) * (Q (.inl (S.wh k)))⁻¹ = meridian D d₀ d ∨
        Q (.inr (S.bl k)) * (Q (.inl (S.wh k)))⁻¹ = (meridian D d₀ d)⁻¹ := fun k => by
      obtain ⟨d, h | h⟩ := hmer k
      · exact ⟨d, .inr (by rw [← h, mul_inv_rev, inv_inv])⟩
      · exact ⟨d, .inl (by rw [← inv_inj, mul_inv_rev, inv_inv, h])⟩
    refine main _ _ _ p hp' (fun d => ?_) hcm (hinv k₀)
      (by have := hinv (S.nw k₀); rwa [S.wh_nw] at this)
    cases h : D.isOver d
    · rw [← ((hval d).2 h).2]; exact (hgen d).1
    · rw [← ((hval d).1 h).1]; exact (hgen d).2

end DehnGroup

end Knot
