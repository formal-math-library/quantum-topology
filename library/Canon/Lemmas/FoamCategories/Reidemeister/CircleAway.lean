/-
A circle away from a web put in and taken out.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlCircle
import Canon.Lemmas.FoamCategories.Reidemeister.StepDual

/-!
# A circle away from the web

A cycle step round points at which the web has no segment puts in a circle.  The colourings of the
new web are those of the old one with a pigment for the circle, and both webs have the same
crossings.  So putting the circle in and taking it out with `N - 1` dots in all is minus the
identity.

## Main results

* `FoamCat.map_comp_map_of_away`: a circle away from the web is minus one.
-/

open GlFoam LinkPoly.FoamEvaluation

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {left : Bool}

/-- Where a web flows forward there is a segment. -/
theorem exists_segment_of_netFlow_pos {p q : ℝ × ℝ} (h : 0 < Γ.netFlow p q) :
    ∃ e, Γ.tail e = p ∧ Γ.head e = q := by
  classical
  by_contra hn
  rw [PlaneWeb.netFlow, Finset.sum_eq_zero fun e he => absurd ⟨e, (Finset.mem_filter.1 he).2⟩ hn,
    zero_sub, neg_pos] at h
  exact h.not_ge (Finset.sum_nonneg fun e _ => Int.natCast_nonneg _)

section Segments

variable (h : IsCycleStep Γ Γ' 1 P left) (ha : ∀ e k, Γ.tail e ≠ P k ∧ Γ.head e ≠ P k)

include h in
/-- A segment of the new web is one of the old web or a side of the circle. -/
theorem exists_segment_or_side (e' : Fin Γ'.numEdges) :
    (∃ e, Γ.tail e = Γ'.tail e' ∧ Γ.head e = Γ'.head e') ∨
      ∃ k, P k = Γ'.tail e' ∧ P (k + 1) = Γ'.head e' := by
  by_contra! hn
  have e := h.netFlow_eq (Γ'.tail e') (Γ'.head e')
  rw [PlaneWeb.netFlow_eq rfl rfl] at e
  have h₁ : ¬0 < Γ.netFlow (Γ'.tail e') (Γ'.head e') := fun h =>
    let ⟨x, hx⟩ := exists_segment_of_netFlow_pos h; hn.1 x hx.1 hx.2
  have h₂ : polygonTurns P (Γ'.tail e') (Γ'.head e') ≤ 0 := Finset.sum_nonpos fun j _ => by
    rw [if_neg fun hj => hn.2 j hj.1 hj.2]
    split_ifs <;> norm_num
  have := Γ'.thickness_pos e'
  push_cast at e
  omega

include h ha in
/-- A segment of the old web is one of the new web. -/
theorem exists_segment_of_away (e : Fin Γ.numEdges) :
    ∃ e', Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e := by
  refine exists_segment_of_netFlow_pos ?_
  rw [h.netFlow_eq, polygonTurns_eq_zero_of_not_corner fun k hk => (ha e k).1 hk.symm, mul_zero,
    add_zero, PlaneWeb.netFlow_eq rfl rfl]
  exact_mod_cast Γ.thickness_pos e

include ha in
/-- The old web rests along the circle. -/
theorem netFlow_side_of_away (k : Fin n) : Γ.netFlow (P k) (P (k + 1)) = 0 :=
  PlaneWeb.netFlow_eq_zero fun e => ⟨fun h => (ha e k).1 h.1, fun h => (ha e k).2 h.2⟩

include h ha in
/-- **The circle takes any pigment.** -/
theorem exists_colouring_of_away {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (a : Fin N) : ∃ γ' : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ' ∧
      IsPigmentStep γ γ' {a} P :=
  exists_pigmentStep h.injective h.three_le h.netFlow_eq hγ (Finset.card_singleton a)
    (fun k => (netFlow_side_of_away ha k).le) fun k i hi =>
      absurd (pigmentFlow_eq_zero_of_netFlow hγ (netFlow_side_of_away ha k) i) hi

include h ha in
/-- **Both webs have the same crossings.** -/
theorem crossings_of_away {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {a : Fin N} (hs : IsPigmentStep γ γ' {a} P)
    (i j : Fin N) : Γ'.upCrossings γ' i j = Γ.upCrossings γ i j ∧
      Γ'.downCrossings γ' i j = Γ.downCrossings γ i j := by
  choose φ hφ using exists_segment_of_away h ha
  have hcol : ∀ e, γ' (φ e) = γ e := fun e => by
    rw [← Γ'.flowColour_ends γ' (e := φ e) rfl, ← Γ.flowColour_ends γ (e := e) rfl]
    refine Finset.filter_congr fun i _ => ?_
    rw [hs, (hφ e).1, (hφ e).2,
      polygonTurns_eq_zero_of_not_corner fun k hk => (ha e k).1 hk.symm, ite_self, add_zero]
  have hside : ∀ e, e ∉ Set.range φ → ∃ k, P k = Γ'.tail e ∧ P (k + 1) = Γ'.head e := fun e hn =>
    (exists_segment_or_side h e).resolve_left fun ⟨x, hx⟩ => hn ⟨x, Γ'.eq_of_ends (by
      rw [(hφ x).1, (hφ x).2, hx.1, hx.2])⟩
  have key : ∀ y k, (Γ'.tail y = P k → Γ'.head y = P (k + 1)) ∧
      (Γ'.head y = P (k + 1) → Γ'.tail y = P k) := fun y k => by
    rcases exists_segment_or_side h y with ⟨x, hx⟩ | ⟨l, hl⟩
    · exact ⟨fun e => absurd (hx.1.trans e) (ha x k).1,
        fun e => absurd (hx.2.trans e) (ha x (k + 1)).2⟩
    · exact ⟨fun e => by rw [← hl.2, h.injective (hl.1.trans e)],
        fun e => by rw [← hl.1, add_right_cancel (h.injective (hl.2.trans e))]⟩
  constructor
  · refine crossings_eq_of_map φ (fun e => (hφ e).1) (fun e => (hφ e).2) hcol
      (fun e hn y w hy hw => ?_) false i j
    obtain ⟨k, hk, hk'⟩ := hside e hn
    obtain ⟨l, hl⟩ : ∃ l, Γ'.tail w = P l := hw.elim (fun e => ⟨k, e.trans hk.symm⟩)
      fun e => ⟨k + 1, e.trans hk'.symm⟩
    exact Γ'.eq_of_ends (by rw [hy, ((key y l).1 (hy.trans hl)), ((key w l).1 hl)])
  · refine crossings_eq_of_map φ (fun e => (hφ e).2) (fun e => (hφ e).1) hcol
      (fun e hn y w hy hw => ?_) true i j
    obtain ⟨k, hk, hk'⟩ := hside e hn
    obtain ⟨l, hl⟩ : ∃ l, Γ'.head w = P (l + 1) := hw.elim (fun e => ⟨k, e.trans hk'.symm⟩)
      fun e => ⟨k - 1, by rw [sub_add_cancel, e, hk]⟩
    exact Γ'.eq_of_ends (by rw [hy, ((key y l).2 (hy.trans hl)), ((key w l).2 hl)])

include h ha in
/-- A colouring of the new web comes from one colouring, with one pigment. -/
theorem eq_of_isPigmentStep_of_away {γ δ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {b c : Fin N} (hb : IsPigmentStep γ γ' {b} P)
    (hc : IsPigmentStep δ γ' {c} P) : γ = δ ∧ b = c := by
  have hz : ∀ β : Fin Γ.numEdges → Finset (Fin N), Γ.pigmentFlow β b (P 0) (P (0 + 1)) = 0 :=
    fun β => Γ.pigmentFlow_eq_zero β b fun e he => by
      rcases Sym2.eq_iff.1 he with ⟨e', -⟩ | ⟨-, e'⟩
      exacts [(ha e 0).1 e', (ha e 0).2 e']
  have e := (hb b (P 0) (P (0 + 1))).symm.trans (hc b (P 0) (P (0 + 1)))
  rw [hz, hz, polygonTurns_side h.injective h.three_le 0, if_pos (Finset.mem_singleton_self b)] at e
  have hbc : b = c := by
    by_contra hne
    simp [hne] at e
  subst hbc
  exact ⟨exchanged_colouring_unique hb.rev hc.rev, rfl⟩

end Segments

open Classical in
/-- **A circle away from the web is minus one**: put in and taken out with `N - 1` dots in all it is
minus the identity. -/
theorem map_comp_map_of_away (h : IsCycleStep Γ Γ' 1 P left)
    (ha : ∀ e k, Γ.tail e ≠ P k ∧ Γ.head e ≠ P k) (ex : HasExits Γ Γ' P) (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') {a b : ℕ} (hab : a + b + 1 = N) :
    ((h.symm.slab (dotPower b)).map hΓ' hΓ).comp ((h.slab (dotPower a)).map hΓ hΓ') =
      -LinearMap.id := by
  set A := colourBlock (SlabFoam.colourMatrix N (h.slab (dotPower a)))
  set B := colourBlock (SlabFoam.colourMatrix N (h.symm.slab (dotPower b)))
  have hAB : A * B = -1 := by
    have isc : ∀ {W : PlaneWeb} (γ : {γ // γ ∈ W.colourings N}), W.IsColouring γ.1 :=
      fun γ => (Finset.mem_filter.1 γ.2).2
    have key : ∀ (γ : {γ // γ ∈ Γ.colourings N}) (c : Fin N),
        ∃ γ' : {γ // γ ∈ Γ'.colourings N}, IsPigmentStep γ.1 γ'.1 {c} P := fun γ c => by
      obtain ⟨γ', hγ', hs⟩ := exists_colouring_of_away h ha (isc γ) c
      exact ⟨⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩, hs⟩
    choose join hjoin using key
    have hA : ∀ γ γ', A γ γ' ≠ 0 → ∃ c, γ' = join γ c := fun γ γ' hn => by
      obtain ⟨c, hc⟩ := h.exists_pigment_of_ne_zero _ hn
      exact ⟨c, Subtype.ext (exchanged_colouring_unique hc (hjoin γ c))⟩
    have hB : ∀ γ c δ, B (join γ c) δ ≠ 0 → γ = δ := fun γ c δ hn => by
      obtain ⟨d, hd⟩ := h.symm.exists_pigment_of_ne_zero _ hn
      exact Subtype.ext (eq_of_isPigmentStep_of_away h ha (hjoin γ c)
        (isPigmentStep_rev_iff.1 hd)).1
    have hterm : ∀ γ c, A γ (join γ c) * B (join γ c) γ =
        (-1) * varFun c ^ (a + b) / ∏ j ∈ Finset.univ.erase c, diagonal ℤ c j := fun γ c => by
      obtain ⟨y, hb, ht, hS, e₁⟩ := h.exists_colourMatrix_eq (isc γ) (isc (join γ c))
        (hΓ.isFillable _ (isc γ)) (hΓ'.isFillable _ (isc (join γ c))) (hjoin γ c)
      obtain ⟨y', hb', ht', -, e₂⟩ := h.symm.exists_colourMatrix_eq (isc (join γ c)) (isc γ)
        (hΓ'.isFillable _ (isc (join γ c))) (hΓ.isFillable _ (isc γ)) (hjoin γ c).rev
      have w := transferWeight_circle h (fun k => by
          rw [h.netFlow_side, netFlow_side_of_away ha]; simp) ex (hasExits_symm ex) 1 1 y y' hS
        (hb'.trans ht.symm) (ht'.trans hb.symm) (hb.symm ▸ hΓ.isFillable _ (isc γ))
        (ht.symm ▸ hΓ'.isFillable _ (isc (join γ c)))
        (fun i j => by rw [hb, ht]; exact (crossings_of_away h ha (hjoin γ c) i j).1)
        fun i j => by rw [hb, ht]; exact (crossings_of_away h ha (hjoin γ c) i j).2
      have hd : ∏ j ∈ Finset.univ.erase c, diagonal ℤ c j ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
      simp only [A, B, colourBlock, Matrix.submatrix_apply]
      rw [e₁, e₂, rename_dotPower, rename_dotPower, eq_div_iff hd, map_pow, map_pow, ← varFun,
        pow_add]
      linear_combination varFun c ^ a * varFun c ^ b * w
    ext γ δ
    rw [Matrix.mul_apply, Matrix.neg_apply]
    by_cases hγ : γ = δ
    · subst hγ
      rw [Matrix.one_apply_eq, ← Fintype.sum_of_injective (join γ) (fun c d e =>
          (eq_of_isPigmentStep_of_away h ha (hjoin γ c) (e ▸ hjoin γ d)).2) _ _
        (fun γ' hn => by
          rw [not_not.1 fun hA' => hn ((hA γ γ' hA').imp fun _ => Eq.symm), zero_mul])
        fun c => (hterm γ c).symm]
      have e := signedSum_eq (S := (Finset.univ : Finset (Fin N)))
        (c := (-1 : RatFun (Fin N) ℤ)) (ε := fun _ => -1) (k := a + b) (fun _ _ => rfl)
        (by simp; omega)
      rw [if_pos (by simp; omega)] at e
      exact e
    · rw [Matrix.one_apply_ne hγ, neg_zero]
      refine Finset.sum_eq_zero fun γ' _ => ?_
      by_contra hn
      obtain ⟨c, rfl⟩ := hA γ γ' (left_ne_zero_of_mul hn)
      exact hγ (hB γ c δ (right_ne_zero_of_mul hn))
  have e : HasColourBlock (((h.symm.slab (dotPower b)).map hΓ' hΓ).comp
      ((h.slab (dotPower a)).map hΓ hΓ')) (A * B) :=
    (SlabFoam.hasColourBlock_map _ _ _).comp (SlabFoam.hasColourBlock_map _ _ _)
  rw [hAB] at e
  have e' := (HasColourBlock.id (N := N) (Γ := Γ)).smul (-1 : SymPoly N ℤ)
  simp only [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, neg_smul,
    one_smul] at e'
  exact e.unique e'

end FoamCat
