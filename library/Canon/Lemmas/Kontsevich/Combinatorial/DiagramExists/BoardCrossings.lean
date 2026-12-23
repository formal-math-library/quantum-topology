/-
The blackboard number of a closed component as the signed number of its self-crossings.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Tangle.BoardDepth
import Canon.Lemmas.Tangle.CrossingSign
import Canon.Lemmas.Tangle.MorseBridge

/-!
# The blackboard number counts the self-crossings

For a closed component of a tangle whose diagram has a word, the linking integral with the
push-off towards the viewer is, after turning the viewer's axis up, the linking integral with a
vertically lifted copy, and so counts the self-crossings with their signs.

* `TangleB.boardNumber_circle_eq_sum_selfCrossings`: the blackboard number of a closed component
  is the sum of the signs of its self-crossings.
-/

open Set
open Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- Space turned about the `x`-axis so that the axis of the viewer points upwards. -/
def turnToViewer (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.2, -v.2.1)

/-- The turned velocity is the velocity of the turned curve. -/
theorem hasDerivAt_turnToViewer {γ : ℝ → ℝ × ℝ × ℝ} {γ' : ℝ × ℝ × ℝ} {s : ℝ}
    (h : HasDerivAt γ γ' s) : HasDerivAt (fun τ => turnToViewer (γ τ)) (turnToViewer γ') s :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).hasFDerivAt.comp_hasDerivAt s h

/-- The Gauss linking integral does not see the turn. -/
theorem gaussLinking_turnToViewer {γ₁ γ₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : Differentiable ℝ γ₁)
    (h₂ : Differentiable ℝ γ₂) (T : ℝ) :
    GaussLinking.gaussLinking T (fun s => turnToViewer (γ₁ s)) (fun s => turnToViewer (γ₂ s)) =
      GaussLinking.gaussLinking T γ₁ γ₂ := by
  have e : ∀ u v d : ℝ × ℝ × ℝ, GaussLinking.gaussIntegrand (turnToViewer u) (turnToViewer v)
      (turnToViewer d) = GaussLinking.gaussIntegrand u v d := fun u v d => by
    simp only [GaussLinking.gaussIntegrand, GaussLinking.det3, GaussLinking.dot3, turnToViewer]
    ring_nf
  have es : ∀ u v : ℝ × ℝ × ℝ, turnToViewer u - turnToViewer v = turnToViewer (u - v) := by
    intro u v
    ext <;> simp [turnToViewer]
    ring
  simp only [GaussLinking.gaussLinking]
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  rw [(hasDerivAt_turnToViewer (h₁ s).hasDerivAt).deriv,
    (hasDerivAt_turnToViewer (h₂ t).hasDerivAt).deriv, es, e]

/-- Two different points of one component over one point of the plane lie at a crossing, and one
of the two parameters can be taken in front. -/
theorem IsMorseWord.exists_isCross_front {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord w) {κ : Fin c} {q : ℝ × ℝ} {σ σ' : ℝ}
    (hne : T.circle κ σ ≠ T.circle κ σ') (hq : proj (T.circle κ σ) = q)
    (hq' : proj (T.circle κ σ') = q) :
    ∃ p s t, T.IsCross q p s t ∧ ∃ f : ℝ × ℝ, proj (T.circle κ f.1) = q ∧
      proj (T.circle κ f.2) = q ∧ (T.circle κ f.1).2.1 < (T.circle κ f.2).2.1 ∧
      (∀ j ∈ T.jets, proj j.1 = q → j.1 = T.circle κ f.1 ∨ j.1 = T.circle κ f.2) ∧
      det2 (proj (deriv (T.circle κ) f.1)) (proj (deriv (T.circle κ) f.2)) ≠ 0 ∧
      Real.sign (det2 (proj (deriv (T.circle κ) f.1)) (proj (deriv (T.circle κ) f.2))) =
        if (p = true ↔ s = t) then 1 else -1 := by
  have hjet : ∀ r, (T.circle κ r, deriv (T.circle κ) r) ∈ T.jets := fun r => Or.inr ⟨κ, r, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, T.IsNode q g := by
    rcases hW.ne_zero_and_alone_or_isNode (hjet σ) with ⟨-, halone⟩ | ⟨g, hg⟩
    · exact absurd (halone _ (hjet σ') (hq'.trans hq.symm)).symm hne
    · exact ⟨g, hq ▸ hg⟩
  obtain ⟨p, s, t, hcross⟩ : ∃ p s t, T.IsCross q p s t := by
    rcases g with g | b | b
    · exact ⟨_, _, _, hg⟩
    all_goals
      obtain ⟨κ', r, -, -, -, -, -, -, hall⟩ := hg
      exact absurd ((hall _ (hjet σ) hq).trans (hall _ (hjet σ') hq').symm) hne
  obtain ⟨j, hj, j', hj', hjq, hjq', hy, hall, hdet, hsign⟩ := hcross.exists_front_back
  have key : ∃ f : ℝ × ℝ, (T.circle κ f.1, deriv (T.circle κ) f.1) = j ∧
      (T.circle κ f.2, deriv (T.circle κ) f.2) = j' := by
    rcases hall _ (hjet σ) hq with e | e <;> rcases hall _ (hjet σ') hq' with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact ⟨(σ, σ'), T.jets_ext (hjet σ) hj e, T.jets_ext (hjet σ') hj' e'⟩
    · exact ⟨(σ', σ), T.jets_ext (hjet σ') hj e', T.jets_ext (hjet σ) hj' e⟩
    · exact absurd (e.trans e'.symm) hne
  obtain ⟨f, rfl, rfl⟩ := key
  exact ⟨p, s, t, hcross, f, hjq, hjq', hy, hall, hdet, hsign⟩

/-- **The blackboard number of a closed component counts its self-crossings.** Let `Q` be the set
of the points of the plane under two points of the closed component `κ` of a tangle whose diagram
has a word, and let `ε` give at each of them the sign of the crossing. The blackboard number of
`κ` is the sum of these signs. -/
theorem boardNumber_circle_eq_sum_selfCrossings {T : TangleB a c}
    {w : List (Slab RibbonCat.sig)} (hW : T.IsMorseWord w) (κ : Fin c) (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q, q ∈ Q ↔ ∃ σ σ', T.circle κ σ ≠ T.circle κ σ' ∧
      proj (T.circle κ σ) = q ∧ proj (T.circle κ σ') = q)
    (ε : ℝ × ℝ → ℤ)
    (hε : ∀ q ∈ Q, ∀ p s t, T.IsCross q p s t → ε q = if (p = true ↔ s = t) then 1 else -1) :
    boardNumber T (Sum.inr κ) = ((∑ q ∈ Q, ε q : ℤ) : ℝ) := by
  classical
  have hc : ContDiff ℝ 2 (T.circle κ) := contDiff_infty.1 (T.circle_contDiff κ) 2
  have hdiff : Differentiable ℝ (T.circle κ) := hc.differentiable (by norm_num)
  have hex : ∀ q ∈ Q, ∃ p s t, T.IsCross q p s t ∧ ∃ f : ℝ × ℝ, proj (T.circle κ f.1) = q ∧
      proj (T.circle κ f.2) = q ∧ (T.circle κ f.1).2.1 < (T.circle κ f.2).2.1 ∧
      (∀ j ∈ T.jets, proj j.1 = q → j.1 = T.circle κ f.1 ∨ j.1 = T.circle κ f.2) ∧
      det2 (proj (deriv (T.circle κ) f.1)) (proj (deriv (T.circle κ) f.2)) ≠ 0 ∧
      Real.sign (det2 (proj (deriv (T.circle κ) f.1)) (proj (deriv (T.circle κ) f.2))) =
        if (p = true ↔ s = t) then 1 else -1 := fun q hq => by
    obtain ⟨σ, σ', hne, h, h'⟩ := (hQ q).1 hq
    exact hW.exists_isCross_front hne h h'
  choose! p s t hcross f hf₁ hf₂ hy hall hdet hsign using hex
  -- the two points of a pair of the component
  have pair : ∀ {σ σ'}, (T.circle κ σ).2.1 < (T.circle κ σ').2.1 →
      proj (T.circle κ σ) = proj (T.circle κ σ') → proj (T.circle κ σ) ∈ Q ∧
      T.circle κ σ = T.circle κ (f (proj (T.circle κ σ))).1 ∧
      T.circle κ σ' = T.circle κ (f (proj (T.circle κ σ))).2 := by
    intro σ σ' hlt he
    set q := proj (T.circle κ σ) with hq
    have hmem : q ∈ Q := (hQ q).2 ⟨σ, σ', fun e => hlt.ne (by rw [e]), rfl, he.symm⟩
    refine ⟨hmem, ?_⟩
    have hy' := hy q hmem
    rcases hall q hmem _ (Or.inr ⟨κ, σ, rfl⟩ : (T.circle κ σ, deriv (T.circle κ) σ) ∈ T.jets) rfl
      with e | e <;>
    rcases hall q hmem _ (Or.inr ⟨κ, σ', rfl⟩ : (T.circle κ σ', deriv (T.circle κ) σ') ∈ T.jets)
      he.symm with e' | e' <;> simp only at e e' <;> rw [e, e'] at hlt
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨e, e'⟩
    · exact absurd hlt (lt_asymm hy')
    · exact absurd hlt (lt_irrefl _)
  -- a small depth
  obtain ⟨h, hh, hsmall⟩ : ∃ h : ℝ, 0 < h ∧
      ∀ q ∈ Q, h < (T.circle κ (f q).2).2.1 - (T.circle κ (f q).1).2.1 := by
    have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), ∀ q ∈ Q,
        x < (T.circle κ (f q).2).2.1 - (T.circle κ (f q).1).2.1 :=
      (Q.eventually_all).2 fun q hq =>
        (eventually_lt_nhds (sub_pos.2 (hy q hq))).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hx'⟩ := ((eventually_mem_nhdsWithin).and h1).exists
    exact ⟨x, hx, hx'⟩
  have himm : T.IsProjImmersed := fun j hj => hW.proj_ne_zero hj
  have hno : ∀ δ ∈ Ioc (0 : ℝ) h, T.NoPairAt (Sum.inr κ) δ := by
    intro δ hδ σ _ σ' _ he
    have he' : T.circle κ σ = T.circle κ σ' + δ • ((0, -1, 0) : ℝ × ℝ × ℝ) := he
    have hy' : (T.circle κ σ).2.1 = (T.circle κ σ').2.1 - δ := by rw [he']; simp [sub_eq_add_neg]
    have hp : proj (T.circle κ σ) = proj (T.circle κ σ') := by rw [he']; simp [proj]
    obtain ⟨hm, e, e'⟩ := pair (by linarith [hδ.1]) hp
    have := hsmall _ hm
    rw [← e, ← e'] at this
    linarith [hδ.2]
  rw [boardNumber_eq_depthLinking himm hh hno]
  -- turn the axis of the viewer upwards
  set γ : ℝ → ℝ × ℝ × ℝ := fun τ => turnToViewer (T.circle κ τ) with hγ
  have hshift : (fun τ => γ τ + (0, 0, h)) =
      fun τ => turnToViewer (T.circle κ τ + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) := by
    funext τ
    ext <;> simp [hγ, turnToViewer]
    ring
  have hlink : T.depthLinking (Sum.inr κ) h =
      GaussLinking.gaussLinking 1 γ (fun τ => γ τ + (0, 0, h)) := by
    rw [hshift, gaussLinking_turnToViewer hdiff (hdiff.add_const _)]
    rfl
  have hderiv : ∀ τ, deriv γ τ = turnToViewer (deriv (T.circle κ) τ) := fun τ =>
    (hasDerivAt_turnToViewer (hdiff τ).hasDerivAt).deriv
  have hcross' : ∀ q, GaussLinking.crossDet γ γ (f q) =
      det2 (proj (deriv (T.circle κ) (f q).1)) (proj (deriv (T.circle κ) (f q).2)) := fun q => by
    simp only [GaussLinking.crossDet, hderiv, turnToViewer, det2, proj]
  have hheight : ∀ x : ℝ × ℝ, GaussLinking.heightDiff γ γ x =
      (T.circle κ x.2).2.1 - (T.circle κ x.1).2.1 := fun x => by
    simp only [GaussLinking.heightDiff, hγ, turnToViewer]
    ring
  have hzero : ∀ x : ℝ × ℝ, GaussLinking.planeDistSq γ γ x = 0 ↔
      proj (T.circle κ x.1) = proj (T.circle κ x.2) := fun x => by
    simp only [GaussLinking.planeDistSq, hγ, turnToViewer, proj, Prod.mk.injEq]
    constructor
    · intro e
      constructor <;> nlinarith [sq_nonneg ((T.circle κ x.1).1 - (T.circle κ x.2).1),
        sq_nonneg ((T.circle κ x.1).2.2 - (T.circle κ x.2).2.2)]
    · rintro ⟨e₁, e₂⟩
      rw [e₁, e₂]
      ring
  have hinjf : ∀ q ∈ Q, ∀ q' ∈ Q, f q = f q' → q = q' := fun q hq q' hq' e => by
    rw [← hf₁ q hq, e, hf₁ q' hq']
  have hsum := GaussLinking.gaussLinking_add_vertical_eq_sum (c := γ) one_pos
    (by
      show ContDiff ℝ 2 fun τ => turnToViewer (T.circle κ τ)
      exact hc.fst.prodMk (hc.snd.snd.prodMk hc.snd.fst.neg))
    (fun τ => by simp only [hγ, T.circle_periodic κ τ]) (Q.image f)
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact (hzero _).2 ((hf₁ q hq).trans (hf₂ q hq).symm))
    (fun σ σ' h0 hpos => by
      have he := (hzero (σ, σ')).1 h0
      rw [hheight] at hpos
      obtain ⟨hm, e, e'⟩ := pair (by linarith) he
      obtain ⟨-, n, hn⟩ := T.circle_eq_imp e
      obtain ⟨-, n', hn'⟩ := T.circle_eq_imp e'
      exact ⟨_, Finset.mem_image_of_mem f hm, ⟨n, by linarith⟩, ⟨n', by linarith⟩⟩)
    (fun x hx y hy => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hy
      rintro ⟨n, hn⟩
      have hper : T.circle κ ((f q').2 + n * 1) = T.circle κ (f q').2 :=
        (T.circle_periodic κ).int_mul n _
      have : q = q' := by rw [← hf₂ q hq, hn, hper, hf₂ q' hq']
      rw [this])
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [hcross']
      exact hdet q hq) hh
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [hheight]
      exact hsmall q hq)
  rw [hlink, hsum, mul_div_cancel_left₀ _ (by positivity), Finset.sum_image hinjf, Int.cast_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hcross', hsign q hq, hε q hq _ _ _ (hcross q hq)]
  split_ifs <;> simp

end TangleB
