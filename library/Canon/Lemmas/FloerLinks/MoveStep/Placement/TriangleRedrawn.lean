/-
Third moves redrawn over the model.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ScaledModels
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TriangleMove

/-!
# Redrawn third moves

The two sides of a positive third move can be redrawn over two tangles with the shape of the
model, one way round or the other, by maps of the plane that keep the outside and take each
crossing of the tangles to the crossing between the same two layers.

## Main definitions and results

* `FloerLinks.MovePlacement.TakesCrossing`: a crossing of the tangle goes to one of the
  diagram.
* `FloerLinks.MovePlacement.exists_redrawn_triangle`: the redrawn sides with their crossings.
* `FloerLinks.MovePlacement.exists_moveMaps_triangle`: the redrawn move.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.MovePlacement

variable {D D' S E : DrawnDiagram} {c : ℝ × ℝ} {r R : ℝ} {m : ℕ}

/-- The map takes the crossing of `E` that has, after the first `m`, the number of `u` in the
tangle `S` to the crossing `x` of `D`. -/
def TakesCrossing (E D : DrawnDiagram) (m : ℕ) (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (u : Fin S.numCrossings) (x : Fin D.numCrossings) : Prop :=
  ∀ k : Fin E.numCrossings, (k : ℕ) = m + u → ∀ p, Placement.IsCrossPoint E k p →
    Placement.IsCrossPoint D x (H p)

/-- **Carried triangles carry their crossings by layers.** -/
theorem IsTriangleAt.takesCrossing {L LS : Fin 3 → ℕ} {g : Fin 3 → ℕ → Fin D.numEdges}
    {gS : Fin 3 → ℕ → Fin S.numEdges} {h : IsArcIndex D (roundDisc c R) L g}
    {hS : IsArcIndex S (roundDisc c r) LS gS} {x y z : Fin D.numCrossings}
    {u v w : Fin S.numCrossings} {s t s' t' : Fin 3 → ℝ} (hT : IsTriangleAt h x y z s t)
    (hTS : IsTriangleAt hS u v w s' t') {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : CarriesArcs H (fun i => (hS.chain i).path) fun i => (h.chain i).path)
    (hin : SameInside S E (roundDisc c r) 0 m) (i : Fin 3) :
    TakesCrossing E D m H (![u, v, w] i) (![x, y, z] i) := by
  choose σ _ hσm hσ₀ hσ₁ hσ using hH
  have hmem : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, σ i a ∈ Icc (0 : ℝ) 1 := fun i a ha =>
    ⟨(hσ₀ i).symm.trans_le ((hσm i).monotoneOn ⟨le_rfl, zero_le_one⟩ ha ha.1),
      ((hσm i).monotoneOn ha ⟨zero_le_one, le_rfl⟩ ha.2).trans_eq (hσ₁ i)⟩
  have hgo : ∀ {q}, q ∈ ({((0, s' 0), 1, t' 0), ((0, s' 1), 2, t' 1), ((1, s' 2), 2, t' 2)} :
      Set ((Fin 3 × ℝ) × Fin 3 × ℝ)) →
      ((q.1.1, σ q.1.1 q.1.2), q.2.1, σ q.2.1 q.2.2) ∈
        ({((0, s 0), 1, t 0), ((0, s 1), 2, t 1), ((1, s 2), 2, t 2)} :
          Set ((Fin 3 × ℝ) × Fin 3 × ℝ)) := by
    intro q hq
    obtain ⟨h₁, h₂, -, e⟩ := hTS.arcs.mem q hq
    have hne : q.1.1 ≠ q.2.1 := by
      rcases hq with rfl | rfl | rfl <;> simp
    rcases hT.arcs.meet _ _ _ (hmem _ _ (Ioo_subset_Icc_self h₁)) _
      (hmem _ _ (Ioo_subset_Icc_self h₂))
      ((hσ _ _ (Ioo_subset_Icc_self h₁)).symm.trans ((congrArg H e).trans
        (hσ _ _ (Ioo_subset_Icc_self h₂)))) (fun e' => hne (Prod.mk.inj e').1) with h' | h'
    · exact h'
    · rcases hq with rfl | rfl | rfl <;> simp at h'
  have h₀ : σ 0 (s' 0) = s 0 := (by simpa using hgo (.inl rfl) : _ ∧ _).1
  have h₁ : σ 0 (s' 1) = s 1 := (by simpa using hgo (.inr (.inl rfl)) : _ ∧ _).1
  have h₂ : σ 1 (s' 2) = s 2 := (by simpa using hgo (.inr (.inr rfl)) : _ ∧ _).1
  have hend : ∀ {q : (Fin 3 × ℝ) × Fin 3 × ℝ}, q ∈ ({((0, s' 0), 1, t' 0), ((0, s' 1), 2, t' 1),
      ((1, s' 2), 2, t' 2)} : Set _) → ∀ {a : Fin S.numCrossings} {b : Fin D.numCrossings},
      Placement.IsCrossPoint S a ((hS.chain q.1.1).path q.1.2) →
      Placement.IsCrossPoint D b ((h.chain q.1.1).path (σ q.1.1 q.1.2)) →
      TakesCrossing E D m H a b := by
    intro q hq a b ha hb k hk p hp
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hin.2.2 a k (Nat.zero_le _) (by omega)
    have hpa : Placement.IsCrossPoint S a p := by
      simpa only [Placement.IsCrossPoint, a₁, a₂, a₃, a₄] using hp
    rw [Placement.crossPoint_unique hpa ha, hσ _ _ (Ioo_subset_Icc_self (hTS.arcs.mem q hq).1)]
    exact hb
  fin_cases i
  · exact hend (.inl rfl) hTS.point₀ (h₀.symm ▸ hT.point₀)
  · exact hend (.inr (.inl rfl)) hTS.point₁ (h₁.symm ▸ hT.point₁)
  · exact hend (.inr (.inr rfl)) hTS.point₂ (h₂.symm ▸ hT.point₂)

/-- **A redrawn third move.**  The sides `S` and `S'` have the shape of the model, with three
positive crossings and the top arc meeting the middle one first in `S`. -/
theorem exists_redrawn_triangle {S' : DrawnDiagram} (hr : 0 < r) (hrR : r < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 3 3) (hk' : IsMoveShape D' (roundDisc c R) m 3 3)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    {x y z : Fin D.numCrossings} {x' y' z' : Fin D'.numCrossings}
    (hl : IsLayered D (roundDisc c R) m x y z) (hl' : IsLayered D' (roundDisc c R) m x' y' z')
    (s₁ : StartsTogether D D' (roundDisc c R) (D.overEdge x) (D'.overEdge x'))
    (s₂ : StartsTogether D D' (roundDisc c R) (D.underEdge x) (D'.underEdge x'))
    (s₃ : StartsTogether D D' (roundDisc c R) (D.underEdge y) (D'.underEdge y'))
    (hpos : CyclicThird.IsPositiveSigns (crossingDet D x) (crossingDet D y) (crossingDet D z))
    (hrev : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y) ↔
      Precedes D' (roundDisc c R) (D'.overEdge y') (D'.overEdge x'))
    (hagS : AgreeOutside S S' (roundDisc c r) 0) (haS : CrossingsApart S)
    (haS' : CrossingsApart S') (htS : TouchesRimAtEnds S (roundDisc c r))
    (htS' : TouchesRimAtEnds S' (roundDisc c r)) (hkS : IsMoveShape S (roundDisc c r) 0 3 3)
    (hkS' : IsMoveShape S' (roundDisc c r) 0 3 3)
    (hjS : ∀ p q, Joins S (roundDisc c r) p q ↔ Joins S' (roundDisc c r) p q)
    (hty : HasTriangleType S (roundDisc c r) 0 true true true)
    {u v w : Fin S.numCrossings} {u' v' w' : Fin S'.numCrossings}
    (hlS : IsLayered S (roundDisc c r) 0 u v w) (hlS' : IsLayered S' (roundDisc c r) 0 u' v' w')
    (q₁ : StartsTogether S S' (roundDisc c r) (S.overEdge u) (S'.overEdge u'))
    (q₂ : StartsTogether S S' (roundDisc c r) (S.underEdge u) (S'.underEdge u'))
    (q₃ : StartsTogether S S' (roundDisc c r) (S.underEdge v) (S'.underEdge v'))
    (hrevS : Precedes S (roundDisc c r) (S.overEdge u) (S.overEdge v) ↔
      Precedes S' (roundDisc c r) (S'.overEdge v') (S'.overEdge u')) :
    ∃ (E E' : DrawnDiagram) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      AgreeOutside E E' (roundDisc c r) m ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (TouchesRimAtEnds E (roundDisc c r) ∧ TouchesRimAtEnds E' (roundDisc c r)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
      EqOn H H' (interior (roundDisc c r))ᶜ ∧ H '' roundDisc c r = roundDisc c R ∧
      (KeepsOutside D E c r R m H ∧ KeepsOutside D' E' c r R m H') ∧
      ((SameInside S E (roundDisc c r) 0 m ∧ SameInside S' E' (roundDisc c r) 0 m ∧
          ∀ i, TakesCrossing E D m H (![u, v, w] i) (![x, y, z] i) ∧
            TakesCrossing E' D' m H' (![u', v', w'] i) (![x', y', z'] i)) ∨
        (SameInside S' E (roundDisc c r) 0 m ∧ SameInside S E' (roundDisc c r) 0 m ∧
          ∀ i, TakesCrossing E D m H (![u', v', w'] i) (![x, y, z] i) ∧
            TakesCrossing E' D' m H' (![u, v, w] i) (![x', y', z'] i))) := by
  obtain ⟨L, g, h, L', g', h', s, t, s', t', hT, hT', hrim, hopp⟩ :=
    exists_triangleSides (hr.trans hrR) hag ht ht' hk hk' hj hl hl' s₁ s₂ s₃ hrev
  obtain ⟨LS, gS, hS, LS', gS', hS', sS, tS, sS', tS', hTS, hTS', hrimS, hoppS⟩ :=
    exists_triangleSides hr hagS htS htS' hkS hkS' hjS hlS hlS' q₁ q₂ q₃ hrevS
  obtain ⟨⟨pu, pv, pw⟩, hfirst⟩ := hty u v w hlS
  have hord : HaveSameOrder c c R r h.rimPoint hS.rimPoint := by
    obtain ⟨n, f, θ, θ', hf, hθ, hθ', hfθ⟩ := haveSameOrder_triangle (c := c) (c' := c) hT.arcs
      hTS.arcs (iff_of_true (hT.turn₀.2 hpos.1) (hTS.turn₀.2 (pu.2 rfl)))
      (iff_of_true (hT.turn₁.2 hpos.2.1) (hTS.turn₁.2 (pv.2 rfl)))
      (iff_of_true (hT.turn₂.2 hpos.2.2) (hTS.turn₂.2 (pw.2 rfl)))
    refine ⟨n, f, θ, θ', hf, hθ, hθ', fun i => ?_⟩
    rw [← h.arcEnd_chain, ← hS.arcEnd_chain]
    exact hfθ i
  have hR : 0 < R := hr.trans hrR
  have hSf : FitsDisc S (roundDisc c r) 0 := hagS.2.2.2.2.2.1
  have hS'f : FitsDisc S' (roundDisc c r) 0 := hagS.2.2.2.2.2.2.1
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  have hxS : sS 0 < sS 1 := hTS.order.1 hfirst
  by_cases hx : s 0 < s 1
  · obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hap₁, htouch, hd, hd', heq, himg, hkeep, hc, hc'⟩ :=
      exists_redrawn_of_matching (by norm_num) hr hrR hag hap hap' hclean h h' 1 (fun _ => rfl)
        (fun i => (hrim i).symm) hagS haS haS' htS htS' hS hS' (fun i => (hrimS i).symm) hord
        (hasMatching_triangle hr hR hSf htS hDf ht hT hTS (iff_of_true hxS hx))
        (hasMatching_triangle hr hR hS'f htS' hD'f ht' hT' hTS'
          (iff_of_false (hoppS.1 hxS) (hopp.1 hx)))
    exact ⟨E, E', H, H', hEE', hap₁, htouch, hd, hd', heq, himg, hkeep,
      .inl ⟨hin, hin', fun i =>
        ⟨hT.takesCrossing hTS hc hin i, hT'.takesCrossing hTS' hc' hin' i⟩⟩⟩
  · have hxS' : ¬sS' 0 < sS' 1 := hoppS.1 hxS
    obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hap₁, htouch, hd, hd', heq, himg, hkeep, hc, hc'⟩ :=
      exists_redrawn_of_matching (by norm_num) hr hrR hag hap hap' hclean h h' 1 (fun _ => rfl)
        (fun i => (hrim i).symm) hagS.symm haS' haS htS' htS hS' hS (fun i => hrimS i)
        (by rwa [show hS'.rimPoint = hS.rimPoint from funext fun i => (hrimS i).symm])
        (hasMatching_triangle hr hR hS'f htS' hDf ht hT hTS' (iff_of_false hxS' hx))
        (hasMatching_triangle hr hR hSf htS hD'f ht' hT' hTS
          (iff_of_true hxS (by by_contra q; exact hx (hopp.2 q))))
    exact ⟨E, E', H, H', hEE', hap₁, htouch, hd, hd', heq, himg, hkeep,
      .inr ⟨hin, hin', fun i =>
        ⟨hT.takesCrossing hTS' hc hin i, hT'.takesCrossing hTS hc' hin' i⟩⟩⟩

/-- **A placed third move.** -/
theorem exists_moveMaps_triangle {N : ℕ} (hN : HasMoveModels N) (hR : 0 < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 3 3) (hk' : IsMoveShape D' (roundDisc c R) m 3 3)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    {x y z : Fin D.numCrossings} {x' y' z' : Fin D'.numCrossings}
    (hl : IsLayered D (roundDisc c R) m x y z) (hl' : IsLayered D' (roundDisc c R) m x' y' z')
    (s₁ : StartsTogether D D' (roundDisc c R) (D.overEdge x) (D'.overEdge x'))
    (s₂ : StartsTogether D D' (roundDisc c R) (D.underEdge x) (D'.underEdge x'))
    (s₃ : StartsTogether D D' (roundDisc c R) (D.underEdge y) (D'.underEdge y'))
    (hpos : CyclicThird.IsPositiveSigns (crossingDet D x) (crossingDet D y) (crossingDet D z))
    (hrev : Precedes D (roundDisc c R) (D.overEdge x) (D.overEdge y) ↔
      Precedes D' (roundDisc c R) (D'.overEdge y') (D'.overEdge x')) :
    HasRedrawnMap N D D' c R := by
  have hr : 0 < R / 2 := half_pos hR
  obtain ⟨S, S', hM, hshS, hty⟩ := exists_triangleModel hN c hr
  obtain ⟨a, k, k', hkind, hS₁, hS₂, hjS, -, h₃⟩ := hM.shape
  obtain rfl : a = 3 := hS₁.2.1.symm.trans hshS.2.1
  obtain ⟨rfl, rfl⟩ : k = 3 ∧ k' = 3 := by
    rcases hkind with h | h | h | h | h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
      first | exact ⟨h₂, h₃⟩ | exact absurd h₁ (by norm_num)
  obtain ⟨u, v, w, u', v', w', hlS, hlS', q₁, q₂, q₃, -, o₁, -, -⟩ := h₃ rfl
  obtain ⟨E, E', H, H', hag', hap₁, htouch, hd, hd', heq, himg, -,
    ⟨hin, hin', -⟩ | ⟨hin, hin', -⟩⟩ := exists_redrawn_triangle hr (half_lt_self hR) hag hap hap'
      hclean ht ht' hk hk' hj hl hl' s₁ s₂ s₃ hpos hrev hM.agree hM.apart hM.apart' hM.touches
      hM.touches' hS₁ hS₂ hjS hty hlS hlS' q₁ q₂ q₃ o₁
  · exact ⟨E, E', R / 2, H, H', hr, hap₁, htouch, hd, hd', heq, himg,
      hM.maps E E' m hag' hin hin'⟩
  · exact ⟨E, E', R / 2, H, H', hr, hap₁, htouch, hd, hd', heq, himg,
      hM.maps.symm E E' m hag' hin hin'⟩

end FloerLinks.MovePlacement

end
