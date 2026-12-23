/-
Two links on the sides of a plane move apart.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SideTracks
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Knot.Beside.Translate
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion

/-!
# Links moved apart

Two links on the sides of a plane move to any links that tracks lead to, if the second of them is
moved far to the right.  So they move to drawn records side by side, the second one far to the right
of a given one.

## Main results

* `FurtherProofs.ExoticSurfaces.exists_isTrack_join_moved`;
* `FurtherProofs.ExoticSurfaces.exists_isTrack_beside`.
-/

noncomputable section

open BarNatan Knot Lasagna Lasagna.GlTwo Set
open scoped Manifold

namespace FurtherProofs.ExoticSurfaces

/-- The points of a cobordism lie between two planes. -/
theorem exists_forall_abs_lt {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) R3 n₀} {L₁ : Link (𝓡 3) R3 n₁}
    (S : LinkCobordism L₀ L₁) : ∃ N : ℝ, ∀ p ∈ S.carrier, |p.1 0| < N := by
  obtain ⟨B, hB, hS⟩ := S.exists_isCompact_levels
  obtain ⟨N, hN⟩ := (hB.image (f := fun x : R3 => |x 0|) (by fun_prop)).bddAbove
  exact ⟨N + 1, fun p hp => lt_add_of_le_of_pos (hN ⟨p.1, hS p hp, rfl⟩) one_pos⟩

variable {L L' K K' : SpaceLink}

/-- **Two links on the sides of a plane move** to any links that tracks lead to, the second of them
moved far to the right. -/
theorem exists_isTrack_join_moved (h : IsSeparated L K) {S : LinkCobordism L.2 L'.2}
    (hS : S.IsTrack) {T : LinkCobordism K.2 K'.2} (hT : T.IsTrack) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ {M : Link (𝓡 3) R3 K'.1},
      (∀ i t, M i t = K'.2 i t + EuclideanSpace.single 0 s) → ∀ h' : IsSeparated L' ⟨_, M⟩,
      ∃ W : LinkCobordism (L.join K h).2 (L'.join ⟨_, M⟩ h').2, W.IsTrack := by
  obtain ⟨c, hL, hK⟩ := id h
  obtain ⟨N, hN⟩ := exists_forall_abs_lt S
  obtain ⟨N', hN'⟩ := exists_forall_abs_lt T
  refine ⟨max 0 (max (N' + c) (N' + N)), fun s hs M hM h' => ?_⟩
  have h0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hc : N' + c ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hNN : N' + N ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  -- first the second link moves, then the first one
  obtain ⟨T', hT', hmem⟩ := hT.exists_translate (EuclideanSpace.single 0 s) hM
  have hT'c : ∀ p ∈ T'.carrier, c < p.1 0 := fun p hp => by
    rcases hmem p hp with ⟨r, hr, h⟩ | ⟨t, h⟩
    · have := hK _ h
      simp at this
      nlinarith [hr.1, mul_nonneg hr.1 h0]
    · have := (abs_lt.1 (hN' _ h)).1
      simp at this
      linarith
  have hcyl : ∀ p ∈ (LinkCobordism.cylinder L.2).carrier, p.1 0 < c := fun p hp => hL p.1 hp
  obtain ⟨W₁, hW₁⟩ := exists_isUnionOf (K' := ⟨_, M⟩) (LinkCobordism.cylinder L.2) T' hcyl hT'c h
    (isSeparated_ends hcyl hT'c).2
  have hcyl' : ∀ p ∈ (LinkCobordism.cylinder M).carrier, N < p.1 0 := fun p hp => by
    obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 (show p.1 ∈ M.carrier from hp)
    obtain ⟨r, hr⟩ := T.exists_mem_carrier_of_apply.2 i t
    have := (abs_lt.1 (hN' _ hr)).1
    rw [← hit, hM]
    simp
    linarith
  have hSN : ∀ p ∈ S.carrier, p.1 0 < N := fun p hp => (abs_lt.1 (hN p hp)).2
  obtain ⟨W₂, hW₂⟩ := exists_isUnionOf (K := ⟨_, M⟩) (K' := ⟨_, M⟩) S (LinkCobordism.cylinder M)
    hSN hcyl' (isSeparated_ends hcyl hT'c).2 h'
  have hd : ∀ {c : ℝ} {A B : Set (R3 × ℝ)}, (∀ p ∈ A, p.1 0 < c) → (∀ p ∈ B, c < p.1 0) →
      Disjoint A B := fun hA hB => disjoint_left.2 fun p h₁ h₂ => lt_asymm (hA p h₁) (hB p h₂)
  exact ⟨W₁.stack W₂, (hW₁.isTrack (isTrack_cylinder L) hT' (hd hcyl hT'c)).stack
    (hW₂.isTrack hS (isTrack_cylinder ⟨_, M⟩) (hd hSN hcyl'))⟩

/-- **Two links on the sides of a plane move to drawn records side by side**, of which the first is
given and the second lies far to the right. -/
theorem exists_isTrack_beside (h : IsSeparated L K) {A : DrawnRecord} {S : LinkCobordism L.2 A.link}
    (hS : S.IsTrack) (b : ℝ) :
    ∃ (Y : DrawnRecord) (hY : A.IsLeftOf Y) (T : LinkCobordism K.2 Y.link), Y.IsFarRight b ∧
      T.IsTrack ∧ ∀ {V : OrientedTangleDiagram []} (u : A.diagram.Union Y.diagram V),
        ∃ W : LinkCobordism (L.join K h).2 (A.beside Y u hY).link, W.IsTrack := by
  obtain ⟨D⟩ := ClarkMorrisonWalker.nonempty_diagramChoice K.2
  have hD : D.track.IsTrack := ⟨_, D.isotopy, D.isotopy.isTrackOf_track _ _⟩
  obtain ⟨s₀, hs₀⟩ := exists_isTrack_join_moved h (L' := ⟨_, A.link⟩) (K' := ⟨_, D.frame.link⟩)
    hS hD
  obtain ⟨b', hb'⟩ := A.exists_isFarRight_isLeftOf
  obtain ⟨N, hN⟩ := exists_forall_abs_lt D.track
  set s := max s₀ (max b b' + N)
  set v : R3 := EuclideanSpace.single 0 s
  let Y : DrawnRecord := ⟨D.diagram, D.frame.move 0 v, D.showsFrame.move 0 v⟩
  have hv : ∀ i r, Y.link i r = D.frame.link i r + v := fun i r =>
    (Link.move_apply _ _ _ _ _).trans (spaceMove_zero_eq _ _)
  have hfar : Y.IsFarRight (max b b') := fun j r => by
    obtain ⟨τ, hτ⟩ := D.track.exists_mem_carrier_of_apply.2 j r
    have h₁ : -N < D.frame.link j r 0 := (abs_lt.1 (hN _ hτ)).1
    have h₂ : Y.frame.link j r 0 = D.frame.link j r 0 + s := by
      rw [show Y.frame.link j r = _ from hv j r]
      simp [v]
    rw [Y.diagram_apply_zero, h₂]
    linarith [le_max_right s₀ (max b b' + N)]
  have hY := hb' Y (hfar.mono (le_max_right b b'))
  have hsep : IsSeparated ⟨_, A.link⟩ ⟨_, Y.link⟩ := by
    obtain ⟨c, h₁, h₂⟩ := hY
    refine ⟨c, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨i, r, rfl⟩ := Link.mem_carrier.1 hx
    · exact (A.diagram_apply_zero i r).symm.trans_lt (h₁ i r)
    · exact (h₂ i r).trans_eq (Y.diagram_apply_zero i r)
  obtain ⟨T, hT, -⟩ := hD.exists_translate v hv
  exact ⟨Y, hY, T, hfar.mono (le_max_left b b'), hT, fun u => hs₀ s (le_max_left _ _) hv hsep⟩

end FurtherProofs.ExoticSurfaces

end
