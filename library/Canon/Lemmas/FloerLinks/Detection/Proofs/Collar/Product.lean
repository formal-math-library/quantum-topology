/-
A child behind a parallel sheet is a product relative to its signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.LoopRetraction
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.NearParts
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology

/-!
# The children behind a parallel sheet are products

For small width a child of the cut with a point behind the sheet lies behind it and deforms onto
either part of its edge, up to joining within the part.  So each part is path connected and carries
all loops of the child, and a region modelling the child is a product relative to its signs.

## Main results

* `FloerLinks.Detection.Collar.IsVertical.eventually_parts_carry`
* `FloerLinks.Detection.Collar.IsVertical.eventually_isProductRegion`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c : Grid.Cubical.Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A region modelling a piece whose parts are path connected and carry all loops is a product
relative to its signs. -/
theorem IsModel.isProductAt_of_parts (hm : IsModel N κ L c P e)
    (hpc : ∀ b : ℝ, b ^ 2 = 1 → IsPathConnected {x | x ∈ P.edge ∧ 0 ≤ b * P.sign x})
    (hloop : ∀ b : ℝ, b ^ 2 = 1 → ∀ x, x ∈ P.edge → 0 ≤ b * P.sign x → ∀ p : Path x x,
      range p ⊆ P.side → ∃ q : Path x x, range q ⊆ {x | x ∈ P.edge ∧ 0 ≤ b * P.sign x} ∧
        ∃ F : Path.Homotopy p q, range F ⊆ P.side) :
    IsProductAt N κ L c := by
  intro b
  let a : ℝ := if b then -1 else 1
  have ha : a ^ 2 = 1 := by cases b <;> norm_num [a]
  refine ⟨e '' {x | x ∈ P.edge ∧ 0 ≤ a * P.sign x}, hm.edge ▸ image_mono fun x hx => hx.1,
    (hpc a ha).image e.continuous, ?_, ?_, fun q hq p hp => ?_⟩
  · rintro y ⟨x, ⟨hx, hsx⟩, hxy⟩ hpure
    cases b
    · have := hm.sign_neg x hx y hxy.symm hpure
      simp only [a, Bool.false_eq_true, if_false, one_mul] at hsx
      linarith
    · have := hm.sign_pos x hx y hxy.symm hpure
      simp only [a, if_true, neg_mul, one_mul, Left.nonneg_neg_iff] at hsx
      linarith
  · intro y hy hpure
    rw [← hm.edge] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    cases b
    · simpa [a] using (hm.sign_pos x hx y hxy.symm hpure).le
    · simpa [a] using (hm.sign_neg x hx y hxy.symm hpure).le
  · obtain ⟨x, ⟨hx, hsx⟩, rfl⟩ := hq
    let p' : Path x x := (p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply x).symm
    have hp' : range p' ⊆ P.side := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, hz, hzt⟩ := hm.side.ge (hp ⟨t, rfl⟩)
      show e.symm (p t) ∈ P.side
      rwa [← hzt, e.symm_apply_apply]
    obtain ⟨q, hq, F, hF⟩ := hloop a ha x hx hsx p' hp'
    refine ⟨q.map e.continuous, ?_,
      (F.map ⟨e, e.continuous⟩).cast (Path.ext (funext fun _ => e.apply_symm_apply _)) rfl, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨q t, hq ⟨t, rfl⟩, rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact hm.side ▸ ⟨F t, hF ⟨t, rfl⟩, rfl⟩

end FloerLinks.Lattice

namespace FloerLinks.Detection.Collar

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {P : Piece N} {Φ : ℝ → N → N} {ρ a η ε : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- A child with a point behind the sheet lies behind it and is a union of components there; its
parts are the parts there. -/
theorem child_nearSet (ha : a ^ 2 = 1) (hε : 0 < ε) {P₁ : Piece N}
    (hc : P.IsChildOfWidth (collarSheet P a η) ε P₁) (hx : ∃ x ∈ P₁.side, dist P a η x < 0) :
    P₁.side ⊆ nearSet P a η ε ∧
      (∀ x ∈ P₁.side, connectedComponentIn (nearSet P a η ε) x ⊆ P₁.side) ∧
      ∀ b : ℝ, b ^ 2 = 1 →
        {x | x ∈ P₁.edge ∧ 0 ≤ b * P₁.sign x} = nearPart P a η ε b ∩ P₁.side := by
  obtain ⟨-, ⟨x₀, hx₀, hside⟩, ⟨U, -, hPU, hUe⟩, hsig, -⟩ := hc
  obtain ⟨z, hz, hzu⟩ := hx
  have hcut : P₁.side ⊆ {y | 0 ≤ P.cutHeight (collarSheet P a η) ε y} :=
    hside ▸ connectedComponentIn_subset _ x₀
  have hd : Continuous (dist P a η) := contMDiff_dist.continuous
  have hneg : ∀ y ∈ P₁.side, dist P a η y < 0 := by
    have hpre : IsPreconnected P₁.side := hside ▸ isPreconnected_connectedComponentIn
    refine hpre.subset_left_of_subset_union (isOpen_lt hd continuous_const)
      (isOpen_lt continuous_const hd)
      (Set.disjoint_left.2 fun y (h1 : dist P a η y < 0) (h2 : 0 < dist P a η y) => h1.not_gt h2)
      (fun y hy => lt_or_gt_of_ne (show dist P a η y ≠ 0 from fun h0 => ?_)) ⟨z, hz, hzu⟩
    have := hcut hy
    simp only [mem_ofPred_eq, cutHeight_eq ha, h0] at this
    simp [gauge] at this
    linarith
  refine ⟨fun y hy => ⟨hcut hy, hneg y hy⟩, fun y hy => ?_, fun b hb => ?_⟩
  · rw [hside] at hy ⊢
    rw [connectedComponentIn_eq hy]
    exact connectedComponentIn_mono y fun w hw => hw.1
  · have hsign : ∀ y ∈ P₁.edge,
        (0 ≤ b * P₁.sign y ↔ 0 ≤ b * P.cutSign (collarSheet P a η) y) := fun y hy => by
      obtain ⟨h1, h2⟩ := hsig y hy
      rcases sq_eq_one_iff.1 hb with rfl | rfl
      · simp only [one_mul, le_iff_lt_or_eq, h1, eq_comm (a := (0 : ℝ)), h2]
      · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← not_lt, ← not_lt, h1]
    refine Set.ext fun y => ⟨fun ⟨hye, hys⟩ => ?_, fun ⟨⟨_, hy0, hys⟩, hy⟩ => ?_⟩
    · have hside' : y ∈ P₁.side := (show P₁.height y = 0 from hye).ge
      exact ⟨⟨⟨hcut hside', hneg y hside'⟩, (hUe (hPU hside')).symm.trans hye,
        (hsign y hye).1 hys⟩, hside'⟩
    · have hye : y ∈ P₁.edge := (hUe (hPU hy)).trans hy0
      exact ⟨hye, (hsign y hye).2 hys⟩

/-- For small width both parts of a child behind a parallel sheet are path connected and carry
all its loops. -/
theorem IsVertical.eventually_parts_carry (hV : IsVertical P Φ ρ) (ha : a ^ 2 = 1) (hη : 0 < η)
    (hηρ : η < ρ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₁ : Piece N,
      P.IsChildOfWidth (collarSheet P a η) ε P₁ → (∃ x ∈ P₁.side, dist P a η x < 0) →
      ∀ b : ℝ, b ^ 2 = 1 → IsPathConnected {x | x ∈ P₁.edge ∧ 0 ≤ b * P₁.sign x} ∧
        ∀ x, x ∈ P₁.edge → 0 ≤ b * P₁.sign x → ∀ p : Path x x, range p ⊆ P₁.side →
          ∃ q : Path x x, range q ⊆ {x | x ∈ P₁.edge ∧ 0 ≤ b * P₁.sign x} ∧
            ∃ F : Path.Homotopy p q, range F ⊆ P₁.side := by
  obtain ⟨S, hS⟩ := exists_isSlide (P := P) ha
  filter_upwards [eventually_roots (P := P) hη] with ε ⟨w₁, w₂, h⟩ P₁ hc hx b hb
  obtain ⟨hsub, hcomp, hpart⟩ := child_nearSet ha h.pos hc hx
  have hside : IsPathConnected P₁.side := by
    have : LocallyPathConnectedSpace P₁.side := P₁.isCompactSide.locallyPathConnectedSpace
    have : ConnectedSpace P₁.side := isConnected_iff_connectedSpace.1 P₁.isConnected
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  rw [hpart b hb]
  have hA : nearPart P a η ε b ⊆ nearSet P a η ε := fun x hx => hx.1
  -- either part contains a depth onto which the near side deforms, and is joined to it
  obtain ⟨r, s₀, hr, hs0, hs1, hA₀, hjoin⟩ : ∃ r s₀, r ∈ Icc w₁ w₂ ∧ 0 ≤ s₀ ∧ s₀ < 1 ∧
      depthLevel P a η ε r s₀ ⊆ nearPart P a η ε b ∧ ∀ x ∈ nearPart P a η ε b,
        ∃ y ∈ depthLevel P a η ε r s₀, JoinedIn (nearPart P a η ε b) x y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hb.trans ha.symm) with rfl | rfl
    · refine ⟨w₂, slope η w₂, right_mem_Icc.2 h.lt.le, (h.slope_mem hη).1.le, (h.slope_mem hη).2,
        (nearPart_eq_depthLevel h ha hη).ge, fun x hx => ⟨x, ?_, JoinedIn.refl hx⟩⟩
      exact (nearPart_eq_depthLevel h ha hη).le hx
    · exact ⟨w₁, 0, left_mem_Icc.2 h.lt.le, le_rfl, one_pos, depthLevel_subset_nearPart h ha hη,
        fun x hx => exists_joinedIn_nearPart h hV hS ha hη hηρ hx⟩
  obtain ⟨H, hH, hmem, h0, h1, hfix⟩ :=
    exists_retraction hV hS ha hη hηρ h.pos (fun w hw => h.le_iff hw) h.root_pos hr hs0 hs1
  refine ⟨isPathConnected_inter_of_retraction hH.continuousOn hmem h0 h1 hfix hA₀ hA hjoin hside
    hsub hcomp, fun x hxe hxs p hp => ?_⟩
  exact exists_loop_of_retraction hH.continuousOn hmem h0 h1 hfix hA₀ hA hjoin hsub hcomp
    ((hpart b hb).le ⟨hxe, hxs⟩) p hp

/-- **The children behind a parallel sheet are products**: for small width every region modelling
such a child is a product relative to its signs. -/
theorem IsVertical.eventually_isProductRegion {P : Piece SphereThree}
    {Φ : ℝ → SphereThree → SphereThree} (hV : IsVertical P Φ ρ) (ha : a ^ 2 = 1) (hη : 0 < η)
    (hηρ : η < ρ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₁ : Piece SphereThree,
      P.IsChildOfWidth (collarSheet P a η) ε P₁ → (∃ x ∈ P₁.side, dist P a η x < 0) →
      ∀ n κ L c e, Lattice.IsModel n κ L c P₁ e → Lattice.IsProductRegion n L c :=
  (hV.eventually_parts_carry ha hη hηρ).mono fun _ hε P₁ hc hx _ κ _ _ _ hm =>
    ⟨κ, hm.pos, hm.le_one, hm.isProductAt_of_parts (fun b hb => (hε P₁ hc hx b hb).1)
      fun b hb => (hε P₁ hc hx b hb).2⟩

end FloerLinks.Detection.Collar

end
