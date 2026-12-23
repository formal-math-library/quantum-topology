/-
Fields moved by homeomorphisms inside blobs.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Canon.Lemmas.StatementNotions.OneBall.Contraction
import Canon.Lemmas.StatementNotions.PLBlobs.Parts

/-!
# Fields moved inside blobs

A homeomorphism that maps some blobs of a configuration to themselves and fixes all other points
changes a field only inside these blobs.

## Main definitions

* `PLBlob.IsLift a g e`: the homeomorphism `g` maps the blob `a` to itself, by the homeomorphism `e`
  of the ball, which fixes the boundary.

## Main results

* `PLBlob.SystemOfFields.IsCut.isChange_map`: the moved field agrees with the given one outside the
  blobs.
-/

open Set Topology PLTopology

noncomputable section

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {a b : Blob X}
  {Q : Finset (Blob X)} {x : S.Field X}

/-- Homeomorphisms that fix the boundary preserve the boundary values of fields. -/
theorem SystemOfFields.bd_map_eq {D : Manifold (k + 1)} {e : D.Homeo D} (he : ∀ y ∈ D.rim, e y = y)
    (d : S.Field D) : S.bd (S.map e d) = S.bd d := by
  rw [S.bd_map, show e.boundary = .refl _ from PLHomeo.ext fun y => D.incl_injective
    (he _ (mem_range_self y)), S.map_refl]

/-- The map `g` takes the blob `a` to itself, by the map `e` of the ball that fixes the boundary. -/
structure IsLift (a : Blob X) (g : X → X) (e : a.ball → a.ball) : Prop where
  apply_of_mem_rim : ∀ y ∈ a.ball.rim, e y = y
  map_apply : ∀ y, a.map (e y) = g (a.map y)

namespace IsLift

variable {g : X → X} {e : a.ball → a.ball} (he : IsLift a g e)
include he

/-- Points of the blob that are not in its interior are fixed. -/
theorem apply_eq {z : X} (hz : z ∈ range a.map) (hz' : z ∈ closure (range a.map)ᶜ) : g z = z := by
  obtain ⟨y, rfl⟩ := hz
  have hy : y ∈ a.ball.rim := by
    by_contra hy
    exact a.isPart_map.notMem_closure hy hz'
  rw [← he.2, he.1 y hy]

theorem mem_range {z : X} (hz : z ∈ range a.map) : g z ∈ range a.map := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨e y, he.2 y⟩

end IsLift

/-- A homeomorphism that maps a blob to itself, restricted to the blob. -/
theorem IsLift.exists_homeo {g : X.Homeo X} {e : a.ball.Homeo a.ball} (he : IsLift a g e) :
    ∃ g' : X.Homeo X, (∀ z ∈ range a.map, g' z = g z) ∧ ∀ z ∉ range a.map, g' z = z := by
  classical
  have hA : IsClosed (range a.map) := (isCompact_range a.isPart_map.isPL.continuous).isClosed
  let f : X → X := (range a.map).piecewise g id
  have h1 (z) (hz : z ∈ range a.map) : f z = g z := piecewise_eq_of_mem _ _ _ hz
  have h2 (z) (hz : z ∉ range a.map) : f z = z := piecewise_eq_of_notMem _ _ _ hz
  have hf : Continuous f := by
    refine continuous_piecewise (fun z hz => ?_) g.continuous.continuousOn continuousOn_id
    rw [frontier_eq_closure_inter_closure, hA.closure_eq] at hz
    exact he.apply_eq hz.1 hz.2
  have hPL : IsPL f := g.isPL.of_eq_or isPL_id hf fun z => by
    by_cases hz : z ∈ range a.map
    exacts [.inl (congrArg _ (h1 z hz)), .inr (congrArg _ (h2 z hz))]
  have hb : Function.Bijective f := by
    refine ⟨fun z w hzw => ?_, fun w => ?_⟩
    · by_cases hz : z ∈ range a.map <;> by_cases hw : w ∈ range a.map
      · rw [h1 z hz, h1 w hw] at hzw
        exact EquivLike.injective g hzw
      · rw [h1 z hz, h2 w hw] at hzw
        exact (hw (hzw ▸ he.mem_range hz)).elim
      · rw [h2 z hz, h1 w hw] at hzw
        exact (hz (hzw ▸ he.mem_range hw)).elim
      · rwa [h2 z hz, h2 w hw] at hzw
    · by_cases hw : w ∈ range a.map
      · obtain ⟨y, rfl⟩ := hw
        refine ⟨a.map (e.symm y), (h1 _ (mem_range_self _)).trans ?_⟩
        rw [← he.2, e.apply_symm_apply]
      · exact ⟨w, h2 w hw⟩
  obtain ⟨g', hg'⟩ := exists_homeo_of_bijective hPL hb
  exact ⟨g', fun z hz => hg' ▸ h1 z hz, fun z hz => hg' ▸ h2 z hz⟩

/-- A field moved inside one blob. -/
theorem SystemOfFields.IsCut.map_eq_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a)
    {g : X.Homeo X} {e : a.ball.Homeo a.ball} (he : IsLift a g e)
    (hg : ∀ z ∉ range a.map, g z = z) :
    S.map g x = S.replace a (S.map e (S.restrict a x)) x := by
  obtain ⟨R, M, i, j, h, m, m', r, hij, hi, -, hm, hm', -, hr, hr', hi'⟩ :=
    hx.exists_replace ha (S.map e (S.restrict a x))
  have hi' := hi' (SystemOfFields.bd_map_eq he.1 _).symm
  have hg' (z) (hz : z ∈ closure (range a.map)ᶜ) : g z = z := by
    by_cases h : z ∈ range a.map
    exacts [he.apply_eq h hz, hg z h]
  refine S.eq_of_restricts_surjective h.proj_surjective (S.restricts_sum hij hi' hr' ?_ ?_)
    hm'.restricts_proj
  · rw [hi]
    have h1 := S.restricts_comp (S.restricts_comp (S.restricts_map g x) (hx.restricts ha.1))
      (S.restricts_map_symm e _)
    convert h1 using 1
    exact funext fun y => by
      change _ = g (a.map (e.symm y))
      rw [← he.2, e.apply_symm_apply]
  · have h1 := S.restricts_comp (S.restricts_map g x) (S.restricts_comp hm.restricts_proj hr)
    convert h1 using 1
    have hj := h.range_comp_right hij
    rw [hi] at hj
    exact funext fun y => (hg' _ (hj.subset (mem_range_self y))).symm

/-- Different innermost blobs of a configuration only meet in boundary points. -/
theorem SystemOfFields.IsCut.mem_rim (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a)
    (hb : Minimal (· ∈ Q) b) (hab : a ≠ b) {y : b.ball} (hy : b.map y ∈ range a.map) :
    y ∈ b.ball.rim := by
  obtain ⟨N, O, R, i, o, i', r, h, m, hi, hi', hbm, ham, hm⟩ := hx.exists_summands ha hb hab
  obtain ⟨z, hz⟩ := hy
  by_contra hy
  refine IsSum.left_ne_right hi y (i' z) (h.eq_of_proj_eq (fun h' => hy (hi.mem_rim h')) ?_)
  exact (congrFun hbm y).trans (hz.symm.trans (congrFun ham z).symm)

/-- **Fields moved inside the blobs of a configuration** agree outside these blobs. -/
theorem SystemOfFields.IsCut.isChange_map (hx : S.IsCut Q x) {V : Finset (Blob X)}
    (hV : ∀ a ∈ V, Minimal (· ∈ Q) a) {g : X.Homeo X} {e : ∀ a : Blob X, a.ball.Homeo a.ball}
    (he : ∀ a ∈ V, IsLift a g (e a)) (hg : ∀ z, (∀ a ∈ V, z ∉ range a.map) → g z = z) :
    S.IsChange V x (S.map g x) := by
  classical
  induction V using Finset.induction_on generalizing x g with
  | empty =>
    rw [show g = .refl _ from PLHomeo.ext fun z => hg z (by simp), S.map_refl]
    exact .refl
  | insert a V haV ih =>
    have ha := Finset.mem_insert_self a V
    have hV' (b) (hb : b ∈ V) : b ∈ insert a V := Finset.mem_insert_of_mem hb
    obtain ⟨g₁, h₁, h₂⟩ := (he a ha).exists_homeo
    have h₃ (z) (hz : z ∈ range a.map) : g (g₁.symm z) = z := by
      obtain ⟨y, rfl⟩ := hz
      have : g₁ (a.map ((e a).symm y)) = a.map y := by
        rw [h₁ _ (mem_range_self _), ← (he a ha).2, (e a).apply_symm_apply]
      rw [← this, g₁.symm_apply_apply, h₁ _ (mem_range_self _)]
    have h₄ (z) (hz : z ∉ range a.map) : g (g₁.symm z) = g z := by
      conv_lhs => rw [← h₂ z hz, g₁.symm_apply_apply]
    have hx₁ := hx.map_eq_replace (hV a ha) (g := g₁) (e := e a)
      ⟨(he a ha).1, fun y => ((he a ha).2 y).trans (h₁ _ (mem_range_self y)).symm⟩ h₂
    have hc := hx₁ ▸ hx.replace (hV a ha) (S.map (e a) (S.restrict a x))
    have h := ih hc (fun b hb => hV b (hV' b hb)) (g := g₁.symm.trans g) (fun b hb =>
      ⟨(he b (hV' b hb)).1, fun y => ?_⟩) fun z hz => ?_
    · rw [← S.map_trans, show g₁.trans (g₁.symm.trans g) = g from PLHomeo.ext fun z =>
        congrArg g (g₁.symm_apply_apply z)] at h
      refine .head ⟨hx.mono fun b hb => (hV b hb).1, a, ha, _, hx₁⟩
        (h.mono (fun b hb => hV b (hV' b hb)) (fun b hb => (hV b hb).1)
          (fun b hb => ⟨b, hV' b hb, le_rfl⟩) hc)
    · change _ = g (g₁.symm (b.map y))
      by_cases hy : b.map y ∈ range a.map
      · rw [h₃ _ hy, (he b (hV' b hb)).1 y (hx.mem_rim (hV a ha) (hV b (hV' b hb))
          (fun h => haV (h ▸ hb)) hy)]
      · rw [h₄ _ hy, (he b (hV' b hb)).2]
    · change g (g₁.symm z) = z
      by_cases hz' : z ∈ range a.map
      · exact h₃ z hz'
      · rw [h₄ z hz']
        exact hg z fun b hb => (Finset.mem_insert.1 hb).elim (fun h => h ▸ hz') (hz b)

end PLBlob

end
