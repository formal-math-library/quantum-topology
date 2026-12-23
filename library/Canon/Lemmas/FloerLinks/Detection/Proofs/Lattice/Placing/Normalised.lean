/-
Lemmas only: a sheet that is a function of one coordinate where its rim is balanced.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Band
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleMeet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Straightened

/-!
# Normalised sheets

Let every suture of a modelled piece meet a middle slab.  A path of sheets makes the crossings of a
sheet with the sutures straight in middle slabs, and there the coordinate is off the overlap, so
the stretch keeps it.  After it every zero where the balance is at most a given `c < 1` in size
comes from near a crossing, so it is in a middle slab too and the map is linear in that coordinate
near it.

## Main results

* `FloerLinks.Lattice.exists_slabLikeSheet_of_straightened`
* `FloerLinks.Lattice.exists_slabLikeSheet`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- Where the map is not one in argument near a point, nearby it is not one either. -/
theorem isOpen_setOf_unitValue_ne_one {g : Space → ℂ} (hg : Continuous g) :
    IsOpen {z | g z ≠ 0 ∧ unitValue (g z) ≠ 1} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hc : ContinuousAt (fun y => unitValue (g y)) z :=
    ((Complex.continuous_ofReal.continuousAt).comp
      (hg.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hz.1))).mul hg.continuousAt
  exact (hg.continuousAt.eventually_ne hz.1).and (hc.eventually_ne hz.2)

/-- **The stretched sheet is a function of one coordinate where the rim is balanced**, if it is
near its crossings with the sutures. -/
theorem exists_slabLikeSheet_of_straightened (hN : 0 < N) (hreg : L.IsRegular)
    (hm : IsModel N κ L c₀ P e) (hφ : P.IsSheet φ)
    (hcross : ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      φ (e.symm (toSphereThree y)) = 1 → ∃ (q : Plane) (a : ℝ), a ≠ 0 ∧ y ∈ middleSlab N q ∧
        ∀ᶠ z in 𝓝 y, φ (e.symm (toSphereThree z)) =
          Complex.exp ((a * (z (axisIndex q) - y (axisIndex q)) : ℝ) * Complex.I))
    {c : ℝ} (hc : c < 1) :
    ∃ (Φ : ℝ → SphereThree → ℂ) (W : Set Space), P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
      IsOpen W ∧ {y | readHeight P e y = 0 ∧ IsBalancedWithin N κ L c y} ⊆ W ∧
      IsSlabLike N (fun z => Φ 1 (e.symm (toSphereThree z))) W := by
  have hκ := hm.pos
  have hκ₁ := hm.le_one
  -- near the crossings
  set U : Set Space := {y | ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
    ∀ᶠ z in 𝓝 y, φ (e.symm (toSphereThree z)) =
      Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I)} with hUdef
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨q, hq, a, t, ha, hev⟩ => ?_
    filter_upwards [(isOpen_middleSlab N q).mem_nhds hq, hev.eventually_nhds] with z hz hz'
    exact ⟨q, hz, a, t, ha, hz'⟩
  obtain ⟨D, hD, hD0, hkeep, hcoord, hend⟩ := exists_sheetPath_stretch hN hreg hm hφ hc hU
    fun y hy hs h1 => by
      obtain ⟨q, a, ha, hq, hev⟩ := hcross y hy hs h1
      exact ⟨q, hq, a, _, ha, hev⟩
  set g := fun z => φ (D 1 (e.symm (toSphereThree z))) with hg
  have hgc : Continuous g := hφ.contMDiff.continuous.comp ((D 1).continuous.comp
    (e.symm.continuous.comp Canon.continuous_toSphereThree))
  set W₁ : Set Space := {y | ∃ q, y ∈ middleSlab N q ∧ ∃ a t : ℝ, a ≠ 0 ∧
    ∀ᶠ z in 𝓝 y, g z = Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I)} with hW₁def
  have hW₁ : IsOpen W₁ := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨q, hq, a, t, ha, hev⟩ => ?_
    filter_upwards [(isOpen_middleSlab N q).mem_nhds hq, hev.eventually_nhds] with z hz hz'
    exact ⟨q, hz, a, t, ha, hz'⟩
  refine ⟨fun u x => φ (D u x), W₁ ∪ {z | g z ≠ 0 ∧ unitValue (g z) ≠ 1}, hD,
    funext fun x => by simp [hD0], fun hne u _ x hx => hne _ ?_,
    hW₁.union (isOpen_setOf_unitValue_ne_one hgc), fun y ⟨hy, hb⟩ => ?_, fun z hz h1 => ?_⟩
  · show 0 ≤ P.height (D u x)
    rw [(hkeep u x).1]
    exact hx
  · have hx : e.symm (toSphereThree y) ∈ P.side := le_of_eq (Eq.symm hy)
    have hn : ‖g y‖ = 1 :=
      hφ.norm_eq_one _ (show 0 ≤ P.height _ by rw [(hkeep 1 _).1]; exact hx)
    by_cases h1 : g y = 1
    · left
      have hpos : 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
          (magnified N κ (vertexNear N y) y) := by
        have hy' : toSphereThree y ∈ e '' P.edge := ⟨_, hy, e.apply_symm_apply _⟩
        rw [hm.edge] at hy'
        have h := ((mem_frontier_roundedPart_iff hN hreg.acute hκ hκ₁).1
          ((toSphereThree_mem_frontier_roundedSide_iff hreg.acute hκ hκ₁).1 hy')).2
        exact faceShare_pos (h.symm ▸ by norm_num : (0 : ℝ) <
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y)
          (h.symm ▸ by norm_num : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y < 1)
      obtain ⟨z, ⟨q, hzq, a, t, ha, hev⟩, hzy⟩ := hend y hy h1 (by
        rw [signBalance, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        exact hb)
      have hq : z (axisIndex q) = y (axisIndex q) :=
        hcoord 1 y z hzy q (.inr (not_isInOverlap_of_mem_middleSlab hκ hκ₁ hzq))
      have hyq : y ∈ middleSlab N q := by
        obtain ⟨n, hn3, hn8⟩ := hzq
        exact ⟨n, hn3, hq ▸ hn8⟩
      refine ⟨q, hyq, a, t, ha, ?_⟩
      -- the points near `y` go near `z` and keep the coordinate
      have hf : Continuous fun y' => e (D 1 (e.symm (toSphereThree y'))) :=
        e.continuous.comp ((D 1).continuous.comp
          (e.symm.continuous.comp Canon.continuous_toSphereThree))
      have hofs : ContinuousAt ofSphereThree (e (D 1 (e.symm (toSphereThree y)))) := by
        rw [hzy]
        exact (Canon.contMDiffOn_ofSphereThree.continuousOn).continuousAt
          (isOpen_compl_singleton.mem_nhds (Canon.toSphereThree_ne_northPole z))
      have hdest := hofs.comp (f := fun y' => e (D 1 (e.symm (toSphereThree y')))) hf.continuousAt
      have hval : ofSphereThree (e (D 1 (e.symm (toSphereThree y)))) = z := by
        rw [hzy, Canon.ofSphereThree_toSphereThree]
      have hne : ∀ᶠ y' in 𝓝 y, e (D 1 (e.symm (toSphereThree y'))) ≠ SphereThree.northPole :=
        hf.continuousAt.eventually_ne (by rw [hzy]; exact Canon.toSphereThree_ne_northPole z)
      filter_upwards [hdest.tendsto.eventually (hval.symm ▸ hev), hne,
        (isOpen_middleSlab N q).mem_nhds hyq] with y' hy' hne' hs'
      have hto := (Canon.toSphereThree_ofSphereThree hne').symm
      have hq' := hcoord 1 y' _ hto q (.inl (not_isInOverlap_of_mem_middleSlab hκ hκ₁ hs'))
      simp only [comp_apply] at hy'
      rw [← hq', ← hy', hg, ← hto, e.symm_apply_apply]
    · exact .inr ⟨by intro h; simp [h] at hn, by rwa [unitValue_eq_self hn]⟩
  · rcases hz with hz | hz
    · obtain ⟨q, hzq, a, t, ha, hev⟩ := hz
      refine ⟨q, hzq, a, ha, ?_⟩
      have h0 : Complex.exp ((a * (z (axisIndex q) - t) : ℝ) * Complex.I) = 1 := by
        rw [← hev.self_of_nhds]
        have h1' : unitValue (g z) = 1 := h1
        rwa [unitValue_eq_self] at h1'
        rw [hev.self_of_nhds]
        exact Complex.norm_exp_ofReal_mul_I _
      filter_upwards [hev] with z' hz'
      show g z' = _
      rw [hz', show a * (z' (axisIndex q) - t) =
        a * (z' (axisIndex q) - z (axisIndex q)) + a * (z (axisIndex q) - t) by ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, h0, mul_one]
    · exact absurd h1 hz.2

/-- **A sheet can be made slab-like where its rim is balanced.** -/
theorem exists_slabLikeSheet (hN : 0 < N) (hreg : L.IsRegular) (hm : IsModel N κ L c₀ P e)
    (hf : P.filled = ∅) (hφ : P.IsSheet φ)
    (hmeet : ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      (connectedComponentIn {z | readHeight P e z = 0 ∧ readSign P e z = 0} y ∩
        ⋃ q, middleSlab N q).Nonempty)
    {c : ℝ} (hc : c < 1) :
    ∃ (Φ : ℝ → SphereThree → ℂ) (W : Set Space), P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
      IsOpen W ∧ {y | readHeight P e y = 0 ∧ IsBalancedWithin N κ L c y} ⊆ W ∧
      IsSlabLike N (fun z => Φ 1 (e.symm (toSphereThree z))) W := by
  obtain ⟨Φ, hΦ, hΦ0, hΦne, hcross⟩ := hm.exists_straightenedSheet hN hreg hφ hf
    (isOpen_middleSlab N) (fun _ _ hy => not_isInOverlap_of_mem_middleSlab hm.pos hm.le_one hy)
    hmeet
  obtain ⟨Ψ, W, hΨ, hΨ0, hΨne, hW, hsub, hslab⟩ := exists_slabLikeSheet_of_straightened hN hreg hm
    (hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩) hcross hc
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘv⟩ := exists_joinedPath hΦ hΨ hΨ0.symm
  refine ⟨Θ, W, hΘ, hΘ0.trans hΦ0, fun hne u hu x hx => ?_, hW, hsub, by rwa [hΘ1]⟩
  obtain ⟨v, hv, h | h⟩ := hΘv u hu <;> rw [h]
  · exact hΦne hne v hv x hx
  · exact hΨne (hΦne hne 1 ⟨zero_le_one, le_rfl⟩) v hv x hx

end FloerLinks.Lattice

end
