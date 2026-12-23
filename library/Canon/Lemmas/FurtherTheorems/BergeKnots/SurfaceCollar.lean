/-
The collar of a knot in a Heegaard surface.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Mathlib.Analysis.Convex.PathConnected

/-!
# The collar of a knot in a Heegaard surface

A tube of a knot along the surface of a splitting gives a collar of the knot in the surface.  In a
connected surface every point off the core of a collar is joined off the core to one of its sides.

## Main results

* `FurtherTheorems.BergeKnots.isOpenEmbedding_surfaceCollar`
* `FurtherTheorems.BergeKnots.joinedIn_compl_core`
-/

open Set Topology FloerLinks.Greene
open scoped Manifold

namespace FurtherTheorems.BergeKnots

/-- The real diameters of a tube along the surface of a splitting are a collar of the knot in the
surface. -/
theorem isOpenEmbedding_surfaceCollar {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {H₁ H₂ : Set M} {k : Knot.Link (𝓡 3) M 1}
    {U : Knot.Tube k} (hU : IsSurfaceTube H₁ H₂ U) :
    IsOpenEmbedding fun p : Circle × ℝ =>
      (⟨U 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)), (hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩ :
        ↥(H₁ ∩ H₂)) := by
  have hT := U.isOpenEmbedding_apply_arg
  have hr : IsEmbedding fun p : Circle × ℝ => (p.1, (p.2 : ℂ)) :=
    IsEmbedding.id.prodMap Complex.isometry_ofReal.isEmbedding
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 (hT.isEmbedding.comp hr), ?_⟩
  convert hT.isOpen_range.preimage (continuous_subtype_val (p := fun x => x ∈ H₁ ∩ H₂)) using 1
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, (p.2 : ℂ)), rfl⟩
  · rintro ⟨p, hp⟩
    have hp' : U 0 (Complex.arg (p.1 : ℂ), p.2) = y := hp
    have h₁ := (hU _ _).1.1 (hp' ▸ y.2.1)
    have h₂ := (hU _ _).2.1 (hp' ▸ y.2.2)
    refine ⟨(p.1, p.2.re), Subtype.ext ?_⟩
    rw [← hp']
    exact congrArg (fun w => U 0 (Complex.arg (p.1 : ℂ), w))
      (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (le_antisymm h₂ h₁)))

/-- In a connected space every point off the core of a collar is joined off the core to one of its
two sides. -/
theorem joinedIn_compl_core {X B : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] [TopologicalSpace B] [CompactSpace B] [PathConnectedSpace B]
    {Φ : B × ℝ → X} (hΦ : IsOpenEmbedding Φ) (b : B) {x : X} (hx : x ∉ Φ '' {z | z.2 = 0}) :
    JoinedIn (Φ '' {z | z.2 = 0})ᶜ (Φ (b, 1)) x ∨ JoinedIn (Φ '' {z | z.2 = 0})ᶜ (Φ (b, -1)) x := by
  set U := (Φ '' {z | z.2 = 0})ᶜ with hU
  have hUo : IsOpen U := by
    have h : {z : B × ℝ | z.2 = 0} = univ ×ˢ {0} := by ext; simp
    rw [hU, h]
    exact ((isCompact_univ.prod isCompact_singleton).image hΦ.continuous).isClosed.isOpen_compl
  have hside : ∀ c s, s ≠ 0 →
      JoinedIn U (Φ (b, 1)) (Φ (c, s)) ∨ JoinedIn U (Φ (b, -1)) (Φ (c, s)) := fun c s hs => by
    have key : ∀ r : ℝ, 0 < r * s → JoinedIn U (Φ (b, r)) (Φ (c, s)) := fun r hr => by
      have hconv : Convex ℝ {u : ℝ | 0 < u * s} :=
        convex_halfSpace_gt ⟨fun x y => add_mul x y s, fun a x => mul_assoc a x s⟩ 0
      obtain ⟨γ, hγ⟩ := (hconv.isPathConnected ⟨r, hr⟩).joinedIn r hr s (mul_self_pos.2 hs)
      refine ⟨((PathConnectedSpace.somePath b c).prod γ).map hΦ.continuous, fun t ⟨z, hz, h⟩ => ?_⟩
      have h0 : γ t = 0 := (congrArg Prod.snd (hΦ.injective h)).symm.trans hz
      have := hγ t
      rw [h0, mem_ofPred_eq, zero_mul] at this
      exact lt_irrefl _ this
    rcases hs.lt_or_gt with h | h
    · exact Or.inr (key _ (by linarith))
    · exact Or.inl (key _ (by linarith))
  by_contra hcon
  rw [not_or] at hcon
  have hP : IsOpen (pathComponentIn U x) := hUo.pathComponentIn x
  have hclosed : IsClosed (pathComponentIn U x) := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    by_cases hyU : y ∈ U
    · exact Filter.mem_of_superset
        ((hUo.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyU))
        fun z hz hz' => hy (JoinedIn.trans hz' (JoinedIn.symm hz))
    · obtain ⟨w, hw, rfl⟩ := not_not.1 hyU
      refine Filter.mem_of_superset (hΦ.isOpen_range.mem_nhds (mem_range_self w)) ?_
      rintro _ ⟨⟨c, s⟩, rfl⟩ hz
      have hz' : JoinedIn U x (Φ (c, s)) := hz
      have hs : s ≠ 0 := fun h => hz'.target_mem ⟨_, h, rfl⟩
      exact (hside c s hs).elim (fun h => hcon.1 (h.trans hz'.symm))
        fun h => hcon.2 (h.trans hz'.symm)
  have h := IsClopen.eq_univ ⟨hclosed, hP⟩ ⟨x, mem_pathComponentIn_self hx⟩
  have h0 : JoinedIn U x (Φ (b, 0)) := h.symm.subset (mem_univ _)
  exact h0.target_mem ⟨_, rfl, rfl⟩

end FurtherTheorems.BergeKnots
