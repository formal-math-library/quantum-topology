/-
A compact surface whose collared boundary circles are collapsed to points.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Longitude

/-!
# Surfaces with collapsed boundary circles

The collar of a boundary circle is mapped onto a disc, so that the circle goes to the centre.  In
this way a compact surface is mapped to the closed surface that is glued from discs and the part of
the surface off the collars.

## Main results

* `GraphManifold.exists_radius`
* `GraphManifold.exists_coned`
-/

open Topology Metric Set Function
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The closed disc is the union of its radii. -/
theorem exists_radius (z : closedBall (0 : ℂ) 1) :
    ∃ (u : Circle) (t : I), ((t : ℝ) : ℂ) * u = z :=
  ⟨Circle.exp (z : ℂ).arg, ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩, by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- **Collapsing the boundary circles.**  The collars `κ` of a compact surface are mapped radially
onto discs of a closed surface, and the rest injectively. -/
theorem exists_coned {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] {r : ℕ}
    {κ : (Fin r × Circle) × I → B} (hκ : IsClosedEmbedding κ) (hκo : IsOpen (κ '' {a | a.2 < 1}))
    (hB : ∀ b, b ∉ range (fun a => κ (a, 0)) → ∃ Ψ : OpenPartialHomeomorph B ℂ, b ∈ Ψ.source) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : B → X) (φ : Fin r → closedBall (0 : ℂ) 1 → X),
      T2Space X ∧ CompactSpace X ∧ Nonempty (ChartedSpace ℂ X) ∧ Continuous π ∧ Surjective π ∧
        (∀ a b, π a = π b → a = b ∨ ∃ i u v, κ ((i, u), 0) = a ∧ κ ((i, v), 0) = b) ∧
        (∀ i, IsClosedEmbedding (φ i)) ∧
        ∀ i (u : Circle) (t : I) (z : closedBall (0 : ℂ) 1), ((t : ℝ) : ℂ) * u = z →
          π (κ ((i, u), t)) = φ i z := by
  have : CompactSpace ↥(κ '' {a | a.2 < 1})ᶜ :=
    isCompact_iff_compactSpace.1 hκo.isClosed_compl.isCompact
  have hnorm (u : Circle) (t : I) : ‖((t : ℝ) : ℂ) * u‖ = t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg t.2.1]
  -- the radial map of the collars to the discs, and the seam of discs and surface
  let c : (Fin r × Circle) × I → Fin r × closedBall (0 : ℂ) 1 := fun x =>
    (x.1.1, ⟨((x.2 : ℝ) : ℂ) * x.1.2, mem_closedBall_zero_iff.2 ((hnorm _ _).trans_le x.2.2.2)⟩)
  have hc (x y) (h : c x = c y) : x = y ∨ ∃ i u v, ((i, u), 0) = x ∧ ((i, v), 0) = y := by
    obtain ⟨⟨i, u⟩, s⟩ := x
    obtain ⟨⟨j, v⟩, t⟩ := y
    obtain rfl : i = j := congrArg Prod.fst h
    have h1 : ((s : ℝ) : ℂ) * u = ((t : ℝ) : ℂ) * v := congrArg (fun z => (z.2 : ℂ)) h
    obtain rfl : s = t := Subtype.ext (by rw [← hnorm u s, h1, hnorm])
    by_cases h0 : s = 0
    · exact .inr ⟨i, u, v, by rw [h0], by rw [h0]⟩
    · exact .inl (by rw [Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 fun h2 =>
        h0 (Subtype.ext h2)) h1)])
  let a : Fin r × Circle → ↥(κ '' {a | a.2 < 1})ᶜ := fun n => ⟨κ (n, 1), fun ⟨x, hx, he⟩ =>
    hx.ne (congrArg Prod.snd (hκ.injective he))⟩
  have ha : IsClosedEmbedding a := Continuous.isClosedEmbedding
    ((hκ.continuous.comp (by fun_prop)).subtype_mk _) fun n m h =>
      congrArg Prod.fst (hκ.injective (congrArg Subtype.val h))
  have hc1 (x n) (h : c x = c (n, 1)) : x = (n, 1) := (hc _ _ h).resolve_right
    fun ⟨_, _, _, _, h1⟩ => zero_ne_one (congrArg Prod.snd h1)
  have hb : IsClosedEmbedding fun n => c (n, 1) :=
    Continuous.isClosedEmbedding (by fun_prop) fun n m h => congrArg Prod.fst (hc1 _ _ h)
  have hg : IsGluedAlong (Subtype.val : ↥(κ '' {a | a.2 < 1})ᶜ → B) κ a (·, 1) := by
    refine ⟨hκo.isClosed_compl.isClosedEmbedding_subtypeVal, hκ, eq_univ_of_forall fun y => ?_,
      fun x z => ⟨fun h => ?_, ?_⟩⟩
    · rw [Subtype.range_val]
      exact (em' (y ∈ κ '' _)).imp_right fun ⟨x, _, hx⟩ => ⟨x, hx⟩
    · have hz : z = (z.1, 1) :=
        Prod.ext rfl (le_antisymm z.2.2.2 (not_lt.1 fun h1 => x.2 ⟨z, h1, h.symm⟩))
      exact ⟨z.1, Subtype.ext (h.trans (congrArg κ hz)), hz⟩
    · rintro ⟨y, rfl, rfl⟩
      rfl
  obtain ⟨π, hπa, hπκ⟩ := hg.exists_map ⟨GluedSpace.inl a _, GluedSpace.continuous_inl⟩
    ⟨fun x => GluedSpace.inr a _ (c x), GluedSpace.continuous_inr.comp (by fun_prop)⟩
    GluedSpace.inl_seam
  have : T2Space (GluedSpace a fun n => c (n, 1)) := GluedSpace.t2Space ha hb
  have hπc (i) (u : Circle) (t : I) (z : closedBall (0 : ℂ) 1) (h : ((t : ℝ) : ℂ) * u = z) :
      π (κ ((i, u), t)) = GluedSpace.inr a _ (i, z) :=
    (hπκ _).trans (congrArg (GluedSpace.inr a _) (Prod.ext rfl (Subtype.ext h)))
  have hs : Surjective π := fun x => by
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨⟨i, z⟩, rfl⟩
    · exact ⟨_, hπa p⟩
    · obtain ⟨u, t, h⟩ := exists_radius z
      exact ⟨_, hπc i u t z h⟩
  have hκa (p : ↥(κ '' {a | a.2 < 1})ᶜ) (x) (h : π p = π (κ x)) : (p : B) = κ x := by
    rw [hπa, hπκ] at h
    obtain ⟨n, rfl, hn⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
    rw [hc1 _ _ hn]
  have hi (y y') (h : π y = π y') :
      y = y' ∨ ∃ i u v, κ ((i, u), 0) = y ∧ κ ((i, v), 0) = y' := by
    rcases (hg.cover ▸ mem_univ y : y ∈ _) with ⟨p, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases (hg.cover ▸ mem_univ y' : y' ∈ _) with ⟨p', rfl⟩ | ⟨x', rfl⟩
    · rw [hπa, hπa] at h
      exact .inl (congrArg _ (GluedSpace.inl_injective ha.injective hb.injective h))
    · exact .inl (hκa _ _ h)
    · exact .inl (hκa _ _ h.symm).symm
    · rw [hπκ, hπκ] at h
      exact (hc _ _ (GluedSpace.inr_injective ha.injective hb.injective h)).imp (congrArg κ)
        fun ⟨i, u, v, h1, h2⟩ => ⟨i, u, v, by rw [h1], by rw [h2]⟩
  -- the charts: the open discs, and those of the surface off its boundary
  have hE : IsOpen (range fun a => κ (a, 0))ᶜ :=
    (isCompact_range (hκ.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  have hπE : IsOpenEmbedding fun y : ↥(range fun a => κ (a, 0))ᶜ => π y := by
    have h1 (v : ↥(range fun a => κ (a, 0))ᶜ) (y) (h : π v = π y) : (v : B) = y :=
      (hi _ _ h).resolve_right fun ⟨i, u, _, h2, _⟩ => v.2 ⟨_, h2⟩
    refine .of_continuous_injective_isOpenMap (π.continuous.comp continuous_subtype_val)
      (fun v v' h => Subtype.ext (h1 v _ h)) fun V hV => ?_
    convert (π.continuous.isClosedMap _ (hE.isOpenMap_subtype_val V hV).isClosed_compl).isOpen_compl
      using 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩ ⟨y, hy, h⟩
      exact hy ⟨v, hv, h1 v y h.symm⟩
    · intro hx
      obtain ⟨y, rfl⟩ := hs x
      by_contra h
      exact hx ⟨y, fun ⟨v, hv, hvy⟩ => h ⟨v, hv, congrArg π hvy⟩, rfl⟩
  have hD (i) : IsOpenEmbedding fun z : ball (0 : ℂ) 1 =>
      GluedSpace.inr a (fun n => c (n, 1)) (i, ⟨z, ball_subset_closedBall z.2⟩) := by
    have h1 (z : ball (0 : ℂ) 1) : (i, (⟨z, ball_subset_closedBall z.2⟩ : closedBall (0 : ℂ) 1)) ∈
        (range fun n => c (n, 1))ᶜ := fun ⟨n, hn⟩ => (mem_ball_zero_iff.1 z.2).ne
      ((congrArg (fun w => ‖(w.2 : ℂ)‖) hn).symm.trans (hnorm _ _))
    refine (GluedSpace.isOpenEmbedding_inr_compl ha hb).comp (f := fun z => ⟨_, h1 z⟩)
      (.of_comp _ hb.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
        (.of_continuous_injective_isOpenMap (by fun_prop) (fun z w h => ?_) fun V hV => ?_))
    · exact Subtype.ext (congrArg (fun w => (w.2 : ℂ)) h)
    · convert (isOpen_discrete {i}).prod ((IsOpenEmbedding.inclusion ball_subset_closedBall
        (isOpen_ball.preimage continuous_subtype_val)).isOpenMap V hV) using 1
      rw [singleton_prod, image_image]
      rfl
  have hX (x : GluedSpace a fun n => c (n, 1)) :
      ∃ Φ : OpenPartialHomeomorph (GluedSpace a fun n => c (n, 1)) ℂ, x ∈ Φ.source := by
    obtain ⟨y, rfl⟩ := hs x
    by_cases hy : y ∈ range fun a => κ (a, 0)
    · obtain ⟨⟨i, u⟩, rfl⟩ := hy
      have : Nonempty (ball (0 : ℂ) 1) := ⟨0, mem_ball_self one_pos⟩
      exact ⟨(isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).lift_openEmbedding
        (hD i), ⟨0, mem_ball_self one_pos⟩, trivial, (hπc i u 0 _ (by simp)).symm⟩
    · obtain ⟨Ψ, hΨ⟩ := hB y hy
      have : Nonempty ↥(range fun a => κ (a, 0))ᶜ := ⟨y, hy⟩
      exact ⟨((hE.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ).lift_openEmbedding
        hπE, ⟨y, hy⟩, ⟨trivial, hΨ⟩, rfl⟩
  choose Φ hΦ using hX
  exact ⟨_, _, π, fun i z => GluedSpace.inr a _ (i, z), this, inferInstance,
    ⟨{ atlas := range Φ
       chartAt := Φ
       mem_chart_source := hΦ
       chart_mem_atlas := mem_range_self }⟩, π.continuous, hs, hi, fun i =>
    (GluedSpace.isClosedEmbedding_inr ha hb).comp
      (Continuous.isClosedEmbedding (by fun_prop) fun z w h => congrArg Prod.snd h), hπc⟩

end FurtherProofs.GraphManifold
