/-
The tori about a curve on a surface, given by two tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMap
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink

/-!
# Tori about a curve on a surface

Homotopic maps have the same image in twisted homology.  So the torus which a small circle about a
surface sweeps out along a curve has an image that does not depend on the tube in which the circle
is taken.

## Main results

* `Canon.EdgeTwist.pushHomology_trackMap`: homotopic maps on homology.
* `Canon.EdgeTwist.range_pushHomology_le`: homotopic maps have the same image.
* `Canon.EdgeTwist.range_pushHomology_torus_le`: the tori about a curve.
-/

open Set Function Topology
open HandleCalculus.Wall (squash squash_zero norm_squash_lt squashFactor_pos)

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}
  (θ : EdgeTwist Y R)

/-- The units of the tracks of a homotopy compare the systems at its ends. -/
@[simps]
def trackMap (K : C(unitInterval × X, Y)) :
    SystemMap (θ.comap (K.curry 0)) (θ.comap (K.curry 1)) (RingHom.id R) where
  map := ContinuousMap.id X
  unit x := θ.val (trackSimplex K x)
  unit_mul e := (θ.val_mul_track K e :)

/-- The end of a homotopy on chains. -/
theorem pushTwisted_chainMap_trackMap (K : C(unitInterval × X, Y)) (c : TwistedChains X R k) :
    pushTwisted R (K.curry 1) k ((θ.trackMap K).chainMap k c) = θ.pushEnd K k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [SystemMap.chainMap_single, pushTwisted_single, pushEnd, Finsupp.linearCombination_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
    rfl

/-- The ends of a homotopy agree on homology, up to the units of the tracks. -/
theorem pushHomology_trackMap (K : C(unitInterval × X, Y))
    (x : (θ.comap (K.curry 0)).Homology univ k) :
    θ.pushHomology (K.curry 1) k ((θ.trackMap K).homology k x) =
      θ.pushHomology (K.curry 0) k x := by
  obtain ⟨z, rfl⟩ := relClass_surjective x
  refine sub_eq_zero.1 ((map_sub (relClass θ.boundary _ _ k) _ _).symm.trans
    (relClass_eq_zero.2 ⟨θ.prism K k z.1, twistedWithin_univ (R := R).ge trivial, ?_⟩))
  refine (Submodule.mem_bot R).2 (sub_eq_zero.2 ?_)
  change pushTwisted R (K.curry 1) k ((θ.trackMap K).chainMap k z.1) -
    pushTwisted R (K.curry 0) k z.1 = _
  rw [pushTwisted_chainMap_trackMap]
  obtain _ | k := k
  · exact (θ.boundary_prism_zero K _).symm
  · exact (θ.boundary_prism_of_boundary_eq_zero K ((Submodule.mem_bot R).1 z.2.2)).symm

/-- **Homotopic maps** have the same image in homology. -/
theorem range_pushHomology_le {f g : C(X, Y)} (h : f.Homotopic g) :
    LinearMap.range (θ.pushHomology f k) ≤ LinearMap.range (θ.pushHomology g k) := by
  obtain ⟨K, rfl, rfl⟩ : ∃ K : C(unitInterval × X, Y), K.curry 0 = f ∧ K.curry 1 = g := by
    obtain ⟨F⟩ := h
    exact ⟨F.toContinuousMap, ContinuousMap.ext F.apply_zero, ContinuousMap.ext F.apply_one⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, θ.pushHomology_trackMap K x⟩

/-- The image of a composition. -/
theorem range_pushHomology_comp_le {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y))
    (θ : EdgeTwist Z R) :
    LinearMap.range (θ.pushHomology (g.comp f) k) ≤ LinearMap.range (θ.pushHomology g k) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (θ.pushHomology_comp g f x).symm⟩

/-- **Tori about a curve.**  Let `T` be a tube about a curve on a surface, with coordinates `v`
across the surface and `s` along it, and `t` another tube over the curve.  The torus of the small
circles in `t` has its image in homology in that of the torus of the small circles in `T`. -/
theorem range_pushHomology_torus_le {C E F : Type} [TopologicalSpace C] [CompactSpace C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {W : Set Y} (θ : EdgeTwist W R)
    {T : (E × F) × C → Y} (hT : IsOpenEmbedding T) (hTW : ∀ v s c, T ((v, s), c) ∈ W ↔ v ≠ 0)
    {s₀ : F} {t : C × E → Y} (ht : Continuous t) (ht0 : ∀ c, t (c, 0) = T ((0, s₀), c))
    {f g : C(C × {v : E // v ≠ 0}, W)} (hf : ∀ p, (f p : Y) = t (p.1, p.2))
    (hg : ∀ p, (g p : Y) = T ((p.2, s₀), p.1)) :
    LinearMap.range (θ.pushHomology f k) ≤ LinearMap.range (θ.pushHomology g k) := by
  obtain ⟨u, U, -, hU, hu, hU0, huU⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hT.isOpen_range.preimage ht) (s := univ) (t := {(0 : E)}) (by
      rintro ⟨c, v⟩ ⟨-, rfl⟩
      exact ⟨_, (ht0 c).symm⟩)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 (hU0 rfl)
  have hm : ∀ p : C × E, ∃ q, T q = t (p.1, squash δ p.2) := fun p =>
    huU ⟨hu trivial, hδU (mem_ball_zero_iff.2 (norm_squash_lt hδ _))⟩
  choose m hm using hm
  have hq : Continuous fun v : E => δ / √(1 + ‖v‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun v => (Real.sqrt_pos.2 (by positivity)).ne'
  have hmc : Continuous m := by
    refine hT.isEmbedding.continuous_iff.2 ?_
    rw [show T ∘ m = fun p : C × E => t (p.1, squash δ p.2) from funext hm]
    exact ht.comp (continuous_fst.prodMk ((hq.comp continuous_snd).smul continuous_snd))
  have hm0 : ∀ c, m (c, 0) = ((0, s₀), c) := fun c =>
    hT.injective ((hm _).trans ((congrArg (fun v => t (c, v)) (squash_zero δ)).trans (ht0 c)))
  have hmW : ∀ p : C × {v : E // v ≠ 0}, (m (p.1, p.2)).1.1 ≠ 0 := fun p => by
    rw [← hTW _ (m (p.1, p.2)).1.2 (m (p.1, p.2)).2]
    change T (m (p.1, p.2)) ∈ W
    rw [hm]
    have h := (f (p.1, ⟨squash δ p.2, smul_ne_zero (squashFactor_pos hδ _).ne' p.2.2⟩)).2
    rwa [hf] at h
  have hv : Continuous fun p : C × {v : E // v ≠ 0} => (p.2 : E) :=
    continuous_subtype_val.comp continuous_snd
  let S : C(C × {v : E // v ≠ 0}, C × {v : E // v ≠ 0}) :=
    ⟨fun p => (p.1, ⟨squash δ p.2, smul_ne_zero (squashFactor_pos hδ _).ne' p.2.2⟩),
      continuous_fst.prodMk (((hq.comp hv).smul hv).subtype_mk _)⟩
  let B : C(C × {v : E // v ≠ 0}, C × {v : E // v ≠ 0}) :=
    ⟨fun p => (p.1, ⟨_, hmW p⟩), continuous_fst.prodMk
      ((continuous_fst.comp (continuous_fst.comp (hmc.comp (continuous_fst.prodMk hv)))).subtype_mk
        _)⟩
  have h₁ : (ContinuousMap.id _).Homotopic S := by
    refine ⟨⟨⟨fun p => (p.2.1, ⟨((1 - p.1 : ℝ) + p.1 * (δ / √(1 + ‖(p.2.2 : E)‖ ^ 2))) • p.2.2,
      smul_ne_zero ?_ p.2.2.2⟩), ?_⟩, fun p => ?_, fun p => ?_⟩⟩
    · have h := squashFactor_pos hδ (p.2.2 : E)
      rcases p.1.2.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h0 h)).ne'
    · have hp : Continuous fun p : unitInterval × C × {v : E // v ≠ 0} => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hv' := hv.comp (continuous_snd (X := unitInterval))
      exact (continuous_fst.comp continuous_snd).prodMk ((((continuous_const.sub hp).add
        (hp.mul (hq.comp hv'))).smul hv').subtype_mk _)
    · exact Prod.ext rfl (Subtype.ext (by simp))
    · exact Prod.ext rfl (Subtype.ext (by simp [S, squash]))
  have h₂ : (f.comp S).Homotopic (g.comp B) := by
    refine ⟨⟨⟨fun p => ⟨T (((m (p.2.1, p.2.2)).1.1, (m (p.2.1, (1 - p.1 : ℝ) • p.2.2)).1.2),
      (m (p.2.1, (1 - p.1 : ℝ) • p.2.2)).2), (hTW _ _ _).2 (hmW p.2)⟩, ?_⟩, fun p => ?_,
      fun p => ?_⟩⟩
    · have hv' := hv.comp (continuous_snd (X := unitInterval))
      have hc : Continuous fun p : unitInterval × C × {v : E // v ≠ 0} => p.2.1 :=
        continuous_fst.comp continuous_snd
      have h₃ := hmc.comp (hc.prodMk hv')
      have h₄ := hmc.comp (hc.prodMk ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst) : Continuous fun
          p : unitInterval × C × {v : E // v ≠ 0} => (1 - p.1 : ℝ)).smul hv'))
      exact (hT.continuous.comp (((continuous_fst.comp (continuous_fst.comp h₃)).prodMk
        (continuous_snd.comp (continuous_fst.comp h₄))).prodMk
          (continuous_snd.comp h₄))).subtype_mk _
    · refine Subtype.ext ?_
      rw [ContinuousMap.comp_apply, hf]
      refine Eq.trans ?_ (hm (p.1, p.2))
      simp
    · refine Subtype.ext ?_
      rw [ContinuousMap.comp_apply, hg]
      simp [B, hm0]
  exact (θ.range_pushHomology_le (((ContinuousMap.Homotopic.refl f).comp h₁).trans h₂)).trans
    (range_pushHomology_comp_le g B θ)

end Canon.EdgeTwist
