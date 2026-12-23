/-
The circles of latitude in the quotient of the sum of a cylinder and the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCoord
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumContinuation
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ConjugateStep
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.LatitudeSum

/-!
# The circles of latitude in a quotient

Consider the quotient of the sum of a cylinder and the projective plane by an involution, as a
cobordism of orbifolds.  If the tubes of the sum have the right radii, then the sum has metrics and
terms for all circles of latitude, and these come from metrics and terms over the cobordism.

## Main results

* `FurtherProofs.Orbifold.IsConjugateSum.move_mem_leaf`: the involution keeps the sets which the
  terms see.
* `FurtherProofs.Orbifold.ConjugateStep.exists_latitudeSum`: the metrics and terms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Kirby
open FurtherProofs.InstantonKnot (CircleSum LatitudeSum latitudeMap reflectSlice tubeBox
  tubeBox_mono)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {s : Finset (Move I X)} {m : Move I X}

/-- The involution keeps the sets which the terms see. -/
theorem IsConjugateSum.move_mem_leaf {T : MetricFrame I X 4} {F : QuaternionBundle T}
    {N : InstantonKnot.SliceDatum (𝓡 3)}
    {S : CircleSum N.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
    (h : IsConjugateSum F N m S) (hs : OrbifoldSpace.IsInvolution s m) {a r : ℝ} (ha : S.size 2 < a)
    (hr : S.radius 0 < r / 2) (hr' : r < 1 / 8) {y z : Cover I X} (hz : z ∈ S.leaf a r y) :
    move m z ∈ S.leaf a r (move m y) := by
  rcases hz with ⟨t, b, c, rfl, rfl, hbc⟩ | ⟨v, w, rfl, rfl, hvw, hv, hv'⟩
  · obtain ⟨τ, hτ, hτS⟩ := h.exists_move_outer
    have h1 {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 2)) : q ∈ S.outer.source := by
      rw [S.source_outer]
      exact fun h' => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h')
    have h2 (b : N.Slice) : (S.size 2 + 1, b) ∈ S.outer.source :=
      h1 fun h => ((lt_add_one _).trans_le (le_abs_self _)).not_ge h.1
    have h3 (b : N.Slice) : τ (τ b) = b := by
      have h4 := hτ _ (h2 (τ b))
      rw [← hτ _ (h2 b), hs.move_move] at h4
      exact (congrArg Prod.snd (S.outer.injOn (h2 b) (h2 _) h4)).symm
    have h4 {b : N.Slice} (hb : b ∉ S.closedTube) : τ b ∉ S.closedTube := by
      rintro ⟨p, hp, hpb⟩
      obtain ⟨p', hp', hpp⟩ := hτS p
      rw [hpb, h3] at hp'
      exact hb ⟨p', hpp.trans_le hp, hp'.symm⟩
    exact .inl ⟨t, τ b, τ c, (hτ _ (h1 (CircleSum.notMem_tubeBox ha fun h => (hbc h).1))).symm,
      (hτ _ (h1 (CircleSum.notMem_tubeBox ha fun h => (hbc h).2))).symm,
        fun ht => (hbc ht).imp h4 h4⟩
  · have h1 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h1 : r / 2 ≤ ‖v.2‖) (h2 : ‖v.2‖ ≤ r) :
        S.inner (latitudeMap (1 / 2) (-v.1, reflectSlice v.2)) =
          move m (S.inner (latitudeMap (1 / 2) v)) := by
      rw [h.move_inner, InstantonKnot.conjugate_latitudeMap, InstantonKnot.reflectSlice_apply]
      rw [S.source_inner]
      rintro ⟨u, hu, huv⟩
      have h3 := ((InstantonKnot.latitudeMap_eq_iff (by norm_num) (hu.trans_lt (by linarith))
        (by linarith)).1 huv).1
      exact (hu.trans_lt (hr.trans_le h1)).ne (congrArg norm h3)
    exact .inr ⟨_, _, h1 hv hv', h1 (hvw ▸ hv) (hvw ▸ hv'), congrArg reflectSlice hvw, by simpa,
      by simpa⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **The circles of latitude** in quotients of sums with certain radii.  The tubes are thin, and
the terms over the quotient vanish where the cylinder meets the plane. -/
theorem ConjugateStep.exists_latitudeSum [MeasurableSpace ProjectivePlane]
    [BorelSpace ProjectivePlane] (hX : IsSharp I X) (hs : OrbifoldSpace.IsInvolution s m) :
    ∃ ρ : Fin 3 → ℝ, 0 < ρ 0 ∧ ρ 0 < ρ 1 ∧ 2 * ρ 1 ≤ ρ 2 ∧ ρ 2 < 1 / 16 ∧
      ∀ {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)] (P : ConjugateStep N m),
        P.sum.radius = ρ → N.term = 0 →
        ∃ (r : ℝ) (hr : P.sum.radius 0 < r) (hr' : r < P.sum.radius 1)
          (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) (L : LatitudeSum P.coverEnds),
          L.sum = P.sum.shrink le_rfl (P.sum.strictMono_size (by decide)) hr.le hr' hu ∧
          L.IsThin ∧ (∀ a > L.sum.size 2, ∀ y, ∀ z ∈ L.sum.leaf a L.width y,
            move m z ∈ L.sum.leaf a L.width (move m y)) ∧
          ∀ c > 0, ∃ (R : Family P.bundle ℝ) (C : Set X), IsClosed C ∧
            C ⊆ proj '' (P.sum.inner '' (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ P.sum.radius 2})ᶜ) ∧
            R.IsWithin C ∧ R.fixedTerm = 0 ∧ R.IsCylindrical P.ends ∧
              (∀ l x, ((R.metric l).toFun x).PosDef) ∧
                (R.problem fun _ _ => ()).IsBelow ((L.family c).problem fun _ _ => ()) s := by
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := exists_isThin_below hX hs
  refine ⟨ρ, h0, h1, h2, h3, fun {N _} P hP hN => ?_⟩
  obtain ⟨r, hr, hr', hu, L, hL, hthin, -, h5⟩ := h4 hP P.isConjugateSum rfl P.coverEnds_inl
    P.coverEnds_inr P.size_lt_one
  refine ⟨r, hr, hr', hu, L, hL, hthin, fun a ha y z hz => ?_, fun c hc => ?_⟩
  · have h6 := L.radius_lt
    have h7 := L.width_lt
    rw [hL] at ha hz h6 ⊢
    replace h6 : P.sum.radius 2 < L.width / 4 := h6
    have h8 : P.sum.radius 0 < P.sum.radius 2 := P.sum.strictMono_radius (by decide)
    exact P.isConjugateSum.move_mem_leaf hs ha (by linarith [P.sum.radius_pos]) (by linarith) hz
  obtain ⟨R, hR0, -, hRm, hRl, ⟨C, hC, hCS, hRC⟩, -, hRb⟩ := h5 c hc
  obtain ⟨W, hW, hW'⟩ := P.exists_isBelow
  have h6 (l x) : ((R.metric l).toFun x).PosDef := by
    have h7 := (L.isOver c).posDef l (lift x)
    rw [← hRm] at h7
    exact proj_lift (I := I) x ▸ h7
  refine ⟨R, C, hC.isClosed, hCS, hRC, hR0, ⟨fun l x => (h6 l x).isStraight, ⟨0, fun k => ?_⟩, ?_⟩,
    h6, hRb⟩
  · have h7 : (P.ends.toEnd k).term = 0 := by rcases k with k | k <;> exact hN
    intro A hA t y ht
    rw [hR0, h7]
    exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  · obtain ⟨a, -, ha⟩ := (L.isOver c).exists_isLocalOver
    refine ⟨a, hR0 ▸ Perturbation.isLocalOver_zero, hRl _ fun j => ?_⟩
    convert ha j using 1
    funext y
    exact congrArg (max a) ((hW.time_proj y).trans (congrFun hW'.time_eq y).symm)

end FurtherProofs.Orbifold
