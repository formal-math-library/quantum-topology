/-
The ring through the new tube of a surgery on two points.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Exchange
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Glue
import Canon.Lemmas.FurtherTheorems.StableTheory.Undo.Join

/-!
# The ring of a surgery on two points

If two points of a four-manifold lie in one ball, the surgery on them glues into the ball, read as
a four-sphere without a point, the product of a three-sphere and a circle: the circle runs through
the new tube and back through the ball.

## Main definitions

* `FurtherTheorems.StableTheory.IsPlaced`: the two balls about the points are in standard position.
* `FurtherTheorems.StableTheory.IsRing`: the product in the surgered manifold, without a point.

## Main results

* `FurtherTheorems.StableTheory.IsPlaced.exists_ring`: it exists.
-/

open Set Function Metric Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- Euclidean space. -/
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere. -/
private abbrev S (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The dimension of the space about the circle and the three-sphere. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {A B : ClosedFour}

/-- The tube `T` about two points is read near them in the parametrisation `j` of a ball by the
four-sphere without a point, where the two points are the poles. -/
structure IsPlaced (T : TubeModel 0 3 → A.carrier) (L : (E 1 × E 4) ≃L[ℝ] E 5) (v₀ : S 3)
    (j : S 4 → A.carrier) (ε : ℝ) : Prop where
  pos : 0 < ε
  injOn : InjOn j {joinRay L (0, -v₀)}ᶜ
  isLocalDiffeomorphAt : ∀ x ≠ joinRay L (0, -v₀), IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ j x
  apply_tube : ∀ (u : S 0) (x : E 4), ‖x‖ < ε → T (u, x) = j (joinRay L (u, x))

/-- The product of the three-sphere and the circle is placed in `B` by `m`, without a point: along
the tube `F` by its coordinates, and elsewhere by the exchange `h` of the ball `j`. -/
structure IsRing (F : TubeModel 3 0 → B.carrier) (h : A.carrier → B.carrier)
    (L : (E 1 × E 4) ≃L[ℝ] E 5) (v₀ : S 3) (j : S 4 → A.carrier) (ε : ℝ) (b : S 1)
    (m : S 3 × S 1 → B.carrier) : Prop where
  apply_ball : ∀ (v : S 3) (s : E 1), (v, s) ≠ (-v₀, 0) →
    m (v, Manifold.sphereBall' b s) = h (j (joinRay L (s, v)))
  apply_tube : ∀ (v : S 3) (t : E 1), ‖t‖ < ε → m (v, Manifold.sphereBall b t) = F (v, t)
  injOn : InjOn m {(-v₀, b)}ᶜ
  isLocalDiffeomorphAt : ∀ q ≠ (-v₀, b), IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ m q

variable {T : TubeModel 0 3 → A.carrier} {F : TubeModel 3 0 → B.carrier}
  {h : A.carrier → B.carrier} {L : (E 1 × E 4) ≃L[ℝ] E 5} {v₀ : S 3} {j : S 4 → A.carrier} {ε : ℝ}

/-- Other points than the missing one. -/
theorem joinRay_ne_missing {s : E 1} {v : S 3} (hs : (v, s) ≠ (-v₀, 0)) :
    joinRay L (s, v) ≠ joinRay L (0, -v₀) := fun h2 =>
  let h3 := (joinRay_eq_iff (w := -v₀)).1 h2
  hs (Prod.ext h3.2 h3.1)

namespace IsPlaced

/-- Off the poles and the missing point the ball misses the two points. -/
theorem notMem_core (hj : IsPlaced T L v₀ j ε) {s : E 1} {v : S 3} (hs : (v, s) ≠ (-v₀, 0)) :
    j (joinRay L (s, v)) ∉ core T := by
  rintro ⟨⟨u, x⟩, rfl : x = 0, h1⟩
  rw [hj.apply_tube u 0 (by simpa using hj.pos)] at h1
  have hu := ne_zero_of_mem_unit_sphere u
  exact joinRay_ne hu v (hj.injOn (joinRay_ne_missing hs) (joinRay_ne hu (-v₀)).symm h1.symm)

/-- The new tube is read in the ball through the inversion. -/
theorem apply_target (hj : IsPlaced T L v₀ j ε) (e : IsTubeExchange 0 3 A B T F h) (v : S 3)
    {t : E 1} (ht : t ≠ 0) (htε : ‖t‖ < ε) :
    F (v, t) = h (j (joinRay L ((‖t‖ ^ 2)⁻¹ • t, v))) := by
  have hn := norm_pos_iff.2 ht
  let u : S 0 := ⟨‖t‖⁻¹ • t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have hu : ‖t‖ • (u : E 1) = t := smul_inv_smul₀ hn.ne' t
  have h1 := e.map_tube u v ‖t‖ hn
  rw [hu, hj.apply_tube u _ (by rwa [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one])] at h1
  rw [← h1, ← joinRay_smul hn ((‖t‖ ^ 2)⁻¹ • t), smul_smul,
    show ‖t‖ * (‖t‖ ^ 2)⁻¹ = ‖t‖⁻¹ by field_simp]

/-- **The ring.**  The product of the three-sphere and the circle without a point is embedded in the
surgered manifold. -/
theorem exists_ring (hj : IsPlaced T L v₀ j ε) (e : IsTubeExchange 0 3 A B T F h) (b : S 1) :
    ∃ m, IsRing F h L v₀ j ε b m := by
  have : Nonempty B.carrier := ⟨F (v₀, 0)⟩
  let c : E 1 → S 1 := Manifold.sphereBall' b
  let c' : E 1 → S 1 := Manifold.sphereBall b
  have hci : Injective c := Manifold.injective_sphereBall' b
  have hci' : Injective c' := Manifold.injective_sphereBall b
  have hcc : ∀ {t : E 1}, t ≠ 0 → c' t = c ((‖t‖ ^ 2)⁻¹ • t) := fun ht => by
    rw [← Manifold.inversion_zero_one]
    exact Manifold.sphereBall_eq_sphereBall'_inversion b ht
  have hc0 : ∀ s, c s ≠ c' 0 := fun s h1 => by
    have h2 : c s ∈ range c := mem_range_self s
    rw [Manifold.range_sphereBall'] at h2
    exact h2 (h1.trans (Manifold.sphereBall_zero b))
  let D : Set (S 3 × E 1) := {(-v₀, 0)}ᶜ
  let D' : Set (S 3 × E 1) := {p | ‖p.2‖ < ε}
  let q : S 3 × E 1 → B.carrier := fun p => h (j (joinRay L (p.2, p.1)))
  have hq : InjOn q D := fun p hp p' hp' h1 => by
    have h2 := hj.injOn (joinRay_ne_missing hp) (joinRay_ne_missing hp')
      (e.injOn (hj.notMem_core hp) (hj.notMem_core hp') h1)
    obtain ⟨h3, h4⟩ := joinRay_eq_iff.1 h2
    exact Prod.ext h4 h3
  have hinv : ∀ {v : S 3} {t : E 1}, t ≠ 0 → (v, (‖t‖ ^ 2)⁻¹ • t) ∈ D := fun ht h1 =>
    smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 ht))) ht (congrArg Prod.snd h1)
  obtain ⟨m, hm, hm', hmi⟩ := exists_glue (D := D) (D' := D') (p := Prod.map id c) (q := q)
    (p' := Prod.map id c') (q' := F) (injective_id.prodMap hci).injOn hq
    (injective_id.prodMap hci').injOn e.injective_target.injOn (by
      rintro ⟨v, s⟩ hs ⟨v', t⟩ ht
      rcases eq_or_ne t 0 with rfl | ht0
      · refine ⟨fun h1 => absurd (congrArg Prod.snd h1) (hc0 s), fun h1 => ?_⟩
        exact absurd ⟨(v', 0), rfl, h1.symm⟩ (e.image_eq.subset ⟨_, hj.notMem_core hs, rfl⟩)
      · rw [hj.apply_target e v' ht0 ht]
        show (v, c s) = (v', c' t) ↔ q (v, s) = q (v', (‖t‖ ^ 2)⁻¹ • t)
        rw [hcc ht0, hq.eq_iff hs (hinv ht0), Prod.ext_iff, Prod.ext_iff]
        exact and_congr_right fun _ => hci.eq_iff)
  have hcover : ∀ x ≠ (-v₀, b),
      (∃ p ∈ D, Prod.map id c p = x) ∨ ∃ v, x = Prod.map id c' (v, 0) := by
    rintro ⟨v, θ⟩ hx
    by_cases hθ : θ = -b
    · exact Or.inr ⟨v, Prod.ext rfl (hθ.trans (Manifold.sphereBall_zero b).symm)⟩
    · have h1 : θ ∈ range c := by rwa [Manifold.range_sphereBall']
      obtain ⟨s, rfl⟩ := h1
      refine Or.inl ⟨(v, s), fun h1 => hx ?_, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      exact Prod.ext rfl (Manifold.sphereBall'_zero b)
  refine ⟨m, fun v s hs => hm _ hs, fun v t ht => hm' (v, t) ht, hmi.mono fun x hx => ?_,
    fun x hx => ?_⟩
  · rcases hcover x hx with ⟨p, hp, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨(v, 0), by simpa [D'] using hj.pos, rfl⟩
  · rcases hcover x hx with ⟨p, hp, rfl⟩ | ⟨v, rfl⟩
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := q)
        (((Diffeomorph.refl (𝓡 3) (S 3) ∞).isLocalDiffeomorph p.1).prodMap
          (Manifold.isLocalDiffeomorph_sphereBall' b p.2)) ?_
        (eventually_of_mem (isOpen_compl_singleton.mem_nhds hp) hm)
      exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph p)
          (isLocalDiffeomorph_joinRay (L := L) _))
          (hj.isLocalDiffeomorphAt _ (joinRay_ne_missing hp)))
        (e.isLocalDiffeomorphAt _ (hj.notMem_core hp))
    · have hD' : IsOpen D' := isOpen_lt (by fun_prop) continuous_const
      have h1 : D' ∈ 𝓝 ((v, 0) : S 3 × E 1) := hD'.mem_nhds (by simpa [D'] using hj.pos)
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := F)
        (((Diffeomorph.refl (𝓡 3) (S 3) ∞).isLocalDiffeomorph v).prodMap
          (Manifold.isLocalDiffeomorph_sphereBall b 0)) (e.isLocalDiffeomorph_target _)
        (eventually_of_mem h1 hm')

end IsPlaced

end FurtherTheorems.StableTheory

end
