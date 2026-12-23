/-
The surgery on the ring of a surgery on two points.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.Ring

/-!
# The surgery on the ring

The ring of a surgery on two points is exchanged for a two-sphere in the ball of the two points:
both the product of a three-sphere and a circle and the four-sphere are glued from two pieces, one
of which they have in common.

## Main results

* `FurtherTheorems.StableTheory.IsRing.exists_exchange`: the exchange.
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

/-- The dimension of Euclidean space. -/
private instance (k : ℕ) : Fact (Module.finrank ℝ (E (k + 1)) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {A B : ClosedFour} {T : TubeModel 0 3 → A.carrier} {F : TubeModel 3 0 → B.carrier}
  {h : A.carrier → B.carrier} {L : (E 1 × E 4) ≃L[ℝ] E 5} {v₀ : S 3} {j : S 4 → A.carrier} {ε : ℝ}
  {b : S 1} {m : S 3 × S 1 → B.carrier}

/-- **The ring is exchanged for a two-sphere** in the ball. -/
theorem IsRing.exists_exchange (hm : IsRing F h L v₀ j ε b m) (hj : IsPlaced T L v₀ j ε)
    (e : IsTubeExchange 0 3 A B T F h) {L₁ : (E 3 × E 2) ≃L[ℝ] E 5}
    {Λ : S 4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ S 4}
    (hΛ : ∀ᶠ p : E 1 × E 3 in 𝓝 0, Λ (joinRay L (p.1, Manifold.sphereBall v₀ p.2)) =
      joinRay L₁ (p.2, Manifold.sphereBall' b p.1)) :
    ∃ (T' : TubeModel 1 2 → B.carrier) (F' : TubeModel 2 1 → A.carrier) (h' : B.carrier → A.carrier)
      (N : Set (S 4)), IsTubeExchange 1 2 B A T' F' h' ∧
      (∀ x, T' x = m (Manifold.sphereBall' v₀ x.2, x.1)) ∧ IsOpen N ∧ joinRay L (0, -v₀) ∈ N ∧
      ∀ a ∉ j '' Nᶜ, h a ∉ core T' ∧ h' (h a) = a := by
  have : Nonempty A.carrier := ⟨T (⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let c : E 1 → S 1 := Manifold.sphereBall' b
  let κ : E 3 → S 3 := Manifold.sphereBall' v₀
  let κ' : E 3 → S 3 := Manifold.sphereBall v₀
  have hci : Injective c := Manifold.injective_sphereBall' b
  have hκi : Injective κ := Manifold.injective_sphereBall' v₀
  have hκi' : Injective κ' := Manifold.injective_sphereBall v₀
  have hc0 : c 0 = b := Manifold.sphereBall'_zero b
  have hκ0 : κ' 0 = -v₀ := Manifold.sphereBall_zero v₀
  have hκne : ∀ x, κ x ≠ -v₀ := fun x h1 => by
    have h2 : κ x ∈ range κ := mem_range_self x
    rw [Manifold.range_sphereBall'] at h2
    exact h2 h1
  have hκne' : ∀ x, κ' x ≠ v₀ := fun x h1 => by
    have h2 : κ' x ∈ range κ' := mem_range_self x
    rw [Manifold.range_sphereBall] at h2
    exact h2 h1
  -- the piece of the sphere about the missing point
  let e₀ : E 1 × E 3 → S 4 := fun p => joinRay L (p.1, κ' p.2)
  have he₀ : IsLocalDiffeomorph ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞ e₀ := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡 1) (E 1) ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorph_sphereBall v₀ p.2)) (isLocalDiffeomorph_joinRay (L := L) _)
  have he₀i : Injective e₀ := fun p p' h1 =>
    let h2 := joinRay_eq_iff.1 h1
    Prod.ext h2.1 (hκi' h2.2)
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 hΛ
  have hN : IsOpen (e₀ '' U) := he₀.isLocalHomeomorph.isOpenMap _ hUo
  have hq₀ : e₀ 0 = joinRay L (0, -v₀) := by
    show joinRay L (0, κ' 0) = _
    rw [hκ0]
    rfl
  have hqN : joinRay L (0, -v₀) ∈ e₀ '' U := ⟨0, h0U, hq₀⟩
  have hΛ0 : Λ (joinRay L (0, -v₀)) = joinRay L₁ (0, b) := by
    rw [← hq₀, ← hc0]
    exact hU 0 h0U
  -- the other reading of the ball
  let j' : S 4 → A.carrier := j ∘ Λ.symm
  have hne : ∀ {x : S 4}, x ≠ joinRay L₁ (0, b) → Λ.symm x ≠ joinRay L (0, -v₀) := fun hx h1 =>
    hx (by rw [← hΛ0, ← h1, Λ.apply_symm_apply])
  have hj' : ∀ {x y : S 4}, x ≠ joinRay L₁ (0, b) → y ≠ joinRay L₁ (0, b) → j' x = j' y → x = y :=
    fun hx hy h1 => Λ.symm.injective (hj.injOn (hne hx) (hne hy) h1)
  have hjd' : ∀ {x : S 4}, x ≠ joinRay L₁ (0, b) → IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ j' x :=
    fun hx => IsLocalDiffeomorphAt.comp _ _ (Λ.symm.isLocalDiffeomorph _)
      (hj.isLocalDiffeomorphAt _ (hne hx))
  -- the tubes
  let T' : TubeModel 1 2 → B.carrier := fun x => m (κ x.2, x.1)
  let F' : TubeModel 2 1 → A.carrier := fun x => j' (joinRay L₁ (x.1, x.2))
  have hb : (b : E 2) ≠ 0 := ne_zero_of_mem_unit_sphere b
  let L₂ : (E 2 × E 3) ≃L[ℝ] E 5 := (ContinuousLinearEquiv.prodComm ℝ (E 2) (E 3)).trans L₁
  have hF1 : ∀ x : TubeModel 2 1, joinRay L₁ (x.1, x.2) ≠ joinRay L₁ (0, b) := fun x =>
    joinRay_ne (L := L₂) hb x.1
  -- the pieces of the exchange
  let D : Set (E 3 × S 1) := {(0, b)}ᶜ
  have hD : ∀ {p : E 3 × S 1}, p ∈ D → joinRay L₁ (p.1, p.2) ≠ joinRay L₁ (0, b) := fun hp h1 =>
    hp (Prod.ext (joinRay_eq_iff.1 h1).1 (joinRay_eq_iff.1 h1).2)
  let q : E 3 × S 1 → B.carrier := fun p => m (κ' p.1, p.2)
  let q' : E 3 × S 1 → A.carrier := fun p => j' (joinRay L₁ (p.1, p.2))
  have hqm : ∀ {p : E 3 × S 1}, p ∈ D → (κ' p.1, p.2) ≠ (-v₀, b) := fun hp h1 =>
    let h2 := Prod.ext_iff.1 h1
    hp (Prod.ext (hκi' (h2.1.trans hκ0.symm)) h2.2)
  have hqi : InjOn q D := fun p hp p' hp' h1 =>
    let h2 := Prod.ext_iff.1 (hm.injOn (hqm hp) (hqm hp') h1)
    Prod.ext (hκi' h2.1) h2.2
  have hqi' : InjOn q' D := fun p hp p' hp' h1 =>
    let h2 := joinRay_eq_iff.1 (hj' (hD hp) (hD hp') h1)
    Prod.ext h2.1 h2.2
  let C : Set A.carrier := j '' (e₀ '' U)ᶜ
  have hTC : ∀ {a}, a ∈ core T → a ∈ C := by
    rintro _ ⟨⟨u, x⟩, rfl : x = 0, rfl⟩
    refine ⟨joinRay L (u, 0), ?_, (hj.apply_tube u 0 (by simpa using hj.pos)).symm⟩
    rintro ⟨p, -, hp⟩
    exact joinRay_ne (ne_zero_of_mem_unit_sphere u) (κ' p.2) hp
  have hq : ∀ {s : E 1} {y : E 3}, (y, c s) ∈ D → q (y, c s) = h (j (e₀ (s, y))) ∧
      j (e₀ (s, y)) ∉ core T := fun {s y} hp => by
    have h1 : (κ' y, s) ≠ (-v₀, 0) := fun h1 => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      refine hp (Prod.ext (hκi' (h2.trans hκ0.symm)) ?_)
      rw [show s = 0 from h3]
      exact hc0
    exact ⟨hm.apply_ball _ _ h1, hj.notMem_core h1⟩
  have hend : ∀ {θ : S 1}, θ ∉ range c → ∀ v, m (v, θ) = F (v, 0) := fun {θ} hθ v => by
    rw [Manifold.range_sphereBall', mem_compl_iff, not_not, mem_singleton_iff,
      ← Manifold.sphereBall_zero (n := 1) b] at hθ
    rw [hθ]
    exact hm.apply_tube v 0 (by simpa using hj.pos)
  have hcoreF : ∀ {a}, a ∉ core T → ∀ v, h a ≠ F (v, 0) := fun ha v h1 =>
    e.image_eq.subset ⟨_, ha, rfl⟩ ⟨(v, 0), rfl, h1.symm⟩
  obtain ⟨h', hh, hh', hhi⟩ := exists_glue (D := Cᶜ) (D' := D) (p := h) (q := id) (p' := q)
    (q' := q') (fun a ha a' ha' => e.injOn (fun h1 => ha (hTC h1)) fun h1 => ha' (hTC h1))
    injective_id.injOn hqi hqi' (by
      rintro a ha ⟨y, θ⟩ hp
      have haT : a ∉ core T := fun h1 => ha (hTC h1)
      constructor
      · intro h1
        by_cases hθ : θ ∈ range c
        · obtain ⟨s, rfl⟩ := hθ
          obtain ⟨h2, h3⟩ := hq hp
          have h4 : a = j (e₀ (s, y)) := e.injOn haT h3 (h1.trans h2)
          have h5 : (s, y) ∈ U := by
            by_contra h5
            refine ha ⟨_, fun ⟨p, hp, hpe⟩ => h5 ?_, h4.symm⟩
            rwa [← he₀i hpe]
          show a = j (Λ.symm (joinRay L₁ (y, c s)))
          rw [← hU _ h5, Λ.symm_apply_apply]
          exact h4
        · exact absurd (h1.trans (hend hθ _)) (hcoreF haT _)
      · intro h1
        have h2 : Λ.symm (joinRay L₁ (y, θ)) ∈ e₀ '' U := by
          by_contra h2
          exact ha ⟨_, h2, h1.symm⟩
        obtain ⟨⟨s, y'⟩, h3, h4⟩ := h2
        have h5 : joinRay L₁ (y', c s) = joinRay L₁ (y, θ) := by
          rw [← hU _ h3]
          exact (congrArg Λ h4).trans (Λ.apply_symm_apply _)
        obtain ⟨rfl, rfl⟩ := joinRay_eq_iff.1 h5
        rw [(hq hp).1, h4]
        exact congrArg h h1)
  have hcore : ∀ {z}, z ∈ core T' → ∃ θ, z = m (v₀, θ) := by
    rintro _ ⟨⟨θ, x⟩, rfl : x = 0, rfl⟩
    exact ⟨θ, by show m (κ 0, θ) = _; rw [show κ 0 = v₀ from Manifold.sphereBall'_zero v₀]⟩
  have hcore' : ∀ θ, m (v₀, θ) ∈ core T' := fun θ =>
    ⟨(θ, 0), rfl, by show m (κ 0, θ) = _; rw [show κ 0 = v₀ from Manifold.sphereBall'_zero v₀]⟩
  have hv₀ : ∀ θ : S 1, (v₀, θ) ≠ (-v₀, b) := fun θ h1 =>
    ne_neg_of_mem_unit_sphere ℝ v₀ (congrArg Prod.fst h1)
  have hqcore : ∀ {p}, p ∈ D → q p ∉ core T' := fun {p} hp h1 => by
    obtain ⟨θ, h2⟩ := hcore h1
    exact hκne' p.1 (Prod.ext_iff.1 (hm.injOn (hqm hp) (hv₀ θ) h2)).1
  have hacore : ∀ {a}, a ∉ C → h a ∉ core T' := fun {a} ha h1 => by
    have haT : a ∉ core T := fun h1 => ha (hTC h1)
    obtain ⟨θ, h2⟩ := hcore h1
    by_cases hθ : θ ∈ range c
    · obtain ⟨s, rfl⟩ := hθ
      have h3 : (v₀, s) ≠ (-v₀, 0) := fun h1 =>
        ne_neg_of_mem_unit_sphere ℝ v₀ (congrArg Prod.fst h1)
      rw [show m (v₀, c s) = _ from hm.apply_ball v₀ s h3] at h2
      refine ha ⟨_, ?_, (e.injOn haT (hj.notMem_core h3) h2).symm⟩
      rintro ⟨p, -, hp⟩
      exact hκne' p.2 (joinRay_eq_iff.1 hp).2
    · exact hcoreF haT v₀ (h2.trans (hend hθ v₀))
  have hcover : ∀ z ∉ core T', (∃ a ∉ C, h a = z) ∨ ∃ p ∈ D, q p = z := fun z hz => by
    have hvq : ∀ v θ, z = m (v, θ) → (v, θ) ≠ (-v₀, b) → ∃ p ∈ D, q p = z := fun v θ h1 h2 => by
      have h3 : v ∈ range κ' := by
        rw [Manifold.range_sphereBall]
        rintro rfl
        exact hz (h1 ▸ hcore' θ)
      obtain ⟨y, rfl⟩ := h3
      refine ⟨(y, θ), fun h3 => h2 ?_, h1.symm⟩
      exact Prod.ext ((congrArg κ' (Prod.ext_iff.1 h3).1).trans hκ0) (Prod.ext_iff.1 h3).2
    by_cases hzF : z ∈ core F
    · obtain ⟨⟨v, t⟩, rfl : t = 0, rfl⟩ := hzF
      have h1 : -b ∉ range c := by rw [Manifold.range_sphereBall']; simp
      exact Or.inr (hvq v (-b) (hend h1 v).symm fun h2 =>
        ne_neg_of_mem_unit_sphere ℝ b (Prod.ext_iff.1 h2).2.symm)
    · obtain ⟨a, ha, rfl⟩ := e.image_eq.superset hzF
      by_cases haC : a ∈ C
      · obtain ⟨x, hx, rfl⟩ := haC
        rcases exists_joinRay_eq L x with ⟨s, v, rfl⟩ | ⟨u, rfl⟩
        · have h1 : (v, s) ≠ (-v₀, 0) := fun h1 => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
            exact hx hqN
          refine Or.inr (hvq v (c s) (hm.apply_ball v s h1).symm fun h2 => h1 ?_)
          exact Prod.ext (Prod.ext_iff.1 h2).1 (hci ((Prod.ext_iff.1 h2).2.trans hc0.symm))
        · exact absurd ⟨(u, 0), rfl, hj.apply_tube u 0 (by simpa using hj.pos)⟩ ha
      · exact Or.inl ⟨a, haC, rfl⟩
  have hCo : IsOpen Cᶜ := by
    have h1 : IsCompact (e₀ '' U)ᶜ := hN.isClosed_compl.isCompact
    have h2 : ContinuousOn j (e₀ '' U)ᶜ := continuousOn_of_forall_continuousAt fun x hx =>
      (hj.isLocalDiffeomorphAt x fun h3 => hx (h3 ▸ hqN)).contMDiffAt.continuousAt
    exact (h1.image_of_continuousOn h2).isClosed.isOpen_compl
  have hqd : ∀ {p}, p ∈ D → IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ q p := fun {p} hp =>
    IsLocalDiffeomorphAt.comp _ _ ((Manifold.isLocalDiffeomorph_sphereBall v₀ p.1).prodMap
      ((Diffeomorph.refl (𝓡 1) (S 1) ∞).isLocalDiffeomorph p.2))
      (hm.isLocalDiffeomorphAt _ (hqm hp))
  have hqd' : ∀ {p}, p ∈ D → IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ q' p := fun {p} hp =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_joinRay (L := L₁) p) (hjd' (hD hp))
  have hDo : IsOpen D := isOpen_compl_singleton
  have hd : ∀ z ∉ core T', IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h' z := fun z hz => by
    rcases hcover z hz with ⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (e.isLocalDiffeomorphAt a fun h1 => ha (hTC h1))
        ((Diffeomorph.refl (𝓡∂ 4) A.carrier ∞).isLocalDiffeomorph a)
        (eventually_of_mem (hCo.mem_nhds ha) hh)
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hqd hp) (hqd' hp)
        (eventually_of_mem (hDo.mem_nhds hp) hh')
  have hpa : ∀ a ∉ C, B.orientation.PreservesAt A.orientation h' (h a) := fun a ha => by
    have haT : a ∉ core T := fun h1 => ha (hTC h1)
    refine Manifold.Orientation.PreservesAt.of_comp_right (e.preservesAt a haT)
      ((Manifold.Orientation.preservesAt_id _ a).congr_of_eventuallyEq ?_)
      ((hd _ (hacore ha)).contMDiffAt.mdifferentiableAt (by simp))
      ((e.isLocalDiffeomorphAt a haT).contMDiffAt.mdifferentiableAt (by simp))
    filter_upwards [hCo.mem_nhds ha] with w hw using (hh w hw).symm
  have hqD : IsPreconnected (q '' D) := by
    have : ConnectedSpace (S 1) := Manifold.connectedSpace_sphere 1
    have h1 : IsPreconnected D := by
      rw [show D = univ \ {(0, b)} from compl_eq_univ_sdiff _]
      exact Manifold.isPreconnected_diff_finite (I := (𝓡 3).prod (𝓡 1))
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) isOpen_univ isPreconnected_univ
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton _)
    exact h1.image _ fun p hp => (hqd hp).contMDiffAt.continuousAt.continuousWithinAt
  have hpq : ∀ p ∈ D, B.orientation.PreservesAt A.orientation h' (q p) := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg B.orientation A.orientation
      (n := ∞) (by simp) hqD (f := h') (by rintro _ ⟨p, hp, rfl⟩; exact hd _ (hqcore hp))
      with h1 | h1
    · exact fun p hp => h1 _ ⟨p, hp, rfl⟩
    · obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ U, p ≠ 0 := by
        have h2 : ∀ᶠ p in 𝓝[≠] (0 : E 1 × E 3), p ∈ U :=
          mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds h0U)
        exact (h2.and self_mem_nhdsWithin).exists
      have h2 : (p.2, c p.1) ∈ D := fun h2 => hp0 (Prod.ext
        (hci ((Prod.ext_iff.1 h2).2.trans hc0.symm)) (Prod.ext_iff.1 h2).1)
      have h3 : j (e₀ p) ∉ C := by
        rintro ⟨x, hx, h3⟩
        exact hx ⟨p, hpU, (hj.injOn (fun h4 : x = _ => hx (h4 ▸ hqN))
          (fun h4 => hp0 (he₀i (h4.trans hq₀.symm))) h3).symm⟩
      have h4 := h1 _ ⟨_, h2, rfl⟩
      rw [(hq h2).1] at h4
      exact absurd h4 (hpa _ h3).not_neg
  have hκT : ∀ x : TubeModel 1 2, (κ x.2, x.1) ≠ (-v₀, b) := fun x h1 =>
    hκne x.2 (congrArg Prod.fst h1)
  refine ⟨T', F', h', e₀ '' U, ⟨fun x => ?_, fun x y h1 => ?_, fun x => ?_, fun x y h1 => ?_, hd,
    fun z hz => ?_, hhi.mono fun z hz => ?_, ?_, fun θ v r hr => ?_⟩, fun _ => rfl, hN, hqN,
    fun a ha => ⟨hacore ha, hh a ha⟩⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph x)
      ((Manifold.isLocalDiffeomorph_sphereBall' v₀ x.2).prodMap
        ((Diffeomorph.refl (𝓡 1) (S 1) ∞).isLocalDiffeomorph x.1)))
      (hm.isLocalDiffeomorphAt _ (hκT x))
  · have h2 := Prod.ext_iff.1 (hm.injOn (hκT x) (hκT y) h1)
    exact Prod.ext h2.2 (hκi h2.1)
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      ((Diffeomorph.prodComm _ _ _ _ _).isLocalDiffeomorph x)
      (isLocalDiffeomorph_joinRay (L := L₂) _)) (hjd' (hF1 x))
  · have h2 := joinRay_eq_iff (L := L₂).1 (hj' (hF1 x) (hF1 y) h1)
    exact Prod.ext h2.2 h2.1
  · rcases hcover z hz with ⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩
    exacts [hpa a ha, hpq p hp]
  · exact (hcover z hz).imp (fun ⟨a, ha, h1⟩ => ⟨a, ha, h1⟩) fun ⟨p, hp, h1⟩ => ⟨p, hp, h1⟩
  · refine subset_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨⟨v, w⟩, rfl : w = 0, h1⟩
      rcases hcover z hz with ⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hh a ha] at h1
        have h2 : Λ.symm (joinRay L₁ (v, 0)) ∈ e₀ '' U := by
          by_contra h2
          exact ha ⟨_, h2, h1⟩
        obtain ⟨p, hp, h3⟩ := h2
        refine joinRay_ne (ne_zero_of_mem_unit_sphere v) (c p.1) ((hU p hp).symm.trans ?_)
        exact (congrArg Λ h3).trans (Λ.apply_symm_apply _)
      · rw [hh' p hp] at h1
        exact joinRay_ne (ne_zero_of_mem_unit_sphere v) p.2 (hj' (hF1 (v, 0)) (hD hp) h1).symm
    · by_cases haC : a ∈ C
      · obtain ⟨x, hx, rfl⟩ := haC
        rcases exists_joinRay_eq L₁ (Λ x) with ⟨y, θ, h1⟩ | ⟨u, h1⟩
        · have hp : (y, θ) ∈ D := fun h2 => by
            rw [show y = 0 from congrArg Prod.fst h2, show θ = b from congrArg Prod.snd h2,
              ← hΛ0] at h1
            exact hx (Λ.injective h1 ▸ hqN)
          refine ⟨q (y, θ), hqcore hp, (hh' _ hp).trans ?_⟩
          show j (Λ.symm (joinRay L₁ (y, θ))) = j x
          rw [h1, Λ.symm_apply_apply]
        · refine absurd ⟨(u, 0), rfl, ?_⟩ ha
          show j (Λ.symm (joinRay L₁ (u, 0))) = j x
          rw [h1, Λ.symm_apply_apply]
      · exact ⟨h a, hacore haC, hh a haC⟩
  · have hv : r⁻¹ • (v : E 3) ≠ 0 :=
      smul_ne_zero (inv_ne_zero hr.ne') (ne_zero_of_mem_unit_sphere v)
    have h1 : κ (r • (v : E 3)) = κ' (r⁻¹ • (v : E 3)) := by
      show _ = Manifold.sphereBall v₀ _
      rw [Manifold.sphereBall_eq_sphereBall'_inversion v₀ hv, Manifold.inversion_zero_one,
        norm_smul, norm_eq_of_mem_sphere, mul_one, norm_inv, Real.norm_of_nonneg hr.le, smul_smul]
      congr 2
      field_simp
    have h2 : (r⁻¹ • (v : E 3), θ) ∈ D := fun h2 => hv (congrArg Prod.fst h2)
    show h' (m (κ (r • (v : E 3)), θ)) = j' (joinRay L₁ (v, r • (θ : E 2)))
    rw [h1]
    refine (hh' _ h2).trans (congrArg j' ?_)
    rw [← joinRay_smul hr, smul_inv_smul₀ hr.ne']

end FurtherTheorems.StableTheory

end
