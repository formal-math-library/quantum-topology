/-
The spheres of a pair made to cross along fibres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Straighten
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SpherePair

/-!
# General position of a pair of spheres

The second sphere of a pair may be moved by diffeomorphisms homotopic to the identity: this
changes neither its surgery nor the classes off it.  It is first made transverse to the first
sphere, and then a fibre near each of the finitely many crossings.

## Main results

* `HandleCalculus.Wall.IsSpherePair.map_right`: the second sphere may be moved.
* `HandleCalculus.Wall.IsSpherePair.exists_isCrossed`: the spheres cross along fibres.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- A positive diffeomorphism carries a sphere tube to one. -/
theorem IsSphereTube.map (hF : IsSphereTube M F)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (hψ : M.orientation.Preserves M.orientation ψ) :
    IsSphereTube M (ψ ∘ F) where
  isLocalDiffeomorph q :=
    IsLocalDiffeomorphAt.comp _ _ (hF.isLocalDiffeomorph q) (ψ.isLocalDiffeomorph _)
  injective := ψ.injective.comp hF.injective
  preserves q := Manifold.Orientation.PreservesAt.comp (hψ _) (hF.preserves q)
    (ψ.contMDiff.mdifferentiableAt (by simp))
    ((hF.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))

/-- A diffeomorphism carries the core of a sphere tube to that of its image. -/
theorem sphereCore_comp (F : SphereModel → M.carrier) (ψ : M.carrier → M.carrier) :
    sphereCore (W := M) (ψ ∘ F) = ψ '' sphereCore F :=
  image_comp ψ F _

/-- **The second sphere may be moved** by a positive diffeomorphism homotopic to the identity. -/
theorem IsSpherePair.map_right (h : IsSpherePair Z Z' M F F')
    (ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (hψ : M.orientation.Preserves M.orientation ψ)
    (hid : ContinuousMap.Homotopic (⟨ψ, ψ.continuous⟩ : C(M.carrier, M.carrier))
      (ContinuousMap.id M.carrier)) :
    IsSpherePair Z Z' M F (ψ ∘ F') := by
  obtain ⟨T, g, he⟩ := h.exchange'
  refine ⟨h.simplyConnected, h.left, h.right, h.exchange, ⟨_, _, he.map
    (Diffeomorph.refl (𝓡∂ 4) Z'.carrier ∞) (fun z => Z'.orientation.preservesAt_id z) ψ hψ⟩, ?_⟩
  rw [h.classesOff_eq, sphereCore_comp, show (ψ : M.carrier → M.carrier) = ψ.toHomeomorph from rfl,
    classesOff_image, show (ψ.toHomeomorph : C(M.carrier, M.carrier)) =
      ⟨ψ, ψ.continuous⟩ from rfl, push₂_congr hid,
    show push₂ (ContinuousMap.id M.carrier) = LinearMap.id from LinearMap.ext push₂_id,
    Submodule.map_id]

/-- A point of the core is the point over its foot. -/
theorem IsSphereTube.apply_foot (hF : IsSphereTube M F) {y : M.carrier}
    (hy : y ∈ sphereCore F) : F ((sphereCoords F y).1, 0) = y := by
  obtain ⟨⟨p, w⟩, hw, rfl⟩ := hy
  obtain rfl : w = 0 := hw
  rw [hF.sphereCoords_apply]

/-- Transverse spheres cross in finitely many points. -/
theorem finite_crossings (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (htr : ∀ q : S2, F' (q, 0) ∈ sphereCore F → IsTransverseAt F F' q) :
    {q : S2 | F' (q, 0) ∈ sphereCore F}.Finite := by
  set Q := {q : S2 | F' (q, 0) ∈ sphereCore F}
  have hc : Continuous fun q : S2 => F' (q, 0) := hF'.contMDiff_core.continuous
  have hloc : ∀ q ∈ Q, ∀ᶠ x in 𝓝 q, x ∈ Q → x = q := by
    intro q hq
    have hD := hF.isOpenEmbedding.isOpen_range.preimage hc
    have hd := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓡 2) (J := 𝓡 2)
      (f := fun x : S2 => (sphereCoords F (F' (x, 0))).2) (x := q) (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hD.mem_nhds (hF.mem_core_iff_coords.1 hq).1) fun x hx =>
        hF.contMDiffAt_normalAlong hF'.contMDiff_core.contMDiffAt hx) (htr q hq)
    obtain ⟨e, heq, he⟩ := hd
    filter_upwards [e.open_source.mem_nhds heq] with x hx hxQ
    refine e.toPartialEquiv.injOn hx heq ?_
    rw [← he hx, ← he heq]
    exact (hF.mem_core_iff_coords.1 hxQ).2.trans (hF.mem_core_iff_coords.1 hq).2.symm
  obtain ⟨t, -, hcov⟩ := ((hF.isClosed_core.preimage hc).isCompact).elim_nhds_subcover
    (fun q => {x | x ∈ Q → x = q}) hloc
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hx)
  exact (hxq hx).symm ▸ hq

/-- Finitely many transverse crossings are straightened one after the other. -/
private theorem exists_straight (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (htr : ∀ q : S2, F' (q, 0) ∈ sphereCore F → IsTransverseAt F F' q) (t : Finset S2)
    (ht : ∀ q ∈ t, F' (q, 0) ∈ sphereCore F) :
    ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier, M.orientation.Preserves M.orientation ψ ∧
      ContinuousMap.Homotopic (⟨ψ, ψ.continuous⟩ : C(M.carrier, M.carrier))
        (ContinuousMap.id M.carrier) ∧
      sphereCore (ψ ∘ F') ∩ sphereCore F = sphereCore F' ∩ sphereCore F ∧
      ∀ q : S2, F' (q, 0) ∈ sphereCore F → ψ (F' (q, 0)) = F' (q, 0) ∧
        (q ∈ t → ∀ p : S2, F (p, 0) = F' (q, 0) → ∃ U, IsOpen U ∧ F (p, 0) ∈ U ∧
          sphereCore (ψ ∘ F') ∩ U = F '' ({p} ×ˢ univ) ∩ U) ∧
        (q ∉ t → IsTransverseAt F (ψ ∘ F') q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl _ _ _, fun z => M.orientation.preservesAt_id z,
      ContinuousMap.Homotopic.refl _, rfl, fun q hq => ⟨rfl, by simp, fun _ => htr q hq⟩⟩
  | @insert q₀ t hq₀ ih =>
    obtain ⟨ψ, hψ, hid, hS, hq⟩ := ih fun q hq => ht q (Finset.mem_insert_of_mem hq)
    have h₀ := ht q₀ (Finset.mem_insert_self q₀ t)
    have hF₁ : IsSphereTube M (ψ ∘ F') := hF'.map ψ hψ
    obtain ⟨⟨p₀, w⟩, hw, hp₀⟩ := h₀
    obtain rfl : w = 0 := hw
    -- the other crossings are kept out of the way
    let P := (fun q : S2 => F' (q, 0)) '' ({q : S2 | F' (q, 0) ∈ sphereCore F} \ {q₀})
    have hP : P.Finite := (finite_crossings hF hF' htr).sdiff.image _
    have hpP : F (p₀, 0) ∈ Pᶜ := by
      rintro ⟨q, ⟨-, hne⟩, hqe⟩
      exact hne (hF'.injective_core (hqe.trans hp₀))
    have hfix₀ : ψ (F' (q₀, 0)) = F' (q₀, 0) := (hq q₀ (hp₀ ▸ ⟨(p₀, 0), rfl, rfl⟩)).1
    obtain ⟨Φ, C, hΦ, hC, hCP, hfix, hmaps, hq₀fix, hcore, hU⟩ :=
      exists_isotopy_fibre hF hF₁ (p := p₀) (q := q₀) (hp₀.trans hfix₀.symm)
        ((hq q₀ (hp₀ ▸ ⟨(p₀, 0), rfl, rfl⟩)).2.2 hq₀) hP.isClosed.isOpen_compl hpP
        isOpen_univ (subset_univ _)
    have hpres : ∀ z, M.orientation.PreservesAt M.orientation (Φ 1 ∘ ψ) z := fun z =>
      Manifold.Orientation.PreservesAt.comp (hΦ.preserves 1 _)
        (hψ z) ((Φ 1).contMDiff.mdifferentiableAt (by simp))
        (ψ.contMDiff.mdifferentiableAt (by simp))
    refine ⟨ψ.trans (Φ 1), hpres, ?_, hcore.trans hS, fun q hqS => ?_⟩
    · have := (hΦ.homotopic_id 1).comp hid
      rwa [ContinuousMap.comp_id] at this
    obtain ⟨hqfix, hst, htrq⟩ := hq q hqS
    by_cases hne : q = q₀
    · subst hne
      refine ⟨hq₀fix.trans hfix₀, fun _ p hp => ?_, fun h => absurd (Finset.mem_insert_self q t) h⟩
      obtain rfl : p = p₀ := hF.injective_core (hp.trans hp₀.symm)
      exact hU
    have hqC : (ψ ∘ F') (q, 0) ∉ C := fun h => hCP h ⟨q, ⟨hqS, hne⟩, hqfix.symm⟩
    refine ⟨(hfix q hqC).trans hqfix, fun hqt p hp => ?_, fun hqt => ?_⟩
    · obtain ⟨U, hU', hpU, hUe⟩ := hst ((Finset.mem_insert.1 hqt).resolve_left hne) p hp
      refine ⟨U \ C, hU'.sdiff hC, ⟨hpU, by rw [hp, ← hqfix]; exact hqC⟩, ?_⟩
      rw [← inter_sdiff_assoc, ← inter_sdiff_assoc, ← hUe]
      ext y
      constructor
      · rintro ⟨⟨⟨⟨x, v⟩, hv, rfl⟩, hy⟩, hyC⟩
        obtain rfl : v = 0 := hv
        have hx : (ψ ∘ F') (x, 0) ∉ C := fun hx => hyC (hmaps x hx)
        have he : (ψ.trans (Φ 1)) (F' (x, 0)) = (ψ ∘ F') (x, 0) := hfix x hx
        exact ⟨⟨⟨(x, 0), rfl, he.symm⟩, hy⟩, hyC⟩
      · rintro ⟨⟨⟨⟨x, v⟩, hv, rfl⟩, hy⟩, hyC⟩
        obtain rfl : v = 0 := hv
        exact ⟨⟨⟨(x, 0), rfl, hfix x hyC⟩, hy⟩, hyC⟩
    · have h := htrq fun h => hqt (Finset.mem_insert_of_mem h)
      have hev : (fun x : S2 => (sphereCoords F ((ψ.trans (Φ 1) ∘ F') (x, 0))).2) =ᶠ[𝓝 q]
          fun x : S2 => (sphereCoords F ((ψ ∘ F') (x, 0))).2 :=
        eventually_of_mem ((hC.isOpen_compl.preimage hF₁.contMDiff_core.continuous).mem_nhds hqC)
          fun x hx => congrArg (fun y => (sphereCoords F y).2) (hfix x hx)
      unfold IsTransverseAt at h ⊢
      rwa [hev.mfderiv_eq]

/-- **General position**: the second sphere of a pair is moved until it crosses the first one
along fibres, finitely often. -/
theorem IsSpherePair.exists_isCrossed (h : IsSpherePair Z Z' M F F') :
    ∃ F'' s, IsSpherePair Z Z' M F F'' ∧ IsCrossed F F'' s := by
  classical
  obtain ⟨T, g, he⟩ := h.exchange
  obtain ⟨T', g', he'⟩ := h.exchange'
  have hF := he.sphereTube
  obtain ⟨Φ, hΦ, htr⟩ := exists_isotopy_transverse hF (F' := fun _ : Unit => F')
    (fun _ => he'.sphereTube) isOpen_univ (subset_univ _)
  replace htr := htr ()
  have h₁ := h.map_right _ (hΦ.preserves 1) (hΦ.homotopic_id 1)
  have hF₁ := he'.sphereTube.map _ (hΦ.preserves 1)
  set F₁ := Φ 1 ∘ F'
  have hQ := finite_crossings hF hF₁ htr
  obtain ⟨ψ, hψ, hid, hS, hq⟩ :=
    exists_straight hF hF₁ htr hQ.toFinset fun q hq => hQ.mem_toFinset.1 hq
  refine ⟨ψ ∘ F₁, hQ.toFinset.image fun q => (sphereCoords F (F₁ (q, 0))).1,
    h₁.map_right ψ hψ hid, ?_, fun p hp => ?_⟩
  · rw [inter_comm, hS, Finset.coe_image, Set.Finite.coe_toFinset]
    ext y
    constructor
    · rintro ⟨⟨⟨x, v⟩, hv, rfl⟩, hy⟩
      obtain rfl : v = 0 := hv
      exact ⟨_, mem_image_of_mem _ (show x ∈ {q : S2 | F₁ (q, 0) ∈ sphereCore F} from hy),
        hF.apply_foot hy⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨(x, 0), rfl, (hF.apply_foot hx).symm⟩, ⟨_, rfl, rfl⟩⟩
  · obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hp
    have hqS := hQ.mem_toFinset.1 hq'
    exact (hq q hqS).2.1 hq' _ (hF.apply_foot hqS)

end HandleCalculus.Wall
