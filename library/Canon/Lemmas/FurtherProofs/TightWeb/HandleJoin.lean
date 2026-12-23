/-
The three-sphere without the Hopf link joined to the complement of a link along a handle.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Gluing
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.MappingTorus
import Canon.Surface.Torus

/-!
# Joining along a handle

A part of the manifold `N` is also a part of the manifold `Z`.  It contains the end of a collar of
tori, and this collar is a part of the three-sphere as well.  A handle of `Z` has its two balls in
the collar.  Cut along a torus between them, the manifold with the handle becomes the connected sum
of the part of `N` and of the part of the sphere.

## Main definition and results

* `FurtherProofs.TightWeb.IsJoin`: the position of the pieces.
* `FurtherProofs.TightWeb.IsJoin.exists_map`: the connected sum is mapped to the manifold with the
  handle.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff
open FurtherProofs.InstantonKnot.Handle (IsHandle outside)

namespace FurtherProofs.TightWeb

variable {N Z K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]

/-- The complement of `A` in `N` is embedded in `Z` by `j`, with the inverse `ψ`.  It contains the
collar `u`, and `c` is the same collar in the three-sphere.  The balls `b` lie in the collar,
`b true` with the coordinates `β`.  The coordinates `f` of the sphere without the centre of this
ball are inverse to `β`. -/
structure IsJoin (A : Set N) (j : N → Z) (ψ : Z → N) (u : (Circle × Circle) × ℝ → Z)
    (c : (Circle × Circle) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (b : Bool → EuclideanSpace ℝ (Fin 3) → Z)
    (β : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)) : Prop where
  isClosed : IsClosed A
  isLocalDiffeomorphAt : ∀ y ∉ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y
  apply_inverse : ∀ y ∉ A, ψ (j y) = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (j y)
  exists_apply_eq : ∀ p, ∃ y ∉ A, j y = u p
  injective_left : Injective u
  isLocalDiffeomorph_left : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u
  injective_right : Injective c
  injective_ball : Injective β
  isLocalDiffeomorph_right : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c
  apply_true : ∀ x, b true x = u (β x) ∧ (β x).2 ∈ Ioo (-4) (-1)
  apply_false : ∀ x, ∃ z s, s < -6 ∧ b false x = u (z, s)
  injOn : InjOn f {c (β 0)}ᶜ
  image_eq : f '' {c (β 0)}ᶜ = univ
  isLocalDiffeomorphAt_coord : ∀ y ≠ c (β 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y
  apply_coord : ∀ x, x ≠ 0 → ‖x‖ ≤ 2 → f (c (β x)) = EuclideanGeometry.inversion 0 1 x

variable {A : Set N} {j : N → Z} {ψ : Z → N} {u : (Circle × Circle) × ℝ → Z}
  {c : (Circle × Circle) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → Z} {β : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ}
  {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)} {q : Z → K}

theorem norm_inversion (x : EuclideanSpace ℝ (Fin 3)) :
    ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
  simpa [one_div] using EuclideanGeometry.dist_inversion_center 0 x 1

omit [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] in
theorem mem_outside_iff {y : Z} : y ∈ outside b ↔ ∀ s x, y = b s x → 1 / 2 < ‖x‖ := by
  simp only [outside, mem_compl_iff, mem_iUnion, not_exists, mem_image, mem_closedBall_zero_iff,
    not_and]
  exact ⟨fun h s x hx => lt_of_not_ge fun h' => h s x h' hx.symm,
    fun h s x h' hx => (h s x hx.symm).not_ge h'⟩

theorem _root_.FurtherProofs.InstantonKnot.Handle.IsHandle.isOpen_outside [T2Space Z]
    (hq : IsHandle b q) : IsOpen (outside b) :=
  (isClosed_iUnion_of_finite fun s => ((isCompact_closedBall _ _).image
    (hq.isOpenEmbedding s).continuous).isClosed).isOpen_compl

theorem _root_.FurtherProofs.InstantonKnot.Handle.IsHandle.apply_mem_outside (hq : IsHandle b q)
    {s : Bool} {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 / 2 < ‖x‖) : b s x ∈ outside b :=
  mem_outside_iff.2 fun s' x' hxx' => by
    obtain rfl : s = s' := by
      by_contra hs
      cases s <;> cases s'
      · exact hs rfl
      · exact hq.disjoint.le_bot ⟨mem_range_self x, hxx' ▸ mem_range_self x'⟩
      · exact hq.disjoint.le_bot ⟨mem_range_self x', hxx' ▸ mem_range_self x⟩
      · exact hs rfl
    rwa [← (hq.isOpenEmbedding s).injective hxx']

namespace IsJoin

variable (h : IsJoin A j ψ u c b β f)
include h

/-- The second ball lies in the complement of `A`. -/
theorem apply_ball (v : EuclideanSpace ℝ (Fin 3)) :
    ψ (b false v) ∉ A ∧ j (ψ (b false v)) = b false v := by
  obtain ⟨z, s, -, hs⟩ := h.apply_false v
  obtain ⟨y, hy, hyu⟩ := h.exists_apply_eq (z, s)
  rw [hs, ← hyu, (h.apply_inverse y hy).1]
  exact ⟨hy, rfl⟩

/-- The part of the sphere and the part of the manifold overlap in the shell of the ball. -/
theorem eq_of_half_lt {p : (Circle × Circle) × ℝ} (hp : c p ≠ c (β 0)) (h1 : 1 / 2 < ‖f (c p)‖) :
    β (EuclideanGeometry.inversion 0 1 (f (c p))) = p := by
  set v := f (c p)
  have hv : 0 < ‖v‖ := lt_trans (by norm_num) h1
  have hx0 : EuclideanGeometry.inversion 0 1 v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion]
    exact inv_ne_zero hv.ne'
  have hx2 : ‖EuclideanGeometry.inversion 0 1 v‖ ≤ 2 := by
    rw [norm_inversion, inv_le_comm₀ hv two_pos]
    linarith
  refine h.injective_right (h.injOn (fun h2 => hx0 ?_) hp ((h.apply_coord _ hx0 hx2).trans
    (EuclideanGeometry.inversion_inversion 0 one_ne_zero v)))
  exact h.injective_ball (h.injective_right h2)

/-- The part of the sphere without the first ball is embedded in the second ball. -/
theorem injOn_place (hq : IsHandle b q) : InjOn (fun x => ψ (b false (f x))) {c (β 0)}ᶜ :=
  fun x hx y hy hxy => h.injOn hx hy ((hq.isOpenEmbedding false).injective (by
    rw [← (h.apply_ball (f x)).2, ← (h.apply_ball (f y)).2]
    exact congrArg j hxy))

/-- **The connected sum is mapped to the manifold with the handle.** -/
theorem exists_map (hq : IsHandle b q) : ∃ j' : N → K,
    (∀ y ∉ A, j y ∈ outside b → j' y = q (j y)) ∧
      ∀ p, c p ≠ c (β 0) → u p ∈ outside b → j' (ψ (b false (f (c p)))) = q (u p) := by
  classical
  set g : (Circle × Circle) × ℝ → N := fun p => ψ (b false (f (c p)))
  have hg : InjOn g {p | c p ≠ c (β 0)} := fun p hp p' hp' hpp' =>
    h.injective_right (h.injOn_place hq hp hp' hpp')
  refine ⟨fun y => if y ∉ A ∧ j y ∈ outside b then q (j y) else
    q (u (invFunOn g {p | c p ≠ c (β 0)} y)), fun y hy hyb => if_pos ⟨hy, hyb⟩, fun p hp hpb => ?_⟩
  dsimp only
  split_ifs with h1
  · have h2 := h1.2
    rw [(h.apply_ball _).2] at h2 ⊢
    set v := f (c p)
    have h3 := mem_outside_iff.1 h2 false v rfl
    have h4 := h.eq_of_half_lt hp h3
    have h5 : u p = b true (EuclideanGeometry.inversion 0 1 v) := by rw [(h.apply_true _).1, h4]
    have h6 := mem_outside_iff.1 hpb true _ h5
    rw [norm_inversion, lt_inv_comm₀ (by norm_num) (lt_trans (by norm_num) h3)] at h6
    exact (hq.eq_iff _ h2 _ hpb).2 (Or.inr ⟨false, v, ⟨h3, by simpa using h6⟩, rfl, h5⟩)
  · rw [hg.leftInvOn_invFunOn hp]

/-- A point of `N` outside of the collar is outside of the balls, or it is a point of the sphere
between the two tori. -/
theorem mem_outside_or {y : N} (hy : y ∉ A)
    (h1 : ∀ z s, -5 < s → j y ≠ u (z, s)) (h2 : ∀ x ∉ range c, y ≠ ψ (b false (f x)))
    {S : Set ℝ} (hS : S ⊆ Icc (-5) 0) (h3 : ∀ p, y = ψ (b false (f (c p))) → p.2 ∈ S) :
    j y ∈ outside b ∨
      ∃ p, c p ≠ c (β 0) ∧ p.2 ∈ S ∧ u p ∈ outside b ∧ y = ψ (b false (f (c p))) := by
  by_cases hyb : j y ∈ outside b
  · exact Or.inl hyb
  rw [mem_outside_iff] at hyb
  push Not at hyb
  obtain ⟨_ | _, x, hx, hx2⟩ := hyb
  · obtain ⟨x', hx', rfl⟩ := h.image_eq.ge (mem_univ x)
    have h4 : y = ψ (b false (f x')) := by rw [← hx, (h.apply_inverse y hy).1]
    obtain ⟨p, rfl⟩ : x' ∈ range c := by_contra fun h5 => h2 x' h5 h4
    refine Or.inr ⟨p, hx', h3 p h4, mem_outside_iff.2 fun s x₂ h5 => ?_, h4⟩
    have h6 := hS (h3 p h4)
    cases s
    · obtain ⟨z, s, hs, h7⟩ := h.apply_false x₂
      rw [h7] at h5
      rw [h.injective_left h5] at h6
      linarith [h6.1]
    · rw [(h.apply_true x₂).1] at h5
      obtain rfl := h.injective_left h5
      by_contra h7
      have h8 : x₂ ≠ 0 := fun h8 => hx' (by rw [h8]; rfl)
      rw [h.apply_coord x₂ h8 (by linarith), norm_inversion, inv_le_comm₀ (norm_pos_iff.2 h8)
        (by norm_num)] at hx2
      linarith
  · exact absurd (hx.trans (h.apply_true x).1) (h1 _ _ (by linarith [(h.apply_true x).2.1]))

/-- The part of the sphere is smoothly embedded in the second ball. -/
theorem isLocalDiffeomorphAt_place (hq : IsHandle b q)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ≠ c (β 0)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => ψ (b false (f x))) x := by
  refine (h.isLocalDiffeomorphAt_coord x hx).comp _ _
    ((hq.isLocalDiffeomorph false (f x)).comp _ _ ?_)
  rw [← (h.apply_ball (f x)).2]
  exact (h.apply_inverse _ (h.apply_ball (f x)).1).2

section Map

variable {j' : N → K} (hq : IsHandle b q) (h1 : ∀ y ∉ A, j y ∈ outside b → j' y = q (j y))
  (h2 : ∀ p, c p ≠ c (β 0) → u p ∈ outside b → j' (ψ (b false (f (c p)))) = q (u p))

include hq h1 h2 in
/-- The map of the connected sum is injective outside of the tubes. -/
theorem injOn_map : InjOn j' {y | y ∉ A ∧ (∀ z s, -5 ≤ s → j y ≠ u (z, s)) ∧ (j y ∈ outside b ∨
    ∃ p, c p ≠ c (β 0) ∧ p.2 ∈ Ioo (-5) 0 ∧ u p ∈ outside b ∧ y = ψ (b false (f (c p))))} := by
  have ht : ∀ {y x}, (∀ z s, -5 ≤ s → j y ≠ u (z, s)) → j y ≠ b true x := fun {y x} h3 h4 =>
    h3 _ _ (by linarith [(h.apply_true x).2.1]) (h4.trans (h.apply_true x).1)
  have hf : ∀ {p x}, p.2 ∈ Ioo (-5 : ℝ) 0 → u p ≠ b false x := fun {p x} h3 h4 => by
    obtain ⟨z, s, hs, h5⟩ := h.apply_false x
    rw [h.injective_left (h4.trans h5)] at h3
    linarith [h3.1]
  have key : ∀ y y', y ∉ A → (∀ z s, -5 ≤ s → j y ≠ u (z, s)) → j y ∈ outside b →
      (∃ p, c p ≠ c (β 0) ∧ p.2 ∈ Ioo (-5) 0 ∧ u p ∈ outside b ∧ y' = ψ (b false (f (c p)))) →
      j' y = j' y' → y = y' := by
    rintro y _ hy h3 hyb ⟨p, hp, hp5, hpb, rfl⟩ h4
    rw [h1 y hy hyb, h2 p hp hpb] at h4
    obtain h5 | ⟨_ | _, z, hz, h5, h6⟩ := (hq.eq_iff _ hyb _ hpb).1 h4
    · exact absurd h5 (h3 p.1 p.2 hp5.1.le)
    · have hz0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
      have h7 := h.injective_left (h6.trans (h.apply_true _).1)
      rw [h7, h.apply_coord _
        (norm_ne_zero_iff.1 (by rw [norm_inversion]; exact inv_ne_zero hz0.ne'))
        (by rw [norm_inversion, inv_le_comm₀ hz0 two_pos]; linarith [hz.1]),
        EuclideanGeometry.inversion_inversion 0 one_ne_zero, ← h5, (h.apply_inverse y hy).1]
    · exact absurd h5 (ht h3)
  rintro y ⟨hy, h3, h4⟩ y' ⟨hy', h3', h4'⟩ hyy'
  rcases h4 with h4 | h4 <;> rcases h4' with h4' | h4'
  · rw [h1 y hy h4, h1 y' hy' h4'] at hyy'
    obtain h5 | ⟨_ | _, z, hz, h5, h6⟩ := (hq.eq_iff _ h4 _ h4').1 hyy'
    · rw [← (h.apply_inverse y hy).1, h5, (h.apply_inverse y' hy').1]
    · exact absurd h6 (ht h3')
    · exact absurd h5 (ht h3)
  · exact key y y' hy h3 h4 h4' hyy'
  · exact (key y' y hy' h3' h4' h4 hyy'.symm).symm
  · obtain ⟨p, hp, hp5, hpb, rfl⟩ := h4
    obtain ⟨p', hp', hp5', hpb', rfl⟩ := h4'
    rw [h2 p hp hpb, h2 p' hp' hpb'] at hyy'
    obtain h5 | ⟨_ | _, z, hz, h5, h6⟩ := (hq.eq_iff _ hpb _ hpb').1 hyy'
    · rw [h.injective_left h5]
    · exact absurd h5 (hf hp5)
    · exact absurd h6 (hf hp5')

section

variable [T2Space Z]

include hq h1 in
theorem eventually_eq {y : N} (hy : y ∉ A) (hyb : j y ∈ outside b) :
    ∀ᶠ y' in 𝓝 y, q (j y') = j' y' := by
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds hy,
    (h.isLocalDiffeomorphAt y hy).contMDiffAt.continuousAt.preimage_mem_nhds
      (hq.isOpen_outside.mem_nhds hyb)] with y' h3 h4 using (h1 y' h3 h4).symm

include hq h1 in
theorem isLocalDiffeomorphAt_map {y : N} (hy : y ∉ A) (hyb : j y ∈ outside b) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j' y :=
  Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((h.isLocalDiffeomorphAt y hy).comp _ _
    (hq.isLocalDiffeomorphOn ⟨_, hyb⟩)) (h.eventually_eq hq h1 hy hyb)

include hq h2 in
theorem eventually_eq_place {p : (Circle × Circle) × ℝ} (hp : c p ≠ c (β 0))
    (hpb : u p ∈ outside b) : ∀ᶠ p' in 𝓝 p, j' (ψ (b false (f (c p')))) = q (u p') := by
  filter_upwards [(h.isLocalDiffeomorph_right p).contMDiffAt.continuousAt.preimage_mem_nhds
    (isOpen_compl_singleton.mem_nhds hp),
    (h.isLocalDiffeomorph_left p).contMDiffAt.continuousAt.preimage_mem_nhds
      (hq.isOpen_outside.mem_nhds hpb)] with p' h3 h4 using h2 p' h3 h4

include hq h2 in
theorem isLocalDiffeomorphAt_map_place {p : (Circle × Circle) × ℝ} (hp : c p ≠ c (β 0))
    (hpb : u p ∈ outside b) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j' (ψ (b false (f (c p)))) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := fun p => ψ (b false (f (c p))))
    ((h.isLocalDiffeomorph_right p).comp _ _ (h.isLocalDiffeomorphAt_place hq hp))
    ((h.isLocalDiffeomorph_left p).comp _ _ (hq.isLocalDiffeomorphOn ⟨_, hpb⟩))
    (h.eventually_eq_place hq h2 hp hpb)

end

variable [T2Space Z] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ Z] [IsManifold (𝓡 3) ∞ K]
  {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z}
  {oK : Manifold.Orientation (𝓡 3) K} (hj : ∀ y ∉ A, oN.PreservesAt oZ j y)
  (hu : (Surface.torusOrientation.prod Manifold3.realLine).Preserves oZ u)
  (hc : (Surface.torusOrientation.prod Manifold3.realLine).Preserves
    (Manifold.sphereOrientation 3) c)
  (hb : ∀ y ∈ outside b, oZ.PreservesAt oK q y)

include hq h1 hj hb in
theorem preservesAt_map {y : N} (hy : y ∉ A) (hyb : j y ∈ outside b) : oN.PreservesAt oK j' y :=
  ((hb _ hyb).comp (hj y hy) ((hq.isLocalDiffeomorphOn ⟨_, hyb⟩).contMDiffAt.mdifferentiableAt
    (by simp)) ((h.isLocalDiffeomorphAt y hy).contMDiffAt.mdifferentiableAt
      (by simp))).congr_of_eventuallyEq (h.eventually_eq hq h1 hy hyb)

omit [IsManifold (𝓡 3) ∞ N] in
include hq h2 hu hb in
theorem preservesAt_comp {p : (Circle × Circle) × ℝ} (hp : c p ≠ c (β 0)) (hpb : u p ∈ outside b) :
    (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt oK
      (j' ∘ (fun x => ψ (b false (f x))) ∘ c) p :=
  ((hb _ hpb).comp (hu p)
    ((hq.isLocalDiffeomorphOn ⟨_, hpb⟩).contMDiffAt.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph_left p).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
      ((h.eventually_eq_place hq h2 hp hpb).mono fun _ => Eq.symm)

include hq h1 h2 hj hu hc hb in
/-- The part of the sphere is embedded with its orientation. -/
theorem preservesAt_place {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ≠ c (β 0)) :
    (Manifold.sphereOrientation 3).PreservesAt oN (fun x => ψ (b false (f x))) x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  rcases (Manifold.sphereOrientation 3).forall_preservesAt_or_forall_neg oN (n := ∞) (by simp)
    (Manifold.isConnected_compl_singleton_sphere 3 (c (β 0))).isPreconnected
    fun x hx => h.isLocalDiffeomorphAt_place hq hx with h3 | h3
  · exact h3 x hx
  exfalso
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  have hp : c (β e) ≠ c (β 0) := fun h4 => he0 (h.injective_ball (h.injective_right h4))
  have hpb : u (β e) ∈ outside b := (h.apply_true e).1 ▸ hq.apply_mem_outside (by rw [he]; norm_num)
  have hyb : j (ψ (b false (f (c (β e))))) ∈ outside b := by
    rw [(h.apply_ball _).2, h.apply_coord e he0 (by rw [he]; norm_num)]
    exact hq.apply_mem_outside (by rw [norm_inversion, he]; norm_num)
  have h4 := h.preservesAt_map hq h1 hj hb (h.apply_ball _).1 hyb
  have h5 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 h4).comp
    (f := fun x => ψ (b false (f x))) (h3 _ hp)
    ((h.isLocalDiffeomorphAt_map hq h1 (h.apply_ball _).1 hyb).contMDiffAt.mdifferentiableAt
      (by simp))
    ((h.isLocalDiffeomorphAt_place hq hp).contMDiffAt.mdifferentiableAt (by simp))
  exact (h.preservesAt_comp hq h2 hu hb hp hpb).not_neg (h5.comp (hc (β e))
    (((h.isLocalDiffeomorphAt_place hq hp).comp _ _ (h.isLocalDiffeomorphAt_map hq h1
      (h.apply_ball _).1 hyb)).contMDiffAt.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph_right _).contMDiffAt.mdifferentiableAt (by simp)))

include hq h1 h2 hj hu hc hb in
theorem preservesAt_map_place {p : (Circle × Circle) × ℝ} (hp : c p ≠ c (β 0))
    (hpb : u p ∈ outside b) : oN.PreservesAt oK j' (ψ (b false (f (c p)))) :=
  Manifold.Orientation.PreservesAt.of_comp_right (j := (fun x => ψ (b false (f x))) ∘ c)
    ((h.preservesAt_place hq h1 h2 hj hu hc hb hp).comp (hc p)
      ((h.isLocalDiffeomorphAt_place hq hp).contMDiffAt.mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph_right p).contMDiffAt.mdifferentiableAt (by simp)))
    (h.preservesAt_comp hq h2 hu hb hp hpb)
    ((h.isLocalDiffeomorphAt_map_place hq h2 hp hpb).contMDiffAt.mdifferentiableAt (by simp))
    (((h.isLocalDiffeomorph_right p).comp _ _
      (h.isLocalDiffeomorphAt_place hq hp)).contMDiffAt.mdifferentiableAt (by simp))

end Map

end IsJoin

end FurtherProofs.TightWeb

end
