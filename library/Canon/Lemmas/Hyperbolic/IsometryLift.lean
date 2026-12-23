/-
Isometries between complete hyperbolic manifolds lift to isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.Hyperbolic.ManifoldDistance

/-!
# Isometric complete hyperbolic manifolds have conjugate groups

Let `S` and `T` be complete hyperbolic structures on `X` and `Y`, with groups `Γ_S` and `Γ_T`
and projections from hyperbolic 3-space `H³`.  A bijection `X → Y` that preserves the distance
functions of the two structures is covered by an isometry `g` of `H³`, and then
`Γ_T = g Γ_S g⁻¹`; conversely every isometry `g` of `H³` with `Γ_T = g Γ_S g⁻¹` covers such a
bijection.

## Main results

* `Hyperbolic.KillingHopf.exists_isometryEquiv_comp_eq`: two local isometries from `H³` to one
  metric space that have a common value differ by an isometry of `H³`.
* `Hyperbolic.CompleteStructure.locIsoOn_proj`: the projection of a complete hyperbolic
  structure is a local isometry for the distance function of the structure.
* `Hyperbolic.CompleteStructure.mem_Γ_iff_forall_proj_eq`: the group of a structure consists of
  the isometries of `H³` that commute with the projection.
* `Hyperbolic.CompleteStructure.exists_isometryEquiv_proj_comp_eq`: lifting of isometries.
* `Hyperbolic.CompleteStructure.Γ_eq_map_conj_of_proj_comp_eq`: a lift conjugates the groups.
* `Hyperbolic.CompleteStructure.exists_equiv_of_Γ_eq_map_conj`: a conjugating isometry of `H³`
  covers a distance-preserving bijection.
-/

open Metric Set Filter Topology

noncomputable section

namespace Hyperbolic

namespace KillingHopf

variable {Y : Type*} [MetricSpace Y]

/-- Two local isometries `φ` and `φ'` from hyperbolic 3-space to the same metric space that have a
common value, `φ p = φ' p'`, differ by an isometry `g` of hyperbolic space: `φ ∘ g = φ'`, and
`g p' = p`. -/
theorem exists_isometryEquiv_comp_eq {φ φ' : UpperHalfSpace → Y} (hφ : LocIsoOn φ univ)
    (hφ' : LocIsoOn φ' univ) {p p' : UpperHalfSpace} (h : φ p = φ' p') :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, g p' = p ∧ ∀ x, φ (g x) = φ' x := by
  obtain ⟨r, hr, hiso⟩ := hφ p (mem_univ p)
  obtain ⟨r', hr', hiso'⟩ := hφ' p' (mem_univ p')
  set δ := min r r' with hδdef
  have hδ : 0 < δ := lt_min hr hr'
  have h1 : IsoOnBall φ p δ := hiso.mono hδ (by rw [dist_self, zero_add]; exact min_le_left _ _)
  have h2 : IsoOnBall φ' p' δ :=
    hiso'.mono hδ (by rw [dist_self, zero_add]; exact min_le_right _ _)
  have hex : ∀ x ∈ ball p' δ, ∃ x' ∈ ball p δ, φ x' = φ' x := fun x hx => by
    have : φ' x ∈ φ '' ball p δ := by
      rw [h1.2, h, ← h2.2]
      exact mem_image_of_mem _ hx
    exact this
  choose! ψ hψ using hex
  obtain ⟨g, hg'⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball
    ⟨p', mem_ball_self hδ⟩ (φ := ψ) fun a ha b hb => by
      rw [← h1.1 _ (hψ a ha).1 _ (hψ b hb).1, (hψ a ha).2, (hψ b hb).2, h2.1 a ha b hb]
  have hg : ∀ a ∈ ball p' δ, g a = ψ a := fun a ha => (hg' a ha).symm
  have hpδ : p' ∈ ball p' δ := mem_ball_self hδ
  have hgp : g p' = p := by
    rw [hg p' hpδ]
    have h3 := h1.1 _ (hψ p' hpδ).1 _ (mem_ball_self hδ)
    rw [(hψ p' hpδ).2, ← h, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  refine ⟨g, hgp, fun x => ?_⟩
  have hev : ∀ᶠ x in 𝓝 p', φ (g x) = φ' x :=
    _root_.eventually_nhds_iff.2 ⟨ball p' δ, fun x hx => by rw [hg x hx, (hψ x hx).2],
      isOpen_ball, hpδ⟩
  exact LocIsoOn.eqOn isPreconnected_univ (hφ.comp_isometryEquiv g) hφ' (mem_univ p') hev
    (mem_univ x)

end KillingHopf

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The complete hyperbolic manifold `X` with structure `S` as a metric space, with the distance
function `S.manifoldDist`, in which distinct points have positive distance. This is not an
instance. -/
@[reducible]
def metricSpace (S : CompleteStructure X) : MetricSpace X :=
  { S.pseudoMetricSpace with eq_of_dist_eq_zero := fun h => S.manifoldDist_eq_zero.1 h }

/-- The projection of a complete hyperbolic structure is a local isometry for the distance
function of the structure: it maps small balls of hyperbolic space isometrically onto balls. -/
theorem locIsoOn_proj (S : CompleteStructure X) :
    @KillingHopf.LocIsoOn X S.metricSpace S.proj univ := by
  intro p _
  obtain ⟨ρ, hρ, hρ'⟩ := S.exists_pos_forall_mem_dist_lt p
  have hdisp : ∀ γ ∈ S.Γ, γ ≠ 1 → 4 * (ρ / 8) < dist p (γ p) := fun γ hγ h1 => by
    have := not_lt.1 fun hlt => h1 (hρ' γ hγ hlt)
    linarith
  have hball : ∀ a ∈ ball p (ρ / 8), dist p a ≤ ρ / 8 := fun a ha => by
    rw [dist_comm]
    exact (mem_ball.1 ha).le
  refine ⟨ρ / 8, by positivity, fun a ha b hb => ?_, ?_⟩
  · exact S.manifoldDist_proj_proj_of_forall_lt hdisp (hball a ha) (hball b hb)
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      show S.manifoldDist (S.proj a) (S.proj p) < ρ / 8
      rw [S.manifoldDist_proj_proj_of_forall_lt hdisp (hball a ha)
        (by rw [dist_self]; positivity)]
      exact ha
    · intro hx
      obtain ⟨q, rfl, hq⟩ := S.exists_proj_eq_dist_eq p x
      refine ⟨q, ?_, rfl⟩
      rw [mem_ball, dist_comm, hq]
      have hx' : S.manifoldDist (S.proj q) (S.proj p) < ρ / 8 := hx
      rwa [show S.manifoldDist (S.proj q) (S.proj p) = S.manifoldDist (S.proj p) (S.proj q) from
        S.pseudoMetricSpace.dist_comm _ _] at hx'

/-- The group of a complete hyperbolic structure consists of the isometries of hyperbolic space
that commute with the projection. -/
theorem mem_Γ_iff_forall_proj_eq (S : CompleteStructure X)
    {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} : h ∈ S.Γ ↔ ∀ p, S.proj (h p) = S.proj p := by
  refine ⟨fun hh p => S.proj_apply_of_mem hh p, fun hh => ?_⟩
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 (hh (UpperHalfSpace.mk 0 1 one_pos))
  have hk : γ * h = 1 := by
    refine @KillingHopf.eq_one_of_mem_deckGroup X S.metricSpace S.proj S.locIsoOn_proj (γ * h)
      (fun x => ?_) (UpperHalfSpace.mk 0 1 one_pos) hγq
    show S.proj (γ (h x)) = S.proj x
    rw [S.proj_apply_of_mem hγ, hh]
  rw [eq_inv_of_mul_eq_one_right hk]
  exact S.Γ.inv_mem hγ

/-- Lifting of isometries: a surjection between complete hyperbolic manifolds that preserves the
distance functions of their structures is covered by an isometry of hyperbolic space. -/
theorem exists_isometryEquiv_proj_comp_eq (S : CompleteStructure X) (T : CompleteStructure Y)
    {e : X → Y} (he : ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y)
    (hsurj : Function.Surjective e) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, T.proj (g p) = e (S.proj p) := by
  have hφ' : @KillingHopf.LocIsoOn Y T.metricSpace (fun p => e (S.proj p)) univ := by
    intro p _
    obtain ⟨r, hr, h1, h2⟩ := S.locIsoOn_proj p (mem_univ p)
    refine ⟨r, hr, fun a ha b hb => (he _ _).trans (h1 a ha b hb), ?_⟩
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      show T.manifoldDist (e (S.proj a)) (e (S.proj p)) < r
      rw [he]
      have hmem : S.proj a ∈ S.proj '' ball p r := mem_image_of_mem _ ha
      rw [h2] at hmem
      exact hmem
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ @ball X S.metricSpace.toPseudoMetricSpace (S.proj p) r := by
        show S.manifoldDist x (S.proj p) < r
        rw [← he]
        exact hy
      rw [← h2] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, ha, rfl⟩
  obtain ⟨p, hp⟩ := T.proj_surj (e (S.proj (UpperHalfSpace.mk 0 1 one_pos)))
  obtain ⟨g, -, hg⟩ :=
    @KillingHopf.exists_isometryEquiv_comp_eq Y T.metricSpace _ _ T.locIsoOn_proj hφ' _ _ hp
  exact ⟨g, hg⟩

/-- An isometry `g` of hyperbolic space that covers an injection between complete hyperbolic
manifolds conjugates the group of the first onto the group of the second. -/
theorem Γ_eq_map_conj_of_proj_comp_eq (S : CompleteStructure X) (T : CompleteStructure Y)
    {e : X → Y} (hinj : Function.Injective e) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ p, T.proj (g p) = e (S.proj p)) :
    T.Γ = S.Γ.map (MulAut.conj g).toMonoidHom := by
  ext δ
  constructor
  · intro hδ
    have hmem : g⁻¹ * δ * g ∈ S.Γ := by
      refine S.mem_Γ_iff_forall_proj_eq.2 fun p => hinj ?_
      rw [← hg, ← hg]
      have e1 : g ((g⁻¹ * δ * g) p) = δ (g p) := IsometryEquiv.apply_inv_self g (δ (g p))
      rw [e1]
      exact T.proj_apply_of_mem hδ (g p)
    refine ⟨g⁻¹ * δ * g, hmem, ?_⟩
    show g * (g⁻¹ * δ * g) * g⁻¹ = δ
    group
  · rintro ⟨γ, hγ, rfl⟩
    refine T.mem_Γ_iff_forall_proj_eq.2 fun q => ?_
    show T.proj ((g * γ * g⁻¹) q) = T.proj q
    have e1 : (g * γ * g⁻¹) q = g (γ (g⁻¹ q)) := rfl
    have e2 : T.proj q = T.proj (g (g⁻¹ q)) := by rw [IsometryEquiv.apply_inv_self]
    rw [e1, e2, hg, hg, S.proj_apply_of_mem hγ]

/-- A map between complete hyperbolic manifolds covered by the isometry `g` of hyperbolic space,
when the conjugates by `g` of the elements of the first group are in the second group. -/
theorem exists_map_of_conj_mem (S : CompleteStructure X) (T : CompleteStructure Y)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hΓ : ∀ γ ∈ S.Γ, g * γ * g⁻¹ ∈ T.Γ) :
    ∃ f : X → Y, ∀ p, f (S.proj p) = T.proj (g p) := by
  refine ⟨fun x => T.proj (g (Classical.choose (S.proj_surj x))), fun p => ?_⟩
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (Classical.choose_spec (S.proj_surj (S.proj p)))
  have e1 : g p = (g * γ * g⁻¹) (g (Classical.choose (S.proj_surj (S.proj p)))) := by
    show g p = g (γ (g⁻¹ (g (Classical.choose (S.proj_surj (S.proj p))))))
    rw [IsometryEquiv.inv_apply_self, hγp]
  show T.proj (g (Classical.choose (S.proj_surj (S.proj p)))) = T.proj (g p)
  rw [e1, T.proj_apply_of_mem (hΓ γ hγ)]

/-- An isometry `g` of hyperbolic space that conjugates the group of one complete hyperbolic
structure onto the group of another covers a bijection between the manifolds that preserves the
distance functions of the structures. -/
theorem exists_equiv_of_Γ_eq_map_conj (S : CompleteStructure X) (T : CompleteStructure Y)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hΓ : T.Γ = S.Γ.map (MulAut.conj g).toMonoidHom) :
    ∃ e : X ≃ Y, (∀ p, e (S.proj p) = T.proj (g p)) ∧
      ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y := by
  have h1 : ∀ γ ∈ S.Γ, g * γ * g⁻¹ ∈ T.Γ := fun γ hγ => by
    rw [hΓ]
    exact ⟨γ, hγ, rfl⟩
  have h2 : ∀ δ ∈ T.Γ, g⁻¹ * δ * g⁻¹⁻¹ ∈ S.Γ := fun δ hδ => by
    rw [hΓ] at hδ
    obtain ⟨γ, hγ, rfl⟩ := hδ
    have e1 : g⁻¹ * (MulAut.conj g).toMonoidHom γ * g⁻¹⁻¹ = γ := by
      show g⁻¹ * (g * γ * g⁻¹) * g⁻¹⁻¹ = γ
      group
    rw [e1]
    exact hγ
  obtain ⟨f, hf⟩ := S.exists_map_of_conj_mem T g h1
  obtain ⟨f', hf'⟩ := T.exists_map_of_conj_mem S g⁻¹ h2
  have hleft : Function.LeftInverse f' f := fun x => by
    obtain ⟨p, rfl⟩ := S.proj_surj x
    rw [hf, hf', IsometryEquiv.inv_apply_self]
  have hright : Function.RightInverse f' f := fun y => by
    obtain ⟨q, rfl⟩ := T.proj_surj y
    rw [hf', hf, IsometryEquiv.apply_inv_self]
  refine ⟨⟨f, f', hleft, hright⟩, hf, fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨q, rfl⟩ := S.proj_surj y
  show T.manifoldDist (f (S.proj p)) (f (S.proj q)) = _
  rw [hf, hf]
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, hγ, hd⟩ := S.exists_mem_manifoldDist_eq p q
    have h3 := T.manifoldDist_proj_proj_le_of_mem (h1 γ hγ) (g p) (g q)
    have e1 : (g * γ * g⁻¹) (g q) = g (γ q) := by
      show g (γ (g⁻¹ (g q))) = g (γ q)
      rw [IsometryEquiv.inv_apply_self]
    rw [e1, g.dist_eq] at h3
    rw [hd]
    exact h3
  · obtain ⟨δ, hδ, hd⟩ := T.exists_mem_manifoldDist_eq (g p) (g q)
    have h3 := S.manifoldDist_proj_proj_le_of_mem (h2 δ hδ) p q
    have e1 : dist p ((g⁻¹ * δ * g⁻¹⁻¹) q) = dist (g p) (δ (g q)) := by
      rw [← g.dist_eq p]
      congr 1
      show g (g⁻¹ (δ (g⁻¹⁻¹ q))) = δ (g q)
      rw [IsometryEquiv.apply_inv_self, inv_inv]
    rw [e1] at h3
    rw [hd]
    exact h3

end CompleteStructure

end Hyperbolic
