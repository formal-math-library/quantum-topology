/-
Crossings of maps to the symmetric products of moving surfaces with the divisors of points.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic

/-!
# Crossings over moving surfaces

Maps to the symmetric products of surfaces that are marked by one surface may converge when they are
read in the symmetric product of that surface, while only their values over the moving surfaces are
holomorphic.  Near a point at which all markings are holomorphic the crossings of the limit with its
divisor persist: the points of the tuples outside a small disc about the point may be forgotten.

## Main results

* `FurtherProofs.FloerNaturality.mdifferentiableAt_map_ite`: forgetting the points outside.
* `FurtherProofs.FloerNaturality.eventually_exists_mem_points_of_markings`: persistence.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {ι : Type*} {l : Filter ι} {T : ι → Type*} [∀ i, TopologicalSpace (T i)]
  [∀ i, ChartedSpace ℂ (T i)] [∀ i, RiemannSurface (T i)] [∀ i, Nonempty (T i)]

/-- Let a marking `q` be holomorphic where it takes values in the open set `Δ`.  The map that is `q`
there and constant elsewhere acts holomorphically on the tuples without a point on the boundary. -/
theorem mdifferentiableAt_map_ite {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    [RiemannSurface R] [Nonempty R] {Δ : Set S} [DecidablePred (· ∈ Δ)] (hΔ : IsOpen Δ) (p' : S)
    (q : R ≃ₜ S) (hq : ∀ a, q a ∈ Δ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q a)
    {y : SymmetricProductSpace R d} (hy : ∀ a ∈ points y, q a ∈ Δ ∪ (closure Δ)ᶜ) :
    MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.map fun a => if q a ∈ Δ then q a else p') y := by
  refine Stab.mdifferentiableAt_map fun a ha => ?_
  rcases hy a ha with h' | h'
  · have hev : ∀ᶠ x in 𝓝 a, q x ∈ Δ := q.continuous.continuousAt.eventually (hΔ.mem_nhds h')
    filter_upwards [hev.eventually_nhds] with x hx
    refine (hq x hx.self_of_nhds).congr_of_eventuallyEq ?_
    filter_upwards [hx] with x' hx'
    exact if_pos hx'
  · have hev : ∀ᶠ x in 𝓝 a, q x ∉ Δ := (q.continuous.continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds h')).mono fun x hx h'' => hx (subset_closure h'')
    filter_upwards [hev.eventually_nhds] with x hx
    refine (mdifferentiableAt_const (c := p')).congr_of_eventuallyEq ?_
    filter_upwards [hx] with x' hx'
    exact if_neg hx'

/-- **Crossings persist over moving surfaces.**  Let the surfaces `T i` be marked by `S`,
holomorphically on the open set `Q`, and let maps to their symmetric products that are holomorphic
where a point is in the image of `Q` converge to `g`, read in that of `S`.  If `g` meets the
divisor of a point of `Q` at an isolated point, then they eventually meet that of its image near
this point. -/
theorem eventually_exists_mem_points_of_markings (h : ∀ i, S ≃ₜ T i) {Q : Set S} (hQ : IsOpen Q)
    (hhol : ∀ᶠ i in l, ∀ a ∈ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h i).symm (h i a))
    {v : ∀ i, ℂ → SymmetricProductSpace (T i) d} {g : ℂ → SymmetricProductSpace S d} {p : S}
    (hpQ : p ∈ Q) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) (hp : p ∈ points (g z₀))
    (hiso : ∀ z ∈ closedBall z₀ r, p ∈ points (g z) → z = z₀)
    (hg : ContinuousOn g (closedBall z₀ r))
    (hlim : ∀ z ∈ closedBall z₀ r, Tendsto
      (fun a : ι × ℂ => SymmetricProductSpace.map (h a.1).symm (v a.1 a.2))
      (l ×ˢ 𝓝[closedBall z₀ r] z) (𝓝 (g z)))
    (hv : ∀ᶠ i in l, ∀ z ∈ ball z₀ r, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v i) z ∧
      ((∃ a ∈ points (v i z), a ∈ h i '' Q) →
        planeDeriv (v i) z Complex.I = Complex.I • planeDeriv (v i) z 1)) :
    ∀ᶠ i in l, ∃ z ∈ ball z₀ r, h i p ∈ points (v i z) := by
  classical
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  -- another point of the surface
  obtain ⟨p', hp'⟩ : ∃ p', p' ≠ p := by
    have hinf := infinite_of_mem_nhds (chartAt ℂ p p)
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    obtain ⟨z, hz, hzp⟩ := (hinf.sdiff (finite_singleton (chartAt ℂ p p))).nonempty
    exact ⟨(chartAt ℂ p).symm z, fun h' =>
      hzp (((chartAt ℂ p).right_inv hz).symm.trans (congrArg _ h'))⟩
  -- a small neighbourhood of the point
  set F : Set S := {a | a ∈ points (g z₀) ∧ a ≠ p} ∪ {p'} with hFdef
  have hF : F.Finite := ((Multiset.finite_toSet (points (g z₀))).subset fun a ha => ha.1).union
    (finite_singleton p')
  obtain ⟨Δ, hΔ, hpΔ, hΔQ, -⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) (hQ.inter hF.isClosed.isOpen_compl) (by
      rw [singleton_subset_iff]
      refine ⟨hpQ, ?_⟩
      rintro (h' | h')
      exacts [h'.2 rfl, hp' h'.symm])
  rw [singleton_subset_iff] at hpΔ
  have hp'Δ : p' ∉ Δ := fun h' => (hΔQ (subset_closure h')).2 (Or.inr rfl)
  let κ : S → S := fun a => if a ∈ Δ then a else p'
  have hκ : ∀ a, κ a ∈ Δ → a ∈ Δ ∧ κ a = a := fun a ha => by
    by_cases h' : a ∈ Δ
    · exact ⟨h', if_pos h'⟩
    · exact absurd (show p' ∈ Δ by simpa only [κ, if_neg h'] using ha) hp'Δ
  -- the tuples without a point on the boundary of the neighbourhood
  set O : Set (SymmetricProductSpace S d) := {x | ∀ a ∈ points x, a ∈ Δ ∪ (closure Δ)ᶜ} with hO
  have hOo : IsOpen O := isOpen_setOf_forall_mem (hΔ.union isClosed_closure.isOpen_compl)
  have hgO : g z₀ ∈ O := fun a ha => by
    by_cases hap : a = p
    · exact Or.inl (hap ▸ hpΔ)
    · exact Or.inr fun h' => (hΔQ h').2 (Or.inl ⟨ha, hap⟩)
  -- a smaller disc
  obtain ⟨r₁, hr₁, hr₁sub⟩ := nhdsWithin_basis_ball.mem_iff.1
    ((hg z₀ (mem_closedBall_self hr.le)).preimage_mem_nhdsWithin (hOo.mem_nhds hgO))
  set r' := min r r₁ / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  have hr'r : r' < r := by linarith [min_le_left r r₁]
  have hsub : closedBall z₀ r' ⊆ closedBall z₀ r := closedBall_subset_closedBall hr'r.le
  have hgsrc : ∀ z ∈ closedBall z₀ r', g z ∈ O := fun z hz =>
    hr₁sub ⟨mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by linarith [min_le_right r r₁])), hsub hz⟩
  have hlim' : ∀ z ∈ closedBall z₀ r', Tendsto
      (fun a : ι × ℂ => SymmetricProductSpace.map (h a.1).symm (v a.1 a.2))
      (l ×ˢ 𝓝[closedBall z₀ r'] z) (𝓝 (g z)) := fun z hz =>
    (hlim z (hsub hz)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ hsub))
  have hmem : ∀ᶠ i in l, ∀ z ∈ closedBall z₀ r',
      SymmetricProductSpace.map (h i).symm (v i z) ∈ O :=
    Bubble.eventually_forall_mem_of_isCompact (isCompact_closedBall z₀ r') fun z hz =>
      (hlim' z hz).eventually (hOo.mem_nhds (hgsrc z hz))
  have hκc : ∀ z ∈ closedBall z₀ r', ContinuousAt (SymmetricProductSpace.map κ) (g z) :=
    fun z hz => (mdifferentiableAt_map_ite hΔ p' (Homeomorph.refl S)
      (fun a _ => mdifferentiableAt_id) (hgsrc z hz)).continuousAt
  have hpκ : ∀ y : SymmetricProductSpace S d,
      p ∈ points (SymmetricProductSpace.map κ y) ↔ p ∈ points y := fun y => by
    rw [points_map, Multiset.mem_map]
    constructor
    · rintro ⟨a, ha, hap⟩
      exact hap ▸ (hκ a (hap ▸ hpΔ)).2.symm ▸ ha
    · exact fun hy => ⟨_, hy, if_pos hpΔ⟩
  have key := Bubble.eventually_exists_mem_points (l := l)
    (f := fun i z => SymmetricProductSpace.map (κ ∘ (h i).symm) (v i z))
    (g := fun z => SymmetricProductSpace.map κ (g z)) (q := fun _ => p) (p := p)
    (O := {x | ∃ a ∈ points x, a ∈ Δ}) (Bubble.isOpen_setOf_exists_mem hΔ) hr'0
    ⟨p, (hpκ _).2 hp, hpΔ⟩ ((hpκ _).2 hp)
    (fun z hz hpz => hiso z (hsub hz) ((hpκ _).1 hpz))
    (fun z hz => (hκc z hz).comp_continuousWithinAt ((hg z (hsub hz)).mono hsub))
    (fun z hz => ((hκc z hz).tendsto.comp (hlim' z hz)).congr fun a =>
      SymmetricProductSpace.map_map _ _ _)
    tendsto_const_nhds ?_
  · filter_upwards [key] with i ⟨z, hz, hpz⟩
    refine ⟨z, ball_subset_ball hr'r.le hz, ?_⟩
    rw [← SymmetricProductSpace.map_map, hpκ, points_map, Multiset.mem_map] at hpz
    obtain ⟨a, ha, rfl⟩ := hpz
    rwa [(h i).apply_symm_apply]
  · filter_upwards [hv, hmem, hhol] with i hi hO' hhi z hz
    obtain ⟨hd, hCR⟩ := hi z (ball_subset_ball hr'r.le hz)
    have hm := mdifferentiableAt_map_ite hΔ p' (h i).symm (fun a ha => by
      have := hhi _ (hΔQ (subset_closure ha)).1
      rwa [(h i).apply_symm_apply] at this) (y := v i z) fun a ha =>
        hO' z (ball_subset_closedBall hz) _ (by
          rw [points_map]
          exact Multiset.mem_map_of_mem _ ha)
    have hmr : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map (κ ∘ (h i).symm)) (v i z) := ⟨hm.1, hm.2.restrictScalars ℝ⟩
    refine ⟨hmr.comp z hd, ?_⟩
    rintro ⟨a, ha, haΔ⟩
    rw [points_map] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    have hb' := hκ _ haΔ
    have h1 := hCR ⟨b, hb, (h i).symm b, (hΔQ (subset_closure hb'.1)).1, (h i).apply_symm_apply b⟩
    simp only [planeDeriv] at h1 ⊢
    have h2 := mfderiv_comp z hmr hd
    rw [show (fun z => SymmetricProductSpace.map (κ ∘ (h i).symm) (v i z)) =
      SymmetricProductSpace.map (κ ∘ (h i).symm) ∘ v i from rfl, h2]
    exact (congrArg _ h1).trans (Stab.mfderiv_smul_I_of_mdifferentiableAt hm _)

end FurtherProofs.FloerNaturality
