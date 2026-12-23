/-
Local cocycles of the boundary of a side that extend over the side off a set.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideTower
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BallMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendGauges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendTwists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Loops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SideCocycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SidePairs

/-!
# Cocycles that extend over a side

In a reading of steps a composite of bends off a set is a tower of surfaces.  A local cocycle of the
last surface extends over the discs of the tower if and only if it extends over the last side
without the set, provided that those of the first surface extend over the first side without the
set.  So the discs of a tower are known from its last side.

## Main definitions

* `FurtherProofs.FloerNaturality.SideReading.ExtendsOff`: extension over a side off a set.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.IsTower.extends_iff`
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Canon FloerAnalysis IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {U V W : BasedSide X} {N : Set X.carrier} {G : Type} [Group G]

/-- Cocycles off the basepoint are pulled back along diffeomorphisms. -/
theorem BasedSurface.IsCocycle.comp {F F' : BasedSurface} {φ : F' → F' → G} (hφ : F'.IsCocycle φ)
    (g : Diffeo F F') : F.IsCocycle fun x y => φ (g x) (g y) :=
  IsCocycleOn.comap (φ := φ) (A := {F'.point}ᶜ) hφ g.toDiffeomorph.continuous.continuousOn
    fun _ hx e => hx (g.toDiffeomorph.injective ((mem_singleton_iff.1 e).trans g.map_point.symm))

namespace SideReading

variable (R : SideReading S T)

/-- The cocycle of the surface off the basepoint is, up to a potential, the restriction of one of
the closed side without the set `N`. -/
def ExtendsOff (N : Set X.carrier) (V : BasedSide X) (φ : R.surface V → R.surface V → G) : Prop :=
  ∃ (ψ : X.carrier → X.carrier → G) (u : R.surface V → G), IsCocycleOn ψ (closure V.carrier \ N) ∧
    ∀ x ≠ (R.surface V).point, ∀ᶠ y in 𝓝 x,
      φ x y = u x * ψ (R.incl V x) (R.incl V y) * (u y)⁻¹

variable {R} {t : Tower (R.surface U) (R.surface V)}

/-- The surface of a side lies in the closed side. -/
theorem incl_mem_closure (R : SideReading S T) (x : R.surface V) :
    R.incl V x ∈ closure V.carrier :=
  frontier_subset_closure ((R.range_incl V).subset (mem_range_self x))

/-- Bends off the set keep the part of the boundary in the set. -/
theorem IsTower.frontier_inter_eq (ht : R.IsTower N U t) :
    frontier V.carrier ∩ N = frontier U.carrier ∩ N := by
  induction ht with
  | refl => rfl
  | bend _ hψ _ hN _ _ _ ih =>
    rw [← ih]
    exact FloerNaturality.frontier_inter_eq fun x hx =>
      eventually_mem_iff_of_isBendIn hψ (disjoint_right.1 hN hx)

/-- The basepoint is the only point of the surface in the set. -/
theorem IsTower.incl_mem_iff (ht : R.IsTower N U t) (hN : frontier U.carrier ∩ N = {X.basepoint})
    (x : R.surface V) : R.incl V x ∈ N ↔ x = (R.surface V).point := by
  have h := ht.frontier_inter_eq.trans hN
  constructor
  · intro hx
    refine (R.isSmoothEmbedding V).isEmbedding.injective ?_
    rw [R.incl_point]
    exact h.subset ⟨(R.range_incl V).subset (mem_range_self x), hx⟩
  · rintro rfl
    rw [R.incl_point]
    exact (h.symm.subset (mem_singleton _)).2

variable {ψ : OpenPartialHomeomorph X.carrier E3} {K : Cut (R.surface W)}
  {h : Diffeo (R.surface V) K.base}

/-- A chart whose target holds a closed ball holds a larger one. -/
theorem exists_lt_closedBall_subset {O : Set E3} (hO : IsOpen O) {r : ℝ} (h : closedBall 0 r ⊆ O) :
    ∃ r' > r, closedBall (0 : E3) r' ⊆ O := by
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : E3) r).exists_cthickening_subset_open hO h
  rcases lt_or_ge r 0 with hr | hr
  · obtain ⟨s, hs, hs0⟩ := exists_between hr
    exact ⟨s, hs, by rw [closedBall_eq_empty.2 hs0]; exact empty_subset _⟩
  · refine ⟨δ + r, by linarith, ?_⟩
    rwa [← cthickening_closedBall hδ.le hr]

/-- The ball of a chart is closed. -/
theorem isClosed_symm_image {r : ℝ} (hr : closedBall 0 r ⊆ ψ.target) :
    IsClosed (ψ.symm '' closedBall (0 : E3) r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hr)).isClosed

/-- One bend backwards: a cocycle that extends over the new side comes from one of the old surface
that extends over the old side. -/
theorem ExtendsOff.exists_old (hψ : IsBendIn ψ V.carrier W.carrier) (hN : Disjoint ψ.source N)
    (hc : BoundsIn (R.incl W) K.curve (closure W.carrier ∩ ψ.symm '' closedBall 0 128))
    (hh : ∀ x y, R.incl V x = R.incl W y → R.incl V x ∉ ψ.symm '' closedBall 0 128 →
      h x = K.cap.toFun y) (hW : ∀ x, R.incl W x ∈ N ↔ x = (R.surface W).point)
    (hV : ∀ x, R.incl V x ∈ N ↔ x = (R.surface V).point)
    {φ : R.surface W → R.surface W → G} (hφ : R.ExtendsOff N W φ) :
    ∃ (φ' : K.base → K.base → G) (u : R.surface W → G), K.base.IsCocycle φ' ∧
      (∀ x ∉ K.curve.range, x ≠ (R.surface W).point → ∀ᶠ y in 𝓝 x,
        φ x y = u x * φ' (K.cap.toFun x) (K.cap.toFun y) * (u y)⁻¹) ∧
      R.ExtendsOff N V fun x y => φ' (h x) (h y) := by
  obtain ⟨ψ₁, u, hψ₁, hu⟩ := hφ
  obtain ⟨r', hr', hr't⟩ := exists_lt_closedBall_subset ψ.open_target hψ.closedBall_subset
  obtain ⟨r, hr, hrr'⟩ := exists_between hr'
  have hrt : closedBall 0 r ⊆ ψ.target := (closedBall_subset_closedBall hrr'.le).trans hr't
  have H := R.isBendPair hψ hc hh hr.le hrr' hr't
  obtain ⟨p, -, hp, -⟩ := exists_isBallMap hψ hr hrt
  have hB : ∀ {s : ℝ} {S : Set E3}, closedBall 0 s ⊆ ψ.target → S ⊆ closedBall 0 s →
      ψ.symm '' S ⊆ Nᶜ := by
    rintro s S hs hS _ ⟨y, hy, rfl⟩
    exact disjoint_left.1 hN (ψ.map_target (hs (hS hy)))
  have hpN : MapsTo p (closure V.carrier \ N) (closure W.carrier \ N) := fun x hx => by
    refine ⟨hp.mapsTo hx.1, ?_⟩
    by_cases hxB : x ∈ ψ.symm '' ball 0 r
    · exact hB hrt ball_subset_closedBall (hp.mapsTo_ball ⟨hx.1, hxB⟩)
    · rw [hp.eq_self x hxB]
      exact hx.2
  set ψ₀ : X.carrier → X.carrier → G := fun x y => ψ₁ (p x) (p y)
  have hψ₀ : IsCocycleOn ψ₀ (closure V.carrier \ N) :=
    hψ₁.comap (hp.continuousOn.mono sdiff_subset) hpN
  have hi : MapsTo (R.incl V) {(R.surface V).point}ᶜ (closure V.carrier \ N) := fun x hx =>
    ⟨R.incl_mem_closure x, fun h => hx ((hV x).1 h)⟩
  have hi' : MapsTo (R.incl W) (R.incl W ⁻¹' Nᶜ) (closure W.carrier \ N) := fun x hx =>
    ⟨R.incl_mem_closure x, hx⟩
  obtain ⟨v, hv, hv'⟩ := H.exists_gauge (A := Nᶜ) (V := closure V.carrier) (φ := ψ₁) (φ' := ψ₀)
    (hB hr't ball_subset_closedBall) R.incl_mem_closure
    (hψ₁.comap (R.incl W).continuous.continuousOn hi')
    (hc.killed (hψ₁.mono fun x hx => ⟨hx.1, hB hψ.closedBall_subset subset_rfl hx.2⟩))
    (killed_closure_of_isBendIn hψ hr't (hψ₀.mono fun x hx =>
      ⟨hx.1, hB hr't ball_subset_closedBall hx.2⟩))
    (fun x hx y hy => by
      have hB' := image_mono (f := ψ.symm) (ball_subset_closedBall (x := (0 : E3)) (ε := r))
      simp only [ψ₀, hp.eq_self x fun h => hx (hB' h), hp.eq_self y fun h => hy (hB' h)])
  have hs : ∀ x, h.symm (h x) = x := h.toDiffeomorph.symm_apply_apply
  refine ⟨fun a b => ψ₀ (R.incl V (h.symm a)) (R.incl V (h.symm b)), fun x => u x * v x, ?_,
    fun x hx hxw => ?_, ψ₀, fun _ => 1, hψ₀, fun x _ => .of_forall fun y => ?_⟩
  · refine hψ₀.comap (g := fun a => R.incl V (h.symm a)) ((R.incl V).continuous.comp
      h.symm.toDiffeomorph.continuous).continuousOn fun a ha => hi fun e => ha ?_
    rw [mem_singleton_iff] at e ⊢
    have e' := congrArg h e
    rw [h.map_point] at e'
    exact (h.toDiffeomorph.apply_symm_apply a).symm.trans e'
  · filter_upwards [hu x hxw, hv' x hx fun h => hxw ((hW x).1 h)] with y h1 h2
    rw [h1, h2]
    group
  · simp [hs]

/-- One bend: a cocycle of the new surface which comes, off the circle, from one of the old surface
that extends over the old side extends over the new side. -/
theorem ExtendsOff.of_old (hψ : IsBendIn ψ V.carrier W.carrier) (hN : Disjoint ψ.source N)
    (hc : BoundsIn (R.incl W) K.curve (closure W.carrier ∩ ψ.symm '' closedBall 0 128))
    (hh : ∀ x y, R.incl V x = R.incl W y → R.incl V x ∉ ψ.symm '' closedBall 0 128 →
      h x = K.cap.toFun y) (hW : ∀ x, R.incl W x ∈ N ↔ x = (R.surface W).point)
    (hV : ∀ x, R.incl V x ∈ N ↔ x = (R.surface V).point)
    {φ : R.surface W → R.surface W → G} (hφ : (R.surface W).IsCocycle φ)
    {φ' : K.base → K.base → G} {u : R.surface W → G}
    (hu : ∀ x ∉ K.curve.range, x ≠ (R.surface W).point → ∀ᶠ y in 𝓝 x,
      φ x y = u x * φ' (K.cap.toFun x) (K.cap.toFun y) * (u y)⁻¹)
    (h' : R.ExtendsOff N V fun x y => φ' (h x) (h y)) : R.ExtendsOff N W φ := by
  classical
  obtain ⟨ψ₁, v, hψ₁, hv⟩ := h'
  obtain ⟨r', hr', hr't⟩ := exists_lt_closedBall_subset ψ.open_target hψ.closedBall_subset
  obtain ⟨r, hr, hrr'⟩ := exists_between hr'
  have hrt : closedBall 0 r ⊆ ψ.target := (closedBall_subset_closedBall hrr'.le).trans hr't
  have H := R.isBendPair hψ hc hh hr.le hrr' hr't
  obtain ⟨-, q, -, hq⟩ := exists_isBallMap hψ hr hrt
  have hB : ∀ {s : ℝ} {S : Set E3}, closedBall 0 s ⊆ ψ.target → S ⊆ closedBall 0 s →
      ψ.symm '' S ⊆ Nᶜ := by
    rintro s S hs hS _ ⟨y, hy, rfl⟩
    exact disjoint_left.1 hN (ψ.map_target (hs (hS hy)))
  set B := ψ.symm '' closedBall (0 : E3) r
  set B' := ψ.symm '' ball (0 : E3) r'
  have hB'N : B' ⊆ Nᶜ := hB hr't ball_subset_closedBall
  have hbB : ψ.symm '' ball (0 : E3) r ⊆ B := image_mono ball_subset_closedBall
  have h128 : ψ.symm '' closedBall (0 : E3) 128 ⊆ B :=
    image_mono (closedBall_subset_closedBall hr.le)
  have hqB : ∀ x ∈ closure W.carrier, x ∈ B' → q x ∈ closure V.carrier ∩ B' := fun x hx hxB => by
    refine ⟨hq.mapsTo hx, ?_⟩
    by_cases hxr : x ∈ ψ.symm '' ball (0 : E3) r
    · exact H.subset (hbB (hq.mapsTo_ball ⟨hx, hxr⟩))
    · rwa [hq.eq_self x hxr]
  have hqs : ∀ x ∉ B, q x = x := fun x hx => hq.eq_self x fun h => hx (hbB h)
  have hqN : MapsTo q (closure W.carrier \ N) (closure V.carrier \ N) := fun x hx => by
    refine ⟨hq.mapsTo hx.1, ?_⟩
    by_cases hxB : x ∈ B'
    · exact hB'N (hqB x hx.1 hxB).2
    · rw [hqs x fun h => hxB (H.subset h)]
      exact hx.2
  -- the cocycle of the old side is made trivial in the ball
  obtain ⟨n, hn⟩ := killed_closure_of_isBendIn hψ hr't (hψ₁.mono fun x hx => ⟨hx.1, hB'N hx.2⟩)
  set m : X.carrier → G := (closure V.carrier ∩ B').piecewise n 1
  set ψ₂ : X.carrier → X.carrier → G := fun x y => (m x)⁻¹ * ψ₁ x y * m y
  have hψ₂ : IsCocycleOn ψ₂ (closure V.carrier \ N) := hψ₁.gauge m
  have h1 : ∀ x ∈ closure V.carrier ∩ B', ∀ᶠ y in 𝓝[closure V.carrier] x, ψ₂ x y = 1 := by
    intro x hx
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds hx.2))]
    filter_upwards [hn x hx, self_mem_nhdsWithin] with y hy hyB
    simp only [ψ₂, m, piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hyB, hy]
    group
  have hqc : ∀ x ∈ closure W.carrier, Tendsto q (𝓝[closure W.carrier] x)
      (𝓝[closure V.carrier] (q x)) := fun x hx =>
    (hq.continuousOn x hx).tendsto_nhdsWithin hq.mapsTo
  have hic : ∀ x, Tendsto (R.incl W) (𝓝 x) (𝓝[closure W.carrier] (R.incl W x)) := fun x =>
    tendsto_nhdsWithin_iff.2 ⟨(R.incl W).continuous.tendsto x, .of_forall R.incl_mem_closure⟩
  have hicV : ∀ x, Tendsto (R.incl V) (𝓝 x) (𝓝[closure V.carrier] (R.incl V x)) := fun x =>
    tendsto_nhdsWithin_iff.2 ⟨(R.incl V).continuous.tendsto x, .of_forall R.incl_mem_closure⟩
  -- the winding cocycle of the handle
  obtain ⟨β, hβ, hβ1, hβp⟩ := exists_windingCocycle_of_isBendIn hψ
  set τ : R.surface W → R.surface V := fun x => h.symm (K.cap.toFun x)
  have hτ : ∀ x, h (τ x) = K.cap.toFun x := fun x => h.toDiffeomorph.apply_symm_apply _
  have hτc : ∀ x ∉ K.curve.range, ContinuousAt τ x := fun x hx =>
    h.symm.toDiffeomorph.continuous.continuousAt.comp
      (SimpleClosedCurve.CutAndCap.contMDiffAt_toFun hx).continuousAt
  have hτw : ∀ x ∉ K.curve.range, x ≠ (R.surface W).point → τ x ≠ (R.surface V).point := by
    intro x hx hxw e
    have h2 := (hV _).2 e
    by_cases hxB : R.incl W x ∈ B
    · exact hB'N (H.subset ((H.mem_iff hx).2 hxB)) h2
    · exact hxw ((hW x).1 (H.apply_symm hxB ▸ h2))
  have hθ : ∀ x, R.incl W x ∈ B' → ∀ᶠ y in 𝓝 x, ψ₂ (q (R.incl W x)) (q (R.incl W y)) = 1 :=
    fun x hx => ((hqc _ (R.incl_mem_closure x)).comp (hic x)).eventually
      (h1 _ (hqB _ (R.incl_mem_closure x) hx))
  obtain ⟨g, w, hw⟩ := H.exists_twist (A := Nᶜ) (φ := φ)
    (θ := fun x y => ψ₂ (q (R.incl W x)) (q (R.incl W y)))
    (v := fun x => u x * v (τ x) * m (R.incl V (τ x)))
    (β := fun x y => β (R.incl W x) (R.incl W y)) hB'N
    (IsCocycleOn.mono (φ := φ) (A := {(R.surface W).point}ᶜ) hφ fun x hx e => hx ((hW x).2 e)) hθ
    (fun x hx hxN => by
      have hxw : x ≠ (R.surface W).point := fun e => hxN ((hW x).2 e)
      have h2 : ∀ᶠ y in 𝓝 x, ψ₂ (R.incl V (τ x)) (R.incl V (τ y)) =
          ψ₂ (q (R.incl W x)) (q (R.incl W y)) := by
        by_cases hxB : R.incl W x ∈ B'
        · have h3 : R.incl V (τ x) ∈ B' := by
            by_cases hxB : R.incl W x ∈ B
            · exact H.subset ((H.mem_iff hx).2 hxB)
            · rwa [H.apply_symm hxB]
          filter_upwards [((hicV _).comp (hτc x hx)).eventually (h1 _ ⟨R.incl_mem_closure _, h3⟩),
            hθ x hxB] with y h4 h5
          exact h4.trans h5.symm
        · have hxB : R.incl W x ∉ B := fun h => hxB (H.subset h)
          filter_upwards [(R.incl W).continuous.continuousAt.preimage_mem_nhds
            (H.isClosed.isOpen_compl.mem_nhds hxB)] with y hy
          rw [H.apply_symm hxB, H.apply_symm hy, hqs _ hxB, hqs _ hy]
      filter_upwards [hu x hx hxw, (hτc x hx).eventually (hv _ (hτw x hx hxw)), h2] with y h3 h4 h5
      rw [h3, ← hτ x, ← hτ y, h4, ← h5]
      simp only [ψ₂]
      group)
    (hβ.isLocalCocycle_comp (R.incl W).continuous R.incl_mem_closure)
    (fun x hx => .of_forall fun y => (hβ1 _ (fun h => hx (h128 h)) _).1)
    (hc.killed (hβ.mono inter_subset_left)) fun {G} _ g ⟨ν, hν⟩ =>
      hβp g (R.range_incl W ▸ killed_range (R.isSmoothEmbedding W).isEmbedding (ν := ν)
        fun x => by simpa using hν x (mem_univ x))
  refine ⟨fun x y => ψ₂ (q x) (q y) * zpowersHom G g (β x y), w, ?_, fun x hx =>
    hw x fun e => hx ((hW x).1 e)⟩
  have hc₂ := isCocycleOn_iff.1 (hψ₂.comap (hq.continuousOn.mono sdiff_subset) hqN)
  have hβ₂ := isCocycleOn_iff.1 (hβ.mono (sdiff_subset : closure W.carrier \ N ⊆ _))
  refine isCocycleOn_iff.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hc₂.1 x hx, hβ₂.1 x hx, map_one, one_mul]
  by_cases hxB : x ∈ B'
  · have h2 : ∀ x ∈ closure W.carrier \ N, x ∈ B' →
        ∀ᶠ y in 𝓝[closure W.carrier \ N] x, ψ₂ (q x) (q y) = 1 := fun x hx hxB =>
      ((hqc x hx.1).mono_left (nhdsWithin_mono x sdiff_subset)).eventually (h1 _ (hqB x hx.1 hxB))
    filter_upwards [h2 x hx hxB, eventually_eventually_nhdsWithin.2 (h2 x hx hxB), hβ₂.2 x hx,
      mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds hxB), self_mem_nhdsWithin] with y h3 h4 h5 h6 h7
    filter_upwards [h4, h5, h2 y h7 h6] with z h8 h9 h10
    rw [h3, h8, h9, h10, map_mul, one_mul, one_mul, one_mul]
  · have hxB : x ∉ ψ.symm '' closedBall (0 : E3) 128 := fun h => hxB (H.subset (h128 h))
    filter_upwards [hc₂.2 x hx, mem_nhdsWithin_of_mem_nhds
      ((isClosed_symm_image hψ.closedBall_subset).isOpen_compl.mem_nhds hxB)] with y h3 h4
    filter_upwards [h3] with z h5
    rw [h5, (hβ1 x hxB _).1, (hβ1 x hxB _).1, (hβ1 y h4 _).1, map_one, mul_one, mul_one, mul_one]

/-- **Extension over the discs of a tower** is extension over the last side without the set. -/
theorem IsTower.extends_iff (ht : R.IsTower N U t)
    (hN : frontier U.carrier ∩ N = {X.basepoint})
    (hU : ∀ φ : R.surface U → R.surface U → G, (R.surface U).IsCocycle φ → R.ExtendsOff N U φ)
    {φ : R.surface V → R.surface V → G} (hφ : (R.surface V).IsCocycle φ) :
    t.Extends φ ↔ R.ExtendsOff N V φ := by
  induction ht with
  | refl => exact ⟨fun _ => hU φ hφ, fun _ => trivial⟩
  | @bend V W ψ t ht hψ hw hψN K e h hc he hh ih =>
    have hV := ht.incl_mem_iff hN
    have hW := (ht.bend hψ hw hψN hc he hh).incl_mem_iff hN
    constructor
    · rintro ⟨φ', u, hφ', hu, h'⟩
      exact .of_old hψ hψN hc hh hW hV hφ hu ((ih (hφ'.comp h)).1 h')
    · intro h'
      obtain ⟨φ', u, hφ', hu, h'⟩ := h'.exists_old hψ hψN hc hh hW hV
      exact ⟨φ', u, hφ', hu, (ih (hφ'.comp h)).2 h'⟩

end SideReading

end FurtherProofs.FloerNaturality

end
