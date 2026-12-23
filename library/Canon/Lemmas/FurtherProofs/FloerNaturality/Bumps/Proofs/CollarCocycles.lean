/-
Towers of surfaces over the holonomy of a local cocycle of a collar.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BallGauges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.SideExtension

/-!
# Local cocycles of the collar of a core

A side whose core stays fixed is moved by bends off the core.  A local cocycle of the part of the
first side outside the core is carried to the later sides, and its holonomy on their boundaries is
that which the tower of the bends carries along.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCollarCocycle`: the cocycles that are carried along.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.IsTower.isOver`: the tower lies over the holonomy.
* `FurtherProofs.FloerNaturality.SideReading.IsTower.exists_isCollarCocycle`: existence.
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Canon FloerAnalysis IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Holonomy

variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]
  {φ : X → X → G}

/-- The holonomy of the image of a cocycle under a homomorphism. -/
theorem holonomy_map_hom (hφ : IsLocalCocycle φ) (f : G →* H) (x : X) :
    (isLocalCocycle_map hφ f).holonomy x = f.comp (hφ.holonomy x) := by
  refine MonoidHom.ext fun l => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows p.continuous (1 : G)
  rw [MonoidHom.comp_apply, hφ.holonomy_eq_of_follows hν, map_mul, map_inv]
  exact (isLocalCocycle_map hφ f).holonomy_eq_of_follows (ν := fun t => f (ν t)) fun t =>
    (hν t).mono fun s hs => (congrArg f hs).trans (map_mul f _ _)

/-- A change by a potential that is `1` at the base point does not change the holonomy. -/
theorem holonomy_eq_of_gauge {ψ : X → X → G} (hφ : IsLocalCocycle φ) (hψ : IsLocalCocycle ψ)
    {u : X → G} {x : X} (hx : u x = 1)
    (h : ∀ y, ∀ᶠ z in 𝓝 y, φ y z = u y * ψ y z * (u z)⁻¹) : hφ.holonomy x = hψ.holonomy x := by
  refine MonoidHom.ext fun l => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  obtain ⟨ν, hν, -⟩ := hψ.exists_follows p.continuous (1 : G)
  rw [hψ.holonomy_eq_of_follows hν, hφ.holonomy_eq_of_follows (ν := fun t => u (p t) * ν t)]
  · simp [hx]
  · intro t
    filter_upwards [hν t, (p.continuous.tendsto t).eventually (h (p t))] with s h1 h2
    rw [smul_eq_mul] at h1
    rw [h1, h2, smul_eq_mul]
    group

/-- The holonomy of a cocycle pulled back along a continuous map. -/
theorem holonomy_comp_mapOfEq (hφ : IsLocalCocycle φ) {f : C(Y, X)} {y : Y} {x : X} (h : f y = x)
    (hf : IsLocalCocycle fun a b => φ (f a) (f b)) :
    (hφ.holonomy x).comp (FundamentalGroup.mapOfEq f h) = hf.holonomy y := by
  subst h
  refine MonoidHom.ext fun l => ?_
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  exact (congrArg (hφ.holonomy (f y)) (FundamentalGroup.mapOfEq_apply f rfl (.mk p))).trans
    (holonomy_map hφ f.continuous p)

/-- The holonomy of a cocycle pulled back along a diffeomorphism. -/
theorem holonomy_comp_loops {F F' : BasedSurface} {φ : F → F → G} {φ' : F' → F' → G}
    (hφ : IsLocalCocycle φ) (hφ' : IsLocalCocycle φ') (g : Diffeo F F')
    (h : ∀ x y, φ' (g x) (g y) = φ x y) :
    (hφ'.holonomy F'.point).comp g.loops = hφ.holonomy F.point := by
  obtain rfl : (fun x y => φ' (g x) (g y)) = φ := funext₂ h
  exact holonomy_comp_mapOfEq hφ' g.map_point hφ

end Holonomy

/-- A local cocycle of the part of `A` in `V` which is `χ` on `L` up to a potential that is `1` at
`w`, and whose image under `κ` extends to `A` up to a potential. -/
structure IsCollarCocycle {M G H : Type*} [TopologicalSpace M] [Group G] [Group H]
    (χ : M → M → G) (κ : G →* H) (A L : Set M) (w : M) (V : Set M) (φ : M → M → G) : Prop where
  isCocycleOn : IsCocycleOn φ (V ∩ A)
  exists_gauge : ∃ u : M → G, u w = 1 ∧ ∀ x ∈ L, ∀ᶠ y in 𝓝[L] x, φ x y = u x * χ x y * (u y)⁻¹
  exists_extension : ∃ (θ : M → M → H) (v : M → H), IsCocycleOn θ A ∧
    ∀ x ∈ V ∩ A, ∀ᶠ y in 𝓝[V ∩ A] x, κ (φ x y) = v x * θ x y * (v y)⁻¹

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {U V W : BasedSide X} {N : Set X.carrier} {G H : Type} [Group G] [Group H]
  {χ φ : X.carrier → X.carrier → G} {κ : G →* H} {A L : Set X.carrier}
  {ψ : OpenPartialHomeomorph X.carrier E3}

/-- Maps that move points in a ball only carry such cocycles along. -/
theorem IsCollarCocycle.comp_ballMap {V W : Set X.carrier}
    (hφ : IsCollarCocycle χ κ A L X.basepoint V φ) {r : ℝ} (hr : closedBall 0 r ⊆ ψ.target)
    (hA : ψ.symm '' ball 0 r ⊆ A) (hL : Disjoint L (ψ.symm '' ball 0 r))
    {f : X.carrier → X.carrier} (hf : IsBallMap f W V (ψ.symm '' ball 0 r)) :
    IsCollarCocycle χ κ A L X.basepoint W fun x y => φ (f x) (f y) := by
  obtain ⟨h1, ⟨u, hu, hu'⟩, θ, v, hθ, hv⟩ := hφ
  have hfA : MapsTo f (W ∩ A) (V ∩ A) := fun x hx => by
    refine ⟨hf.mapsTo hx.1, ?_⟩
    by_cases hxB : x ∈ ψ.symm '' ball 0 r
    · exact hA (hf.mapsTo_ball ⟨hx.1, hxB⟩)
    · rw [hf.eq_self x hxB]
      exact hx.2
  have hfc : ContinuousOn f (W ∩ A) := hf.continuousOn.mono inter_subset_left
  have hfL : ∀ x ∈ L, f x = x := fun x hx => hf.eq_self x (disjoint_left.1 hL hx)
  have hf' : IsBallMap f (W ∩ A) (V ∩ A) (ψ.symm '' ball 0 r) :=
    ⟨hfc, hfA, hf.eq_self, fun x hx => hf.mapsTo_ball ⟨hx.1.1, hx.2⟩⟩
  obtain ⟨w, hw⟩ := hf'.exists_gauge hr inter_subset_right hA hθ
  refine ⟨h1.comap hfc hfA, ⟨u, hu, fun x hx => ?_⟩, θ, fun x => v (f x) * w x, hθ, fun x hx => ?_⟩
  · filter_upwards [hu' x hx, self_mem_nhdsWithin] with y hy hyL
    rw [hfL x hx, hfL y hyL, hy]
  · filter_upwards [((hfc x hx).tendsto_nhdsWithin hfA).eventually (hv _ (hfA hx)), hw x hx] with y
      h2 h3
    rw [h2, h3]
    group

/-- Homeomorphisms that keep `A` and fix the points of `L` carry such cocycles along. -/
theorem IsCollarCocycle.comp_continuous {V W : Set X.carrier} {w : X.carrier}
    (hφ : IsCollarCocycle χ κ A L w V φ) {d : X.carrier → X.carrier} (hd : Continuous d)
    (hW : MapsTo d W V) (hA : MapsTo d A A) (hL : ∀ x ∈ L, d x = x) :
    IsCollarCocycle χ κ A L w W fun x y => φ (d x) (d y) := by
  obtain ⟨h1, ⟨u, hu, hu'⟩, θ, v, hθ, hv⟩ := hφ
  have hdA : MapsTo d (W ∩ A) (V ∩ A) := fun x hx => ⟨hW hx.1, hA hx.2⟩
  refine ⟨h1.comap hd.continuousOn hdA, ⟨u, hu, fun x hx => ?_⟩, fun x y => θ (d x) (d y),
    fun x => v (d x), hθ.comap hd.continuousOn hA, fun x hx =>
      (hd.continuousWithinAt.tendsto_nhdsWithin hdA).eventually (hv _ (hdA hx))⟩
  filter_upwards [hu' x hx, self_mem_nhdsWithin] with y hy hyL
  rw [hL x hx, hL y hyL, hy]

namespace SideReading

variable {R : SideReading S T} {t : Tower (R.surface U) (R.surface V)}
  {ι : FundamentalGroup (R.surface U) (R.surface U).point →* G}

/-- The boundary of a side of a tower lies in the collar. -/
theorem IsTower.incl_mem_inter (ht : R.IsTower N U t)
    (hN : frontier U.carrier ∩ N = {X.basepoint}) (hA : Nᶜ ⊆ A) (hw : X.basepoint ∈ A)
    (x : R.surface V) : R.incl V x ∈ closure V.carrier ∩ A := by
  refine ⟨R.incl_mem_closure x, ?_⟩
  by_cases hx : R.incl V x ∈ N
  · rw [(ht.incl_mem_iff hN x).1 hx, R.incl_point]
    exact hw
  · exact hA hx

/-- The ball of a chart off a set. -/
theorem image_ball_subset (hN : Disjoint ψ.source N) {r : ℝ} (hr : closedBall 0 r ⊆ ψ.target) :
    ψ.symm '' ball 0 r ⊆ Nᶜ := by
  rintro _ ⟨y, hy, rfl⟩
  exact disjoint_left.1 hN (ψ.map_target (hr (ball_subset_closedBall hy)))

/-- **One more handle.** A tower with the handle of a bend lies over the holonomy of such a cocycle
of the new side when the tower without it lies over that of a cocycle of the old side which is the
same off a ball of the chart. -/
theorem isOver_handle {F₀ : BasedSurface} {t : Tower F₀ (R.surface V)}
    {ι : FundamentalGroup F₀ F₀.point →* G} (hψ : IsBendIn ψ V.carrier W.carrier)
    (hw : X.basepoint ∉ ψ.source) (hA : ψ.source ⊆ A) {K : Cut (R.surface W)} {e : K.Dual}
    {d : Diffeo (R.surface V) K.base}
    (hc : BoundsIn (R.incl W) K.curve (closure W.carrier ∩ ψ.symm '' closedBall 0 128))
    (he : BoundsIn (R.incl W) e.curve (W.carrierᶜ ∩ ψ.symm '' closedBall 0 128))
    (hh : ∀ x y, R.incl V x = R.incl W y → R.incl V x ∉ ψ.symm '' closedBall 0 128 →
      d x = K.cap.toFun y) (hVA : ∀ x, R.incl V x ∈ closure V.carrier ∩ A)
    (hWA : ∀ x, R.incl W x ∈ closure W.carrier ∩ A) {r : ℝ} (hr : 128 < r)
    (hrt : closedBall 0 r ⊆ ψ.target) {φ' : X.carrier → X.carrier → G}
    (hφ : IsCollarCocycle χ κ A L X.basepoint (closure W.carrier) φ)
    (hφ' : IsCocycleOn φ' (closure V.carrier ∩ A))
    (heq : ∀ x ∉ ψ.symm '' ball 0 r, ∀ y ∉ ψ.symm '' ball 0 r, φ' x y = φ x y)
    (h : IsLocalCocycle fun x y => φ (R.incl W x) (R.incl W y))
    (h' : IsLocalCocycle fun x y => φ' (R.incl V x) (R.incl V y))
    (ht : t.IsOver ι κ (h'.holonomy (R.surface V).point)) :
    (Tower.handle K e (.move d t)).IsOver ι κ (h.holonomy (R.surface W).point) := by
  obtain ⟨r', hrr', hr't⟩ := exists_lt_closedBall_subset ψ.open_target hrt
  have H := R.isBendPair hψ hc hh hr.le hrr' hr't
  have hB : ∀ {s : ℝ} {S : Set E3}, closedBall 0 s ⊆ ψ.target → S ⊆ closedBall 0 s →
      ψ.symm '' S ⊆ A := by
    rintro s S hs hS _ ⟨y, hy, rfl⟩
    exact hA (ψ.map_target (hs (hS hy)))
  have h2 := hφ'.isLocalCocycle_comp (g := fun a => R.incl V (d.symm a)) ((R.incl V).continuous.comp
    d.symm.toDiffeomorph.continuous) fun a => hVA _
  have hcφ := hc.killed (hφ.isCocycleOn.mono fun x hx => ⟨hx.1, hB hψ.closedBall_subset subset_rfl
    hx.2⟩)
  refine ⟨h2.holonomy K.base.point, ?_, ⟨fun q q' hq hq' => ?_, bounds_ker_holonomy h hcφ⟩, ?_⟩
  · have h5 : ∀ x, d.symm (d x) = x := d.toDiffeomorph.symm_apply_apply
    show t.IsOver ι κ ((h2.holonomy K.base.point).comp d.loops)
    rwa [holonomy_comp_loops h' h2 d fun x y => by rw [h5, h5]]
  · obtain ⟨u, hu, hu'⟩ := H.exists_gauge (A := A) (V := closure V.carrier) (φ := φ) (φ' := φ')
      (hB hr't ball_subset_closedBall) R.incl_mem_closure
      (hφ.isCocycleOn.comap (R.incl W).continuous.continuousOn fun x _ => hWA x) hcφ
      (killed_closure_of_isBendIn hψ hr't (hφ'.mono fun x hx =>
        ⟨hx.1, hB hr't ball_subset_closedBall hx.2⟩))
      fun x hx y hy => heq x (fun h => hx (image_mono ball_subset_closedBall h)) y fun h =>
        hy (image_mono ball_subset_closedBall h)
    have hu1 : u (R.surface W).point = 1 := hu _ fun ⟨y, hy, e⟩ => hw (by
      rw [← R.incl_point W, ← e]
      exact ψ.map_target (hrt hy))
    obtain ⟨ν, hν, -⟩ := h2.exists_follows q'.continuous (1 : G)
    refine (h.holonomy_eq_of_follows (c := q) (ν := fun t => u (q t) * ν t) fun t => ?_).trans
      (Eq.trans ?_ (h2.holonomy_eq_of_follows hν).symm)
    · filter_upwards [hν t, (q.continuous.tendsto t).eventually (hu' (q t) (hq t) (hWA _).2)] with
        s h3 h4
      rw [smul_eq_mul] at h3
      rw [h3, h4, smul_eq_mul, hq', hq']
      group
    · simp [hu1]
  · obtain ⟨θ, v, hθ, hv⟩ := hφ.exists_extension
    obtain ⟨n, hn⟩ := he.killed (hθ.mono fun x hx => hB hψ.closedBall_subset subset_rfl hx.2)
    rw [← holonomy_map_hom]
    refine bounds_ker_holonomy _ ⟨fun x => v (R.incl W x) * n x, fun x hx => ?_⟩
    have h3 : Tendsto (R.incl W) (𝓝 x) (𝓝[closure W.carrier ∩ A] (R.incl W x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(R.incl W).continuous.tendsto x, .of_forall hWA⟩
    filter_upwards [hn x hx, nhdsWithin_le_nhds (h3.eventually (hv _ (hWA x)))] with y h4 h5
    rw [h4, h5]
    group

/-- **A tower lies over the holonomy** of every such cocycle of its last side. -/
theorem IsTower.isOver (ht : R.IsTower N U t) (hN : frontier U.carrier ∩ N = {X.basepoint})
    (hA : Nᶜ ⊆ A) (hw : X.basepoint ∈ A) (hL : L ⊆ N)
    (hU : ∀ φ, IsCollarCocycle χ κ A L X.basepoint (closure U.carrier) φ →
      ∀ h : IsLocalCocycle fun x y => φ (R.incl U x) (R.incl U y),
        h.holonomy (R.surface U).point = ι)
    (hφ : IsCollarCocycle χ κ A L X.basepoint (closure V.carrier) φ)
    (h : IsLocalCocycle fun x y => φ (R.incl V x) (R.incl V y)) :
    t.IsOver ι κ (h.holonomy (R.surface V).point) := by
  induction ht generalizing φ with
  | refl => exact hU φ hφ h
  | @bend V W ψ t ht hψ hwψ hψN K e d hc he hh ih =>
    obtain ⟨r, hr, hrt⟩ := exists_lt_closedBall_subset ψ.open_target hψ.closedBall_subset
    obtain ⟨p, -, hp, -⟩ := exists_isBallMap hψ hr hrt
    have hB := image_ball_subset hψN hrt
    have hφ' := hφ.comp_ballMap hrt (hB.trans hA)
      (disjoint_left.2 fun x hx hxB => hB hxB (hL hx)) hp
    have hVA := ht.incl_mem_inter hN hA hw
    have h1 := hφ'.isCocycleOn.isLocalCocycle_comp (R.incl V).continuous hVA
    exact isOver_handle hψ hwψ (hψN.subset_compl_right.trans hA) hc he hh hVA
      ((ht.bend hψ hwψ hψN hc he hh).incl_mem_inter hN hA hw) hr hrt hφ hφ'.isCocycleOn
      (fun x hx y hy => by rw [hp.eq_self x hx, hp.eq_self y hy]) h h1 (ih hφ' h1)

/-- **Such cocycles are carried along a tower**, which lies over their holonomy. -/
theorem IsTower.exists_isCollarCocycle (ht : R.IsTower N U t)
    (hN : frontier U.carrier ∩ N = {X.basepoint}) (hA : Nᶜ ⊆ A) (hw : X.basepoint ∈ A) (hL : L ⊆ N)
    (hφ : IsCollarCocycle χ κ A L X.basepoint (closure U.carrier) φ)
    (h : IsLocalCocycle fun x y => φ (R.incl U x) (R.incl U y)) :
    ∃ φ', IsCollarCocycle χ κ A L X.basepoint (closure V.carrier) φ' ∧
      ∀ h' : IsLocalCocycle fun x y => φ' (R.incl V x) (R.incl V y),
        t.IsOver (h.holonomy (R.surface U).point) κ (h'.holonomy (R.surface V).point) := by
  induction ht with
  | refl => exact ⟨φ, hφ, fun _ => rfl⟩
  | @bend V W ψ t ht hψ hwψ hψN K e d hc he hh ih =>
    obtain ⟨φ', hφ', hφt⟩ := ih
    obtain ⟨r, hr, hrt⟩ := exists_lt_closedBall_subset ψ.open_target hψ.closedBall_subset
    obtain ⟨-, q, -, hq⟩ := exists_isBallMap hψ hr hrt
    have hB := image_ball_subset hψN hrt
    have hφ'' := hφ'.comp_ballMap hrt (hB.trans hA)
      (disjoint_left.2 fun x hx hxB => hB hxB (hL hx)) hq
    have hVA := ht.incl_mem_inter hN hA hw
    exact ⟨_, hφ'', fun h' => isOver_handle hψ hwψ (hψN.subset_compl_right.trans hA) hc he hh hVA
      ((ht.bend hψ hwψ hψN hc he hh).incl_mem_inter hN hA hw) hr hrt hφ'' hφ'.isCocycleOn
      (fun x hx y hy => by rw [hq.eq_self x hx, hq.eq_self y hy]) h'
      (hφ'.isCocycleOn.isLocalCocycle_comp (R.incl V).continuous hVA) (hφt _)⟩

end SideReading

end FurtherProofs.FloerNaturality

end
