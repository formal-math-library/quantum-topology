/-
Two closures of one genus of a knot differ by a regluing that keeps the capped Seifert surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.MatchedRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OneGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TraceHomotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueConnected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.StraightGrading
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.FixedLevel

/-!
# Regluing the closures of a knot

Two closures of a knot of one genus match, so they differ by a regluing along the surface of the
closure.  The gluing map keeps the trace of the capped Seifert surface up to homotopy, hence it is
isotopic to one that keeps it exactly and fixes finitely many given points.

## Main definition

* `InstantonKnot.IsKnotRegluing`: the regluing.

## Main results

* `InstantonKnot.IsReglued.apply_trace`: the gluing map keeps the trace up to homotopy.
* `InstantonKnot.exists_isUnit_degree_trace`: the trace turns once along a curve.
* `InstantonKnot.IsMatching.exists_isKnotRegluing`: matched closures differ by such a regluing.
-/

open scoped Manifold ContDiff
open Set Topology Function Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- The closure `G'` of a knot is the closure `G` cut along its surface and glued again after the
diffeomorphism `f` of the surface.  The map `θ` is dual to the capped Seifert surface, on both
sides of the gluing, and it is the map `e` on all levels of the collar `u`.  The gluing map keeps
`e`, and it fixes the points of a regular connected fibre of `e` and those in which the curve `w`
crosses the surface. -/
structure IsKnotRegluing (G G' : KnotClosure K oZ) (w : Set G.Y) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → G.Y) (v : S × ℝ → G'.Y)
    (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (Ψ : G.Y ≃ G'.Y) (θ : G.Y → ℂ) (e : S → ℂ) : Prop
    extends IsSmoothlyReglued G.orientation G'.orientation u v f Ψ where
  preserves_collar : (oS.prod Manifold3.realLine).Preserves G.orientation u
  preserves : oS.Preserves oS f
  isDual : IsDual G.closure.dual u
  sameClassOn_dual : ∀ η, IsDual η v → SameClassOn univ G'.closure.dual η
  isCircleMap : IsCircleMap θ
  sameClassOn_source : SameClassOn univ G.cappedDual θ
  sameClassOn_target : SameClassOn univ G'.cappedDual (θ ∘ Ψ.symm)
  apply_collar : ∀ p t, θ (u (p, t)) = e p
  apply_gluing : ∀ p, e (f p) = e p
  isConnected : IsConnected {p | e p = 1}
  regular : ∀ p, e p = 1 → f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0
  mem_curve_iff : ∀ p t, u (p, t) ∈ w ↔ u (p, 0) ∈ w
  curve : ∀ p, u (p, 0) ∈ w → f p = p ∧ e p ≠ 1
  /-- Loops in the surface of `G'` are homotopic to loops in the middle of the collar. -/
  toFun_circleLoop : ∀ (ρ : PathTransport G'.Y ℤˣ) (j : C(S, G'.Y)), (∀ p, j p = v (p, 0)) →
    (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (j.comp c)) = 1) →
      ∀ c : C(Circle, G'.Y), range c ⊆ G'.closure.surface →
        ρ.toFun (FundamentalGroup.circleLoop c) = 1

/-- The trace of the second surface is smooth. -/
theorem IsKnotRegluing.contMDiff {G G' : KnotClosure K oZ} {w : Set G.Y} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {oS : Manifold.Orientation (𝓡 2) S} {u : S × ℝ → G.Y} {v : S × ℝ → G'.Y}
    {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {Ψ : G.Y ≃ G'.Y} {θ : G.Y → ℂ} {e : S → ℂ}
    (h : IsKnotRegluing G G' w oS u v f Ψ θ e) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e :=
  (h.isCircleMap.contMDiff.comp (h.isLocalDiffeomorph_source.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const))).congr fun p => (h.apply_collar p 0).symm

variable [T2Space Z] [Fact (∃ F, Knot.IsSeifertSurface K F)]

/-- The map dual to a capped Seifert surface turns once along the upper edge of every annulus. -/
theorem isUnit_degree_edge (G : KnotClosure K oZ) (i : Fin G.sutures.numAnnuli)
    {E : C(Circle, Circle)}
    (hE : ∀ z, (E z : ℂ) = G.cappedDual (G.closure.inclM (G.sutures.collar i (z, 1)))) :
    IsUnit (Circle.degree E) := by
  have hc := isCircleMap_cappedDual G
  have hi : Continuous (G.sutures.collar i) := (G.sutures.collar i).contMDiff.continuous
  let F : C(unitInterval × Circle, Circle) :=
    ⟨fun x => ⟨G.cappedDual (G.closure.inclM (G.sutures.collar i (x.2, (x.1 : ℝ)))),
      mem_sphere_zero_iff_norm.2 (hc.norm_eq_one _)⟩,
      (hc.contMDiff.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h1 : (F.comp ⟨fun z => (0, z), by fun_prop⟩).Homotopic E :=
    ⟨⟨F, fun _ => rfl, fun z => Circle.ext (hE z).symm⟩⟩
  rw [← Circle.degree_eq_of_homotopic h1]
  exact isUnit_degree_suture G i fun z => rfl

/-- The map dual to a capped Seifert surface turns once along a curve in the surface of the
closure. -/
theorem exists_isUnit_degree_trace (G : KnotClosure K oZ) {S : Type*} [TopologicalSpace S]
    {s : S → G.Y} (hs : IsEmbedding s) (hr : range s = G.closure.surface) :
    ∃ (E : C(Circle, Circle)) (j : C(Circle, S)), IsUnit (Circle.degree E) ∧
      ∀ z, (E z : ℂ) = G.cappedDual (s (j z)) := by
  obtain ⟨-, -, -, -, -, hn, -⟩ := id G.isKnotExterior
  let i : Fin G.sutures.numAnnuli := ⟨0, hn ▸ Nat.two_pos⟩
  have hc := isCircleMap_cappedDual G
  have hi : Continuous (G.sutures.collar i) := (G.sutures.collar i).contMDiff.continuous
  have h1 (z : Circle) : ∃ p, s p = G.closure.inclM (G.sutures.collar i (z, 1)) :=
    hr.superset (.inr ⟨(⟨1, by norm_num⟩, G.closure.edge i z), rfl, G.closure.glue i z _⟩)
  choose j hj using h1
  have hjc : Continuous j := hs.continuous_iff.2
    ((show Continuous fun z => G.closure.inclM (G.sutures.collar i (z, 1)) by fun_prop).congr
      fun z => (hj z).symm)
  exact ⟨⟨fun z => ⟨G.cappedDual (s (j z)), mem_sphere_zero_iff_norm.2 (hc.norm_eq_one _)⟩,
    (hc.contMDiff.continuous.comp (hs.continuous.comp hjc)).subtype_mk _⟩, ⟨j, hjc⟩,
    isUnit_degree_edge G i fun z => congrArg G.cappedDual (hj z), fun _ => rfl⟩

/-- **The gluing map keeps the trace up to homotopy.**  Let two maps `c` and `c'` differ under the
regluing by the exponential of `n`, and let `n'` continue `n` to the middle of the collar from
above.  Then the trace of `c` on the middle and its composition with the gluing map differ by the
exponential of a continuous function. -/
theorem IsReglued.apply_trace {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] {u : S × ℝ → X} {v : S × ℝ → Y} {φ : S ≃ₜ S} {Ψ : X ≃ Y}
    (h : IsReglued u v φ Ψ) {c : X → ℂ} (hc : Continuous c) {c' : Y → ℂ} (hc' : Continuous c')
    {n : X → ℝ} (hn : ∀ y, c' (Ψ y) = c y * Complex.exp (n y * .I)) {n' : S × ℝ → ℝ}
    (hn' : ContinuousOn n' {x | 0 ≤ x.2}) (hnn' : ∀ p, ∀ t > 0, n (u (p, t)) = n' (p, t)) (p : S) :
    c (u (φ p, 0)) = c (u (p, 0)) * Complex.exp ((n' (p, 0) - n (u (φ p, 0)) : ℝ) * .I) := by
  have h1 : c' (v (φ p, 0)) = c (u (p, 0)) * Complex.exp (n' (p, 0) * .I) := by
    have h2 : Continuous fun t : ℝ => c' (v (φ p, t)) :=
      hc'.comp (h.isOpenEmbedding_target.continuous.comp (by fun_prop))
    have h3 : Continuous fun t : ℝ => c (u (p, t)) :=
      hc.comp (h.isOpenEmbedding_source.continuous.comp (by fun_prop))
    have h4 : ContinuousWithinAt (fun t : ℝ => n' (p, t)) (Ici 0) 0 :=
      (hn' (p, 0) (le_refl (0 : ℝ))).comp (f := fun t : ℝ => (p, t)) (by fun_prop) fun t ht => ht
    have h5 : ContinuousWithinAt (fun t : ℝ => c (u (p, t)) * Complex.exp (n' (p, t) * .I))
        (Ici 0) 0 :=
      h3.continuousWithinAt.mul ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        h4).mul continuousWithinAt_const).cexp
    refine tendsto_nhds_unique (h2.continuousWithinAt (s := Ioi 0) (x := 0))
      (Filter.Tendsto.congr' ?_ (h5.mono Ioi_subset_Ici_self))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have := hn (u (p, t))
    rw [h.apply_of_pos p t ht, hnn' p t ht] at this
    exact this.symm
  have h2 := hn (u (φ p, 0))
  rw [h.apply_of_nonpos (φ p) 0 le_rfl, h1] at h2
  refine mul_right_cancel₀ (Complex.exp_ne_zero (n (u (φ p, 0)) * .I)) (h2.symm.trans ?_)
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  exact congrArg (fun t : ℝ => c (u (p, 0)) * Complex.exp (t * .I)) (sub_add_cancel _ _).symm

/-- **Matched closures of a knot differ by a regluing** that keeps the capped Seifert surface.  Near
a given compact set inside the exterior it is the matching. -/
theorem IsMatching.exists_isKnotRegluing {G G' : KnotClosure K oZ} [ConnectedSpace G.Y]
    [ConnectedSpace G'.Y] {A : C(unitInterval, G.closure.T)} {μ : G.M ≃ₜ G'.M}
    {e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli} {r : Fin G.sutures.numAnnuli → Circle}
    {τ : G.closure.T ≃ₜ G'.closure.T} {l : C(G.M, ℝ)} {m : C(Icc (-1 : ℝ) 1 × G.closure.T, ℝ)}
    (hm : IsMatching G G' A μ e r τ l m) {w : Set G.Y}
    (hw : IsTransverseCurve (𝓡 3) G.closure.dual w) (hwf : (w ∩ G.closure.surface).Finite)
    {P : Set G.M} (hP : IsCompact P) (hPM : P ⊆ (𝓡∂ 3).interior G.M) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → G.Y) (v : S × ℝ → G'.Y)
      (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (Ψ : G.Y ≃ G'.Y) (θ : G.Y → ℂ) (e : S → ℂ),
      IsKnotRegluing G G' w oS u v f Ψ θ e ∧
        ∀ᶠ x in 𝓝ˢ P, Ψ (G.closure.inclM x) = G'.closure.inclM (μ x) := by
  have hb := meets_annuli_of_isKnotExterior G.isKnotExterior
  have hc : {y | G.closure.dual y = 1} = G.closure.surface := Set.ext G.closure.dual_eq_one
  have hcap := isCircleMap_cappedDual G
  have hcap' := isCircleMap_cappedDual G'
  obtain ⟨-, -, -, -, -, hn, -⟩ := id G.isKnotExterior
  let i : Fin G.sutures.numAnnuli := ⟨0, hn ▸ Nat.two_pos⟩
  have : Nonempty G.M := ⟨G.sutures.collar i (1, 0)⟩
  obtain ⟨x₀, hx₀⟩ := ((𝓡∂ 3).dense_interior (M := G.M)).nonempty
  have hμM (x : G.M) (hx : x ∈ (𝓡∂ 3).interior G.M) : μ x ∈ (𝓡∂ 3).interior G'.M :=
    (Brouwer.image_interior_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) μ).subset ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hPC, hCM⟩ := exists_compact_between (hP.insert x₀)
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := G.M) (n := ∞) (by simp))
    (insert_subset hx₀ hPM)
  -- the collar
  obtain ⟨S, _, _, _, _, _, _, oS, u₀, Q, hs₀, hu₀, hd₀, ho₀, hQ₀, hCu⟩ :=
    exists_adaptedCollar G.orientation ⟨G.closure.contMDiff_dual, G.closure.norm_dual⟩
      G.closure.dual_regular (hc ▸ G.closure.isConnected_surface hb) hw
      (hC.image G.closure.inclM.continuous).isClosed (by
        rintro _ ⟨x, hx, rfl⟩
        exact dual_inclM_ne_one G.closure (hCM hx))
  obtain ⟨g, hS, hgC⟩ := exists_isOfType_of_isDual oS G.closure hu₀ hd₀
  have hg0 : 0 < g := by
    have := G.genus_pos
    omega
  obtain ⟨a, ha0, ha1, hu, hs, ho, hda⟩ := exists_thin hu₀ hs₀ ho₀
  let u : S × ℝ → G.Y := fun x => u₀ (x.1, a x.2)
  have hd : IsDual G.closure.dual u := hda _ hd₀
  have hQ : ∀ p t, u (p, t) ∈ w ↔ p ∈ Q := fun p t =>
    (Set.ext_iff.1 hQ₀ (p, a t)).trans (by simp)
  have hQf : Q.Finite := (hwf.preimage
    (hu.injective.comp (Prod.mk_left_injective (0 : ℝ))).injOn).subset fun p hp =>
      ⟨(hQ p 0).2 hp, hc ▸ (hd.eq_one_iff _).2 ⟨p, rfl⟩⟩
  obtain ⟨v, φ, Ψ, n, n', ⟨hr, hφ, hdv⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8, h9⟩ :=
    hm.exists_isReglued oS hu hd
  have hv := hr.isOpenEmbedding_target
  -- the trace of the capped surface
  have hmid {X : Type} [TopologicalSpace X] {f : S × ℝ → X} (hf : IsOpenEmbedding f) :
      IsEmbedding fun p => f (p, 0) := hf.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hN : Continuous fun p => n (u (p, 0)) :=
    h7.comp_continuous (by fun_prop) fun p => le_rfl (a := (0 : ℝ))
  have hN' : Continuous fun p => n' (p, 0) :=
    h8.comp_continuous (by fun_prop) fun p => le_rfl (a := (0 : ℝ))
  obtain ⟨k, ρ, L, B, hk, hkr, hL0, hL1, hLB⟩ := hm.exists_trace (s := fun p => u (p, 0)) (hmid hu)
    (Set.ext fun y => (hd.eq_one_iff y).symm.trans (G.closure.dual_eq_one y))
    (s' := fun p => v (p, 0)) (hmid hv)
    (Set.ext fun y => (hdv.eq_one_iff y).symm.trans (G'.closure.dual_eq_one y)) φ
    (N := fun p => n (u (p, 0))) (N' := fun p => n' (p, 0)) hN
    (fun p x hx hxp => by
      obtain ⟨h10, h11⟩ := h1 x (disjoint_left.1 G.sutures.disjoint_rPlus_rMinus hx)
      rw [hxp, hr.apply_of_nonpos p 0 le_rfl] at h10
      exact ⟨h10.symm, hxp ▸ h11⟩)
    (fun p q hq hqp => by
      obtain ⟨h10, h11⟩ := h2 q (by rw [hq]; norm_num)
      rw [hqp, hr.apply_of_nonpos p 0 le_rfl] at h10
      exact ⟨h10.symm, hqp ▸ h11⟩)
    (fun p x hx hxp => h3 x hx p hxp) (fun p q hq hqp => h4 q hq p hqp)
  -- the gluing map keeps the trace
  have hcap0 : Continuous fun p => G.cappedDual (u (p, 0)) :=
    hcap.contMDiff.continuous.comp (hmid hu).continuous
  let ν : C(S, ℝ) := ⟨fun p => n' (p, 0) - n (u (φ p, 0)), hN'.sub (hN.comp φ.continuous)⟩
  have hν : ∀ p, G.cappedDual (u (φ p, 0)) =
      G.cappedDual (u (p, 0)) * Complex.exp (ν p * .I) :=
    hr.apply_trace hcap.contMDiff.continuous hcap'.contMDiff.continuous h5 h8 h9
  obtain ⟨E, j, hE, hj⟩ := exists_isUnit_degree_trace G (hmid hu)
    (Set.ext fun y => (hd.eq_one_iff y).symm.trans (G.closure.dual_eq_one y))
  have hnull : ¬∃ θ : C(S, ℝ), ∀ p, G.cappedDual (u (p, 0)) = Complex.exp (θ p * .I) := by
    rintro ⟨θ, hθ⟩
    have h10 : Circle.degree (.const _ 1) = Circle.degree E := sameClassOn_circle_iff.1
      ⟨θ ∘ j, (θ.continuous.comp j.continuous).continuousOn, fun z _ =>
        (hj z).trans ((hθ _).trans (one_mul _).symm)⟩
    rw [← h10, Circle.degree_const] at hE
    exact not_isUnit_zero hE
  obtain ⟨f, H, e', κ, W, hf, hfP, hH0, hH1, hH, he, heκ, hef, hec, hes, heH, hW1, hW0⟩ :=
    exists_isotopy_fixed_level hg0 ⟨oS, hS⟩ hφ hQf hcap0 (fun p => hcap.norm_eq_one _)
      hnull hk (fun p => (Set.ext_iff.1 hkr p).symm) hν (fun z => (hL0 z).1)
      (fun z => (hL1 z).1) hLB (fun z => (hL0 z).2) (fun z => (hL1 z).2)
  -- the grading is made constant along the collar
  obtain ⟨q, hq, hq0, hqu⟩ := exists_isCircleMap_collar hs₀ hu₀ hcap he (κ := κ) fun p => by
    rw [heκ]
    simp only [u, ha0]
  have hqe : ∀ p t, G.cappedDual (u (p, t)) * Complex.exp (q (u (p, t)) * .I) = e' p := fun p t =>
    hqu p (a t) (abs_le.1 ((ha1 t).le.trans (by norm_num)))
  -- the smooth regluing
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  have hΨs : ∀ y ∈ G.closure.inclM '' (𝓡∂ 3).interior G.M,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ G.orientation.PreservesAt G'.orientation Ψ y := by
    rintro _ ⟨x, hx, rfl⟩
    exact contMDiffAt_and_preservesAt_of_comp G.closure G'.closure hx (hμM x hx)
      hm.contMDiff.contMDiffAt (hm.preserves x) fun x hx => (h1 x hx).1
  have hCU : G.closure.inclM '' C ⊆
      G.closure.inclM '' (𝓡∂ 3).interior G.M \ u '' (univ ×ˢ Icc 0 1) := fun y hy =>
    ⟨image_mono hCM hy, fun ⟨x, _, hx⟩ => disjoint_right.1 hCu hy ⟨_, hx⟩⟩
  obtain ⟨v', Ψ', F, h10, hF, hv0, hvH, hΨ', hΨC⟩ := hr.exists_isSmoothlyReglued hs ho hf hH0 hH1 hH
    ((isOpen_image_interior G.closure).sdiff hcl)
    ⟨_, hCU (mem_image_of_mem _ (interior_subset (hPC (mem_insert x₀ _))))⟩
    disjoint_sdiff_left (fun y hy => (hΨs y hy.1).1.contMDiffWithinAt) (fun y hy => (hΨs y hy.1).2)
    (hC.image G.closure.inclM.continuous).isClosed hCU
  have hcls : SameClassOn univ (G'.cappedDual ∘ F.symm)
      ((fun y => G.cappedDual y * Complex.exp (q y * .I)) ∘ Ψ'.symm) :=
    hr.sameClassOn h10.toIsReglued hcl hvH hΨ' hqe hef heH hW1 (l := fun y => n y - q y)
      (fun y hy => (h6 y hy).sub q.continuous.continuousAt)
      (h7.sub (q.continuous.comp hu.continuous).continuousOn)
      (l' := fun x => n' x - q (u x)) (h8.sub (q.continuous.comp hu.continuous).continuousOn)
      (fun p t ht => congrArg (· - q (u (p, t))) (h9 p t ht)) (fun p => by
        have h11 : ∀ p, q (u (p, 0)) = κ p := fun p => by simp only [u, ha0, hq0]
        rw [hW0, h11, h11]
        show n' (p, 0) - n (u (φ p, 0)) + κ (φ p) - κ p = _
        ring) fun y => by
          rw [h5, mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hdv' : IsDual (G'.closure.dual ∘ F.symm) v' := hdv.comp_symm hv hv0 fun p t => by
    obtain ⟨p', rfl⟩ := (hH (projIcc 0 1 zero_le_one t)).2 p
    exact ⟨_, hvH p' t⟩
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oS, u, v', f, Ψ', _, e', { h10 with
      preserves_collar := ho
      preserves := hf
      isDual := hd
      sameClassOn_dual := fun η hη => (SameClassOn.comp_symm_of_homotopic
        G'.closure.contMDiff_dual.continuous G'.closure.norm_dual hF).trans
          (hdv'.sameClassOn h10.isOpenEmbedding_target hη)
      isCircleMap := hq
      sameClassOn_source := ⟨q, q.continuous.continuousOn, fun _ _ => rfl⟩
      sameClassOn_target := (SameClassOn.comp_symm_of_homotopic hcap'.contMDiff.continuous
        hcap'.norm_eq_one hF).trans hcls
      apply_collar := hqe
      apply_gluing := hef
      isConnected := hec
      regular := fun p hp => (hes p hp).2
      mem_curve_iff := fun p t => (hQ p t).trans (hQ p 0).symm
      curve := fun p hp => ⟨hfP p ((hQ p 0).1 hp), fun h => (hes p h).1 ((hQ p 0).1 hp)⟩
      toFun_circleLoop := fun ρ j hj hρ c hc => toFun_circleLoop_eq_one hF hv
        (fun p => hv0 p 0 le_rfl) hj hρ fun z =>
          (hdv.eq_one_iff _).1 ((G'.closure.dual_eq_one _).2 (hc (mem_range_self z))) }, ?_⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 ((subset_insert _ _).trans hPC)] with x hx
  replace hx := interior_subset hx
  exact (hΨC (mem_image_of_mem _ hx)).trans (h1 x fun h =>
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (G.sutures.boundary_eq.superset (.inl (.inl (.inr h)))) (hCM hx)).1

end FurtherProofs.InstantonKnot
