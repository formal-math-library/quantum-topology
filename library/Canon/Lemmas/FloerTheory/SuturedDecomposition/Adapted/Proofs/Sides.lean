/-
The circles and the edges on the sides of a slab.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Cut

/-!
# The sides of a slab in a diagram

Let the field of a balanced diagram be that of a slab on it and its zeros be at two heights.  The
height rises along the fibre over a saddle of the slab, so the lower zeros in the slab are on the
side `-c` and the upper ones on the side `c`.  As the sides are invariant, the lower circles miss
the edge on the side `c` and the upper ones that on the side `-c`.  Near the closures of the edges
the fibre coordinate is a regular equation on the level.

## Main results

* `FarFloer.Sutured.mem_slab_of_curve`: invariance for the field of the diagram.
* `FarFloer.Sutured.zero_of_mem_slab`: the zeros in the slab and their heights.
* `FarFloer.Sutured.disjoint_lower_slabEdge`, `disjoint_upper_slabEdge`.
* `FarFloer.Sutured.exists_edgeEquation`: the equation of an edge near its closure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {D : BalancedDiagram γ} {α β : ℝ}

/-- Curves of the field of a diagram that is that of a slab on it keep the slab, its sides and
its inside. -/
theorem mem_slab_of_curve (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {cu : ℝ → M} {J : Set ℝ}
    (hJ : IsPreconnected J) (hcu : IsMIntegralCurveOn cu D.field J) {t : ℝ} (ht : t ∈ J)
    {P : Set ℝ} (hP : P = Icc (-c) c ∨ P = {c} ∨ P = {-c} ∨ P = Ioo (-c) c)
    (htP : cu t ∈ S.tube '' {p | p.2 ∈ P}) {r : ℝ} (hr : r ∈ J) :
    cu r ∈ S.tube '' {p | p.2 ∈ P} :=
  hs.invariant D.isGradientLike.1 heq (fun _ => 1) contMDiff_const cu J hJ
    (by simpa using hcu) t ht P hP htP r hr

/-- A point of the interior is on no edge of an annulus. -/
theorem notMem_edges_of_interior {q : M} (hq : q ∈ (𝓡∂ 3).interior M) : q ∉ γ.edges := by
  rw [← ModelWithCorners.compl_boundary] at hq
  rintro ⟨i, x, he | he⟩ <;> exact hq (he ▸ γ.collar_subset i (mem_range_self _))

/-- **The heights of the saddles of a slab.**  Along the fibre over a saddle the height rises, so
with two heights of zeros it is the lower one on the side `-c`. -/
theorem height_slab_zero (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {z : S.Surface} (hz : z ∈ Z) :
    D.height (S.tube (z, -c)) = α ∧ D.height (S.tube (z, c)) = β := by
  have hc := hs.pos
  obtain ⟨e, r, hb⟩ := hs.exists_box z hz
  have hzi := hb.source_subset hb.mem_source
  have hmem : ∀ {s : ℝ}, s ∈ Icc (-c) c → S.tube (z, s) ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} :=
    fun hs' => ⟨_, hs', rfl⟩
  have hzero : ∀ s, |s| = c → D.field (S.tube (z, s)) = 0 := fun s hsc => by
    have hm := hmem (abs_le.1 hsc.le)
    rw [heq _ hm]
    exact (hs.zero_iff _ (hs.mem_open hm)).2 ⟨z, hz, s, hsc, rfl⟩
  have hcont : ContinuousOn (fun s => D.height (S.tube (z, s))) (Icc (-c) c) :=
    (D.isGradientLike.2.1.continuous.comp
      (S.isDecomposingTube.1.continuous.comp (Continuous.prodMk_right z))).continuousOn
  have hmono : StrictMonoOn (fun s => D.height (S.tube (z, s))) (Icc (-c) c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun s hs' => ?_
    rw [interior_Icc] at hs'
    have hsI := Ioo_subset_Icc_self hs'
    have hsa : |s| ≤ 2 * c := (abs_le.2 hsI).trans (by linarith)
    have hF : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (z, t)) s
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const z s).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s)
    let u : EuclideanSpace ℝ (Fin 3) := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (z, s)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
    let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (S.tube (z, s))
    have hd : HasDerivAt (fun t => D.height (S.tube (z, t))) (F u) s := by
      have h1 := hasMFDerivAt_iff_hasFDerivAt.1
        (((D.isGradientLike.2.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
          (((S.isDecomposingTube.1 (z, s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hF))
      exact HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) h1
    rw [hd.deriv]
    -- the field there is a positive multiple of the vector along the fibre
    have hX : (show EuclideanSpace ℝ (Fin 2) from X z) = 0 :=
      hb.injective_mfderiv hb.mem_source (((hb.linear z hb.mem_source).trans
        (PiLp.ext fun i => by simp)).trans (map_zero _).symm)
    have hsp : 0 < Slab.speed c s :=
      div_pos (by nlinarith [hs'.1, hs'.2]) (by linarith)
    have hW : (show EuclideanSpace ℝ (Fin 3) from D.field (S.tube (z, s))) =
        Slab.speed c s • u := by
      rw [heq _ (hmem hsI), ← hs.field_eq (z, s) hsa]
      have hV : (show EuclideanSpace ℝ (Fin 2) × ℝ from V (z, s)) =
          Slab.speed c s • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
        refine (hb.field_eq z hb.mem_source s hsa).trans ?_
        rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
        exact Prod.ext hX rfl
      exact (congrArg (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (z, s)) hV).trans (map_smul _ _ _)
    have hne : D.field (S.tube (z, s)) ≠ 0 := fun h0 => by
      rw [heq _ (hmem hsI)] at h0
      obtain ⟨z', -, s', hs'c, he⟩ := (hs.zero_iff _ (hs.mem_open (hmem hsI))).1 h0
      have h2 := congrArg Prod.snd (S.isDecomposingTube.2.1.injective he)
      simp only at h2
      rw [h2] at hs'c
      exact (abs_lt.2 hs').ne hs'c
    have hpos := D.isGradientLike.2.2.2.2.2.2.2.1 (S.tube (z, s))
      (notMem_edges_of_interior (DecomposingSurface.tube_mem_interior hzi s)) hne
    have hpos' : 0 < F (Slab.speed c s • u) :=
      lt_of_lt_of_eq hpos (congrArg F hW)
    rw [map_smul, smul_eq_mul] at hpos'
    exact pos_of_mul_pos_right hpos' hsp.le
  have hlt := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (show -c < c by linarith)
  simp only at hlt
  rcases hlev _ (hzero (-c) (by rw [abs_neg, abs_of_pos hc])) with h1 | h1 <;>
    rcases hlev _ (hzero c (abs_of_pos hc)) with h2 | h2 <;> rw [h1, h2] at hlt
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨h1, h2⟩
  · linarith
  · exact absurd hlt (lt_irrefl _)

/-- A zero in the closed slab is over a saddle, on the side `-c` at the lower height or on the
side `c` at the upper one. -/
theorem zero_of_mem_slab (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {q : M} (hq : q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) (h0 : D.field q = 0) :
    ∃ z ∈ Z, q = S.tube (z, -c) ∧ D.height q = α ∨ q = S.tube (z, c) ∧ D.height q = β := by
  obtain ⟨z, hz, s, hsc, rfl⟩ := (hs.zero_iff q (hs.mem_open hq)).1 (heq q hq ▸ h0)
  obtain ⟨hl, hu⟩ := height_slab_zero hs heq hlev hα hβ hz
  refine ⟨z, hz, ?_⟩
  rcases (abs_eq hs.pos.le).1 hsc with rfl | rfl
  · exact Or.inr ⟨rfl, hu⟩
  · exact Or.inl ⟨rfl, hl⟩

/-- A side is closed, and a curve of the diagram with an end in the limit lies in it with it. -/
theorem limit_mem_side (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {cu : ℝ → M} {J : Set ℝ}
    (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) (hcu : IsMIntegralCurveOn cu D.field J) {d : ℝ}
    (hd : d = c ∨ d = -c) {x : S.Surface} (hx : cu 0 = S.tube (x, d)) {l : Filter ℝ} [l.NeBot]
    (hl : J ∈ l) {q : M} (hlim : Tendsto cu l (𝓝 q)) : ∃ y, q = S.tube (y, d) := by
  have hP : ({d} : Set ℝ) = Icc (-c) c ∨ ({d} : Set ℝ) = {c} ∨ ({d} : Set ℝ) = {-c} ∨
      ({d} : Set ℝ) = Ioo (-c) c :=
    hd.elim (fun e => Or.inr (Or.inl (e ▸ rfl))) fun e => Or.inr (Or.inr (Or.inl (e ▸ rfl)))
  have hin : ∀ t ∈ J, cu t ∈ S.tube '' {p | p.2 ∈ ({d} : Set ℝ)} := fun t ht =>
    mem_slab_of_curve hs heq hJ hcu h0 hP ⟨(x, d), rfl, hx.symm⟩ ht
  obtain ⟨p, hp, rfl⟩ := (DecomposingSurface.isClosed_tube_image (S := S) (c := c)
    isClosed_singleton (singleton_subset_iff.2 (by
      rcases hd with rfl | rfl <;> constructor <;> linarith [hs.pos]))).mem_of_tendsto hlim
    (mem_of_superset hl hin)
  exact ⟨p.1, congrArg S.tube (Prod.ext rfl (mem_singleton_iff.1 hp))⟩

/-- The lower circles miss the edge on the side `c`. -/
theorem disjoint_lower_slabEdge (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {E : Set D.Surface} (hE : ∀ p, p ∈ E ↔ ∃ x, S.tube (x, c) = D.inclusion p) (k : Fin D.size) :
    Disjoint (range (D.lower k)) E := by
  refine disjoint_left.2 fun p hp hpE => ?_
  obtain ⟨x, hx⟩ := (hE p).1 hpE
  obtain ⟨-, cu, hcu, hc0, hlim⟩ := (D.range_lower k).subset (mem_image_of_mem _ hp)
  obtain ⟨y, hy⟩ := limit_mem_side hs heq isPreconnected_Iic self_mem_Iic hcu (Or.inl rfl)
    (hc0.trans hx.symm) (Iic_mem_atBot 0) hlim
  have hmem : D.lowerZero k ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} :=
    hy ▸ ⟨(y, c), ⟨by linarith [hs.pos], le_rfl⟩, rfl⟩
  obtain ⟨z, hz, h1 | h1⟩ := zero_of_mem_slab hs heq hlev hα hβ hmem
    ((D.isGradientLike.2.2.2.1 _).2 (Or.inl (mem_range_self k)))
  · have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective (hy.symm.trans h1.1))
    simp only at this
    linarith [hs.pos]
  · linarith [(D.isGradientLike.2.2.2.2.1 k).2, h1.2]

/-- The upper circles miss the edge on the side `-c`. -/
theorem disjoint_upper_slabEdge (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {E : Set D.Surface} (hE : ∀ p, p ∈ E ↔ ∃ x, S.tube (x, -c) = D.inclusion p) (k : Fin D.size) :
    Disjoint (range (D.upper k)) E := by
  refine disjoint_left.2 fun p hp hpE => ?_
  obtain ⟨x, hx⟩ := (hE p).1 hpE
  obtain ⟨-, cu, hcu, hc0, hlim⟩ := (D.range_upper k).subset (mem_image_of_mem _ hp)
  obtain ⟨y, hy⟩ := limit_mem_side hs heq isPreconnected_Ici self_mem_Ici hcu (Or.inr rfl)
    (hc0.trans hx.symm) (Ici_mem_atTop 0) hlim
  have hmem : D.upperZero k ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} :=
    hy ▸ ⟨(y, -c), ⟨le_rfl, by linarith [hs.pos]⟩, rfl⟩
  obtain ⟨z, hz, h1 | h1⟩ := zero_of_mem_slab hs heq hlev hα hβ hmem
    ((D.isGradientLike.2.2.2.1 _).2 (Or.inr (mem_range_self k)))
  · linarith [(D.isGradientLike.2.2.2.2.2.1 k).2, h1.2]
  · have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective (hy.symm.trans h1.1))
    simp only at this
    linarith [hs.pos]

/-- **The equation of an edge near its closure.**  For `τ = 1` at the side `-c` and `τ = -1` at
the side `c`: near the closure of the edge, `c + τ s` cuts it out on the surface, is not negative
on the region and increases along some vector that keeps the height and the boundary. -/
theorem exists_edgeEquation (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {C : SurfaceCut D.Surface}
    (hR : ∀ p, p ∈ C.region ↔ D.inclusion p ∈ S.tube '' {r | r.2 ∈ Icc (-c) c}) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) {E : Set D.Surface}
    (hE : ∀ p, p ∈ E ↔ ∃ x, S.tube (x, -(τ * c)) = D.inclusion p) {q : M}
    (hq : q ∈ closure (D.inclusion '' E)) :
    ∃ (O : Set M) (φ : M → ℝ) (v : TangentSpace (𝓡∂ 3) q), IsOpen O ∧ q ∈ O ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ O ∧
      (∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
        (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p))) ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0 ∧
      (q ∈ (𝓡∂ 3).boundary M → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q v ∧
        ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-v)) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q v) := by
  have hc := hs.pos
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hda : |-(τ * c)| = c := by rcases hτ with rfl | rfl <;> simp [abs_of_pos hc]
  set d := -(τ * c)
  obtain ⟨⟨x, s⟩, hxs, rfl⟩ := closure_minimal
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := (hE p).1 hp
      exact ⟨(x, d), rfl, hx⟩ : D.inclusion '' E ⊆ S.tube '' {r | r.2 ∈ ({d} : Set ℝ)})
    (DecomposingSurface.isClosed_tube_image (S := S) (c := c) isClosed_singleton
      (singleton_subset_iff.2 (abs_le.1 hda.le))) hq
  obtain rfl : s = d := hxs
  have h0 : D.height (S.tube (x, d)) = 0 :=
    BalancedDiagram.IsAdaptedTo.height_eq_zero_of_mem_closure hq
  obtain ⟨v, hv0, hv1, hvb⟩ := exists_side_vector hs heq (p := (x, d)) hda h0
  let fib : M → ℝ := extend S.tube Prod.snd (0 : M → ℝ)
  let O : Set M := S.tube '' {r | |r.2 - d| < c}
  have hO : IsOpen O := S.isDecomposingTube.2.1.isOpenMap _
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  have hqO : S.tube (x, d) ∈ O := ⟨(x, d), by simpa using hc, rfl⟩
  have hfib : ∀ r ∈ O, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fib r := by
    rintro _ ⟨r, -, rfl⟩
    exact contMDiffAt_fibre S r
  refine ⟨O, fun r => c + τ * fib r,
    (show TangentSpace (𝓡∂ 3) (S.tube (x, d)) from τ • (show EuclideanSpace ℝ (Fin 3) from v)),
    hO, hqO, fun r hr => (contMDiffAt_const.add (contMDiffAt_const.mul (hfib r hr))
      ).contMDiffWithinAt, fun p hp => ?_, ?_, fun hb => ?_, ?_⟩
  · obtain ⟨r, hr, hrp⟩ := hp
    have hr' : |r.2 - d| < c := hr
    rw [abs_lt] at hr'
    dsimp only
    rw [show fib (D.inclusion p) = r.2 by rw [← hrp]; exact S.fibre_apply r, hE, hR]
    refine ⟨⟨fun ⟨y, hy⟩ => ?_, fun h1 => ?_⟩, ⟨fun ⟨u, hu, hup⟩ => ?_, fun h1 => ?_⟩⟩
    · rw [← (congrArg Prod.snd (S.isDecomposingTube.2.1.injective (hy.trans hrp.symm)))]
      linear_combination (-c) * hτ2
    · exact ⟨r.1, (congrArg S.tube (show (r.1, d) = r from
        Prod.ext rfl (show -(τ * c) = r.2 by linear_combination (-τ) * h1 + r.2 * hτ2))).trans hrp⟩
    · rw [S.isDecomposingTube.2.1.injective (hup.trans hrp.symm)] at hu
      rcases hτ with rfl | rfl <;> linarith [hu.1, hu.2]
    · refine ⟨r, ⟨?_, ?_⟩, hrp⟩ <;> rcases hτ with rfl | rfl <;>
        simp only [d, neg_mul, one_mul, neg_neg] at hr' h1 <;> linarith [hr'.1, hr'.2]
  · exact ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (S.tube (x, d))).map_smul τ _).trans
      ((congrArg (τ * ·) hv0).trans (mul_zero τ))
  · have h1 : (τ • (show EuclideanSpace ℝ (Fin 3) from v)) 0 = 0 := by
      rw [PiLp.smul_apply, hvb hb, smul_zero]
    constructor <;>
      refine fun h2 => absurd ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h2).2 ?_
    · exact h1.ge.not_gt
    · exact (show (-(τ • (show EuclideanSpace ℝ (Fin 3) from v))) 0 = 0 by
        rw [PiLp.neg_apply, h1, neg_zero]).ge.not_gt
  · have hd := (hasMFDerivAt_const c (S.tube (x, d))).add
      (((hfib _ hqO).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul τ)
    rw [show (fun r => c + τ * fib r) = (fun _ => c) + τ • fib from rfl, hd.mfderiv]
    let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) fib (S.tube (x, d))
    show 0 < (0 : ℝ) + τ * G (τ • (show EuclideanSpace ℝ (Fin 3) from v))
    rw [map_smul, show G (show EuclideanSpace ℝ (Fin 3) from v) = 1 from hv1, smul_eq_mul, zero_add,
      mul_one, hτ2]
    exact one_pos

end FarFloer.Sutured
