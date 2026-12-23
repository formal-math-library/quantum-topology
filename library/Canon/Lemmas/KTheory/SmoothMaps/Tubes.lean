/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.TrivialBundle
import Canon.Lemmas.KTheory.SmoothMaps.Charts
import Canon.Lemmas.KTheory.SmoothMaps.Shrinking

/-!
# Tubular neighbourhoods of maps

## Main definitions

* `KTheory.EquivariantVectorBundle.GraphLogarithm`: vectors for the points near the graph of a map.
* `KTheory.EquivariantVectorBundle.TubularProjection`: tubular neighbourhoods of an embedding.

## Main results

* `KTheory.EquivariantVectorBundle.exists_tubeCoordinates`: the coordinates of a tube.
* `KTheory.EquivariantVectorBundle.exists_isOpenEmbedding_of_injOn`: the tube from its coordinates.
-/

noncomputable section

open Bundle Function Module Set Topology

namespace KTheory

namespace EquivariantVectorBundle

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]

/-- **A logarithm near the graph** of an equivariant map `f : X → Y`: the points `y` near `f x` are
given by vectors of a bundle, as those near a point of a manifold by tangent vectors. -/
structure GraphLogarithm (E : EquivariantVectorBundle G X) (f : EquivariantMap G X Y) where
  /-- The pairs of a point `x` and a point near `f x`. -/
  domain : Set (X × Y)
  /-- They form an open set. -/
  isOpen_domain : IsOpen domain
  /-- It contains the graph. -/
  mem_domain (x : X) : (x, f.1 x) ∈ domain
  /-- It is invariant. -/
  smul_mem_domain (g : G) {x : X} {y : Y} (h : (x, y) ∈ domain) : (g • x, g • y) ∈ domain
  /-- The vector of a point. -/
  log : X → Y → E.Total
  /-- It lies over `x`. -/
  log_proj (x : X) (y : Y) : (log x y).1 = x
  /-- It is continuous. -/
  continuous_log : Continuous fun q : X × Y => log q.1 q.2
  /-- It is equivariant. -/
  log_smul (g : G) (x : X) (y : Y) : log (g • x) (g • y) = g • log x y
  /-- It is zero for `f x`. -/
  log_self (x : X) : log x (f.1 x) = E.zeroAt x
  /-- It determines the point. -/
  eq_of_log_eq {x : X} {y y' : Y} (h : (x, y) ∈ domain) (h' : (x, y') ∈ domain)
    (e : log x y = log x y') : y = y'

/-- **A tubular neighbourhood** of an embedding of `X` in a vector space with a linear action. -/
structure TubularProjection (E : EquivariantVectorBundle G X) (F : Type*) [AddCommGroup F]
    [TopologicalSpace F] [MulAction G F] where
  /-- The embedding. -/
  map : EquivariantMap G X F
  /-- The vectors near the image. -/
  domain : Set F
  /-- They form an open set. -/
  isOpen_domain : IsOpen domain
  /-- It is invariant. -/
  smul_mem_domain (g : G) {w : F} (h : w ∈ domain) : g • w ∈ domain
  /-- It contains the image. -/
  mem_domain (x : X) : map.1 x ∈ domain
  /-- The projection of the vectors near the image. -/
  proj : F → X
  /-- It is continuous. -/
  continuousOn_proj : ContinuousOn proj domain
  /-- It is equivariant. -/
  proj_smul (g : G) {w : F} (h : w ∈ domain) : proj (g • w) = g • proj w
  /-- It is the identity on `X`. -/
  proj_map (x : X) : proj (map.1 x) = x
  /-- The derivative of the embedding, on the tangent vectors. -/
  deriv : EquivariantMap G E.Total F
  /-- It is zero for zero. -/
  deriv_zeroAt (x : X) : deriv.1 (E.zeroAt x) = 0
  /-- The tangent vectors are transversal to the vectors with the same projection. -/
  eq_of_deriv_add_eq {w w' : F} (h : w ∈ domain) (h' : w' ∈ domain) (e : proj w = proj w')
    {v v' : E.Total} (hv : v.1 = proj w) (hv' : v'.1 = proj w)
    (he : deriv.1 v + w = deriv.1 v' + w') : v = v' ∧ w = w'

variable {E₁ E₂ N : EquivariantVectorBundle G X} {f : EquivariantMap G X Y} {a b : ℕ}
  {S F : Type*} [Zero S] [TopologicalSpace S] [MulAction G S] [AddCommGroup F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [DistribMulAction G F]

/-- **The coordinates of a tube.**  A logarithm near the graph of `f : X → Y` and a tubular
neighbourhood of `X` in `F` give coordinates near the graph of `f` in `Y × ℝᵇ × S × F`, with values
in the product of the normal bundle with `ℝᵃ` and `F`. -/
theorem exists_tubeCoordinates (l : E₁.GraphLogarithm f) (p : E₂.TubularProjection F)
    (κ : EquivariantMap G (Suspended G E₁.Total b × S) (Suspended G N.Total a × E₂.Total))
    (hκ : Injective κ.1) (h1 : ∀ z, (κ.1 z).1.1.1 = z.1.1.1) (h2 : ∀ z, (κ.1 z).2.1 = z.1.1.1)
    (h0 : ∀ x, κ.1 ((E₁.zeroAt x, .mk 0), 0) = ((N.zeroAt x, .mk 0), E₂.zeroAt x)) :
    ∃ (Ω : Set (Suspended G Y b × (S × F)))
      (Φ : Suspended G Y b × (S × F) → Suspended G N.Total a × F),
      IsOpen Ω ∧ ContinuousOn Φ Ω ∧ InjOn Φ Ω ∧
        (∀ (g : G) (z), z ∈ Ω → g • z ∈ Ω ∧ Φ (g • z) = g • Φ z) ∧
          ∀ x, ∃ z ∈ Ω, z.1.1 = f.1 x ∧ Φ z = ((N.zeroAt x, .mk 0), 0) := by
  let q (z : Suspended G Y b × (S × F)) : Suspended G N.Total a × E₂.Total :=
    κ.1 ((l.log (p.proj z.2.2) z.1.1, z.1.2), z.2.1)
  have hq1 (z) : (q z).1.1.1 = p.proj z.2.2 := (h1 _).trans (l.log_proj _ _)
  have hq2 (z) : (q z).2.1 = p.proj z.2.2 := (h2 _).trans (l.log_proj _ _)
  let D : Set (Suspended G Y b × (S × F)) := {z | z.2.2 ∈ p.domain}
  have hD : IsOpen D := p.isOpen_domain.preimage (continuous_snd.comp continuous_snd)
  have hp : ContinuousOn (fun z : Suspended G Y b × (S × F) => p.proj z.2.2) D :=
    p.continuousOn_proj.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h
  have hpy : ContinuousOn (fun z : Suspended G Y b × (S × F) => (p.proj z.2.2, z.1.1)) D :=
    hp.prodMk (continuous_fst.comp continuous_fst).continuousOn
  have hqc : ContinuousOn q D := κ.1.continuous.comp_continuousOn
    (((l.continuous_log.comp_continuousOn hpy).prodMk
      (continuous_snd.comp continuous_fst).continuousOn).prodMk
        (continuous_fst.comp continuous_snd).continuousOn)
  refine ⟨D ∩ (fun z => (p.proj z.2.2, z.1.1)) ⁻¹' l.domain,
    fun z => ((q z).1, p.deriv.1 (q z).2 + z.2.2 - p.map.1 (p.proj z.2.2)),
    hpy.isOpen_inter_preimage hD l.isOpen_domain, ?_, ?_, ?_, fun x => ?_⟩
  · refine ContinuousOn.mono (s := D) ?_ inter_subset_left
    exact (continuous_fst.comp_continuousOn hqc).prodMk
      (((p.deriv.1.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hqc)).add
        (continuous_snd.comp continuous_snd).continuousOn).sub
          (p.map.1.continuous.comp_continuousOn hp))
  · rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    have h5 : p.proj z.2.2 = p.proj w.2.2 :=
      (hq1 z).symm.trans ((congrArg (fun v => v.1.1) h3).trans (hq1 w))
    have h6 : p.deriv.1 (q z).2 + z.2.2 = p.deriv.1 (q w).2 + w.2.2 := by
      have h7 : p.deriv.1 (q z).2 + z.2.2 - p.map.1 (p.proj z.2.2) =
        p.deriv.1 (q w).2 + w.2.2 - p.map.1 (p.proj w.2.2) := h4
      rwa [h5, sub_left_inj] at h7
    obtain ⟨h7, h8⟩ := p.eq_of_deriv_add_eq hz hw h5 (hq2 z) ((hq2 w).trans h5.symm) h6
    have h9 := hκ (Prod.ext h3 h7)
    obtain ⟨h10, h11⟩ := Prod.ext_iff.1 h9
    obtain ⟨h12, h13⟩ := Prod.ext_iff.1 h10
    have h14 : z.1.1 = w.1.1 := l.eq_of_log_eq hz' (h5 ▸ hw') (h5 ▸ h12)
    exact Prod.ext (Prod.ext h14 h13) (Prod.ext h11 h8)
  · rintro g z ⟨hz, hz'⟩
    have h3 : p.proj (g • z).2.2 = g • p.proj z.2.2 := p.proj_smul g hz
    have h4 : q (g • z) = g • q z := by
      refine Eq.trans ?_ (κ.2 g _)
      refine congrArg κ.1 (Prod.ext (Prod.ext ?_ rfl) rfl)
      exact (congrArg (l.log · _) h3).trans (l.log_smul g _ _)
    refine ⟨⟨p.smul_mem_domain g hz, ?_⟩, Prod.ext (Prod.ext_iff.1 h4).1 ?_⟩
    · change (p.proj (g • z).2.2, _) ∈ l.domain
      rw [h3]
      exact l.smul_mem_domain g hz'
    · change p.deriv.1 (q (g • z)).2 + g • z.2.2 - p.map.1 (p.proj (g • z).2.2) = g • (_ - _)
      rw [h3, h4, smul_sub, smul_add, p.map.2 g, ← p.deriv.2 g]
      rfl
  · have h3 : q ((f.1 x, .mk 0), (0, p.map.1 x)) = ((N.zeroAt x, .mk 0), E₂.zeroAt x) := by
      have h4 : l.log (p.proj (p.map.1 x)) (f.1 x) = E₁.zeroAt x := by
        rw [p.proj_map, l.log_self]
      exact (congrArg (fun e => κ.1 ((e, .mk 0), 0)) h4).trans (h0 x)
    refine ⟨((f.1 x, .mk 0), (0, p.map.1 x)), ⟨p.mem_domain x, ?_⟩, rfl,
      Prod.ext (Prod.ext_iff.1 h3).1 ?_⟩
    · change (p.proj (p.map.1 x), _) ∈ l.domain
      rw [p.proj_map]
      exact l.mem_domain x
    · change p.deriv.1 (q _).2 + p.map.1 x - p.map.1 (p.proj (p.map.1 x)) = 0
      rw [h3, p.proj_map, p.deriv_zeroAt, zero_add, sub_self]

/-- **Tubes from coordinates.**  Injective coordinates on an open set, with values in the total
space of a vector bundle, give a tube around the points with coordinate zero. -/
theorem exists_isOpenEmbedding_of_injOn [T2Space X] [CompactSpace X] [CompactSpace G] {T : Type*}
    [TopologicalSpace T] [MulAction G T] {Ω : Set T} {Φ : T → Suspended G N.Total a}
    (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω)
    (hi : InjOn Φ Ω) (hg : ∀ (g : G) (z), z ∈ Ω → g • z ∈ Ω ∧ Φ (g • z) = g • Φ z) {s : X → T}
    (hs : ∀ x, s x ∈ Ω ∧ Φ (s x) = (N.zeroAt x, .mk 0)) {d : ℕ} (hd : ∀ z : T, HasChart d z)
    (hd' : ∀ v : Suspended G N.Total a, HasChart d v) :
    ∃ t : EquivariantMap G (Suspended G N.Total a) T,
      IsOpenEmbedding t.1 ∧ ∀ x, t.1 (N.zeroAt x, .mk 0) = s x := by
  have he := hΦ.domRestrict
  have hei : Injective (Ω.domRestrict Φ) := injOn_iff_injective.1 hi
  have heo : IsOpenEmbedding (Ω.domRestrict Φ) := .of_continuous_injective_isOpenMap he hei
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := d)
      (fun z => HasChart.subtype hΩ (hd z.1) (p := z)) hd' he hei)
  obtain ⟨r, hr, hrO, hr0⟩ := N.exists_shrinking (a := a) heo.isOpen_range
    fun x => ⟨⟨s x, (hs x).1⟩, (hs x).2⟩
  choose t ht using hrO
  have hto : IsOpenEmbedding t := .of_comp t heo ((funext ht : Ω.domRestrict Φ ∘ t = r.1) ▸ hr)
  refine ⟨⟨⟨fun v => t v, continuous_subtype_val.comp hto.continuous⟩, fun g v => ?_⟩,
    hΩ.isOpenEmbedding_subtypeVal.comp hto, fun x => ?_⟩
  · have h := hg g (t v) (t v).2
    refine congrArg Subtype.val (a₂ := ⟨g • (t v : T), h.1⟩) (hei ?_)
    exact (ht _).trans ((r.2 g v).trans ((congrArg (g • ·) (ht v)).symm.trans h.2.symm))
  · have h : t (N.zeroAt x, .mk 0) = ⟨s x, (hs x).1⟩ :=
      hei ((ht _).trans ((hr0 x).trans (hs x).2.symm))
    exact congrArg Subtype.val h

end EquivariantVectorBundle

end KTheory
