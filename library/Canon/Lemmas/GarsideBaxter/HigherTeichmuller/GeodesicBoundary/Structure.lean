/-
Hyperbolic structures with geodesic boundary and their holonomy.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Region
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.EndPoint
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Equivariant

/-!
# Hyperbolic structures with geodesic boundary

A hyperbolic structure with geodesic boundary on a compact surface is given by its universal
covering, the hyperbolic plane without half discs.  The universal covering of a complete structure
of the interior maps to it, equivariantly for the two holonomies.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.IsGeodesicUniformization`: the universal covering.
* `GarsideBaxter.HigherTeichmuller.IsGeodesicHolonomy`: the holonomy.
* `GarsideBaxter.HigherTeichmuller.IsGeodesicHolonomy.exists_equivariant`
-/

open Function Set Topology Matrix TopManifold FundamentalGroup FurtherNotions
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace GarsideBaxter.HigherTeichmuller

variable {ι S : Type*} [TopologicalSpace S] {x₀ : S} {P : ι → SL(2, ℝ)}
  {Δ : Subgroup SL(2, ℝ)} {p : withoutHalfDiscs P → S}

/-- The map `p` is the universal covering of a **hyperbolic surface with geodesic boundary** `S`:
that of the hyperbolic plane without disjoint half discs.  Two points have the same image when a
matrix of the discrete group `Δ` carries one to the other. -/
structure IsGeodesicUniformization (P : ι → SL(2, ℝ)) (Δ : Subgroup SL(2, ℝ))
    (p : withoutHalfDiscs P → S) : Prop where
  /-- The half discs, with their geodesics, are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (closure (halfDisc (P i))) (closure (halfDisc (P j)))
  /-- The map is a covering. -/
  isCoveringMap : IsCoveringMap p
  /-- Every point of the surface is covered. -/
  surjective : Surjective p
  /-- The group is discrete. -/
  discreteTopology : DiscreteTopology Δ
  /-- The group preserves the region. -/
  smul_mem : ∀ g ∈ Δ, ∀ z ∈ withoutHalfDiscs P, g • z ∈ withoutHalfDiscs P
  /-- The fibres are the orbits. -/
  apply_eq_iff : ∀ z w, p z = p w ↔ ∃ g ∈ Δ, g • (z : ℍ) = w

/-- The homomorphism `ρ : π₁(S, x₀) → PSL₂(ℝ)` is the **holonomy** of a hyperbolic structure with
geodesic boundary on `S`, whose universal covering is the hyperbolic plane without the half discs of
`P`.  A loop at the point `p z₀`, which a path `a` joins to the base point, acts by the deck
transformation `M` for which it lifts to a path from `M z₀` to `z₀`. -/
def IsGeodesicHolonomy (P : ι → SL(2, ℝ)) (ρ : FundamentalGroup S x₀ →* PSL(2, ℝ)) : Prop :=
  ∃ (Δ : Subgroup SL(2, ℝ)) (p : withoutHalfDiscs P → S) (z₀ : withoutHalfDiscs P)
    (a : Path x₀ (p z₀)), IsGeodesicUniformization P Δ p ∧
      ∀ M ∈ Δ, ∀ (z : withoutHalfDiscs P) (c : Path z z₀) (l : Path (p z₀) (p z₀)),
        M • (z₀ : ℍ) = z → (∀ t, l t = p (c t)) →
          ρ (fromPath (.mk ((a.trans l).trans a.symm))) = M

namespace IsGeodesicUniformization

/-- A deck transformation. -/
theorem apply_smul (h : IsGeodesicUniformization P Δ p) {g : SL(2, ℝ)} (hg : g ∈ Δ)
    (z : withoutHalfDiscs P) : p ⟨g • (z : ℍ), h.smul_mem g hg z z.2⟩ = p z :=
  ((h.apply_eq_iff _ _).2 ⟨g, hg, rfl⟩).symm

/-- Every loop is the image of a path between two points of one orbit. -/
theorem exists_path (h : IsGeodesicUniformization P Δ p) {z₀ : withoutHalfDiscs P}
    (l : Path (p z₀) (p z₀)) : ∃ M ∈ Δ, ∃ (z : withoutHalfDiscs P) (c : Path z z₀),
      M • (z₀ : ℍ) = z ∧ ∀ t, l t = p (c t) := by
  obtain ⟨e, he, he0⟩ := h.isCoveringMap.exists_path_lifts l.symm z₀ l.symm.source
  obtain ⟨M, hM, hMz⟩ := (h.apply_eq_iff z₀ (e 1)).1
    (l.symm.target.symm.trans (congrFun he 1).symm)
  refine ⟨M, hM, e 1, (⟨e, he0, rfl⟩ : Path z₀ (e 1)).symm, hMz, fun t => ?_⟩
  exact (congrArg l (unitInterval.symm_symm t)).symm.trans (congrFun he (unitInterval.symm t)).symm

end IsGeodesicUniformization

/-- **The deck transformations of a structure with geodesic boundary.**  The holonomy is injective
and its image is the group of deck transformations. -/
theorem IsGeodesicHolonomy.exists_deck {ρ : FundamentalGroup S x₀ →* PSL(2, ℝ)}
    (h : IsGeodesicHolonomy P ρ) : ∃ (Δ : Subgroup SL(2, ℝ)) (p : withoutHalfDiscs P → S),
      IsGeodesicUniformization P Δ p ∧ Injective ρ ∧ ρ.range = Δ.map (QuotientGroup.mk' _) := by
  obtain ⟨Δ, p, z₀, a, hp, hρ⟩ := h
  have := simplyConnectedSpace_withoutHalfDiscs ⟨_, z₀.2⟩
  have key : ∀ γ, ∃ M ∈ Δ, ∃ (z : withoutHalfDiscs P) (c : Path z z₀) (l : Path (p z₀) (p z₀)),
      M • (z₀ : ℍ) = z ∧ (∀ t, l t = p (c t)) ∧ γ = fromPath (.mk ((a.trans l).trans a.symm)) := by
    intro γ
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (fundamentalGroupMulEquivOfPath a γ)
    obtain ⟨M, hM, z, c, hz, hc⟩ := hp.exists_path l
    refine ⟨M, hM, z, c, l, hz, hc, (fundamentalGroupMulEquivOfPath a).injective ?_⟩
    rw [fundamentalGroupMulEquivOfPath_tail]
    exact hl.symm
  refine ⟨Δ, p, hp, (injective_iff_map_eq_one ρ).2 fun γ hγ => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨M, hM, z, c, l, hz, hl, rfl⟩ := key γ
    have h1 : (M : PSL(2, ℝ)) = ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := (hρ M hM z c l hz hl).symm.trans hγ
    obtain rfl : z₀ = z := Subtype.ext (by
      rcases Teichmuller.sl2_mk_eq_mk_iff.1 h1 with rfl | rfl
      · rw [← hz, one_smul]
      · rw [← hz, Teichmuller.neg_smul_eq, one_smul])
    have hl' : l = c.map hp.isCoveringMap.continuous := Path.ext (funext hl)
    have hc := (SimplyConnectedSpace.paths_homotopic c (.refl _)).map
      ⟨p, hp.isCoveringMap.continuous⟩
    apply (fundamentalGroupMulEquivOfPath a).injective
    rw [fundamentalGroupMulEquivOfPath_tail, map_one, hl']
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 hc)
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨M, hM, z, c, l, hz, hl, rfl⟩ := key γ
    exact ⟨M, hM, (hρ M hM z c l hz hl).symm⟩
  · rintro _ ⟨M, hM, rfl⟩
    let z : withoutHalfDiscs P := ⟨M • (z₀ : ℍ), hp.smul_mem M hM _ z₀.2⟩
    let c : Path z z₀ := (PathConnectedSpace.joined _ _).somePath
    exact ⟨_, hρ M hM z c ((c.map hp.isCoveringMap.continuous).cast (hp.apply_smul hM z₀).symm rfl)
      rfl fun t => rfl⟩

/-- **The universal covering of a complete structure** maps to that of a structure with geodesic
boundary, equivariantly for the two holonomies. -/
theorem IsGeodesicHolonomy.exists_equivariant [CompactSpace S] (hS : IsTopologicalManifold 2 S)
    {ρ₀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀)
    (h₁ : IsGeodesicHolonomy P ρ₁) : ∃ f : ℍ → ℍ, Continuous f ∧ (∀ z, f z ∈ withoutHalfDiscs P) ∧
      (∀ z w, f z = f w → ∃ γ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M • z = w) ∧
      ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
        ∀ z, f (M • z) = N • f z := by
  obtain ⟨-, p, Δ₀, z₀, a, -, hp, hr, hloop⟩ := h₀.exists_deck hS
  obtain ⟨Δ₁, q, w₀, b, hq, hval⟩ := h₁
  let c : Path (q w₀) (p z₀ : S) := b.symm.trans a
  obtain ⟨e, he, he0⟩ := hq.isCoveringMap.exists_path_lifts c w₀ c.source
  have he1 : q (e 1) = (p z₀ : S) := (congrFun he 1).trans c.target
  obtain ⟨f, ⟨hfz, hf⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun z => (p z : S), by fun_prop⟩ : C(ℍ, S)) z₀ (e 1) he1
  have hqf : ∀ z, q (f z) = p z := congrFun hf
  refine ⟨fun z => f z, by fun_prop, fun z => (f z).2, fun z w hzw => ?_, fun γ M N hM hN z => ?_⟩
  · obtain ⟨g, hg, hgz⟩ := (hp.2.2.2 z w).1 (Subtype.ext
      ((hqf z).symm.trans ((congrArg q (Subtype.ext hzw)).trans (hqf w))))
    obtain ⟨γ, hγ⟩ : (g : PSL(2, ℝ)) ∈ ρ₀.range := hr ▸ ⟨g, hg, rfl⟩
    exact ⟨γ, g, hγ.symm, hgz⟩
  obtain ⟨M', hM'Δ, d, l, hl, hγ, hM'⟩ := hloop γ
  obtain ⟨N', hN'Δ, hN'⟩ := (hq.apply_eq_iff (e 1) (f (M' • z₀))).1
    (by rw [hqf, hp.apply_smul hM'Δ, he1])
  -- the loop lifts to the second covering
  let s : C(withoutHalfDiscs P, withoutHalfDiscs P) := ⟨fun w => ⟨N' • (w : ℍ),
    hq.smul_mem N' hN'Δ w w.2⟩, by fun_prop⟩
  let e' : Path w₀ (e 1) := ⟨e, he0, rfl⟩
  let L : Path (s w₀) w₀ := ((e'.map s.continuous).trans
    ((d.map f.continuous).cast (Subtype.ext hN') hfz.symm)).trans e'.symm
  have hval' := hval N' hN'Δ (s w₀) L ((c.trans l).trans c.symm) rfl fun t => ?_
  · rw [fromPath_trans_trans b a (.refl _), ← hγ] at hval'
    have key : (fun z => f (M' • z)) = fun z => s (f z) :=
      hq.isCoveringMap.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (funext fun z => by
          show q (f (M' • z)) = _
          rw [hqf, hp.apply_smul hM'Δ]
          exact (hqf z).symm.trans (hq.apply_smul hN'Δ (f z)).symm) z₀
        (Subtype.ext (by rw [← hN', ← hfz]; rfl))
    have hM1 : M • z = M' • z := by
      rcases Teichmuller.sl2_mk_eq_mk_iff.1 (hM.trans hM') with rfl | rfl
      exacts [rfl, Teichmuller.neg_smul_eq _ _]
    have hN1 : N • (f z : ℍ) = N' • (f z : ℍ) := by
      rcases Teichmuller.sl2_mk_eq_mk_iff.1 (hN.trans hval') with rfl | rfl
      exacts [rfl, Teichmuller.neg_smul_eq _ _]
    rw [hM1, hN1]
    exact congrArg Subtype.val (congrFun key z)
  · have hec : ∀ s, (c s : S) = q (e s) := fun s => (congrFun he s).symm
    simp only [Path.trans_apply, L]
    split_ifs
    · exact (hec _).trans (hq.apply_smul hN'Δ _).symm
    · exact (hl _).trans (hqf _).symm
    · exact hec _

end GarsideBaxter.HigherTeichmuller
