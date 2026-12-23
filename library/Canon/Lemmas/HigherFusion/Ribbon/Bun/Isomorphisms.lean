import Canon.Lemmas.HigherFusion.Ribbon.Bun.SmoothMaps

/-!
# Isomorphisms of spaces over the simplex

Isomorphic spaces over the simplex form an equivalence relation, and an isomorphism restricts to the
open parts.

## Main results

* `HigherFusion.SmoothSpace.IsIsomorphic.symm`, `HigherFusion.SmoothSpace.IsIsomorphic.trans`.
* `HigherFusion.SmoothSpace.IsSmoothMap.isOpen_preimage`,
  `HigherFusion.SmoothSpace.IsSmoothMap.isIsomorphic_inter`: isomorphisms of open parts.
* `HigherFusion.SmoothSpace.IsConstructibleBundle.of_isIsomorphic`: a space that is isomorphic to a
  constructible bundle is one.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {n : ℕ} {X Y Z : SmoothSpace P n} {O O' : Set (P.Places n)}
  {f g : P.Places n → Place}

open Classical in
/-- A map that takes points, walls and smooth maps of `X` to those of `Y` is a smooth map on the
points of `X`. -/
theorem exists_isSmoothMap (h : ∀ x ∈ X.space, (x.1, f x) ∈ Y.space)
    (hw : ∀ x ∈ X.wall, (x.1, f x) ∈ Y.wall)
    (hs : ∀ j k, ∀ c ∈ X.smooth j k, c.map f ∈ Y.smooth j k) :
    ∃ f', X.IsSmoothMap Y f' ∧ EqOn f' f X.space := by
  have e : EqOn (X.space.piecewise f default) f X.space := piecewise_eqOn _ _ _
  refine ⟨_, ⟨fun x hx => piecewise_eq_of_notMem _ _ _ hx, fun x hx => ?_, fun x hx => ?_,
    fun j k c hc => ?_⟩, e⟩
  · exact (e hx).symm ▸ h x hx
  · exact (e (X.wall_subset hx)).symm ▸ hw x hx
  · exact Y.mem_smooth j k _ fun v hv => ⟨_, hs j k c hc, eventually_mem_nhdsWithin.mono
      fun w hw => ⟨hw, rfl, (e (X.mem_space j k c hc w hw)).symm⟩⟩

theorem IsIsomorphic.symm (h : X.IsIsomorphic Y) : Y.IsIsomorphic X :=
  have ⟨f, g, hf, hg, hgf, hfg⟩ := h
  ⟨g, f, hg, hf, hfg, hgf⟩

theorem IsIsomorphic.trans (h : X.IsIsomorphic Y) (h' : Y.IsIsomorphic Z) : X.IsIsomorphic Z := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg'⟩ := h'
  obtain ⟨F, hF, hFe⟩ := exists_isSmoothMap (X := X) (Y := Z) (f := fun x => f' (x.1, f x))
    (fun x hx => hf'.mapsTo _ (hf.mapsTo x hx))
    (fun x hx => hf'.mapsTo_wall _ (hf.mapsTo_wall x hx))
    fun j k c hc => hf'.map_mem j k _ (hf.map_mem j k c hc)
  obtain ⟨G, hG, hGe⟩ := exists_isSmoothMap (X := Z) (Y := X) (f := fun x => g (x.1, g' x))
    (fun x hx => hg.mapsTo _ (hg'.mapsTo x hx))
    (fun x hx => hg.mapsTo_wall _ (hg'.mapsTo_wall x hx))
    fun j k c hc => hg.map_mem j k _ (hg'.map_mem j k c hc)
  refine ⟨F, G, hF, hG, fun x hx => ?_, fun z hz => ?_⟩
  · rw [hGe (hF.mapsTo x hx), hFe hx]
    simp only [hgf' _ (hf.mapsTo x hx), hgf x hx]
  · rw [hFe (hG.mapsTo z hz), hGe hz]
    simp only [hfg _ (hg'.mapsTo z hz), hfg' z hz]

/-- Smooth maps are continuous. -/
theorem IsSmoothMap.isOpen_preimage (hf : X.IsSmoothMap Y f) (hO : Y.IsOpen O) :
    X.IsOpen {x | (x.1, f x) ∈ O} :=
  fun j k c hc => hO j k _ (hf.map_mem j k c hc)

/-- Isomorphisms that are inverse to each other restrict to isomorphisms of the open parts. -/
theorem IsSmoothMap.isIsomorphic_inter (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap X g)
    (hgf : ∀ x ∈ X.space, g (x.1, f x) = x.2) (hfg : ∀ y ∈ Y.space, f (y.1, g y) = y.2)
    (O : Set (P.Places n)) : (X.inter O).IsIsomorphic (Y.inter {y | (y.1, g y) ∈ O}) := by
  have hm : ∀ x ∈ X.space, x ∈ O → (x.1, g (x.1, f x)) ∈ O := fun x hx hO => by
    rwa [hgf x hx]
  obtain ⟨F, hF, hFe⟩ := exists_isSmoothMap (X := X.inter O) (Y := Y.inter {y | (y.1, g y) ∈ O})
    (f := f) (fun x hx => ⟨hf.mapsTo x hx.1, hm x hx.1 hx.2⟩)
    (fun x hx => ⟨hf.mapsTo_wall x hx.1, hm x (X.wall_subset hx.1) hx.2⟩)
    fun j k c hc => ⟨hf.map_mem j k c hc.1, fun v hv =>
      hm _ (X.mem_space j k c hc.1 v hv) (hc.2 v hv)⟩
  obtain ⟨G, hG, hGe⟩ := exists_isSmoothMap (X := Y.inter {y | (y.1, g y) ∈ O}) (Y := X.inter O)
    (f := g) (fun x hx => ⟨hg.mapsTo x hx.1, hx.2⟩) (fun x hx => ⟨hg.mapsTo_wall x hx.1, hx.2⟩)
    fun j k c hc => ⟨hg.map_mem j k c hc.1, hc.2⟩
  refine ⟨F, G, hF, hG, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hGe (hF.mapsTo x hx), hFe hx, hgf x hx.1]
  · rw [hFe (hG.mapsTo y hy), hGe hy, hfg y hy.1]

/-- An isomorphism takes walls to walls, and no other points. -/
theorem IsSmoothMap.map_mem_wall_iff (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap X g)
    (hgf : ∀ x ∈ X.space, g (x.1, f x) = x.2) {x : P.Places n} (hx : x ∈ X.space) :
    (x.1, f x) ∈ Y.wall ↔ x ∈ X.wall :=
  ⟨fun h => by simpa only [hgf x hx] using hg.mapsTo_wall _ h, hf.mapsTo_wall x⟩

/-- An isomorphism takes smooth maps to smooth maps, and no others. -/
theorem IsSmoothMap.map_mem_smooth_iff (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap X g)
    (hgf : ∀ x ∈ X.space, g (x.1, f x) = x.2) {j : Fin (n + 1)} {k : ℕ} {c : Plot P j k}
    (hc : ∀ v ∈ c.domain, c.point v ∈ X.space) : c.map f ∈ Y.smooth j k ↔ c ∈ X.smooth j k :=
  ⟨fun h => X.mem_smooth j k c fun _ _ => ⟨_, hg.map_mem j k _ h, eventually_mem_nhdsWithin.mono
    fun w hw => ⟨hw, rfl, hgf _ (hc w hw)⟩⟩, hf.map_mem j k c⟩

/-- A space that is isomorphic to a separated space is separated. -/
theorem IsSeparated.of_isIsomorphic (hX : X.IsSeparated) (h : X.IsIsomorphic Y) :
    Y.IsSeparated := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  intro y hy y' hy' hne
  obtain ⟨O, O', hO, hO', h, h', hd⟩ := hX _ (hg.mapsTo y hy) _ (hg.mapsTo y' hy') fun e =>
    hne (Prod.ext (Prod.mk.inj e).1 ((hfg y hy).symm.trans ((congrArg f e).trans (hfg y' hy'))))
  exact ⟨_, _, hg.isOpen_preimage hO, hg.isOpen_preimage hO', h, h',
    Disjoint.preimage (fun y : P.Places n => (y.1, g y)) hd⟩

/-- A space that is isomorphic to a fibre bundle over a stratum is one. -/
theorem IsFibreBundle.of_isIsomorphic {j : Fin (n + 1)} (hX : X.IsFibreBundle j)
    (h : X.IsIsomorphic Y) : Y.IsFibreBundle j := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  intro b hb
  obtain ⟨V, hV, τ, hτ, hs⟩ := hX b hb
  have hτX {b'} (hb' : b' ∈ V) (hbj : b'.1 ∈ overStratum P j) {y}
      (hy : (overSimplex j b', y) ∈ X.space) :
      (overSimplex j b, τ (overSimplex j b', y)) ∈ X.space :=
    (hτ b' hb' hbj).1.mapsTo hy
  refine ⟨V, hV, fun y => f (overSimplex j b, τ (y.1, g y)),
    fun b' hb' hbj => ⟨?_, fun y hy => ?_⟩, fun k c hc => ?_⟩
  · have h1 : BijOn (fun y => g (overSimplex j b', y)) {y | (overSimplex j b', y) ∈ Y.space}
        {y | (overSimplex j b', y) ∈ X.space} :=
      ⟨fun y hy => hg.mapsTo _ hy, fun y hy y' hy' e => (hfg _ hy).symm.trans
        ((congrArg (fun z => f (overSimplex j b', z)) e).trans (hfg _ hy')),
        fun x hx => ⟨_, hf.mapsTo _ hx, hgf _ hx⟩⟩
    have h2 : BijOn (fun y => f (overSimplex j b, y)) {y | (overSimplex j b, y) ∈ X.space}
        {y | (overSimplex j b, y) ∈ Y.space} :=
      ⟨fun y hy => hf.mapsTo _ hy, fun y hy y' hy' e => (hgf _ hy).symm.trans
        ((congrArg (fun z => g (overSimplex j b, z)) e).trans (hgf _ hy')),
        fun x hx => ⟨_, hg.mapsTo _ hx, hfg _ hx⟩⟩
    exact h2.comp ((hτ b' hb' hbj).1.comp h1)
  · have hy' := hg.mapsTo _ hy
    exact (hf.map_mem_wall_iff hg hgf (hτX hb' hbj hy')).trans
      (((hτ b' hb' hbj).2 _ hy').trans (hg.map_mem_wall_iff hf hfg hy))
  · have hc' v (hv : v ∈ c.domain) : (c.map g).point v ∈ X.space := hg.mapsTo _ (hc v hv).2.2
    have hτc v (hv : v ∈ c.domain) := hτX (hc v hv).1 (hc v hv).2.1 (hc' v hv)
    have h := hs k (c.map g) fun v hv => ⟨(hc v hv).1, (hc v hv).2.1, hc' v hv⟩
    exact (hg.map_mem_smooth_iff hf hfg fun v hv => (hc v hv).2.2).symm.trans (h.trans
      (hf.map_mem_smooth_iff (c := ⟨c.domain, fun _ => b, _, contDiffOn_const⟩) hg hgf hτc).symm)

/-- **A space that is isomorphic to a constructible bundle is one.** -/
theorem IsConstructibleBundle.of_isIsomorphic (hX : X.IsConstructibleBundle)
    (h : X.IsIsomorphic Y) : Y.IsConstructibleBundle where
  separated := hX.separated.of_isIsomorphic h
  exists_models := by
    obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
    obtain ⟨O, hO, h⟩ := hX.exists_models
    refine ⟨fun i => {y | (y.1, g y) ∈ O i}, fun y hy => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (hg.mapsTo y hy))
      exact mem_iUnion.2 ⟨i, hi⟩
    · obtain ⟨hi, B, hB, O', hO', e⟩ := h i
      exact ⟨hg.isOpen_preimage hi, B, hB, O', hO',
        (hf.isIsomorphic_inter hg hgf hfg _).symm.trans e⟩
  isFibreBundle j := (hX.isFibreBundle j).of_isIsomorphic h

/-- A part of a part of a space. -/
theorem inter_inter : (X.inter O).inter O' = X.inter (O ∩ O') := by
  refine SmoothSpace.ext (inter_assoc ..) (inter_assoc ..) (funext₂ fun j k => Set.ext fun c => ?_)
  exact ⟨fun h => ⟨h.1.1, fun v hv => ⟨h.1.2 v hv, h.2 v hv⟩⟩, fun h =>
    ⟨⟨h.1, fun v hv => (h.2 v hv).1⟩, fun v hv => (h.2 v hv).2⟩⟩

/-- An open set of an open part of a space is open in the space. -/
theorem IsOpen.inter (hO : X.IsOpen O) (hO' : (X.inter O).IsOpen O') : X.IsOpen (O ∩ O') := by
  intro j k c hc v hv h
  have hV := hO j k c hc v hv h.1
  have H := hO' j k _ ⟨restrict_mem_smooth hc (inter_subset_left (t := {w | c.point w ∈ O})),
    fun w hw => hw.2⟩ v ⟨hv, h.1⟩ h.2
  exact hV.and ((nhdsWithin_inter_of_mem' hV).symm.le H)

end HigherFusion.SmoothSpace

end
