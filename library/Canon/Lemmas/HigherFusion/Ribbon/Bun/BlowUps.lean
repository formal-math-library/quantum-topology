import Canon.Lemmas.HigherFusion.Ribbon.Bun.Full
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Resolution
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalBundle
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnzippedSpace

/-!
# The blow-ups of a constructible bundle

A space over the simplex is a constructible bundle if and only if it has blow-ups along the unions
of the lower strata.  The closure of every stratum is blown up to a family of manifolds with walls
over the cube, which is a fibre bundle over the stratum and whose parts over the faces of the cube
are constructible bundles over the lower strata.  A map to the space is smooth if it lifts to the
blow-ups.

## Main definitions

* `HigherFusion.SmoothSpace.IsBlowUp`: the blow-ups of a space over the simplex.

## Main results

* `HigherFusion.SmoothSpace.isConstructibleBundle_iff`
* `HigherFusion.SmoothSpace.IsBlowUp.existsUnique_lift`: smooth maps lift to the blow-ups.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (cube)
open WalledBundle
open UnzippedSpace (ofTotal ofTotal_toTotal proj_ofTotal)

variable {P : ParameterSpace} {n : ℕ}

/-- The blow-ups `U` of the closures of the strata of a space over the simplex.  The map `e` is the
bijection from the points of `U` to those of the space.  The walls are those of the blow-ups, and a
map is smooth if it lifts, near every point, to a smooth map to the blow-up. -/
structure IsBlowUp (X : SmoothSpace P n) (U : UnzippedSpace P n) (e : U.Total → P.Places n) :
    Prop where
  injective : Function.Injective e
  range_eq : range e = X.space
  fst_eq : ∀ z, (e z).1 = U.proj z
  mem_wall_iff : ∀ j (w : (U.unzip j).space), w.1.2 ∈ overStratum P j →
    (e (U.point j w) ∈ X.wall ↔ w.1 ∈ (U.unzip j).wall)
  mem_smooth_iff : ∀ (j : Fin (n + 1)) k (c : Plot P j k), c ∈ X.smooth j k ↔
    ∀ v ∈ c.domain, ∃ F : (Fin k → ℝ) → Fin (U.unzip j).dim → ℝ, ∃ V ∈ 𝓝[c.domain] v,
      ContDiffOn ℝ ∞ F V ∧ ∀ w ∈ V, ∃ h, e (U.point j ⟨(F w, (c.base w).1), h⟩) = c.point w

variable {X : SmoothSpace P n} {U : UnzippedSpace P n} {e : U.Total → P.Places n}

/-- The points of the space are those of the total space of its blow-ups. -/
theorem IsBlowUp.exists_ofTotal_eq (h : X.IsBlowUp U e) {x : P.Places n} (hx : x ∈ X.space) :
    ∃ z : U.toBundle.TotalSpace, e (ofTotal z) = x := by
  obtain ⟨u, rfl⟩ := h.range_eq.ge hx
  exact (U.bijective_ofTotal.2 u).imp fun _ => congrArg e

/-- The bijection of the points of a space and of the total space of its blow-ups is smooth in both
directions. -/
theorem IsBlowUp.exists_isSmoothMap (h : X.IsBlowUp U e) :
    ∃ f g, U.toBundle.smoothSpace.IsSmoothMap X f ∧ X.IsSmoothMap U.toBundle.smoothSpace g ∧
      ∀ z : U.toBundle.TotalSpace, ((toPlaces z).1, f (toPlaces z)) = e (ofTotal z) ∧
        ((e (ofTotal z)).1, g (e (ofTotal z))) = toPlaces z := by
  have hb (z : U.toBundle.TotalSpace) : (e (ofTotal z)).1 = (toPlaces z).1 :=
    (h.fst_eq _).trans (proj_ofTotal z)
  have hi : Function.Injective fun z : U.toBundle.TotalSpace => e (ofTotal z) :=
    h.injective.comp U.bijective_ofTotal.1
  let f : P.Places n → Place := Function.extend toPlaces (fun z => (e (ofTotal z)).2) default
  have hf (z : U.toBundle.TotalSpace) : ((toPlaces z).1, f (toPlaces z)) = e (ofTotal z) :=
    Prod.ext (hb z).symm (toPlaces_injective.extend_apply (fun z => (e (ofTotal z)).2) _ z)
  let g : P.Places n → Place := Function.extend (fun z => e (ofTotal z)) (fun z => (toPlaces z).2)
    default
  have hg (z : U.toBundle.TotalSpace) : ((e (ofTotal z)).1, g (e (ofTotal z))) = toPlaces z :=
    Prod.ext (hb z) (hi.extend_apply (fun z => (toPlaces z).2) _ z)
  have hX (z : U.toBundle.TotalSpace) : e (ofTotal z) ∈ X.space := h.range_eq.le ⟨_, rfl⟩
  obtain ⟨F, hF, hFf⟩ := SmoothSpace.exists_isSmoothMap (X := U.toBundle.smoothSpace) (Y := X)
    (f := f) (by rintro _ ⟨z, rfl⟩; exact hf z ▸ hX z)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hf z ▸ (h.mem_wall_iff z.1 ⟨z.2.1, z.2.2.1⟩ z.2.2.2).2 hz)
    fun j k c hc => (h.mem_smooth_iff j k _).2 fun v hv => by
      obtain ⟨F, V, hV, hF, H⟩ := hc v hv
      refine ⟨F, V, hV, hF, fun w hw => ?_⟩
      obtain ⟨hw', H⟩ := H w hw
      exact ⟨hw', (congrArg e (ofTotal_toTotal ⟨_, hw'⟩)).symm.trans
        ((hf _).symm.trans (congrArg (fun y => (y.1, f y)) H))⟩
  obtain ⟨G, hG, hGg⟩ := SmoothSpace.exists_isSmoothMap (X := X) (Y := U.toBundle.smoothSpace)
    (f := g) (fun x hx => by obtain ⟨z, rfl⟩ := h.exists_ofTotal_eq hx; exact hg z ▸ ⟨z, rfl⟩)
    (fun x hx => by
      obtain ⟨z, rfl⟩ := h.exists_ofTotal_eq (X.wall_subset hx)
      exact hg z ▸ ⟨z, (h.mem_wall_iff z.1 ⟨z.2.1, z.2.2.1⟩ z.2.2.2).1 hx, rfl⟩)
    fun j k c hc v hv => by
      obtain ⟨F, V, hV, hF, H⟩ := (h.mem_smooth_iff j k c).1 hc v hv
      refine ⟨F, V, hV, hF, fun w hw => ?_⟩
      obtain ⟨hw', H⟩ := H w hw
      exact ⟨hw', (hg _).symm.trans (congrArg (fun y => (y.1, g y))
        ((congrArg e (ofTotal_toTotal ⟨_, hw'⟩)).trans H))⟩
  exact ⟨F, G, hF, hG, fun z => ⟨hFf ⟨z, rfl⟩ ▸ hf z, hGg (hX z) ▸ hg z⟩⟩

/-- A space is isomorphic to the total space of its blow-ups. -/
theorem IsBlowUp.isIsomorphic (h : X.IsBlowUp U e) : U.toBundle.smoothSpace.IsIsomorphic X := by
  obtain ⟨f, g, hf, hg, H⟩ := h.exists_isSmoothMap
  refine ⟨f, g, hf, hg, ?_, fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (congrArg g (H z).1).trans (Prod.mk.inj (H z).2).2
  · obtain ⟨z, rfl⟩ := h.exists_ofTotal_eq hx
    exact (congrArg f (H z).2).trans (Prod.mk.inj (H z).1).2

/-- The unzips of a resolved bundle are blow-ups of every space that is isomorphic to its total
space. -/
theorem IsIsomorphic.exists_isBlowUp {B : WalledBundle P n} (h : X.IsIsomorphic B.smoothSpace) :
    ∃ e, X.IsBlowUp (B.toUnzippedSpace.copy (.refl _)) e := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  have hf' (z : B.TotalSpace) : ((toPlaces z).1, f ((toPlaces z).1, g (toPlaces z))) = toPlaces z :=
    Prod.ext rfl (hfg _ ⟨z, rfl⟩)
  have hg' {x} (hx : x ∈ X.space) : (x.1, g (x.1, f x)) = x := Prod.ext rfl (hgf x hx)
  have he (z : B.TotalSpace) : ((toPlaces z).1, g (toPlaces z)) ∈ X.space := hg.mapsTo _ ⟨z, rfl⟩
  refine ⟨fun z => ((toPlaces z).1, g (toPlaces z)), fun z z' hz => ?_,
    (range_subset_iff.2 he).antisymm fun x hx => ?_, fun _ => rfl, fun j w hw => ?_,
    fun j k c => ⟨fun hc v hv => ?_, fun h => ?_⟩⟩
  · exact toPlaces_injective ((hf' z).symm.trans
      ((congrArg (fun y => (y.1, f y)) hz).trans (hf' z')))
  · obtain ⟨z, hz⟩ := hf.mapsTo x hx
    exact ⟨z, (congrArg (fun y => (y.1, g y)) hz).trans (hg' hx)⟩
  · refine (hg.map_mem_wall_iff hf hfg ⟨toTotal w, rfl⟩).trans ?_
    exact toTotal_eq_totalPoint hw ▸ mem_wall_smoothSpace_iff (b := ⟨_, mem_overCube w.2⟩) hw
  · obtain ⟨F, V, hV, hF, H⟩ := hf.map_mem j k c hc v hv
    refine ⟨F, V ∩ c.domain, inter_mem hV self_mem_nhdsWithin, hF.mono inter_subset_left,
      fun w hw => ?_⟩
    obtain ⟨hw', H⟩ := H w hw.1
    exact ⟨hw', (congrArg (fun y => (y.1, g y)) H).trans (hg' (X.mem_space j k c hc w hw.2))⟩
  · refine (hf.map_mem_smooth_iff hg hgf fun v hv => ?_).1 fun v hv => ?_
    · obtain ⟨F, V, hV, hF, H⟩ := h v hv
      obtain ⟨_, H⟩ := H v (mem_of_mem_nhdsWithin hv hV)
      exact H ▸ he _
    · obtain ⟨F, V, hV, hF, H⟩ := h v hv
      refine ⟨F, V, hV, hF, fun w hw => ?_⟩
      obtain ⟨hw', H⟩ := H w hw
      exact ⟨hw', (hf' _).symm.trans (congrArg (fun y => (y.1, f y)) H)⟩

/-- **A space over the simplex is a constructible bundle if and only if it has blow-ups with
constructible links.** -/
theorem isConstructibleBundle_iff [FiniteDimensional ℝ P.Vec] : X.IsConstructibleBundle ↔
    ∃ U e, X.IsBlowUp U e ∧ U.toBundle.HasConstructibleLinks := by
  refine ⟨fun h => ?_, fun ⟨U, e, h, hU⟩ => hU.isConstructibleBundle.of_isIsomorphic h.isIsomorphic⟩
  obtain ⟨B, hB, h⟩ := h.exists_resolution
  obtain ⟨e, he⟩ := h.exists_isBlowUp
  exact ⟨_, e, he, (B.toBundle_copy (.refl _)).symm ▸ hB⟩

/-- **A smooth map lifts to the blow-ups**, in exactly one way. -/
theorem IsBlowUp.existsUnique_lift [FiniteDimensional ℝ P.Vec] (hX : X.IsBlowUp U e)
    {Y : SmoothSpace P n} {V : UnzippedSpace P n} {d : V.Total → P.Places n} (hY : Y.IsBlowUp V d)
    {f : P.Places n → Place} (hf : X.IsSmoothMap Y f) (j : Fin (n + 1)) :
    ∃! h : (P.prod (cube j)).Points (U.unzip j).dim → Fin (V.unzip j).dim → ℝ,
      (U.unzip j).IsSmoothMap (V.unzip j) id (overCube P j) h ∧ ∀ w : (U.unzip j).space,
        ∃ hw, d (V.point j ⟨(h w, w.1.2), hw⟩) = ((e (U.point j w)).1, f (e (U.point j w))) := by
  obtain ⟨φ, _, hφ, -, hφe⟩ := hX.exists_isSmoothMap
  obtain ⟨_, ψ, -, hψ, hψd⟩ := hY.exists_isSmoothMap
  obtain ⟨F, hF, hFe⟩ := SmoothSpace.exists_isSmoothMap (X := U.toBundle.smoothSpace)
    (Y := V.toBundle.smoothSpace) (f := fun x => ψ (x.1, f (x.1, φ x)))
    (fun x hx => hψ.mapsTo _ (hf.mapsTo _ (hφ.mapsTo x hx)))
    (fun x hx => hψ.mapsTo_wall _ (hf.mapsTo_wall _ (hφ.mapsTo_wall x hx)))
    fun j k c hc => hψ.map_mem j k _ (hf.map_mem j k _ (hφ.map_mem j k c hc))
  obtain ⟨h, hh, hc, ht⟩ := exists_isSmoothMap_lift hF
  have key (w : (U.toBundle.unzip j).space) :
      d (V.point j (unzipMap hh j w)) = ((e (U.point j w)).1, f (e (U.point j w))) := by
    have h₁ : e (ofTotal (toTotal w)) = e (U.point j w) := congrArg e (ofTotal_toTotal w)
    have h₂ := (hφe (toTotal w)).1.trans h₁
    obtain ⟨z, hz⟩ := hY.exists_ofTotal_eq (hf.mapsTo _ (h₁ ▸ hX.range_eq.le ⟨_, rfl⟩))
    have h₃ : totalMap hh (toTotal w) = z := toPlaces_injective <| by
      rw [ht, hFe ⟨_, rfl⟩, ← (hψd z).2, hz, ← h₂]
    exact (congrArg d (ofTotal_toTotal (unzipMap hh j w)).symm).trans ((congrArg (fun z =>
      d (ofTotal z)) ((totalMap_toTotal hh ((continuous_totalMap_iff hh).1 hc) w).symm.trans
        h₃)).trans hz)
  refine ⟨h j, ⟨hh j, fun w => ⟨_, key w⟩⟩, fun h' ⟨hh', H⟩ => funext fun w => ?_⟩
  by_cases hw : w ∈ (U.unzip j).space
  · have hc {h : (P.prod (cube j)).Points (U.unzip j).dim → Fin (V.unzip j).dim → ℝ}
        (hh : (U.unzip j).IsSmoothMap (V.unzip j) id (overCube P j) h) :
        Continuous fun w : (U.toBundle.unzip j).space => h w.1 :=
      hh.continuousOn_map.comp_continuous continuous_subtype_val fun w => ⟨w.2, mem_overCube w.2⟩
    refine eq_of_stratum (hc hh') (hc (hh j)) (fun w hw => ?_) ⟨w, hw⟩
    obtain ⟨hw', H⟩ := H w
    exact congrArg (fun z => z.1.1) (V.eq_of_point_eq (fun l => (hw l).1)
      (hY.injective (H.trans (key w).symm)))
  · exact (hh'.eq_zero w fun h => hw h.1).trans ((hh j).eq_zero w fun h => hw h.1).symm

end HigherFusion.SmoothSpace

end
