import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalRestrictions

/-!
# Restrictions of constructible bundles

Constructible bundles restrict to constructible bundles, along smooth maps of the parameters and
along the operators of the simplex.

## Main results

* `HigherFusion.SmoothSpace.IsConstructibleBundle.pull`
* `HigherFusion.SmoothSpace.IsConstructibleBundle.reindex`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (unzipMap unzipMap_mem unzipMap_mem_Ioc simplexPoint_unzipMap)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam)

variable {P Q : ParameterSpace} {k m n : ℕ}

namespace Plot

/-- The base of a smooth map depends continuously on the point. -/
theorem continuousOn_base {j : ℕ} (c : Plot P j k) : ContinuousOn c.base c.domain :=
  IsInducing.subtypeVal.continuousOn_iff.2
    (((P.prod (cube j)).continuous_retract.comp_continuousOn c.contDiffOn.continuousOn).congr
      fun v _ => ((P.prod (cube j)).retract_vec (c.base v)).symm)

/-- The point of the simplex with its parameter depends continuously on the point. -/
theorem continuousOn_point {j : Fin (n + 1)} (c : Plot P j k) :
    ContinuousOn (fun v => (c.point v).1) c.domain := by
  have h : Continuous (overSimplex (P := P) j) :=
    (continuous_fst.comp continuous_subtype_val).prodMk ((Region.continuous_simplexPoint j).comp'
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  exact h.comp_continuousOn c.continuousOn_base

/-- The map to the places over other parameters and another simplex. -/
abbrev restrict {j : Fin (m + 1)} (c : Plot P j k) {g : P.Point → Q.Point} (hg : IsSmooth g)
    (θ : Fin (m + 1) →o Fin (n + 1)) : Plot Q (θ j) k :=
  (c.along (isSmooth_unzipParam θ j) fun _ h => unzipMap_mem θ j h).along
    (isSmooth_pullParam hg (θ j)) fun _ h => h

/-- The points of this map. -/
theorem point_restrict {j : Fin (m + 1)} (c : Plot P j k) {g : P.Point → Q.Point}
    (hg : IsSmooth g) (θ : Fin (m + 1) →o Fin (n + 1)) (v : Fin k → ℝ) :
    (c.restrict hg θ).point v =
      ((g (c.point v).1.1, stdSimplex.map θ (c.point v).1.2), (c.point v).2) :=
  congrArg (fun s => ((g (c.base v).1.1, s), c.place v))
    (simplexPoint_unzipMap θ j ⟨_, (c.base v).2⟩)

end Plot

namespace SmoothSpace

/-- The points over an open set of the base form an open set. -/
theorem isOpen_base (X : SmoothSpace P n) {U : Set (P.Point × stdSimplex ℝ (Fin (n + 1)))}
    (hU : _root_.IsOpen U) : X.IsOpen {x | x.1 ∈ U} := fun _ _ c _ v hv h =>
  (c.continuousOn_point v hv).eventually (hU.mem_nhds h)

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (X : SmoothSpace P n) (θ : Fin (m + 1) →o Fin (n + 1))
    (φ : Fin (l + 1) →o Fin (m + 1)) : X.reindex (θ.comp φ) = (X.reindex θ).reindex φ := by
  have h (s : stdSimplex ℝ (Fin (l + 1))) :
      stdSimplex.map (θ.comp φ) s = stdSimplex.map θ (stdSimplex.map φ s) :=
    (stdSimplex.map_comp_apply φ θ s).symm
  refine SmoothSpace.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_) (funext fun j =>
    funext fun k => Set.ext fun c => iff_of_eq (congrArg (· ∈ X.smooth (θ (φ j)) k) ?_))
  · exact iff_of_eq (congrArg (fun s => ((x.1.1, s), x.2) ∈ X.space) (h x.1.2))
  · exact iff_of_eq (congrArg (fun s => ((x.1.1, s), x.2) ∈ X.wall) (h x.1.2))
  · exact (Plot.mk.injEq ..).mpr ⟨rfl, funext fun v => Subtype.ext (Prod.ext rfl
      (Region.unzipMap_comp θ φ j (c.base v).1.2)), rfl⟩

/-- Smooth maps restrict along smooth maps of the parameters. -/
theorem IsSmoothMap.pull {X Y : SmoothSpace Q n} {f : Q.Places n → Place} (h : X.IsSmoothMap Y f)
    {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (X.pull g hg).IsSmoothMap (Y.pull g hg) fun x => f ((g x.1.1, x.1.2), x.2) :=
  ⟨fun _ => h.eq_default _, fun _ => h.mapsTo _, fun _ => h.mapsTo_wall _,
    fun j k _ => h.map_mem j k _⟩

/-- Smooth maps restrict along operators of the simplex. -/
theorem IsSmoothMap.reindex {X Y : SmoothSpace P n} {f : P.Places n → Place}
    (h : X.IsSmoothMap Y f) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (X.reindex θ).IsSmoothMap (Y.reindex θ) fun x => f ((x.1.1, stdSimplex.map θ x.1.2), x.2) :=
  ⟨fun _ => h.eq_default _, fun _ => h.mapsTo _, fun _ => h.mapsTo_wall _, fun j k c hc =>
    (congrArg (· ∈ Y.smooth (θ j) k) ((Plot.mk.injEq ..).mpr ⟨rfl, rfl, funext fun v =>
      congrArg (fun s => f (((c.base v).1.1, s), c.place v))
        (simplexPoint_unzipMap θ j ⟨_, (c.base v).2⟩)⟩)).mp (h.map_mem (θ j) k _ hc)⟩

section

variable {X : SmoothSpace Q n} {g : P.Point → Q.Point} (hg : IsSmooth g)
  (θ : Fin (m + 1) →o Fin (n + 1)) {O : Set (Q.Places n)}

/-- The points of the restriction over an open set of the space form an open set. -/
theorem IsOpen.restrict (hO : X.IsOpen O) : ((X.pull g hg).reindex θ).IsOpen
    {x | ((g x.1.1, stdSimplex.map θ x.1.2), x.2) ∈ O} := fun j k c hc v hv h => by
  have := hO (θ j) k (c.restrict hg θ) hc v hv ((c.point_restrict hg θ v).symm ▸ h)
  simp only [Plot.point_restrict] at this
  exact this

/-- The restriction of a part of the space. -/
theorem inter_restrict (X : SmoothSpace Q n) (O : Set (Q.Places n)) :
    ((X.inter O).pull g hg).reindex θ = ((X.pull g hg).reindex θ).inter
      {x | ((g x.1.1, stdSimplex.map θ x.1.2), x.2) ∈ O} :=
  SmoothSpace.ext rfl rfl (funext fun _ => funext fun _ => Set.ext fun c => and_congr_right fun _ =>
    forall₂_congr fun v _ => iff_of_eq (congrArg (· ∈ O) (c.point_restrict hg θ v)))

/-- The restriction of a separated space is separated. -/
theorem IsSeparated.restrict (h : X.IsSeparated) :
    ((X.pull g hg).reindex θ).IsSeparated := fun x hx y hy hxy => by
  by_cases hb : x.1 = y.1
  · obtain ⟨O, O', hO, hO', hx', hy', hd⟩ := h _ hx _ hy fun e =>
      hxy (Prod.ext hb (congrArg Prod.snd e :))
    exact ⟨_, _, hO.restrict hg θ, hO'.restrict hg θ, hx', hy', hd.preimage _⟩
  · have := P.t2Space
    obtain ⟨U, U', hU, hU', hx', hy', hd⟩ := t2_separation hb
    exact ⟨_, _, isOpen_base _ hU, isOpen_base _ hU', hx', hy', hd.preimage _⟩

/-- The restriction of a fibre bundle over a stratum is a fibre bundle. -/
theorem IsFibreBundle.restrict {j : Fin (m + 1)} (h : X.IsFibreBundle (θ j)) :
    ((X.pull g hg).reindex θ).IsFibreBundle j := fun b hb => by
  let φ (b : overCube P j) : overCube Q (θ j) :=
    ⟨(g b.1.1, unzipMap θ j b.1.2), unzipMap_mem θ j b.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk (((isSmooth_pullParam hg (θ j)).comp
    (isSmooth_unzipParam θ j)).continuous.comp continuous_subtype_val) _
  have e (b : overCube P j) : overSimplex (θ j) (φ b) =
      (g (overSimplex j b).1, stdSimplex.map θ (overSimplex j b).2) :=
    congrArg (Prod.mk _) (simplexPoint_unzipMap θ j ⟨_, b.2⟩)
  obtain ⟨V, hV, τ, h₁, h₂⟩ := h (φ b) (unzipMap_mem_Ioc θ j hb)
  refine ⟨φ ⁻¹' V, hφ.continuousAt hV, fun x => τ ((g x.1.1, stdSimplex.map θ x.1.2), x.2),
    fun b' hb' hs => ?_, fun k c hc => ?_⟩
  · have := h₁ (φ b') hb' (unzipMap_mem_Ioc θ j hs)
    simp only [e] at this
    exact this
  · have := h₂ k (c.restrict hg θ) fun v hv => ⟨(hc v hv).1, unzipMap_mem_Ioc θ j (hc v hv).2.1,
      (c.point_restrict hg θ v).symm ▸ (hc v hv).2.2⟩
    simp only [Plot.point_restrict] at this
    exact this

/-- Constructible bundles restrict to other parameters and to other simplices. -/
theorem IsConstructibleBundle.restrict (h : X.IsConstructibleBundle) :
    ((X.pull g hg).reindex θ).IsConstructibleBundle where
  separated := h.separated.restrict hg θ
  exists_models := by
    obtain ⟨O, hc, H⟩ := h.exists_models
    refine ⟨fun i => {x | ((g x.1.1, stdSimplex.map θ x.1.2), x.2) ∈ O i}, fun x hx => ?_,
      fun i => ⟨(H i).1.restrict hg θ, ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
      exact mem_iUnion.2 ⟨i, hi⟩
    obtain ⟨-, B, hB, O', hO', f, f', hf, hf', h₁, h₂⟩ := H i
    refine ⟨(B.pull g hg).reindex θ, (hB.pull hg).reindex θ, _,
      (B.smoothSpace_pull_reindex hg θ).symm ▸ hO'.restrict hg θ, ?_⟩
    rw [B.smoothSpace_pull_reindex hg θ, ← inter_restrict, ← inter_restrict]
    exact ⟨_, _, (hf.pull hg).reindex θ, (hf'.pull hg).reindex θ, fun x => h₁ _, fun x => h₂ _⟩
  isFibreBundle j := (h.isFibreBundle (θ j)).restrict hg θ

end

/-- Constructible bundles restrict along smooth maps of the parameters. -/
theorem IsConstructibleBundle.pull {X : SmoothSpace Q n} (h : X.IsConstructibleBundle)
    {g : P.Point → Q.Point} (hg : IsSmooth g) : (X.pull g hg).IsConstructibleBundle :=
  (X.pull g hg).reindex_id ▸ h.restrict hg OrderHom.id

/-- Constructible bundles restrict along operators of the simplex. -/
theorem IsConstructibleBundle.reindex {X : SmoothSpace P n} (h : X.IsConstructibleBundle)
    (θ : Fin (m + 1) →o Fin (n + 1)) : (X.reindex θ).IsConstructibleBundle :=
  h.restrict (g := id) P.contDiff_vec_retract θ

end SmoothSpace

end HigherFusion

end
