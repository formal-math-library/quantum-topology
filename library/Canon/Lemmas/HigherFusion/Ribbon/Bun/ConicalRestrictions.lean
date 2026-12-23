import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Restrictions

/-!
# Restrictions of conically smooth families

Conically smooth families of manifolds with walls restrict along smooth maps of the parameters, and
an isomorphism of spaces that are smooth across their walls is an isomorphism of their conically
smooth structures.

## Main results

* `HigherFusion.SmoothSpace.IsConicallySmooth.pull`
* `HigherFusion.SmoothSpace.bend_pull`, `HigherFusion.SmoothSpace.IsSmoothMap.bend`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (cube IsSmooth)
open ConstructibleBundle (isSmooth_pullParam)

variable {P Q : ParameterSpace} {k : ℕ} {j : Fin 1}

/-- A map to a restriction of a space is one-sided if the map to the space is so. -/
theorem isOneSided_pull {X : SmoothSpace Q 0} {g : P.Point → Q.Point} (hg : IsSmooth g)
    {c : Plot P j k} {v : Fin k → ℝ} : (X.pull g hg).IsOneSided c v ↔
      X.IsOneSided (c.along (isSmooth_pullParam hg j) fun _ h => h) v := by
  refine or_congr Iff.rfl ⟨fun ⟨d, hd, h⟩ => ⟨_, hd, h.mono fun z ⟨h₁, h₂, h₃⟩ => ⟨h₁, ?_, h₃⟩⟩,
    fun ⟨d, hd, h⟩ => ⟨⟨{w | Fin.init w ∈ c.domain ∧ w ∈ d.domain ∧ d.base w =
      (c.along (isSmooth_pullParam hg j) fun _ h => h).base (Fin.init w)},
        fun w => c.base (Fin.init w), d.place, ?_⟩, ?_, ?_⟩⟩
  · exact congrArg (fun b : overCube P j => (⟨(g b.1.1, b.1.2), b.2⟩ : overCube Q j)) h₂
  · have hi : ContDiff ℝ ∞ fun w : Fin (k + 1) → ℝ => (Fin.init w : Fin k → ℝ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (Fin.castSucc i)
    exact c.contDiffOn.comp hi.contDiffOn fun w hw => hw.1
  · exact X.mem_smooth j _ _ fun w hw => ⟨d, hd, eventually_mem_nhdsWithin.mono fun w hw =>
      ⟨hw.2.1, hw.2.2, rfl⟩⟩
  · filter_upwards [h, eventually_mem_nhdsWithin.prod_inl _] with z ⟨h₁, h₂, h₃, h₄⟩ hz
    have e : (Fin.init (Fin.snoc z.1 z.2 : Fin (k + 1) → ℝ) : Fin k → ℝ) = z.1 := Fin.init_snoc _ _
    refine ⟨⟨e.symm ▸ hz, h₁, e.symm ▸ h₂⟩, congrArg c.base e, h₃, fun h => h₄ ?_⟩
    rw [Plot.point, h₂]
    exact (congrArg (fun v => (overSimplex j ((c.along (isSmooth_pullParam hg j) fun _ h => h).base
      v), d.place (Fin.snoc z.1 z.2)) ∈ X.wall) e).mp h

/-- The conically smooth structure restricts along smooth maps of the parameters. -/
theorem bend_pull (X : SmoothSpace Q 0) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (X.pull g hg).bend = X.bend.pull g hg :=
  SmoothSpace.ext rfl rfl (funext fun _ => funext fun _ => Set.ext fun _ =>
    and_congr_right fun _ => forall₂_congr fun _ _ => isOneSided_pull hg)

/-- The isomorphisms of spaces that are smooth across their walls are conically smooth. -/
theorem IsSmoothMap.bend {X Y : SmoothSpace P 0} {f g : P.Places 0 → Place}
    (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap X g) (h : ∀ x ∈ X.space, g (x.1, f x) = x.2) :
    X.bend.IsSmoothMap Y.bend f := by
  refine ⟨hf.eq_default, hf.mapsTo, hf.mapsTo_wall, fun j k c hc => ⟨hf.map_mem j k c hc.1,
    fun v hv => (hc.2 v hv).imp (fun h => h.mono fun w => hf.mapsTo_wall _) fun ⟨d, hd, H⟩ =>
      ⟨d.map f, hf.map_mem _ _ d hd, H.mono fun z ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun hz => ?_,
        fun hz => h₄ ?_⟩⟩⟩⟩
  · exact congrArg f (Prod.ext (congrArg (overSimplex _) h₂) (h₃ hz))
  · exact (congrArg (fun p => ((d.point (Fin.snoc z.1 z.2)).1, p) ∈ X.wall)
      (h _ (X.mem_space _ _ d hd _ h₁))).mp (hg.mapsTo_wall _ hz)

/-- Conically smooth families restrict along smooth maps of the parameters. -/
theorem IsConicallySmooth.pull {Y : SmoothSpace Q 0} (h : Y.IsConicallySmooth)
    {g : P.Point → Q.Point} (hg : IsSmooth g) : (Y.pull g hg).IsConicallySmooth where
  separated := (Y.pull g hg).reindex_id ▸ h.separated.restrict hg OrderHom.id
  exists_charts := by
    obtain ⟨O, hc, H⟩ := h.exists_charts
    refine ⟨fun i => {x | ((g x.1.1, x.1.2), x.2) ∈ O i}, fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
      exact mem_iUnion.2 ⟨i, hi⟩
    · obtain ⟨hO, m, hm, O', hO', f, f', hf, hf', h₁, h₂⟩ := H i
      exact ⟨fun j k c hc v => hO j k _ hc v, m, hm, {x | ((g x.1.1, x.1.2), x.2) ∈ O'},
        fun j k c hc v => hO' j k (c.along (isSmooth_pullParam hg j) fun _ h => h) hc v,
          _, _, hf.pull hg, hf'.pull hg, fun x => h₁ ((g x.1.1, x.1.2), x.2),
            fun x => h₂ ((g x.1.1, x.1.2), x.2)⟩
  isFibreBundle := (Y.pull g hg).reindex_id ▸
    IsFibreBundle.restrict hg OrderHom.id (j := 0) h.isFibreBundle

end HigherFusion.SmoothSpace

end
