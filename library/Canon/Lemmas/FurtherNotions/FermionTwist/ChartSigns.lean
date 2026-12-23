import Canon.Lemmas.Supergeometry.Line.LocalModel
import Canon.Lemmas.Supergeometry.Line.Transition

/-!
# Signs between charts

Two charts of a family of super Euclidean lines differ near each point by an isometry, which
multiplies the odd coordinate by a sign.

## Main definitions

* `FurtherNotions.HasSign p c c' y ε`: near `y` the sign between the charts `c` and `c'` is `ε`.
-/

open TopologicalSpace Set Filter Topology Supermanifold
open SuperCommAlgebra (LinePoint LineIsometry)

noncomputable section

namespace FurtherNotions

variable {L M N S S' : Supermanifold.{0}} {p : Supermanifold.Hom M S} {c c' c'' : LineChart M}
  {y : M.space} {ε ε' : ℤˣ}

/-- Near the point `y` the charts `c` and `c'` differ by an isometry that multiplies the odd
coordinate by the sign `ε`. -/
def HasSign (p : Supermanifold.Hom M S) (c c' : LineChart M) (y : M.space) (ε : ℤˣ) : Prop :=
  ∃ (V : Opens S.space) (g : LineIsometry (S.functions V)),
    c.SendsAt p c' g y ∧ g.sign = ((ε : ℤ) : S.functions V)

theorem exists_hasSign (h : c.IsometricAt p c' y) : ∃ ε, HasSign p c c' y ε := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  obtain ⟨V', hV', hyV, h⟩ := exists_restrict_eq_or g.oddIsometry.sign_mul_sign (hV hy)
  have h' : c.SendsAt p c' (g.map (S.restrict hV')) y :=
    LineChart.SendsAt.congr ⟨W, hc, hc', hV, hy, e⟩ hV' le_rfl hyV
      (lineIsometry_restrict_restrict le_rfl hV' g).symm
  rcases h with h | h
  · exact ⟨1, V', _, h', h.trans (by simp)⟩
  · exact ⟨-1, V', _, h', h.trans (by simp)⟩

theorem HasSign.unique (hc : c.IsOpenEmbedding p) (h : HasSign p c c' y ε)
    (h' : HasSign p c c' y ε') : ε = ε' := by
  obtain ⟨V, g, h, hg⟩ := h
  obtain ⟨V', g', h', hg'⟩ := h'
  obtain ⟨V₂, k, k', hy, e⟩ := h.unique hc h'
  have e' : S.restrict k g.sign = S.restrict k' g'.sign := congrArg LineIsometry.sign e
  rw [hg, hg', map_intCast, map_intCast] at e'
  have := congrArg (S.evalAt (⟨p y, hy⟩ : V₂)) e'
  rw [map_intCast, map_intCast] at this
  exact Units.ext (by exact_mod_cast this)

theorem HasSign.mul (h : HasSign p c c' y ε) (h' : HasSign p c' c'' y ε') :
    HasSign p c c'' y (ε * ε') := by
  obtain ⟨V, g, h, hg⟩ := h
  obtain ⟨V', g', h', hg'⟩ := h'
  refine ⟨_, _, h.mul h', ?_⟩
  change S.restrict _ g'.sign * S.restrict _ g.sign = _
  rw [hg, hg', map_intCast, map_intCast, mul_comm ε, Units.val_mul, Int.cast_mul]

theorem hasSign_self (p : Supermanifold.Hom M S) (hy : y ∈ c.domain) : HasSign p c c y 1 := by
  refine ⟨⊤, 1, ⟨c.domain, le_rfl, le_rfl, le_top, hy, ?_⟩, by simp [LineIsometry.sign]⟩
  exact ((congrArg (LineIsometry.apply · _) (LineIsometry.mapHom _).map_one).trans
    (LineIsometry.apply_one _)).symm

theorem hasSign_flip (p : Supermanifold.Hom M S) (hy : y ∈ c.domain) :
    HasSign p c (c.pullback (parityHom M)) y (-1) := by
  refine ⟨⊤, .reflection (-1) (by rw [map_neg, map_one]) (by rw [neg_mul_neg, one_mul]),
    ⟨c.domain, le_rfl, le_rfl, le_top, hy, LinePoint.ext ?_ ?_⟩, by
      simp [LineIsometry.reflection, LineIsometry.sign]⟩
  · refine (congrArg (M.restrict le_rfl) c.coords.parity_time).trans ?_
    simp [LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
      SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]
  · refine (congrArg (M.restrict le_rfl) c.coords.parity_odd).trans ?_
    simp [LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
      SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]

theorem HasSign.eventually (h : HasSign p c c' y ε) : ∀ᶠ z in 𝓝 y, HasSign p c c' z ε := by
  obtain ⟨V, g, ⟨W, h₁, h₂, hV, hy, e⟩, hg⟩ := h
  filter_upwards [W.2.mem_nhds hy] with z hz
  exact ⟨V, g, ⟨W, h₁, h₂, hV, hz, e⟩, hg⟩

theorem HasSign.pullback {p' : Supermanifold.Hom N S'} {f : Supermanifold.Hom S' S}
    {φ : Supermanifold.Hom N M} (hφ : p.comp φ = f.comp p') {x : N.space}
    (h : HasSign p c c' (φ x) ε) : HasSign p' (c.pullback φ) (c'.pullback φ) x ε := by
  obtain ⟨V, g, ⟨W, hc, hc', hV, hy, e⟩, hg⟩ := h
  have hp : Opens.comap φ.toContinuousMap W ≤ Opens.comap p'.toContinuousMap
      (Opens.comap f.toContinuousMap V) := fun x hx =>
    (congrArg (fun k : Supermanifold.Hom N S => k x ∈ V) hφ).mp (hV hx)
  refine ⟨Opens.comap f.toContinuousMap V, g.map (f.pullTo le_rfl),
    ⟨Opens.comap φ.toContinuousMap W, fun x hx => hc hx, fun x hx => hc' hx, hp, hy, ?_⟩, ?_⟩
  · have k (c : LineChart M) (hc : W ≤ c.domain) :
        (c.coords.map (M.restrict hc)).map (φ.pullTo le_rfl) =
        (c.pullback φ).coords.map (N.restrict fun x hx => hc hx) :=
      LinePoint.ext (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time)
        (φ.pullTo_comp_restrict le_rfl hc)) (congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
          r c.coords.odd) (φ.pullTo_comp_restrict le_rfl hc))
    have h₁ := congrArg (LinePoint.map (φ.pullTo (W := Opens.comap φ.toContinuousMap W) le_rfl)) e
    rw [LineIsometry.map_apply, k, k, LineIsometry.map_map] at h₁
    rw [h₁, LineIsometry.map_map]
    refine congrArg (fun r => LineIsometry.apply (LineIsometry.map r g) _) ?_
    exact (p.pullTo_comp_pullTo φ hV le_rfl).trans ((Hom.pullTo_congr hφ _ hp).trans
      (f.pullTo_comp_pullTo p' le_rfl hp).symm)
  · change f.pullTo le_rfl g.sign = _
    rw [hg, map_intCast]

end FurtherNotions

end
