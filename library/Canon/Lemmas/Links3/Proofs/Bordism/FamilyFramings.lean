/-
Framings of families of submanifolds, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.Bordism.LocalFamilies
import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Framings of families as a tangential structure

A framing of a submanifold is a basis of its tangent space at every point, which depends
continuously on the point.  Officially it is the tangential structure that is given by the frames
and the planes that they span.  In the proofs framings are a presheaf on the families of
`n`-manifolds over the simplices, a family being a subset of `ℝ^∞ × ℝ^n` over the simplex.  For the
families of submanifolds of `ℝ^r × ℝ^n` the framings of the proofs are, by their graphs, the
official ones, and the maps of the presheaf pull the graphs back.

## Main definitions

* `Published3.Links.FamilyFramings.Frame r n`: the `n`-frames of `ℝ^r × ℝ^n`.
* `Published3.Links.FamilyFramings.graph r φ`: the graph of a framing.

## Main results

* `Published3.Links.FamilyFramings.existsUnique_graph_eq_iff`: framings as a tangential structure.
* `Published3.Links.FamilyFramings.graph_pull`: the maps of the presheaf of framings.
-/

open Canon.Bordism CategoryTheory Filter HigherBord Set
open Published2.Links.ManifoldSpace Published3.Links.LocalFamilies
open scoped Topology

noncomputable section

namespace Published3.Links.FamilyFramings

variable {r n : ℕ} {a b : SimplexCategory} {T : Set (Point n a.len)}

/-- The `n`-frames of `ℝ^r × ℝ^n`. -/
abbrev Frame (r n : ℕ) : Type :=
  {v : Fin n → (Fin r → ℝ) × (Fin n → ℝ) // LinearIndependent ℝ v}

/-- The plane that a frame spans.  A framing is a tangential structure for this map. -/
def Frame.plane (v : Frame r n) : Submodule ℝ ((Fin r → ℝ) × (Fin n → ℝ)) :=
  Submodule.span ℝ (range v.1)

variable (r) in
/-- The graph of a framing at a parameter: the points of `ℝ^r × ℝ^n` that belong to the family, with
their frames. -/
def graph (φ : Framing T) (s : Canon.TopologicalSimplex a.len) :
    Set (((Fin r → ℝ) × (Fin n → ℝ)) × Frame r n) :=
  {z | ∃ h : inclPoint r (z.1, s) ∈ T, ∀ i, φ.vec ⟨_, h⟩ i = inclLinear n r (z.2.1 i)}

theorem inclLinear_injective : Function.Injective (inclLinear n r) :=
  Function.LeftInverse.injective projLinear_inclLinear

/-- The vectors of a framing of a family in `ℝ^r × ℝ^n` belong to this space. -/
theorem inclLinear_projLinear_vec (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) (φ : Framing T) (p : T)
    (i : Fin n) : inclLinear n r (projLinear n r (φ.vec p i)) = φ.vec p i := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, rfl⟩ := exists_inclPoint (hr p hp)
  have h1 := (φ.span_eq ⟨_, hp⟩).le (Submodule.subset_span (mem_range_self i))
  rw [verticalTangent_inclPoint hr] at h1
  obtain ⟨w, -, hw⟩ := h1
  rw [← hw]
  exact congrArg (inclLinear n r) (projLinear_inclLinear w)

/-- The frame at a point. -/
def frameAt (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) (φ : Framing T) (p : T) : Frame r n :=
  ⟨fun i => projLinear n r (φ.vec p i), .of_comp (inclLinear n r).toLinearMap (by
    convert φ.linearIndependent p using 1
    exact funext fun i => inclLinear_projLinear_vec hr φ p i)⟩

theorem mem_graph_iff (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) {φ : Framing T}
    {s : Canon.TopologicalSimplex a.len} {x : (Fin r → ℝ) × (Fin n → ℝ)} {v : Frame r n} :
    (x, v) ∈ graph r φ s ↔ ∃ h : inclPoint r (x, s) ∈ T, frameAt hr φ ⟨_, h⟩ = v :=
  exists_congr fun _ => ⟨fun h => Subtype.ext (funext fun i =>
    (congrArg (projLinear n r) (h i)).trans (projLinear_inclLinear _)), fun h i =>
      (inclLinear_projLinear_vec hr φ _ i).symm.trans
        (congrArg (inclLinear n r) (congrFun (congrArg Subtype.val h) i))⟩

/-- The points of the graph are those of the family. -/
theorem fst_image_graph (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) (φ : Framing T)
    (s : Canon.TopologicalSimplex a.len) :
    Prod.fst '' graph r φ s = {x | inclPoint r (x, s) ∈ T} := by
  ext x
  refine ⟨?_, fun h => ⟨(x, _), (mem_graph_iff hr).2 ⟨h, rfl⟩, rfl⟩⟩
  rintro ⟨⟨x, v⟩, hv, rfl⟩
  exact ((mem_graph_iff hr).1 hv).1

/-- The tangent spaces of a family of submanifolds of `ℝ^r × ℝ^n`. -/
theorem verticalTangent_eq (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0)
    (hT : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' T)) {s : Canon.TopologicalSimplex a.len}
    {x : (Fin r → ℝ) × (Fin n → ℝ)} (hx : inclPoint r (x, s) ∈ T) :
    verticalTangent T (inclPoint r (x, s)) =
      (tangentSpace {x | inclPoint r (x, s) ∈ T} x).map (inclLinear n r).toLinearMap := by
  have hS : IsSubmanifold n {x | inclPoint r (x, s) ∈ T} := fun y hy =>
    have ⟨c, f, hc, hf⟩ := (isFibrewiseSubmanifold_iff
      (M := fun s => {x | inclPoint r (x, s) ∈ T})).1 hT s y hy
    ⟨c, f s, hc, hf.isLocalEquation⟩
  rw [verticalTangent_inclPoint hr, ← tangentSpan_eq_tangentSpace hS hx]
  rfl

/-- The frame depends continuously on the point. -/
theorem continuous_frameAt (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) (φ : Framing T) :
    Continuous (frameAt hr φ) :=
  (continuous_pi fun i => (projLinear n r).continuous.comp
    ((continuous_apply i).comp φ.continuous_vec)).subtype_mk _

/-- **Framings are a tangential structure.**  The graph of a framing of a family of submanifolds of
`ℝ^r × ℝ^n` is officially, near each point, a continuous family of submanifolds with structure. -/
theorem isLocalFamily_graph (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0)
    (hT : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' T)) (φ : Framing T) :
    IsLocalFamily n Frame.plane (graph r φ) := by
  refine (isLocalFamily_iff (convex_stdSimplex ℝ _)).2 ⟨fun hv hv' => ?_, ?_,
    fun {s x v} hv O hO => ?_, fun {s x v} hv => ?_⟩
  · obtain ⟨h, rfl⟩ := (mem_graph_iff hr).1 hv
    obtain ⟨-, rfl⟩ := (mem_graph_iff hr).1 hv'
    rfl
  · convert hT using 1
    ext q
    exact Set.ext_iff.1 (fst_image_graph hr φ q.2) q.1
  · obtain ⟨h, rfl⟩ := (mem_graph_iff hr).1 hv
    have h1 := (continuous_frameAt hr φ).continuousAt.eventually hO
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    have h2 : Continuous fun z : Canon.TopologicalSimplex a.len × ((Fin r → ℝ) × (Fin n → ℝ)) =>
        inclPoint r (z.2, z.1) := (continuous_inclPoint r).comp continuous_swap
    filter_upwards [(h2.tendsto (s, x)).eventually h1] with z hz v' hv'
    obtain ⟨h', rfl⟩ := (mem_graph_iff hr).1 hv'
    exact hz ⟨_, h'⟩ rfl
  · obtain ⟨h, hv⟩ := hv
    refine Submodule.map_injective_of_injective inclLinear_injective ?_
    rw [fst_image_graph hr, ← verticalTangent_eq hr hT h, ← φ.span_eq ⟨_, h⟩, Frame.plane,
      Submodule.map_span, ← range_comp]
    exact congrArg (fun w => Submodule.span ℝ (range w)) (funext hv)

/-- Every tangential structure comes from a framing. -/
theorem exists_graph_eq (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0)
    (hT : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' T))
    {W : Canon.TopologicalSimplex a.len → Set (((Fin r → ℝ) × (Fin n → ℝ)) × Frame r n)}
    (hW : IsLocalFamily n Frame.plane W)
    (hWT : ∀ s, Prod.fst '' W s = {x | inclPoint r (x, s) ∈ T}) :
    ∃ φ : Framing T, graph r φ = W := by
  have h0 (p : T) : inclPoint r (projLinear n r p.1.1, p.1.2) = p :=
    inclPoint_projLinear (hr p p.2)
  have h1 (p : T) : ∃ v, (projLinear n r p.1.1, v) ∈ W p.1.2 := by
    obtain ⟨⟨x, v⟩, hv, hx⟩ := (hWT p.1.2).superset
      (show inclPoint r (projLinear n r p.1.1, p.1.2) ∈ T from (h0 p).symm ▸ p.2)
    exact ⟨v, hx ▸ hv⟩
  choose F hF using h1
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun p O hO => mem_map.2 ?_
    have h2 : Continuous fun p : T => (p.1.2, projLinear n r p.1.1) := by fun_prop
    filter_upwards [(h2.tendsto p).eventually (hW.eventually_mem (hF p) hO)] with q hq
    exact hq _ (hF q)
  refine ⟨⟨fun p i => inclLinear n r ((F p).1 i), ?_, fun p => ?_, fun p => ?_⟩, ?_⟩
  · exact continuous_pi fun i => (inclLinear n r).continuous.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp hc))
  · exact (F p).2.map' (inclLinear n r).toLinearMap (LinearMap.ker_eq_bot.2 inclLinear_injective)
  · have h2 := hW.tangentSpace_eq (hF p)
    have h3 := verticalTangent_eq hr hT (s := p.1.2) (x := projLinear n r p.1.1)
      ((h0 p).symm ▸ p.2)
    rw [h0, ← hWT, h2, Frame.plane, Submodule.map_span, ← range_comp] at h3
    exact h3.symm
  · funext s
    ext ⟨x, v⟩
    have h2 : projLinear n r (inclPoint r (x, s)).1 = x := by
      rw [inclPoint_eq, projLinear_inclLinear]
    have h3 (h : inclPoint r (x, s) ∈ T) : (x, F ⟨_, h⟩) ∈ W s := by
      have h4 := hF ⟨_, h⟩
      rwa [h2] at h4
    constructor
    · rintro ⟨h, hv⟩
      have h4 : F ⟨_, h⟩ = v := Subtype.ext (funext fun i => inclLinear_injective (hv i))
      exact h4 ▸ h3 h
    · intro hv
      have h : inclPoint r (x, s) ∈ T := (hWT s).subset ⟨_, hv, rfl⟩
      exact ⟨h, fun i => by rw [← hW.eq_of_mem (h3 h) hv]⟩

/-- A framing is determined by its graph. -/
theorem graph_injective (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0) :
    Function.Injective (graph r : Framing T → _) := fun φ ψ h =>
  Framing.ext (funext₂ fun ⟨p, hp⟩ i => by
    obtain ⟨⟨x, s⟩, rfl⟩ := exists_inclPoint (hr p hp)
    obtain ⟨_, h1⟩ := (congrFun h s).subset ((mem_graph_iff hr).2 ⟨hp, rfl⟩)
    exact (inclLinear_projLinear_vec hr φ ⟨_, hp⟩ i).symm.trans (h1 i).symm)

/-- **Framings of families.**  For a family of submanifolds of `ℝ^r × ℝ^n` over a simplex the
framings of the proofs are, by their graphs, officially the tangential structures of frames: a set
over the simplex is the graph of exactly one framing if and only if it is, near each of its points,
a continuous family of submanifolds with such a structure, whose points are those of the family. -/
theorem existsUnique_graph_eq_iff (hr : ∀ p ∈ T, ∀ j, r ≤ j → p.1.1 j = 0)
    (hT : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' T))
    {W : Canon.TopologicalSimplex a.len → Set (((Fin r → ℝ) × (Fin n → ℝ)) × Frame r n)} :
    (∃! φ : Framing T, graph r φ = W) ↔
      IsLocalFamily n Frame.plane W ∧ ∀ s, Prod.fst '' W s = {x | inclPoint r (x, s) ∈ T} := by
  refine ⟨fun ⟨φ, h, _⟩ => h ▸ ⟨isLocalFamily_graph hr hT φ, fst_image_graph hr φ⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨φ, rfl⟩ := exists_graph_eq hr hT h1 h2
  exact ⟨φ, rfl, fun ψ hψ => graph_injective hr hψ⟩

/-- **Restriction of framings.**  Along an open pullback of families the graph of a framing is
pulled back: at a parameter it is the part of the graph at the image of the parameter whose points
belong to the new family. -/
theorem graph_pull {f : a ⟶ b} {T' : Set (Point n b.len)} (h : IsOpenPullback f T T')
    (φ : Framing T') (s : Canon.TopologicalSimplex a.len) : graph r (φ.pull h) s =
      {z ∈ graph r φ (Canon.TopologicalSimplex.map f s) | inclPoint r (z.1, s) ∈ T} := by
  ext z
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(h _ h1).1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩

end Published3.Links.FamilyFramings
