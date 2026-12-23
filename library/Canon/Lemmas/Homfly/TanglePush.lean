/-
Framed tangles over a plane surface, moved by families of diffeomorphisms with small support.
-/
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Tangles moved by ambient families

A family of diffeomorphisms of three-space that starts at the identity, with support over the
surface and off the ends of a framed tangle, carries the tangle to an isotopic one.

## Main definitions and results

* `Homfly.FramedCurves.carry J L`: the curves `L` carried by `J`, the fields by its differential.
* `Homfly.points_carry`: their framed points.
* `Homfly.mk_carry`: the carried tangle is isotopic to the tangle.
-/

noncomputable section

namespace Homfly

open Set Function Manifold
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The curves `L` carried by the map `J`, and their fields by its differential. -/
def FramedCurves.carry (J : R3 → R3) (L : FramedCurves) : FramedCurves :=
  let carryCurve (c : (ℝ → R3) × (ℝ → R3)) : (ℝ → R3) × (ℝ → R3) :=
    (fun t => J (c.1 t), fun t => fderiv ℝ J (c.1 t) (c.2 t))
  ⟨L.1, L.2.1, fun i => carryCurve (L.2.2.1 i), fun j => carryCurve (L.2.2.2 j)⟩

/-- The ends of the arcs. -/
def FramedCurves.ends (L : FramedCurves) : Set R3 :=
  range (fun i => (L.2.2.1 i).1 0) ∪ range fun i => (L.2.2.1 i).1 1

variable {F Qin Qout : Set ℂ} {L : FramedCurves} {J : R3 → R3}

/-- The base points of the framed points of a curve. -/
theorem fst_image_framedPointsOn (γ f : ℝ → R3) (s : Set ℝ) :
    Prod.fst '' framedPointsOn γ f s = γ '' s := by
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The framed points of a carried curve. -/
theorem framedPointsOn_carry (hJ : Differentiable ℝ J) {γ f : ℝ → R3} (hγ : Differentiable ℝ γ)
    (s : Set ℝ) : framedPointsOn (fun t => J (γ t)) (fun t => fderiv ℝ J (γ t) (f t)) s =
      pushPoints J '' framedPointsOn γ f s := by
  have hd : ∀ t, deriv (fun t => J (γ t)) t = fderiv ℝ J (γ t) (deriv γ t) := fun t =>
    ((hJ (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hd]⟩
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, hd]⟩

/-- The framed points of the carried curves. -/
theorem points_carry (hJ : Differentiable ℝ J) (hL : IsSurfaceTangle F Qin Qout L) :
    (L.carry J).points = pushPoints J '' L.points := by
  simp only [FramedCurves.points, FramedCurves.carry, image_union, image_iUnion]
  exact congrArg₂ _
    (iUnion_congr fun i => framedPointsOn_carry hJ ((hL.1 i).1.differentiable (by simp)) _)
    (iUnion_congr fun j => framedPointsOn_carry hJ ((hL.2.1 j).1.differentiable (by simp)) _)

variable {O : Set R3} {Θ : ℝ → R3 → R3}

/-- Off `O` a family with support in `O` is the identity to first order. -/
theorem apply_and_fderiv_of_notMem (hΘ : IsSupportedFamily O Θ) (t : ℝ) {p : R3} (hp : p ∉ O) :
    Θ t p = p ∧ fderiv ℝ (Θ t) p = ContinuousLinearMap.id ℝ R3 := by
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΘ
  have he : Θ t =ᶠ[𝓝 p] id := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hp (hCO h)] with x hx
      using hid t x hx
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq, fderiv_id]⟩

/-- A family with support in `O` carries a tangle whose ends miss `O` to tangles. -/
theorem isSurfaceTangle_carry (hΘ : IsSupportedFamily O Θ) (hO : O ⊆ thickening F)
    (hL : IsSurfaceTangle F Qin Qout L) (hend : Disjoint L.ends O) (t : ℝ) :
    IsSurfaceTangle F Qin Qout (L.carry (Θ t)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL
  have hs := hΘ.contDiff t
  have hi := (hΘ.bijective t).injective
  have hdi := fun x => (hΘ.bijective_fderiv t x).injective
  have hd : ∀ {γ : ℝ → R3}, ContDiff ℝ ∞ γ → ∀ s,
      deriv (fun s => Θ t (γ s)) s = fderiv ℝ (Θ t) (γ s) (deriv γ s) := fun hγ s =>
    ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (hγ.differentiable (by simp) s).hasDerivAt).deriv
  have hreg : ∀ {γ f : ℝ → R3}, ContDiff ℝ ∞ γ → ∀ s, (deriv γ s ≠ 0 ∧
      ∀ a : ℝ, f s ≠ a • deriv γ s) → deriv (fun s => Θ t (γ s)) s ≠ 0 ∧
        ∀ a : ℝ, fderiv ℝ (Θ t) (γ s) (f s) ≠ a • deriv (fun s => Θ t (γ s)) s := by
    intro γ f hγ s h
    rw [hd hγ]
    refine ⟨fun h0 => h.1 (hdi _ (h0.trans (map_zero _).symm)), fun a h0 => h.2 a (hdi (γ s) ?_)⟩
    rw [h0, map_smul]
  have hf : ∀ {γ f : ℝ → R3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun s => fderiv ℝ (Θ t) (γ s) (f s) := fun hγ hf =>
    ((hs.fderiv_right (m := ∞) le_rfl).comp hγ).clm_apply hf
  have hth : ∀ p, p ∈ thickening F → Θ t p ∈ thickening F := fun p hp => by
    by_cases h : p ∈ O
    · exact hO (hΘ.mapsTo t h)
    · rwa [hΘ.eq_of_notMem t h]
  have hfix : ∀ p ∉ O, Θ t p = p ∧ fderiv ℝ (Θ t) p = ContinuousLinearMap.id ℝ R3 := fun p hp =>
    apply_and_fderiv_of_notMem hΘ t hp
  have h0 : ∀ i, (L.2.2.1 i).1 0 ∉ O := fun i h =>
    disjoint_left.1 hend (Or.inl (mem_range_self i)) h
  have h1' : ∀ i, (L.2.2.1 i).1 1 ∉ O := fun i h =>
    disjoint_left.1 hend (Or.inr (mem_range_self i)) h
  refine ⟨fun i => ⟨hs.comp (h1 i).1, hf (h1 i).1 (h1 i).2.1, fun s hs' =>
      hreg (h1 i).1 s ((h1 i).2.2 s hs')⟩,
    fun j => ⟨hs.comp (h2 j).1, hf (h2 j).1 (h2 j).2.1, fun s => ?_, fun s => ?_, fun s =>
      hreg (h2 j).1 s ((h2 j).2.2.2.2 s)⟩,
    fun i i' s hs s' hs' e => h3 i i' s hs s' hs' (hi e),
    fun j j' s hs s' hs' e => h4 j j' s hs s' hs' (hi e),
    fun i j s hs s' e => h5 i j s hs s' (hi e), fun i s hs => hth _ (h6 i s hs),
    fun j s => hth _ (h7 j s), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact congrArg (Θ t) ((h2 j).2.2.1 s)
  · show fderiv ℝ (Θ t) ((L.2.2.2 j).1 (s + 1)) ((L.2.2.2 j).2 (s + 1)) = _
    rw [(h2 j).2.2.1 s, (h2 j).2.2.2.1 s]
    rfl
  · rw [← h8]
    exact congrArg range (funext fun i => (hfix _ (h0 i)).1)
  · rw [← h9]
    exact congrArg range (funext fun i => (hfix _ (h1' i)).1)
  · show fderiv ℝ (Θ t) ((L.2.2.1 i).1 0) ((L.2.2.1 i).2 0) = vertical
    rw [(hfix _ (h0 i)).2]
    exact (h10 i).1
  · show fderiv ℝ (Θ t) ((L.2.2.1 i).1 1) ((L.2.2.1 i).2 1) = vertical
    rw [(hfix _ (h1' i)).2]
    exact (h10 i).2

/-- **A tangle moved by an ambient family** with support over the surface and off the ends is
isotopic to the tangle. -/
theorem mk_carry (hΘ : IsSupportedFamily O Θ) (hO : O ⊆ thickening F)
    (L : {L // IsSurfaceTangle F Qin Qout L}) (hend : Disjoint L.1.ends O) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) L =
      Quot.mk _ ⟨L.1.carry (Θ 1), isSurfaceTangle_carry hΘ hO L.2 hend 1⟩ := by
  have h0 : Θ 0 = id := funext hΘ.2.1
  have hc : ∀ {γ f : ℝ → R3}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f →
      (ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 (γ p.2)) ∧
        ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ (Θ p.1) (γ p.2) (f p.2) := by
    intro γ f hγ hf
    have hpair : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, γ p.2) :=
      contDiff_fst.prodMk (hγ.comp contDiff_snd)
    refine ⟨hΘ.1.comp hpair, ?_⟩
    convert ((hΘ.1.fderiv_right (m := ∞) le_rfl).comp hpair).clm_apply
      ((contDiff_const (c := (0 : ℝ))).prodMk (hf.comp contDiff_snd)) using 1
    funext p
    have h1 : HasFDerivAt (Θ p.1) _ (γ p.2) :=
      ((hΘ.1.differentiable (by simp) (p.1, γ p.2)).hasFDerivAt).comp (γ p.2)
        ((hasFDerivAt_const p.1 (γ p.2)).prodMk (hasFDerivAt_id (γ p.2)))
    rw [h1.fderiv]
    rfl
  refine Quot.sound ⟨L.1.1, L.1.2.1, fun u i => ((L.1.carry (Θ u)).2.2.1 i).1,
    fun u i => ((L.1.carry (Θ u)).2.2.1 i).2, fun u j => ((L.1.carry (Θ u)).2.2.2 j).1,
    fun u j => ((L.1.carry (Θ u)).2.2.2 j).2, fun i => hc (L.2.1 i).1 (L.2.1 i).2.1,
    fun j => hc (L.2.2.1 j).1 (L.2.2.1 j).2.1,
    fun u _ => isSurfaceTangle_carry hΘ hO L.2 hend u, ?_, rfl⟩
  show (L.1.carry (Θ 0)).points = L.1.points
  rw [points_carry (hΘ.contDiff 0 |>.differentiable (by simp)) L.2, h0, pushPoints_id, image_id]

end Homfly
