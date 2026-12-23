import Canon.Lemmas.HigherFusion.Ribbon.Bun.Copies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Framings

/-!
# Solid framings of isomorphic constructible bundles

A solid framing of a constructible bundle moves along an isomorphism with another one, and so does a
chain of isomorphisms that preserve solid framings.

## Main definitions

* `HigherFusion.SmoothSpace.Copy.framing`: the solid framing of a copy.
* `HigherFusion.SmoothSpace.FramedChain.copy`: the isomorphisms between copies of the bundles of a
  chain with solid framings.
-/

open Set Topology

noncomputable section

namespace HigherFusion.SmoothSpace

open WalledBundle (velocity velocity_congr)

variable {P : ParameterSpace} {n q : ℕ} {X : SmoothSpace P n}
  {s : P.Point × stdSimplex ℝ (Fin (n + 1))} {γ γ' : ℝ → Place}
  {φ : P.Point × stdSimplex ℝ (Fin (n + 1)) → (ℝ → Place) → Fin 3 → ℝ}

/-- Near the time `0` a curve lies in the space. -/
theorem IsCurve.eventually_mem (h : X.IsCurve s γ) : ∀ᶠ t in 𝓝 0, (s, γ t) ∈ X.space := by
  obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
  obtain ⟨U, hU, h, -⟩ := (isCurve_iff hb).1 h
  exact Filter.mem_of_superset hU fun t ht => X.mem_space j 1 _ h (fun _ => t) ht

/-- Whether a map is a curve depends only on its germ. -/
theorem IsCurve.congr (h : X.IsCurve s γ) (h' : γ =ᶠ[𝓝 0] γ') : X.IsCurve s γ' := by
  obtain ⟨j, b, hb, hs, c, hc, h⟩ := h
  refine ⟨j, b, hb, hs, c, hc, ?_⟩
  filter_upwards [h, h'] with t ht ht'
  rwa [← ht', ← h'.self_of_nhds]

/-- The velocity of a curve depends only on its germ. -/
theorem IsFraming.congr (h : X.IsFraming φ) (h' : γ =ᶠ[𝓝 0] γ') : φ s γ = φ s γ' := by
  by_cases hγ : X.IsCurve s γ
  · obtain ⟨B, -, f, -, -, -, -, -, ψ, H⟩ := h.exists_lift
    rw [H s γ hγ, H s γ' (hγ.congr h')]
    exact velocity_congr ψ (h'.fun_comp fun y => f (s, y))
  · rw [h.eq_zero s γ hγ, h.eq_zero s γ' fun H => hγ (H.congr h'.symm)]

namespace Copy

variable (r : X.Copy)

open Classical in
/-- The velocities of the curves of a copy. -/
def framing (φ : P.Point × stdSimplex ℝ (Fin (n + 1)) → (ℝ → Place) → Fin 3 → ℝ)
    (s : P.Point × stdSimplex ℝ (Fin (n + 1))) (γ : ℝ → Place) : Fin 3 → ℝ :=
  if r.bundle.IsCurve s γ then φ s fun t => r.inv (s, γ t) else 0

/-- The velocity of a curve of a copy. -/
theorem framing_of_isCurve (h : r.bundle.IsCurve s γ) :
    r.framing φ s γ = φ s fun t => r.inv (s, γ t) :=
  if_pos h

/-- The velocities of the curves of a copy are a solid framing. -/
theorem isFraming (h : X.IsFraming φ) : r.bundle.IsFraming (r.framing φ) where
  eq_zero s γ h := if_neg h
  exists_lift := by
    obtain ⟨B, hB, f, g, hf, hg, hgf, hfg, ψ, H⟩ := h.exists_lift
    refine ⟨B, hB, _, _, r.isSmoothMap_inv.comp hf, hg.comp r.isSmoothMap_hom,
      fun x => compMap_compMap r.isSmoothMap_inv hf r.hom_inv hgf,
      fun x => compMap_compMap hg r.isSmoothMap_hom hfg r.inv_hom, ψ, fun s γ hγ => ?_⟩
    rw [r.framing_of_isCurve hγ,
      H s _ (r.isSmoothMap_inv.isCurve r.isSmoothMap_hom r.hom_inv hγ)]
    exact velocity_congr ψ (hγ.eventually_mem.mono fun t ht => (compMap_of_mem ht).symm)

end Copy

namespace FramedChain

/-- The isomorphisms between copies of the bundles of a chain with solid framings. -/
def copy (c : FramedChain P q n) (r : ∀ a, Copy (c.chain.bundle a)) : FramedChain P q n where
  chain := c.chain.copy r
  framing a := (r a).framing (c.framing a)
  isFraming a := (r a).isFraming (c.isFraming a)
  iso a b s γ h := by
    have hc := ((c.chain.copy r).isSmoothMap a b).isCurve ((c.chain.copy r).isSmoothMap b a)
      (fun x hx => ((c.chain.copy r).trans a b a x hx).trans ((c.chain.copy r).refl a x hx)) h
    rw [(r b).framing_of_isCurve hc, (r a).framing_of_isCurve h, ← c.iso a b s _
      ((r a).isSmoothMap_inv.isCurve (r a).isSmoothMap_hom (r a).hom_inv h)]
    refine (c.isFraming b).congr (h.eventually_mem.mono fun t ht => ?_)
    refine (congrArg (fun y => (r b).inv (s, y)) (c.chain.copyIso_of_mem r ht)).trans ?_
    exact (r b).inv_hom _ ((c.chain.isSmoothMap a b).mapsTo _ ((r a).isSmoothMap_inv.mapsTo _ ht))

/-- The copies of the bundles of a chain by themselves change nothing. -/
theorem copy_selfCopy (c : FramedChain P q n) : c.copy c.chain.selfCopy = c := by
  refine FramedChain.ext c.chain.copy_selfCopy (funext₃ fun a s γ => ?_)
  by_cases h : (c.chain.bundle a).IsCurve s γ
  · exact (if_pos h).trans (c.iso a a s γ h)
  · exact (if_neg h).trans ((c.isFraming a).eq_zero s γ h).symm

end FramedChain

end HigherFusion.SmoothSpace

end
