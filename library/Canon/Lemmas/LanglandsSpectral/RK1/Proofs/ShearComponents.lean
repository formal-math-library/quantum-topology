import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GeneratedComponents

/-!
# Transports of components of a product with a group

Let an operation of `R` have a unit and a shear that is bijective on components.  The components of
`R × G` are determined by their transports if those of `G` are and if, where `G` has a point, only
the unit of `R` is transported to the unit.

## Main results

* `LanglandsSpectral.injective_transportComponents_iff`
* `LanglandsSpectral.injective_transportComponents_of_shear`
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat
open SSet (overFibreMap leftFibrations hoObj)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} [SSet.Quasicategory B] {v w : B _⦋0⦌} {s : hoObj v ⟶ hoObj w}

section

variable {W : Over B} (hW : leftFibrations W.hom)
include hW

/-- Transport is injective on components if points with a common transport are in one component. -/
theorem injective_transportComponents_iff : Function.Injective (transportComponents hW s) ↔
    ∀ x x' y, Transports (W := W) s x y → Transports s x' y → SSet.π₀.mk x = SSet.π₀.mk x' := by
  refine ⟨fun h x x' y hx hx' => h ((transportComponents_mk hW hx).trans
    (transportComponents_mk hW hx').symm), fun h a a' haa => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective a'
  obtain ⟨y, hy⟩ := Transports.exists_right hW s x
  obtain ⟨y', hy'⟩ := Transports.exists_right hW s x'
  rw [transportComponents_mk hW hy, transportComponents_mk hW hy'] at haa
  exact h x x' y hy (hy'.congr hW rfl haa.symm)

/-- Points are transported to each other if their components are. -/
theorem transports_of_transportComponents_eq {x : (pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) w)) _⦋0⦌}
    (h : transportComponents hW s (SSet.π₀.mk x) = SSet.π₀.mk y) : Transports s x y := by
  obtain ⟨z, hz⟩ := Transports.exists_right hW s x
  exact hz.congr hW rfl ((transportComponents_mk hW hz).symm.trans h)

end

variable {R G : Over B} (hR : leftFibrations R.hom) (hG : leftFibrations G.hom)
  (e : Over.mk (𝟙 B) ⟶ R) (m : baseProd R R ⟶ R)

/-- **Components of a product with a group.** Let the operation `m` of `R` have the unit `e` and a
shear that is bijective on components.  The components of `R × G` are determined by their transports
if those of `G` are and if, where `G` has a point, only `e` is transported to `e`. -/
theorem injective_transportComponents_of_shear
    (hm : ∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap m v) c,
      SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) c))
    (he : ∀ v c, SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) c = SSet.π₀.mk (sectionValue e v) →
      SSet.mapπ₀ (overFibreMap m v) c = SSet.mapπ₀ (overFibreMap (baseProd.snd R R) v) c)
    (hs : Function.Injective (transportComponents hG s))
    (h : ∀ _ : SSet.π₀ (pullback G.hom (SSet.const (X := Δ[0]) v)), ∀ a,
      transportComponents hR s a = SSet.π₀.mk (sectionValue e w) →
        a = SSet.π₀.mk (sectionValue e v)) :
    Function.Injective (transportComponents (baseProd.leftFibrations_hom hR hG) s) := by
  have hRR := baseProd.leftFibrations_hom hR hR
  intro c c' hc
  have h₁ := congrArg (SSet.mapπ₀ (overFibreMap (baseProd.fst R G) w)) hc
  have h₂ := congrArg (SSet.mapπ₀ (overFibreMap (baseProd.snd R G) w)) hc
  rw [mapπ₀_transportComponents _ hR, mapπ₀_transportComponents _ hR] at h₁
  rw [mapπ₀_transportComponents _ hG, mapπ₀_transportComponents _ hG] at h₂
  -- the quotient `d` of the first components is transported to the unit
  obtain ⟨d, hd⟩ := (hm v).2 (SSet.mapπ₀ (overFibreMap (baseProd.fst R G) v) c,
    SSet.mapπ₀ (overFibreMap (baseProd.fst R G) v) c')
  obtain ⟨hd₁, hd₂⟩ := Prod.ext_iff.1 hd
  obtain ⟨q, hq⟩ := (baseProd.componentsEquiv (J := R) (O := R) w).surjective
    (SSet.π₀.mk (sectionValue e w), transportComponents hR s
      (SSet.mapπ₀ (overFibreMap (baseProd.fst R G) v) c'))
  obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
  have hdq : transportComponents hRR s d = q := (hm w).1 (Prod.ext
    ((mapπ₀_transportComponents hRR hR m s d).trans
      ((congrArg _ hd₁).trans (h₁.trans (hq₂.symm.trans (he w q hq₁).symm))))
    ((mapπ₀_transportComponents hRR hR _ s d).trans ((congrArg _ hd₂).trans hq₂.symm)))
  have hu := h (SSet.mapπ₀ (overFibreMap (baseProd.snd R G) v) c)
    (SSet.mapπ₀ (overFibreMap (baseProd.fst R R) v) d)
    ((mapπ₀_transportComponents hRR hR _ s d).symm.trans ((congrArg _ hdq).trans hq₁))
  exact (baseProd.bijective_mapπ₀ v).1
    (Prod.ext (hd₁.symm.trans ((he v d hu).trans hd₂)) (hs h₂))

end LanglandsSpectral

end
