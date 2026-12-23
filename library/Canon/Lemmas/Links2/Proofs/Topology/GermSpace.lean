/-
The space of the germs with a property: the proofs and Mathlib.
-/
import Canon.Lemmas.Topology.GermContinuation
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The space of the germs with a property

Let `P` be a property of maps from a space `X` to a type `Y` near a point of `X`. The maps on the
open sets of `X` which extend to a map with the property at every point of the open set form a
presheaf. Its étalé space embeds in the space `GermContinuation.Germs P` of the proofs, over `X`. It
is the whole space if and only if every germ with the property at a point is the germ of a map with
the property near the point, as is the case where the proofs continue germs.

## Main results

* `Published2.Links.GermSpace.isEmbedding_toGerms`: the embedding, for every property.
* `Published2.Links.GermSpace.surjective_toGerms_iff`: the properties for which it is onto.
* `Published2.Links.GermSpace.homeomorph`: the homeomorphism for these properties.
-/

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Presheaf Filter Topology

universe v

noncomputable section

namespace Published2.Links.GermSpace

variable {X : TopCat.{v}} {Y : Type v} (P : X → (X → Y) → Prop)

/-- The maps on an open set which extend to a map with the property at every point of the set. -/
def restrictions : PrelocalPredicate fun _ : X => Y where
  pred {U} s := ∃ f : X → Y, (∀ z ∈ U, P z f) ∧ ∀ z : U, f z = s z
  res i _ := fun ⟨f, hf, hs⟩ => ⟨f, fun z hz => hf z (i.le hz), fun z => hs (i z)⟩

/-- The presheaf of the maps which extend to a map with the property. -/
abbrev presheaf : X.Presheaf (Type v) := subpresheafToTypes (restrictions P)

variable {P}

/-- The section given by a map with the property at every point of an open set. -/
def restrict {U : Opens X} (f : X → Y) (hf : ∀ z ∈ U, P z f) : (presheaf P).obj (op U) :=
  ⟨fun z => f z, f, hf, fun _ => rfl⟩

/-- Two maps give the same germ of the presheaf at a point if and only if they agree near it. -/
theorem germ_restrict_eq_iff {U V : Opens X} {f g : X → Y} (hf : ∀ z ∈ U, P z f)
    (hg : ∀ z ∈ V, P z g) {x : X} (hU : x ∈ U) (hV : x ∈ V) :
    (presheaf P).germ U x hU (restrict f hf) = (presheaf P).germ V x hV (restrict g hg) ↔
      (f : (𝓝 x).Germ Y) = g := by
  rw [Germ.coe_eq]
  constructor
  · intro h
    obtain ⟨W, hW, i, j, e⟩ := (presheaf P).germ_eq x hU hV _ _ h
    filter_upwards [W.isOpen.mem_nhds hW] with z hz
    exact congrFun (congrArg Subtype.val e) ⟨z, hz⟩
  · intro h
    obtain ⟨W, hWs, hW, hx⟩ := mem_nhds_iff.1 h
    exact (presheaf P).germ_ext (⟨W, hW⟩ ⊓ (U ⊓ V)) ⟨hx, hU, hV⟩
      (homOfLE (inf_le_right.trans inf_le_left)) (homOfLE (inf_le_right.trans inf_le_right))
      (Subtype.ext (funext fun z => hWs z.2.1))

/-- Every germ of the presheaf at a point is given by a map with the property near the point. -/
theorem exists_germ_restrict_eq {x : X} (g : (presheaf P).stalk x) :
    ∃ (f : X → Y) (U : Opens X) (hx : x ∈ U) (hf : ∀ z ∈ U, P z f),
      (presheaf P).germ U x hx (restrict f hf) = g := by
  obtain ⟨U, hx, ⟨s, f, hf, hs⟩, rfl⟩ := (presheaf P).exists_germ_eq g
  exact ⟨f, U, hx, hf, congrArg ((presheaf P).germ U x hx) (Subtype.ext (funext hs))⟩

/-- The germ of maps on the space given by a germ of the presheaf. -/
def toGerm {x : X} (g : (presheaf P).stalk x) : (𝓝 x).Germ Y := (exists_germ_restrict_eq g).choose

/-- A map with the property near a point gives the same germ in both senses. -/
theorem toGerm_germ {U : Opens X} {f : X → Y} (hf : ∀ z ∈ U, P z f) {x : X} (hx : x ∈ U) :
    toGerm ((presheaf P).germ U x hx (restrict f hf)) = f := by
  obtain ⟨V, hV, hk, h⟩ := (exists_germ_restrict_eq ((presheaf P).germ U x hx
    (restrict f hf))).choose_spec
  exact (germ_restrict_eq_iff hk hf hV hx).1 h

variable (P) in
/-- The point of the space of the germs with the property given by a point of the étalé space. -/
def toGerms (g : (presheaf P).EtaleSpace) : GermContinuation.Germs P where
  base := g.base
  germ := toGerm g.germ
  admissible :=
    have ⟨_, hV, hk, _⟩ := (exists_germ_restrict_eq g.germ).choose_spec
    ⟨_, hk _ hV, rfl⟩

/-- The germs of one map with the property are the same open set in both spaces. -/
theorem exists_germ_eq_iff {U : Opens X} {f : X → Y} (hf : ∀ z ∈ U, P z f)
    (g : (presheaf P).EtaleSpace) :
    (∃ h, g.germ = (presheaf P).germ U g.base h (restrict f hf)) ↔
      (toGerms P g).base ∈ U ∧ (f : (𝓝 (toGerms P g).base).Germ Y) = (toGerms P g).germ := by
  obtain ⟨x, g⟩ := g
  obtain ⟨k, V, hV, hk, rfl⟩ := exists_germ_restrict_eq g
  change (∃ h : x ∈ U, _) ↔ x ∈ U ∧ (f : (𝓝 x).Germ Y) = toGerm _
  rw [toGerm_germ hk hV]
  exact ⟨fun ⟨h, e⟩ => ⟨h, ((germ_restrict_eq_iff hk hf hV h).1 e).symm⟩,
    fun ⟨h, e⟩ => ⟨h, (germ_restrict_eq_iff hk hf hV h).2 e.symm⟩⟩

/-- **The embedding.**  The étalé space of the presheaf of the maps with the property embeds in the
space of the germs with the property. -/
theorem isEmbedding_toGerms : IsEmbedding (toGerms P) := by
  refine ⟨⟨?_⟩, ?_⟩
  · refine Eq.trans ?_ induced_generateFrom_eq.symm
    refine congrArg TopologicalSpace.generateFrom (Set.ext fun W => ⟨?_, ?_⟩)
    · rintro ⟨U, ⟨s, f, hf, hs⟩, rfl⟩
      obtain rfl : (fun z : U => f z) = s := funext hs
      exact ⟨_, ⟨U, f, U.isOpen, hf, rfl⟩, Set.ext fun g => (exists_germ_eq_iff hf g).symm⟩
    · rintro ⟨_, ⟨U, f, hU, hf, rfl⟩, rfl⟩
      exact ⟨⟨U, hU⟩, restrict f hf, Set.ext fun g => exists_germ_eq_iff hf g⟩
  · rintro ⟨x, g⟩ ⟨y, g'⟩ h
    obtain rfl : x = y := congrArg GermContinuation.Germs.base h
    obtain ⟨k, V, hV, hk, rfl⟩ := exists_germ_restrict_eq g
    have hg := (exists_germ_eq_iff hk ⟨x, (presheaf P).germ V x hV (restrict k hk)⟩).1 ⟨hV, rfl⟩
    rw [h] at hg
    obtain ⟨_, e⟩ := (exists_germ_eq_iff hk ⟨x, g'⟩).2 hg
    exact congrArg (EtaleSpace.mk x) e.symm

/-- The projection to the space is the same. -/
theorem base_toGerms (g : (presheaf P).EtaleSpace) : (toGerms P g).base = g.base := rfl

/-- The étalé space consists of the germs of the maps with the property near a point. -/
theorem mem_range_toGerms_iff (p : GermContinuation.Germs P) :
    p ∈ Set.range (toGerms P) ↔
      ∃ f : X → Y, (∀ᶠ z in 𝓝 p.base, P z f) ∧ (f : (𝓝 p.base).Germ Y) = p.germ := by
  constructor
  · rintro ⟨⟨x, g⟩, rfl⟩
    obtain ⟨k, V, hV, hk, rfl⟩ := exists_germ_restrict_eq g
    exact ⟨k, Filter.mem_of_superset (V.isOpen.mem_nhds hV) hk, (toGerm_germ hk hV).symm⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨U, hUf, hU, hx⟩ := mem_nhds_iff.1 hf
    exact ⟨⟨p.base, (presheaf P).germ ⟨U, hU⟩ p.base hx (restrict f hUf)⟩,
      GermContinuation.Germs.ext rfl (heq_of_eq ((toGerm_germ _ hx).trans h))⟩

/-- The étalé space is the whole space of the germs with the property if and only if every germ with
the property at a point is the germ of a map with the property near the point. -/
theorem surjective_toGerms_iff : Function.Surjective (toGerms P) ↔
    ∀ x f, P x f → ∃ g : X → Y, g =ᶠ[𝓝 x] f ∧ ∀ᶠ z in 𝓝 x, P z g := by
  constructor
  · intro h x f hf
    obtain ⟨g, hg, e⟩ := (mem_range_toGerms_iff ⟨x, f, f, hf, rfl⟩).1 (h _)
    exact ⟨g, Germ.coe_eq.1 e, hg⟩
  · rintro h ⟨x, _, f, hf, rfl⟩
    obtain ⟨g, e, hg⟩ := h x f hf
    exact (mem_range_toGerms_iff _).2 ⟨g, hg, Germ.coe_eq.2 e⟩

/-- **The homeomorphism.**  If every germ with the property at a point is the germ of a map with the
property near the point, the space of the germs with the property is the étalé space. -/
def homeomorph (h : ∀ x f, P x f → ∃ g : X → Y, g =ᶠ[𝓝 x] f ∧ ∀ᶠ z in 𝓝 x, P z g) :
    (presheaf P).EtaleSpace ≃ₜ GermContinuation.Germs P :=
  isEmbedding_toGerms.toHomeomorphOfSurjective (surjective_toGerms_iff.2 h)

end Published2.Links.GermSpace
