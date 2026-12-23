/-
The instanton homology `J♯` of a web does not depend on the auxiliary data.
-/
import Canon.Lemmas.InstantonFloer.Webs.AllFoams

/-!
# The group `J♯` of a web and its auxiliary data

The cylinder over a web gives maps between the groups `J♯(K)` formed with two choices of auxiliary
data. A cylinder on top of a cylinder is a cylinder, so these maps are isomorphisms and compose.

## Main results

* `InstantonWeb.SharpData.exists_homology_equiv`: the isomorphisms of the cylinder.
-/

open Set

namespace InstantonWeb

/-- A cylinder on top of a cylinder is a cylinder. -/
private theorem isIsotopic_stack_cylinder (K : Web) :
    (Foam.stack (Foam.cylinder K) (Foam.cylinder K)).IsIsotopic (Foam.cylinder K) := by
  refine ⟨Prod.snd, Prod.snd, contDiff_snd.contDiffOn, contDiff_snd.contDiffOn,
    fun _ => ⟨mapsTo_id _, mapsTo_id _, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩, fun _ _ => rfl, ?_⟩
  ext q
  simp only [image_id']
  show Foam.rescale 0 q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier ∨
    Foam.rescale 1 q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier ↔ q ∈ Icc (0 : ℝ) 1 ×ˢ K.carrier
  simp only [Foam.rescale_apply, mem_prod, mem_Icc]
  constructor
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    all_goals exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases le_total q.1 (1 / 2) with h | h
    · exact .inl ⟨⟨by linarith, by linarith⟩, h3⟩
    · exact .inr ⟨⟨by linarith, by linarith⟩, h3⟩

/-- **The group `J♯(K)` does not depend on the auxiliary data.** The map of the cylinder over the
web `K` is an isomorphism between the groups formed with any two data, it is the same for all
auxiliary choices on the cylinder, of which there are some, and these isomorphisms compose. -/
theorem SharpData.exists_homology_equiv (K : Web) :
    ∃ Φ : ∀ a b : SharpData K, a.homology ≃ₗ[ZMod 2] b.homology,
      (∀ a b, Nonempty (CobordismData (Foam.cylinder K) a b) ∧
        ∀ D : CobordismData (Foam.cylinder K) a b, D.InducesMap (Φ a b).toLinearMap) ∧
      ∀ a b c, (Φ a b).trans (Φ b c) = Φ a c := by
  obtain ⟨-, hD, -, J, hJ, hiso, hid, hcomp⟩ := Foam.exists_functorial_maps
  have h a b c : J (Foam.cylinder K) b c ∘ₗ J (Foam.cylinder K) a b = J (Foam.cylinder K) a c :=
    (hcomp _ _ _ _ _ _ _ _).symm.trans (hiso _ _ _ _ (isIsotopic_stack_cylinder K) _ _)
  refine ⟨fun a b => .ofLinearMap (J (Foam.cylinder K) a b) (J (Foam.cylinder K) b a)
    ((h _ _ _).trans (hid _ _)) ((h _ _ _).trans (hid _ _)), fun a b =>
      ⟨hD _ _ _ a b, hJ _ _ _ a b⟩, fun a b c => ?_⟩
  exact LinearEquiv.toLinearMap_injective (h a b c)

end InstantonWeb
