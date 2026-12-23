import Canon.Bridge.Proofs.FactorizationHomology.Configurations.PlaneFamilies
import Canon.Lemmas.Links2.WeakTopology.NormedSpace

/-!
# Continuous families of morphisms of families of planes

A morphism of families of planes assigns to a member of the first family one of the second family
and an embedding of planes, or no member.  The proofs call a family of such morphisms tame if the
assigned members do not depend on the parameter, and the embeddings and their differentials are
continuous in the parameter and the point together.

## Main result

* `Published2.Links.FactorizationHomology.isTameFamily_iff`: the tame families are those which are
  continuous for the official weak topology on the maps of class `C¹`.
-/

open scoped Manifold ContDiff Topology

universe u

namespace Published2.Links.FactorizationHomology

open CategoryTheory InfinityCat.OperadicNerve _root_.FactorizationHomology.Bridge
  _root_.FactorizationHomology.Disk2Op

/-- **Tame families of morphisms.**  A family `φ` of morphisms of families of planes is tame exactly
when every `φ t` has the same indices and the embeddings of planes of which `φ t` consists are
continuous in `t`, for the weak topology `weakTopology` on the maps of class `C¹`. -/
theorem isTameFamily_iff {T : Type*} [TopologicalSpace T] {l n : ℕ}
    {φ : T → (planes.{u} l ⟶ planes.{u} n)} :
    IsTameFamily φ ↔ (∀ t t' i, Fam.Hom.index (φ t) i = Fam.Hom.index (φ t') i) ∧
      ∀ i, ∃ F : T → C^(1 : ℕ∞)⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℂ), ℂ⟯,
        (∀ t, ⇑(F t) = planeMemberMap (φ t) i) ∧
          Continuous[_, weakTopology 𝓘(ℝ, ℂ) ℂ 𝓘(ℝ, ℂ) ℂ 1] F := by
  refine ⟨fun h => ⟨h.index_eq, fun i => ⟨fun t => ⟨planeMemberMap (φ t) i,
    ((isPlaneEmbedding_planeMemberMap (φ t) i).contDiff.of_le (by simp)).contMDiff⟩, fun _ => rfl,
    (WeakTopology.continuous_one_iff _).2 ⟨h.continuous_map i, h.continuous_fderiv i⟩⟩⟩,
    fun ⟨h, hF⟩ => ?_⟩
  have key (i) : (Continuous fun q : T × ℂ => planeMemberMap (φ q.1) i q.2) ∧
      Continuous fun q : T × ℂ => fderiv ℝ (planeMemberMap (φ q.1) i) q.2 := by
    obtain ⟨F, e, hc⟩ := hF i
    simpa only [e] using (WeakTopology.continuous_one_iff F).1 hc
  exact ⟨h, fun i => (key i).1, fun i => (key i).2⟩

end Published2.Links.FactorizationHomology
