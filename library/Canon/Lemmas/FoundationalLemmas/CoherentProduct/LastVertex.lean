import Canon.Lemmas.InfinityCat.CoherentOpposite

/-!
# Extending a diagram from a horn at its last vertex

Let `z` be the least element of a linear order, `t` the greatest and `o` the element below `t`.
A partial coherent diagram on the chains of paths that avoid some element other than `t` lacks
only its values on the chains from `z` to `o` and from `z` to `t`; it extends to a coherent
diagram with given values there if these are compatible with it.  This is the extension lemma at
the first vertex, read in the opposite category on the opposite order.

## Main results

* `FoundationalLemmas.CoherentNerve.exists_diagram_with_lastMaps`
* `FoundationalLemmas.CoherentNerve.exists_diagram_of_lastMaps`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite OrderDual
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- Chains of the opposite order, read in the order itself, as a map of simplicial sets. -/
def unrevMap (a b : Jᵒᵈ) : Chains a b ⟶ Chains (ofDual b) (ofDual a) where
  app d := ↾fun s => Chains.unrev s
  naturality d d' θ := by
    ext s
    rfl

variable {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o) (hcov : ∀ x, x < t → x ≤ o) (hot : o < t)
  (ht : ∀ x, x ≤ t) {obj : J → C} (P : HornDiagram t obj)
  (φ : Chains z o ⟶ sHom (obj z) (obj o)) (ψ : Chains z t ⟶ sHom (obj z) (obj t))
  (hφa : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d) (c : J) (hc : c ≠ t)
    (h : s ∈ (Chains.avoid c z o).obj d), φ.app d s = P.app z o d s c hc h)
  (hφc : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (heo : e < o)
    (s : (Chains z e).obj d) (u : (Chains e o).obj d), φ.app d (Chains.comp s u) =
      sComp (P.app z e d s o hot.ne (Chains.mem_avoid_of_lt heo s))
        (P.app e o d u z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hze u)))
  (hψa : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ t)
    (h : s ∈ (Chains.avoid c z t).obj d), ψ.app d s = P.app z t d s c hc h)
  (hψc : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (heo : e < o)
    (s : (Chains z e).obj d) (u : (Chains e t).obj d), ψ.app d (Chains.comp s u) =
      sComp (P.app z e d s o hot.ne (Chains.mem_avoid_of_lt heo s))
        (P.app e t d u z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hze u)))
  (hψe : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d),
    ψ.app d (Chains.comp s (Chains.edge o t hot.le d)) =
      sComp (φ.app d s) (P.app o t d (Chains.edge o t hot.le d) z (hzo.trans hot).ne
        (Chains.mem_avoid_of_gt hzo _)))

include hz hzo hcov hot ht hφa hφc hψa hψc hψe

/-- A partial diagram on the chains that avoid some element other than the greatest element `t`
extends to a coherent diagram with the values `φ` on the chains from `z` to `o` and `ψ` on those
from `z` to `t`, when these maps have its values on the chains that avoid some element, are
compatible with composition at the elements strictly between `z` and `o`, and the value of `ψ` on
a chain followed by the path from `o` to `t` is the value of `φ` followed by that of the path. -/
theorem exists_diagram_with_lastMaps :
    ∃ F : Diagram obj, F.Extends P ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d), F.app z o d s = φ.app d s) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), F.app z t d s = ψ.app d s := by
  obtain ⟨F, hF, hF₀, hF₁⟩ := P.opposite.exists_diagram_with_maps (z := toDual t) (o := toDual o)
    (t := toDual z) (fun x => ht (ofDual x)) hot (fun x hx => hcov (ofDual x) hx) hzo
    (fun x => hz (ofDual x)) (unrevMap (toDual t) (toDual z) ≫ ψ)
    (unrevMap (toDual o) (toDual z) ≫ φ)
    (fun d s c hc h => hψa d (Chains.unrev s) (ofDual c) hc h)
    (fun d e hoe het s u => by
      refine (congrArg (ψ.app d) (Chains.unrev_comp s u)).trans
        ((hψc d (ofDual e) het hoe _ _).trans ?_)
      exact congrArg₂ sComp (P.app_congr _ _ _ _ _ _ _ _ _ _)
        (P.app_congr _ _ _ _ _ _ _ _ _ _))
    (fun d u => by
      refine Eq.trans ?_ (congrArg (ψ.app d) ((Chains.unrev_comp _ u).trans
        (congrArg (Chains.comp (Chains.unrev u))
          (Chains.unrev_edge (a := toDual t) (b := toDual o) hot.le d)))).symm
      refine Eq.trans ?_ (hψe d (Chains.unrev u)).symm
      exact congrArg (sComp (φ.app d (Chains.unrev u))) (P.app_congr'
        (Chains.unrev_edge (a := toDual t) (b := toDual o) hot.le d) _ _ _ _ _ _))
    (fun d s c hc h => hφa d (Chains.unrev s) (ofDual c) hc h)
    (fun d e hoe het s u => by
      refine (congrArg (φ.app d) (Chains.unrev_comp s u)).trans
        ((hφc d (ofDual e) het hoe _ _).trans ?_)
      exact congrArg₂ sComp (P.app_congr _ _ _ _ _ _ _ _ _ _)
        (P.app_congr _ _ _ _ _ _ _ _ _ _))
  exact ⟨F.unopposite, hF.unopposite,
    fun d s => (hF₁ d (Chains.rev s)).trans (congrArg (φ.app d) (Chains.unrev_rev s)),
    fun d s => (hF₀ d (Chains.rev s)).trans (congrArg (ψ.app d) (Chains.unrev_rev s))⟩

variable {D : Type w} [Category D] (G : C ⥤ D)
  (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
  (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
    (hc : c ≠ t) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
  (hφo : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d), Over G (T z o hzo.le) (φ.app d s))
  (hψo : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
    Over G (T z t (hzo.trans hot).le) (ψ.app d s))

include hP hφo hψo

/-- If moreover the partial diagram and the two maps lie over a family of morphisms, so does the
coherent diagram. -/
theorem exists_diagram_of_lastMaps :
    ∃ F : Diagram obj, F.Extends P ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d), F.app z o d s = φ.app d s) ∧
      ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        Over G (T a b hab) (F.app a b d s) := by
  obtain ⟨F, hF, hF₀, hF₁⟩ :=
    exists_diagram_with_lastMaps hz hzo hcov hot ht P φ ψ hφa hφc hψa hψc hψe
  refine ⟨F, hF, hF₀, fun a b hab d s => ?_⟩
  rcases eq_or_lt_of_le (hz a) with rfl | ha
  · rcases eq_or_lt_of_le (ht b) with rfl | hb
    · rw [hF₁]
      exact hψo d s
    · rcases eq_or_lt_of_le (hcov b hb) with rfl | hb'
      · rw [hF₀]
        exact hφo d s
      · rw [hF _ _ d s o hot.ne (Chains.mem_avoid_of_lt hb' s)]
        exact hP _ _ hab d s o _ _
  · rw [hF a b d s z (hzo.trans hot).ne (Chains.mem_avoid_of_gt ha s)]
    exact hP a b hab d s z _ _

end FoundationalLemmas.CoherentNerve
