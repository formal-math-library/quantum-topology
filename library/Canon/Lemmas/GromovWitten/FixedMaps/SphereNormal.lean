/-
The virtual normal bundle of the fixed maps in the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ClassFibres

/-!
# The virtual normal bundle for maps to the sphere

The tangent bundle of the sphere is `O(2)`.  At a stable map `f` from a curve `C` to the sphere the
virtual tangent space of the space of stable maps is
`H⁰(C, f^*O(2)) + Def C - H¹(C, f^*O(2)) - Aut C`.  If a torus fixes `f`, it acts on this space, and
the part that it moves is the fibre of the virtual normal bundle of the space of fixed maps.

## Main definitions

* `GromovWitten.FixedMaps.NaturalRepresentation.spherePositive`,
  `NaturalRepresentation.sphereNegative`: the two sides of the virtual tangent space.
* `GromovWitten.FixedMaps.FixedSpace.inverseNormalClass`: the inverse of the Euler class of the
  virtual normal bundle.

## Main results

* `GromovWitten.FixedMaps.FixedSpace.pullback_glue_inverseNormalClass_eq`: it is given by any bundles
  with these fibres.
-/

open GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

namespace NaturalRepresentation

/-- The **positive part of the virtual tangent space** at a stable map `f` from a curve `C` to the
sphere: the sections `H⁰(C, f^*O(2))` of the tangent bundle and the deformations of `C`. -/
def spherePositive (t : ℂ) : NaturalRepresentation Γ m :=
  (sections Γ m t t 2).prod (movingDeformations Γ m t)

/-- The **negative part of the virtual tangent space**: the obstructions `H¹(C, f^*O(2))` and the
infinitesimal automorphisms of `C`. -/
def sphereNegative (t : ℂ) : NaturalRepresentation Γ m :=
  (obstructions Γ m t t 2).prod (automorphisms Γ m t).moving

end NaturalRepresentation

/-- The inverse of the Euler class of the **virtual normal bundle** of the space of the fixed maps
with a numbered graph, in the space of stable maps to the sphere. -/
def inverseNormalClass (t : ℂ) : evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  ((tangentObstruction Γ m t).sum (autBundle Γ m t)).moving.eulerClass (two_lt_numPoints Γ m) *
    Ring.inverse (((sectionBundle Γ m t t 2).sum (defBundle Γ m t)).moving.eulerClass
      (two_lt_numPoints Γ m))

/-- **The virtual tangent space** is that of the bundles over the space of fixed maps. -/
theorem hasFibres_spherePositive {t : ℂ} (ht : t ≠ 0) :
    ((sectionBundle Γ m t t 2).sum (defBundle Γ m t)).HasFibres (.spherePositive Γ m t) :=
  (hasFibres_sectionBundle Γ m (.inr two_pos) t t).sum (hasFibres_defBundle Γ m ht)

theorem hasFibres_sphereNegative {t : ℂ} (ht : t ≠ 0) :
    ((tangentObstruction Γ m t).sum (autBundle Γ m t)).HasFibres (.sphereNegative Γ m t) :=
  (hasFibres_tangentObstruction Γ m t).sum (hasFibres_autBundle Γ m ht)

variable {Γ m} in
/-- Renumberings keep the Euler class of the virtual normal bundle. -/
theorem IsRenumbering.pullback_inverseNormalClass {ρ : Renumbering a b e}
    {Γ' : FixedGraph g d h a b e} {m' : Fin n → Fin a ⊕ Fin b} (hρ : IsRenumbering ρ Γ m Γ' m')
    (t : ℂ) : hρ.pullback (inverseNormalClass Γ' m' t) = inverseNormalClass Γ m t := by
  have h1 := (((hρ.carries_sectionBundle t t 2).sum (hρ.carries_defBundle t)).restrict
    (· ≠ 0)).eulerClass
  have h2 := (((hρ.carries_tangentObstruction t).sum (hρ.carries_autBundle t)).restrict
    (· ≠ 0)).eulerClass
  have h3 := TorusBundle.isUnit_eulerClass_moving ((sectionBundle Γ' m' t t 2).sum
    (defBundle Γ' m' t)) (two_lt_numPoints Γ' m')
  rw [inverseNormalClass, inverseNormalClass, map_mul, ← h1, ← h2, map_ringInverse _ h3]

namespace FixedSpace

theorem existsUnique_inverseNormalClass (t : ℂ) :
    ∃! y : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ y =
        (FixedMaps.inverseNormalClass Γ.graph Γ.mark t).1 :=
  existsUnique_pullback_glue (c := fun Γ => (FixedMaps.inverseNormalClass Γ.graph Γ.mark t).1)
    fun _ _ _ hρ => congrArg Subtype.val (hρ.pullback_inverseNormalClass t)

/-- The inverse of the Euler class of the **virtual normal bundle** of the space of fixed maps, in
the space of stable maps to the sphere. -/
def inverseNormalClass (t : ℂ) : ComplexCohomology (FixedSpace g h n d) :=
  (existsUnique_inverseNormalClass t).choose

variable (G : NumberedGraph g h n d) {t : ℂ}

theorem pullback_glue_inverseNormalClass (t : ℂ) :
    ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (inverseNormalClass t) =
      (FixedMaps.inverseNormalClass G.graph G.mark t).1 :=
  (existsUnique_inverseNormalClass t).choose_spec.1 G

/-- **The Euler class of the virtual normal bundle** of the space of fixed maps is the quotient of
those of any two bundles whose fibres are the parts of the virtual tangent space that the torus
moves. -/
theorem pullback_glue_inverseNormalClass_eq (ht : t ≠ 0)
    {B B' : TorusBundle (fun v => (G.graph.genus v : ℕ)) (numPoints G.graph G.mark)}
    (hB : B.HasFibres (NaturalRepresentation.spherePositive G.graph G.mark t).moving)
    (hB' : B'.HasFibres (NaturalRepresentation.sphereNegative G.graph G.mark t).moving) :
    ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ (inverseNormalClass t) =
      (B'.eulerClass (two_lt_numPoints G.graph G.mark) *
        Ring.inverse (B.eulerClass (two_lt_numPoints G.graph G.mark))).1 := by
  rw [pullback_glue_inverseNormalClass, hB.eulerClass_eq (hasFibres_spherePositive _ _ ht).moving,
    hB'.eulerClass_eq (hasFibres_sphereNegative _ _ ht).moving]
  rfl

end FixedSpace

end GromovWitten.FixedMaps
