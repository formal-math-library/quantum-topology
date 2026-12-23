/-
The classes on the space of fixed maps that enter the virtual localisation formula.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FixedPullback
import Canon.Lemmas.GromovWitten.FixedMaps.RenumberedBundles

/-!
# The virtual class and the virtual normal bundle on the space of fixed maps

The fixed maps with one numbered graph are glued from the curves at its vertices.  A class on the
space of all fixed maps is given by its pullbacks along the gluing maps.  In this way we define the
virtual class, the Euler class of the virtual normal bundle, the cotangent line classes and the
classes that are pulled back by the evaluation maps.

## Main definitions

* `GromovWitten.FixedMaps.FixedSpace.virtualClass`: the virtual class.
* `GromovWitten.FixedMaps.FixedSpace.normalClass`: the Euler class of the virtual normal bundle.
* `GromovWitten.FixedMaps.FixedSpace.psi`: the cotangent line classes.
* `GromovWitten.FixedMaps.FixedSpace.ev`: the pullbacks along the evaluation maps.

## Main results

* `GromovWitten.FixedMaps.FixedSpace.isUnit_normalClass`
* `GromovWitten.FixedMaps.FixedSpace.pullback_glue_integrand`: the integrand of the virtual
  localisation formula.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n : ℕ}

/-- New numbers do not change the image of a marked point. -/
theorem IsRenumbering.vertexPlace_mark {a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e}
    {m m' : Fin n → Fin a ⊕ Fin b} {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ m Γ' m')
    (k : Fin n) : vertexPlace (m' k) = vertexPlace (m k) := by
  have h1 : m' k = ρ.vertex (m k) := by
    have h2 : FixedMaps.slotVertex Γ' m' (.inr (k.natAdd h)) =
      ρ.vertex (FixedMaps.slotVertex Γ m (.inr (k.natAdd h))) := hρ.slotVertex (.inr _)
    simpa [FixedMaps.slotVertex] using h2
  rw [h1]
  rcases m k with v | v <;> rfl

namespace FixedSpace

/-- A class on the space of fixed maps is determined by its pullbacks. -/
theorem ext_pullback {x y : ComplexCohomology (FixedSpace g h n d)}
    (hxy : ∀ Γ : NumberedGraph g h n d, ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x =
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ y) : x = y := by
  refine (existsUnique_pullback_glue (c := fun Γ => ComplexCohomology.pullback
    ⟨Γ.glue, Γ.continuous_glue⟩ y) fun hm hm' ρ hρ => ?_).unique hxy fun _ => rfl
  refine (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ _).trans
    (congrArg (ComplexCohomology.pullback · y) (ContinuousMap.ext fun x => ?_))
  exact Subtype.ext ((glueMap_eq_iff hm hm').2 ⟨_, hρ, rfl⟩).symm

theorem existsUnique_virtualClass (t : ℂ) (α : Fin 3 → ℂ) :
    ∃! x : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x =
        (FixedMaps.virtualClass Γ.graph Γ.mark t α).1 :=
  existsUnique_pullback_glue (c := fun Γ => (FixedMaps.virtualClass Γ.graph Γ.mark t α).1)
    fun _ _ _ hρ => congrArg Subtype.val (hρ.pullback_virtualClass t α)

theorem existsUnique_normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    ∃! y : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ y =
        (FixedMaps.normalClass Γ.graph Γ.mark x t α).1 :=
  existsUnique_pullback_glue (c := fun Γ => (FixedMaps.normalClass Γ.graph Γ.mark x t α).1)
    fun _ _ _ hρ => congrArg Subtype.val (hρ.pullback_normalClass x t α)

theorem existsUnique_psi (t : ℂ) (k : Fin n) :
    ∃! x : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x =
        (-(markBundle Γ.graph Γ.mark t (k.natAdd h)).eulerClass
          (two_lt_numPoints Γ.graph Γ.mark)).1 :=
  existsUnique_pullback_glue (c := fun Γ => (-(markBundle Γ.graph Γ.mark t (k.natAdd h)).eulerClass
    (two_lt_numPoints Γ.graph Γ.mark)).1) fun _ _ _ hρ => congrArg Subtype.val
      ((map_neg _ _).trans (congrArg Neg.neg (hρ.carries_markBundle t (k.natAdd h)).eulerClass))

theorem existsUnique_ev (k : Fin n) (c : Fin 2 → ℂ) :
    ∃! x : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x =
        algebraMap ℂ _ (c (vertexPlace (Γ.mark k))) :=
  existsUnique_pullback_glue (c := fun Γ => algebraMap ℂ _ (c (vertexPlace (Γ.mark k))))
    fun _ _ _ hρ => (AlgHom.commutes _ _).trans (by rw [hρ.vertexPlace_mark k])

/-- The **virtual class** of the space `F` of fixed maps, as a class on `F`: the Euler class of the
bundle of the obstructions `H¹(C, f^*TX)` that the torus does not move.  Every bundle with these
fibres has this Euler class (`pullback_glue_virtualClass_eq`).  For weights in general position the
torus moves all obstructions, and the class is `1` (`virtualClass_eq_one`). -/
def virtualClass (t : ℂ) (α : Fin 3 → ℂ) : ComplexCohomology (FixedSpace g h n d) :=
  (existsUnique_virtualClass t α).choose

/-- The Euler class of the **virtual normal bundle** of the space of fixed maps, to which discs are
joined at the first `h` marked points.  It is the quotient of the Euler classes of any two bundles
whose difference has the moving part of the virtual tangent space as its fibres
(`pullback_glue_normalClass_eq`). -/
def normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) : ComplexCohomology (FixedSpace g h n d) :=
  (existsUnique_normalClass x t α).choose

/-- The **cotangent line class** at a marked point, with the action of the torus. -/
def psi (t : ℂ) (k : Fin n) : ComplexCohomology (FixedSpace g h n d) :=
  (existsUnique_psi t k).choose

/-- The **pullback along the evaluation map** at a marked point of the class on `X` that restricts
to `c 0` and `c 1` at the fixed points over `0` and `∞`. -/
def ev (k : Fin n) (c : Fin 2 → ℂ) : ComplexCohomology (FixedSpace g h n d) :=
  (existsUnique_ev k c).choose

variable (Γ : NumberedGraph g h n d)

theorem pullback_glue_virtualClass (t : ℂ) (α : Fin 3 → ℂ) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (virtualClass t α) =
      (FixedMaps.virtualClass Γ.graph Γ.mark t α).1 :=
  (existsUnique_virtualClass t α).choose_spec.1 Γ

theorem pullback_glue_normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (normalClass x t α) =
      (FixedMaps.normalClass Γ.graph Γ.mark x t α).1 :=
  (existsUnique_normalClass x t α).choose_spec.1 Γ

theorem pullback_glue_psi (t : ℂ) (k : Fin n) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (psi t k) =
      (-(markBundle Γ.graph Γ.mark t (k.natAdd h)).eulerClass
        (two_lt_numPoints Γ.graph Γ.mark)).1 :=
  (existsUnique_psi t k).choose_spec.1 Γ

theorem pullback_glue_ev (k : Fin n) (c : Fin 2 → ℂ) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (ev k c) =
      algebraMap ℂ _ (c (vertexPlace (Γ.mark k))) :=
  (existsUnique_ev k c).choose_spec.1 Γ

/-- The Euler class of the virtual normal bundle of the maps with one graph is invertible. -/
theorem isUnit_normalClass_graph (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    IsUnit (FixedMaps.normalClass Γ.graph Γ.mark x t α) :=
  (TorusBundle.isUnit_eulerClass_moving _ _).mul
    (TorusBundle.isUnit_eulerClass_moving _ _).ringInverse

/-- **The Euler class of the virtual normal bundle is invertible.** -/
theorem isUnit_normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    IsUnit (normalClass x t α : ComplexCohomology (FixedSpace g h n d)) := by
  obtain ⟨y, hy, -⟩ := existsUnique_pullback_glue (g := g) (d := d) (h := h) (n := n)
    (c := fun Γ => (Ring.inverse (FixedMaps.normalClass Γ.graph Γ.mark x t α)).1)
    fun {_ _ _ Γ' Γ'' m m'} hm hm' ρ hρ => by
      have h1 := congrArg Ring.inverse (hρ.pullback_normalClass x t α)
      rw [← map_ringInverse _ (isUnit_normalClass_graph ⟨_, _, hm'⟩ x t α)] at h1
      exact congrArg Subtype.val h1
  have h1 : normalClass x t α * y = 1 := ext_pullback fun Γ => by
    rw [map_mul, map_one, pullback_glue_normalClass, hy]
    exact congrArg Subtype.val (Ring.mul_inverse_cancel _ (isUnit_normalClass_graph Γ x t α))
  have h2 : y * normalClass x t α = 1 := ext_pullback fun Γ => by
    rw [map_mul, map_one, pullback_glue_normalClass, hy]
    exact congrArg Subtype.val (Ring.inverse_mul_cancel _ (isUnit_normalClass_graph Γ x t α))
  exact ⟨⟨_, y, h1, h2⟩, rfl⟩

/-- The inverse of the Euler class of the virtual normal bundle, on the maps with one graph. -/
theorem pullback_glue_inverse_normalClass (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (Ring.inverse (normalClass x t α)) =
      (Ring.inverse (FixedMaps.normalClass Γ.graph Γ.mark x t α)).1 := by
  refine left_inv_eq_right_inv (a := (FixedMaps.normalClass Γ.graph Γ.mark x t α).1) ?_
    (congrArg Subtype.val (Ring.mul_inverse_cancel _ (isUnit_normalClass_graph Γ x t α)))
  rw [← pullback_glue_normalClass, ← map_mul, Ring.inverse_mul_cancel _ (isUnit_normalClass x t α),
    map_one]

/-- The **integrand of the virtual localisation formula** on the maps with one graph. -/
theorem pullback_glue_integrand (x : Fin h → ℂ) (t : ℂ) (α : Fin 3 → ℂ) (κ : Fin n → ℕ)
    (c : Fin n → Fin 2 → ℂ) :
    ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ (virtualClass t α *
      Ring.inverse (normalClass x t α) * (List.ofFn fun k => psi t k ^ κ k * ev k (c k)).prod) =
    (∏ k, c k (vertexPlace (Γ.mark k))) • (FixedMaps.virtualClass Γ.graph Γ.mark t α *
      Ring.inverse (FixedMaps.normalClass Γ.graph Γ.mark x t α) *
        ∏ k, (-(markBundle Γ.graph Γ.mark t (k.natAdd h)).eulerClass
          (two_lt_numPoints Γ.graph Γ.mark)) ^ κ k).1 := by
  let ψ (k : Fin n) := -(markBundle Γ.graph Γ.mark t (k.natAdd h)).eulerClass
    (two_lt_numPoints Γ.graph Γ.mark)
  have h1 : ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩
      (List.ofFn fun k => psi t k ^ κ k * ev k (c k)).prod =
        (∏ k, ψ k ^ κ k * algebraMap ℂ _ (c k (vertexPlace (Γ.mark k)))).1 := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    refine Eq.trans ?_ (map_list_prod (Subalgebra.val _) _).symm
    rw [List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_pow _ _ _).trans
      (congrArg (· ^ κ k) (pullback_glue_psi Γ t k))) (pullback_glue_ev Γ k (c k)))
  rw [map_mul, map_mul, pullback_glue_virtualClass, pullback_glue_inverse_normalClass, h1,
    prod_mul_distrib, ← map_prod, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul, ← Subalgebra.coe_smul,
    Algebra.smul_def, mul_comm (algebraMap ℂ _ _), mul_assoc _ (∏ k, ψ k ^ κ k)]

end FixedSpace

end GromovWitten.FixedMaps
