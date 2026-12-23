/-
The integral over the fixed maps with one graph, by the Euler class of their virtual normal bundle.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.GenericWeights
import Canon.Lemmas.GromovWitten.ToricMaps.GraphValue
import Canon.Lemmas.GromovWitten.ToricMaps.NormalClass

/-!
# The integral over the fixed maps with one graph

The stable maps to a toric threefold that the torus fixes and that have one graph are given by the
curves at its vertices.  The integral over these maps in the virtual localisation formula is the
integral over the moduli of these curves, against the Euler class of the virtual normal bundle.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.normalClass_eq`: the Euler class for generic parameters.
* `GromovWitten.ToricTriangulation.MapGraph.integral_eq_inverse_normalClass`: the integral.
-/

open Finset FurtherTheory FurtherNotions StableNodalCurve StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricTriangulation

open CurveGraph
open FixedMaps (TorusBundle)

variable {X : ToricTriangulation} {u : Fin 3 → ℂ}

namespace MapGraph

section

variable {V E : Type} {n : ℕ} {Γ : X.MapGraph V E n} (hu : X.IsGeneric u)
include hu

theorem endWeight_speed_ne_zero (s : E × Bool) : endWeight (Γ.speed u) s ≠ 0 := by
  rw [Γ.endWeight_speed]
  exact div_ne_zero (hu.torusWeight_ne_zero _ _) (Nat.cast_ne_zero.2 (Γ.degree_pos s.1).ne')

/-- The weights of the tangent lines of two edges that meet do not cancel. -/
theorem sum_endWeight_ne_zero [DecidableEq V] [Fintype E] {v : V} (hv : (Γ.edgeEnds v).card = 2) :
    ∑ s ∈ Γ.edgeEnds v, endWeight (Γ.speed u) s ≠ 0 := by
  classical
  obtain ⟨s, s', hne, hs⟩ := card_eq_two.1 hv
  have h1 : Γ.ends s.1 s.2 = v := mem_edgeEnds.1 (hs ▸ mem_insert_self s _)
  have h2 : Γ.ends s'.1 s'.2 = v := mem_edgeEnds.1 (hs ▸ mem_insert_of_mem (mem_singleton_self s'))
  rw [hs, sum_pair hne, Γ.endWeight_speed, Γ.endWeight_speed, h1, h2]
  exact hu.div_add_div_ne_zero _ _ _ (Γ.degree_pos _) (Γ.degree_pos _)

variable [DecidableEq V] [Fintype V] [Fintype E]

/-- For generic parameters the torus fixes no obstruction and no tangent vector of the threefold at
the image of a vertex. -/
theorem normalClass_eq : Γ.normalClass u =
    (Γ.vertexSections (Γ.weight u)).eulerClass Γ.two_lt_numPoints *
      ((Γ.edgeSections (Γ.weight u) (Γ.speed u) Γ.lineDegree).moving.eulerClass Γ.two_lt_numPoints *
        (Γ.defBundle (Γ.speed u)).eulerClass Γ.two_lt_numPoints) *
    Ring.inverse ((Γ.endValues (Γ.weight u)).eulerClass Γ.two_lt_numPoints *
      ((Γ.vertexObstructions (Γ.weight u)).eulerClass Γ.two_lt_numPoints *
        ((Γ.edgeObstructions (Γ.weight u) (Γ.speed u) Γ.lineDegree).eulerClass Γ.two_lt_numPoints *
          (Γ.autBundle (Γ.speed u)).eulerClass Γ.two_lt_numPoints))) := by
  have hW (v : V) (i) : Γ.weight u v i ≠ 0 := hu.torusWeight_ne_zero _ _
  have hd (k : E) : (Γ.degree k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  simp only [normalClass, TorusBundle.eulerClass_moving_sum]
  rw [TorusBundle.eulerClass_moving_of_ne_zero (Γ.vertexSections (Γ.weight u)) _ fun i => hW _ _,
    TorusBundle.eulerClass_moving_of_ne_zero (Γ.defBundle (Γ.speed u)),
    TorusBundle.eulerClass_moving_of_ne_zero (Γ.endValues (Γ.weight u)) _ fun i => hW _ _,
    TorusBundle.eulerClass_moving_of_ne_zero (Γ.vertexObstructions (Γ.weight u)) _ fun i => hW _ _,
    TorusBundle.eulerClass_moving_of_ne_zero (Γ.edgeObstructions (Γ.weight u) (Γ.speed u)
      Γ.lineDegree),
    TorusBundle.eulerClass_moving_of_ne_zero (Γ.autBundle (Γ.speed u)) _ fun i =>
      endWeight_speed_ne_zero hu _]
  · rintro ⟨k, i, ⟨j, hj⟩, _⟩
    have hi : i ≠ Γ.axis k false := by
      rintro rfl
      rw [lineDegree, sub_self, Matrix.cons_val_zero, mem_Ioo] at hj
      omega
    exact hu.sub_mul_div_ne_zero _ hi j (Γ.degree k)
  · rintro ⟨_ | _, i, _⟩
    exacts [endWeight_speed_ne_zero hu _, sum_endWeight_ne_zero hu i.2.2]

end

variable {V E n : ℕ} {Γ : X.MapGraph (Fin V) (Fin E) n}

/-- **The integral over the fixed maps with one graph** is that of the powers `κ` of the cotangent
line classes at the marked points over the Euler class of the virtual normal bundle.  A map with
this graph has the automorphisms of the covers besides those of the curves at the vertices. -/
theorem integral_eq_inverse_normalClass (hΓ : Γ.order = endsFirst E n)
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (hu : X.IsGeneric u)
    (κ : Fin n → ℕ) :
    FixedLocus.integral Γ.genus (Γ.weight u) (fun k b => (Γ.ends k b, Γ.axis k b))
      (fun k i => ![2, (Γ.side k).normalDegree.1, (Γ.side k).normalDegree.2] (i - Γ.axis k false))
      Γ.degree (fun v => (Γ.marksAt v).map κ) =
    (∏ k, (Γ.degree k : ℂ))⁻¹ * DeligneMumford.productIntegral Γ.genus Γ.numPoints
      (Ring.inverse (Γ.normalClass u) *
        ∏ y, (-(Γ.markBundle (Γ.speed u) y).eulerClass Γ.two_lt_numPoints) ^ κ y).1 := by
  have key {R : Type 1} [CommRing R] {x a b m c i j : R} (h1 : x * a = b * m) (h2 : c = a * j)
      (h3 : c * i = 1) (h4 : b * j = 1) : x = i * m := by
    linear_combination (-x) * h3 + x * i * h2 + j * i * h1 + i * m * h4
  have hN := Γ.isUnit_normalClass u
  have h1 := prod_vertexTerm_mul (W := Γ.weight u) (axis := Γ.axis) (d := Γ.degree)
    (fun k i => ![2, (Γ.side k).normalDegree.1, (Γ.side k).normalDegree.2] (i - Γ.axis k false)) κ
    hΓ hpt (fun v i => hu.torusWeight_ne_zero _ _) (c := Γ.speed u) (fun k => rfl)
    (fun k => endWeight_speed_ne_zero hu (k, false)) fun v _ hv => sum_endWeight_ne_zero hu hv
  have h2 := normalClass_eq (Γ := Γ) hu
  have h3 := Ring.mul_inverse_cancel _ hN
  rw [h2] at hN
  have h4 := Ring.mul_inverse_cancel _ (isUnit_ringInverse.1 (isUnit_of_mul_isUnit_right hN))
  rw [integral_eq_productIntegral _ κ hΓ hpt (c := Γ.speed u) fun k b => Γ.endWeight_speed (k, b),
    div_eq_inv_mul, ← smul_eq_mul (∏ k, coverClass _ _ _ _), ← map_smul, ← Subalgebra.coe_smul,
    Algebra.smul_def]
  refine congrArg (_ * DeligneMumford.productIntegral _ _ ·) (congrArg Subtype.val ?_)
  exact key h1 h2 h3 h4

end MapGraph

end GromovWitten.ToricTriangulation
