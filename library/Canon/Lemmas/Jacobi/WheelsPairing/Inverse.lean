/-
Inverses of wheels elements in pairings.
-/
import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.WheelsPairing.Product

/-!
# The inverse of the wheels element at a colour

The inverse of the wheels element at a colour is balanced and group-like, as is the wheels
element itself. If the colour is joined by a strut to one other factor alone, and not to itself,
the inverse contributes the inverse of a pairing of two wheels elements.

## Main definitions and results

* `Jacobi.GaussianParts.invWheelsColour`: the inverse of the wheels element at a colour.
* `Jacobi.GaussianParts.pairingSeries_wheelsColour_mul_of_eq_zero`,
  `Jacobi.GaussianParts.pairingSeries_invWheelsColour_mul`: the two steps.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

variable (k) in
/-- The inverse of the wheels element at a colour. -/
def invWheelsColour (c : Colour q) : GradedCompletion (degreePart k (colourKinds q)) :=
  GradedCompletion.exp (-wheelsLog k c)

/-- The wheels element times its inverse is one. -/
theorem wheelsColour_mul_invWheelsColour (c : Colour q) :
    wheelsColour k c * invWheelsColour k c = 1 := by
  rw [wheelsColour_eq_exp, invWheelsColour]
  exact exp_mul_exp_neg (component_zero_wheelsLog c)

/-- The inverse times the wheels element is one. -/
theorem invWheelsColour_mul_wheelsColour (c : Colour q) :
    invWheelsColour k c * wheelsColour k c = 1 := by
  rw [wheelsColour_eq_exp, invWheelsColour]
  simpa only [neg_neg] using exp_mul_exp_neg (x := -wheelsLog k c)
    (by rw [map_neg, component_zero_wheelsLog, neg_zero])

/-- A right inverse of the wheels element at a colour is its inverse. -/
theorem eq_invWheelsColour {c : Colour q} {y : GradedCompletion (degreePart k (colourKinds q))}
    (h : wheelsColour k c * y = 1) : y = invWheelsColour k c :=
  (left_inv_eq_right_inv (invWheelsColour_mul_wheelsColour c) h).symm

/-- A change of colours of the inverse. -/
theorem map_recolourHom_invWheelsColour (f : Colour p → Colour q) (c : Colour p) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) (invWheelsColour k c) =
      invWheelsColour k (f c) := by
  refine eq_invWheelsColour ?_
  rw [← map_recolourHom_wheelsColour f c, ← map_mul, wheelsColour_mul_invWheelsColour, map_one]

/-- The inverse of the wheels element of open diagrams, placed at a colour. -/
theorem map_atColour_inverse_wheelsElement (c : Colour q) :
    GradedCompletion.map (atColour k c) (atColour_mem_degreePart c)
        (Ring.inverse (wheelsElement k)) =
      invWheelsColour k c := by
  refine eq_invWheelsColour ?_
  rw [← map_atColour_wheelsElement, ← map_mul, Ring.mul_inverse_cancel _
    (isUnit_of_component_zero_eq_one _ (component_zero_wheelsElement k)), map_one]

/-- The inverse is balanced. -/
theorem invWheelsColour_mem_balancedSeries (c : Colour q) :
    invWheelsColour k c ∈ balancedSeries k q := fun d => by
  rw [invWheelsColour]
  refine component_exp_mem (𝒮 := balancedPart k q) _ (fun m => ?_) d
  rw [map_neg, component_wheelsLog]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
  rw [wheel, atColour, AlgHom.ofLinearMap_apply, recolour_of]
  exact openClass_mem_balancedPart (wheelDiagram_legsOnVertices m) (Fintype.card_fin m)
    (Fintype.card_fin m) _

omit [CharZero k] in
/-- A series whose product with a group-like series is one is group-like. -/
theorem mem_groupLikeSeries_of_mul_eq_one
    {G H : GradedCompletion (degreePart k (colourKinds q))} (hG : G ∈ groupLikeSeries k q)
    (h : G * H = 1) (h' : H * G = 1) : H ∈ groupLikeSeries k q := by
  set s := PowerSeries.mapAlgHom (splitHom k q)
  set l := PowerSeries.mapAlgHom (leftCopy k q)
  set r := PowerSeries.mapAlgHom (rightCopy k q)
  have hG' : s G.1 = l G.1 * r G.1 := hG
  have e : (G.1 * H.1 : PowerSeries (TangleSpace k (colourKinds q))) = 1 :=
    congrArg Subtype.val h
  have e' : (H.1 * G.1 : PowerSeries (TangleSpace k (colourKinds q))) = 1 :=
    congrArg Subtype.val h'
  have hc : Commute (r G.1) (l H.1) := by
    refine PowerSeries.ext fun d => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [r, l, PowerSeries.mapAlgHom_apply]
  change s H.1 = l H.1 * r H.1
  refine left_inv_eq_right_inv (a := s G.1) ?_ ?_
  · rw [← map_mul, e', map_one]
  · rw [hG', hc.mul_mul_mul_comm, ← map_mul, ← map_mul, e, map_one, map_one, one_mul]

/-- The inverse is group-like. -/
theorem invWheelsColour_mem_groupLikeSeries (c : Colour q) :
    invWheelsColour k c ∈ groupLikeSeries k q :=
  mem_groupLikeSeries_of_mul_eq_one (wheelsColour_mem_groupLikeSeries c)
    (wheelsColour_mul_invWheelsColour c) (invWheelsColour_mul_wheelsColour c)

/-- The terms of the inverse are strutless, at its colour. -/
theorem component_invWheelsColour_mem (c : Colour q) (d : ℕ) :
    component _ d (invWheelsColour k c) ∈ strutlessPart k {c} d := by
  have : SetLike.GradedMonoid (strutlessPart k ({c} : Set (Colour q))) :=
    { one_mem := one_mem_strutlessPart _
      mul_mem := fun _ _ _ _ ha hb => mul_mem_strutlessPart ha hb }
  rw [invWheelsColour]
  refine component_exp_mem (𝒮 := strutlessPart k ({c} : Set (Colour q))) _ (fun m => ?_) d
  rw [map_neg, component_wheelsLog]
  refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
  rw [← union_one_eq_atColour]
  refine union_mem_strutlessPart c ?_
  exact Submodule.subset_span
    ⟨_, wheelDiagram_legsOnVertices m, Fintype.card_fin m, rfl⟩

/-- The terms of the inverse times a strutless series are strutless. -/
theorem component_invWheelsColour_mul_mem {c : Colour q} {S : Set (Colour q)}
    {R : GradedCompletion (degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) (d : ℕ) :
    component _ d (invWheelsColour k c * R) ∈ strutlessPart k (insert c S) d := by
  rw [component_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  exact mul_mem_strutlessPart
    (strutlessPart_mono (by simp) _ (component_invWheelsColour_mem c p.1))
    (strutlessPart_mono (Set.subset_insert c S) _ (hR p.2))

variable {A : Matrix (Colour q) (Colour q) k} {u w : Colour q} {S : Set (Colour q)}
  {R : GradedCompletion (degreePart k (colourKinds q))}

/-- A wheels element at a colour joined to the colour `w` alone. -/
theorem pairingSeries_wheelsColour_mul_of_eq_zero (hA : A.IsSymm)
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) (hu : ∀ c ∈ S, A u c = 0)
    (huu : A u u = 0) :
    pairingSeries A (wheelsColour k u * (wheelsColour k w * R)) =
      wheelsPairing k (A u w) * pairingSeries A (wheelsColour k w * R) := by
  rw [pairingSeries_wheelsColour_mul hA hR hu 1 fun s => ?_, one_mul]
  rw [huu, neg_zero, component_one]
  rcases s with - | s
  · simp
  · simp

/-- An inverse wheels element at a colour joined to the colour `w` alone. -/
theorem pairingSeries_invWheelsColour_mul (hA : A.IsSymm)
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) (hu : ∀ c ∈ S, A u c = 0)
    (huu : A u u = 0) :
    wheelsPairing k (A u w) *
        pairingSeries A (invWheelsColour k u * (wheelsColour k w * R)) =
      pairingSeries A (wheelsColour k w * R) := by
  have hcomm : ∀ x y : GradedCompletion (degreePart k (colourKinds q)), x * y = y * x :=
    fun x y => GradedCompletion.ext fun d => by
      rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun i _ => colouredOpenAlgebra.mul_comm k q _ _
  have e : invWheelsColour k u * (wheelsColour k w * R) =
      wheelsColour k w * (invWheelsColour k u * R) := by
    rw [← mul_assoc, hcomm (invWheelsColour k u), mul_assoc]
  rw [e, ← pairingSeries_wheelsColour_mul_of_eq_zero hA
    (component_invWheelsColour_mul_mem hR)
    (fun c hc => hc.elim (fun h => h ▸ huu) (hu c)) huu, ← e, ← mul_assoc,
    wheelsColour_mul_invWheelsColour, one_mul]

end GaussianParts

end Jacobi

end
