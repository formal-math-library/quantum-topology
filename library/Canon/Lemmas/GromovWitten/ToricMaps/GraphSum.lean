/-
The integral over the fixed maps to a toric threefold as a sum over numbered graphs.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GromovWitten.ToricMaps.FiniteGraphs

/-!
# The sum over the numbered graphs

A stable map to a toric threefold that the torus fixes has a numbered graph.  The integral
`GromovWitten.ToricTriangulation.fixedIntegral` is a sum over these graphs.

## Main results

* `GromovWitten.ToricMaps.fixedIntegral_eq_finsum`: the sum over the numbered graphs.
-/

open Finset FurtherNotions

open scoped Nat

noncomputable section

namespace GromovWitten.ToricMaps

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

namespace NumberedGraph

/-- For a class that is not zero the numbered graphs are the localisation graphs with marked points
on their vertices. -/
def equivLocalizationGraph (hβ : β ≠ 0) : NumberedGraph X g n β ≃
    Σ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
      Fin n → Fin Γ.1.numVertices where
  toFun Γ := ⟨⟨{
      numVertices := Γ.a
      numEdges := Γ.e
      place := Γ.graph.place
      genus := Γ.graph.genus
      endVertex := Γ.graph.ends
      endAxis := Γ.graph.axis
      degree := Γ.graph.degree
      degree_pos := Γ.graph.degree_pos
      adjacent := Γ.graph.adjacent
      connected := Γ.isConnected
      exists_edge := fun v =>
        (Γ.isConnected.exists_ends_eq ⟨0, Γ.e_pos hβ⟩ v).elim fun s hs => ⟨s.1, s.2, hs⟩
      numEdges_pos := Γ.e_pos hβ }, by
    dsimp only [ToricTriangulation.LocalizationGraph.totalGenus]
    have := Γ.genus_eq
    omega, Γ.curveClass_eq⟩, Γ.graph.mark⟩
  invFun Γ := {
    a := Γ.1.1.numVertices
    e := Γ.1.1.numEdges
    graph := {
      toCurveGraph := .ofEnds Γ.1.1.genus Γ.1.1.endVertex Γ.2
      place := Γ.1.1.place
      axis := Γ.1.1.endAxis
      degree := Γ.1.1.degree
      degree_pos := Γ.1.1.degree_pos
      adjacent := Γ.1.1.adjacent }
    order_eq := rfl
    pos := (Γ.1.1.endVertex ⟨0, Γ.1.1.numEdges_pos⟩ false).pos
    isConnected := Γ.1.1.connected
    genus_eq := by
      have h := ((GraphSum.isConnectedFrom_iff _ ⟨0, Γ.1.1.numEdges_pos⟩).2
        ⟨Γ.1.1.connected, Γ.1.1.exists_edge⟩).card_le_succ
      have h' := Γ.1.2.1
      rw [Fintype.card_fin, Fintype.card_fin] at h
      dsimp only [ToricTriangulation.LocalizationGraph.totalGenus] at h'
      dsimp only [CurveGraph.ofEnds]
      omega
    curveClass_eq := Γ.1.2.2
    stable := fun h => absurd h Γ.1.1.numEdges_pos.ne' }
  left_inv Γ := by
    obtain ⟨⟨⟨_, _, _, o, _, _⟩, _, _, _, _, _⟩, ho, _, _, _, _, _⟩ := Γ
    change o = _ at ho
    subst ho
    rfl
  right_inv _ := rfl

/-- The graphs of the constant maps are given by a fixed point. -/
def equivPlace (h : 2 < 2 * g + n) : NumberedGraph X g n 0 ≃ Fin X.numTriangles where
  toFun Γ := Γ.graph.place ⟨0, Γ.pos⟩
  invFun σ := {
    a := 1
    e := 0
    graph := {
      toCurveGraph := .ofEnds (fun _ => g) ![] fun _ => 0
      place := fun _ => σ
      axis := ![]
      degree := ![]
      degree_pos := fun k => k.elim0
      adjacent := fun k => k.elim0 }
    order_eq := rfl
    pos := one_pos
    isConnected := fun v w => Subsingleton.elim v w ▸ .refl v
    genus_eq := by simp [CurveGraph.ofEnds]
    curveClass_eq := rfl
    stable := fun _ => h }
  left_inv Γ := by
    have he := Γ.e_eq_zero
    have ha : Γ.a = 1 := by
      have h1 := Γ.a_le
      have h2 := Γ.pos
      omega
    obtain ⟨⟨⟨ge, ev, ma, o, _, _⟩, pl, ea, de, _, _⟩, ho, _, _, hg, _, _⟩ := Γ
    change o = _ at ho
    dsimp only at ha he
    subst ha he ho
    obtain rfl : ge = fun _ => g := funext fun v => by
      rw [Subsingleton.elim v 0]
      simpa using hg
    obtain rfl : ev = ![] := Subsingleton.elim _ _
    obtain rfl : ea = ![] := Subsingleton.elim _ _
    obtain rfl : de = ![] := Subsingleton.elim _ _
    obtain rfl : ma = fun _ => 0 := Subsingleton.elim _ _
    obtain ⟨p, rfl⟩ : ∃ p, pl = fun _ => p :=
      ⟨pl 0, funext fun v => congrArg pl (Subsingleton.elim _ _)⟩
    rfl
  right_inv _ := rfl

end NumberedGraph

/-- There are no constant maps of an unstable curve. -/
theorem integral_eq_zero_of_le_two (h : 2 * g + n ≤ 2) (w : Fin 3 → ℂ) (κ : Fin n → ℕ) :
    FixedLocus.integral (V := 1) (fun _ => g) (fun _ => w) ![] ![] ![] (fun _ => .ofFn κ) = 0 := by
  rw [FixedLocus.integral]
  have : IsEmpty (∀ i : Fin 1, StableNodalCurve.Moduli g (FixedLocus.numPoints g
      (FixedLocus.branches (fun _ : Fin 1 => w) ![] ![] (fun _ => []) i).length
        (List.ofFn κ).length)) :=
    ⟨fun x => (StableMappingClass.Moduli.isEmpty_moduli_of_le_two (by
      simpa [FixedLocus.numPoints, FixedLocus.branches] using h)).false (x 0)⟩
  have := FurtherTheory.DeligneMumford.subsingleton_cohomology_of_isEmpty
      (X := ∀ i : Fin 1, StableNodalCurve.Moduli g (FixedLocus.numPoints g
      (FixedLocus.branches (fun _ : Fin 1 => w) ![] ![] (fun _ => []) i).length
        (List.ofFn κ).length))
  rw [Subsingleton.elim (Subtype.val _) 0, map_zero, mul_zero, zero_div]

/-- **The integral over the fixed maps is a sum over the numbered graphs.** -/
theorem fixedIntegral_eq_finsum (u : Fin 3 → ℂ) (κ : Fin n → ℕ)
    (c : Fin n → Fin X.numTriangles → ℂ) : X.fixedIntegral u g β κ c =
      ∑ᶠ Γ : NumberedGraph X g n β, (∏ k, c k (Γ.graph.place (Γ.graph.mark k))) *
        FixedLocus.integral Γ.graph.genus (fun v => X.torusWeight u (Γ.graph.place v))
          (fun k b => (Γ.graph.ends k b, Γ.graph.axis k b))
          (fun k i => ![2, (Γ.graph.side k).normalDegree.1, (Γ.graph.side k).normalDegree.2]
            (i - Γ.graph.axis k false)) Γ.graph.degree
          (fun v => ((List.finRange n).filter fun j => Γ.graph.mark j = v).map κ) /
            (Γ.a ! * Γ.e ! * 2 ^ Γ.e) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [ToricTriangulation.fixedIntegral, if_pos rfl]
    rcases le_or_gt (2 * g + n) 2 with h | h
    · have : IsEmpty (NumberedGraph X g n 0) := ⟨fun Γ => (Γ.stable Γ.e_eq_zero).not_ge h⟩
      simp only [integral_eq_zero_of_le_two h, mul_zero, sum_const_zero, finsum_of_isEmpty]
    · rw [← finsum_comp_equiv (NumberedGraph.equivPlace h).symm, finsum_eq_sum_of_fintype]
      refine sum_congr rfl fun σ _ => ?_
      have h1 : (fun _ => .ofFn κ : Fin 1 → List ℕ) =
          fun v => ((List.finRange n).filter fun j => 0 = v).map κ :=
        funext fun v => by simp [Subsingleton.elim v 0, List.ofFn_eq_map]
      rw [h1]
      refine (div_one _).symm.trans (congr (congrArg _ (congrArg _ ?_)) ?_)
      · congr 1 <;> exact Subsingleton.elim _ _
      · simp [NumberedGraph.equivPlace]
  · let E := NumberedGraph.equivLocalizationGraph (X := X) (g := g) (n := n) hβ
    have := Fintype.ofFinite (NumberedGraph X g n β)
    have : Finite {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β} :=
      .of_surjective (fun Γ => (E Γ).1) fun Γ =>
        ⟨E.symm ⟨Γ, fun _ => Γ.1.endVertex ⟨0, Γ.1.numEdges_pos⟩ false⟩, rfl⟩
    have := Fintype.ofFinite {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β}
    rw [ToricTriangulation.fixedIntegral, if_neg hβ, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, ← E.symm.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun Γ _ => sum_congr rfl fun p _ => ?_
    rw [ToricTriangulation.LocalizationGraph.fixedIntegral, mul_div_assoc]
    push_cast
    rfl

end GromovWitten.ToricMaps
