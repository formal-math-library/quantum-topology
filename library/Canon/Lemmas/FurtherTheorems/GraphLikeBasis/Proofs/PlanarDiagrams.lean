/-
Stacking, reflecting and closing planar matchings, and their linear combinations.
-/
import Canon.Bridge.Proofs.Export.Skein.NegligibleMatchings
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.CupCap

/-!
# Planar matchings and their combinations

Planar matchings are the diagrams of the Temperley–Lieb category, with the same stacking and the
same closed loops.  So the laws of diagrams hold for matchings: those of the identity and of the
reflection in a horizontal line, and the number of circles of the closure of two matchings does not
depend on which of them comes first.

## Main results

* `FurtherTheorems.GraphLikeBasis.matching_comp_id`, `FurtherTheorems.GraphLikeBasis.matching_id_comp`
* `FurtherTheorems.GraphLikeBasis.reflect_comp`, `FurtherTheorems.GraphLikeBasis.loopCount_reflect`
* `FurtherTheorems.GraphLikeBasis.hom_induction`: a morphism is a combination of diagrams.
* `FurtherTheorems.GraphLikeBasis.closureTrace_comp_comm`: closures of composites.
-/

noncomputable section

open CategoryTheory Function
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (capAt capCup closureCount loopCount)
open Canon.TL (basis diagram closureTrace)
open TemperleyLiebB (Diagram IsCupCapAt cupCap_stack)

namespace FurtherTheorems.GraphLikeBasis

variable {m n k : ℕ}

/-- A matching is known by its arcs. -/
theorem matching_ext : ∀ {D E : PlanarMatching m n}, D.partner = E.partner → D = E
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-! ### The laws of stacking -/

/-- Straight strands on top change nothing. -/
theorem matching_comp_id (D : PlanarMatching m n) : D.comp (PlanarMatching.id n) = D := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  rw [← Diagram.toMatching_id, ← Diagram.toMatching_comp, Diagram.comp_id]

/-- Straight strands below change nothing. -/
theorem matching_id_comp (D : PlanarMatching m n) : (PlanarMatching.id m).comp D = D := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  rw [← Diagram.toMatching_id, ← Diagram.toMatching_comp, Diagram.id_comp]

/-- Straight strands on top close no loop. -/
theorem loopCount_id_right (D : PlanarMatching m n) : loopCount D (PlanarMatching.id n) = 0 := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  rw [← Diagram.toMatching_id, Diagram.loopCount_toMatching, Diagram.loops_id_right]

/-- Straight strands below close no loop. -/
theorem loopCount_id_left (D : PlanarMatching m n) : loopCount (PlanarMatching.id m) D = 0 := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  rw [← Diagram.toMatching_id, Diagram.loopCount_toMatching, Diagram.loops_id_left]

/-- A matching joins an even number of points. -/
theorem even_add (D : PlanarMatching m n) : Even (m + n) := by
  by_contra h
  have h0 := TemperleyLiebB.card_diagram m n
  rw [if_neg h] at h0
  exact (Fintype.card_eq_zero_iff.1 h0).false (Diagram.toMatching.symm D)

/-! ### Reflection in a horizontal line -/

/-- The reflected diagram has the reflected matching. -/
theorem toMatching_flip (a : Diagram m n) :
    Diagram.toMatching a.flip = (Diagram.toMatching a).reflect :=
  matching_ext rfl

/-- Reflecting twice changes nothing. -/
theorem reflect_reflect (D : PlanarMatching m n) : D.reflect.reflect = D :=
  matching_ext (funext fun x => by cases x <;> exact Sum.swap_swap _)

/-- Straight strands are their own reflection. -/
theorem reflect_id (n : ℕ) : (PlanarMatching.id n).reflect = PlanarMatching.id n :=
  matching_ext (funext fun x => by cases x <;> rfl)

/-- Reflection changes the order of a stack. -/
theorem reflect_comp (D : PlanarMatching m n) (E : PlanarMatching n k) :
    (D.comp E).reflect = E.reflect.comp D.reflect := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective E
  rw [← Diagram.toMatching_comp, ← toMatching_flip, Diagram.flip_comp, Diagram.toMatching_comp,
    toMatching_flip, toMatching_flip]

/-- Reflected stacks close as many loops. -/
theorem loopCount_reflect (D : PlanarMatching m n) (E : PlanarMatching n k) :
    loopCount E.reflect D.reflect = loopCount D E := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective E
  rw [← toMatching_flip, ← toMatching_flip, Diagram.loopCount_toMatching,
    Diagram.loopCount_toMatching, Diagram.loops_flip]

/-! ### Combinations of matchings -/

variable {R : Type*} [CommRing R] {δ : R}

/-- The basis consists of the diagrams. -/
theorem basis_apply (D : PlanarMatching m n) : basis δ m n D = diagram δ D :=
  congrFun Finsupp.coe_basisSingleOne D

/-- Every morphism of the Temperley–Lieb category is a sum of multiples of diagrams. -/
theorem hom_induction {P : (TLCat.of δ m ⟶ TLCat.of δ n) → Prop} (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : R) D, P (r • diagram δ D))
    (f : TLCat.of δ m ⟶ TLCat.of δ n) : P f := by
  rw [← (basis δ m n).sum_repr f]
  exact Finset.sum_induction _ P add zero fun D _ => basis_apply (δ := δ) D ▸ smul _ D

/-- The diagram of straight strands is the identity. -/
theorem diagram_id (δ : R) (n : ℕ) : diagram δ (PlanarMatching.id n) = 𝟙 (TLCat.of δ n) := rfl

/-- Stacking diagrams: the stacked diagram times the value of the closed loops. -/
theorem diagram_comp (D : PlanarMatching m n) (E : PlanarMatching n k) :
    diagram δ D ≫ diagram δ E = δ ^ loopCount D E • diagram δ (D.comp E) := by
  refine (Finsupp.sum_single_index (by simp)).trans ((Finsupp.sum_single_index (by simp)).trans ?_)
  rw [one_mul, one_mul, diagram, Finsupp.smul_single_one]

/-! ### Closures -/

/-- The closure of a stack does not depend on which matching is below. -/
theorem loopCount_add_closureCount_comm (D : PlanarMatching m n) (E : PlanarMatching n m) :
    loopCount D E + closureCount (D.comp E) = loopCount E D + closureCount (E.comp D) := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective E
  simp only [Diagram.loopCount_toMatching, ← Diagram.toMatching_comp,
    Export.closureCount_toMatching, Diagram.loops_add_closureLoops_comm a b]

/-- The closure of the reflected matching has as many circles. -/
theorem closureCount_reflect (D : PlanarMatching n n) :
    closureCount D.reflect = closureCount D := by
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective D
  rw [← toMatching_flip, Export.closureCount_toMatching, Export.closureCount_toMatching,
    Diagram.closureLoops_flip]

/-- The closure of two diagrams. -/
theorem closureTrace_diagram_comp (D : PlanarMatching m n) (E : PlanarMatching n m) :
    closureTrace (diagram δ D ≫ diagram δ E) = δ ^ (loopCount D E + closureCount (D.comp E)) := by
  rw [diagram_comp, map_smul, ← basis_apply, closureTrace, Module.Basis.constr_basis, smul_eq_mul,
    pow_add]

/-- The closure of a composite does not depend on the order. -/
theorem closureTrace_comp_comm (f : TLCat.of δ m ⟶ TLCat.of δ n) (g : TLCat.of δ n ⟶ TLCat.of δ m) :
    closureTrace (f ≫ g) = closureTrace (g ≫ f) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' =>
    rw [Preadditive.add_comp, Preadditive.comp_add, map_add, map_add, hf, hf']
  | smul r D =>
    rw [Linear.smul_comp, Linear.comp_smul, map_smul, map_smul]
    congr 1
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' =>
      rw [Preadditive.add_comp, Preadditive.comp_add, map_add, map_add, hg, hg']
    | smul s E =>
      rw [Linear.smul_comp, Linear.comp_smul, map_smul, map_smul, closureTrace_diagram_comp,
        closureTrace_diagram_comp, loopCount_add_closureCount_comm]

/-! ### A cap with its cup -/

/-- The arcs of a cap with its cup. -/
theorem isCupCapAt_capCup (i : Fin (n - 1)) : IsCupCapAt (capCup i).partner i := by
  rw [show (capCup i).partner = PlanarMatching.capCupPartner i from rfl]
  refine ⟨by omega, ?_, ?_, fun j h h' => ?_⟩ <;>
    simp [PlanarMatching.capCupPartner, Fin.ext_iff, *]

/-- A cap with its cup is its own reflection. -/
theorem reflect_capCup (i : Fin (n - 1)) : (capCup i).reflect = capCup i :=
  matching_ext (funext fun x => by
    show (PlanarMatching.capCupPartner (n := n) i x.swap).swap = PlanarMatching.capCupPartner i x
    rcases x with x | x <;> simp only [PlanarMatching.capCupPartner, Sum.swap_inl, Sum.swap_inr,
      Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl)

/-- A cap with its cup closes a loop below a matching with this cap. -/
theorem capCup_comp {i : Fin (n - 1)} (D : PlanarMatching n k)
    (h : ∀ hi : (i : ℕ) + 1 < n, D.partner (.inl ⟨i, by omega⟩) = .inl ⟨i + 1, hi⟩) :
    diagram δ (capCup i) ≫ diagram δ D = δ • diagram δ D := by
  obtain ⟨b, rfl⟩ := Diagram.toMatching.surjective D
  have hU := isCupCapAt_capCup i
  generalize capCup i = U at hU ⊢
  obtain ⟨a, rfl⟩ := Diagram.toMatching.surjective U
  obtain ⟨hl, hc⟩ := cupCap_stack b.isPairing a.isPairing hU h
  rw [diagram_comp, Diagram.loopCount_toMatching, ← Diagram.toMatching_comp,
    show a.loops b = 1 from hl, show a.comp b = b from Subtype.ext hc, pow_one]

/-- The two ends of a cap. -/
theorem capAt_partner (i : Fin (n + 1)) :
    (capAt i).partner (.inl ⟨i, by omega⟩) = .inl ⟨i + 1, by omega⟩ := by
  have h : ∀ s : Fin 2, PlanarMatching.insertCapEquiv (m := n) i (.inl s) =
    .inl ⟨i + s, by omega⟩ := fun s => rfl
  refine (congrArg (capAt i).partner (h 0).symm).trans (Eq.trans ?_ (h 1))
  exact congrArg (PlanarMatching.insertCapEquiv i) (congrArg (Sum.map Fin.rev _)
    (Equiv.symm_apply_apply _ _))

end FurtherTheorems.GraphLikeBasis

end
