import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.Forest.StackForest
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.Jacobi.WheelsPairing.Series

/-!
# Changing the colours of the legs

A map of colours gives a map of the spaces of coloured open diagrams, which keeps the graph and
changes the colour of every leg. It respects products and degrees. The same construction puts
the legs of an open diagram at one colour.

## Main definitions and results

* `Jacobi.GaussianParts.recolour`, `recolourHom`: the change of colours.
* `Jacobi.GaussianParts.atColour`: an open diagram with all legs at one colour.
* `Jacobi.GaussianParts.map_atColour_wheelsElement`: the wheels element at a colour.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [CommRing k] {p q : ℕ} {S : Type} {κ : S → SiteKind}

/-- The class of a coloured graph has the degree of the graph. -/
theorem openClass_mem_degreePart {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) (col : L → Colour q) :
    openClass k col (G.cls k) ∈
      degreePart k (colourKinds q) ((Fintype.card V + Fintype.card L) / 2) := by
  rw [openClass_cls]
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h]
    exact of_mem_degreePart k (colourKinds q) (colouredTangle G col h)
  · rw [openValue_of_not_linked col h]
    exact Submodule.zero_mem _

/-- The change of colours along `f` from diagrams all of whose sites are free colours. -/
def recolour (hκ : ∀ s, κ s = SiteKind.asterisk) (f : S → Colour q) :
    TangleSpace k κ →ₗ[k] TangleSpace k (colourKinds q) :=
  TangleSpace.lift (fun D => openClass k (fun l => f (D.site l)) (D.graph.cls k))
    (fun D E h => by
      obtain ⟨v, g, hG, hl⟩ := h
      have hgraph : E.graph = (D.graph.relabel v).relabelLegs g := by
        rw [hG, Diagram.relabelLegs, Diagram.relabel, Diagram.map_map]
        congr 1
        ext x
        rcases x with ⟨w, i⟩ | l <;> rfl
      rw [hgraph, ← Space.relabelLegs_cls, Diagram.cls_relabel]
      exact openClass_relabelLegs g _ _ (fun l => congrArg f (site_of_iso g hl l)) _)
    (fun D v i j hij => by
      rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
      rfl)
    (fun D v w hD hvw => by
      rw [Diagram.cls_ihx D.graph hvw hD, map_add]
      rfl)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [hκ]))
    (fun _ s _ hs _ => absurd hs (by simp [hκ]))

/-- Recolouring a diagram gives the class of its graph with the new colours. -/
theorem recolour_of (hκ : ∀ s, κ s = SiteKind.asterisk) (f : S → Colour q) (D : TangleDiagram S) :
    recolour hκ f (of k κ D) = openClass k (fun l => f (D.site l)) (D.graph.cls k) :=
  lift_of _ _ _ _ _ _ D

/-- Recolouring keeps the degree. -/
theorem recolour_mem_degreePart (hκ : ∀ s, κ s = SiteKind.asterisk) (f : S → Colour q) (d : ℕ)
    (x : TangleSpace k κ) (hx : x ∈ degreePart k κ d) :
    recolour hκ f x ∈ degreePart k (colourKinds q) d := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl, rfl⟩ := hy
    rw [recolour_of]
    exact openClass_mem_degreePart _ _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

/-- All colours are sites of unordered legs. -/
theorem colourKinds_eq (p : ℕ) (s : Colour p) : colourKinds p s = SiteKind.asterisk :=
  rfl

/-- Changing the colours of the class of a coloured graph. -/
theorem recolour_openClass_cls {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) (col : L → Colour p) (g : Colour p → Colour q) :
    recolour (colourKinds_eq p) g (openClass k col (G.cls k)) =
      openClass k (fun l => g (col l)) (G.cls k) := by
  rw [openClass_cls]
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h, recolour_of]
    exact congrArg (fun c => openClass k c (G.cls k)) (funext fun l => congrArg g
      ((colouredTangle G col h).site_eq_of_mem ((mem_colouredTangle_legs G col h _ l).mpr rfl)))
  · rw [openValue_of_not_linked col h, map_zero, openClass_cls, openValue_of_not_linked _ h]

/-- Two changes of colours are one. -/
theorem recolour_recolour (hκ : ∀ s, κ s = SiteKind.asterisk) (f : S → Colour p)
    (g : Colour p → Colour q) (x : TangleSpace k κ) :
    recolour (colourKinds_eq p) g (recolour hκ f x) = recolour hκ (fun s => g (f s)) x := by
  refine LinearMap.congr_fun (f := (recolour (colourKinds_eq p) g).comp (recolour hκ f))
    (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, recolour_of, recolour_of, recolour_openClass_cls]

/-- The empty diagram has open class one. -/
theorem openClass_empty (col : (TangleDiagram.empty S).L → Colour q) :
    openClass k col ((TangleDiagram.empty S).graph.cls k) = 1 := by
  rw [colouredOpenAlgebra.one_def, of_eq_openClass]
  exact congrArg (fun c => openClass k c ((TangleDiagram.empty S).graph.cls k))
    (funext fun l => Empty.elim l)

/-- Recolouring takes one to one. -/
theorem recolour_colour_one (f : Colour p → Colour q) :
    recolour (k := k) (colourKinds_eq p) f 1 = 1 := by
  rw [colouredOpenAlgebra.one_def, recolour_of]
  exact openClass_empty _

/-- Recolouring is multiplicative. -/
theorem recolour_colour_mul (f : Colour p → Colour q) (a b : TangleSpace k (colourKinds p)) :
    recolour (colourKinds_eq p) f (a * b) =
      recolour (colourKinds_eq p) f a * recolour (colourKinds_eq p) f b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [colouredOpenAlgebra.of_mul_of, recolour_of, recolour_of, recolour_of,
        ← openClass_union, Space.union_cls_cls]
      exact congrArg (fun c => openClass k c ((D.graph.sum E.graph).cls k)) <|
        funext fun l => match l with
        | Sum.inl l => congrArg f (stack_site_inl D E l)
        | Sum.inr l => congrArg f (stack_site_inr D E l)
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The change of colours respects products. -/
def recolourHom (f : Colour p → Colour q) :
    TangleSpace k (colourKinds p) →ₐ[k] TangleSpace k (colourKinds q) :=
  AlgHom.ofLinearMap (recolour (colourKinds_eq p) f) (recolour_colour_one f)
    (recolour_colour_mul f)

/-- The recolouring homomorphism keeps the degree. -/
theorem recolourHom_mem_degreePart (f : Colour p → Colour q) (d : ℕ)
    (x : TangleSpace k (colourKinds p)) (hx : x ∈ degreePart k (colourKinds p) d) :
    recolourHom f x ∈ degreePart k (colourKinds q) d :=
  recolour_mem_degreePart (colourKinds_eq p) f d x hx

/-- The single colour of open diagrams is a site of unordered legs. -/
theorem unitKinds_eq (s : Unit) :
    (fun _ : Unit => SiteKind.asterisk) s = SiteKind.asterisk :=
  rfl

section open_diagrams

variable [Invertible (2 : k)]

/-- Putting the empty open diagram at a colour gives one. -/
theorem recolour_open_one (c : Colour q) :
    recolour (k := k) unitKinds_eq (fun _ => c) (1 : OpenSpace k) = 1 := by
  rw [OpenSpace.one_def, recolour_of]
  exact openClass_empty _

/-- Putting open diagrams at a colour is multiplicative. -/
theorem recolour_open_mul (c : Colour q) (a b : OpenSpace k) :
    recolour unitKinds_eq (fun _ => c) (a * b) =
      recolour unitKinds_eq (fun _ => c) a * recolour unitKinds_eq (fun _ => c) b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [OpenSpace.of_mul_of, recolour_of, recolour_of, recolour_of, ← openClass_union,
        Space.union_cls_cls]
      exact congrArg (fun c => openClass k c ((D.graph.sum E.graph).cls k))
        (funext fun l => match l with
          | Sum.inl _ => rfl
          | Sum.inr _ => rfl)
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

variable (k) in
/-- An open diagram with all its legs at the colour `c`. -/
def atColour (c : Colour q) : OpenSpace k →ₐ[k] TangleSpace k (colourKinds q) :=
  AlgHom.ofLinearMap (recolour unitKinds_eq fun _ => c) (recolour_open_one c)
    (recolour_open_mul c)

/-- Putting an open diagram at a colour keeps the degree. -/
theorem atColour_mem_degreePart (c : Colour q) (d : ℕ) (x : OpenSpace k)
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    atColour k c x ∈ degreePart k (colourKinds q) d := by
  rw [atColour, AlgHom.ofLinearMap_apply]
  exact recolour_mem_degreePart (κ := fun _ : Unit => SiteKind.asterisk) unitKinds_eq
    (fun _ => c) d x hx

/-- The disjoint union with the unit puts an open diagram at a colour. -/
theorem union_one_eq_atColour (c : Colour q) (x : OpenSpace k) :
    union k (colourKinds q) c (Or.inl rfl) x 1 = atColour k c x := by
  refine LinearMap.congr_fun (f := (union k (colourKinds q) c (Or.inl rfl)).flip 1)
    (g := recolour unitKinds_eq fun _ => c) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.flip_apply, recolour_of, colouredOpenAlgebra.one_def, union_of_of,
    of_eq_openClass]
  have hsum : (unionAt c D (TangleDiagram.empty (Colour q))).graph =
      D.graph.sum (TangleDiagram.empty (Colour q)).graph := rfl
  have hcls : (unionAt c D (TangleDiagram.empty (Colour q))).graph.cls k =
      Space.union k (D.graph.cls k) ((TangleDiagram.empty (Colour q)).graph.cls k) := by
    rw [Space.union_cls_cls]
    exact congrArg (fun G : Diagram (D.V ⊕ Empty) (D.L ⊕ Empty) => G.cls k) hsum
  rw [hcls]
  refine Eq.trans (congrArg (fun s => openClass k s (Space.union k (D.graph.cls k)
      ((TangleDiagram.empty (Colour q)).graph.cls k)))
    (funext fun l => match l with
      | Sum.inl l => (unionAt c D _).site_eq_of_mem
          ((inl_mem_unionAt_legs c D _ l c).mpr rfl)
      | Sum.inr l => Empty.elim l :
      (unionAt c D (TangleDiagram.empty (Colour q))).site =
        Sum.elim (fun _ => c) fun l : (TangleDiagram.empty (Colour q)).L => Empty.elim l)) ?_
  refine (openClass_union _ _ _ _).trans ?_
  rw [openClass_empty, mul_one]

end open_diagrams

/-- The wheels element at a colour is its image under the change of colours. -/
theorem map_atColour_wheelsElement {k : Type*} [Field k] [CharZero k] (c : Colour q) :
    GradedCompletion.map (atColour k c) (atColour_mem_degreePart c) (wheelsElement k) =
      wheelsColour k c := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wheelsColour, union_one_eq_atColour, GradedCompletion.component_map]

/-- Changing the colours of the wheels element at a colour. -/
theorem map_recolourHom_wheelsColour {k : Type*} [Field k] [CharZero k] (f : Colour p → Colour q)
    (c : Colour p) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) (wheelsColour k c) =
      wheelsColour k (f c) := by
  rw [← map_atColour_wheelsElement, ← map_atColour_wheelsElement]
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, GradedCompletion.component_map,
    GradedCompletion.component_map]
  exact recolour_recolour unitKinds_eq (fun _ => c) f _

end GaussianParts

end Jacobi

end
