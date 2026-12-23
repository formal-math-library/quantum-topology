/-
The series of open diagrams that the proofs attach to a knot and the wheeled Kontsevich integral.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.KnotOpenSeries
import Canon.Lemmas.Links2.WheeledKontsevich.WheelsOperator
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.GlueLinked
import Canon.Published2.WheeledKontsevich

/-!
# The wheeled series of a knot

`Aarhus.knotSeries K` is the series of open diagrams that the wheeling map takes to the series
`σ Z(K)` of the knot `K`.  The official notion is the wheeled Kontsevich integral of `K` with
framing zero.  They live in two spaces: the proofs admit only diagrams with a leg on every
component, and their operators drop the gluings that leave a component without legs, while
officially these components are kept.  The series of the proofs is the part of the wheeled integral
in which every component has a leg.

## Main results

* `Published2.Links.KnotSeries.leggedPart_diffOp`: the operators of strutless diagrams on the two
  spaces agree up to components without legs.
* `Published2.Links.KnotSeries.leggedPart_wheeledIntegral`: the series of the proofs is the part of
  the wheeled integral with a leg on every component.
-/

open scoped Manifold
open Jacobi Jacobi.Diagram

noncomputable section

namespace Published2.Links.KnotSeries

variable (k : Type*) [CommRing k]

/-- The class of a graph with a component without legs has no part with legs on every component. -/
theorem leggedPart_cls_eq_zero {V L : Type*} [Fintype V] [Fintype L] {G : Diagram V L}
    (h : ¬ G.LegLinked) : leggedPart k (FullOpenSpace.cls k G) = 0 := by
  rw [FullOpenSpace.cls, leggedPart, FullOpenSpace.lift_of,
    dif_neg fun h' => h ((legLinked_rename_iff G _ _).mp h')]

/-- Taking the part with a leg on every component keeps the degree. -/
theorem leggedPart_mem_degreePart {d : ℕ} {x : FullOpenSpace k}
    (hx : x ∈ FullOpenSpace.degreePart k d) :
    leggedPart k x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, D, hab, rfl⟩ := hx
    rw [leggedPart, FullOpenSpace.lift_of]
    split_ifs with h
    · refine Submodule.subset_span ⟨D.toTangleDiagram h, ?_, rfl⟩
      change (Fintype.card (Fin a) + Fintype.card (Fin b)) / 2 = d
      simp only [Fintype.card_fin]
      omega
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable [Invertible (2 : k)]

/-- **The operators.**  For a combination `c` of strutless diagrams the operator of the proofs is
the official one with the diagrams that have a component without legs left out. -/
theorem leggedPart_diffOp {c : OpenSpace k} (hc : c ∈ OpenSpace.strutlessSpan k)
    (y : FullOpenSpace k) :
    leggedPart k (FullOpenSpace.diffOp k (FullOpenSpace.ofOpen k c) y) =
      Jacobi.diffOp k () (Or.inl rfl) c (leggedPart k y) := by
  classical
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨C, hC, rfl⟩ := hc
    refine LinearMap.congr_fun (f := leggedPart k ∘ₗ
      FullOpenSpace.diffOp k (FullOpenSpace.ofOpen k (TangleSpace.of k _ C)))
      (g := Jacobi.diffOp k () (Or.inl rfl) (TangleSpace.of k _ C) ∘ₗ leggedPart k)
      (FullOpenSpace.hom_ext fun n m D => ?_) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases h : D.LegLinked
    · have hT : FullOpenSpace.of k n m D =
          FullOpenSpace.ofOpen k (TangleSpace.of k _ (D.toTangleDiagram h)) := by
        rw [FullOpenSpace.ofOpen_of]
        exact (FullOpenSpace.cls_fin n m D).symm
      rw [hT, leggedPart_ofOpen, FullOpenSpace.ofOpen_of, FullOpenSpace.ofOpen_of,
        FullOpenSpace.diffOp_cls_cls, map_sum, Jacobi.diffOp_of_of]
      unfold TangleDiagram.diffOp
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hφ : C.GlueAdmissible (D.toTangleDiagram h) φ
      · rw [dif_pos ⟨fun l => (D.toTangleDiagram h).mem_legs_unit (φ l), hφ⟩,
          ← leggedPart_ofOpen k (TangleSpace.of k _ (C.glueInto _ φ hφ)), FullOpenSpace.ofOpen_of]
        rfl
      · rw [dif_neg fun h => hφ h.2]
        exact leggedPart_cls_eq_zero k fun hl => hφ
          ⟨(C.graph.sum (D.toTangleDiagram h).graph).glueValid_of_involutive
            (Diagram.matching_matching φ), Diagram.glueProper_sum_matching hC _ φ, hl⟩
    · have h0 : leggedPart k (FullOpenSpace.of k n m D) = 0 := by
        rw [leggedPart, FullOpenSpace.lift_of, dif_neg h]
      rw [h0, map_zero, ← FullOpenSpace.cls_fin, FullOpenSpace.ofOpen_of,
        FullOpenSpace.diffOp_cls_cls, map_sum]
      exact Finset.sum_eq_zero fun φ _ => leggedPart_cls_eq_zero k fun hl =>
        h (exists_linked_of_glue_sum C.graph D φ _ hl)
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | smul r c _ h => simp only [map_smul, LinearMap.smul_apply, h]

/-- **The wheeled series of a knot.**  For every knot `K` the series `Aarhus.knotSeries K` of the
proofs is the part of the official wheeled Kontsevich integral of `K`, with framing zero, in which
every component has a leg. -/
theorem leggedPart_wheeledIntegral (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (d : ℕ) :
    leggedPart ℂ (GradedCompletion.component (FullOpenSpace.degreePart ℂ) d
        (WheeledKontsevich.wheeledIntegral ⟨K, fun _ => 0⟩)) =
      GradedCompletion.component _ d (Aarhus.knotSeries K) := by
  refine (wheelingMap_bijective (k := ℂ) (κ := fun _ : Unit => SiteKind.asterisk) ()
    (Or.inl rfl)).1 ?_
  have hK : Aarhus.knotOpenIntegral K = GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
    (FullOpenSpace.ofOpenAlgHom_mem_degreePart ℂ) (Aarhus.symmetricKnotSeries K) := rfl
  have hΩ : ∀ m, FullOpenSpace.ofOpen ℂ (GradedCompletion.component _ m (wheelsElement ℂ)) =
      GradedCompletion.component (FullOpenSpace.degreePart ℂ) m (FullOpenSpace.wheels ℂ) := by
    intro m
    rw [← FullOpenSpace.map_ofOpenAlgHom_wheelsElement, GradedCompletion.component_map]
    rfl
  have h := congrArg (fun x => leggedPart ℂ
      (GradedCompletion.component (FullOpenSpace.degreePart ℂ) d x))
    (WheeledKontsevich.completedDiffOp_wheels_inverse ℂ (Aarhus.knotOpenIntegral K))
  rw [FullOpenSpace.component_completedDiffOp_of_wheelsPart _
    (FullOpenSpace.component_wheels_mem ℂ), map_sum] at h
  rw [Aarhus.wheelingMap_component_knotSeries, wheelingMap_eq_diffOpUpTo ℂ () (Or.inl rfl)
    (FullOpenSpace.degreePart_le_legsLE _ d (leggedPart_mem_degreePart ℂ
      (GradedCompletion.component_mem d _))), diffOpUpTo_apply, LinearMap.sum_apply,
    ← leggedPart_ofOpen ℂ (GradedCompletion.component _ d (Aarhus.symmetricKnotSeries K))]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h.trans ?_)
  · rw [← leggedPart_diffOp ℂ (component_wheelsElement_mem_strutlessSpan ℂ m), hΩ]
    rfl
  · rw [hK, GradedCompletion.component_map]
    rfl

end Published2.Links.KnotSeries
