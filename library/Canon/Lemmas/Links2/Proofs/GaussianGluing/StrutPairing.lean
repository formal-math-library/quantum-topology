/-
Gluing of series through weighted struts and the pairing with dual struts.
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesWick
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedGaussian
import Canon.Lemmas.Jacobi.GaussianParts.Matchings

/-!
# Gluing of series and the pairing with dual struts

The gluing `JacobiSeries.wick w` joins the legs of some of the colours of a series of Jacobi
diagrams in pairs, with weights.  When these are all the colours that occur, it is the pairing
`Jacobi.strutPairing` with the exponential of the dual struts.

## Main results

* `Published2.Links.GaussianGluing.wick_coloured`: for single diagrams.
* `Published2.Links.GaussianGluing.component_wick_colouredSeries`: for series.
-/

noncomputable section

open Jacobi Jacobi.GaussianParts FiniteTypeFoundations

namespace Published2.Links.GaussianGluing

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

variable (k p) in
/-- Coloured open diagrams, whose components all have legs, among the Jacobi diagrams with coloured
legs. -/
def coloured : TangleSpace k (colourKinds p) →ₗ[k] DiagramSpace k (Colour p) :=
  TangleSpace.lift (fun D => DiagramSpace.of k D.graph D.site)
    (fun D E ⟨f, g, hG, hl⟩ => by
      rw [hG]
      exact DiagramSpace.of_map D.graph f g D.site E.site (TangleDiagram.site_of_iso g hl))
    (fun D v i j hij => DiagramSpace.of_swap_slots D.graph D.site v hij)
    (fun D v w hD hvw => DiagramSpace.of_ihx D.graph D.site hvw hD)
    (fun _ s _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> cases hs)
    (fun _ _ _ hs _ => by cases hs)

omit [CharZero k] in
/-- A coloured open diagram is the same diagram with coloured legs. -/
theorem coloured_of (D : TangleDiagram (Colour p)) :
    coloured k p (TangleSpace.of k (colourKinds p) D) = DiagramSpace.of k D.graph D.site :=
  TangleSpace.lift_of ..

/-- The matrix of the quadratic whose struts, halved and with their signs changed, have the weights
`w`. -/
def quadratic (w : Sym2 (Colour p) → k) : Matrix (Colour p) (Colour p) k :=
  Matrix.of fun x y => -w s(x, y)

variable {C : Type}

/-- **Gluing all legs is the pairing with the dual struts.** -/
theorem wick_coloured (w : Sym2 (Colour p) → k) (x : TangleSpace k (colourKinds p)) :
    DiagramSpace.wick 0 w
        (DiagramSpace.recolour k (Sum.inr : Colour p → C ⊕ Colour p) (coloured k p x)) =
      DiagramSpace.ofSpace k (Empty.elim : Empty → C) (strutPairing (quadratic w) x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [coloured_of, DiagramSpace.recolour_of, DiagramSpace.wick_apply,
      DiagramSpace.glueExp_of, DiagramSpace.glueExpAt_apply,
      show strutPairing (quadratic w) (TangleSpace.of k (colourKinds p) D) =
        glueThroughStruts (quadratic w) D.site (D.graph.cls k) from TangleSpace.lift_of ..,
      glueThroughStruts_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsymm : (-quadratic w).IsSymm := Matrix.ext fun a b => by
      simp [quadratic, Sym2.eq_swap]
    rw [map_smul, map_smul]
    refine congrArg₂ (· • ·) (congrArg (fun w => pairWeight w m.1) (funext fun z => ?_)) ?_
    · induction z using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, symEntry_mk hsymm]
        simp [quadratic]
    · by_cases hm : ∃ l, m.1 l = l
      · obtain ⟨l, hl⟩ := hm
        rw [closeUp_of_fixed m hl, LinearMap.zero_apply, map_zero]
        refine LinearMap.congr_fun (g := (0 : Space k {l : D.L // m.1 l = l} →ₗ[k] _))
          (f := (DiagramSpace.keepLeft k).toLinearMap.comp (DiagramSpace.ofSpace k _))
          (Space.hom_ext fun n H => ?_) _
        rw [LinearMap.comp_apply, DiagramSpace.ofSpace_of, AlgHom.toLinearMap_apply,
          DiagramSpace.keepLeft_of_inr H _ (l := ⟨l, hl⟩) (s := D.site l) rfl]
        rfl
      · have : IsEmpty {l : D.L // m.1 l = l} := ⟨fun l => hm ⟨l.1, l.2⟩⟩
        rw [closeUp_of_ne, DiagramSpace.ofSpace_relabelLegs]
        generalize Space.contract k 0 m.1 m.2 (D.graph.cls k) = y
        refine LinearMap.congr_fun
          (f := (DiagramSpace.keepLeft k).toLinearMap.comp (DiagramSpace.ofSpace k _))
          (Space.hom_ext fun n H => ?_) y
        rw [LinearMap.comp_apply, DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of,
          AlgHom.toLinearMap_apply,
          show (fun l : {l : D.L // m.1 l = l} => ((Sum.inr : _ → C ⊕ Colour p) ∘ D.site) l.1) =
            fun l => Sum.inl (isEmptyElim l : C) from funext fun l => isEmptyElim l]
        exact (DiagramSpace.keepLeft_of H _).trans
          (congrArg (DiagramSpace.of k H) (funext fun l => isEmptyElim l))

/-! ### Series -/

omit [CharZero k] in
/-- A coloured open diagram keeps its degree. -/
theorem coloured_mem_degreePart {d : ℕ} {x : TangleSpace k (colourKinds p)}
    (hx : x ∈ TangleSpace.degreePart k (colourKinds p) d) :
    coloured k p x ∈ DiagramSpace.degreePart k (Colour p) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [coloured_of]
    refine DiagramSpace.of_mem_degreePart D.graph D.site ?_
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices D.graph
    rw [TangleDiagram.degree] at hD
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

variable (C) in
/-- Series of coloured open diagrams among the series of diagrams with further colours `C`. -/
def colouredSeries : GradedCompletion (TangleSpace.degreePart k (colourKinds p)) →ₗ[k]
    JacobiSeries k (C ⊕ Colour p) :=
  (JacobiSeries.recolour k Sum.inr).toLinearMap ∘ₗ
    GradedCompletion.mapL (coloured k p) fun _ _ hx => coloured_mem_degreePart hx

omit [CharZero k] in
/-- The terms of a series of coloured open diagrams. -/
theorem component_colouredSeries (d : ℕ)
    (P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) :
    GradedCompletion.component _ d (colouredSeries C P) =
      DiagramSpace.recolour k Sum.inr (coloured k p (GradedCompletion.component _ d P)) := by
  rw [colouredSeries, LinearMap.comp_apply, AlgHom.toLinearMap_apply, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_mapL]

omit [CharZero k] in
/-- The part of degree `n` of trivalent graphs read with coloured legs. -/
theorem degreeProj_ofSpace (n : ℕ) (y : Space k Empty) :
    DiagramSpace.degreeProj n (DiagramSpace.ofSpace k (Empty.elim : Empty → C) y) =
      DiagramSpace.ofSpace k (Empty.elim : Empty → C) (Space.vertexProj k Empty (2 * n) y) := by
  refine LinearMap.congr_fun
    (f := (DiagramSpace.degreeProj n).comp (DiagramSpace.ofSpace k (Empty.elim : Empty → C)))
    (g := (DiagramSpace.ofSpace k (Empty.elim : Empty → C)).comp (Space.vertexProj k Empty (2 * n)))
    (Space.hom_ext fun m H => ?_) y
  simp only [LinearMap.comp_apply, DiagramSpace.ofSpace_of, DiagramSpace.degreeProj_of,
    Space.vertexProj_of, Fintype.card_fin, Fintype.card_empty, add_zero]
  split_ifs <;> simp

omit [CharZero k] in
/-- A series of diagrams without strut components has no strut between glued colours. -/
theorem colouredSeries_mem_substantial
    {P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}
    (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p) :
    colouredSeries C P ∈ JacobiSeries.substantial k (Set.range Sum.inr) := by
  refine JacobiSeries.mem_substantial.mpr fun d => ?_
  rw [component_colouredSeries]
  refine (Submodule.span_le (p := (DiagramSpace.substantialPart k (Set.range Sum.inr)).comap
    ((DiagramSpace.recolour k Sum.inr).toLinearMap ∘ₗ coloured k p))).mpr ?_ (hP d)
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    coloured_of, DiagramSpace.recolour_of]
  refine DiagramSpace.of_mem_substantialPart fun l l' hl _ => ?_
  obtain ⟨q, hq⟩ := hD l
  rw [hq] at hl
  exact Sum.inl_ne_inr hl

/-- **The gluing of a series is the pairing with the dual struts.**  Let `P` be a series of open
diagrams with `p` colours, over any field of characteristic zero, without strut components.  The
gluing of `P` along its `p` colours with the weights `w` has no legs, and its part of degree `n` is
the one of the pairing `Jacobi.strutPairing` of the terms of `P` up to degree `4 n` with the
quadratic of `-w`. -/
theorem component_wick_colouredSeries (w : Sym2 (Colour p) → k)
    {P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}
    (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p) (n : ℕ) :
    GradedCompletion.component _ n (JacobiSeries.wick w (colouredSeries C P)) =
      DiagramSpace.ofSpace k (Empty.elim : Empty → C) (Space.vertexProj k Empty (2 * n)
        (∑ d ∈ Finset.range (4 * n + 1),
          strutPairing (quadratic w) (GradedCompletion.component _ d P))) := by
  rw [JacobiSeries.component_wick _ (colouredSeries_mem_substantial hP)
    (show 4 * n < 4 * n + 1 by omega)]
  simp only [JacobiSeries.truncation, component_colouredSeries, map_sum, wick_coloured,
    degreeProj_ofSpace]

end Published2.Links.GaussianGluing
