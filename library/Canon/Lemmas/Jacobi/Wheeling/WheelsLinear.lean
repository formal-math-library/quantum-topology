import Canon.Lemmas.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.Wheeling.DoublingPairing
import Canon.Lemmas.Jacobi.Wheeling.KernelIdentity
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Jacobi.Wheeling.StrandFree
import Canon.Lemmas.Jacobi.Wheeling.WheelSites

/-!
# The wheels element is group-like, and its logarithm is pseudo-linear

Dropping the strand from the identity of the two kernels of the Wheeling theorem gives the
identity `Δ Ω = Ω ⊗ Ω` for the wheels element: the doubling `Ω(x + y)` of the series `Ω(x)` and
the product `Ω(x) Ω(y)` agree, in every degree, up to link relators at the two colours. It
follows that the operator `∂_C` of a non-empty open diagram `C` kills every term of `Ω`: all
legs of `C` would have to be glued to the factor `Ω(y)` of `Ω(x) Ω(y)`, which leaves a component
without legs. In a space of diagrams that keeps the components without legs this reads
`∂_C Ω = ⟨C, Ω⟩ Ω`, the pseudo-linearity of `log Ω`.

## Main definitions

* `Jacobi.TangleSpace.strandFreeSeries`: the projection onto the diagrams without legs on a
  strand, on the degree completion of the stacking algebra.

## Main statements

* `Jacobi.TangleSpace.component_wheelsAt_mul_wheelsAt_sub_mem`: the terms of
  `Ω(x) Ω(y) - Ω(x + y)` are combinations of link relators at `x` and `y`.
* `Jacobi.TangleSpace.diffOp_component_wheelsAt_mem_linkRelators`: the operator of a non-empty
  open diagram at `x` carries the terms of `Ω(x)` to link relators at `x`.
* `Jacobi.diffOp_of_component_wheelsElement_eq_zero`: the operator of a non-empty open diagram
  kills the terms of the wheels element.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- A gluing that uses all the legs of both diagrams is not admissible when the open diagram
has a leg: a circle closes, or a component without legs arises. -/
theorem not_glueAdmissible_of_surjective (C : TangleDiagram Unit) [Nonempty C.L]
    (D : TangleDiagram S) (φ : C.L ↪ D.L) (hφ : Function.Surjective φ) :
    ¬ C.GlueAdmissible D φ := by
  rintro ⟨_, hp, hl⟩
  have hmoved : ∀ x : C.L ⊕ D.L, Diagram.matching φ x ≠ x := by
    rintro (l | y) hx
    · exact Sum.inr_ne_inl hx
    · obtain ⟨l, rfl⟩ := hφ y
      rw [Diagram.matching_inr_apply] at hx
      exact Sum.inl_ne_inr hx
  obtain ⟨l⟩ := ‹Nonempty C.L›
  have hpl := hp (Sum.inl l)
  generalize (C.graph.sum D.graph).chase (Diagram.matching φ) _ (Sum.inr (Sum.inl l)) = y at hpl
  rcases y with ⟨v, i⟩ | x
  · obtain ⟨l', -⟩ := hl v
    exact hmoved l'.1 l'.2
  · exact hmoved x (Sum.inr_injective hpl)

/-- Gluing an open diagram with a leg into a diagram all of whose legs lie at the colour `y`
never gives a diagram without legs at `y`. -/
theorem legFree_diffOp_eq_zero_of_forall_mem_legs (k : Type*) [CommRing k] (κ : S → SiteKind)
    (y : S) (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk)
    (C : TangleDiagram Unit) [Nonempty C.L] (D : TangleDiagram S) (hD : ∀ l : D.L, l ∈ D.legs y) :
    TangleSpace.legFree κ y hy (C.diffOp k κ y D) = 0 := by
  rw [TangleDiagram.map_diffOp]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases h : (∀ l, φ l ∈ D.legs y) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h, TangleSpace.legFree_of, if_neg]
    intro h0
    have hnum := numLegs_glueInto C D φ y h.1 h.2
    have hDn : D.numLegs y = Fintype.card D.L := by
      have hall : (D.legs y).toFinset = Finset.univ :=
        Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (hD l)
      rw [numLegs, ← List.toFinset_card_of_nodup (D.legs_nodup y), hall, Finset.card_univ]
    have hcard : Fintype.card D.L ≤ Fintype.card C.L := by omega
    exact not_glueAdmissible_of_surjective C D φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨φ.injective, le_antisymm (Fintype.card_le_of_injective φ φ.injective) hcard⟩).2 h.2
  · rw [dif_neg h]

end TangleDiagram

namespace TangleSpace

open TangleDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (z : S) (hz : κ z = SiteKind.interval ∨ κ z = SiteKind.circle)

omit [CharZero k] [DecidableEq S] in
/-- The projection onto the diagrams without legs on the strand `z`, on the degree completion
of the stacking algebra: the projection applied to every term of a series. -/
def strandFreeSeries :
    GradedCompletion (degreePart k κ) →ₐ[k] GradedCompletion (degreePart k κ) :=
  GradedCompletion.map (strandFreeAlgHom κ z hz)
    fun _ _ ha => strandFree_mem_degreePart κ z hz ha

omit [CharZero k] [DecidableEq S] in
/-- The terms of the projection of a series are the projections of its terms. -/
theorem component_strandFreeSeries (d : ℕ) (f : GradedCompletion (degreePart k κ)) :
    component (degreePart k κ) d (strandFreeSeries k κ z hz f)
      = strandFree κ z hz (component (degreePart k κ) d f) :=
  component_map _ _ d f

omit [DecidableEq S] in
/-- The projection onto the diagrams without legs on the strand, on the completion, commutes
with the exponential. -/
theorem strandFreeSeries_exp (f : GradedCompletion (degreePart k κ)) :
    strandFreeSeries k κ z hz (exp f) = exp (strandFreeSeries k κ z hz f) :=
  map_exp _ _ f

/-- The projection fixes the series `Ω(x)`, which has no legs on the strand. -/
theorem strandFreeSeries_wheelsAt (x : S) (hx : κ x = SiteKind.asterisk) :
    strandFreeSeries k κ z hz (wheelsAt k κ x hx) = wheelsAt k κ x hx := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_strandFreeSeries, component_wheelsAt, strandFree_colourHom]

omit [CharZero k] in
/-- The projection kills the strut from the strand `z` to a colour. -/
theorem strandFreeSeries_strutSeries (x : S) (hzx : z ≠ x) :
    strandFreeSeries k κ z hz (strutSeries k κ z x hzx) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_strandFreeSeries, strutSeries, component_ofHomogeneous, map_zero]
  split_ifs
  · exact strandFree_of_struts κ z hz hzx one_ne_zero
  · exact map_zero _

/-- The projection carries the kernel `Ω(x) · exp X` of the Wheeling theorem, where `X` is the
strut from the strand `z` to `x`, to the series `Ω(x)`. -/
theorem strandFreeSeries_kernel (x : S) (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk) :
    strandFreeSeries k κ z hz (kernel k κ z x hzx hx) = wheelsAt k κ x hx := by
  rw [kernel, map_mul, strandFreeSeries_wheelsAt, strandFreeSeries_exp,
    strandFreeSeries_strutSeries, exp_zero, mul_one]

omit [CharZero k] in
/-- The projection onto the diagrams without legs on the strand commutes with the doubling of a
colour, on the degree completion. -/
theorem strandFreeSeries_doublingSeries (x y : S) (hx : κ x = SiteKind.asterisk)
    (hy : κ y = SiteKind.asterisk) (f : GradedCompletion (degreePart k κ)) :
    strandFreeSeries k κ z hz (doublingSeries k κ x y hx hy f)
      = doublingSeries k κ x y hx hy (strandFreeSeries k κ z hz f) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_strandFreeSeries, component_doublingSeries, component_doublingSeries,
    component_strandFreeSeries, strandFree_doubling]

variable {k κ}

/-- **The wheels element is group-like up to link relators.** Let `x = col 0` and `y = col 1`
be two plain colours, and suppose that there are a strand and a map of wheels for these colours.
Then, in every degree, the product `Ω(x) Ω(y)` differs from the doubling `Ω(x + y)` of the
series `Ω(x)` by a combination of link relators at `x` and at `y`: this is the identity of the
two kernels of the Wheeling theorem with the strand dropped. -/
theorem component_wheelsAt_mul_wheelsAt_sub_mem {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) (d : ℕ) :
    component (degreePart k κ) d
        (wheelsAt k κ (col 0) (hcol 0) * wheelsAt k κ (col 1) (hcol 1)) -
      component (degreePart k κ) d
        (doublingSeries k κ (col 0) (col 1) (hcol 0) (hcol 1) (wheelsAt k κ (col 0) (hcol 0))) ∈
      linkRelators κ (col 0) ⊔ linkRelators κ (col 1) := by
  obtain ⟨R₁, h₁, R₂, h₂, hsum⟩ :=
    Submodule.mem_sup.mp (component_kernel_mul_kernel_sub_mem hcol hinj hz hwh d)
  have h := congrArg (strandFree κ z (Or.inl hz)) hsum
  rw [map_add, map_sub, ← component_strandFreeSeries, ← component_strandFreeSeries, map_mul,
    strandFreeSeries_kernel, strandFreeSeries_kernel, strandFreeSeries_doublingSeries,
    strandFreeSeries_kernel] at h
  rw [← h]
  exact Submodule.add_mem_sup (strandFree_mem_linkRelators κ z (Or.inl hz) h₁)
    (strandFree_mem_linkRelators κ z (Or.inl hz) h₂)

/-- The operator of a non-empty open diagram at a plain colour `y`, applied to an open diagram
placed at `y`, has no term without legs at `y`: such a term would have no legs at all. -/
theorem legFree_diffOp_colourHom_eq_zero (y : S) (hy : κ y = SiteKind.asterisk)
    (C : TangleDiagram Unit) [Nonempty C.L] (g : OpenSpace k) :
    legFree κ y (Or.inl hy) (diffOp k y (Or.inl hy) (of k _ C) (colourHom k κ y hy g)) = 0 := by
  induction g using induction_on with
  | h0 => simp
  | hof G =>
    rw [colourHom_apply, stack_one_def, union_of_of, diffOp_of_of]
    refine legFree_diffOp_eq_zero_of_forall_mem_legs k κ y _ C _ fun l => ?_
    rcases l with g | e
    · exact (inl_mem_unionAt_legs y G (empty S) g y).mpr rfl
    · exact e.elim
  | hadd a b ha hb => simp only [map_add, ha, hb, add_zero]
  | hsmul r a ha => simp only [map_smul, ha, smul_zero]

/-- **Pseudo-linearity of the logarithm of the wheels element, at a colour.** Let `x = col 0`
and `y = col 1` be two plain colours with a strand and a map of wheels. The operator of a
non-empty open diagram `C` at `x` carries every term of the series `Ω(x)` to a combination of
link relators at `x`: by Taylor's formula `∂_C Ω(x)` is the part without legs at `y` of `∂_C` at
`y` of `Ω(x + y)`, and `Ω(x + y)` is `Ω(x) Ω(y)` up to link relators, on which `∂_C` at `y`
leaves a leg at `y` or a component without legs. -/
theorem diffOp_component_wheelsAt_mem_linkRelators {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) (C : TangleDiagram Unit) [Nonempty C.L] (d : ℕ) :
    diffOp k (col 0) (Or.inl (hcol 0)) (of k _ C)
        (component (degreePart k κ) d (wheelsAt k κ (col 0) (hcol 0))) ∈
      linkRelators κ (col 0) := by
  have hxy : col 0 ≠ col 1 := fun h => absurd (hinj h) (by decide)
  have hW : ∀ i, legFree κ (col 1) (Or.inl (hcol 1))
      (component (degreePart k κ) i (wheelsAt k κ (col 0) (hcol 0)))
        = component (degreePart k κ) i (wheelsAt k κ (col 0) (hcol 0)) := fun i => by
    rw [component_wheelsAt]
    exact legFree_colourHom κ (col 1) (Or.inl (hcol 1)) (hcol 0) hxy.symm _
  have h1 := legFree_diffOp_doubling κ (hcol 0) (hcol 1) (of k _ C)
    (component (degreePart k κ) d (wheelsAt k κ (col 0) (hcol 0)))
  rw [hW d, ← component_doublingSeries] at h1
  obtain ⟨R₁, h₁, R₂, h₂, hsum⟩ :=
    Submodule.mem_sup.mp (component_wheelsAt_mul_wheelsAt_sub_mem hcol hinj hz hwh d)
  have e : component (degreePart k κ) d
      (doublingSeries k κ (col 0) (col 1) (hcol 0) (hcol 1) (wheelsAt k κ (col 0) (hcol 0)))
        = component (degreePart k κ) d
            (wheelsAt k κ (col 0) (hcol 0) * wheelsAt k κ (col 1) (hcol 1)) - R₁ - R₂ := by
    rw [sub_sub, hsum, sub_sub_cancel]
  have hprod : legFree κ (col 1) (Or.inl (hcol 1)) (diffOp k (col 1) (Or.inl (hcol 1)) (of k _ C)
      (component (degreePart k κ) d
        (wheelsAt k κ (col 0) (hcol 0) * wheelsAt k κ (col 1) (hcol 1)))) = 0 := by
    rw [component_mul, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [diffOp_mul_of_legFree_eq_left κ (col 1) (Or.inl (hcol 1)) _ (hW p.1), legFree_mul, hW,
      component_wheelsAt k κ (col 1), legFree_diffOp_colourHom_eq_zero, mul_zero]
  rw [← h1, e, map_sub, map_sub, map_sub, map_sub, hprod, zero_sub,
    legFree_diffOp_eq_zero_of_mem_linkRelators κ (col 1) (hcol 1) _ h₂, sub_zero]
  exact Submodule.neg_mem _ (legFree_mem_linkRelators κ (Or.inl (hcol 1))
    (diffOp_mem_linkRelators κ hxy.symm (Or.inl (hcol 1)) _ h₁))


/-- In the algebra of open diagrams the link relators vanish: the diagrams in which a leg is
merged into the other legs, which are all the other legs of the diagram, add up to zero. -/
theorem linkRelators_unit_eq_bot :
    linkRelators (k := k) (fun _ : Unit => SiteKind.asterisk) () = ⊥ := by
  classical
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
  rintro _ ⟨D, t, ℓ, -, -, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  unfold linkRelator
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (sum_fuse_eq_zero (k := k) (κ := fun _ : Unit => SiteKind.asterisk) D ℓ Set.univ
      fun _ _ _ _ => Set.mem_univ _)
  rw [if_pos (D.mem_legs_unit v.1), if_pos (Set.mem_univ _)]

/-- The open diagrams placed at a plain colour `x` are the open diagrams read on the larger set
of sites, along the map of the one site of the open diagrams to `x`. -/
theorem colourHom_eq_embedSites (x : S) (hx : κ x = SiteKind.asterisk) {r : S → Option Unit}
    (h : Function.IsPartialInv (fun _ : Unit => x) r) (c : OpenSpace k) :
    colourHom k κ x hx c
      = embedSites k (fun _ : Unit => SiteKind.asterisk) κ h (fun _ => hx) c := by
  have h1 := embedSites_union k (fun _ : Unit => SiteKind.asterisk) κ h (fun _ => hx) ()
    (Or.inl rfl) (Or.inl hx) c (of k _ (empty Unit))
  have h2 : union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) c (of k _ (empty Unit))
      = c := mul_one c
  rw [h2, embedSites_of, of_iso (iso_embedSites_empty κ h), ← stack_one_def] at h1
  exact h1.symm

end TangleSpace

open TangleSpace TangleDiagram GradedCompletion in
/-- **Pseudo-linearity of the logarithm of the wheels element.** If there are a strand, two
plain colours and a map of wheels for them in some space of diagrams on strands and plain
colours, then the operator `∂_C` of a non-empty open diagram `C` kills every term of the wheels
element `Ω`. In the algebra of open diagrams that keeps the components without legs this is the
identity `∂_C Ω = ⟨C, Ω⟩ Ω`: all the terms of the right-hand side have a component without
legs. -/
theorem diffOp_component_wheelsElement_eq_zero_of_isWheelMap {k : Type*} [Field k] [CharZero k]
    {S : Type} [DecidableEq S] {κ : S → SiteKind}
    [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) (C : TangleDiagram Unit) [Nonempty C.L] (d : ℕ) :
    diffOp k () (Or.inl rfl) (of k _ C) (component _ d (wheelsElement k)) = 0 := by
  have h : Function.IsPartialInv (fun _ : Unit => col 0)
      (fun s => if s = col 0 then some () else none) := fun t s => by
    change (if s = col 0 then some () else none) = some t ↔ col 0 = s
    by_cases hs : s = col 0
    · rw [if_pos hs]
      exact ⟨fun _ => hs.symm, fun _ => rfl⟩
    · rw [if_neg hs]
      exact ⟨fun h' => absurd h' (Option.some_ne_none t).symm, fun h' => absurd h'.symm hs⟩
  have hA := diffOp_component_wheelsAt_mem_linkRelators hcol hinj hz hwh C d
  rw [component_wheelsAt, colourHom_eq_embedSites (col 0) (hcol 0) h,
    ← embedSites_diffOp k _ κ h (fun _ => hcol 0) () (Or.inl rfl) (Or.inl (hcol 0))] at hA
  have hB := restrictSites_mem_linkRelators (e := fun _ : Unit => col 0) h.injective
    (fun _ => hcol 0) () (Or.inl rfl) hA
  rw [restrictSites_embedSites, linkRelators_unit_eq_bot, Submodule.mem_bot] at hB
  exact hB

open TangleSpace GradedCompletion in
/-- **Pseudo-linearity of the logarithm of the wheels element.** Over a field of characteristic
zero the operator `∂_C` of a non-empty open diagram `C` kills every term of the wheels element
`Ω`: all the terms of `∂_C Ω = ⟨C, Ω⟩ Ω` have a component without legs. -/
theorem diffOp_of_component_wheelsElement_eq_zero (k : Type*) [Field k] [CharZero k]
    (C : TangleDiagram Unit) [Nonempty C.L] (d : ℕ) :
    diffOp k () (Or.inl rfl) (of k _ C) (component _ d (wheelsElement k)) = 0 := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  exact diffOp_component_wheelsElement_eq_zero_of_isWheelMap wheelKinds_variable
    injective_wheelVariable wheelKinds_zero
    (isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
      wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours) C d

end Jacobi

end
