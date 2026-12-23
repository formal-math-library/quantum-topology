/-
Webs that are the web of a crossing and straight strands.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedWebs
import Canon.Lemmas.FoamCategories.Comparison.SegmentMap
import Canon.Lemmas.FoamCategories.Comparison.StepSpread

/-!
# A crossing among straight strands

A web reads as a resolution of a crossing among strands when the segments of the resolution are
some of its segments, every other vertex only joins segments of one strand, and every segment is
joined by marks to its segment of the resolution or to the end of its strand.  Its module is then
that of the resolution with the variables of the strands adjoined, so two words with the modules
of two such webs give the data of a step among strands.

* `FoamCat.StrandReading`: a resolution among strands.
* `FoamCat.StrandReading.spreadStep`: **the step of two words read in this way**.
* `FoamCat.StrandReading.exists_unit_strandStep`: **opposite foams between them act by the
  differential**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory

variable {B : Type} {col : B → ℕ} {a b : ℕ}

/-- **A web read as a resolution of a crossing among strands `S`**, with the corners and one end
of every strand at given segments of its boundary. -/
structure StrandReading (G : MarkedWeb B col) (t : CrossingState a b) {S : Type} (cS : S → ℕ)
    (corner : Fin 4 → B) (rep : S → B) where
  /-- The segments of the resolution. -/
  core : Fin 4 ⊕ (crossingWeb a b t).Inner → B ⊕ G.Inner
  /-- They have their colours. -/
  colour_core : ∀ s, G.colour (core s) = (crossingWeb a b t).colour s
  /-- The corners are at their places. -/
  core_inl : ∀ c, core (Sum.inl c) = Sum.inl (corner c)
  /-- The strands have their colours. -/
  colour_rep : ∀ s, col (rep s) = cS s
  /-- The segment of the resolution or the strand of a segment. -/
  part : B ⊕ G.Inner → (Fin 4 ⊕ (crossingWeb a b t).Inner) ⊕ S
  /-- A segment of the resolution is its own. -/
  part_core : ∀ s, part (core s) = Sum.inl s
  /-- The end of a strand is of that strand. -/
  part_rep : ∀ s, part (Sum.inl (rep s)) = Sum.inr s
  /-- Parts have the colours of the segments. -/
  colour_part : ∀ s, Sum.elim (crossingWeb a b t).colour cS (part s) = G.colour s
  /-- A segment is joined to the segment of its part. -/
  joined : ∀ s, G.colour s ≠ 0 →
    Relation.EqvGen G.Straight s (Sum.elim core (fun i => Sum.inl (rep i)) (part s))
  /-- A vertex is one of the resolution or joins segments of the same parts. -/
  vertex : ∀ v, (∃ v₀, G.outs v = ((crossingWeb a b t).outs v₀).map core ∧
      G.ins v = ((crossingWeb a b t).ins v₀).map core) ∨
    ((G.live (G.outs v)).map part).Perm ((G.live (G.ins v)).map part)
  /-- Every vertex of the resolution is there. -/
  vertex_core : ∀ v₀, ∃ v, G.outs v = ((crossingWeb a b t).outs v₀).map core ∧
    G.ins v = ((crossingWeb a b t).ins v₀).map core

namespace StrandReading

variable {G : MarkedWeb B col} {t : CrossingState a b} {S : Type} {cS : S → ℕ}
  {corner : Fin 4 → B} {rep : S → B} (R : StrandReading G t cS corner rep)
  (k : Type) [Field k]

/-- The value of a variable of a part. -/
def partValue : ∀ p : (Fin 4 ⊕ (crossingWeb a b t).Inner) ⊕ S,
    Fin (Sum.elim (crossingWeb a b t).colour cS p) →
      MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k)
  | .inl s, i => C (X ⟨s, i⟩)
  | .inr s, i => X ⟨s, i⟩

/-- The variables of the web sorted by their parts. -/
def partVar (v : G.Var) : Σ p, Fin (Sum.elim (crossingWeb a b t).colour cS p) :=
  ⟨R.part v.1, Fin.cast (R.colour_part v.1).symm v.2⟩

/-- **The web over the strands and the resolution.** -/
def split : MvPolynomial G.Var k →ₐ[k]
    MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) :=
  (aeval fun x : Σ p, Fin (Sum.elim (crossingWeb a b t).colour cS p) =>
      partValue (t := t) (cS := cS) k x.1 x.2).comp
    (rename R.partVar)

/-- The resolution inside. -/
def coreHom : MvPolynomial (crossingWeb a b t).Var k →ₐ[k] MvPolynomial G.Var k :=
  MarkedWeb.renameHom k R.core R.colour_core

/-- The resolution and the strands back into the web. -/
def unsplit : MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) →+*
    MvPolynomial G.Var k :=
  eval₂Hom (R.coreHom k).toRingHom fun i =>
    G.boundaryInclusion k (X ⟨rep i.1, Fin.cast (R.colour_rep i.1).symm i.2⟩)

/-- The resolution is the constant part. -/
theorem split_coreHom (P : MvPolynomial (crossingWeb a b t).Var k) :
    R.split k (R.coreHom k P) = C P := by
  suffices (R.split k).comp (R.coreHom k) = IsScalarTower.toAlgHom k _ _ from
    AlgHom.congr_fun this P
  refine algHom_ext fun ⟨s, i⟩ => ?_
  have e : R.partVar ⟨R.core s, Fin.cast (R.colour_core s).symm i⟩ = ⟨Sum.inl s, i⟩ :=
    Sigma.ext (R.part_core s)
      ((Fin.heq_ext_iff (congrArg _ (R.part_core s))).2 rfl)
  simp [split, coreHom, MarkedWeb.renameHom, e, partValue]

variable (col) in
/-- The boundary of the crossing at the corners. -/
def cornerEnds (corner : Fin 4 → B) (hcorner : ∀ c, col (corner c) = cornerColour a b c) :
    MvPolynomial (crossingWeb a b t).BoundaryVar k →ₐ[k] MvPolynomial (Σ e, Fin (col e)) k :=
  rename fun v => ⟨corner v.1, Fin.cast (hcorner v.1).symm v.2⟩

include R in
/-- The corners have the colours of the crossing. -/
theorem colour_corner (c : Fin 4) : col (corner c) = cornerColour a b c := by
  have := R.colour_core (Sum.inl c)
  rw [R.core_inl] at this
  exact this

/-- The boundary of the resolution is at the corners. -/
theorem coreHom_boundaryInclusion (r : MvPolynomial (crossingWeb a b t).BoundaryVar k) :
    R.coreHom k ((crossingWeb a b t).boundaryInclusion k r) =
      G.boundaryInclusion k (cornerEnds (t := t) col k corner R.colour_corner r) := by
  rw [coreHom, MarkedWeb.renameHom, MarkedWeb.boundaryInclusion, MarkedWeb.boundaryInclusion,
    cornerEnds, rename_rename, rename_rename]
  exact congrArg (fun g => rename g r) (funext fun v => Sigma.ext (R.core_inl v.1)
    ((Fin.heq_ext_iff (congrArg G.colour (R.core_inl v.1))).2 rfl))

/-- The rows of the resolution are rows of the web. -/
theorem coreHom_mem {P : MvPolynomial (crossingWeb a b t).Var k}
    (hP : P ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k))) :
    R.coreHom k P ∈ Ideal.span (Set.range (G.rowRight k)) := by
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (G.rowRight k)))
  have hG := (G.map_rowRight_eq_zero_iff k π).1
    fun r => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩)
  have h := ((crossingWeb a b t).map_rowRight_eq_zero_iff k
    (π.comp (R.coreHom k).toRingHom)).2 fun v₀ => by
      obtain ⟨v, ho, hi⟩ := R.vertex_core v₀
      rw [← Polynomial.map_map, ← Polynomial.map_map, coreHom, MarkedWeb.map_unionPoly_renameHom,
        MarkedWeb.map_unionPoly_renameHom, ← ho, ← hi]
      exact hG v
  have hle : Ideal.span (Set.range ((crossingWeb a b t).rowRight k)) ≤
      RingHom.ker (π.comp (R.coreHom k).toRingHom) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun r => h r)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hle hP)

/-- The image of the generating polynomial of a segment only sees its part. -/
theorem map_segmentPoly_split {A : Type*} [CommRing A]
    (φ : MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) →+* A)
    (s : B ⊕ G.Inner) :
    (segmentPoly G.colour k s).map (φ.comp (R.split k).toRingHom) =
      (segmentPoly (Sum.elim (crossingWeb a b t).colour cS) k (R.part s)).map
        (φ.comp (aeval fun x : Σ p, Fin (Sum.elim (crossingWeb a b t).colour cS p) =>
          partValue (t := t) (cS := cS) k x.1 x.2).toRingHom) := by
  refine map_segmentPoly _ s ?_ ?_ fun i => ?_
  · rw [Polynomial.coeff_map, coeff_zero_segmentPoly, map_one]
  · exact Polynomial.natDegree_map_le.trans
      ((natDegree_segmentPoly_le _ _ _).trans (R.colour_part s).le)
  · rw [Polynomial.coeff_map, coeff_succ_segmentPoly,
      dif_pos (i.isLt.trans_eq (R.colour_part s).symm)]
    simp [split, partVar]
    rfl

/-- A map that kills the rows of the resolution as constants kills the rows of the web. -/
theorem map_split_rowRight {A : Type*} [CommRing A]
    (π : MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) →+* A)
    (hπ : ∀ r, π (C ((crossingWeb a b t).rowRight k r)) = 0) (r : Fin G.numRows) :
    π (R.split k (G.rowRight k r)) = 0 := by
  have hC := ((crossingWeb a b t).map_rowRight_eq_zero_iff k (π.comp C)).1 hπ
  refine (G.map_rowRight_eq_zero_iff k (π.comp (R.split k).toRingHom)).2 (fun v => ?_) r
  rcases R.vertex v with ⟨v₀, ho, hi⟩ | hp
  · rw [ho, hi, ← MarkedWeb.map_unionPoly_renameHom k R.core R.colour_core,
      ← MarkedWeb.map_unionPoly_renameHom k R.core R.colour_core, Polynomial.map_map,
      Polynomial.map_map]
    have e : (π.comp (R.split k).toRingHom).comp
        (MarkedWeb.renameHom k R.core R.colour_core).toRingHom = π.comp C :=
      RingHom.ext fun P => congrArg π (R.split_coreHom k P)
    rw [e]
    exact hC v₀
  · rw [← MarkedWeb.unionPoly_live (G.outs v), ← MarkedWeb.unionPoly_live (G.ins v)]
    simp only [MarkedWeb.unionPoly, Polynomial.map_list_prod, List.map_map]
    have e : ∀ L : List (B ⊕ G.Inner),
        L.map (Polynomial.map (π.comp (R.split k).toRingHom) ∘ segmentPoly G.colour k) =
          (L.map R.part).map fun p =>
            (segmentPoly (Sum.elim (crossingWeb a b t).colour cS) k p).map
              (π.comp (aeval fun x : Σ p, Fin (Sum.elim (crossingWeb a b t).colour cS p) =>
                  partValue (t := t) (cS := cS) k x.1 x.2).toRingHom) := fun L => by
      rw [List.map_map]
      exact List.map_congr_left fun s _ => R.map_segmentPoly_split k π s
    rw [e, e]
    exact (hp.map _).prod_eq

/-- **The coefficients of rows are rows.** -/
theorem coeff_split_mem {Q : MvPolynomial G.Var k}
    (hQ : Q ∈ Ideal.span (Set.range (G.rowRight k))) (μ : (Σ s, Fin (cS s)) →₀ ℕ) :
    (R.split k Q).coeff μ ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)) := by
  let J := (Ideal.span (Set.range ((crossingWeb a b t).rowRight k))).map
    (C : _ →+* MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k))
  refine mem_map_C_iff.1 (Ideal.span_le (I := J.comap (R.split k).toRingHom) |>.2 ?_ hQ) μ
  rintro _ ⟨r, rfl⟩
  show R.split k (G.rowRight k r) ∈ J
  refine Ideal.Quotient.eq_zero_iff_mem.1 (R.map_split_rowRight k
    (A := MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) ⧸ J)
    (Ideal.Quotient.mk J) ?_ r)
  exact fun r₀ => Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_map_of_mem C (Ideal.subset_span ⟨r₀, rfl⟩))

/-- Splitting and putting together is the identity modulo the rows. -/
theorem unsplit_split_sub_mem (Q : MvPolynomial G.Var k) :
    R.unsplit k (R.split k Q) - Q ∈ Ideal.span (Set.range (G.rowRight k)) := by
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (G.rowRight k)))
  refine Ideal.Quotient.eq.1 ?_
  suffices (π.comp (R.unsplit k)).comp (R.split k).toRingHom = π from RingHom.congr_fun this Q
  refine ringHom_ext (fun c => ?_) fun ⟨s, i⟩ => ?_
  · simp [unsplit, coreHom]
  · obtain ⟨-, hj⟩ := MarkedWeb.sub_mem_of_eqvGen (k := k)
      (R.joined s fun h0 => by have := i.isLt; omega)
    have key : ∀ (p : (Fin 4 ⊕ (crossingWeb a b t).Inner) ⊕ S)
        (j : Fin (Sum.elim (crossingWeb a b t).colour cS p)),
        ∃ j' : Fin (G.colour (Sum.elim R.core (fun i => Sum.inl (rep i)) p)), (j' : ℕ) = j ∧
          R.unsplit k (partValue k p j) = X ⟨_, j'⟩ := by
      rintro (p | p) j
      · exact ⟨Fin.cast (R.colour_core p).symm j, rfl,
          by simp [unsplit, partValue, coreHom, MarkedWeb.renameHom]⟩
      · exact ⟨Fin.cast (R.colour_rep p).symm j, rfl,
          by simp [unsplit, partValue, MarkedWeb.boundaryInclusion]; rfl⟩
    obtain ⟨j', hj', e⟩ := key (R.part s) (Fin.cast (R.colour_part s).symm i)
    simp only [RingHom.comp_apply, split, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, rename_X, aeval_X, partVar, e]
    exact (Ideal.Quotient.eq.2 (hj i j' (by simpa using hj'.symm))).symm

/-- What has all coefficients in the rows is in the rows. -/
theorem mem_of_coeff_split_mem {Q : MvPolynomial G.Var k}
    (hQ : ∀ μ, (R.split k Q).coeff μ ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k))) :
    Q ∈ Ideal.span (Set.range (G.rowRight k)) := by
  have h : R.unsplit k (R.split k Q) ∈ Ideal.span (Set.range (G.rowRight k)) := by
    rw [(R.split k Q).as_sum, map_sum]
    refine Ideal.sum_mem _ fun μ _ => ?_
    rw [unsplit, eval₂Hom_monomial]
    exact Ideal.mul_mem_right _ _ (R.coreHom_mem k (hQ μ))
  simpa using sub_mem h (R.unsplit_split_sub_mem k Q)

/-- The coefficients are graded, the strands weighted by their degrees. -/
theorem isWeightedHomogeneous_coeff_split {Q : MvPolynomial G.Var k} {j : ℤ}
    (hQ : IsWeightedHomogeneous MarkedWeb.varDegree Q j) (μ : (Σ s, Fin (cS s)) →₀ ℕ) :
    IsWeightedHomogeneous MarkedWeb.varDegree ((R.split k Q).coeff μ)
      (j - Finsupp.weight MarkedWeb.varDegree μ) := by
  classical
  let P : ℤ → MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k) → Prop :=
    fun j F => ∀ μ, IsWeightedHomogeneous MarkedWeb.varDegree (F.coeff μ)
      (j - Finsupp.weight MarkedWeb.varDegree μ)
  have hzero : ∀ j, P j 0 := fun j μ => by simpa using isWeightedHomogeneous_zero k _ _
  have hmul : ∀ i j F F', P i F → P j F' → P (i + j) (F * F') := fun i j F F' hF hF' μ => by
    rw [coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
    convert (hF x.1).mul (hF' x.2) using 1
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
    abel
  have hC : ∀ (F : MvPolynomial (crossingWeb a b t).Var k) j,
      IsWeightedHomogeneous MarkedWeb.varDegree F j → P j (C F) := fun F j hF μ => by
    rw [coeff_C]
    split_ifs with h0
    · subst h0
      simpa using hF
    · exact isWeightedHomogeneous_zero k _ _
  have hX : ∀ v : G.Var, P (MarkedWeb.varDegree v) (R.split k (X v)) := fun v => by
    have key : ∀ (p : (Fin 4 ⊕ (crossingWeb a b t).Inner) ⊕ S)
        (i : Fin (Sum.elim (crossingWeb a b t).colour cS p)),
        P (2 * ((i : ℕ) + 1)) (partValue k p i) := by
      rintro (p | p) i μ
      · exact hC _ _ (isWeightedHomogeneous_X k MarkedWeb.varDegree
          (⟨p, i⟩ : (crossingWeb a b t).Var)) μ
      · show IsWeightedHomogeneous MarkedWeb.varDegree (coeff μ (X _)) _
        rw [coeff_X]
        split_ifs with h0
        · subst h0
          simpa [Finsupp.weight_single, MarkedWeb.varDegree] using
            isWeightedHomogeneous_one k MarkedWeb.varDegree
        · exact isWeightedHomogeneous_zero k _ _
    have := key (R.part v.1) (Fin.cast (R.colour_part v.1).symm v.2)
    simpa [split, partVar, MarkedWeb.varDegree] using this
  suffices P j (R.split k Q) from this μ
  have hmon : ∀ (d : G.Var →₀ ℕ) (c : k),
      P (Finsupp.weight MarkedWeb.varDegree d) (R.split k (monomial d c)) := fun d c => by
    induction d using Finsupp.induction generalizing c with
    | zero =>
      rw [← C_apply, ← algebraMap_eq, AlgHom.commutes, map_zero]
      exact hC _ _ (isWeightedHomogeneous_C _ c)
    | single_add v e d _ _ ih =>
      rw [map_add, monomial_single_add, map_mul, map_pow]
      refine hmul _ _ _ _ ?_ (ih c)
      clear ih
      clear * - hmul hC hX
      induction e with
      | zero =>
        rw [Finsupp.single_zero, map_zero, pow_zero, ← map_one (C (σ := Σ s, Fin (cS s)))]
        exact hC _ _ (isWeightedHomogeneous_one k _)
      | succ e ih =>
        rw [Finsupp.single_add, map_add, pow_succ]
        refine hmul _ _ _ _ ih ?_
        rw [Finsupp.weight_single, one_smul]
        exact hX v
  rw [Q.as_sum, map_sum]
  intro μ
  rw [coeff_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have := hmon d (Q.coeff d) μ
  rwa [hQ (mem_support_iff.1 hd)] at this

section Step

variable {N n : ℕ} [CharZero k] {w w' : List WebStep} {l l' : List ℕ}
  {h : wordAct (webAct n) w (some l) = some l'} {h' : wordAct (webAct n) w' (some l) = some l'}
  {G G' : MarkedWeb (Fin l.length ⊕ Fin l'.length) (endColour l l')} {t' : CrossingState a b}
  {corner : Fin 4 → Fin l.length ⊕ Fin l'.length} {rep : S → Fin l.length ⊕ Fin l'.length}

/-- **Two words read as neighbouring resolutions among the same strands** give a step among
strands. -/
def spreadStep (R : StrandReading G t cS corner rep) (R' : StrandReading G' t' cS corner rep)
    (e : MarkedWeb.SegmentEquiv (wordWeb h) G) (e' : MarkedWeb.SegmentEquiv (wordWeb h') G') :
    SpreadStep (N := N) t t' h h' (MarkedWeb.varDegree : (Σ s, Fin (cS s)) → ℤ) k where
  ends := cornerEnds (endColour l l') k corner R.colour_corner
  source := (e.invMap.polyMap k).comp (R.coreHom k)
  target := (e'.invMap.polyMap k).comp (R'.coreHom k)
  split := (R'.split k).comp (e'.toMap.polyMap k)
  source_ends r := by
    rw [AlgHom.comp_apply, R.coreHom_boundaryInclusion, e.invMap.polyMap_boundaryInclusion]
  split_ends r := by
    rw [AlgHom.comp_apply, e'.toMap.polyMap_boundaryInclusion]
    exact (congrArg (R'.split k) (R'.coreHom_boundaryInclusion k _).symm).trans
      (R'.split_coreHom k _)
  source_rows P hP := e.invMap.polyMap_mem (R.coreHom_mem k hP)
  mem_rows_iff Q := by
    refine ⟨fun hQ μ => R'.coeff_split_mem k (e'.toMap.polyMap_mem hQ) μ, fun hQ => ?_⟩
    simpa using sub_mem (e'.invMap.polyMap_mem (R'.mem_of_coeff_split_mem k hQ))
      (e'.polyMap_sub_mem Q)
  split_target Q μ := by
    have h₁ := R'.coeff_split_mem k (e'.symm.polyMap_sub_mem (R'.coreHom k Q)) μ
    rw [map_sub, R'.split_coreHom] at h₁
    exact h₁
  span_source P := by
    have key : ∀ F : MvPolynomial (Σ s, Fin (cS s)) (MvPolynomial (crossingWeb a b t).Var k),
        bimoduleClass h N (e.invMap.polyMap k (R.unsplit k F)) ∈
          Submodule.span (MvPolynomial (Σ e, Fin (endColour l l' e)) k)
            (Set.range fun P' => bimoduleClass h N (e.invMap.polyMap k (R.coreHom k P'))) := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C P' =>
        rw [unsplit, eval₂Hom_C]
        exact Submodule.subset_span ⟨P', rfl⟩
      | add p q hp hq =>
        rw [map_add, map_add, bimoduleClass_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, mul_comm, map_mul, unsplit, eval₂Hom_X', e.invMap.polyMap_boundaryInclusion,
          bimoduleClass_boundaryInclusion_mul]
        exact Submodule.smul_mem _ _ hp
    rw [show bimoduleClass h N P =
        bimoduleClass h N (e.invMap.polyMap k (R.unsplit k (R.split k (e.toMap.polyMap k P)))) from
      ((Submodule.Quotient.eq _).2 ?_).symm]
    · exact key _
    · have h₁ := e.invMap.polyMap_mem (R.unsplit_split_sub_mem k (e.toMap.polyMap k P))
      rw [map_sub] at h₁
      have h₂ : e.invMap.polyMap k (R.unsplit k (R.split k (e.toMap.polyMap k P))) - P ∈
          Ideal.span (Set.range ((wordWeb h).rowRight k)) := by
        simpa using add_mem h₁ (e.polyMap_sub_mem P)
      exact h₂
  source_degree _ _ hP :=
    e.invMap.isWeightedHomogeneous_polyMap (MarkedWeb.isWeightedHomogeneous_renameHom R.colour_core hP)
  split_degree _ _ hQ μ :=
    R'.isWeightedHomogeneous_coeff_split k (e'.toMap.isWeightedHomogeneous_polyMap hQ) μ
  weight_pos i := by
    simp only [MarkedWeb.varDegree]
    omega

variable {K : Type} [Field K] [Algebra k K] {x : Fin n → K} {hx : AlgebraicIndependent k x}
  {hl : l.sum ≤ n} {f g : FoamCell k}

/-- **Opposite foams between two words read as neighbouring resolutions among strands**, of
degrees summing to `2` and with non-zero maps: the first acts on the resolutions by a multiple by
a unit of the map of rings of the differential of the crossing and does not see the strands. -/
theorem exists_unit_strandStep {positive : Bool} (hs : CrossingStep positive t t')
    (hN : a + t.1 ≤ N) (hN' : a + t'.1 ≤ N)
    (R : StrandReading G t cS corner rep) (R' : StrandReading G' t' cS corner rep)
    (e : MarkedWeb.SegmentEquiv (wordWeb h) G) (e' : MarkedWeb.SegmentEquiv (wordWeb h') G')
    (hf : f ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w')
    (hg : g ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w' w) {d d' : ℤ}
    (hdeg : f ∈ PreCell.homogeneousPart k FoamGen.degree d)
    (hdeg' : g ∈ PreCell.homogeneousPart k FoamGen.degree d') (hsum : d + d' = 2)
    (hne : foamQuotMap h h' hx hl N f hf ≠ 0) (hne' : foamQuotMap h' h hx hl N g hg ≠ 0) :
    ∃ c : kˣ, ∀ P : MvPolynomial (crossingWeb a b t).Var k,
      foamQuotMap h h' hx hl N f hf
          (bimoduleClass h N (e.invMap.polyMap k (R.coreHom k P))) =
        bimoduleClass h' N (e'.invMap.polyMap k (R'.coreHom k ((c : k) •
          ColouredKR.crossingDifferential k N a b positive t t' (Finsupp.single ∅ P) ∅))) := by
  have h₁ := one_le_degree_spreadStep hs hdeg hne (R.spreadStep k R' e e')
  have hs' : CrossingStep (!positive) t' t := by
    cases positive <;> simpa [CrossingStep] using hs
  have h₂ := one_le_degree_spreadStep hs' hdeg' hne' (R'.spreadStep k R e' e)
  exact exists_unit_spreadStep hs hN hN' hdeg (by omega) hne (R.spreadStep k R' e e')

end Step

end StrandReading

end FoamCat

end
