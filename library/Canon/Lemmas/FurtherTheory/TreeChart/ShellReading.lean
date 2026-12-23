/-
The lasagna algebra of foam homology on cobordisms in shells.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.Twist.Shells.Motion

/-!
# Cobordisms in shells act by their movies

The complement of the half ball in the unit ball is `ℝ³ × [0, 1]` near every link, so the formula
for the maps of lasagna diagrams, with one ball, says that a cobordism put in this shell acts by the
map of every movie that presents it.

## Main results

* `FurtherTheory.TreeChart.isSplitProduct_empty_left`: the class of the empty foam is a left unit
  of the product of classes side by side.
* `FurtherTheory.TreeChart.isTreeChart_of_caps`: the shell as a chart of a diagram.
* `FurtherTheory.TreeChart.HasTreeFormula A e`: the formula, under the identifications `e`.
* `FurtherTheory.TreeChart.HasTreeFormula.eval_shell`: cobordisms in shells act by their movies.
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open KhovanovStudies.LasagnaAlgebra
open FurtherProofs.SplitProduct (specialChain_induction mk_smul tmul_mk_single)
open scoped ContDiff Topology Manifold DirectSum TensorProduct

noncomputable section

namespace FurtherTheory.TreeChart

section Chains

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {D : DrawnDiagram}

/-- The chain at zero of a multiple of the class of a foam. -/
theorem tmul_mk_single_smul {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) (a : k) (p : SymPoly N ℤ) :
    a ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single r (p • StateSpace.foamClass N ℤ F)) :
      D.ReducedChain N ℤ i) = (MvPolynomial.constantCoeff p.1 • a) • foamChain N k r F := by
  have e : (Pi.single r (p • StateSpace.foamClass N ℤ F) : D.Chain N ℤ i) =
      p • Pi.single r (StateSpace.foamClass N ℤ F) :=
    map_smul (LinearMap.single (SymPoly N ℤ) (fun s : {r : D.State // D.stateDegree r = i} =>
      StateSpace N ℤ (D.resolution s.1)) r) p _
  rw [e, mk_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', tmul_mk_single]

/-- A submodule that contains the chains of foams contains all chains at zero. -/
theorem mem_of_foamChain_mem {i : ℤ} {P : Submodule k (D.SpecialChain N ℤ k i)}
    (h : ∀ r F, foamChain N k r F ∈ P) (x : D.SpecialChain N ℤ k i) : x ∈ P := by
  classical
  induction x using specialChain_induction with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a x =>
    rw [← Finset.univ_sum_single x, ← Submodule.mkQ_apply, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    generalize x r = z
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    induction z using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, Pi.single_zero, map_zero, TensorProduct.tmul_zero]
      exact zero_mem _
    | add z z' e e' =>
      rw [Submodule.Quotient.mk_add, Pi.single_add, map_add, TensorProduct.tmul_add]
      exact add_mem e e'
    | single F p =>
      have e : (Submodule.Quotient.mk (Finsupp.single F p) : StateSpace N ℤ (D.resolution r.1)) =
          p • StateSpace.foamClass N ℤ F := by
        rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      rw [e, Submodule.mkQ_apply, tmul_mk_single_smul]
      exact Submodule.smul_mem _ _ (h r F)

/-- A chain at zero is a combination of chains of foams. -/
theorem exists_eq_sum_foamChain {i : ℤ} (x : D.SpecialChain N ℤ k i) :
    ∃ (m : ℕ) (a : Fin m → k) (r : Fin m → {r : D.State // D.stateDegree r = i})
      (F : ∀ u, FoamBetween PlaneWeb.empty (D.resolution (r u).1)),
      x = ∑ u, a u • foamChain N k (r u) (F u) := by
  obtain ⟨m, a, g, hg⟩ := Submodule.mem_span_set'.1 (mem_of_foamChain_mem
    (P := Submodule.span k (range fun u : Σ r : {r : D.State // D.stateDegree r = i},
      FoamBetween PlaneWeb.empty (D.resolution r.1) => foamChain N k u.1 u.2))
    (fun r F => Submodule.subset_span ⟨⟨r, F⟩, rfl⟩) x)
  choose u hu using fun v => (g v).2
  exact ⟨m, a, fun v => (u v).1, fun v => (u v).2, by simp only [hu, hg]⟩

/-- **The class of the empty foam is a left unit**: the product of it and a class is this class. -/
theorem isSplitProduct_empty_left {p : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p) :
    IsSplitProduct N k (emptyUnit N k) x x := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨n, b, r, G, hc⟩ := exists_eq_sum_foamChain c.1
  obtain ⟨c₁, hc₁, ey₁⟩ := exists_cycle_at (zero_add p.1).symm (zero_add p.2).symm c hc
  refine ⟨0, 0, p.1, p.2, emptyCycle N k, c, c₁, 1, n, fun _ => 1, b, fun _ => emptyState,
    r, fun _ v => ⟨(r v).1, (r v).2.trans (zero_add p.1).symm⟩, fun _ => emptyStateFoam, G,
    fun _ v => G v, fun _ v => ⟨fun x q hq => ?_, isFoamUnion_left
      (emptyFoamInto_spec (N := 0) (Crossingless.emptyDiagram_resolution emptyState.1)).1 (G v)⟩,
    ?_, hc, ?_, rfl, rfl, hc₁.symm⟩
  · rcases x with e | e
    · exact e.elim0
    · obtain rfl : q = e := Fin.ext (hq.trans (zero_add _))
      rfl
  · rw [Fin.sum_univ_one, one_smul]
    rfl
  · simp only [Fin.sum_univ_one, one_mul]
    exact ey₁

/-- The class of the empty foam is that of a foam without triangles. -/
theorem isEmptyClass_emptyUnit : IsEmptyClass N k (emptyUnit N k) :=
  ⟨0, 0, emptyState, emptyStateFoam, emptyCycle N k,
    (emptyFoamInto_spec (N := 0) (Crossingless.emptyDiagram_resolution emptyState.1)).1, rfl, rfl⟩

end Chains

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}

/-- Equal elements of a lasagna algebra, of degrees that need not be the same in form, are read
alike. -/
theorem reading_eq_of_of_eq {T : SphereLink} {D : DrawnDiagram} {δ : ℤ × ℤ → ℤ × ℤ}
    (e : ∀ p, A.space T p ≃ₗ[k] KhR.part N k D (δ p)) {p q : ℤ × ℤ} {x : A.space T p}
    {y : A.space T q} (h : DirectSum.of (fun p => A.space T p) p x =
      DirectSum.of (fun p => A.space T p) q y) : (e p x).1 = (e q y).1 := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [DirectSum.of_injective p h]
  · have hx := congrArg (fun w => w p) h
    have hy := congrArg (fun w => w q) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hpq,
      DirectSum.of_eq_of_ne _ _ _ hpq.symm] at hx hy
    rw [hx, ← hy, map_zero, map_zero]
    rfl

/-- The shell outside the half ball is a chart of a diagram whose balls lie in the half ball and
touch its sphere in caps around the links, from left to right. -/
theorem isTreeChart_of_caps {n : ℕ} {L : Fin n → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} (hD : ∀ i, (D.ball i).image ⊆ closedBall 0 (1 / 2))
    {X : Fin n → DrawnLink} {U : Fin n → Set Space}
    (hU : ∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ (U i).Nonempty ∧ (X i).link.carrier ⊆ U i ∧
      ∀ x ∈ U i, (D.ball i).sphereMap (stereoInv x) = radialPoint (x, 0))
    (hU' : ∀ i j, i < j → ∀ x ∈ U i, ∀ y ∈ U j, x 0 < y 0) :
    IsTreeChart D X (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞) radialPoint := by
  refine ⟨contDiff_radialPoint, fun q hq q' hq' h => injOn_radialPoint
    (show (-1 : ℝ) < q.2 by linarith [hq.1]) (show (-1 : ℝ) < q'.2 by linarith [hq'.1]) h,
    fun q hq _ => ?_, fun x => ?_, fun q hq hq' => ?_, fun q hq _ i hi => ?_, U, fun i =>
      ⟨(hU i).1, (hU i).2.1, (hU i).2.2.1, (hU i).2.2.2.1, fun x hx => ((hU i).2.2.2.2 x hx).symm⟩,
    hU'⟩
  · have hi := injective_fderiv_radialPoint (q := q) (by linarith)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ radialPoint q : Space × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) (by simp)).1 hi⟩
  · simp [radialPoint]
  · rw [mem_ball_zero_iff, norm_radialPoint (by linarith)]
    linarith
  · have h1 := mem_closedBall_zero_iff.1 (hD i hi)
    rw [norm_radialPoint (by linarith)] at h1
    linarith

/-- The shell outside the half ball is a chart of the complement of this ball. -/
theorem isTreeChart_radialPoint {K K' : SphereLink} (D : Lasagna.Diagram (fun _ : Fin 1 => K) K')
    (hD : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball 0).toFun p = (1 / 2 : ℝ) • p) (X : DrawnLink) :
    IsTreeChart D (fun _ => X) (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞)
      radialPoint := by
  refine isTreeChart_of_caps (U := fun _ => univ) (fun i => ?_) (fun i => ⟨isOpen_univ, convex_univ,
    univ_nonempty, subset_univ _, fun x _ => ?_⟩) fun i j h => absurd (Subsingleton.elim i j) h.ne
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 hp
    rw [Subsingleton.elim i 0, hD p hp, mem_closedBall_zero_iff, norm_smul]
    norm_num
    linarith
  · rw [Subsingleton.elim i 0]
    exact (hD _ (sphere_subset_closedBall (stereoInv x).2)).trans (by simp [radialPoint])

/-- The row of one drawn link. -/
def oneRow (X : DrawnLink) : Fin 2 → DrawnLink := Fin.cons DrawnExamples.empty fun _ => X

/-- It is a row. -/
theorem isRow_oneRow (X : DrawnLink) : IsRow (fun _ : Fin 1 => X) (oneRow X) := by
  refine ⟨rfl, fun i => ?_⟩
  obtain rfl := Subsingleton.elim i 0
  have : IsEmpty (Fin (oneRow X (Fin.castSucc 0)).diagram.numEdges) := Fin.isEmpty
  obtain ⟨c, hc⟩ := (finite_range fun e => (X.diagram.tail e).1).bddBelow
  refine ⟨?_, ⟨⟨c - 1, fun e => e.elim0, fun e => ?_⟩, zero_add _, Equiv.emptySum _ _,
    fun x => ?_, fun x q hq => ?_⟩, fun x hx => ?_, fun _ _ => rfl⟩
  · have : DrawnExamples.noKnot.carrier = ∅ := iUnion_of_empty _
    exact ((congrArg (· ∪ X.link.carrier) this).trans (empty_union _)).symm
  · linarith [hc ⟨e, rfl⟩]
  · rcases x with e | e
    · exact e.elim0
    · exact ⟨rfl, rfl⟩
  · rcases x with e | e
    · exact e.elim0
    · obtain rfl : q = e := Fin.ext (hq.trans (zero_add _))
      exact ⟨rfl, rfl⟩
  · obtain ⟨e, -⟩ := mem_iUnion.1 hx
    exact e.elim0

/-- The **tree formula** for the identifications `e`: cut open along a tree, a lasagna diagram acts
by the map of every movie of its surface after the product of classes, foams side by side. -/
def HasTreeFormula (A : Theory.{0} k N)
    (e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)) : Prop :=
  ∀ (n : ℕ) (L : Fin n → SphereLink) (T : SphereLink) (D : Lasagna.Diagram L T)
    (X : Fin n → DrawnLink) (Y : Fin (n + 1) → DrawnLink) (Z : DrawnLink)
    (hX : ∀ i, IsVerticalLink (L i) (X i).link) (hZ : IsVerticalLink T Z.link)
    (Φ : Space × ℝ → EuclideanSpace ℝ (Fin 4)) (S : LinkCobordism (Y (Fin.last n)).link Z.link)
    (f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram),
    IsTreeChart D X (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞) Φ →
    IsRow X Y → IsCobordismIn D Φ S → IsMovieMap N k (Y (Fin.last n)) Z S f →
    ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (y : ∀ j, KhR N k (Y j).diagram),
      IsRowProduct N k (fun i => (e (X i) (L i) (hX i) (d i) (v i)).1) y →
        (e Z T hZ _ (A.evaluate D d v)).1 = f (y (Fin.last n))

/-- **Cobordisms in shells act by their movies**: this is the tree formula for one ball. -/
theorem HasTreeFormula.eval_shell
    {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
    (h : HasTreeFormula A e) {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
    (hK' : IsVerticalLink K' Y.link) {S : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} {E : Lasagna.Diagram (fun _ : Unit => K) K'}
    (hE : IsOrientedShellOver E S) (hf : IsMovieMap N k X Y S f) (p : ℤ × ℤ) (x : A.space K p) :
    (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1 := by
  let r : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  have hr := A.of_evaluate_reindex E r (Subsingleton.strictMono _) (fun _ => p) fun _ => x
  rw [← reading_eq_of_of_eq (e Y K' hK') hr]
  exact h 1 (fun _ => K) K' (E.reindex r) (fun _ => X) (oneRow X) Y (fun _ => hK) hK' radialPoint
    S f (isTreeChart_radialPoint _ hE.1.1 X) (isRow_oneRow X) ⟨hE.1.2, hE.2⟩ hf (fun _ => p)
    (fun _ => x) (Fin.cons (emptyUnit N k) fun _ => (e X K hK p x).1)
    ⟨isEmptyClass_emptyUnit, fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact isSplitProduct_empty_left (e X K hK p x).2⟩

/-- The lasagna algebra of foam homology has the tree formula. -/
theorem exists_hasTreeFormula (hA : IsKhRAlgebra A) :
    ∃ e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
        ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p),
      HasTreeFormula A e := by
  obtain ⟨e, h⟩ := hA
  have hs : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      IsSeenAs K (Diffeomorph.refl _ _ ∞) X := fun X K hK =>
    ⟨Manifold.Orientation.preserves_diffeomorph_refl _, K, K.isMappedTo_refl, hK⟩
  exact ⟨fun X K hK => e K _ X (hs X K hK), fun n L T D X Y Z hX hZ Φ S f hΦ hY hS hf =>
    h n L T D _ _ X Z (fun i => hs _ _ (hX i)) (hs _ _ hZ) Φ Y S f hΦ hY hS hf⟩

end FurtherTheory.TreeChart

end
