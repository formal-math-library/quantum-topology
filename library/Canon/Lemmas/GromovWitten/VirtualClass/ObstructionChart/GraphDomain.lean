/-
The chart of a numbered graph of fixed maps, with the action of the torus.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ActionContinuous
import Canon.Lemmas.GromovWitten.VirtualClass.LocalModel
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.OrbitSpan
import Canon.Lemmas.GromovWitten.VirtualClass.SmallSpace
import Canon.Lemmas.FurtherNotions.VirtualClass.ChartScalar

/-!
# The invariant chart of a graph

The zeros of the residues in the chart of a graph belong to stable maps if the branch points lie in
the unit disc.  The torus moves these vectors out of the unit disc.  The maps of all vectors that it
reaches are an open invariant part of the space of stable maps: the quotient of an open invariant
set of zeros of the residues by the symmetries of the graph.

## Main definitions

* `GromovWitten.FixedMaps.GraphZeros`: the zeros of the residues.
* `GromovWitten.FixedMaps.graphDomain`: those that belong to stable maps.
* `GromovWitten.FixedMaps.graphDomainMap`: their stable maps.

## Main results

* `GromovWitten.FixedMaps.isOpenMap_graphDomainMap`: these maps are an open part of the space.
* `GromovWitten.FixedMaps.graphDomainMap_eq_iff`: this part is the quotient by the symmetries.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten

/-- A scalar acts continuously on a curve bundle. -/
theorem CurveBundle.continuous_scalar {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) (t : ℂ) :
    Continuous fun x : V.Total => t • x := by
  refine (((V.toSmall hw hg).symm.continuous.comp (Orbibundle.continuous_scale _)).comp
    (f := fun x => (t, V.toSmall hw hg x)) (by fun_prop)).congr fun x => ?_
  exact (Homeomorph.symm_apply_eq _).2 (V.scale_toSmall hw hg t x)

namespace FixedMaps

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (hd : 0 < d)

/-- The zeros of the residues at the vertices of a graph. -/
def GraphZeros : Type 1 :=
  {y : ∀ v, (graphModel Γ hd v).bundle.Total // ∀ v, y v ∈ (graphModel Γ hd v).zeros}

instance : TopologicalSpace (GraphZeros Γ hd) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The scalar by which the torus acts at a vertex: the inverse over `∞`. -/
def vertexScalar (k : ℂˣ) (v : Fin a ⊕ Fin b) : ℂˣ :=
  if v.isRight then k⁻¹ else k

/-- The torus acts on the vectors at the vertices over `0`, and by the inverse on those at the
vertices over `∞`. -/
instance : MulAction (Unit → ℂˣ) (GraphZeros Γ hd) where
  smul t y := ⟨fun v => (vertexScalar (t ()) v : ℂ) • y.1 v, fun v =>
    VertexChart.smul_mem_zeros (y.2 v) _⟩
  one_smul y := Subtype.ext (funext fun v => by
    change (vertexScalar 1 v : ℂ) • y.1 v = y.1 v
    rw [vertexScalar, inv_one, ite_self, Units.val_one, one_smul])
  mul_smul s t y := Subtype.ext (funext fun v => by
    change (vertexScalar (s () * t ()) v : ℂ) • y.1 v =
      (vertexScalar (s ()) v : ℂ) • (vertexScalar (t ()) v : ℂ) • y.1 v
    rw [← mul_smul, ← Units.val_mul, vertexScalar, vertexScalar, vertexScalar, mul_inv]
    split_ifs <;> rfl)

variable {Γ hd}

theorem graphZeros_smul (t : Unit → ℂˣ) (y : GraphZeros Γ hd) (v : Fin a ⊕ Fin b) :
    (t • y).1 v = (vertexScalar (t ()) v : ℂ) • y.1 v :=
  rfl

theorem continuous_graphZeros_val : Continuous fun y : GraphZeros Γ hd => y.1 :=
  continuous_subtype_val

instance : ContinuousConstSMul (Unit → ℂˣ) (GraphZeros Γ hd) :=
  ⟨fun _ => (continuous_pi fun v => ((graphModel Γ hd v).bundle.continuous_scalar
    (graphModel Γ hd v).weight_pos (two_lt_numPoints Γ ![] v) _).comp
      ((continuous_apply v).comp continuous_graphZeros_val)).subtype_mk _⟩

variable (Γ hd) in
/-- The zeros of the residues with branch points in the unit disc. -/
def discPart : Set (GraphZeros Γ hd) :=
  {y | ∀ v, ∀ z ∈ (graphModel Γ hd v).branch (y.1 v), ‖z‖ < 1}

theorem isOpen_discPart : IsOpen (discPart Γ hd) :=
  isOpen_iff_eventually.2 fun y hy => Filter.eventually_all.2 fun v =>
    (graphModel Γ hd v).eventually_norm_branch_lt
      (((continuous_apply v).comp continuous_graphZeros_val).tendsto y) (y.2 v) (fun y => y.2 v)
        one_pos (hy v)

variable (Γ hd) in
/-- The points with branch points in the unit disc are the chart of the graph. -/
def discPartHomeomorph : discPart Γ hd ≃ₜ GraphChart Γ hd where
  toFun y := ⟨y.1.1, fun v => ⟨y.1.2 v, y.2 v⟩⟩
  invFun x := ⟨⟨x.1, fun v => (x.2 v).1⟩, fun v => (x.2 v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_graphZeros_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- **The symmetries of a graph respect the torus.** -/
theorem symmetry_smul {x x' : GraphChart Γ hd} {k : ℂˣ}
    (h : ∀ v, x'.1 v = (vertexScalar k v : ℂ) • x.1 v) (s : symmetryGroup Γ) (v : Fin a ⊕ Fin b) :
    (s • x').1 v = (vertexScalar k v : ℂ) • (s • x).1 v := by
  obtain ⟨v, rfl⟩ := s.1.right.vertex.surjective v
  have hX (v) : (graphModel Γ hd v).IsHomogeneous :=
    isHomogeneous_vertexModel d.factorial_pos (degree_dvd_factorial Γ) _
  have hv : vertexScalar k (s.1.right.vertex v) = vertexScalar k v := by
    rw [vertexScalar, Renumbering.isRight_vertex, vertexScalar]
  obtain ⟨P, t, hP⟩ := (isComplete_graphModel hd).exists_isMap (x.1 v) (x.2 v).1
  have h1 := hX _ hP (vertexScalar k v)
  rw [← h] at h1
  have h2 := isCarried_smul s x' v h1
  have h3 := hX _ (isCarried_smul s x v hP) (vertexScalar k v)
  rw [hv]
  refine (isComplete_graphModel hd).eq_of_isMap h2 ((congrArg _ (funext fun i => ?_)).mp h3)
  have h4 : placeDegree Γ (s.1.right.vertex v) i = placeDegree Γ v ((s.2.1.place v).symm i) :=
    (congrArg (fun i : Fin _ => placeDegree Γ _ i) ((s.2.1.place v).apply_symm_apply i)).symm.trans
      (s.2.1.placeDegree_place v _)
  exact (mul_left_comm _ _ _).trans (congrArg (fun k => _ * (_ ^ (d ! / k) * _)) h4)

variable (Γ hd) in
/-- **The zeros of the residues that belong to stable maps**: the torus moves them to zeros with
branch points in the unit disc. -/
abbrev graphDomain : SubMulAction (Unit → ℂˣ) (GraphZeros Γ hd) :=
  orbitSpan _ (discPart Γ hd)

theorem isOpen_graphDomain : IsOpen (graphDomain Γ hd : Set (GraphZeros Γ hd)) :=
  isOpen_orbitSpan isOpen_discPart

/-- The points with branch points in the unit disc lie in the domain. -/
def toGraphDomain (y : discPart Γ hd) : graphDomain Γ hd :=
  ⟨y, subset_orbitSpan y.2⟩

/-- A symmetry as a continuous map of the domain. -/
private theorem exists_graphDomain_symmetry (s : symmetryGroup Γ) :
    ∃ H : C(graphDomain Γ hd, GraphZeros Γ hd), (∀ y : discPart Γ hd, H (toGraphDomain y) =
      ((discPartHomeomorph Γ hd).symm (s • discPartHomeomorph Γ hd y)).1) ∧
        ∀ (t : Unit → ℂˣ) y, H (t • y) = t • H y := by
  refine exists_orbitSpan_extension isOpen_discPart (.id _) (f := fun y =>
    ((discPartHomeomorph Γ hd).symm (s • discPartHomeomorph Γ hd y)).1)
    (continuous_subtype_val.comp ((Homeomorph.continuous _).comp
      ((Homeomorph.continuous _).const_smul s))) fun t y y' h => Subtype.ext (funext fun v => ?_)
  exact symmetry_smul (x := discPartHomeomorph Γ hd y) (x' := discPartHomeomorph Γ hd y')
    (k := t ()) (fun v => (congrArg (fun y => y.1 v) h).symm) s v

instance : SMul (symmetryGroup Γ) (graphDomain Γ hd) where
  smul s y := ⟨(exists_graphDomain_symmetry s).choose y, by
    obtain ⟨t, ht⟩ := y.2
    obtain ⟨h1, h2⟩ := (exists_graphDomain_symmetry (hd := hd) s).choose_spec
    refine ⟨t, ?_⟩
    rw [← h2]
    exact (h1 ⟨_, ht⟩).symm ▸ Subtype.property _⟩

/-- On the points with branch points in the unit disc it is the action on the chart. -/
theorem smul_toGraphDomain (s : symmetryGroup Γ) (y : discPart Γ hd) :
    s • toGraphDomain y =
      toGraphDomain ((discPartHomeomorph Γ hd).symm (s • discPartHomeomorph Γ hd y)) :=
  Subtype.ext ((exists_graphDomain_symmetry s).choose_spec.1 y)

instance : SMulCommClass (symmetryGroup Γ) (Unit → ℂˣ) (graphDomain Γ hd) where
  smul_comm s t y := Subtype.ext ((exists_graphDomain_symmetry s).choose_spec.2 t y)

instance : ContinuousConstSMul (symmetryGroup Γ) (graphDomain Γ hd) :=
  ⟨fun s => (exists_graphDomain_symmetry s).choose.continuous.subtype_mk _⟩

/-- **The symmetries of a graph act** on the domain of its chart. -/
instance : MulAction (symmetryGroup Γ) (graphDomain Γ hd) where
  one_smul := congrFun (eq_of_orbitSpan (χ := .id _) (F := fun y : graphDomain Γ hd =>
    (1 : symmetryGroup Γ) • y) (G := id) (smul_comm _) (fun _ _ => rfl) fun y => by
      refine (smul_toGraphDomain 1 y).trans ?_
      rw [one_smul, Homeomorph.symm_apply_apply]
      rfl)
  mul_smul s s' := congrFun (eq_of_orbitSpan (χ := .id _) (F := fun y : graphDomain Γ hd =>
    (s * s') • y) (G := fun y => s • s' • y) (smul_comm _)
      (fun t y => (congrArg (s • ·) (smul_comm s' t y)).trans (smul_comm s t _)) fun y => by
        refine (smul_toGraphDomain _ y).trans (Eq.trans ?_
          (congrArg (s • ·) (smul_toGraphDomain s' y)).symm)
        rw [smul_toGraphDomain, Homeomorph.apply_symm_apply, mul_smul])

/-- Two conditions of which one implies the other divide a multiset into parts. -/
private theorem eq_of_add_eq_add {α : Type*} {L R L' R' : Multiset α} {p q : α → Prop}
    (h : L + R = L' + R') (hc : L.card = L'.card) (hL : ∀ x ∈ L, p x) (hR : ∀ x ∈ R, ¬ p x)
    (hL' : ∀ x ∈ L', q x) (hR' : ∀ x ∈ R', ¬ q x) (hpq : (∀ x, p x → q x) ∨ ∀ x, q x → p x) :
    L = L' := by
  classical
  have h1 : (L + R).filter p = L := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 hL, Multiset.filter_eq_nil.2 hR, add_zero]
  have h2 : (L + R).filter q = L' := by
    rw [h, Multiset.filter_add, Multiset.filter_eq_self.2 hL', Multiset.filter_eq_nil.2 hR',
      add_zero]
  rcases hpq with hpq | hpq
  · refine Multiset.eq_of_le_of_card_le ?_ hc.ge
    rw [← h1, ← h2]
    exact Multiset.monotone_filter_right _ hpq
  · refine (Multiset.eq_of_le_of_card_le ?_ hc.le).symm
    rw [← h1, ← h2]
    exact Multiset.monotone_filter_right _ hpq

/-- The inverses of the points of the unit disc, after a dilation. -/
private theorem dilation_smul_sphereInv_notMem (u : ℂˣ) {z : ℂ} (hz : ‖z‖ < 1) :
    dilation u • sphereInv z ∉ sphereDisc ‖(u : ℂ)‖ := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [sphereInv_zero, dilation_smul_infty]
    simp
  · rw [sphereInv_coe_of_ne h0, dilation_smul_coe, coe_mem_sphereDisc, norm_mul, norm_inv, not_lt]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_inv₀ (norm_pos_iff.2 h0) |>.2 hz.le)

/-- If a dilation carries the branch points of one point of the chart to those of another one, it
carries those over `0` to those over `0`. -/
private theorem exists_mem_branch {y y' : GraphChart Γ hd} {f f' : StableMap g 0 d}
    (h : IsChartMap y f) (h' : IsChartMap y' f') {u : ℂˣ}
    (hu : f'.toModuli = dilation u • f.toModuli) :
    (∀ v, ∀ z ∈ (graphModel Γ hd (.inl v)).branch (y'.1 (.inl v)), ‖(u : ℂ)⁻¹ * z‖ < 1) ∧
      ∀ v, ∀ z ∈ (graphModel Γ hd (.inr v)).branch (y'.1 (.inr v)), ‖(u : ℂ) * z‖ < 1 := by
  have h1 := congrArg StableMap.Moduli.branchPoints hu
  rw [StableMap.Moduli.branchPoints_gl_smul] at h1
  change branchPoints f'.curve f'.toFun = (branchPoints f.curve f.toFun).map _ at h1
  rw [h.branchPoints_eq, h'.branchPoints_eq, Multiset.map_add, Multiset.map_map,
    Multiset.map_map] at h1
  have hu0 : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
  have h2 := eq_of_add_eq_add (p := (· ∈ sphereDisc 1)) (q := (· ∈ sphereDisc ‖(u : ℂ)‖)) h1
    (by
      simp only [Multiset.card_map, Multiset.card_sum]
      exact Finset.sum_congr rfl fun v _ => ((graphModel Γ hd _).card_branch _ (y'.2 _).1).trans
        ((graphModel Γ hd _).card_branch _ (y.2 _).1).symm)
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨v, -, hz⟩ := Multiset.mem_sum.1 hz
      exact coe_mem_sphereDisc.2 ((y'.2 _).2 z hz))
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨v, -, hz⟩ := Multiset.mem_sum.1 hz
      simpa using dilation_smul_sphereInv_notMem 1 ((y'.2 _).2 z hz))
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨v, -, hz⟩ := Multiset.mem_sum.1 hz
      rw [comp_apply, dilation_smul_coe, coe_mem_sphereDisc, norm_mul]
      exact mul_lt_of_lt_one_right hu0 ((y.2 _).2 z hz))
    (fun q hq => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨v, -, hz⟩ := Multiset.mem_sum.1 hz
      exact dilation_smul_sphereInv_notMem u ((y.2 _).2 z hz))
    ((le_total 1 ‖(u : ℂ)‖).imp (fun hle _ hx => image_mono (Metric.ball_subset_ball hle) hx)
      fun hle _ hx => image_mono (Metric.ball_subset_ball hle) hx)
  refine ⟨fun v z hz => ?_, fun v z hz => ?_⟩
  · have h3 := Multiset.mem_map_of_mem ((↑) : ℂ → OnePoint ℂ)
      (Multiset.mem_sum (m := fun v => (graphModel Γ hd (.inl v)).branch (y'.1 (.inl v))).2
        ⟨v, Finset.mem_univ v, hz⟩)
    rw [h2] at h3
    obtain ⟨z', hz', h3⟩ := Multiset.mem_map.1 h3
    obtain ⟨w, -, hz'⟩ := Multiset.mem_sum.1 hz'
    rw [comp_apply, dilation_smul_coe, OnePoint.coe_eq_coe] at h3
    rw [← h3, inv_mul_cancel_left₀ u.ne_zero]
    exact (y.2 _).2 z' hz'
  · have h3 := Multiset.mem_map_of_mem (fun z : ℂ => sphereInv z)
      (Multiset.mem_sum (m := fun v => (graphModel Γ hd (.inr v)).branch (y'.1 (.inr v))).2
        ⟨v, Finset.mem_univ v, hz⟩)
    rw [h2, add_right_inj] at h1
    rw [h1] at h3
    obtain ⟨z', hz', h3⟩ := Multiset.mem_map.1 h3
    obtain ⟨w, -, hz'⟩ := Multiset.mem_sum.1 hz'
    have h4 := congrArg sphereInv h3
    rw [comp_apply, sphereInv_dilation, sphereInv_sphereInv, sphereInv_sphereInv, dilation_smul_coe,
      OnePoint.coe_eq_coe, Units.val_inv_eq_inv_val] at h4
    rw [← h4, mul_inv_cancel_left₀ u.ne_zero]
    exact (y.2 _).2 z' hz'

/-- The powers of the elements of the torus. -/
private def torusPower (n : ℕ) : (Unit → ℂˣ) →* (Unit → ℂˣ) where
  toFun t := t ^ n
  map_one' := one_pow _
  map_mul' s t := mul_pow s t _

/-- The stable maps of the points with branch points in the unit disc. -/
private theorem exists_discPart_map : ∃ f : discPart Γ hd → StableMap g 0 d,
    (∀ y, IsChartMap (discPartHomeomorph Γ hd y) (f y)) ∧ ∀ (t : Unit → ℂˣ) (y y' : discPart Γ hd),
      t • y.1 = y'.1 → StableMap.toSmallModuli g 0 d (f y').toModuli =
        t ^ d ! • StableMap.toSmallModuli g 0 d (f y).toModuli := by
  choose f hf using exists_isChartMap (Γ := Γ) (hd := hd)
  refine ⟨fun y => f (discPartHomeomorph Γ hd y), fun y => hf _, fun t y y' h => ?_⟩
  have h1 v : y'.1.1 v = (vertexScalar (t ()) v : ℂ) • y.1.1 v := (congrArg (fun y => y.1 v) h).symm
  have h2 := (hf (discPartHomeomorph Γ hd y)).smul (y' := discPartHomeomorph Γ hd y') (s := t ())
    (fun v => h1 _) fun v =>
      (h1 _).trans (congrArg (· • y.1.1 (.inr v)) (Units.val_inv_eq_inv_val (t ())))
  rw [← StableMap.toSmallModuli_smul]
  exact congrArg (StableMap.toSmallModuli g 0 d) ((hf _).iff_toModuli_eq.1 h2).symm

/-- An equivariant map with given values on the points with branch points in the unit disc. -/
private theorem exists_graphDomain_map :
    ∃ F : C(graphDomain Γ hd, StableMap.SmallModuli g 0 d),
      (∀ y f, IsChartMap (discPartHomeomorph Γ hd y) f →
        F (toGraphDomain y) = StableMap.toSmallModuli g 0 d f.toModuli) ∧
      ∀ (t : Unit → ℂˣ) y, F (t • y) = t ^ d ! • F y := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  obtain ⟨f, hf, hs⟩ := exists_discPart_map (Γ := Γ) (hd := hd)
  obtain ⟨F, hF, hFs⟩ := exists_orbitSpan_extension isOpen_discPart (torusPower (d !))
    (f := fun y => StableMap.toSmallModuli g 0 d (f y).toModuli)
    ((StableMap.toSmallModuli g 0 d).continuous.comp ((continuous_toModuli_of_isChartMap
      (f := fun y => f ((discPartHomeomorph Γ hd).symm y)) fun y => by
        simpa using hf ((discPartHomeomorph Γ hd).symm y)).comp
          (discPartHomeomorph Γ hd).continuous |>.congr fun y => by
            simp)) hs
  exact ⟨F, fun y f' h => (hF y).trans (congrArg (StableMap.toSmallModuli g 0 d)
    ((hf _).iff_toModuli_eq.1 h).symm), hFs⟩

variable (Γ hd) in
/-- **The stable maps of the zeros of the residues.** -/
def graphDomainMap : C(graphDomain Γ hd, StableMap.SmallModuli g 0 d) :=
  exists_graphDomain_map.choose

/-- For branch points in the unit disc it is the stable map of the chart. -/
theorem IsChartMap.graphDomainMap_eq {y : discPart Γ hd} {f : StableMap g 0 d}
    (h : IsChartMap (discPartHomeomorph Γ hd y) f) :
    graphDomainMap Γ hd (toGraphDomain y) = StableMap.toSmallModuli g 0 d f.toModuli :=
  exists_graphDomain_map.choose_spec.1 y f h

/-- The torus acts on the vectors by its `d !`-fold cover. -/
theorem graphDomainMap_smul (t : Unit → ℂˣ) (y : graphDomain Γ hd) :
    graphDomainMap Γ hd (t • y) = t ^ d ! • graphDomainMap Γ hd y :=
  exists_graphDomain_map.choose_spec.2 t y

/-- The stable maps are an open part of the space. -/
theorem isOpenMap_graphDomainMap : IsOpenMap (graphDomainMap Γ hd) := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  obtain ⟨G, hG, hG'⟩ := exists_isOpenEmbedding_graphChart hd Γ
  refine isOpenMap_of_orbitSpan (χ := torusPower (d !)) graphDomainMap_smul ?_
  refine Eq.mp (congrArg IsOpenMap (funext fun y => ?_))
    ((StableMap.toSmallModuli g 0 d).isOpenMap.comp (hG.isOpenMap.comp
      ((isOpenMap_quotient_mk'_mul (Γ := symmetryGroup Γ)).comp
        (discPartHomeomorph Γ hd).isOpenMap)))
  obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd y)
  exact (congrArg (StableMap.toSmallModuli g 0 d) (hG' _ _ hf)).trans hf.graphDomainMap_eq.symm

/-- A point with the stable map of a point with branch points in the unit disc is such a point. -/
theorem mem_discPart_of_eq {y : discPart Γ hd} {y' : graphDomain Γ hd}
    (h : graphDomainMap Γ hd (toGraphDomain y) = graphDomainMap Γ hd y') :
    y'.1 ∈ discPart Γ hd := by
  obtain ⟨l, hl⟩ := y'.2
  obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd y)
  obtain ⟨f', hf'⟩ := exists_isChartMap (discPartHomeomorph Γ hd ⟨_, hl⟩)
  have h2 : f'.toModuli = dilation (l () ^ d !) • f.toModuli := by
    refine (StableMap.toSmallModuli g 0 d).injective (hf'.graphDomainMap_eq.symm.trans
      ((graphDomainMap_smul l y').trans ?_))
    rw [← h, hf.graphDomainMap_eq]
    exact (StableMap.toSmallModuli_smul (l ^ d !) _).symm
  obtain ⟨h3, h4⟩ := exists_mem_branch hf hf' h2
  have h6 v {z} (hz : z ∈ (graphModel Γ hd v).branch (y'.1.1 v)) :
      (vertexScalar (l ()) v : ℂ) ^ d ! * z ∈ (graphModel Γ hd v).branch ((l • y'.1).1 v) := by
    rw [graphZeros_smul, (graphModel Γ hd v).branch_smul _ (y'.1.2 v)]
    exact Multiset.mem_map_of_mem _ hz
  rintro (v | v) z hz
  · have h7 := h3 v _ (h6 _ hz)
    change ‖((l () ^ d ! : ℂˣ) : ℂ)⁻¹ * ((l () : ℂ) ^ d ! * z)‖ < 1 at h7
    rwa [Units.val_pow_eq_pow_val, inv_mul_cancel_left₀ (pow_ne_zero _ (Units.ne_zero _))] at h7
  · have h7 := h4 v _ (h6 _ hz)
    change ‖((l () ^ d ! : ℂˣ) : ℂ) * (((l ())⁻¹ : ℂˣ) ^ d ! * z)‖ < 1 at h7
    rwa [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero _ (Units.ne_zero _))] at h7

/-- **The fibres are the orbits of the symmetries.** -/
theorem graphDomainMap_eq_iff {y y' : graphDomain Γ hd} :
    graphDomainMap Γ hd y = graphDomainMap Γ hd y' ↔ ∃ s : symmetryGroup Γ, s • y = y' := by
  have key (y y' : discPart Γ hd) : graphDomainMap Γ hd (toGraphDomain y) =
      graphDomainMap Γ hd (toGraphDomain y') ↔ ∃ s : symmetryGroup Γ,
        s • discPartHomeomorph Γ hd y = discPartHomeomorph Γ hd y' := by
    obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd y)
    obtain ⟨f', hf'⟩ := exists_isChartMap (discPartHomeomorph Γ hd y')
    rw [hf.graphDomainMap_eq, hf'.graphDomainMap_eq, EmbeddingLike.apply_eq_iff_eq,
      ← hf.equiv_iff_exists_smul_eq hf', StableMap.toModuli_eq_iff]
    rfl
  obtain ⟨t, ht⟩ := y.2
  constructor
  · intro h
    have h1 : graphDomainMap Γ hd (toGraphDomain ⟨_, ht⟩) = graphDomainMap Γ hd (t • y') :=
      (graphDomainMap_smul t y).trans ((congrArg _ h).trans (graphDomainMap_smul t y').symm)
    obtain ⟨s, hs⟩ := (key ⟨_, ht⟩ ⟨_, mem_discPart_of_eq h1⟩).1 h1
    refine ⟨s, smul_left_cancel t ((smul_comm s t y).symm.trans
      ((smul_toGraphDomain s ⟨_, ht⟩).trans ?_))⟩
    exact congrArg toGraphDomain ((Homeomorph.symm_apply_eq _).2 hs)
  · rintro ⟨s, rfl⟩
    have h1 := (key ⟨_, ht⟩ ((discPartHomeomorph Γ hd).symm
      (s • discPartHomeomorph Γ hd ⟨_, ht⟩))).2 ⟨s, by rw [Homeomorph.apply_symm_apply]⟩
    rw [← smul_toGraphDomain] at h1
    refine smul_left_cancel (t ^ d !) ((graphDomainMap_smul t y).symm.trans (h1.trans ?_))
    exact (congrArg _ (smul_comm s t y)).trans (graphDomainMap_smul t _)

end FixedMaps

end GromovWitten
