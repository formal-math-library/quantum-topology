/-
The chart of the residues at the fixed maps with a graph.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.InverseFixed
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.DomainAutomorphisms
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.GraphEulerClasses
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.SideResidue
import Canon.Lemmas.GromovWitten.VirtualClass.ZeroSection

/-!
# The chart of the residues

The stable maps near the fixed maps with a graph are given by vectors at the vertices of the graph:
the polar parts of the maps there.  Such vectors belong to maps exactly when their residues vanish.
So the residues are the section of a chart of the obstruction theory of the maps.

## Main definitions

* `GromovWitten.FixedMaps.residueObstructionChart`: the chart.

## Main results

* `GromovWitten.FixedMaps.isOfMaps_residueObstructionChart`: it belongs to the obstruction theory of
  the maps.
-/

open Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane GromovWitten.VertexChart
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d a b e : ℕ} (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)

/-- The charts at the vertices. -/
abbrev graphVertex (v : Fin a ⊕ Fin b) :
    VertexChart (Γ.genus v) (numPoints Γ ![] v) (d !) (branchNumber Γ v) :=
  (graphModel Γ hd v).toVertexChart

/-- The deformations: the vectors of the charts at all vertices. -/
abbrev graphDeformations :=
  sideVectors (graphVertex hd Γ) (two_lt_numPoints Γ ![])

/-- The action of the torus on the deformations. -/
abbrev graphDeformationAction : (graphDeformations hd Γ).LinearAction :=
  sideVectorsAction (graphVertex hd Γ) (two_lt_numPoints Γ ![])

/-- The space of the deformations. -/
abbrev DeformationSpace : Type :=
  (graphDeformationAction hd Γ).Space

/-- The deformations are the families of vectors at the vertices. -/
def deformationTotal : (∀ v, (graphModel Γ hd v).bundle.Total) ≃ₜ DeformationSpace hd Γ :=
  sideVectorsTotal (graphVertex hd Γ) (two_lt_numPoints Γ ![])

/-- The zeros of the residues as vectors of the orbibundle. -/
def zerosTotal (y : GraphZeros Γ hd) : DeformationSpace hd Γ :=
  deformationTotal hd Γ y.1

private theorem isEmbedding_zerosTotal : IsEmbedding (zerosTotal hd Γ) :=
  (deformationTotal hd Γ).isEmbedding.comp IsEmbedding.subtypeVal

private theorem zerosTotal_smul (t : Unit → ℂˣ) (y : GraphZeros Γ hd) :
    zerosTotal hd Γ (t • y) = t • zerosTotal hd Γ y :=
  (CurveBundle.sidesAction_sidesTotal (fun v => (graphVertex hd Γ v).bundle)
    (fun v => (graphVertex hd Γ v).weight_pos) (two_lt_numPoints Γ ![]) (t ()) y.1).symm

/-- The vectors that belong to stable maps. -/
def residueDomain : SubMulAction (Unit → ℂˣ) (DeformationSpace hd Γ) where
  carrier := zerosTotal hd Γ '' graphDomain Γ hd
  smul_mem' := by
    rintro t _ ⟨y, hy, rfl⟩
    exact ⟨t • y, (graphDomain Γ hd).smul_mem t hy, zerosTotal_smul hd Γ t y⟩

/-- They are the zeros of the residues that belong to stable maps. -/
def domainHomeomorph : graphDomain Γ hd ≃ₜ residueDomain hd Γ :=
  (isEmbedding_zerosTotal hd Γ).homeomorphImage (graphDomain Γ hd)

theorem domainHomeomorph_smul (t : Unit → ℂˣ) (y : graphDomain Γ hd) :
    domainHomeomorph hd Γ (t • y) = t • domainHomeomorph hd Γ y :=
  Subtype.ext (zerosTotal_smul hd Γ t y)

theorem mem_residueDomain {y : ∀ v, (graphModel Γ hd v).bundle.Total} :
    deformationTotal hd Γ y ∈ residueDomain hd Γ ↔
      ∃ h, (⟨y, h⟩ : GraphZeros Γ hd) ∈ graphDomain Γ hd := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    obtain rfl := (deformationTotal hd Γ).injective hzy
    exact ⟨z.2, hz⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨y, h⟩, hy, rfl⟩

/-- They are the zeros of the residues in an open set. -/
private theorem exists_isOpen_residueDomain :
    ∃ U : Set (graphDeformations hd Γ).Total, IsOpen U ∧ ∀ x, x ∈ residueDomain hd Γ ↔ x ∈ U ∧
      sideResidue (graphVertex hd Γ) (two_lt_numPoints Γ ![]) d.factorial_pos x ∈
        range (sideForms (two_lt_numPoints Γ ![]) d.factorial_pos).zero := by
  let L := deformationTotal hd Γ
  obtain ⟨U, hU, h⟩ := isOpen_induced_iff.1 (isOpen_graphDomain (Γ := Γ) (hd := hd))
  refine ⟨L '' U, L.isOpenMap _ hU, L.surjective.forall.2 fun y => (mem_residueDomain hd Γ).trans
    (Iff.trans ?_ (and_congr L.injective.mem_set_image (sideResidue_mem_range_zero _ _ _)).symm)⟩
  exact ⟨fun ⟨hy, h1⟩ => ⟨h.superset h1, hy⟩, fun ⟨h1, hy⟩ => ⟨hy, h.subset h1⟩⟩

/-- The stable maps of these vectors. -/
def residueToSpace : C(residueDomain hd Γ, StableMap.SmallModuli g 0 d) :=
  (graphDomainMap Γ hd).comp ((domainHomeomorph hd Γ).symm : C(_, _))

theorem residueToSpace_domainHomeomorph (y : graphDomain Γ hd) :
    residueToSpace hd Γ (domainHomeomorph hd Γ y) = graphDomainMap Γ hd y :=
  congrArg (graphDomainMap Γ hd) ((domainHomeomorph hd Γ).symm_apply_apply y)

private theorem isOpenMap_residueToSpace : IsOpenMap (residueToSpace hd Γ) :=
  isOpenMap_graphDomainMap.comp (domainHomeomorph hd Γ).symm.isOpenMap

private theorem residueToSpace_smul (t : Unit → ℂˣ) (x : residueDomain hd Γ) :
    residueToSpace hd Γ (t • x) = t ^ d ! • residueToSpace hd Γ x := by
  refine Eq.trans (congrArg (graphDomainMap Γ hd) ?_) (graphDomainMap_smul t _)
  refine (Homeomorph.symm_apply_eq _).2 (Eq.trans ?_ (domainHomeomorph_smul hd Γ t _).symm)
  exact congrArg (t • ·) ((domainHomeomorph hd Γ).apply_symm_apply x).symm

/-- **The number of sheets**: the maps of the chart are the quotient by the symmetries. -/
private theorem finsum_residueToSpace (x : residueDomain hd Γ) :
    ∑ᶠ y ∈ residueToSpace hd Γ ⁻¹' {residueToSpace hd Γ x},
      (((StableMap.toSmallModuli g 0 d).symm (residueToSpace hd Γ x)).cardAut : ℚ) /
        (graphDeformations hd Γ).stabilizerCard y.1 = Nat.card (symmetryGroup Γ) := by
  let H := domainHomeomorph hd Γ
  refine Eq.trans (finsum_mem_eq_of_bijOn H ⟨fun y hy => ?_, H.injective.injOn, fun y hy => ?_⟩
    fun y _ => ?_).symm (finsum_cardAut_div (H.symm x))
  · exact (residueToSpace_domainHomeomorph hd Γ y).trans hy
  · exact ⟨H.symm y, hy, H.apply_symm_apply y⟩
  · exact congrArg (fun k : ℕ => _ / (k : ℚ)) (CurveBundle.stabilizerCard_sidesTotal
      (fun v => (graphVertex hd Γ v).bundle) (fun v => (graphVertex hd Γ v).weight_pos)
        (two_lt_numPoints Γ ![]) y.1.1).symm

variable {Γ} in
/-- The zero vectors over the curves at the vertices. -/
def zeroPoint (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)) :
    discPart Γ hd :=
  ⟨⟨fun v => (graphModel Γ hd v).bundle.zeroSection (x v), fun v =>
      (graphVertex hd Γ v).mem_zeros_of_mem_range d.factorial_pos (mem_range_self _)⟩, fun v _ hz =>
    ((congrArg norm ((graphVertex hd Γ v).eq_zero_of_mem_branch d.factorial_pos (mem_range_self _)
      hz)).trans norm_zero).trans_lt one_pos⟩

/-- They belong to the fixed maps. -/
theorem graphDomainMap_zeroPoint
    (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)) :
    graphDomainMap Γ hd (toGraphDomain (zeroPoint hd x)) =
      smallGraphMap hd Γ (toSmallSides (fun v => Γ.genus v) (numPoints Γ ![]) x) := by
  obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd (zeroPoint hd x))
  have hΓ v (_ : IsPoint Γ (![] : Fin 0 → _) v) := exists_slotVertex_eq_of_pos hd Γ v
  refine hf.graphDomainMap_eq.trans (congrArg (StableMap.toSmallModuli g 0 d)
    ((hf.toModuli_eq_glueMap (fun _ => rfl) hΓ).trans
      (congrArg (fun x => (glueMap hΓ x).1) (funext fun v => ?_))))
  rcases v with i | i <;> exact ((toSmallModuli _ _).symm_apply_apply _).symm

/-- The zero vectors belong to the fixed maps. -/
private theorem zero_mem_residueDomain (b : SideModuli Γ .inl × SideModuli Γ .inr) :
    ∃ h : (graphDeformations hd Γ).zero b ∈ residueDomain hd Γ,
      residueToSpace hd Γ ⟨_, h⟩ = smallGraphMap hd Γ b := by
  refine (surjective_toSmallSides (fun v => Γ.genus v) (numPoints Γ ![]) b).elim ?_
  rintro x rfl
  have h : (graphDeformations hd Γ).zero (toSmallSides (fun v => Γ.genus v) (numPoints Γ ![]) x) =
      zerosTotal hd Γ (zeroPoint hd x).1 :=
    CurveBundle.zero_toSmallSides (fun v => (graphVertex hd Γ v).bundle)
      (fun v => (graphVertex hd Γ v).weight_pos) (two_lt_numPoints Γ ![]) x
  refine ⟨⟨(zeroPoint hd x).1, subset_orbitSpan (zeroPoint hd x).2, h.symm⟩, ?_⟩
  refine Eq.trans (congrArg (graphDomainMap Γ hd) ?_) (graphDomainMap_zeroPoint hd Γ x)
  exact (Homeomorph.symm_apply_eq _).2 (Subtype.ext h)

/-- **The chart of the residues** at the fixed maps with the graph `Γ`.  At every zero the section
is the obstruction of the stable map, see `GromovWitten.FixedMaps.exists_obstructionSequence`. -/
def residueObstructionChart : GraphObstructionChart hd Γ where
  rank := _
  weight := _
  deformations := graphDeformations hd Γ
  action := graphDeformationAction hd Γ
  eq_zero_of_act _ := Orbibundle.mem_range_zero_of_inverseAction
  obstructionRank := _
  obstructionWeight := _
  obstructions := sideForms (two_lt_numPoints Γ ![]) d.factorial_pos
  obstructionAction := sideFormsAction (two_lt_numPoints Γ ![]) d.factorial_pos
  toFun := sideResidue (graphVertex hd Γ) (two_lt_numPoints Γ ![]) d.factorial_pos
  proj_toFun := proj_sideResidue _ _ _
  toFun_act := sideResidue_act _ _ _
  domain := residueDomain hd Γ
  zero_mem b := (zero_mem_residueDomain hd Γ b).choose
  exists_isOpen := exists_isOpen_residueDomain hd Γ
  toSpace := residueToSpace hd Γ
  isOpenMap_toSpace := isOpenMap_residueToSpace hd Γ
  toSpace_zero b := (zero_mem_residueDomain hd Γ b).choose_spec
  power := (d !)
  power_pos := d.factorial_pos
  toSpace_smul := residueToSpace_smul hd Γ
  degree := Nat.card (symmetryGroup Γ)
  degree_pos := Nat.card_pos
  finsum_div_stabilizerCard := finsum_residueToSpace hd Γ

/-- **The chart of the residues belongs to the obstruction theory of the maps.** -/
theorem isOfMaps_residueObstructionChart : (residueObstructionChart hd Γ).IsOfMaps := by
  intro t ht
  have h1 : (residueObstructionChart hd Γ).action.euler =
      (graphDeformationAction hd Γ).euler := rfl
  have h2 : (residueObstructionChart hd Γ).obstructionAction.euler =
      (sideFormsAction (two_lt_numPoints Γ ![]) d.factorial_pos).euler := rfl
  rw [h1, h2]
  exact eval_euler_graphModel_mul (Γ := Γ) hd ht

end GromovWitten.FixedMaps
