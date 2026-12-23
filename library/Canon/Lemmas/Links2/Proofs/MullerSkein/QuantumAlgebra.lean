/-
The skein algebra of links with ordered ends and the skein algebra of marked tangles.
-/
import Canon.Bridge.Proofs.MarkedSkein.MullerClassical
import Canon.Lemmas.Links2.Proofs.MullerSkein.Algebra
import Canon.Lemmas.TopManifold.Boundary
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra
import Canon.Skein.MullerBracelet
import Canon.Skein.MullerBracelet.Proofs.IntegralLift

/-!
# The quantum skein algebra and its specialisation at `q = 1`

On a marked surface the proofs on positive bases use two algebras of link diagrams.  The quantum
skein algebra is generated over the Laurent polynomials in `q` by the links whose ends at each
marked point have different heights; it lies in Muller's algebra, which contains a square root of
`q`.  In the classical skein algebra the crossings are forgotten.  A specialisation at `q = 1` is a
homomorphism from the first to the second that sends `q` to `1` and every link to its diagram.

Officially there is one skein algebra of marked tangles for every ring and unit `q`, and the
specialisation at `q = 1` changes the coefficients and keeps the tangles.  For a triangulated
surface with its marked points on the boundary the quantum skein algebra is the official algebra
over the Laurent polynomials, the classical one is the official algebra over the integers at
`q = 1`, and the specialisation of the proofs is the official one.

## Main definitions and results

* `Published2.Links.MullerSkein.quantumEquiv`: the quantum skein algebra is the official one.
* `Published2.Links.MullerSkein.quantumEquiv_apply`: a link goes to the tangle over it, with the
  same order of the ends at each marked point.
* `Published2.Links.MullerSkein.classicalEquiv`: the classical skein algebra is the official one.
* `Published2.Links.MullerSkein.isSkeinSpecialization_iff`: the specialisations agree.
-/

open Set
open Canon.MarkedSurface
open FurtherProofs.MullerBracelet
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Published2.Links.MullerSkein

/-- The Laurent polynomials in `q = v²` are the coefficients of the quantum skein algebra. -/
theorem range_double : double.range = qCoefficientRing := by
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨c, rfl⟩
    have hT (n : ℤ) : (LaurentPolynomial.T (2 * n) : ℤ[T;T⁻¹]) ∈ qCoefficientRing := by
      have h (n : ℕ) (k : ℤ) (hk : (LaurentPolynomial.T k : ℤ[T;T⁻¹]) ∈ qCoefficientRing) :
          (LaurentPolynomial.T (n * k) : ℤ[T;T⁻¹]) ∈ qCoefficientRing := by
        rw [← LaurentPolynomial.T_pow]
        exact pow_mem hk n
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [mul_comm]
        exact h n 2 (Subring.subset_closure (.inl rfl))
      · rw [show 2 * -(n : ℤ) = n * -2 by ring]
        exact h n (-2) (Subring.subset_closure (.inr rfl))
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact map_add double p q ▸ add_mem hp hq
    | C_mul_T n a =>
      rw [← LaurentPolynomial.single_eq_C_mul_T, double_single,
        LaurentPolynomial.single_eq_C_mul_T]
      exact mul_mem (by simp) (hT n)
  · rintro _ (rfl | rfl)
    · exact ⟨LaurentPolynomial.T 1, double_single 1 1⟩
    · exact ⟨LaurentPolynomial.T (-1), double_single (-1) 1⟩

variable {S : Canon.MarkedSurface}

section Heights

variable {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}

/-- The heights `h` put the ends over each marked point in the same order as the heights of the
link. -/
def KeepsOrder (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : Prop :=
  ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
    L.curve i (endParam a) = L.curve j (endParam b) →
    (h i (endParam a) < h j (endParam b) ↔ L.height i (endParam a) < L.height j (endParam b))

/-- If heights of a lift keep the order of the ends, the ends have different heights. -/
theorem KeepsOrder.height_ne (hord : KeepsOrder L h) (H : IsLinkHeight L h) :
    ∀ a ∈ L.ends, ∀ b ∈ L.ends, a ≠ b →
      L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) →
      L.height a.1 (endParam a.2) ≠ L.height b.1 (endParam b.2) := by
  intro a ha b hb hab e
  have ha' := CurveDiagram.isArc_of_mem_ends ⟨a, ha⟩
  have hb' := CurveDiagram.isArc_of_mem_ends ⟨b, hb⟩
  rcases (H.end_ne _ ha' _ _ hb' _ e fun h => hab (Prod.ext h.1 h.2)).lt_or_gt with h1 | h1
  · exact ((hord _ ha' _ _ hb' _ e).1 h1).ne
  · exact ((hord _ hb' _ _ ha' _ e.symm).1 h1).ne'

/-- The lift of a link with the order of its own ends needs no power of `v`. -/
theorem liftExponent_eq_zero (hS : S.BoundaryMarked) (H : IsLinkHeight L h)
    (hord : KeepsOrder L h) : liftExponent L h = 0 := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  refine (L.sum_pairWeight h).symm.trans
    (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
  have ha := CurveDiagram.isArc_of_mem_ends a
  have hb := CurveDiagram.isArc_of_mem_ends b
  rw [Link.pairWeight]
  split_ifs with hab hlt
  · have h1 : L.endHeight a < L.endHeight b := (hord _ ha _ _ hb _ hab.1).1 hlt
    rw [sign_neg (sub_neg.2 h1)]
    norm_num
  · have hne : ¬(a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) := fun e => by
      obtain rfl : a = b := Subtype.ext (Prod.ext e.1 e.2)
      exact lt_irrefl _ ((B.isPositiveFrame_end_iff rfl).1 hab.2)
    have h1 : L.endHeight b < L.endHeight a := (hord _ hb _ _ ha _ hab.1.symm).1
      (lt_of_le_of_ne (not_lt.1 hlt) (H.end_ne _ ha _ _ hb _ hab.1 hne).symm)
    rw [sign_pos (sub_pos.2 h1)]
    norm_num
  · rfl

/-- A link whose ends over each marked point have different heights has a lift with the order of
its own ends. -/
theorem exists_keepsOrder (hS : S.BoundaryMarked)
    (hL : ∀ a ∈ L.ends, ∀ b ∈ L.ends, a ≠ b →
      L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) →
      L.height a.1 (endParam a.2) ≠ L.height b.1 (endParam b.2)) :
    ∃ h r, ∃ _ : IsLiftHeight L h r, KeepsOrder L h := by
  obtain ⟨G, hG, he⟩ := exists_heightField hS L fun i b => L.height i (endParam b)
  have hmem {i} (hi : L.isArc i = true) (a : Bool) : (i, a) ∈ L.ends :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  obtain ⟨r, H⟩ := (hG.isLinkHeight fun i hi a j hj b e hne => by
    rw [he i hi a, he j hj b]
    exact hL _ (hmem hi a) _ (hmem hj b) (fun h => hne (Prod.ext_iff.1 h)) e).exists_isLiftHeight hS
  exact ⟨_, r, H, fun i hi a j hj b _ => by rw [he i hi a, he j hj b]⟩

/-- The heights of a lift, extended beyond the ends of the arcs by the values there. -/
def extendHeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (i : Fin L.numCurves) : ℝ → ℝ :=
  bif L.isArc i then IccExtend zero_le_one ((Icc 0 1).domRestrict (h i)) else h i

theorem extendHeight_apply {i : Fin L.numCurves} {t : ℝ} (ht : t ∈ paramDomain (L.isArc i)) :
    extendHeight L h i t = h i t := by
  unfold extendHeight
  cases hi : L.isArc i
  · rfl
  · rw [hi] at ht
    exact IccExtend_of_mem _ _ ht

/-- The link with the heights of a lift. -/
def withHeight (H : IsLiftHeight L h r) : Link S where
  toCurveDiagram := L.toCurveDiagram
  height := extendHeight L h
  continuous_height i := by
    have hc := (H.contDiffOn i).continuousOn
    unfold extendHeight
    cases hi : L.isArc i <;> rw [hi] at hc
    · exact continuousOn_univ.1 hc
    · exact hc.domRestrict.Icc_extend'
  periodic_height i hi := by
    rw [extendHeight, show L.isArc i = false from hi]
    exact H.periodic i hi
  height_ne i j s hs t ht e hne := by
    rw [extendHeight_apply (innerDomain_subset _ hs), extendHeight_apply (innerDomain_subset _ ht)]
    exact fun h0 => by simpa [h0] using H.crossing i j s hs t ht e hne

/-- The lift is a lift of the link with its heights, with the order of the ends. -/
theorem isLiftHeight_withHeight (H : IsLiftHeight L h r) : IsLiftHeight (withHeight H) h r where
  contDiffOn := H.contDiffOn
  periodic := H.periodic
  crossing i j s hs t ht e hne := by
    have h0 : h i s - h j t ≠ 0 := fun h0 => by simpa [h0] using H.crossing i j s hs t ht e hne
    have h1 : (withHeight H).height i s = h i s := extendHeight_apply (innerDomain_subset _ hs)
    have h2 : (withHeight H).height j t = h j t := extendHeight_apply (innerDomain_subset _ ht)
    rw [h1, h2]
    exact mul_self_pos.2 h0
  end_ne := H.end_ne
  width_pos := H.width_pos
  crossing_gap := H.crossing_gap
  end_gap := H.end_gap

theorem keepsOrder_withHeight (H : IsLiftHeight L h r) : KeepsOrder (withHeight H) h :=
  fun i hi a j hj b _ => by
    have hmem {i} (hi : L.isArc i = true) (a : Bool) : endParam a ∈ paramDomain (L.isArc i) := by
      rw [hi]
      cases a <;> simp [endParam, paramDomain]
    have h1 : (withHeight H).height i (endParam a) = h i (endParam a) :=
      extendHeight_apply (hmem hi a)
    have h2 : (withHeight H).height j (endParam b) = h j (endParam b) :=
      extendHeight_apply (hmem hj b)
    rw [h1, h2]

/-- **Every marked tangle is isotopic to the lift of a link with the order of its ends.** -/
theorem exists_isotopicB (hS : S.BoundaryMarked)
    (U : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
      KeepsOrder L h ∧ U.IsotopicB (liftTangle hS H) := by
  obtain ⟨n, m, c, a, σ, τ, hg, he, hs, hτ, hvert, hiso⟩ := Skein.StatedTangle.exists_verticalGerm
    (Manifold.Orientation.ofOther S.orientation) hS U
  obtain ⟨L, h, r, H, hU⟩ := exists_isotopicB_liftTangle hS hg he hs hτ hvert hiso
  exact ⟨withHeight H, h, r, isLiftHeight_withHeight H, keepsOrder_withHeight H, hU⟩

end Heights

section Quantum

/-- The official skein algebra of the marked tangles of the surface `S`.  It is meant for surfaces
with their marked points on the boundary: a marked point in the interior carries no ends of tangles
and is not removed from the surface, so it plays no part. -/
abbrev TangleAlgebra (S : Canon.MarkedSurface) (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R q

/-- The variable `q` of the Laurent polynomials, as a unit. -/
abbrev variableUnit : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- The substitution sends the variable `q` to the square of the variable `v`. -/
theorem double_variableUnit :
    double (variableUnit : ℤ[T;T⁻¹]) = ((halfVariable ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) :=
  double_variable.trans (congrArg (fun u : ℤ[T;T⁻¹]ˣ => ((u ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]))
    (Units.ext rfl))

variable (S) in
/-- The substitution `q = v²` in the official skein algebra. -/
def substitution :
    TangleAlgebra S ℤ[T;T⁻¹] variableUnit →+* TangleAlgebra S ℤ[T;T⁻¹] (halfVariable ^ 2) where
  toFun := Skein.MullerSkein.baseChange _ _ double double_variableUnit
  map_one' := Skein.MullerSkein.baseChange_one ..
  map_mul' _ _ := Skein.MullerSkein.baseChange_mul ..
  map_zero' := map_zero _
  map_add' := map_add _

theorem substitution_mk (U : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)) :
    substitution S (Skein.MullerSkein.mk _ _ _ _ U) = Skein.MullerSkein.mk _ _ _ _ U :=
  Skein.MullerSkein.baseChange_mk _ _ double double_variableUnit U

theorem substitution_smul (c : ℤ[T;T⁻¹]) (x : TangleAlgebra S ℤ[T;T⁻¹] variableUnit) :
    substitution S (c • x) = double c • substitution S x :=
  map_smulₛₗ (Skein.MullerSkein.baseChange _ _ double double_variableUnit) c x

theorem substitution_injective : Function.Injective (substitution S) := by
  obtain ⟨ρ, hρ⟩ := exists_retraction (Manifold.Orientation.ofOther S.orientation)
    (S.marked : Set S.carrier) double double_variableUnit evenPart evenPart_double_mul
  refine Function.LeftInverse.injective (g := ρ) fun x => ?_
  have h := hρ 1 x
  rwa [one_smul, evenPart_one, one_smul] at h

variable (Δ : Canon.IdealTriangulation S) (hS : S.BoundaryMarked)

/-- The isomorphism of Muller's algebra of links with the official skein algebra. -/
abbrev linkEquiv (R : Type*) [CommRing R] (v : Rˣ) :
    MullerAlgebra S R v ≃ₐ[R] TangleAlgebra S R (v ^ 2) :=
  mullerEquiv Δ hS v

theorem linkEquiv_mk {R : Type*} [CommRing R] (v : Rˣ) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) :
    linkEquiv Δ hS R v (MullerAlgebra.mk R v L) =
      ((v ^ liftExponent L h : Rˣ) : R) • liftClass hS _ v H :=
  (mullerEquiv_mk Δ hS v L).trans ((hasLiftExchange hS v).liftValue_eq_smul_mk H)

/-- A link goes to its lift if the ends keep their order. -/
theorem linkEquiv_mk_of_keepsOrder {R : Type*} [CommRing R] (v : Rˣ) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) (hord : KeepsOrder L h) :
    linkEquiv Δ hS R v (MullerAlgebra.mk R v L) = liftClass hS _ v H := by
  rw [linkEquiv_mk Δ hS v H, liftExponent_eq_zero hS H.toIsLinkHeight hord, zpow_zero,
    Units.val_one, one_smul]

/-- **The quantum skein algebra is the official skein algebra over the Laurent polynomials in `q`**,
inside Muller's algebra over those in `v`. -/
theorem mem_quantumSkeinAlgebra_iff (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) :
    x ∈ QuantumSkeinAlgebra S ↔ linkEquiv Δ hS _ _ x ∈ (substitution S).range := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨L, hL, rfl⟩ := hx
      obtain ⟨h, r, H, hord⟩ := exists_keepsOrder hS hL
      exact ⟨_, (substitution_mk _).trans (linkEquiv_mk_of_keepsOrder Δ hS _ H hord).symm⟩
    | algebraMap c =>
      obtain ⟨c', hc⟩ := range_double.ge c.2
      refine ⟨c' • 1, ?_⟩
      rw [substitution_smul, map_one, hc]
      exact (Algebra.algebraMap_eq_smul_one _).symm.trans ((linkEquiv Δ hS _ _).commutes _).symm
    | add x y _ _ hx hy => exact map_add (linkEquiv Δ hS _ _) x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul (linkEquiv Δ hS _ _) x y ▸ mul_mem hx hy
  · rintro ⟨y, hy⟩
    rw [← (linkEquiv Δ hS _ _).symm_apply_apply x, ← hy]
    clear hy
    induction y using Skein.MullerSkein.induction_on with
    | hmk U =>
      obtain ⟨L, h, r, H, hord, hU⟩ := exists_isotopicB hS U
      rw [substitution_mk, Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ hU]
      exact Algebra.subset_adjoin ⟨L, hord.height_ne H.toIsLinkHeight,
        (AlgEquiv.symm_apply_eq _).2 (linkEquiv_mk_of_keepsOrder Δ hS _ H hord).symm⟩
    | hzero => simp
    | hadd y z hy hz => simpa only [map_add] using add_mem hy hz
    | hsmul c y hy =>
      rw [substitution_smul, map_smul]
      exact Subalgebra.smul_mem _ hy (⟨double c, range_double.le ⟨c, rfl⟩⟩ : qCoefficientRing)

/-- **The quantum skein algebra of the proofs is the official skein algebra**: on a triangulated
surface with its marked points on the boundary, the algebra generated by the links whose ends at
each marked point have different heights is isomorphic to the skein algebra of marked tangles over
the Laurent polynomials, at the variable `q`. -/
def quantumEquiv : QuantumSkeinAlgebra S ≃+* TangleAlgebra S ℤ[T;T⁻¹] variableUnit :=
  (RingEquiv.ofBijective (((linkEquiv Δ hS _ halfVariable).symm.toRingHom.comp
    (substitution S)).codRestrict (QuantumSkeinAlgebra S) fun y =>
      (mem_quantumSkeinAlgebra_iff Δ hS _).2 ⟨y, ((linkEquiv Δ hS _ _).apply_symm_apply _).symm⟩)
    ⟨fun x y h => substitution_injective ((linkEquiv Δ hS _ _).symm.injective
      (congrArg Subtype.val h)), fun x => by
      obtain ⟨y, hy⟩ := (mem_quantumSkeinAlgebra_iff Δ hS _).1 x.2
      exact ⟨y, Subtype.ext (((linkEquiv Δ hS _ _).symm_apply_eq).2 hy)⟩⟩).symm

/-- After the substitution `q = v²` the isomorphism is that of Muller's algebra. -/
theorem substitution_quantumEquiv (x : QuantumSkeinAlgebra S) :
    substitution S (quantumEquiv Δ hS x) = linkEquiv Δ hS _ _ x := by
  obtain ⟨y, rfl⟩ := (quantumEquiv Δ hS).symm.surjective x
  rw [RingEquiv.apply_symm_apply]
  exact ((linkEquiv Δ hS _ _).apply_symm_apply _).symm

/-- **A link goes to the tangle over it**, with the same order of the ends at each marked point. -/
theorem quantumEquiv_apply (x : QuantumSkeinAlgebra S) {L : Link S}
    (hx : (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = MullerAlgebra.mk _ _ L)
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) (hord : KeepsOrder L h) :
    quantumEquiv Δ hS x = Skein.MullerSkein.mk _ _ _ _ (liftTangle hS H) := by
  apply substitution_injective
  rw [substitution_quantumEquiv, hx, linkEquiv_mk_of_keepsOrder Δ hS _ H hord, substitution_mk]

/-- The isomorphism is linear over the Laurent polynomials in `q = v²`. -/
theorem quantumEquiv_smul {c : qCoefficientRing} {p : ℤ[T;T⁻¹]} (hc : double p = c)
    (x : QuantumSkeinAlgebra S) : quantumEquiv Δ hS (c • x) = p • quantumEquiv Δ hS x := by
  apply substitution_injective
  rw [substitution_smul, substitution_quantumEquiv, substitution_quantumEquiv, hc]
  exact map_smul (linkEquiv Δ hS _ _) (c : ℤ[T;T⁻¹]) (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable)

end Quantum

section Classical

/-- A surface with its marked points on the boundary has no component that is a sphere with a marked
point. -/
theorem not_hasOncePuncturedSphereComponent (hS : S.BoundaryMarked) :
    ¬S.HasOncePuncturedSphereComponent := by
  rintro ⟨x, ⟨e⟩, hx⟩
  obtain ⟨p, hp, hm⟩ := nonempty_of_ncard_ne_zero (hx ▸ one_ne_zero)
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  have hf : Topology.IsOpenEmbedding fun z => ((e.symm z : connectedComponent x) : S.carrier) :=
    (isOpen_connectedComponent.isOpenEmbedding_subtypeVal).comp e.symm.isOpenEmbedding
  have hb : p ∈ (𝓡∂ 2).boundary S.carrier := hS hm
  rw [← TopManifold.boundary_eq_modelBoundary] at hb
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf (e ⟨p, hp⟩)).1 (by simpa using hb)
  simp [TopManifold.boundary_eq_empty_of_chartedSpace] at h

variable (Δ : Canon.IdealTriangulation S) (hS : S.BoundaryMarked)

include Δ in
theorem exists_classicalEquiv {q : ℤˣ} (hq : 1 ^ 2 = q) :
    ∃ F : ClassicalSkeinAlgebra S ≃+* TangleAlgebra S ℤ q,
      ∀ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
        F (ClassicalSkeinAlgebra.mk L.toCurveDiagram) =
          Skein.MullerSkein.mk _ _ _ _ (liftTangle hS H) := by
  subst hq
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_classical hS (not_hasOncePuncturedSphereComponent hS)
  refine ⟨ψ.symm.trans (linkEquiv Δ hS ℤ 1).toRingEquiv, fun L h r H => ?_⟩
  rw [← hψ, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  refine (linkEquiv_mk Δ hS 1 H).trans ?_
  rw [one_zpow, Units.val_one]
  exact one_smul ℤ _

/-- **The classical skein algebra of the proofs is the official skein algebra** over the integers at
`q = 1`, for a triangulated surface with its marked points on the boundary. -/
def classicalEquiv : ClassicalSkeinAlgebra S ≃+* TangleAlgebra S ℤ 1 :=
  (exists_classicalEquiv Δ hS (one_pow 2)).choose

/-- The diagram of a link goes to the class of every tangle over the link. -/
theorem classicalEquiv_mk {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (H : IsLiftHeight L h r) : classicalEquiv Δ hS (ClassicalSkeinAlgebra.mk L.toCurveDiagram) =
      Skein.MullerSkein.mk _ _ _ _ (liftTangle hS H) :=
  (exists_classicalEquiv Δ hS (one_pow 2)).choose_spec L h r H

/-- Homomorphisms of the quantum skein algebra that send `q` to `1` are determined by their values
at the links. -/
theorem hom_ext {A : Type*} [Ring A] {F G : QuantumSkeinAlgebra S →+* A}
    (hF : ∀ c : qCoefficientRing, (c : ℤ[T;T⁻¹]) = LaurentPolynomial.T 2 →
      F (algebraMap _ _ c) = 1)
    (hG : ∀ c : qCoefficientRing, (c : ℤ[T;T⁻¹]) = LaurentPolynomial.T 2 →
      G (algebraMap _ _ c) = 1)
    (h : ∀ (x : QuantumSkeinAlgebra S) (L : Link S),
      (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = MullerAlgebra.mk _ _ L → F x = G x) :
    F = G := by
  let f := F.comp (algebraMap qCoefficientRing (QuantumSkeinAlgebra S))
  let g := G.comp (algebraMap qCoefficientRing (QuantumSkeinAlgebra S))
  have hc (c : qCoefficientRing) : f c = g c := by
    have hle : qCoefficientRing ≤ (f.eqLocus g).map qCoefficientRing.subtype := by
      refine Subring.closure_le.2 ?_
      have h2 : (LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) ∈ qCoefficientRing :=
        Subring.subset_closure (.inl rfl)
      have h2' : (LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) ∈ qCoefficientRing :=
        Subring.subset_closure (.inr rfl)
      have h1 {k : qCoefficientRing →+* A} (hk : k ⟨_, h2⟩ = 1) : k ⟨_, h2'⟩ = 1 := by
        rw [← mul_one (k ⟨_, h2'⟩), ← hk, ← map_mul, hk]
        exact (congrArg k (Subtype.ext ((LaurentPolynomial.T_add _ _).symm.trans
          LaurentPolynomial.T_zero))).trans (map_one k)
      rintro _ (rfl | rfl)
      · exact ⟨⟨_, h2⟩, (hF _ rfl).trans (hG _ rfl).symm, rfl⟩
      · exact ⟨⟨_, h2'⟩, (h1 (k := f) (hF _ rfl)).trans (h1 (k := g) (hG _ rfl)).symm, rfl⟩
    obtain ⟨c', hc', h⟩ := hle c.2
    exact Subtype.ext h ▸ hc'
  refine RingHom.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨L, -, rfl⟩ := hx
    exact h _ L rfl
  | algebraMap c => exact hc c
  | add x y hx hy hx' hy' =>
    exact (map_add F ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· + ·) hx' hy').trans (map_add G ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | mul x y hx hy hx' hy' =>
    exact (map_mul F ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· * ·) hx' hy').trans (map_mul G ⟨x, hx⟩ ⟨y, hy⟩).symm)

/-- The official specialisation, as a homomorphism of the quantum skein algebra. -/
def specializeHom : QuantumSkeinAlgebra S →+* TangleAlgebra S ℤ 1 where
  toFun x := Skein.MullerSkein.specialize _ _ 1 (quantumEquiv Δ hS x)
  map_one' := by
    rw [map_one]
    exact Skein.MullerSkein.baseChange_one ..
  map_mul' x y := by
    rw [map_mul]
    exact Skein.MullerSkein.baseChange_mul ..
  map_zero' := by
    rw [map_zero]
    exact map_zero (Skein.MullerSkein.baseChange ..)
  map_add' x y := by
    rw [map_add]
    exact map_add (Skein.MullerSkein.baseChange ..) _ _

/-- The official specialisation sends `q` to `1`. -/
theorem specializeHom_variable (c : qCoefficientRing)
    (hc : (c : ℤ[T;T⁻¹]) = LaurentPolynomial.T 2) : specializeHom Δ hS (algebraMap _ _ c) = 1 := by
  have h : double (LaurentPolynomial.T 1) = c := (double_single 1 1).trans hc.symm
  have h1 := quantumEquiv_smul Δ hS h 1
  rw [map_one, ← Algebra.algebraMap_eq_smul_one] at h1
  refine (congrArg (Skein.MullerSkein.specialize _ _ 1) h1).trans ?_
  refine (map_smulₛₗ (Skein.MullerSkein.baseChange ..) _ _).trans ?_
  rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one]
  exact (one_smul ℤ _).trans (Skein.MullerSkein.baseChange_one ..)

/-- The official specialisation sends a link to the class of every tangle over the link. -/
theorem specializeHom_apply (x : QuantumSkeinAlgebra S) {L : Link S}
    (hx : (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = MullerAlgebra.mk _ _ L)
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) :
    specializeHom Δ hS x = Skein.MullerSkein.mk _ _ _ _ (liftTangle hS H) := by
  have hv : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (halfVariable : ℤ[T;T⁻¹]) =
      ((1 : ℤˣ) : ℤ) := by
    simp [halfVariable]
  refine (baseChange_baseChange _ _ double double_variableUnit _
    ((Skein.MullerSkein.map_val_sq _ hv).trans (congrArg _ (one_pow 2))) _
    (Skein.MullerSkein.eval₂_isUnit_T_unit 1) eval₂_double _).symm.trans ?_
  refine (congrArg _ ((substitution_quantumEquiv Δ hS x).trans ((congrArg _ hx).trans
    (linkEquiv_mk Δ hS halfVariable H)))).trans ?_
  refine (map_smulₛₗ (Skein.MullerSkein.baseChange ..) _ _).trans ?_
  rw [(Skein.MullerSkein.map_val_zpow _ hv _).trans (congrArg Units.val (one_zpow _))]
  exact (one_smul ℤ _).trans (Skein.MullerSkein.baseChange_mk ..)

/-- **The specialisations at `q = 1` agree.**  A homomorphism from the quantum skein algebra to the
classical one is a specialisation in the sense of the proofs exactly if it is the official
specialisation of the skein algebra of marked tangles at `q = 1`. -/
theorem isSkeinSpecialization_iff (φ : QuantumSkeinAlgebra S →+* ClassicalSkeinAlgebra S) :
    IsSkeinSpecialization φ ↔ ∀ x, classicalEquiv Δ hS (φ x) =
      Skein.MullerSkein.specialize _ _ 1 (quantumEquiv Δ hS x) := by
  have hlink (x : QuantumSkeinAlgebra S) (L : Link S)
      (hx : (x : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = MullerAlgebra.mk _ _ L) :
      classicalEquiv Δ hS (ClassicalSkeinAlgebra.mk L.toCurveDiagram) = specializeHom Δ hS x := by
    obtain ⟨G, -, r, H⟩ := L.exists_isLiftHeight hS
    exact (classicalEquiv_mk Δ hS H).trans (specializeHom_apply Δ hS x hx H).symm
  constructor
  · rintro ⟨hq, hL⟩
    refine RingHom.congr_fun (hom_ext (F := (classicalEquiv Δ hS).toRingHom.comp φ)
      (G := specializeHom Δ hS) (fun c hc => ?_) (specializeHom_variable Δ hS) fun x L hx => ?_)
    · exact (congrArg (classicalEquiv Δ hS) (hq c hc)).trans (map_one (classicalEquiv Δ hS))
    · exact (congrArg (classicalEquiv Δ hS) (hL x L hx)).trans (hlink x L hx)
  · intro h
    refine ⟨fun c hc => (classicalEquiv Δ hS).injective ?_, fun x L hx =>
      (classicalEquiv Δ hS).injective ((h x).trans (hlink x L hx).symm)⟩
    rw [h, map_one]
    exact specializeHom_variable Δ hS c hc

end Classical

end Published2.Links.MullerSkein
