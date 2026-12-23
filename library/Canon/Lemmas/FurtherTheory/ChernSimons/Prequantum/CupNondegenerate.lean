/-
A closed variation orthogonal to all closed variations is exact.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.CupProduct
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatSections
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodExact
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodRealisation
import Canon.Lemmas.Goldman.Symplectic.SurfaceDuality

/-!
# Nondegeneracy of the two-form on closed variations modulo exact ones

For a nondegenerate invariant form a closed variation `a` at a flat connection with `w(a, b) = 0`
for all closed variations `b` is exact: the cup product of its periods with every cocycle
vanishes, since every cocycle is up to its loops at base points the period of a closed variation,
so its periods are a coboundary by the duality of the surface.

## Main results

* `ChernSimons.IsAtiyahBottForm.isExactVariation_of_forall_eq_zero`
-/

open Bundle MulOpposite Set AlgebraicTopology CategoryTheory Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

variable (I G) in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The adjoint action as a representation on the vector space of the Lie algebra. -/
def adjointModule : Representation ℝ G E where
  toFun g := (adjointHom I G g).toLinearMap
  map_one' := LinearMap.ext SurfaceBundle.adjoint_one_apply
  map_mul' g g' := LinearMap.ext (SurfaceBundle.adjoint_mul_apply g g')

/-- The pairing of an invariant form as a bilinear form. -/
def pairingBilin (pol : LieGroup.invariantForms I G 2) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => pairingCLM pol x y) (by simp) (by simp) (by simp) (by simp)

omit [IsTopologicalGroup G] in
/-- The pairing of a nondegenerate form is nondegenerate. -/
theorem nondegenerate_pairingBilin {pol : LieGroup.invariantForms I G 2}
    (hnd : ∀ x, (∀ y, pol.1 ![x, y] = 0) → x = 0) : (pairingBilin pol).Nondegenerate :=
  ⟨fun x hx => hnd x fun y => (pairingCLM_apply pol x y).symm.trans (hx y),
    fun y hy => hnd y fun x =>
      (pairingCLM_apply pol y x).symm.trans ((pairingCLM_symm pol y x).trans (hy x))⟩

variable [T2Space G] [CompactSpace G] {P : SurfaceBundle I G} {A : P.Connection}

omit [IsTopologicalGroup G] in
/-- A flat connection has, near every point, a horizontal section with primitives of two closed
variations. -/
theorem SurfaceBundle.exists_primitives_pair
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) {a b : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1)
    (hb : b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1) (x : P.surface.carrier) :
    ∃ U s fa fb, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s fa ∧ P.IsPrimitiveAlong b U s fb := by
  obtain ⟨p, rfl⟩ := P.bundle.surjective_proj x
  obtain ⟨U, s, hs, hpU, -, -⟩ := exists_isHorizontalSection hA p
  obtain ⟨W, f, hWU, hW, hxW, -, hf, -⟩ := exists_isPrimitiveAlong ha hs hpU
  obtain ⟨W', f', -, hW', hxW', -, hf', -⟩ := exists_isPrimitiveAlong hb hs hpU
  exact ⟨W ∩ W', s, f, f', ⟨hxW, hxW'⟩, hs.mono (inter_subset_left.trans hWU) (hW.inter hW'),
    ⟨hf.1.mono inter_subset_left, fun y hy => hf.2 y hy.1⟩,
    ⟨hf'.1.mono inter_subset_right, fun y hy => hf'.2 y hy.2⟩⟩

omit [IsTopologicalGroup G] in
/-- **Nondegeneracy**: for a nondegenerate form a closed variation at a flat connection that is
orthogonal to all closed variations is exact.

Route: the form is the cup product of the periods (`IsAtiyahBottForm.eq_two_mul_vertexCup`),
every cocycle is on the loops at base points the period of a closed variation
(`SurfaceBundle.exists_variation_periods`), and the cup product is nondegenerate
(`Goldman.exists_coboundary_of_forall_linearCombination_edgePairing_eq_zero`). -/
theorem IsAtiyahBottForm.isExactVariation_of_forall_eq_zero
    {pol : LieGroup.invariantForms I G 2} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P pol (-w)) (hnd : ∀ x, (∀ y, pol.1 ![x, y] = 0) → x = 0)
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) {a : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1)
    (h : ∀ b : P.Variation, b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 → w a b = 0) :
    P.IsExactVariation A a := by
  choose q hq using P.bundle.surjective_proj
  have hsec : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s := fun x => by
    obtain ⟨U, s, -, -, hx, hs, -⟩ := SurfaceBundle.exists_primitives_pair hA ha ha x
    exact ⟨U, s, hx, hs⟩
  obtain ⟨τ, hτ⟩ := SurfaceBundle.exists_isFlatTransport hq hsec
  have hloca : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s f := fun x => by
    obtain ⟨U, s, f, -, hx, hs, hf, -⟩ := SurfaceBundle.exists_primitives_pair hA ha ha x
    exact ⟨U, s, f, hx, hs, hf⟩
  obtain ⟨za, hza⟩ := SurfaceBundle.exists_isPeriods hq hτ hloca
  have hzac : Goldman.IsTwistedCocycle (adjointModule I G) τ za := ⟨hza.homotopic, hza.trans⟩
  have : T2Space P.surface.carrier := inferInstance
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have hB : ∀ g u v, pairingBilin pol (adjointModule I G g u) (adjointModule I G g v) =
      pairingBilin pol u v := pairingCLM_adjointHom pol
  have hbd : singularChainBoundary P.surface.carrier 2
      (Manifold.toSingularChain 2 y.chain) = 0 := by
    rw [Manifold.singularChainBoundary_toSingularChain, y.chainBoundary_eq_zero, map_zero]
  refine (hza.isExactVariation_iff hq hτ hloca).2 fun x => ?_
  refine Goldman.exists_coboundary_of_forall_linearCombination_edgePairing_eq_zero
    (k := ℝ) y.isFundamentalCycle hB (pairingCLM_symm pol) (nondegenerate_pairingBilin hnd) hzac
    (fun zb hzb => ?_) x
  -- the loops at base points, one in each component
  let e : Quotient (pathSetoid P.surface.carrier) → P.surface.carrier := Quotient.out
  have he : ∀ z, ∃! c, Joined (e c) z := fun z =>
    ⟨Quotient.mk _ z, Quotient.mk_out (s := pathSetoid P.surface.carrier) z, fun c hc =>
      (Quotient.out_eq c).symm.trans (Quotient.sound (s := pathSetoid P.surface.carrier) hc)⟩
  obtain ⟨b, hb, -, hbz⟩ := SurfaceBundle.exists_variation_periods hA hq hsec hτ he
    (fun c p => zb p) (fun c p p' hp => hzb.homotopic hp) (fun c p p' => hzb.trans p p')
  have hloc := SurfaceBundle.exists_primitives_pair hA ha hb
  obtain ⟨zb', hzb'⟩ := SurfaceBundle.exists_isPeriods hq hτ fun z => by
    obtain ⟨U, s, -, f, hz, hs, -, hf⟩ := hloc z
    exact ⟨U, s, f, hz, hs, hf⟩
  have h0 := h b hb
  rw [hw.eq_two_mul_vertexCup hq hza hzb' hloc y] at h0
  rw [Goldman.linearCombination_edgePairing_congr hB hzac hzb (zb' := zb')
    ⟨hzb'.homotopic, hzb'.trans⟩ (fun z => ⟨e (Quotient.mk _ z),
      Quotient.mk_out (s := pathSetoid P.surface.carrier) z,
      fun p => (hbz zb' hzb' _ p).symm⟩) hbd]
  exact (mul_eq_zero.1 h0).resolve_left two_ne_zero

end ChernSimons
