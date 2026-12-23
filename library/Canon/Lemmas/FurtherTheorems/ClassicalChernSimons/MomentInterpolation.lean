/-
The interpolation of two maps whose slices classify one path of connections.
-/
import Canon.ChernSimons.Classical.Prequantum

/-!
# Interpolation along a path of connections

Two maps `K` and `J` of `ℝ × P` to the universal bundle whose slices classify the same path of
connections pull the universal connection back to forms that differ by `ζ dt` only, for a function
`ζ` with values in the Lie algebra. A classifying map of the segment between the two forms covers a
map of bases, and the contraction of the Chern–Weil form with the two directions of the square is
`2 ⟨ζ, F⟩`, with `F` the curvature of the connections of the path.

## Main definitions and results

* `FurtherTheorems.ClassicalChernSimons.verticalGap`: the function `ζ`.
* `FurtherTheorems.ClassicalChernSimons.exists_interpolation`: the classifying map of the segment.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

variable (P) in
/-- The model of `ℝ × P`. -/
abbrev pathModel := 𝓘(ℝ, ℝ).prod P.IQ

variable (P) in
/-- The model of `ℝ × (ℝ × P)`. -/
abbrev squareModel := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)

/-- The value on the unit vector of the line of the form that the map `K` of `ℝ × P` pulls the
universal connection back to. -/
def lineValue (K : ℝ × P.bundle.E → D.bundle.E) (z : ℝ × P.bundle.E) : GroupLieAlgebra I G :=
  D.connection (K z) (mfderiv (pathModel P) D.IP K z ((1, 0) : ℝ × P.EQ))

/-- The component of the pulled back form along the line, at two maps: the difference `J - K`. -/
def verticalGap (K J : ℝ × P.bundle.E → D.bundle.E) (z : ℝ × P.bundle.E) : GroupLieAlgebra I G :=
  lineValue J z - lineValue K z

/-- The form that a map of `ℝ × P` with slices classifying `γ` pulls the universal connection back
to: on the slices it is the path, along the line it is `lineValue`. -/
theorem connection_mfderiv {γ : ℝ → P.Connection} {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (t : ℝ) (q : P.bundle.E) (v : ℝ × P.EQ) :
    D.connection (K (t, q)) (mfderiv (pathModel P) D.IP K (t, q) v) =
      v.1 • lineValue K (t, q) + (γ t).1 q v.2 := by
  have e := mfderiv_comp_apply_of_eq (g := K) (f := fun q : P.bundle.E => (t, q)) q
    (hK.mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) rfl v.2
  have hd : mfderiv P.IQ (pathModel P) (fun q : P.bundle.E => (t, q)) q v.2 =
      (((0 : ℝ), v.2) : ℝ × P.EQ) := by
    rw [mfderiv_prod_right]
    rfl
  rw [hd] at e
  have h0 : D.connection (K (t, q))
      (mfderiv (pathModel P) D.IP K (t, q) (((0 : ℝ), v.2) : ℝ × P.EQ)) = (γ t).1 q v.2 :=
    (congrArg (D.connection (K (t, q))) e.symm).trans
      (ContinuousLinearMap.ext_iff.1 ((hKs t).2.2 q) v.2)
  have hv : v = v.1 • (((1 : ℝ), (0 : P.EQ)) : ℝ × P.EQ) + (((0 : ℝ), v.2) : ℝ × P.EQ) := by
    ext <;> simp
  have h1 : mfderiv (pathModel P) D.IP K (t, q) v =
      v.1 • mfderiv (pathModel P) D.IP K (t, q) (((1 : ℝ), (0 : P.EQ)) : ℝ × P.EQ) +
        mfderiv (pathModel P) D.IP K (t, q) (((0 : ℝ), v.2) : ℝ × P.EQ) := by
    conv_lhs => rw [hv]
    exact (map_add _ _ _).trans (congrArg (· + _) (map_smul _ _ _))
  rw [h1]
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_smul _ _ _).trans rfl) h0)

/-- The form of `ℝ × P` that a map pulls the universal connection back to. -/
def pulledForm (K : ℝ × P.bundle.E → D.bundle.E) (z : ℝ × P.bundle.E) :
    TangentSpace (pathModel P) z →L[ℝ] GroupLieAlgebra I G :=
  D.connection (K z) ∘L mfderiv (pathModel P) D.IP K z

/-- The segment between the forms of two maps. -/
def segmentForm (K J : ℝ × P.bundle.E → D.bundle.E) (s : ℝ) (z : ℝ × P.bundle.E) :
    TangentSpace (pathModel P) z →L[ℝ] GroupLieAlgebra I G :=
  (1 - s) • pulledForm K z + s • pulledForm J z

/-- The values of the segment between the forms of two maps with the same slices. -/
theorem segmentForm_apply {γ : ℝ → P.Connection} {K J : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (pathModel P) D.IP ∞ J)
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (s t : ℝ) (q : P.bundle.E) (v : ℝ × P.EQ) :
    segmentForm K J s (t, q) v =
      v.1 • (lineValue K (t, q) + s • verticalGap K J (t, q)) + (γ t).1 q v.2 := by
  have h1 := connection_mfderiv hK hKs t q v
  have h2 := connection_mfderiv hJ hJs t q v
  show (1 - s) • D.connection (K (t, q)) (mfderiv (pathModel P) D.IP K (t, q) v) +
    s • D.connection (J (t, q)) (mfderiv (pathModel P) D.IP J (t, q) v) = _
  rw [h1, h2, verticalGap]
  module

/-- The form of a smooth map is smooth. -/
theorem contMDiff_pulledForm {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K) :
    ContMDiff (pathModel P).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (pathModel P) (ℝ × P.bundle.E) => @id E (pulledForm K v.1 v.2) :=
  D.isConnection.contMDiff.comp (hK.contMDiff_tangentMap (m := ∞) (by simp))

/-- The segment between the forms of two smooth maps is smooth. -/
theorem contMDiff_segmentForm {K J : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K) (hJ : ContMDiff (pathModel P) D.IP ∞ J) :
    ContMDiff (𝓘(ℝ, ℝ).prod (pathModel P).tangent) 𝓘(ℝ, E) ∞
      fun z : ℝ × TangentBundle (pathModel P) (ℝ × P.bundle.E) =>
        @id E (segmentForm K J z.1 z.2.1 z.2.2) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ fun p : ℝ × E => p.1 • p.2 :=
    ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).smul contDiff_snd).contMDiff
  exact (hs.comp ((contMDiff_const.sub contMDiff_fst).prodMk_space
      ((contMDiff_pulledForm hK).comp contMDiff_snd))).add
    (hs.comp (contMDiff_fst.prodMk_space ((contMDiff_pulledForm hJ).comp contMDiff_snd)))

/-- The inclusion of the slice at time `t` of the path. -/
def sliceMap (P : SurfaceBundle I G) (t : ℝ) (z : ℝ × P.bundle.E) : ℝ × (ℝ × P.bundle.E) :=
  (z.1, (t, z.2))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
theorem contMDiff_sliceMap (t : ℝ) :
    ContMDiff (pathModel P) (squareModel P) ∞ (sliceMap P t) :=
  (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := P.IQ) (n := ∞)).prodMk
    ((contMDiff_const (I := 𝓘(ℝ, ℝ).prod P.IQ) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (M' := ℝ)).prodMk
      contMDiff_snd)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
theorem mfderiv_sliceMap (t : ℝ) (z : ℝ × P.bundle.E) (v : ℝ × P.EQ) :
    mfderiv (pathModel P) (squareModel P) (sliceMap P t) z v =
      ((v.1, ((0 : ℝ), v.2)) : ℝ × (ℝ × P.EQ)) := by
  unfold sliceMap
  rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_const.prodMk contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)), mfderiv_fst,
    mfderiv_prodMk mdifferentiableAt_const
      (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_const, mfderiv_snd]
  rfl

/-- On the slice at time `t` the segment is the connection of the path at `t`. -/
theorem familyForm_comp_sliceMap {γ : ℝ → P.Connection} {K J : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (pathModel P) D.IP ∞ J)
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (t : ℝ) (z : ℝ × P.bundle.E) :
    LieGroup.familyForm (segmentForm K J) (sliceMap P t z) ∘L
        mfderiv (pathModel P) (squareModel P) (sliceMap P t) z =
      (γ t).1 z.2 ∘L mfderiv (pathModel P) P.IQ Prod.snd z :=
  ContinuousLinearMap.ext fun v => by
    show LieGroup.familyForm (segmentForm K J) (sliceMap P t z)
      (mfderiv (pathModel P) (squareModel P) (sliceMap P t) z v) =
        (γ t).1 z.2 (mfderiv (pathModel P) P.IQ Prod.snd z v)
    refine (congrArg (LieGroup.familyForm (segmentForm K J) (sliceMap P t z))
      (mfderiv_sliceMap t z v)).trans ?_
    refine (LieGroup.familyForm_apply (segmentForm K J) _ _).trans
      ((segmentForm_apply hK hKs hJ hJs z.1 t z.2 ((0 : ℝ), v.2)).trans ?_)
    rw [zero_smul, zero_add, mfderiv_snd]
    rfl

/-- **The Chern–Weil form of the segment** on the two directions of the square and two vectors of
the bundle. -/
theorem chernWeilForm_segmentForm {γ : ℝ → P.Connection} {K J : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (pathModel P) D.IP ∞ J)
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (s t : ℝ) (q : P.bundle.E) (u v : P.EQ) :
    LieGroup.invariantForms.chernWeilForm I (squareModel P) D.form
        (LieGroup.familyForm (segmentForm K J)) (s, (t, q))
        ![((1, 0) : ℝ × (ℝ × P.EQ)), (0, (1, 0)), (0, (0, u)), (0, (0, v))] =
      2 * D.form.1 ![verticalGap K J (t, q),
        LieGroup.curvatureForm I P.IQ (γ t).1 q u v] := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := LieGroup.differentiableWithinAt_formInChart_family (segmentForm K J)
    (contMDiff_segmentForm hK hJ)
  have hline : ∀ a b : E, HasDerivAt (fun r : ℝ => a + r • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hmix : ∀ X : ℝ × P.EQ, LieGroup.curvatureForm I (squareModel P)
      (LieGroup.familyForm (segmentForm K J)) (s, (t, q)) ((1, 0) : ℝ × (ℝ × P.EQ))
        ((0, X) : ℝ × (ℝ × P.EQ)) = X.1 • verticalGap K J (t, q) := fun X => by
    refine LieGroup.curvatureForm_family_mixed (segmentForm K J) (hd _) (1 : ℝ) X ?_
    have h : (fun r : ℝ => @id E (segmentForm K J (s + r • (1 : ℝ)) (t, q) X)) =
        fun r => @id E (X.1 • (lineValue K (t, q) + s • verticalGap K J (t, q)) +
          (γ t).1 q X.2) + r • @id E (X.1 • verticalGap K J (t, q)) := funext fun r => by
      refine (segmentForm_apply hK hKs hJ hJs _ t q X).trans ?_
      show _ = (X.1 • (lineValue K (t, q) + s • verticalGap K J (t, q)) + (γ t).1 q X.2) +
        r • (X.1 • verticalGap K J (t, q))
      rw [smul_eq_mul, mul_one]
      module
    rw [h]
    exact hline _ _
  have hflat : ∀ a b : ℝ × (ℝ × P.EQ), a.2.1 = 0 → b.2.1 = 0 →
      LieGroup.curvatureForm I (squareModel P) (LieGroup.familyForm (segmentForm K J)) (s, (t, q))
        a b = LieGroup.curvatureForm I P.IQ (γ t).1 q a.2.2 b.2.2 := fun a b ha hb => by
    have lift : ∀ a : ℝ × (ℝ × P.EQ), a.2.1 = 0 →
        mfderiv (pathModel P) (squareModel P) (sliceMap P t) (s, q) ((a.1, a.2.2) : ℝ × P.EQ) =
          a := fun a ha => (mfderiv_sliceMap t _ _).trans (Prod.ext rfl (Prod.ext ha.symm rfl))
    have e := LieGroup.curvatureForm_comp_mfderiv (contMDiff_sliceMap (P := P) t) hd
      ((s, q) : ℝ × P.bundle.E) ((a.1, a.2.2) : ℝ × P.EQ) ((b.1, b.2.2) : ℝ × P.EQ)
    rw [lift a ha, lift b hb, show (fun z => LieGroup.familyForm (segmentForm K J)
        (sliceMap P t z) ∘L mfderiv (pathModel P) (squareModel P) (sliceMap P t) z) =
      fun z => (γ t).1 z.2 ∘L mfderiv (pathModel P) P.IQ Prod.snd z from
        funext (familyForm_comp_sliceMap hK hKs hJ hJs t)] at e
    refine e.symm.trans ((LieGroup.curvatureForm_comp_mfderiv contMDiff_snd
      (fun p => LieGroup.differentiableWithinAt_formInChart (γ t).2.contMDiff p) _ _ _).trans ?_)
    rw [mfderiv_snd]
    rfl
  rw [LieGroup.chernWeilForm_apply_four D.form]
  simp only [Matrix.cons_val]
  rw [hmix (1, 0), hmix (0, u), hmix (0, v), hflat (0, (0, u)) (0, (0, v)) rfl rfl]
  have hz : ∀ X : GroupLieAlgebra I G, D.form.1 ![(0 : ℝ) • verticalGap K J (t, q), X] = 0 :=
    fun X => D.form.1.map_coord_zero 0 (zero_smul ℝ _)
  simp only [hz, one_smul, sub_zero, add_zero]

/-- **The interpolation.**  Two maps of `ℝ × P` with the same slices are joined, up to maps with
the same pullbacks, by a map whose sides are paths of classifying maps, and the contraction of the
Chern–Weil form along its base with the directions of the square is `2 ⟨ζ, F⟩`. -/
theorem exists_interpolation {γ : ℝ → P.Connection} {K J : ℝ × P.bundle.E → D.bundle.E}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (pathModel P) D.IP ∞ J)
    (hJg : ∀ (g : G) t q, J (t, op g • q) = op g • J (t, q))
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1) :
    ∃ (W : ℝ × (ℝ × P.bundle.E) → D.bundle.E) (w : ℝ × (ℝ × P.surface.carrier) → D.B),
      ContMDiff (squareModel P) D.IP ∞ W ∧
      (∀ (g : G) s t q, W (s, (t, op g • q)) = op g • W (s, (t, q))) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ w ∧
      (∀ s t q, w (s, (t, P.bundle.proj q)) = D.bundle.proj (W (s, (t, q)))) ∧
      (∀ (s t : ℝ) (β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
          β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
              mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
            D.form.1 ![verticalGap K J (t, q), LieGroup.curvatureForm I P.IQ (γ t).1 q u v]) →
        sliceContraction (sliceContraction (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w
          D.chernWeilForm) s) t = (2 : ℝ) • β) ∧
      (∀ t, PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection (γ t).1
        fun z : ℝ × P.bundle.E => W (z.1, (t, z.2))) ∧
      (∀ z, pulledForm (fun z => W (0, z)) z = pulledForm K z) ∧
      ∀ z, pulledForm (fun z => W (1, z)) z = pulledForm J z := by
  have : SecondCountableTopology P.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := ℝ) ℝ
  have := P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, ℝ) ℝ
  let R := P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))
  have hR := P.isSmooth.prod 𝓘(ℝ, ℝ) ℝ
  let _ := R.prodTotalChartedSpace (H' := ModelProd ℝ P.HQ) (HX := ℝ) ℝ
  have := R.isManifold_prodTotal (pathModel P) 𝓘(ℝ, ℝ) ℝ
  let S := R.prod ℝ (Homeomorph.refl (ℝ × (ℝ × P.surface.carrier)))
  have hS := hR.prod 𝓘(ℝ, ℝ) ℝ
  -- the segment is a connection
  have hα₀ : R.IsConnection I (pathModel P) hR (pulledForm K) :=
    PrincipalBundle.isConnection_comp_mfderiv hR hK (fun g z => hKg g z.1 z.2) D.isConnection
  have hα₁ : R.IsConnection I (pathModel P) hR (pulledForm J) :=
    PrincipalBundle.isConnection_comp_mfderiv hR hJ (fun g z => hJg g z.1 z.2) D.isConnection
  let α (K : ℝ × P.bundle.E → D.bundle.E) (z : R.E) :
      TangentSpace (pathModel P) z →L[ℝ] GroupLieAlgebra I G := pulledForm K z
  let β (K : ℝ × P.bundle.E → D.bundle.E) (x : S.E) :
      TangentSpace (squareModel P) x →L[ℝ] GroupLieAlgebra I G :=
    α K (show ℝ × R.E from x).2 ∘L
      mfderiv (squareModel P) (pathModel P) (fun x : S.E => (show ℝ × R.E from x).2) x
  have hβ₀ : S.IsConnection I (squareModel P) hS (β K) := hα₀.prod 𝓘(ℝ, ℝ) ℝ
  have hβ₁ : S.IsConnection I (squareModel P) hS (β J) := hα₁.prod 𝓘(ℝ, ℝ) ℝ
  have hα : S.IsConnection I (squareModel P) hS (LieGroup.familyForm (segmentForm K J)) := by
    refine ⟨LieGroup.contMDiff_familyForm _ (contMDiff_segmentForm hK hJ), fun g p v => ?_,
      fun p ξ => ?_⟩
    · show (1 - (show ℝ × R.E from p).1) • β K (op g • p) _ +
          (show ℝ × R.E from p).1 • β J (op g • p) _ = _
      rw [hβ₀.equivariant, hβ₁.equivariant, ← (LieGroup.adjoint I G g⁻¹).map_smul,
        ← (LieGroup.adjoint I G g⁻¹).map_smul, ← map_add]
      rfl
    · show (1 - (show ℝ × R.E from p).1) • β K p _ + (show ℝ × R.E from p).1 • β J p _ = ξ
      rw [hβ₀.vertical, hβ₁.vertical, ← add_smul, sub_add_cancel, one_smul]
  have hdim : Module.finrank ℝ (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) ≤ 4 := by simp
  obtain ⟨W₀, hW₀⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) hdim
    (squareModel P) S hS _ hα
  obtain ⟨W, hW⟩ : ∃ W : ℝ × (ℝ × P.bundle.E) → D.bundle.E,
      ContMDiff (squareModel P) D.IP ∞ W ∧
      (∀ (g : G) s t q, W (s, (t, op g • q)) = op g • W (s, (t, q))) ∧
      ∀ x, D.connection (W x) ∘L mfderiv (squareModel P) D.IP W x =
        LieGroup.familyForm (segmentForm K J) x :=
    ⟨W₀, hW₀.1, fun g s t q => hW₀.2.1 g (show S.E from (s, (t, q))), hW₀.2.2⟩
  obtain ⟨w, hw, hwW⟩ := hR.exists_baseMap_prod D.isSmooth (IX := 𝓘(ℝ, ℝ))
    (K := (W : ℝ × R.E → D.bundle.E)) hW.1 fun g s z => hW.2.1 g s z.1 z.2
  have hend : ∀ (s : ℝ) (z : ℝ × P.bundle.E),
      pulledForm (fun z => W (s, z)) z = segmentForm K J s z := fun s z => by
    refine (comp_mfderiv_comp (hW.1.mdifferentiable (by simp))
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff (pathModel P) (squareModel P) ∞
        fun z : ℝ × P.bundle.E => (s, z)).mdifferentiable (by simp)) D.connection z).trans ?_
    rw [hW.2.2]
    refine ContinuousLinearMap.ext fun v => ?_
    show LieGroup.familyForm (segmentForm K J) (s, z)
      (mfderiv (pathModel P) (squareModel P) (fun z : ℝ × P.bundle.E => (s, z)) z v) = _
    rw [mfderiv_prod_right]
    exact LieGroup.familyForm_apply (segmentForm K J) _ _
  refine ⟨W, w, hW.1, hW.2.1, hw, fun s t q => hwW s (show R.E from (t, q)), fun s t β hβ => ?_,
    fun t => ⟨hW.1.comp (contMDiff_sliceMap t), fun g s q => hW.2.1 g s t q, fun z => ?_⟩,
    fun z => ?_, fun z => ?_⟩
  · have hπ : ContMDiff (squareModel P) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
        (Prod.map (id : ℝ → ℝ) (Prod.map (id : ℝ → ℝ) P.bundle.proj)) :=
      contMDiff_id.prodMap (contMDiff_id.prodMap P.isSmooth.contMDiff_proj)
    have hpull : pullback (squareModel P) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
        (Prod.map (id : ℝ → ℝ) (Prod.map (id : ℝ → ℝ) P.bundle.proj))
        (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w D.chernWeilForm) =
        LieGroup.invariantForms.chernWeilForm I (squareModel P) D.form
          (LieGroup.familyForm (segmentForm K J)) := by
      rw [← Manifold.pullback_comp (hw.mdifferentiable (by simp)) (hπ.mdifferentiable (by simp)),
        show w ∘ Prod.map (id : ℝ → ℝ) (Prod.map (id : ℝ → ℝ) P.bundle.proj) =
          D.bundle.proj ∘ W from funext fun z => hwW z.1 (show R.E from z.2),
        Manifold.pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
          (hW.1.mdifferentiable (by simp)), D.pullback_chernWeilForm,
        ← LieGroup.chernWeilForm_comp_mfderiv hW.1 D.form
          (fun p => LieGroup.differentiableWithinAt_formInChart D.isConnection.contMDiff p)]
      exact congrArg _ (funext hW.2.2)
    funext x
    obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
    refine ContinuousAlternatingMap.ext fun z => ?_
    obtain ⟨u, hu⟩ := P.isSmooth.surjective_mfderiv_proj q (z 0)
    obtain ⟨v, hv⟩ := P.isSmooth.surjective_mfderiv_proj q (z 1)
    obtain rfl : z = ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v] := funext fun i => by
      fin_cases i
      exacts [hu.symm, hv.symm]
    have h := congrArg (fun η => η ![((1, 0) : ℝ × (ℝ × P.EQ)), (0, (1, 0)), (0, (0, u)),
      (0, (0, v))]) (congrFun hpull (s, (t, q)))
    refine Eq.trans ?_ ((h.trans (chernWeilForm_segmentForm hK hKs hJ hJs s t q u v)).trans
      (congrArg (2 * ·) (hβ q u v).symm))
    rw [pullback_apply]
    have hd : ∀ (c c' : ℝ) (r : P.EQ),
        mfderiv (squareModel P) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          (Prod.map (id : ℝ → ℝ) (Prod.map (id : ℝ → ℝ) P.bundle.proj)) (s, (t, q)) (c, (c', r)) =
          (c, (c', mfderiv P.IQ (𝓡 2) P.bundle.proj q r)) := fun c c' r => by
      rw [mfderiv_prodMap mdifferentiableAt_id ((contMDiff_id.prodMap
          P.isSmooth.contMDiff_proj).mdifferentiableAt (n := ∞) (by simp)), mfderiv_id,
        mfderiv_prodMap mdifferentiableAt_id
          (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp)), mfderiv_id]
      rfl
    refine congrArg (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w D.chernWeilForm
      (s, (t, P.bundle.proj q))) (funext fun i => ?_)
    have hz : mfderiv P.IQ (𝓡 2) P.bundle.proj q (0 : P.EQ) = 0 := map_zero _
    fin_cases i
    · refine Eq.trans ?_ (hd 1 0 0).symm
      rw [hz]
      rfl
    · refine Eq.trans ?_ (hd 0 1 0).symm
      rw [hz]
      rfl
    · exact (hd 0 0 u).symm
    · exact (hd 0 0 v).symm
  · refine (comp_mfderiv_comp (hW.1.mdifferentiable (by simp))
      ((contMDiff_sliceMap t).mdifferentiable (by simp)) D.connection z).trans ?_
    rw [hW.2.2]
    exact familyForm_comp_sliceMap hK hKs hJ hJs t z
  · rw [hend, segmentForm, sub_zero, one_smul, zero_smul, add_zero]
  · rw [hend, segmentForm, sub_self, one_smul, zero_smul, zero_add]

end FurtherTheorems.ClassicalChernSimons

end
