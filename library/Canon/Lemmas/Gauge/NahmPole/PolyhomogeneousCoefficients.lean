/-
The coefficients of the linearisation at polyhomogeneous fields.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.Gauge.NahmPole.SamePole
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGauge
import Canon.Lemmas.FurtherNotions.NahmPole.PolyhomogeneousGlue
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# The linearisation at polyhomogeneous fields

At fields with a Nahm pole the coefficients of the derivatives in `y L` are smooth up to `y = 0`,
and the term of order zero is made of `y A`, `y Φ` and smooth functions.  So where the fields have
an expansion at `y = 0`, it has one too.

## Main results

* `KapustinWitten.exists_polyhomogeneous_coefficients`: at polyhomogeneous fields with a Nahm pole
  `y L` is an elliptic uniformly degenerate operator with polyhomogeneous coefficients.
* `KapustinWitten.exists_gauge_polyhomogeneous_coefficients`: at a solution with a Nahm pole this
  holds in a suitable gauge.
-/

open Set
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The part of order zero of the linearisation that comes from the fields, as a linear map on the
values of the fields. -/
def fieldsPart (g : Matrix (Fin 4) (Fin 4) ℝ) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →ₗ[ℝ] Target 𝔸 where
  toFun X := jetLinearization g 0 X.1 X.2 ((p.1, 0), (p.2, 0))
  map_add' X Y := by
    rw [jetLinearization_eq_add g 0 _ X.1 _ X.2]
    simp
  map_smul' r X := by
    have h0 : ∀ ξ : Fin 4 → ℝ, linearisationSymbol (𝔸 := 𝔸) g ξ 0 = 0 := fun ξ => by
      simpa using linearisationSymbol_smul (𝔸 := 𝔸) g ξ (0 : ℝ) 0
    have key := smul_linearization g 0 X.1 X.2 r p 0
    simp only [Pi.zero_apply, smul_zero, h0, Finset.sum_const_zero, zero_add] at key
    exact key.symm

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} [FiniteDimensional ℝ 𝔸]

/-- **The term of order zero of `y L` is polyhomogeneous** where the fields are: this is the value
of `y L` on the constant pairs. -/
theorem isPolyhomogeneousOn_scaledLinearization {F : Fields P} {𝒰 : Atlas P o} {c : Fin 𝒰.size}
    (hF : F.IsPolyhomogeneousIn 𝒰 c) (p : fieldValues G) :
    IsPolyhomogeneousOn (𝒰.coreDomain c)
      (scaledLinearization g F (𝒰.chart c) (𝒰.triv c) fun _ => p) := by
  have hφ := 𝒰.isOrientedChart c
  obtain ⟨⟨U, hU, hUc⟩, hAs, -⟩ := id hF.1
  obtain ⟨-, hΦs, -⟩ := id hF.2
  replace hUc : 𝒰.coreDomain c = U ∩ closedUpperPart := hUc
  have hUφ : U ∩ closedUpperPart ⊆ domain (𝒰.chart c) := hUc ▸ inter_subset_left
  have hu : U ∩ upperPart ⊆ U ∩ closedUpperPart := inter_subset_inter_right U upperPart_subset
  have hu' : U ∩ upperPart ⊆ 𝒰.coreDomain c ∩ {z | 0 < z 3} := fun z hz => ⟨hUc ▸ hu hz, hz.2⟩
  have hd := (contDiffOn_sqrt_det g hφ).mono hUφ
  have hg := fun μ ν => (contDiffOn_gram_inv g hφ μ ν).mono hUφ
  have hc := fun ν => (contDiffOn_divCoeff g hφ ν).mono hUφ
  have h3 : ContDiff ℝ ∞ fun z : Coord => z 3 := contDiff_apply ℝ ℝ (3 : Fin 4)
  have he : ∀ z ∈ U ∩ upperPart, scaledLinearization g F (𝒰.chart c) (𝒰.triv c) (fun _ => p) z =
      z 3 • jetLinearization (gram g (𝒰.chart c) z)
        (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z)
        (F.connectionIn (𝒰.chart c) (𝒰.triv c) z) (F.higgsIn (𝒰.chart c) (𝒰.triv c) z)
          ((p.1.1, 0), (p.1.2, 0)) := fun z hz => by
    rw [scaledLinearization, if_pos (show 0 < z 3 from hz.2), linearization]
    simp only [fderiv_fun_const]
    rfl
  rw [hUc]
  refine isPolyhomogeneousOn_of_hasExpansionTo hU ((h3.contDiffOn.smul (contDiffOn_jetLinearization
    (hd.mono hu) (fun μ ν => (hg μ ν).mono hu) (fun ν => (hc ν).mono hu)
    (fun ν => contDiffOn_pi.1 (hAs.mono hu') ν) (fun ν => contDiffOn_pi.1 (hΦs.mono hu') ν)
    _)).congr he) ?_
  have h₀ : HasFullExpansion U fun z => jetLinearization (𝔸 := 𝔸) (gram g (𝒰.chart c) z)
      (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z) 0 0 ((p.1.1, 0), (p.1.2, 0)) :=
    hasFullExpansion_of_contDiffOn hU (contDiffOn_jetLinearization hd hg hc
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) _)
  have h₁ : HasFullExpansion U fun z =>
      LinearMap.toContinuousLinearMap (fieldsPart (gram g (𝒰.chart c) z) p.1) :=
    hasFullExpansion_of_contDiffOn hU (contDiffOn_clm_apply.2 fun X =>
      contDiffOn_jetLinearization (c := fun _ => 0) (A := fun _ => X.1) (Φ := fun _ => X.2) hd hg
        (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) _)
  have h₂ := ((HasFullExpansion.of_isPolyhomogeneousOn hU (hUc ▸ hF.1)).clm
    (ContinuousLinearMap.inl ℝ _ (Fin 4 → 𝔸))).add
    ((HasFullExpansion.of_isPolyhomogeneousOn hU (hUc ▸ hF.2)).clm
      (ContinuousLinearMap.inr ℝ (Fin 4 → 𝔸) _))
  refine ((hasFullExpansion_of_contDiffOn hU h3.contDiffOn).bilinear hU (.lsmul ℝ ℝ)
    (h₀.add (h₁.bilinear hU (.id ℝ _) h₂))).congr fun z hz => ?_
  rw [he z ⟨hz.1.1, hz.2⟩, jetLinearization_eq_add _ _ _ 0 _ 0]
  simp [fieldsPart]

/-- **At polyhomogeneous fields the coefficients of `y L` are polyhomogeneous.**  Let `(A, Φ)` have
a Nahm pole and an expansion at `y = 0` in a chart of an atlas.  Then `y L` is there the elliptic
uniformly degenerate operator `u ↦ ∑ aᵘ (y ∂ᵤ u) + b u` with `aᵘ` smooth up to `y = 0` and `b`
polyhomogeneous at `y = 0`. -/
theorem exists_polyhomogeneous_coefficients
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {t : Fin 3 → 𝔸} {F : Fields P} (hpole : IsNahmPole g o t F) {𝒰 : Atlas P o} {c : Fin 𝒰.size}
    (hF : F.IsPolyhomogeneousIn 𝒰 c) :
    ∃ (L : (Coord → fieldValues G) → Coord → equationValues G)
      (a : Fin 4 → Coord → fieldValues G →L[ℝ] equationValues G)
      (b : Coord → fieldValues G →L[ℝ] equationValues G),
      IsEllipticUniformlyDegenerateOn (𝒰.chart c) L ∧
      (∀ μ, ContDiffOn ℝ ∞ (a μ) (domain (𝒰.chart c))) ∧
      IsPolyhomogeneousOn (𝒰.coreDomain c) b ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain (𝒰.chart c), 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = scaledLinearization g F (𝒰.chart c) (𝒰.triv c) u z ∧
          L u z = ∑ μ, a μ z (z 3 • fderiv ℝ u z (Pi.single μ 1)) + b z (u z) := by
  obtain ⟨L, hL, hLe⟩ := isEdgeElliptic_of_isNahmPole hlie hpole _ (𝒰.isOrientedChart c) _
    (𝒰.source_subset c)
  obtain ⟨-, a, b, ha, -, hb, hop, -⟩ := id hL
  have hLe' : ∀ u : Coord → fieldValues G, ∀ z ∈ domain (𝒰.chart c), 0 < z 3 →
      DifferentiableAt ℝ u z →
        (L u z : Target 𝔸) = scaledLinearization g F (𝒰.chart c) (𝒰.triv c) u z :=
    fun u z hz hy hu => (hLe u z hz hy hu).trans (if_pos hy).symm
  refine ⟨L, a, b, hL, ha, ?_, fun u z hz hy hu => ⟨hLe' u z hz hy hu, hop u z hz hy hu⟩⟩
  obtain ⟨⟨U, hU, hUc⟩, -⟩ := id hF.1
  replace hUc : 𝒰.coreDomain c = U ∩ closedUpperPart := hUc
  have hUφ : U ∩ closedUpperPart ⊆ domain (𝒰.chart c) := hUc ▸ inter_subset_left
  rw [hUc]
  refine isPolyhomogeneousOn_of_hasExpansionTo hU (hb.mono fun z hz =>
    ⟨hUφ ⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩) fun Λ N => ?_
  obtain ⟨pr, hpr⟩ :=
    (equationValues G).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  replace hpr : ∀ x : equationValues G, pr x = x := LinearMap.congr_fun hpr
  set e := Module.finBasis ℝ (fieldValues G)
  have he : ∀ i, HasFullExpansion U fun z => (b z (e i) : Target 𝔸) := fun i => by
    refine (HasFullExpansion.of_isPolyhomogeneousOn hU (hUc ▸
      isPolyhomogeneousOn_scaledLinearization (g := g) hF (e i))).congr fun z hz => ?_
    have hz' := hUφ ⟨hz.1.1, upperPart_subset hz.2⟩
    have h := hop (fun _ => e i) z hz' hz.2 (differentiableAt_const _)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add] at h
    exact (hLe' _ z hz' hz.2 (differentiableAt_const _)).symm.trans (congrArg Subtype.val h)
  have key : ∀ z, ((Λ (b z) : ℝ) : ℂ) = ∑ i, (((Λ.comp ((ContinuousLinearMap.smulRightL ℝ _ _
      (LinearMap.toContinuousLinearMap (e.coord i))).comp (LinearMap.toContinuousLinearMap pr)))
        (b z (e i) : Target 𝔸) : ℝ) : ℂ) := fun z => by
    have hb' : b z = ∑ i, (LinearMap.toContinuousLinearMap (e.coord i)).smulRight (b z (e i)) :=
      ContinuousLinearMap.ext fun v => by
        have h := congrArg (b z) (e.sum_repr v)
        rw [map_sum] at h
        simp [← h]
    rw [← Complex.ofReal_sum]
    conv_lhs => rw [hb']
    simp [hpr, ContinuousLinearMap.smulRightL]
  simp only [key]
  exact HasExpansionTo.sum _ fun i _ => he i _ N

open scoped Matrix.Norms.Frobenius in
/-- **The linearised operator in a suitable gauge.**  A solution with a Nahm pole on a compact
manifold is turned by a gauge transformation that is the identity at `y = 0` into fields at which,
in every chart of every atlas, `y L` is an elliptic uniformly degenerate operator whose term of
order zero, the value on the constant pairs, is polyhomogeneous at `y = 0`. -/
theorem exists_gauge_polyhomogeneous_coefficients {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    [CompactSpace W] [T2Space W] (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) {F : Fields P}
    (hsol : IsSolution g o F) (hpole : IsNahmPole g o t F) :
    ∃ F' : Fields P, FurtherNotions.NahmPole.IsGaugeEquivalent F F' ∧ IsNahmPole g o t F' ∧
      ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size),
        (∃ L : (Coord → fieldValues G) → Coord → equationValues G,
          IsEllipticUniformlyDegenerateOn (𝒰.chart c) L ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain (𝒰.chart c), 0 < z 3 → DifferentiableAt ℝ u z →
            (L u z : Target (Matrix n n ℂ)) =
              scaledLinearization g F' (𝒰.chart c) (𝒰.triv c) u z) ∧
        ∀ p : fieldValues G, IsPolyhomogeneousOn (𝒰.coreDomain c)
          (scaledLinearization g F' (𝒰.chart c) (𝒰.triv c) fun _ => p) := by
  obtain ⟨F', hF', hpole', hreg⟩ := FurtherNotions.NahmPole.exists_regular_gauge hG ht hsol hpole
  have hm := fun X => Gauge.mem_span_lieAlgebra_iff (X := X) hG.isClosed
  refine ⟨F', hF', hpole', fun 𝒰 c => ⟨?_, isPolyhomogeneousOn_scaledLinearization
    (FurtherNotions.NahmPole.isPolyhomogeneousIn_of_isRegularAt fun x _ => hreg x)⟩⟩
  obtain ⟨L, hL, hLe⟩ := isEdgeElliptic_of_isNahmPole (fun X hX Y hY => (hm _).2
    (Gauge.commutator_mem_lieAlgebra hG.isClosed ((hm X).1 hX) ((hm Y).1 hY))) hpole' _
    (𝒰.isOrientedChart c) _ (𝒰.source_subset c)
  exact ⟨L, hL, fun u z hz hy hu => (hLe u z hz hy hu).trans (if_pos hy).symm⟩

end KapustinWitten

end
