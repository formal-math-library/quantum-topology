/-
Links in a filling with components coloured by integral polynomials in v.
-/
import Canon.Bridge.Proofs.Export.Skein.BoxInterior
import Canon.Bridge.Proofs.Export.TQFT.SurgeryColouring
import Canon.Bridge.Proofs.GilmerMasbaum.LatticeTransfer
import Canon.Bridge.Proofs.GilmerMasbaum.VColourVector
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SkeinVectors
import Canon.Lemmas.WRT.IntegralRing

/-!
# Coloured knots in the lattice

Let `v = (X + 2) / (1 - A ^ 2)`.  In a connected filling of a surface without points a framed link
whose components are coloured by polynomials in `v` with coefficients in `O_p` gives an element of
the lattice.  In particular the product of `(K + 2) / (1 - A ^ 2)` over some components `K` of a
link does, where a product of components stands for the link with these components.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_cable_mem_span_manifolds`,
  `FurtherTheorems.GraphLikeBasis.sum_cable_mem_connectedLattice`: integral polynomials in `v`.
* `FurtherTheorems.GraphLikeBasis.sum_sublink_mem_connectedLattice`: some components coloured by `v`.
-/

open scoped Manifold ContDiff
open Set Function Polynomial BordismB Skein Skein.OtherBridge WRT WRT.PointStateSpace
open Canon.BHMVPlanar (vColour)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **Expansion.**  Let `f` give a vector for every family of exponents of `n` variables.  If the
expansions of the products of powers of `v`, one in each variable, lie in a module over a subring,
then so do those of the products of polynomials in `v` over this subring. -/
theorem sum_piFinset_smul_mem {V : Type*} [AddCommGroup V] [Module ℂ V] {O : Subring ℂ}
    {T : Submodule O V} {n : ℕ} (f : (Fin n → ℕ) → V) {v : ℂ[X]}
    (h : ∀ j : Fin n → ℕ, ∑ k ∈ Fintype.piFinset fun c => (v ^ j c).support,
      (∏ c, (v ^ j c).coeff (k c)) • f k ∈ T)
    {P : Fin n → ℂ[X]} (hP : ∀ c, P c ∈ Submodule.span O (range fun j : ℕ => v ^ j)) :
    ∑ k ∈ Fintype.piFinset fun c => (P c).support, (∏ c, (P c).coeff (k c)) • f k ∈ T := by
  let L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] V :=
    (MvPolynomial.basisMonomials (Fin n) ℂ).constr ℂ fun m => f m
  have hL : ∀ Q : Fin n → ℂ[X], L (∏ c, aeval (MvPolynomial.X c) (Q c)) =
      ∑ k ∈ Fintype.piFinset fun c => (Q c).support, (∏ c, (Q c).coeff (k c)) • f k := by
    intro Q
    simp_rw [aeval_def, eval₂_eq_sum, Polynomial.sum, Finset.prod_univ_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∏ c, (algebraMap ℂ (MvPolynomial (Fin n) ℂ) ((Q c).coeff (k c)) *
        MvPolynomial.X c ^ k c) = (∏ c, (Q c).coeff (k c)) •
          MvPolynomial.basisMonomials (Fin n) ℂ (Finsupp.equivFunOnFinite.symm k) := by
      rw [Finset.prod_mul_distrib, ← map_prod, ← Algebra.smul_def, MvPolynomial.coe_basisMonomials]
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [e, map_smul, Module.Basis.constr_basis]
    rfl
  rw [← hL]
  choose a ha using fun c => Finsupp.mem_span_range_iff_exists_finsupp.1 (hP c)
  have hPa : ∀ c, aeval (MvPolynomial.X c : MvPolynomial (Fin n) ℂ) (P c) =
      ∑ j ∈ (a c).support, ((a c j : O) : ℂ) • aeval (MvPolynomial.X c) (v ^ j) := fun c => by
    rw [← ha c, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ ((a c j : O) : ℂ) _
  simp_rw [hPa, Finset.prod_univ_sum, map_sum, Finset.prod_smul, map_smul, hL]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _
    (⟨∏ c, ((a c (j c) : O) : ℂ), O.prod_mem fun c _ => (a c (j c)).2⟩ : O) (h j)

variable {p : ℕ} {A : ℂˣ} {S E : ExtendedSurface}

/-- The variable is an integral polynomial in `v`. -/
theorem X_mem_span_vColour [Fact p.Prime] (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    X ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j) := by
  have hp : p.Prime := Fact.out
  have hh : (1 - (A : ℂ) ^ 2) ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by have := hp.pos; omega) rfl).ne_one hp.one_lt).symm
  have h1 : (1 - (A : ℂ) ^ 2) • vColour A ^ 1 ∈
      Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j) :=
    Submodule.smul_mem _ (⟨1 - (A : ℂ) ^ 2, sub_mem (one_mem _) (sq_mem_integralRing hA)⟩ :
      integralRing p A) (Submodule.subset_span ⟨1, rfl⟩)
  have h0 : (2 : ℂ) • vColour A ^ 0 ∈
      Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j) :=
    Submodule.smul_mem _ (⟨2, ofNat_mem _ 2⟩ : integralRing p A) (Submodule.subset_span ⟨0, rfl⟩)
  have hX : (X : ℂ[X]) = (1 - (A : ℂ) ^ 2) • vColour A ^ 1 - (2 : ℂ) • vColour A ^ 0 := by
    rw [smul_eq_C_mul, smul_eq_C_mul, pow_one, pow_zero, vColour, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hh]
    simp
  rw [hX]
  exact sub_mem h1 h0

/-- **Links coloured by integral polynomials in `v`.**  In a connected filling of a surface without
points the cables of a framed link, weighted by the coefficients of integral polynomials in `v`,
add up to an integral combination of vectors of connected fillings without links. -/
theorem sum_cable_mem_span_manifolds [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace S.surface.carrier]
    [hE : IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    [ConnectedSpace M.toBordismB.carrier] {n : ℕ} {b : Fin n → ℝ × ℝ → M.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) {P : Fin n → ℂ[X]}
    (hP : ∀ c, P c ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j)) :
    ∑ k ∈ Fintype.piFinset fun c => (P c).support, (∏ c, (P c).coeff (k c)) •
        mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, cable (𝓡∂ (2 + 1)) b k,
          (isTangle_empty_outCollar_iff M _).2 ⟨_, rfl⟩⟩ ∈
      Submodule.span (integralRing p A) {v | ∃ F : PointFilling (BandedPoints.empty S),
        ConnectedSpace F.2.1.toBordismB.carrier ∧ (F.2.2 : Set F.2.1.toBordismB.carrier) = ∅ ∧
          mk p A F = v} := by
  have hpp : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := hpp.odd_of_ne_two hp2
  have hp : 3 ≤ p := by have := hpp.two_le; omega
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice (exists_isThetaValue hp hA)
  have : ConnectedSpace (Export.fillingWeighted M).bordism.carrier :=
    inferInstanceAs (ConnectedSpace M.toBordismB.carrier)
  obtain ⟨q, hq⟩ := exists_skeinVector hp hA hθ M
  obtain ⟨Ψ, hΨ, -⟩ := exists_linearEquiv_map_connectedSpan hp hA hθ S
  -- the interior, and bands of it
  let U := interiorPart (𝓡∂ (2 + 1)) M.toBordismB.carrier
  let D := M.toBordismB.toOtherDiffeomorph
  let f : Export.InteriorModel (𝓡∂ (2 + 1)) M.toBordismB.carrier → M.toBordismB.toOther.carrier :=
    fun z => D (Export.interiorModelVal z)
  have hf : IsLocalDiffeomorph (𝓡 3) (Canon.collarModel 2) ∞ f := fun z =>
    (((Manifold.OverVectorSpace.diffeomorph (𝓡∂ (2 + 1)) U ∞).symm.isLocalDiffeomorph z).comp _ _
      (Manifold.isLocalDiffeomorph_subtype_val U _)).comp _ _ (D.isLocalDiffeomorph _)
  have hfi : Injective f := D.injective.comp Export.injective_interiorModelVal
  have hD : M.toBordismB.orientation.Preserves (.ofOther M.toBordismB.toOther.orientation) D :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1
      M.toBordismB.isOrientationPreserving_toOtherDiffeomorph
  have hfo : Canon.IsOrientationPreserving
      (Export.interiorModelOrientation M.toBordismB.orientation).toOther
      (Export.fillingWeighted M).bordism.orientation f :=
    (Manifold.Orientation.preserves_toOther_iff (Export.interiorModelOrientation _)
      (.ofOther M.toBordismB.toOther.orientation) f).2 fun z => (hD _).comp
        (Export.preserves_interiorModelVal _ z) (D.mdifferentiable (by simp) _)
        (Export.contMDiff_interiorModelVal.mdifferentiable (by simp) z)
  obtain ⟨e, he, heb, -, -⟩ := Export.exists_band_lift hb
  have hb' := he.comp_of_preserves Export.contMDiff_interiorModelVal
    Export.injective_interiorModelVal (Export.preserves_interiorModelVal M.toBordismB.orientation)
  have hcable : ∀ k, cable (𝓡∂ (2 + 1)) b k =
      cable (𝓡∂ (2 + 1)) (fun i x => Export.interiorModelVal (e i x)) k :=
    Export.cable_congr fun i s t ht => (heb i s t ht).symm
  refine sum_piFinset_smul_mem _ (fun j => ?_) hP
  have hmem := (Export.fillingWeighted M).skeinVector_vColour_mem_span_bare hf hfi hfo hd hA hθ
    (coe_mem_integralRing hp2 hA) I_mem_integralRing q hq (bandLink he.isBandGerm) j
  erw [Export.stateSpaceEquiv_sum_cable hp hA hθ M hf.contMDiff hfi hfo q hq he hb'
    (fun _ _ => rfl) fun c => vColour A ^ j c] at hmem
  have hspan := Submodule.mem_map_of_mem
    (f := Ψ.toLinearMap.restrictScalars (integralRing p A)) hmem
  rw [Submodule.map_span] at hspan
  refine (congrArg (· ∈ Submodule.span (integralRing p A) _) ?_).mp
    (Submodule.span_mono (image_subset_iff.2 ?_) hspan)
  swap
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨E', hE', M', hM', h⟩ := exists_fillingLinked_empty_isEquivalent y
    refine ⟨⟨⟨E', hE'⟩, M', ∅, (isTangle_empty_outCollar_iff M' _).2 ⟨∅, rfl⟩⟩, hM', rfl, ?_⟩
    exact (hΨ E' hE' M' ∅ _).symm.trans (congrArg Ψ (vector_congr hp hA hθ h))
  show Ψ _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, stateSpaceEquiv_mk,
    hΨ E hE M _ ((isTangle_empty_outCollar_iff M _).2 ⟨_, rfl⟩)]
  simp only [hcable]

/-- **Links coloured by integral polynomials in `v`.**  In a connected filling of a surface without
points the cables of a framed link, weighted by the coefficients of integral polynomials in `v`,
add up to an element of the lattice. -/
theorem sum_cable_mem_connectedLattice [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace S.surface.carrier]
    [hE : IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    [ConnectedSpace M.toBordismB.carrier] {n : ℕ} {b : Fin n → ℝ × ℝ → M.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) {P : Fin n → ℂ[X]}
    (hP : ∀ c, P c ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j)) :
    ∑ k ∈ Fintype.piFinset fun c => (P c).support, (∏ c, (P c).coeff (k c)) •
        mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, cable (𝓡∂ (2 + 1)) b k,
          (isTangle_empty_outCollar_iff M _).2 ⟨_, rfl⟩⟩ ∈
      connectedLattice p A (BandedPoints.empty S) := by
  refine Submodule.span_mono ?_ (sum_cable_mem_span_manifolds hp2 hA M hb hP)
  rintro _ ⟨F, hF, -, rfl⟩
  exact ⟨F, hF, rfl⟩

/-- **Knots coloured by `v`.**  Let `x r` be points of different components of a framed link `L` in
a connected filling of a surface without points.  The links without some of these components,
weighted as in the product of the `(K + 2) / (1 - A ^ 2)` over these components `K`, add up to an
element of the lattice. -/
theorem sum_sublink_mem_connectedLattice [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace S.surface.carrier]
    [hE : IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    [ConnectedSpace M.toBordismB.carrier] {L : Set M.toBordismB.carrier}
    (hL : (BandedPoints.empty S).IsTangle M.toBordismB.outCollar L) {e : ℕ}
    {x : Fin e → M.toBordismB.carrier} (hx : ∀ r, x r ∈ L)
    (hne : Pairwise fun r s => x s ∉ connectedComponentIn L (x r)) :
    ∃ hJ : ∀ J : Finset (Fin e), (BandedPoints.empty S).IsTangle M.toBordismB.outCollar
        (L \ ⋃ r ∉ J, connectedComponentIn L (x r)),
      ∑ J : Finset (Fin e), ((1 - (A : ℂ) ^ 2)⁻¹ ^ e * 2 ^ (e - J.card)) •
          mk p A (P := BandedPoints.empty S) ⟨⟨E, hE⟩, M, _, hJ J⟩ ∈
        connectedLattice p A (BandedPoints.empty S) := by
  classical
  obtain ⟨L', rfl⟩ := (isTangle_empty_outCollar_iff M L).1 hL
  obtain ⟨n, b, hb, hLb⟩ := L'.exists_bands
  have hLU : (L' : Set M.toBordismB.carrier) = ⋃ i, band b i := hLb.trans (bandSet_eq_iUnion b)
  choose κ hκ using fun r => mem_iUnion.1 (hLU ▸ hx r)
  have hcomp : ∀ r, connectedComponentIn (L' : Set M.toBordismB.carrier) (x r) = band b (κ r) :=
    fun r => subset_antisymm
      (FinitePieces.subset_of_inter_nonempty (fun i => (hb.isCompact_band i).isClosed)
        hb.pairwise_disjoint_band isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hLU.subset)
        ⟨x r, mem_connectedComponentIn (hx r), hκ r⟩)
      ((hb.isConnected_band _).isPreconnected.subset_connectedComponentIn (hκ r)
        (hLU ▸ subset_iUnion _ _))
  have hκi : Injective κ := fun r s h => by
    by_contra hrs
    exact hne hrs (hcomp r ▸ h ▸ hκ s)
  -- the exponents of the cable without the components outside `J`
  let m : Finset (Fin e) → Fin n → ℕ := fun J i => if ∃ r ∉ J, κ r = i then 0 else 1
  have hm1 : ∀ J r, m J (κ r) = if r ∈ J then 1 else 0 := by
    intro J r
    by_cases hr : r ∈ J
    · rw [if_pos hr]
      exact if_neg fun ⟨s, hs, h⟩ => hs (hκi h ▸ hr)
    · rw [if_neg hr]
      exact if_pos ⟨r, hr, rfl⟩
  have hm0 : ∀ J, ∀ c ∉ range κ, m J c = 1 := fun J c hc => if_neg fun ⟨r, _, h⟩ => hc ⟨r, h⟩
  have hset : ∀ J, ((cable (𝓡∂ (2 + 1)) b (m J) : FramedLink _ _) : Set M.toBordismB.carrier) =
      (L' : Set M.toBordismB.carrier) \ ⋃ r ∉ J, connectedComponentIn (L' : Set _) (x r) := by
    intro J
    rw [coe_cable hb]
    ext y
    simp only [hcomp]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      have hi : ¬ ∃ r ∉ J, κ r = i := fun h => by
        rw [show m J i = 0 from if_pos h, parallelStrip_zero] at ht
        exact ht
      have hy : b i (s, t) ∈ band b i :=
        ⟨(s, t), ⟨mem_univ _, abs_le.1 (parallelStrip_subset _ ht)⟩, rfl⟩
      refine ⟨hLU ▸ mem_iUnion.2 ⟨i, hy⟩, fun h => ?_⟩
      obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 h
      exact hi ⟨r, hr, by_contra fun h => disjoint_left.1 (hb.pairwise_disjoint_band h) hyr hy⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hLU ▸ hy)
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := id hi
      refine ⟨i, s, t, ?_, rfl⟩
      rw [show m J i = 1 from if_neg fun ⟨r, hr, h⟩ => hy' (mem_iUnion₂.2 ⟨r, hr, h ▸ hi⟩),
        parallelStrip_one]
      exact abs_le.2 ht
  refine ⟨fun J => (isTangle_empty_outCollar_iff M _).2 ⟨_, hset J⟩, ?_⟩
  -- the colours
  have hh : (1 - (A : ℂ) ^ 2) ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by have := (Fact.out : p.Prime).pos; omega) rfl).ne_one
      (Fact.out : p.Prime).one_lt).symm
  let P : Fin n → ℂ[X] := fun c => if c ∈ range κ then vColour A else X
  have hP : ∀ c, P c ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j) := by
    intro c
    by_cases hc : c ∈ range κ
    · rw [show P c = vColour A ^ 1 by rw [pow_one]; exact if_pos hc]
      exact Submodule.subset_span ⟨1, rfl⟩
    · rw [show P c = X from if_neg hc]
      exact X_mem_span_vColour hA
  have hP1 : ∀ r k, (P (κ r)).coeff k =
      if k = 0 then 2 * (1 - (A : ℂ) ^ 2)⁻¹ else if k = 1 then (1 - (A : ℂ) ^ 2)⁻¹ else 0 := by
    intro r k
    rw [show P (κ r) = vColour A from if_pos ⟨r, rfl⟩, vColour, coeff_C_mul, coeff_add, coeff_X,
      coeff_C]
    rcases k with _ | _ | k <;> simp [mul_comm]
  have hP0 : ∀ c ∉ range κ, ∀ k, (P c).coeff k = if k = 1 then 1 else 0 := by
    intro c hc k
    rw [show P c = X from if_neg hc, coeff_X]
    simp [eq_comm]
  refine (congrArg (· ∈ connectedLattice p A (BandedPoints.empty S)) ?_).mp
    (sum_cable_mem_connectedLattice hp2 hA M hb hP)
  symm
  refine Finset.sum_nbij' m (fun k => Finset.univ.filter fun r => k (κ r) = 1) (fun J _ => ?_)
    (fun k _ => Finset.mem_univ _) (fun J _ => ?_) (fun k hk => ?_) fun J _ => ?_
  · refine Fintype.mem_piFinset.2 fun c => mem_support_iff.2 ?_
    by_cases hc : c ∈ range κ
    · obtain ⟨r, rfl⟩ := hc
      rw [hP1, hm1]
      split_ifs <;> simp_all
    · rw [hP0 c hc, hm0 J c hc]
      simp
  · ext r
    rw [Finset.mem_filter, hm1]
    simp
  · funext c
    have hkc := mem_support_iff.1 (Fintype.mem_piFinset.1 hk c)
    by_cases hc : c ∈ range κ
    · obtain ⟨r, rfl⟩ := hc
      rw [hP1] at hkc
      rw [hm1]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at hkc ⊢ <;> simp_all
    · rw [hP0 c hc] at hkc
      rw [hm0 _ c hc]
      split_ifs at hkc with h
      · exact h.symm
      · exact absurd rfl hkc
  · have hcoef : ∏ c, (P c).coeff (m J c) = (1 - (A : ℂ) ^ 2)⁻¹ ^ e * 2 ^ (e - J.card) := by
      have h1 : ∏ c, (P c).coeff (m J c) = ∏ r, (P (κ r)).coeff (m J (κ r)) := by
        rw [← Finset.prod_image (s := Finset.univ) (g := κ)
          (f := fun c => (P c).coeff (m J c)) fun r _ s _ h => hκi h]
        refine (Finset.prod_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
        have hc' : c ∉ range κ := fun ⟨r, h⟩ => hc (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h⟩)
        rw [hP0 c hc', hm0 J c hc', if_pos rfl]
      have h2 : ∀ r, (P (κ r)).coeff (m J (κ r)) =
          (1 - (A : ℂ) ^ 2)⁻¹ * if r ∈ J then 1 else 2 := by
        intro r
        rw [hP1, hm1]
        split_ifs <;> simp_all [mul_comm]
      rw [h1, Finset.prod_congr rfl fun r _ => h2 r, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff,
        Finset.card_compl, Fintype.card_fin]
    rw [hcoef]
    congr 2
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext (hset J).symm))))

end FurtherTheorems.GraphLikeBasis
