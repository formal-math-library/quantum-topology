/-
Real fibred classes lie in the open cones over fibred faces.
-/
import Canon.Lemmas.Convexity.FiniteFaces
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PositiveField
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.FibredFace
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration

/-!
# Real fibred classes lie over fibred faces

On the cone of the classes that are positive along one field the Thurston norm is additive: this is
known for integral classes, and the multiples of a real class come within bounded distance of the
integral ones.  So near a real fibred class the norm is linear, unless it vanishes.

## Main results

* `FurtherTheorems.FibredClass.IsPositiveAlong.seminorm_add`: the norm is additive on such a cone.
* `FurtherTheorems.FibredClass.exists_isFibredFace`: a real fibred class lies in the open cone over a
  fibred face.
* `FurtherTheorems.FibredClass.setOf_isFibred_eq_iUnion_of_subset`: the fibred classes fill the open
  cones over finitely many faces, if every class in the open cone over a fibred face is fibred.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {X : (x : N) → TangentSpace (𝓡∂ 3) x} {v w : RealFirstCohomology N x₀}
  {p : Seminorm ℝ (RealFirstCohomology N x₀)}

/-- The Thurston norm is additive on integral classes that are positive along one field. -/
theorem seminorm_add_realClass (o : Manifold.Orientation (𝓡∂ 3) N) (hp : IsThurstonSeminorm p)
    (hne : p ≠ 0)
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0)
    {φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : IsPositiveAlong X (realClass φ))
    (hψ : IsPositiveAlong X (realClass ψ)) :
    p (realClass φ + realClass ψ) = p (realClass φ) + p (realClass ψ) := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  obtain ⟨A, hA, hvA, hφA⟩ := hφ.exists_forward
  obtain ⟨B, hB, hvB, hψB⟩ := hψ.exists_forward
  obtain ⟨χ, η, hχ, hη, hsum, iχ, iη, -⟩ :=
    exists_eulerChar_add_of_forward o hA hB hX htan hvA hvB hφA hψB
  have hval : ∀ (ξ : ℤ) (θ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      thurstonNormOfHom θ = ((-ξ).toNat : ℕ∞) → ξ ≤ 0 → p (realClass θ) = -(ξ : ℝ) := by
    intro ξ θ hθ hξ
    obtain ⟨n, hn, hpn⟩ := hp θ
    have h1 : n = (-ξ).toNat := by rw [hθ] at hn; exact_mod_cast hn.symm
    rw [hpn, h1]
    exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.2 hξ)
  have hnonpos : ∀ (ξ : ℤ) (θ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      thurstonNormOfHom θ = ((-ξ).toNat : ℕ∞) → (0 < ξ → Function.Injective θ) → ξ ≤ 0 :=
    fun ξ θ hθ hi => not_lt.1 fun hξ => hne <| hp.eq_zero_of_injective b hb (hi hξ)
      (by rw [hθ, Int.toNat_eq_zero.2 (neg_nonpos.2 hξ.le), Nat.cast_zero])
  have hχ0 := hnonpos χ _ hχ iχ
  have hη0 := hnonpos η _ hη iη
  have h := hval (χ + η) _ hsum (by omega)
  rw [show realClass (φ * ψ) = realClass φ + realClass ψ from
    AddMonoidHom.ext fun γ => by simp [realClass]] at h
  rw [h, hval χ _ hχ hχ0, hval η _ hη hη0, Int.cast_add]
  ring

omit [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] in
/-- Every real class is integral up to a bounded combination of a lattice basis. -/
theorem exists_realClass_eq_add {d : ℕ} {b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀)}
    (hb : range (realClass (X := N) (x₀ := x₀)) = Submodule.span ℤ (range b))
    (v : RealFirstCohomology N x₀) : ∃ (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
      (s : Fin d → ℝ), (∀ i, |s i| ≤ 1) ∧ realClass φ = v + ∑ i, s i • b i := by
  obtain ⟨φ, hφ⟩ : ∑ i, ⌊b.repr v i⌋ • b i ∈ range (realClass (X := N) (x₀ := x₀)) :=
    hb ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨φ, fun i => -Int.fract (b.repr v i), fun i => ?_, ?_⟩
  · rw [abs_neg, Int.abs_fract]
    exact (Int.fract_lt_one _).le
  · rw [hφ, eq_comm, ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib]
    refine (b.sum_repr v).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, sub_neg_eq_add, Int.floor_add_fract]

/-- **The norm is additive on the classes that are positive along one field.** -/
theorem IsPositiveAlong.seminorm_add (o : Manifold.Orientation (𝓡∂ 3) N) (hp : IsThurstonSeminorm p)
    (hne : p ≠ 0)
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0)
    (hv : IsPositiveAlong X v) (hw : IsPositiveAlong X w) : p (v + w) = p v + p w := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  obtain ⟨tv, htv⟩ := hv.exists_forall_ge hX b 1
  obtain ⟨tw, htw⟩ := hw.exists_forall_ge hX b 1
  set K := ∑ i, p (b i)
  have hbound : ∀ s : Fin d → ℝ, (∀ i, |s i| ≤ 1) → p (∑ i, s i • b i) ≤ K := fun s hs =>
    (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans <|
      Finset.sum_le_sum fun i _ => by
        rw [map_smul_eq_mul]
        exact mul_le_of_le_one_left (apply_nonneg p _) (hs i)
  by_contra hcon
  have hD : 0 < |p (v + w) - (p v + p w)| := abs_pos.2 (sub_ne_zero.2 hcon)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max tv tw) (4 * K / |p (v + w) - (p v + p w)|))
  obtain ⟨φ, s, hs, hφ⟩ := exists_realClass_eq_add hb ((n : ℝ) • v)
  obtain ⟨ψ, s', hs', hψ⟩ := exists_realClass_eq_add hb ((n : ℝ) • w)
  have h := seminorm_add_realClass o hp hne hX htan (φ := φ) (ψ := ψ)
    (hφ ▸ htv n ((le_max_left _ _).trans ((le_max_left _ _).trans hn.le)) s hs)
    (hψ ▸ htw n ((le_max_right _ _).trans ((le_max_left _ _).trans hn.le)) s' hs')
  have hnear : ∀ (u r : RealFirstCohomology N x₀), |p ((n : ℝ) • u + r) - n * p u| ≤ p r :=
    fun u r => by
      have := abs_sub_map_le_sub p ((n : ℝ) • u + r) ((n : ℝ) • u)
      rwa [add_sub_cancel_left, map_smul_eq_mul, Real.norm_natCast] at this
  have h1 := abs_le.1 ((hnear v _).trans (hbound s hs))
  have h2 := abs_le.1 ((hnear w _).trans (hbound s' hs'))
  have h3 := abs_le.1 ((hnear (v + w) (∑ i, s i • b i + ∑ i, s' i • b i)).trans
    ((map_add_le_add p _ _).trans (add_le_add (hbound s hs) (hbound s' hs'))))
  rw [smul_add, add_add_add_comm] at h3
  rw [hφ, hψ] at h
  have h4 := (div_lt_iff₀ hD).1 ((le_max_right _ _).trans_lt hn)
  rcases abs_cases (p (v + w) - (p v + p w)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h4 <;> linarith

/-- **A real fibred class lies in the open cone over a fibred face**, unless the Thurston norm
vanishes. -/
theorem exists_isFibredFace [SecondCountableTopology N] (o : Manifold.Orientation (𝓡∂ 3) N)
    (hp : IsThurstonSeminorm p) (hne : p ≠ 0) (hv : IsFibred v) :
    ∃ F, IsFibredFace p F ∧ v ∈ Seminorm.openConeOver F := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨S, hS, -, -, p', hpS, -, huniq, -⟩ :=
    exists_rational_ball_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)
  obtain rfl := huniq p hp
  obtain ⟨X, hX, htan, hpos⟩ := isFibred_iff_exists_field.1 hv
  obtain ⟨F, hF, hvF⟩ := (Seminorm.eq_zero_or_exists_mem_openConeOver b kroneckerPairing hS hpS
    (φ := v) fun z _ => by
      obtain ⟨t, ht⟩ := hpos.exists_forall_ge hX (fun _ : Unit => z) 1
      have h1 := ht (max t 0) (le_max_left _ _) (fun _ => 1) fun _ => by simp
      have h2 := ht (max t 0) (le_max_left _ _) (fun _ => -1) fun _ => by simp
      simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, neg_smul,
        ← sub_eq_add_neg] at h1 h2
      refine ⟨max t 0, le_max_right _ _, ?_⟩
      rw [← h1.seminorm_add o hp hne hX htan h2, add_add_sub_cancel, ← add_smul, map_smul_eq_mul,
        Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)), two_mul]
    ).resolve_left hne
  refine ⟨F, ⟨hp, ⟨o⟩, hF, ?_⟩, hvF⟩
  -- an integral class near the ray of `v`
  obtain ⟨-, -, -, -, hsmul, -⟩ := hF.exists_linear_on_openConeOver
  obtain ⟨t, ht⟩ := hpos.exists_forall_ge hX b 1
  obtain ⟨ε, hε, hεv⟩ := hF.exists_forall_add_mem Finset.univ b hvF
  set m := max (max t 1) (1 / ε)
  have hm : 0 < m := one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨φ, s, hs, hφ⟩ := exists_realClass_eq_add hb (m • v)
  obtain ⟨g, hg, hgX, hgφ⟩ := (hφ ▸ ht m ((le_max_left _ _).trans (le_max_left _ _)) s hs :
    IsPositiveAlong X (realClass φ)).exists_forward
  refine ⟨φ, isSmoothlyFibred_of_forward g hg (fun x => ⟨X x, htan x, hgX x⟩) hgφ, ?_⟩
  have h := hsmul _ (hεv (fun i => m⁻¹ * s i) fun i _ => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm]
    refine (hs i).trans ?_
    rw [← div_le_iff₀ hε]
    exact le_max_right _ _) m hm
  rw [hφ]
  convert h using 1
  simp [smul_add, Finset.smul_sum, smul_smul, mul_inv_cancel_left₀ hm.ne']

/-- **The fibred classes fill finitely many open cones**, if the open cones over the fibred faces
consist of fibred classes. -/
theorem setOf_isFibred_eq_iUnion_of_subset [SecondCountableTopology N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N)
    (hsub : ∀ (p : Seminorm ℝ (RealFirstCohomology N x₀)) (F : Set (RealFirstCohomology N x₀)),
      IsFibredFace p F → ∀ v ∈ Seminorm.openConeOver F, IsFibred v) :
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (p ≠ 0 → ∃ 𝓕 : Set (Set (RealFirstCohomology N x₀)), 𝓕.Finite ∧
        (∀ F ∈ 𝓕, p.IsTopDimensionalFace F) ∧
        {v | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F) := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, -⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have := b.finiteDimensional_of_finite
  obtain ⟨S, hS, -, -, p, hpS, hp, huniq, -⟩ :=
    exists_rational_ball_of_subadditive o x₀ (thurstonNormOfHom_mul_le o)
  refine ⟨p, hp, huniq, fun hne => ⟨{F | IsFibredFace p F}, ?_, fun F hF => hF.2.2.1, ?_⟩⟩
  · exact (Seminorm.finite_setOf_isTopDimensionalFace kroneckerPairing hS hpS).subset
      fun F ⟨_, _, hF, φ, _, hφ⟩ => ⟨hF, _, hφ⟩
  · refine Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨F, hF, hvF⟩ := exists_isFibredFace o hp hne hv
      exact mem_biUnion hF hvF
    · obtain ⟨F, hF, hvF⟩ := mem_iUnion₂.1 hv
      exact hsub p F hF v hvF

end FurtherTheorems.FibredClass
