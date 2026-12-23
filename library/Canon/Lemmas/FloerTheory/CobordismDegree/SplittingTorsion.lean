/-
A two-cocycle of a space with a Heegaard splitting that is zero on closed domains is torsion.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SplittingExact
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.FloerTheory.CobordismDegree.HandlebodyClass

/-!
# Torsion classes along a Heegaard splitting

A combination of attaching circles of the two handlebodies of a Heegaard splitting that bounds on
the surface gives a closed domain, a two-cycle made of a chain of the surface and of chains of the
handlebodies.  An integral two-cocycle with the value zero on all closed domains has a multiple that
is a coboundary.

## Main results

* `FloerTheory.CobordismDegree.exists_zsmul_mem_singularCoboundaries`.
-/

open AlgebraicTopology FundamentalGroup Manifold3 Matrix Metric Module Set SingularCochain
  SingularSimplex SpinorCocycle Topology

noncomputable section

namespace FloerTheory.CobordismDegree

/-- An integral functional that vanishes on the common elements of two lattices is, up to a
multiple, the sum of two functionals, each zero on one of the lattices. -/
theorem exists_zsmul_eq_add {g n : ℕ} (A B : Fin g → Fin n → ℤ) (F : Fin n → ℤ)
    (h : ∀ r s : Fin g → ℤ, ∑ i, r i • A i + ∑ i, s i • B i = 0 → F ⬝ᵥ ∑ i, r i • A i = 0) :
    ∃ (m : ℤ) (G G' : Fin n → ℤ), m ≠ 0 ∧ m • F = G + G' ∧ (∀ i, G ⬝ᵥ A i = 0) ∧
      ∀ i, G' ⬝ᵥ B i = 0 := by
  let c : (Fin n → ℤ) →+ (Fin n → ℚ) := (Int.castAddHom ℚ).compLeft (Fin n)
  have hc : Function.Injective c := fun v w e => funext fun j => Int.cast_injective (congrFun e j)
  have hdot : ∀ v w : Fin n → ℤ, c v ⬝ᵥ c w = ((v ⬝ᵥ w : ℤ) : ℚ) := fun v w => by
    simp [dotProduct, c]
  have hcs : ∀ (k : Fin g → ℤ) (V : Fin g → Fin n → ℤ),
      c (∑ i, k i • V i) = ∑ i, (k i : ℚ) • c (V i) := fun k V => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hφ : dotProductBilin ℚ ℚ (c F) ∈ (Submodule.span ℚ (Set.range fun i => c (A i)) ⊓
      Submodule.span ℚ (Set.range fun i => c (B i))).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    rintro x ⟨hA, hB⟩
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hB
    obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
      (Sum.elim p q)
    choose k hk using hN
    have h1 : c (∑ i, k (.inl i) • A i) = (N : ℤ) • x := by
      rw [hcs, ← hp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((k (.inl i) : ℤ) : ℚ) = N • p i from hk (.inl i), smul_assoc]
      rfl
    have h2 : c (∑ i, k (.inr i) • B i) = (N : ℤ) • x := by
      rw [hcs, ← hq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((k (.inr i) : ℤ) : ℚ) = N • q i from hk (.inr i), smul_assoc]
      rfl
    have h3 := h (fun i => k (.inl i)) (fun i => -k (.inr i)) (hc (by
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [map_add, map_neg, h1, h2, add_neg_cancel, map_zero]))
    have h4 : (N : ℤ) • (c F ⬝ᵥ x) = 0 := by
      rw [← dotProduct_smul, ← h1, hdot, h3, Int.cast_zero]
    exact (smul_eq_zero.1 h4).resolve_left (nonZeroDivisors.ne_zero N.2)
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at hφ
  obtain ⟨u, hu, v, hv, huv⟩ := hφ
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun j : Fin n => u (Pi.single j 1)
  choose G hG using hN
  have hGu : ∀ x, c G ⬝ᵥ x = (N : ℤ) • u x := fun x => by
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ u x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show c G j = N • u (Pi.single j 1) from hG j, smul_eq_mul, mul_comm, ← mul_smul_comm,
      show (fun i => if j = i then (1 : ℚ) else 0) = Pi.single j 1 from
        funext fun i => (if_congr eq_comm rfl rfl).trans (Pi.single_apply j 1 i).symm]
    rfl
  refine ⟨N, G, (N : ℤ) • F - G, nonZeroDivisors.ne_zero N.2, (add_sub_cancel _ _).symm,
    fun i => Int.cast_injective (α := ℚ) ?_, fun i => Int.cast_injective (α := ℚ) ?_⟩
  · rw [← hdot, hGu, (Submodule.mem_dualAnnihilator _).1 hu _ (Submodule.subset_span ⟨i, rfl⟩),
      smul_zero, Int.cast_zero]
  · have h1 : c F ⬝ᵥ c (B i) = u (c (B i)) + v (c (B i)) :=
      (LinearMap.congr_fun huv (c (B i))).symm
    rw [(Submodule.mem_dualAnnihilator _).1 hv _ (Submodule.subset_span ⟨i, rfl⟩), add_zero] at h1
    rw [← hdot, map_sub, map_zsmul, sub_dotProduct, smul_dotProduct, h1, hGu, sub_self,
      Int.cast_zero]

variable {N S : Type} [TopologicalSpace N] [TopologicalSpace S] {g : ℕ} {H H₁ H₂ : Set N}

/-- The loops of a closed surface in coordinates of its first homology: an integral functional that
vanishes on circles that bound discs in a handlebody is given by a closed cochain of the
handlebody. -/
theorem exists_cocycle_of_handlebody {ι : C(S, N)} (hι : IsEmbedding ι) (hιH : ∀ p, ι p ∈ H)
    (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : N) ∈ range ι ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hS : Surface.IsOfType S g 0 0) [PathConnectedSpace S] (c : Fin g → C(Circle, S))
    (hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → N, Continuous F ∧ range F ⊆ H ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (c i u))
    (v : Fin g → C(S, Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp (c k)) = if i = k then 1 else 0) (x : S)
    (θ : Additive (FundamentalGroup S x) →+ ℤ) (p : Fin g → FundamentalGroup S x)
    (hp : ∀ i, RepresentsLoop (p i) (c i)) (hθ : ∀ i, θ (Additive.ofMul (p i)) = 0) :
    ∃ Y : singularCochain N ℤ 1, (∀ ρ, (∀ t, toMap ρ t ∈ H) → singularCoboundary ℤ N ℤ 1 Y ρ = 0) ∧
      ∀ γ : Path x x, singularCochainMap ℤ ℤ 1 ι Y (ofPath γ) =
        θ (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk γ))) := by
  obtain ⟨y, hy⟩ := exists_map_eq_of_isEmbedding hι hιH e he hS c hdisc v hv
    (s := (singularCohomologyOneEquivHom ℤ S ℤ x).symm θ) fun i => by
      rw [evalLoop_circleLoop_eq_of_representsLoop _ (hp i), LinearEquiv.apply_symm_apply, hθ]
  obtain ⟨ξ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  refine ⟨extendByZero H ξ.1, fun ρ hρ => ?_, fun γ => ?_⟩
  · refine (apply_eq_singularCochainMap (singularCoboundary ℤ N ℤ 1 _) hρ).trans ?_
    rw [singularCochainMap_singularCoboundary, singularCochainMap_extendByZero,
      mem_singularCocycles_iff.1 ξ.2]
    rfl
  · have h1 := congrArg (fun s => singularCohomologyOneEquivHom ℤ S ℤ x s
      (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk γ)))) hy
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : singularCochainMap ℤ ℤ 1 ι (extendByZero H ξ.1) =
        singularCochainMap ℤ ℤ 1 ⟨fun p => ⟨ι p, hιH p⟩, by fun_prop⟩ ξ.1 :=
      (LinearMap.congr_fun (singularCochainMap_comp ℤ ℤ 1 (inclMap H)
        ⟨fun p => ⟨ι p, hιH p⟩, by fun_prop⟩) (extendByZero H ξ.1)).trans
          (congrArg (singularCochainMap ℤ ℤ 1 _) (singularCochainMap_extendByZero ξ.1))
    exact (congrFun h2 _).trans h1

/-- **Torsion along a splitting.**  An integral two-cocycle with the value zero on the two-cycles
made of a chain of the surface, bounded by attaching circles of the two handlebodies, and of chains
of the handlebodies has a multiple that is a coboundary. -/
theorem exists_zsmul_mem_singularCoboundaries [T2Space N] (h : IsHeegaardSplitting g H₁ H₂)
    {ι : C(S, N)} (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂) (hS : Surface.IsOfType S g 0 0)
    {a b : Fin g → C(Circle, S)}
    (hA : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → N, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (a i u))
    (hB : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → N, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (b i u))
    {va vb : Fin g → C(S, Circle)}
    (hva : ∀ i k, Circle.degree ((va i).comp (a k)) = if i = k then 1 else 0)
    (hvb : ∀ i k, Circle.degree ((vb i).comp (b k)) = if i = k then 1 else 0)
    {β : singularCochain N ℤ 2} (hβ : singularCoboundary ℤ N ℤ 2 β = 0)
    (h0 : ∀ (ja jb : Fin g → ℤ) (p : singularChain S 2), ∀ u ∈ singularChainsIn N H₁ 2,
      ∀ v ∈ singularChainsIn N H₂ 2,
        (∀ w : Bruschlinsky.H1 S, ∑ i, ja i * Bruschlinsky.degree (a i) w +
          ∑ i, jb i * Bruschlinsky.degree (b i) w = 0) →
        singularChainBoundary S 2 p = ∑ i, ja i • loopChain (a i) + ∑ i, jb i • loopChain (b i) →
        singularChainBoundary N 2 u = ∑ i, ja i • loopChain (ι.comp (a i)) →
        singularChainBoundary N 2 v = ∑ i, jb i • loopChain (ι.comp (b i)) →
          Finsupp.linearCombination ℤ β (singularChainPush 2 ι p - (u + v)) = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • β ∈ singularCoboundariesB ℤ N ℤ 2 := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  obtain ⟨η₁, hη₁⟩ := exists_primitive_on_handlebody e₁ hβ
  obtain ⟨η₂, hη₂⟩ := exists_primitive_on_handlebody e₂ hβ
  have hι₁ : ∀ p, ι p ∈ H₁ := fun p => (hr.subset (mem_range_self p)).1
  have hι₂ : ∀ p, ι p ∈ H₂ := fun p => (hr.subset (mem_range_self p)).2
  -- the difference of the primitives on the surface
  have hf : singularCochainMap ℤ ℤ 1 ι (η₁ - η₂) ∈ oneCocycles S ℤ := by
    refine (singularCocycles_one_eq ℤ S ℤ).le (mem_singularCocycles_iff.2 ?_)
    rw [← singularCochainMap_singularCoboundary, map_sub]
    funext σ
    rw [singularCochainMap_apply, Pi.sub_apply, hη₁ _ fun t => hι₁ _, hη₂ _ fun t => hι₂ _,
      sub_self]
    rfl
  let f : oneCocycles S ℤ := ⟨_, hf⟩
  obtain ⟨E, bb, hb, -⟩ := exists_coordinates hS x
  choose pa hpa using fun i => exists_representsLoop x (a i)
  choose pb hpb using fun i => exists_representsLoop x (b i)
  have hpush : ∀ c : C(Circle, S), singularChainPush 1 ι (loopChain c) = loopChain (ι.comp c) :=
    lmapDomain_loopChain ι
  have hSι : ∀ w : singularChain S 2, singularChainPush 2 ι w ∈ singularChainsIn N H₂ 2 := fun w =>
    singularChainPush_mem_singularChainsIn_of_forall 2 ι hι₂ w
  have hprim : ∀ (H : Set N) (η : singularCochain N ℤ 1),
      (∀ ρ, (∀ t, toMap ρ t ∈ H) → singularCoboundary ℤ N ℤ 1 η ρ = β ρ) →
        ∀ c ∈ singularChainsIn N H 2, Finsupp.linearCombination ℤ β c =
          Finsupp.linearCombination ℤ η (singularChainBoundary N 2 c) := fun H η hη c hc => by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ)]
    obtain ⟨c', rfl⟩ := hc
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_mapDomain]
    refine congrArg (fun φ => Finsupp.linearCombination ℤ φ c') (funext fun τ => (hη _ ?_).symm)
    exact fun t => (toMap τ t).2
  -- functionals in coordinates
  let θ : (Fin (2 * g) → ℤ) → Additive (FundamentalGroup S x) →+ ℤ := fun G =>
    ((dotProductBilin ℤ ℤ G).toAddMonoidHom.comp E.toAddMonoidHom).comp
      (MonoidHom.toAdditive Abelianization.of)
  have hθ : ∀ G p, θ G (Additive.ofMul p) = G ⬝ᵥ E (Additive.ofMul (Abelianization.of p)) :=
    fun _ _ => rfl
  obtain ⟨F, hF⟩ : ∃ F, ∀ p, loopHom x f p = θ F p := by
    let φ : Additive (Abelianization (FundamentalGroup S x)) →+ ℤ := MonoidHom.toAdditiveLeft
      (Abelianization.lift (AddMonoidHom.toMultiplicativeRight (loopHom x f)))
    refine ⟨fun j => φ (E.symm (Pi.single j 1)), fun p => ?_⟩
    have h1 : ∀ y, φ (E.symm y) = ∑ j, φ (E.symm (Pi.single j 1)) * y j := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_zsmul, smul_eq_mul, mul_comm]
    refine Eq.trans ?_ (h1 (E (Additive.ofMul (Abelianization.of p.toMul))))
    rw [AddEquiv.symm_apply_apply]
    rfl
  obtain ⟨m, G, G', hm, hmF, hG, hG'⟩ := exists_zsmul_eq_add
    (fun i => E (Additive.ofMul (Abelianization.of (pa i))))
    (fun i => E (Additive.ofMul (Abelianization.of (pb i)))) F fun r s hrs => by
      have hrs' : ∑ i, r i • Additive.ofMul (Abelianization.of (pa i)) +
          ∑ i, s i • Additive.ofMul (Abelianization.of (pb i)) = 0 := E.injective (by
        rw [map_zero, map_add, map_sum, map_sum, ← hrs]
        simp only [map_zsmul])
      obtain ⟨w, hw⟩ := exists_boundary_eq_sum_loopChain Finset.univ (Sum.elim r s) (Sum.elim a b)
        (Sum.elim pa pb) (by rintro (i | i) -; exacts [hpa i, hpb i])
        ((Fintype.sum_sum_type _).trans hrs')
      rw [Fintype.sum_sum_type] at hw
      obtain ⟨u, hu, hud⟩ := exists_boundary_eq_sum_of_discs (γ := fun i => ι.comp (a i)) hA r
      obtain ⟨v, hv, hvd⟩ := exists_boundary_eq_sum_of_discs (γ := fun i => ι.comp (b i)) hB s
      have h1 := h0 r s w u hu v hv (fun y => by
        have h5 := congrArg (Bruschlinsky.loopPairing x y) hrs'
        rw [map_add, map_sum, map_sum, map_zero] at h5
        simpa only [map_zsmul, smul_eq_mul, loopPairing_eq_degree (hpa _),
          loopPairing_eq_degree (hpb _)] using h5) hw hud hvd
      have h2 : singularChainBoundary N 2 (singularChainPush 2 ι w) =
          singularChainBoundary N 2 u + singularChainBoundary N 2 v := by
        rw [singularChainBoundary_singularChainPush, hw, map_add, hud, hvd, map_sum, map_sum]
        simp only [map_zsmul, hpush, Sum.elim_inl, Sum.elim_inr]
      rw [map_sub, map_add, hprim _ _ hη₂ _ (hSι w),
        hprim _ _ hη₁ u hu, hprim _ _ hη₂ v hv, h2, map_add] at h1
      have h3 : ∀ η : singularCochain N ℤ 1, Finsupp.linearCombination ℤ η
          (singularChainBoundary N 2 u) =
            ∑ i, r i * singularCochainMap ℤ ℤ 1 ι η (ofPath (circleLoop (a i))) := fun η => by
        rw [hud, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, ← hpush, linearCombination_singularChainPush, loopChain_eq_single,
          Finsupp.linearCombination_single, one_smul, smul_eq_mul]
        rfl
      have h4 : ∀ i, F ⬝ᵥ E (Additive.ofMul (Abelianization.of (pa i))) =
          singularCochainMap ℤ ℤ 1 ι η₁ (ofPath (circleLoop (a i))) -
            singularCochainMap ℤ ℤ 1 ι η₂ (ofPath (circleLoop (a i))) := fun i => by
        rw [← hθ, ← hF, ← map_circleLoop f (hpa i)]
        exact congrFun (map_sub (singularCochainMap ℤ ℤ 1 ι) η₁ η₂) _
      rw [dotProduct_sum]
      simp only [dotProduct_smul, h4, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← h3]
      linarith
  obtain ⟨Y, hY, hYv⟩ := exists_cocycle_of_handlebody hι hι₁ e₁ (fun x => by
    rw [hr, mem_inter_iff, and_iff_right x.2, he₁]) hS a hA va hva x (θ G) pa hpa hG
  obtain ⟨Y', hY', hYv'⟩ := exists_cocycle_of_handlebody hι hι₂ e₂ (fun x => by
    rw [hr, mem_inter_iff, and_iff_left x.2, he₂]) hS b hB vb hvb x (θ G') pb hpb hG'
  let ε : S ≃ₜ ↥(H₁ ∩ H₂) := hι.toHomeomorph.trans (.setCongr hr)
  have : PathConnectedSpace ↥(H₁ ∩ H₂) := ε.surjective.pathConnectedSpace ε.continuous
  refine ⟨m, hm, mem_singularCoboundaries_of_splitting h (ε x) (η₁ := m • η₁ - Y)
    (η₂ := m • η₂ + Y') (by rw [map_smul, hβ, smul_zero]) (fun ρ hρ => ?_) (fun ρ hρ => ?_)
    fun γ => ?_⟩
  · rw [map_sub, map_smul, Pi.sub_apply, hY ρ hρ, sub_zero, Pi.smul_apply, hη₁ ρ hρ]
    rfl
  · rw [map_add, map_smul, Pi.add_apply, hY' ρ hρ, add_zero, Pi.smul_apply, hη₂ ρ hρ]
    rfl
  · let γ' : Path x x := (γ.map ε.symm.continuous).cast (ε.symm_apply_apply x).symm
      (ε.symm_apply_apply x).symm
    have hγ : ∀ η : singularCochain N ℤ 1, η (ofPath (γ.map continuous_subtype_val)) =
        singularCochainMap ℤ ℤ 1 ι η (ofPath γ') := fun η => by
      rw [singularCochainMap_apply, toSSet_map_ofPath]
      refine congrArg η (ext_toMap fun t => ?_)
      rw [toMap_ofPath, toMap_ofPath]
      exact congrArg Subtype.val (ε.apply_symm_apply _).symm
    have h1 := hF (Additive.ofMul (fromPath (Path.Homotopic.Quotient.mk γ')))
    have h2 : m * (singularCochainMap ℤ ℤ 1 ι η₁ (ofPath γ') -
        singularCochainMap ℤ ℤ 1 ι η₂ (ofPath γ')) =
          singularCochainMap ℤ ℤ 1 ι Y (ofPath γ') + singularCochainMap ℤ ℤ 1 ι Y' (ofPath γ') := by
      rw [hYv, hYv', hθ, hθ, ← add_dotProduct, ← hmF, smul_dotProduct, ← hθ, ← h1, loopHom_apply]
      exact congrArg (m * ·) (congrFun (map_sub (singularCochainMap ℤ ℤ 1 ι) η₁ η₂) _).symm
    simp only [hγ, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith

end FloerTheory.CobordismDegree

end
