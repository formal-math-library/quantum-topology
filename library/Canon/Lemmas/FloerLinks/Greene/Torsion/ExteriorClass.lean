/-
The torsion of the exterior of a closed braid along any surjective class.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Piece
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Meridian
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Knot.ExteriorTriangulation
import Canon.Lemmas.FloerLinks.Greene.Torsion.Presentation

/-!
# The torsion of a closed braid exterior along a surjective class

Along a class with coprime values `a i` on the meridians, none needing to be `1`, the torsion `τ`
satisfies `τ (t ^ a_q - 1) = A_qq` up to a unit of `ℤ[t, t⁻¹]`, for each slot `q` and the
principal cofactor `A_qq` of the free differentials of the Artin relators.

* `FloerLinks.Greene.exists_unit_acyclicTorsion_exterior_of_class`: for cellular chains.
* `FloerLinks.Greene.exists_isModelTorsion_exterior_of_class`: for coverings.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Topology Alexander

namespace FloerLinks.Greene

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Transport along an equation of base points sends the class of a loop to that of the loop. -/
private theorem fundamentalGroupMulEquivOfPath_refl_cast {X : Type*} [TopologicalSpace X]
    {x y : X} (h : y = x) (γ : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast rfl h)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.cast h h)) := by
  subst h
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _

/-- **The torsion along a surjective class, on cellular chains.** -/
theorem exists_unit_acyclicTorsion_exterior_of_class (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    [CWComplex (Set.univ : Set ↥N.exterior)] [CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {G : Type} [Group G] [MulAction G E]
    {p : E → ↥N.exterior} (hp : IsQuotientCoveringMap p G) (ψ : G →* Multiplicative ℤ)
    (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k)
    (ha : ∃ z : Fin n → ℤ, ∑ k, z k * a (lab k) = 1) (q : Fin n)
    (hψ : ∀ (e : E) (g : G) (γ : Path (p e) (p e)) (c : Path e (g • e)),
      (∀ t, p (c t) = γ t) → ∀ i, L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (p e)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) →
      ψ g = Multiplicative.ofAdd (a i)) :
    haveI := hp.toContinuousConstSMul
    ∀ {k : ℕ → ℕ}, (∀ i, k i = Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i)) →
      ∀ (d : ∀ i, Module.Basis (Fin (k i)) ℤ[T;T⁻¹] ((ExtendScalars.complex (groupRingHom ψ)
          (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
            fun g _ => hp.map_smul g)).X i))
        {F : Type} [Field F] (ι : ℤ[T;T⁻¹] →+* F), Function.Injective ι →
        ∃ u : ℤ[T;T⁻¹]ˣ, Torsion.acyclicTorsion (ExtendScalars.complex ι
            (ExtendScalars.complex (groupRingHom ψ)
              (RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
                fun g _ => hp.map_smul g)))
            (fun i => ExtendScalars.basis ι (d i)) *
          (ι (T (a (lab q))) - 1) =
          ι u * ι ((multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) := by
  have := hp.toContinuousConstSMul
  intro k hcard d F _ ι hι
  have hfin : ∀ i, _root_.Finite (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) :=
    fun i => RelCWComplex.FiniteType.finite_cell i
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    obtain ⟨⟨i, -⟩, -⟩ := List.exists_mem_of_ne_nil w hw
    exact ⟨n - 1, by have := i.isLt; omega⟩
  -- the infinite cyclic covering and its monodromy on the generators
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨P, hP⟩ := hL.exists_mulEquiv_presentedGroup_isMeridian hw (N.exteriorInclusion (p e₀))
  let η : FundamentalGroup ↥N.exterior (p e₀) ≃*
      FundamentalGroup ↥L.toSphere.complement (N.exteriorInclusion (p e₀)) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv (p e₀)
  have hη : ∀ g, η g = FundamentalGroup.map N.exteriorInclusion (p e₀) g := fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  have hgen : ∀ k, ∃ (γ : Path (p e₀) (p e₀)),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        (η.symm (P (PresentedGroup.of k)))⁻¹ ∧
      ∃ (g : G) (c : Path e₀ (g • e₀)), (∀ t, p (c t) = γ t) ∧
        ψ g = Multiplicative.ofAdd (a (lab k)) := fun k => by
    obtain ⟨γ, hγ'⟩ : ∃ γ : Path (p e₀) (p e₀),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
          (η.symm (P (PresentedGroup.of k)))⁻¹ := by
      induction (η.symm (P (PresentedGroup.of k)))⁻¹ using Quotient.inductionOn with
      | _ γ => exact ⟨γ, rfl⟩
    refine ⟨γ, hγ', exists_path_lift_meridian hp ψ (lab k) _
      (fun e g δ c hc hm => hψ e g δ c hc _ hm) e₀ rfl γ ?_⟩
    rw [hγ', ← hη, map_inv, MulEquiv.apply_symm_apply]
    exact hP (lab k) k (hlab k)
  have hψs : Function.Surjective ψ := by
    choose γ _ g c _ hg using hgen
    obtain ⟨z, hz⟩ := ha
    obtain ⟨x, hx⟩ : (Multiplicative.ofAdd 1) ∈ ψ.range := by
      have h : ∏ j, (Multiplicative.ofAdd (a (lab j))) ^ z j ∈ ψ.range :=
        prod_mem fun j _ => ψ.range.zpow_mem ⟨g j, hg j⟩ _
      rwa [show (∏ j, (Multiplicative.ofAdd (a (lab j))) ^ z j) = Multiplicative.ofAdd 1 from
        Multiplicative.toAdd.injective (by simpa [toAdd_prod] using hz)] at h
    intro y
    refine ⟨x ^ Multiplicative.toAdd y, ?_⟩
    rw [map_zpow, hx, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  obtain ⟨Y, tY, aY, r, π, hq, hqr, hr, hrsurj⟩ := hp.exists_quotient_of_surjective ψ hψs
  have := hq.toContinuousConstSMul
  have : PathConnectedSpace Y := hrsurj.pathConnectedSpace r.continuous
  let addY : AddAction ℤ Y :=
    { vadd := fun n y => Multiplicative.ofAdd n • y
      zero_vadd := fun y => one_smul (Multiplicative ℤ) y
      add_vadd := fun m n y => mul_smul (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) y }
  have hq' : IsAddQuotientCoveringMap π ℤ := hq.toAdditive_int
  have hmon : ∀ x (z : ℤ) (hx : π (r e₀) = x) (γ : Path x x) (g : G) (c : Path e₀ (g • e₀)),
      (∀ t, p (c t) = γ t) → ψ g = Multiplicative.ofAdd z →
      Hurewicz.monodromyInt hq' (r e₀) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.cast hx hx))) = Multiplicative.ofAdd z := by
    intro x z hx γ g c hc hg
    refine Hurewicz.monodromyInt_fromPath_of_lift hq' (r e₀) _ z
      ((c.map r.continuous).cast rfl ?_) fun t => ?_
    · rw [hr, hg]
      rfl
    · change π (r (c t)) = γ t
      rw [hqr, hc]
  -- the group of the exterior at the base point of the cyclic covering
  let e₁ : PresentedGroup (Set.range (Braid.artinRelator w)) ≃*
      FundamentalGroup ↥N.exterior (π (r e₀)) :=
    (P.trans η.symm).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl (p e₀)).cast rfl (hqr e₀)))
  have hφ : ∀ k, (Hurewicz.monodromyInt hq' (r e₀))⁻¹ (e₁ (PresentedGroup.of k)) =
      Multiplicative.ofAdd (a (lab k)) := fun k => by
    obtain ⟨γ, hγ, g, c, hc, hg⟩ := hgen k
    rw [MonoidHom.inv_apply, ← map_inv, ← hmon _ _ (hqr e₀) γ g c hc hg]
    congr 1
    have h : e₁ (PresentedGroup.of k)⁻¹ = FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((Path.refl (p e₀)).cast rfl (hqr e₀))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [hγ, map_inv, map_inv]
      rfl
    rw [← map_inv, h]
    exact fundamentalGroupMulEquivOfPath_refl_cast (hqr e₀) γ
  -- the homology over the Laurent polynomials
  obtain ⟨Φ₀, hΦ₀⟩ :=
    CWComplex.exists_addEquiv_singularHomology_of_cyclicQuotient hp hq ψ r hqr hr 0
  obtain ⟨Φ₁, hΦ₁⟩ :=
    CWComplex.exists_addEquiv_singularHomology_of_cyclicQuotient hp hq ψ r hqr hr 1
  obtain ⟨g₁⟩ := nonempty_linearEquiv_module_of_homology_one hq' (r e₀) Φ₁ hΦ₁
  obtain ⟨M, hM, ⟨iso⟩⟩ := exists_square_presentation_artinRelator_of_surjective w e₁
    (Hurewicz.monodromyInt hq' (r e₀))⁻¹
    (surjective_inv (Hurewicz.monodromyInt_surjective hq' (r e₀))) q
  have hχ : ((Hurewicz.monodromyInt hq' (r e₀))⁻¹).comp (e₁.toMonoidHom.comp
      (PresentedGroup.mk (Set.range (Braid.artinRelator w)))) =
      FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)) :=
    FreeGroup.ext_hom _ _ fun s => by
      rw [FreeGroup.lift_apply_of]
      exact hφ s
  rw [hχ, hφ q, toAdd_ofAdd] at hM
  -- the top differential splits
  have : CompactSpace ↥N.exterior := isCompact_iff_compactSpace.1 N.isCompact_exterior
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    N.isTopologicalManifold_exterior
  have hbd : ((𝓡∂ (2 + 1)).boundary ↥N.exterior).Nonempty := by
    obtain ⟨c, -⟩ := (hL.1 0).exists
    obtain ⟨T⟩ := N.nonempty_homeomorph_boundary_exterior_tori
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact ⟨_, (T (c, (1, 1))).2⟩
  obtain ⟨S, hS⟩ := CWComplex.exists_leftInverse_extendScalars_d_top hbd hp ψ hψs
  -- the cells
  have hk : ∀ i, 3 < i → k i = 0 := fun i hi => by
    have := CWComplex.isEmpty_cell_of_lt_of_chartedSpace_halfSpace (X := ↥N.exterior) (d := 3) i hi
    rw [hcard, Nat.card_of_isEmpty]
  have hχ : k 0 + k 2 = k 1 + k 3 := by
    have h := N.finsum_neg_one_pow_card_cell_exterior
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 4) _ fun i hi => ?_] at h
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← hcard] at h
      omega
    · simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h'
      exact hi (by simp [← hcard, hk i (by omega)])
  obtain ⟨u, hu⟩ := Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div_of_leftInverse
    ι _ d hι hk hχ (T 1 - 1)
    TwistedAlexanderB.T_one_sub_one_ne_zero M
    (nonempty_linearEquiv_quotient_of_homology_zero _ Φ₀ hΦ₀) ⟨g₁.trans iso⟩ S hS
  have hT : ι (T 1 - 1) ≠ 0 := (map_ne_zero_iff ι hι).2
    TwistedAlexanderB.T_one_sub_one_ne_zero
  have hM' := congrArg ι hM
  rw [map_mul, map_mul, map_sub ι (T (a (lab q))), map_one] at hM'
  refine ⟨u, ?_⟩
  rw [hu, div_mul_eq_mul_div, mul_assoc, hM', ← mul_assoc, mul_right_comm,
    mul_div_cancel_right₀ _ hT]

/-- **The torsion of a covering of the exterior along a surjective class**: one value, of which
each slot gives a formula. -/
theorem exists_isModelTorsion_exterior_of_class [NeZero m] (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    {A F G : Type} [TopologicalSpace A] [TopologicalSpace F] [PathConnectedSpace F] [CommGroup G]
    [MulAction G F] [ContinuousConstSMul G F] {π : F → A} (hπ : IsQuotientCoveringMap π G)
    (h : A ≃ₜ ↥N.exterior) (ψ : G →* Multiplicative ℤ) (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k)
    (ha : ∃ z : Fin n → ℤ, ∑ k, z k * a (lab k) = 1)
    (hψ : ∀ i, ∃ (e : F) (g : G) (γ : Path (h (π e)) (h (π e))) (c : Path e (g • e)),
      (∀ t, h (π (c t)) = γ t) ∧ L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (h (π e))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
      ψ g = Multiplicative.ofAdd (a i))
    {K : Type} [Field K] (ι : ℤ[T;T⁻¹] →+* K) (hι : Function.Injective ι) :
    ∃ τ : K, RelCWComplex.IsModelTorsion F (ι.comp (groupRingHom ψ)) τ ∧
      ∀ q, ∃ u : ℤ[T;T⁻¹]ˣ, τ * (ι (T (a (lab q))) - 1) =
        ι u * ι ((multiMatrix (Braid.artinRelator w)
          (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) := by
  obtain ⟨_, _⟩ := N.exists_finite_cwComplex_exterior
  have hp : IsQuotientCoveringMap (h ∘ π) G := hπ.homeomorph_comp h
  obtain ⟨fam⟩ := CWComplex.FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨g, hgi, hgs⟩ := RelCWComplex.exists_chainMap_equivariantSingularComplex ℤ hp fam
  choose B _ using fun i => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp fam i
  have hfin : ∀ i, _root_.Finite (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) :=
    fun i => RelCWComplex.FiniteType.finite_cell i
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set ↥N.exterior)) (D := ∅))
  let b := fun i => (B i).reindex (Finite.equivFin _)
  have hk : ∀ i, M < i → Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) = 0 :=
    fun i hi => by
      have := hM i hi.le
      exact Nat.card_of_isEmpty
  refine ⟨_, ⟨_, _, b, g, 1, hgi, hgs, ⟨M, hk⟩, by rw [Units.val_one, Int.cast_one, one_mul]⟩,
    fun q => ?_⟩
  obtain ⟨u, hu⟩ := exists_unit_acyclicTorsion_exterior_of_class hw hL N hp ψ a hlab ha q
    (fun e g γ c hc i hm => N.forall_meridian_translation hπ h ψ _ hψ e g γ c hc i hm)
    (fun _ => rfl) (fun i => ExtendScalars.basis (groupRingHom ψ) (b i)) ι hι
  refine ⟨u, Eq.trans (congrArg (· * _) ?_) hu⟩
  exact ExtendScalars.acyclicTorsion_complex_comp (groupRingHom ψ) ι _
    (fun i => ExtendScalars.basis _ (b i)) (fun i => ExtendScalars.basis _ (b i))
    (fun i j => b i j) (fun i j => ExtendScalars.basis_apply _ (b i) j)
    (fun i j => ExtendScalars.basis_apply _ (b i) j) M hk

end FloerLinks.Greene
