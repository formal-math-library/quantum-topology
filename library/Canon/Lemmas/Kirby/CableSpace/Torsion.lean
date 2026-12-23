/-
The torsion of the exterior of a cable from that of the exterior of the link.
-/
import Canon.Lemmas.CWComplex.PieceModels
import Canon.Lemmas.Kirby.CableSpace.Piece

/-!
# The torsion of the exterior of a cable

A covering with commutative group of the exterior of the cable of `a i` copies of each component
of a link has, from a based model over the exterior of the link, a based model whose torsion is
that one times `± ∏ (φ z_i - 1) ^ (a i - 1)`, `z_i` the monodromy of the parallel of the `i`-th
component: the cable spaces are glued to the exterior along collars of the tori one at a time.

## Main results

* `Knot.Tube.exists_cableExteriorModel`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Set Metric ChainComplex

universe u

namespace Knot.Tube

/-- A part of a subspace as a subspace of the whole space. -/
theorem exists_homeomorph_preimage_val {M : Type*} [TopologicalSpace M] {E S : Set M}
    (hS : S ⊆ E) :
    ∃ e : ↥(Subtype.val ⁻¹' S : Set ↥E) ≃ₜ ↥S, ∀ x, (e x : M) = x.1 :=
  ⟨{ toFun := fun x => ⟨x.1, x.2⟩
     invFun := fun x => ⟨⟨x, hS x.2⟩, x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

variable {M F G : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace F] [CommGroup G] [MulAction G F] [ContinuousConstSMul G F] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **The torsion of the exterior of a cable.**  `z i` is the monodromy of the parallel of the
`i`-th component, and a based model over the exterior of the link gives one of the exterior of
the cable with torsion `± ∏ (φ z_i - 1) ^ (a i - 1)` times its. -/
theorem exists_cableExteriorModel (T : Tube L) (a : Fin n → ℕ)
    {q : F → ↥(T.cableTube a).exterior} (hq : IsQuotientCoveringMap q G) :
    letI := hq.mulActionPreimage (Subtype.val ⁻¹' T.exterior)
    haveI := hq.continuousConstSMul_preimage (Subtype.val ⁻¹' T.exterior)
    ∀ {Q : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      {g₁ : Q ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ
        ↥(q ⁻¹' (Subtype.val ⁻¹' T.exterior)) G}
      (_ : InjectiveOnHomology g₁) (_ : SurjectiveOnHomology g₁) {N₁ : ℕ → ℕ}
      (b : ∀ j, Module.Basis (Fin (N₁ j)) (MonoidAlgebra ℤ G) (Q.X j))
      (m : ℕ) (_ : ∀ j, m < j → N₁ j = 0),
    ∃ z : Fin n → G, (∀ i, ∃ Λ : C(ℝ, F),
        (∀ x, (q (Λ x) : M) = T i (2 * Real.pi * x, 1)) ∧ ∀ x, Λ (x + 1) = z i • Λ x) ∧
      ∃ (N : ℕ → ℕ) (m' : ℕ) (U : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (d : ∀ j, Module.Basis (Fin (N j)) (MonoidAlgebra ℤ G) (U.X j))
        (g : U ⟶ Topology.RelCWComplex.equivariantSingularComplex ℤ F G),
        InjectiveOnHomology g ∧ SurjectiveOnHomology g ∧ (∀ j, m' < j → N j = 0) ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          (∀ i, φ (MonoidAlgebra.of ℤ G (z i)) ≠ 1) →
          ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ U)
              (fun j => ExtendScalars.basis φ (d j)) = ((ε : ℤ) : K) *
            (∏ i, (φ (MonoidAlgebra.of ℤ G (z i)) - 1) ^ ((a i : ℤ) - 1)) *
              Torsion.acyclicTorsion (ExtendScalars.complex φ Q)
                (fun j => ExtendScalars.basis φ (b j)) := by
  have := L.t2Space
  let S : Set ↥(T.cableTube a).exterior := Subtype.val ⁻¹' T.exterior
  let B : Fin n → Set ↥(T.cableTube a).exterior := fun i =>
    Subtype.val ⁻¹' (T i '' (univ ×ˢ cableDisc (a i)))
  let _ := hq.mulActionPreimage S
  let _ := fun i => hq.mulActionPreimage (B i)
  let _ := fun i => hq.mulActionPreimage (S ∩ B i)
  have := hq.continuousConstSMul_preimage S
  have := fun i => hq.continuousConstSMul_preimage (B i)
  have := fun i => hq.continuousConstSMul_preimage (S ∩ B i)
  intro Q g₁ hi₁ hs₁ N₁ b m hm
  have hsub : ∀ i, T i '' (univ ×ˢ cableDisc (a i)) ⊆ (T.cableTube a).exterior := fun i x hx =>
    T.exterior_cableTube a ▸ Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  have hdis : Pairwise (Function.onFun Disjoint B) := fun i j h =>
    (T.disjoint_image h _ _).preimage _
  have hcov : ∀ x, x ∈ interior S ∨ ∃ i, x ∈ interior (B i) := fun x => by
    by_cases hx : (x : M) ∈ T.closedTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hxe⟩ := mem_iUnion.1 hx
      refine Or.inr ⟨i, mem_interior.2 ⟨Subtype.val ⁻¹' (T i '' (univ ×ˢ ball (0 : ℂ) 2)),
        fun y hy => ?_,
        (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val,
        (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw])⟩,
        hxe⟩⟩
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, hye⟩ := hy
      have hyX : (y : M) ∈ T.exterior ∪ ⋃ i, T i '' (univ ×ˢ cableDisc (a i)) :=
        T.exterior_cableTube a ▸ y.2
      refine ⟨(s, v), ⟨mem_univ _, ?_⟩, hye⟩
      rcases hyX with h | h
      · rw [← hye] at h
        exact mem_cableDisc_of_one_le (T.apply_mem_exterior_iff.1 h) (mem_ball_zero_iff.1 hv).le
      · obtain ⟨j, ⟨s', v'⟩, ⟨-, hv'⟩, he⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl, -⟩ := T.injective (he.trans hye.symm)
        exact hv'
    · exact Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' T.closedTubeᶜ,
        fun y hy h => hy (T.closedTube_eq ▸ Or.inl h),
        T.isCompact_closedTube.isClosed.isOpen_compl.preimage continuous_subtype_val, hx⟩)
  have hW : ∀ i, S ∩ B i = Subtype.val ⁻¹' (T i '' (univ ×ˢ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2})) :=
    fun i => (congrArg (fun W : Set M => (Subtype.val ⁻¹' W : Set ↥(T.cableTube a).exterior))
      (T.exterior_inter_piece a i) :)
  have hsubW : ∀ i, T i '' (univ ×ˢ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}) ⊆ (T.cableTube a).exterior :=
    fun i x hx => hsub i ((T.exterior_inter_piece a i).ge hx).2
  choose v hv using fun i => exists_homeomorph_preimage_val (hsub i)
  choose v' hv' using fun i => exists_homeomorph_preimage_val (hsubW i)
  choose e he using fun i => T.exists_homeomorph_piece i (cableDisc (a i))
  choose e₀ he₀ using fun i => T.exists_homeomorph_collar i
  choose z hz N₂ R b₂ g₂ hi₂ hs₂ hm₂ hτ₂ using fun i =>
    exists_cableDiscPiece (hq.restrictPreimage (B i)) ((v i).trans (e i))
  have : ContractibleSpace ↥(Icc (1 : ℝ) 2) :=
    (convex_Icc (1 : ℝ) 2).contractibleSpace ⟨1, by norm_num⟩
  have : LocallyPathConnectedSpace ↥(Icc (1 : ℝ) 2) :=
    (convex_Icc (1 : ℝ) 2).locallyPathConnectedSpace
  let D := ULift.{u} ↥(Icc (1 : ℝ) 2)
  have : ContractibleSpace D := Homeomorph.ulift.contractibleSpace
  have : LocallyPathConnectedSpace D :=
    Homeomorph.ulift.isOpenEmbedding.locallyPathConnectedSpace
  let f : ∀ i, ↥(S ∩ B i) ≃ₜ (UnitAddCircle × UnitAddCircle) × D := fun i =>
    (((Homeomorph.setCongr (hW i)).trans (v' i)).trans (e₀ i)).trans
      ((Homeomorph.refl _).prodCongr Homeomorph.ulift.symm)
  choose s t Λ' hΛ' hs' _ht P c g₀ hi₀ hs₀ hτ₀ using fun i =>
    Topology.RelCWComplex.exists_torusPiece (hq.restrictPreimage (S ∩ B i)) (f i)
  -- the parallels
  have h1 : ∀ i, (1 : ℂ) ∈ cableDisc (a i) := fun i =>
    mem_cableDisc_of_one_le (by simp) (by norm_num)
  choose Λ hΛ hΛz using fun i => hz i ⟨1, h1 i⟩
  have hval : ∀ i x, ((q (Λ i x).1 : ↥(T.cableTube a).exterior) : M) =
      T i (2 * Real.pi * x, 1) := fun i x => by
    have h := congrArg (e i).symm (hΛ i x)
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h
    refine ((hv i _).symm.trans (congrArg Subtype.val h)).trans ?_
    exact he i x ⟨1, h1 i⟩
  have hsz : ∀ i, s i = z i := fun i => by
    let d : D := ⟨⟨1, by norm_num⟩⟩
    let C' : C(ℝ, F) := ⟨fun x => (Λ' i ((x, 0), d)).1, by fun_prop⟩
    have hval' : ∀ x, ((q (C' x) : ↥(T.cableTube a).exterior) : M) =
        T i (2 * Real.pi * x, 1) := fun x => by
      have h := congrArg (f i).symm (hΛ' i x 0 d)
      rw [Homeomorph.symm_apply_apply] at h
      have h2 := congrArg (fun y : ↥(S ∩ B i) => ((y : ↥(T.cableTube a).exterior) : M)) h
      refine h2.trans ?_
      have hsymm : ((((f i).symm (((x : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)), d) :
          ↥(S ∩ B i)) : ↥(T.cableTube a).exterior) : M) =
          (v' i ((v' i).symm ((e₀ i).symm (((x : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)),
            d.down))) : M) := (hv' i _).symm.trans rfl
      rw [hsymm, Homeomorph.apply_symm_apply, he₀]
      simp [d]
    refine hq.monodromy_eq_of_homotopy ⟨fun p => q (C' p.2),
      hq.isCoveringMap.continuous.comp (by fun_prop)⟩ (fun _ x => ?_) (L := C')
      (L' := ⟨fun x => (Λ i x).1, by fun_prop⟩) (fun _ => rfl) (fun x => ?_)
      (fun x => Subtype.ext ((hval i x).trans (hval' x).symm))
      (fun x => congrArg Subtype.val (hΛz i x))
    · simp only [C', ContinuousMap.coe_mk]
      rw [show x + 1 = 1 + x from add_comm _ _, hs' i x 0 d]
      exact hq.map_smul _
    · show (Λ' i ((x + 1, 0), d)).1 = s i • (Λ' i ((x, 0), d)).1
      rw [show x + 1 = 1 + x from add_comm _ _, hs' i x 0 d]
      rfl
  refine ⟨z, fun i => ⟨⟨fun x => (Λ i x).1, by fun_prop⟩, hval i,
    fun x => congrArg Subtype.val (hΛz i x)⟩, ?_⟩
  set m₀ := max (max m 2) (∑ i, a i + 1)
  have hm₂' : ∀ i j, m₀ < j → N₂ i j = 0 := fun i j hj => hm₂ i j (by
    have := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega)
  obtain ⟨N, m', U, d, g, hgi, hgs, hm', hτ⟩ := hq.exists_model_of_finset_union S B hdis hcov
    hi₁ hs₁ hi₂ hs₂ hi₀ hs₀ b b₂ c m₀ (fun j hj => hm j (by omega)) hm₂'
    (fun _ j hj => Nat.choose_eq_zero_of_lt (by omega))
  refine ⟨N, m', U, d, g, hgi, hgs, hm', fun {K} _ φ hφ => ?_⟩
  have hP : ∀ i, Torsion.acyclicTorsion (ExtendScalars.complex φ (P i))
      (fun j => ExtendScalars.basis φ (c i j)) = -1 := fun i =>
    hτ₀ i φ (Or.inl (hsz i ▸ hφ i))
  obtain ⟨ε, hε⟩ := hτ φ (fun i => by rw [hP i]; exact neg_ne_zero.2 one_ne_zero)
  choose δ hδ using fun i => hτ₂ i φ (hφ i)
  refine ⟨ε * ∏ i, (-δ i), hε.trans ?_⟩
  simp only [hP, hδ, inv_neg, inv_one, mul_neg, mul_one, Units.val_mul, Units.coe_prod,
    Units.val_neg, Int.cast_mul, Int.cast_prod, Int.cast_neg]
  rw [Finset.prod_congr rfl (fun i _ => (neg_mul ((δ i : ℤ) : K) _).symm),
    Finset.prod_mul_distrib]
  ring

end Knot.Tube
