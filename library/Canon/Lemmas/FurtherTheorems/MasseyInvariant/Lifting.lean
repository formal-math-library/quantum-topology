/-
Labels of singular edges that lift the classes of loops to a group with the same nilpotent quotient.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupTheory.LieClassUnique
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.EdgeLabel
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# The homomorphism from second homology to a piece of the lower central series

Let `p : F → π₁(M, x)` induce an isomorphism `F / Γ_{k+1} F ≅ π₁ / Γ_{k+1} π₁`.  The edges of `M`
have labels in `F` that lift the classes of the loops modulo `Γ_{k+1}` and have defects in
`Γ_{k+1} F`.  The classes of the defects modulo `Γ_{k+2} F` give a homomorphism from `H₂(M; ℤ)`,
which does not depend on the labels.

## Main results

* `FurtherTheorems.EdgeLabel.exists_isLifting`: the labels.
* `FurtherTheorems.EdgeLabel.exists_classHom`: the homomorphism on homology.
-/

open CategoryTheory Simplicial AlgebraicTopology Hurewicz

namespace FurtherTheorems.EdgeLabel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k : ℕ} {ℓ ℓ' : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}

variable (p k ℓ) in
/-- The labels lift the classes of loops modulo a term of the lower central series, and their
defects lie in that term. -/
def IsLifting : Prop :=
  (∀ γ : Path x x, (QuotientGroup.mk (p (ℓ (pathSimplex γ))) :
      FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
    QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
  ∀ τ, ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 τ) * ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 τ) *
    (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 τ))⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k

/-- Labels exist. -/
theorem exists_isLifting [PathConnectedSpace M]
    (hp : Function.Bijective
      (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃ ℓ, IsLifting p k ℓ := by
  have hs : ∀ g : FundamentalGroup M x, ∃ f : F, (QuotientGroup.mk (p f) :
      FundamentalGroup M x ⧸ (⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) =
        QuotientGroup.mk g := fun g => by
    obtain ⟨y, hy⟩ := hp.2 (QuotientGroup.mk g)
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨f, hy⟩
  choose s hs using hs
  let u := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x))
  refine ⟨fun σ => s u * s (conjLoopClass x (simplexPath σ)) * (s u)⁻¹, fun γ => ?_, fun τ => ?_⟩
  · rw [map_mul, map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hs, hs, conjLoopClass_congr x _ _ (simplexPath_pathSimplex_apply γ), conjLoopClass_loop,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    simp only [u]
    group
  · rw [← QuotientGroup.eq_one_iff]
    apply hp.1
    rw [map_one, QuotientGroup.map_mk]
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs]
    rw [conjLoopClass_triangle, QuotientGroup.mk_mul]
    group

/-- The piece of a lower central series is commutative. -/
theorem piece_add_comm (n : ℕ) (a b : Additive (Group.lowerCentralPiece F n)) : a + b = b + a :=
  Subtype.ext (Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center n b.2) a.1)

/-- A function to a piece extends to a homomorphism of the free abelian group. -/
theorem exists_hom_of_mem {n : ℕ} {S : Type}
    {c : S → F ⧸ (⊤ : Subgroup F).lowerCentralSeries (n + 1)}
    (hc : ∀ σ, c σ ∈ Group.lowerCentralPiece F n) :
    ∃ K : (S →₀ ℤ) →+ Additive (Group.lowerCentralPiece F n),
      ∀ σ, (K (Finsupp.single σ 1)).toMul.1 = c σ := by
  let _ : AddCommGroup (Additive (Group.lowerCentralPiece F n)) :=
    { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F n))) with
      add_comm := piece_add_comm n }
  refine ⟨Finsupp.liftAddHom fun σ => (zmultiplesHom (Additive (Group.lowerCentralPiece F n))
    (Additive.ofMul ⟨c σ, hc σ⟩)), fun σ => ?_⟩
  have h : Finsupp.liftAddHom (fun σ => (zmultiplesHom (Additive (Group.lowerCentralPiece F n))
    (Additive.ofMul ⟨c σ, hc σ⟩))) (Finsupp.single σ 1) = Additive.ofMul ⟨c σ, hc σ⟩ := by
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  exact congrArg (fun a => a.toMul.1) h

/-- The boundary of a singular simplex. -/
theorem boundary_single (m : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m + 1⦌) :
    singularChainBoundary M (m + 1) (Finsupp.single σ 1) = ∑ i : Fin (m + 2),
      (-1 : ℤ) ^ (i : ℕ) • Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) (1 : ℤ) := by
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Homomorphisms of the singular chains that agree on the simplices are equal. -/
theorem chainHom_ext {S A : Type} [AddGroup A] {f g : (S →₀ ℤ) →+ A}
    (h : ∀ σ, f (Finsupp.single σ 1) = g (Finsupp.single σ 1)) : f = g := by
  refine Finsupp.addHom_ext fun σ n => ?_
  rw [show (Finsupp.single σ n : S →₀ ℤ) = n • Finsupp.single σ 1 by simp, map_zsmul, map_zsmul, h]

/-- The defects vanish on boundaries. -/
theorem IsLifting.apply_boundary (hℓ : IsLifting p k ℓ)
    {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) (c : singularChain M 3) :
    K (singularChainBoundary M 3 c) = 0 := by
  suffices h : K.comp (singularChainBoundary M 3).toAddMonoidHom = 0 from DFunLike.congr_fun h c
  refine chainHom_ext fun ρ => ?_
  have h := defect_cocycle (Group.lowerCentralPiece_le_center k)
    (e := fun σ => (QuotientGroup.mk (ℓ σ) : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)))
    (fun τ => (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 τ))
    (c := fun τ => (K (Finsupp.single τ 1)).toMul.1) (fun τ => hK τ) ρ
  have h' : K (Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ 0 ρ) 1) +
      K (Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ 2 ρ) 1) =
      K (Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ 3 ρ) 1) +
        K (Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).δ 1 ρ) 1) := Subtype.ext h
  change K (singularChainBoundary M 3 (Finsupp.single ρ 1)) = 0
  rw [boundary_single, Fin.sum_univ_four]
  let _ : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
    { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
      add_comm := piece_add_comm k }
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show ((-1 : ℤ) ^ 2) = 1 by norm_num, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show ((-1 : ℤ) ^ 3) = -1 by norm_num, one_zsmul, neg_one_zsmul, map_add, map_neg]
  have key : ∀ a b c d : Additive (Group.lowerCentralPiece F k), a + c = d + b →
      a + -b + c + -d = 0 := fun a b c d h => by
    rw [show a + -b + c + -d = a + c + -(d + b) by abel, h, add_neg_cancel]
  exact key _ _ _ _ h'

/-- The defects on cycles do not depend on the labels. -/
theorem IsLifting.apply_eq [PathConnectedSpace M]
    (hp : Function.Injective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hℓ : IsLifting p k ℓ) (hℓ' : IsLifting p k ℓ')
    {K K' : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    (hK' : ∀ σ, (K' (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ' ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ' ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ' ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    {c : singularChain M 2} (hc : singularChainBoundary M 2 c = 0) : K' c = K c := by
  have hmem : ∀ {a b : F}, a * b⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k →
      (QuotientGroup.mk a : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) *
        (QuotientGroup.mk b)⁻¹ ∈ Group.lowerCentralPiece F k := fun h =>
    (Group.mk_mem_lowerCentralPiece_iff k _).2 h
  obtain ⟨b, hb⟩ := exists_defect_eq (Group.lowerCentralPiece_le_center k)
    (e := fun σ => (QuotientGroup.mk (ℓ σ) : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)))
    (e' := fun σ => (QuotientGroup.mk (ℓ' σ) : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)))
    (fun τ => (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 τ))
    (fun τ => (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ'.2 τ)) x fun γ => by
      refine hmem ((QuotientGroup.eq_one_iff _).1 (hp ?_))
      rw [map_one, QuotientGroup.map_mk, map_mul, map_inv, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hℓ.1, hℓ'.1, mul_inv_cancel]
  obtain ⟨B, hB⟩ := exists_hom_of_mem (F := F) (n := k)
    (c := fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ => (b σ).1) fun σ => (b σ).2
  have h : ∀ c, K' c = B (singularChainBoundary M 2 c) + K c := by
    let _ : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
      { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
        add_comm := piece_add_comm k }
    suffices h : K' = B.comp (singularChainBoundary M 2).toAddMonoidHom + K from
      fun c => DFunLike.congr_fun h c
    refine chainHom_ext fun τ => ?_
    change K' (Finsupp.single τ 1) =
      B (singularChainBoundary M 2 (Finsupp.single τ 1)) + K (Finsupp.single τ 1)
    rw [boundary_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul, map_add, map_neg]
    have key : ∀ a b c d : Additive (Group.lowerCentralPiece F k),
        a + c + -b + d = a + -b + c + d := fun a b c d => by abel
    refine Eq.trans (Subtype.ext ?_) (key _ _ _ _)
    change (K' (Finsupp.single τ 1)).toMul.1 =
      (B (Finsupp.single _ 1)).toMul.1 * (B (Finsupp.single _ 1)).toMul.1 *
        ((B (Finsupp.single _ 1)).toMul.1)⁻¹ * (K (Finsupp.single τ 1)).toMul.1
    rw [hK', hK, hB, hB, hB]
    exact hb τ
  rw [h, hc, map_zero, zero_add]

/-- Every homology class is the class of a finitely supported cycle. -/
theorem exists_cycleClass_symm_eq {d : ℕ} (y : (singularHomologyB ℤ d).obj (TopCat.of M)) :
    ∃ c : singularChain M d, singularChainBoundary M d c = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ M) d
        ((singularChainLinearEquivFinsupp ℤ M d).symm c) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ d y
  refine ⟨singularChainLinearEquivFinsupp ℤ M d x, ?_, by rw [LinearEquiv.symm_apply_apply]⟩
  cases d with
  | zero => rfl
  | succ d =>
    have h := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M) d) x
    exact h.trans ((congrArg (singularChainLinearEquivFinsupp ℤ M d)
      ((isCycle_succ_iff ℤ d x).1 hx)).trans (map_zero _))

/-- **The homomorphism on homology.**  For a homomorphism that induces an isomorphism of the
quotients by the term, the defects give a homomorphism from the second homology that does not depend
on the labels. -/
theorem exists_classHom [PathConnectedSpace M]
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    ∃ θ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k),
      ∀ ℓ, IsLifting p k ℓ → ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 →
            θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
              ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c := by
  obtain ⟨ℓ, hℓ⟩ := exists_isLifting hp
  obtain ⟨K, hK⟩ := exists_hom_of_mem (F := F) (n := k)
    fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 σ)
  choose r hr hcl using exists_cycleClass_symm_eq (M := M) (d := 2)
  have hval : ∀ c, singularChainBoundary M 2 c = 0 →
      K (r (cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c))) = K c := fun c hc => by
    obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ (hr _) hc).1 (hcl _)
    rw [← sub_eq_zero, ← map_sub, ← ha]
    exact hℓ.apply_boundary hK a
  refine ⟨AddMonoidHom.mk' (fun y => K (r y)) fun y y' => ?_, fun ℓ' hℓ' K' hK' c hc => ?_⟩
  · have h := hval (r y + r y') (by rw [map_add, hr, hr, add_zero])
    rw [map_add, cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (hr y))
      (isCycle_singularChainLinearEquivFinsupp_symm _ (hr y')), hcl, hcl, map_add] at h
    exact h
  · exact (hval c hc).trans (hℓ.apply_eq hp.1 hℓ' hK hK' hc).symm

end FurtherTheorems.EdgeLabel
