import Canon.Lemmas.TensorCat.MignardSchauenburg.Sector
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld

/-!
# Yetter–Drinfeld modules with a homogeneous basis

Let `π` map a group `G` to the cyclic group of order `p`. A datum
`TensorCat.MignardSchauenburg.Sector` over `π` is a finite set with a degree in `G` for each of its
elements, all degrees with the same image under `π`, and a matrix representation of `G` that moves
the degrees by conjugation. It is a Yetter–Drinfeld module over `G`, in the sense of
`YetterDrinfeldRepresentation`, given in coordinates with respect to a homogeneous basis.

## Main definitions

* `yetterDrinfeld S`: the Yetter–Drinfeld module of the datum `S`.
* `ofBasis Y`: the datum of a Yetter–Drinfeld module `Y` with a homogeneous basis.

## Main results

* `sector_iff`: which Yetter–Drinfeld modules are isomorphic to that of a datum.
* `ofBasis_yetterDrinfeld`, `ofBasisHom`: the two constructions are inverse to each other.
* `isIntertwiner_iff`: the morphisms are the intertwiners of the data.
-/

noncomputable section

namespace Published.Links.YetterDrinfeldSector

open TensorCat.MignardSchauenburg

universe w

variable {p : ℕ} {G : Type} [Group G] {π : G →* Multiplicative (ZMod p)}

/-- The coaction on the functions on the index set of a sector datum for which the standard basis
vector `i` has the degree `deg i`. -/
def coaction (S : Sector π) : (S.ι → ℂ) →ₗ[ℂ] G →₀ (S.ι → ℂ) :=
  ∑ i, Finsupp.lsingle (S.deg i) ∘ₗ LinearMap.single ℂ (fun _ => ℂ) i ∘ₗ LinearMap.proj i

/-- The coaction is the sum of the parts at the single indices. -/
theorem coaction_eq_sum (S : Sector π) (v : S.ι → ℂ) :
    coaction S v = ∑ i, Finsupp.single (S.deg i) (Pi.single i (v i)) := by
  simp [coaction]

/-- A multiple of a standard basis vector is homogeneous. -/
theorem coaction_single (S : Sector π) (i : S.ι) (c : ℂ) :
    coaction S (Pi.single i c) = Finsupp.single (S.deg i) (Pi.single i c) := by
  rw [coaction_eq_sum, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

open Classical in
/-- The component of degree `g` of a function keeps the values at the indices of degree `g`. -/
theorem coaction_apply (S : Sector π) (v : S.ι → ℂ) (g : G) (i : S.ι) :
    coaction S v g i = if S.deg i = g then v i else 0 := by
  rw [coaction_eq_sum, Finsupp.finsetSum_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Finsupp.single_apply]
    split_ifs <;> simp
  · intro j _ hj
    rw [Finsupp.single_apply]
    split_ifs <;> simp [Pi.single_eq_of_ne hj.symm]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The Yetter–Drinfeld module of a sector datum: the functions on the index set, on which `G` acts
by the matrices of the datum, with the standard basis vector `i` in the degree `deg i`. -/
def yetterDrinfeld (S : Sector π) : YetterDrinfeldRepresentation ℂ G (S.ι → ℂ) where
  ρ := (Matrix.toLinAlgEquiv' : Matrix S.ι S.ι ℂ ≃ₐ[ℂ] _).toMonoidHom.comp S.N
  coaction := coaction S
  sum_coaction v := by
    rw [coaction_eq_sum, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp [Finset.univ_sum_single]
  coaction_coaction v g := by
    classical
    ext x i
    rw [coaction_apply, coaction_apply, Finsupp.single_apply]
    split_ifs <;> simp_all [coaction_apply]
  coaction_ρ g h v := by
    classical
    ext i
    rw [coaction_apply]
    have key (j) : (if S.deg i = g * h * g⁻¹ then S.N g i j * v j else 0) =
        S.N g i j * coaction S v h j := by
      rw [coaction_apply]
      by_cases hN : S.N g i j = 0
      · simp [hN]
      · have hd : S.deg i = g * S.deg j * g⁻¹ :=
          eq_mul_inv_of_mul_eq (not_not.1 fun h => hN (S.N_deg g i j h))
        rw [hd, mul_left_inj, mul_right_inj]
        split_ifs <;> simp
    refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => key j)
    split_ifs
    · rfl
    · simp

/-- **Morphisms.** A matrix is an intertwiner of two sector data, in the sense of
`TensorCat.MignardSchauenburg.Sector.IsIntertwiner`, exactly when it is the matrix of a morphism
`YetterDrinfeldRepresentation.Hom` of their Yetter–Drinfeld modules. -/
theorem isIntertwiner_iff (S T : Sector π) (A : Matrix S.ι T.ι ℂ) :
    Sector.IsIntertwiner S T A ↔
      ∃ f : (yetterDrinfeld T).Hom (yetterDrinfeld S), f.toLinearMap = A.mulVecLin := by
  classical
  constructor
  · intro hA
    refine ⟨⟨A.mulVecLin, fun g v => ?_, fun v => ?_⟩, rfl⟩
    · refine (Matrix.mulVec_mulVec v A (T.N g)).trans ?_
      rw [hA.2]
      exact (Matrix.mulVec_mulVec v (S.N g) A).symm
    · ext g i
      refine Eq.trans ?_ (coaction_apply S (A.mulVec v) g i).symm
      have key (j) : A i j * coaction T v g j = if S.deg i = g then A i j * v j else 0 := by
        rw [coaction_apply]
        by_cases h : S.deg i = T.deg j
        · rw [h]
          split_ifs <;> simp
        · simp [hA.1 i j h]
      refine (Finset.sum_congr rfl fun j _ => key j).trans ?_
      split_ifs
      · rfl
      · simp
  · rintro ⟨f, hf⟩
    have hf' (v : T.ι → ℂ) : f.toLinearMap v = A.mulVec v := LinearMap.congr_fun hf v
    refine ⟨fun i j hij => ?_, fun g => Matrix.ext_of_mulVec_single fun j => ?_⟩
    · have h := congrFun (DFunLike.congr_fun (f.map_coaction (Pi.single j 1)) (T.deg j)) i
      have h₁ : coaction T (Pi.single j 1) (T.deg j) = Pi.single j 1 := by
        rw [coaction_single, Finsupp.single_eq_same]
      refine ((congrFun (Matrix.mulVec_single_one A j) i).symm.trans ?_).trans
        ((coaction_apply S (f.toLinearMap (Pi.single j 1)) _ i).trans (if_neg hij))
      exact (congrFun ((congrArg f.toLinearMap h₁).trans (hf' _)) i).symm.trans h
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hf', ← hf']
      exact f.map_ρ g _

variable {V : Type w} [AddCommGroup V] [Module ℂ V] (Y : YetterDrinfeldRepresentation ℂ G V)

/-- The element `g` of the group carries the degree `h` into the degree `g h g⁻¹`. -/
theorem coaction_ρ_of_homogeneous (g : G) {h : G} {v : V}
    (hv : Y.coaction v = Finsupp.single h v) :
    Y.coaction (Y.ρ g v) = Finsupp.single (g * h * g⁻¹) (Y.ρ g v) := by
  classical
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, x = g * y * g⁻¹ := ⟨g⁻¹ * x * g, by group⟩
  rw [Y.coaction_ρ, hv, Finsupp.single_apply, Finsupp.single_apply, mul_left_inj, mul_right_inj]
  split_ifs <;> simp

/-- For a homogeneous basis, the coordinates of a homogeneous vector are zero at the basis vectors
of other degrees. -/
theorem repr_eq_zero {ι : Type*} (b : Module.Basis ι ℂ V) {deg : ι → G}
    (hb : ∀ i, Y.coaction (b i) = Finsupp.single (deg i) (b i)) {x : G} {v : V}
    (hv : Y.coaction v = Finsupp.single x v) {i : ι} (hi : deg i ≠ x) : b.repr v i = 0 := by
  classical
  have h : b.coord i ∘ₗ Finsupp.lapply (deg i) ∘ₗ Y.coaction = b.coord i := b.ext fun j => by
    simp only [LinearMap.comp_apply, hb, Finsupp.lapply_apply, Finsupp.single_apply]
    split_ifs with hj
    · rfl
    · rw [map_zero, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hj rfl
  have h' := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, hv, Finsupp.lapply_apply, Finsupp.single_eq_of_ne hi,
    map_zero] at h'
  exact h'.symm

/-- The sector datum of a Yetter–Drinfeld module with a finite basis of homogeneous vectors whose
degrees have the image `k`: the representation in coordinates. -/
def ofBasis (k : ZMod p) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (deg : ι → G) (hk : ∀ i, (π (deg i)).toAdd = k)
    (hb : ∀ i, Y.coaction (b i) = Finsupp.single (deg i) (b i)) : Sector π where
  k := k
  ι := ι
  deg := deg
  map_deg := hk
  N := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp Y.ρ
  N_deg g i j h := (LinearMap.toMatrixAlgEquiv_apply b (Y.ρ g) i j).trans
    (repr_eq_zero Y b hb (coaction_ρ_of_homogeneous Y g (hb j))
      fun e => h (by rw [e, inv_mul_cancel_right]))

/-- A sector datum is recovered from its Yetter–Drinfeld module and the standard basis. -/
theorem ofBasis_yetterDrinfeld (S : Sector π) :
    ofBasis (yetterDrinfeld S) S.k (Pi.basisFun ℂ S.ι) S.deg S.map_deg
      (fun i => by
        rw [Pi.basisFun_apply]
        exact coaction_single S i 1) = S := by
  have h : (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ S.ι)).toMonoidHom.comp
      (yetterDrinfeld S).ρ = S.N := by
    ext g i j
    refine (LinearMap.toMatrixAlgEquiv_apply (Pi.basisFun ℂ S.ι) _ i j).trans ?_
    rw [Pi.basisFun_apply, Pi.basisFun_repr]
    exact congrFun (Matrix.mulVec_single_one (S.N g) j) i
  obtain ⟨k, ι, deg, hk, N, hN⟩ := S
  rw [ofBasis]
  congr 1

/-- A Yetter–Drinfeld module with a homogeneous basis is isomorphic to the module of its sector
datum. The isomorphism carries the standard basis to the given one. -/
def ofBasisHom (k : ZMod p) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V)
    (deg : ι → G) (hk : ∀ i, (π (deg i)).toAdd = k)
    (hb : ∀ i, Y.coaction (b i) = Finsupp.single (deg i) (b i)) :
    (yetterDrinfeld (ofBasis Y k b deg hk hb)).Hom Y where
  toLinearMap := b.equivFun.symm.toLinearMap
  map_ρ g v := by
    obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    refine (congrArg b.equivFun.symm (LinearMap.toMatrix_mulVec_repr b b (Y.ρ g) x)).trans ?_
    exact (b.equivFun.symm_apply_apply _).trans
      (congrArg (Y.ρ g) (b.equivFun.symm_apply_apply x).symm)
  map_coaction v := by
    have h : Finsupp.mapRange.linearMap b.equivFun.symm.toLinearMap ∘ₗ
        coaction (ofBasis Y k b deg hk hb) = Y.coaction ∘ₗ b.equivFun.symm.toLinearMap := by
      refine (Pi.basisFun ℂ ι).ext fun i => ?_
      have h₁ : b.equivFun.symm (Pi.single i 1) = b i := by simp
      rw [Pi.basisFun_apply]
      refine (congrArg (Finsupp.mapRange.linearMap b.equivFun.symm.toLinearMap)
        (coaction_single (ofBasis Y k b deg hk hb) i 1)).trans ?_
      refine (Finsupp.mapRange_single (hf := map_zero _)).trans ?_
      refine Eq.trans ?_ (congrArg Y.coaction h₁.symm)
      exact (congrArg (Finsupp.single (deg i)) h₁).trans (hb i).symm
    exact LinearMap.congr_fun h v

/-- **Sector data are Yetter–Drinfeld modules.** The Yetter–Drinfeld modules over `G`, in the sense
of `YetterDrinfeldRepresentation`, that are isomorphic to the module of a datum
`TensorCat.MignardSchauenburg.Sector` over `π` are exactly the finite-dimensional ones whose degrees
all have the same image under `π`. The datum adds to the module the choice of a homogeneous basis
and nothing else: see `ofBasis_yetterDrinfeld`. -/
theorem sector_iff :
    (∃ (S : Sector π) (f : (yetterDrinfeld S).Hom Y), Function.Bijective f.toLinearMap) ↔
      Module.Finite ℂ V ∧ ∃ k : ZMod p, ∀ v g, Y.coaction v g ≠ 0 → (π g).toAdd = k := by
  constructor
  · rintro ⟨S, f, hf⟩
    refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective f.toLinearMap hf), S.k, fun v g h => ?_⟩
    obtain ⟨v, rfl⟩ := hf.2 v
    rw [← f.map_coaction, Finsupp.mapRange_apply] at h
    have h' : coaction S v g ≠ 0 := fun h0 => h ((congrArg _ h0).trans (map_zero _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h'
    classical
    rw [coaction_apply] at hi
    split_ifs at hi with hg
    · rw [← hg, S.map_deg]
    · exact absurd rfl hi
  · rintro ⟨hV, k, hk⟩
    let H : Set V := {v | ∃ g, Y.coaction v = Finsupp.single g v}
    have hH : Submodule.span ℂ H = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      rw [← Y.sum_coaction v]
      exact Submodule.sum_mem _ fun g _ => Submodule.subset_span ⟨g, Y.coaction_coaction v g⟩
    obtain ⟨B, hBH, hB, hl⟩ := exists_linearIndependent ℂ H
    let b₀ : Module.Basis B ℂ V := Module.Basis.mk hl (by rw [Subtype.range_coe, hB, hH])
    have : Finite B := Module.Finite.finite_basis b₀
    have := Fintype.ofFinite B
    let b := b₀.reindex (Fintype.equivFin B)
    have hb (i) : ∃ g, Y.coaction (b i) = Finsupp.single g (b i) := by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact hBH (Subtype.coe_prop _)
    choose deg hdeg using hb
    refine ⟨ofBasis Y k b deg (fun i => hk (b i) (deg i) ?_) hdeg, ofBasisHom Y k b deg _ hdeg,
      b.equivFun.symm.bijective⟩
    rw [hdeg, Finsupp.single_eq_same]
    exact b.ne_zero i

end Published.Links.YetterDrinfeldSector

end
