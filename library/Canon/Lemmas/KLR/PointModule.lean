import Canon.GradedModule.Restriction
import Canon.KLR.TensorProductGrading
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.StrandAddition

/-!
# One-dimensional modules of Webster's tensor product algebras

For a multiset `ν` of pairwise different labels and a sequence `u₀` of content `ν`, the
Khovanov–Lauda–Rouquier algebra `R(ν)` has the augmentation `KLRAlgebra.augment`, in which
`1_{u₀}` is the identity and all other generators are zero, as soon as the polynomials `Q` of
the neighbouring labels of `u₀` have no constant term. For one red strand it gives a
one-dimensional graded module of `T^λ_ν`, placed in degree `0`.

* `KLR.TensorProductAlgebra.pointRep`: the representation of `T^λ_ν`, for one red strand.
* `KLR.TensorProductAlgebra.pairModule`: the graded module `L(ij)` of `T^λ_{i + j}`.
* `KLR.TensorProductAlgebra.restrict_addStrand_pairModule_deg_ne_bot_iff`: restricted to
  `T^λ_i` along the addition of the strand `j`, the module `L(ij)` is not zero and sits in
  degree `0`.
-/

universe u v

namespace KLR

open KLRAlgebra (Seq lo hi)

namespace TensorProductAlgebra

section PointRep

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 1 → I → ℕ) {ν : Multiset I} (hν : ν.Nodup) (u₀ : Seq ν)
  (hQ : ∀ a : Fin (Multiset.card ν - 1), (Q (u₀ (lo a)) (u₀ (hi a))).coeff 0 = 0)
  (hlam : ∀ a : Fin (Multiset.card ν), (a : ℕ) = 0 → lam 0 (u₀ a) ≠ 0)

include hlam in
/-- The augmentation of `R(ν)` at `u₀` satisfies the cyclotomic relations of the weight `λ`
when `λ` is not zero on the first label of `u₀`. -/
theorem augment_cyclotomic (a : Fin (Multiset.card ν)) (u : Seq ν) (ha : (a : ℕ) = 0) :
    KLRAlgebra.augment Q hν u₀ hQ (KLRAlgebra.dot Q a u ^ lam 0 (u a) * KLRAlgebra.idem Q u) =
      0 := by
  rw [map_mul, map_pow, KLRAlgebra.augment_dot]
  by_cases hu : u = u₀
  · rw [hu, zero_pow (hlam a ha), zero_mul]
  · rw [KLRAlgebra.augment_idem, if_neg hu, mul_zero]

/-- For one red strand with weight `λ`, the one-dimensional representation of `T^λ_ν` at the
sequence `u₀`, for `ν` without repeated elements: the idempotent of `u₀` with all black strands
on the right of the red strand acts as the identity, and the other idempotents, the dots and
the crossings act as zero. It exists when the polynomials `Q` of the neighbouring labels of
`u₀` have no constant term and `λ` is not zero on the first label of `u₀`. -/
noncomputable def pointRep : TensorProductAlgebra Q lam ν →ₐ[k] k :=
  cycloRep Q lam (KLRAlgebra.augment Q hν u₀ hQ) (augment_cyclotomic Q lam hν u₀ hQ hlam)

/-- The idempotent of `u₀` with all black strands on the right of the red strand acts as the
identity. -/
theorem pointRep_idem {s : StendhalTriple lam ν} (hs : s.kappa 0 = 0) (hseq : s.seq = u₀) :
    pointRep Q lam hν u₀ hQ hlam (idem Q lam s) = 1 := by
  rw [pointRep, cycloRep_idem Q lam _ _ hs, hseq, KLRAlgebra.augment_idem, if_pos rfl]

/-- The one-dimensional representation is homogeneous for the trivial grading of `k`: it is
zero on the homogeneous elements of degree other than `0`. -/
theorem pointRep_mem_trivialGrading (c : I → I → ℤ) (d : I → ℤ) {n : ℤ}
    {x : TensorProductAlgebra Q lam ν} (hx : x ∈ grading c d Q lam ν n) :
    pointRep Q lam hν u₀ hQ hlam x ∈ GradedModule.trivialGrading k n := by
  have key : pointRep Q lam hν u₀ hQ hlam x ∈
      (fun m : ℤ => if m = 0 then (⊤ : Submodule k k) else ⊥) n := by
    refine map_mem_of_mem_grading Q lam c d (pointRep Q lam hν u₀ hQ hlam)
      (fun m : ℤ => if m = 0 then (⊤ : Submodule k k) else ⊥) ?_ ?_ ?_ hx
    · simp
    · intro m n x y hx hy
      by_cases hm : m = 0
      · by_cases hn : n = 0
        · simp [hm, hn]
        · have : y = 0 := by simpa [hn] using hy
          simp [this]
      · have : x = 0 := by simpa [hm] using hx
        simp [this]
    · intro g
      have h0 : ∀ m : ℤ, (0 : k) ∈ (fun m : ℤ => if m = 0 then (⊤ : Submodule k k) else ⊥) m :=
        fun m => Submodule.zero_mem _
      rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
      · show _ ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥)
        simp
      · have h1 : pointRep Q lam hν u₀ hQ hlam
            (mk Q lam (StendhalAlgebra.dot Q lam a s)) = 0 := by
          by_cases hs : s.kappa 0 = 0
          · rw [pointRep, cycloRep_dot Q lam _ _ a hs, KLRAlgebra.augment_dot]
          · rw [pointRep, cycloRep_dot_of_ne Q lam _ _ a hs]
        exact h1 ▸ h0 _
      · have h1 : pointRep Q lam hν u₀ hQ hlam
            (mk Q lam (StendhalAlgebra.cross Q lam a s h)) = 0 := by
          by_cases hs : s.kappa 0 = 0
          · rw [pointRep, cycloRep_cross Q lam _ _ a h hs, KLRAlgebra.augment_cross]
          · rw [pointRep, cycloRep_cross_of_ne Q lam _ _ a h hs]
        exact h1 ▸ h0 _
      · obtain rfl : m = 0 := Subsingleton.elim m 0
        have h1 : pointRep Q lam hν u₀ hQ hlam
            (mk Q lam (StendhalAlgebra.up Q lam h)) = 0 := by
          rw [pointRep, cycloRep_up]
        exact h1 ▸ h0 _
      · obtain rfl : m = 0 := Subsingleton.elim m 0
        have h1 : pointRep Q lam hν u₀ hQ hlam
            (mk Q lam (StendhalAlgebra.down Q lam h)) = 0 := by
          rw [pointRep, cycloRep_down]
        exact h1 ▸ h0 _
  by_cases hn : n = 0
  · rw [hn]
    exact GradedModule.mem_trivialGrading_zero _
  · rw [GradedModule.mem_trivialGrading_of_ne hn]
    simpa [hn] using key

end PointRep

section PointModule

variable {I k : Type u} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] (lam : Fin 1 → I → ℕ) {ν : Multiset I} (hν : ν.Nodup)
  (u₀ : Seq ν)
  (hQ : ∀ a : Fin (Multiset.card ν - 1), (Q (u₀ (lo a)) (u₀ (hi a))).coeff 0 = 0)
  (hlam : ∀ a : Fin (Multiset.card ν), (a : ℕ) = 0 → lam 0 (u₀ a) ≠ 0)

/-- For one red strand, the one-dimensional graded module of `T^λ_ν` at the sequence `u₀`: the
module `k`, placed in degree `0`, on which `T^λ_ν` acts through its one-dimensional
representation at `u₀`. -/
noncomputable def pointModule : GradedModuleCatB (grading c d Q lam ν) where
  carrier := k
  isModule := Module.compHom k
    (pointRep Q lam hν u₀ hQ hlam : TensorProductAlgebra Q lam ν →+* k)
  deg := GradedModule.concentratedAt k 0
  isInternal := GradedModule.isInternal_concentratedAt 0
  smul_mem := fun ha hm => (GradedModule.smul_mem_concentratedAt (K := k) (V := k) 0
    (pointRep_mem_trivialGrading Q lam hν u₀ hQ hlam c d ha) hm :)

end PointModule

section Pair

variable {I k : Type u} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] (lam : Fin 1 → I → ℕ) {i j : I}

/-- The sequence `ij`. -/
def seqPair (i j : I) : Seq (({i} : Multiset I) + {j}) :=
  (Seq.single i).append (Seq.single j)

/-- The multiset of two different labels has no repeated element. -/
theorem nodup_pair (hij : i ≠ j) : (({i} : Multiset I) + {j}).Nodup := by
  rw [Multiset.singleton_add]
  exact Multiset.nodup_cons.2 ⟨by simpa using hij, Multiset.nodup_singleton j⟩

/-- The first entry of the sequence `ij` is `i`. -/
theorem seqPair_zero (a : Fin (Multiset.card (({i} : Multiset I) + {j}))) (ha : (a : ℕ) = 0) :
    seqPair i j a = i := by
  have h : a = KLRAlgebra.posLeft {i} {j} ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simpa using ha)
  rw [h]
  exact Seq.append_posLeft (Seq.single i) (Seq.single j) _

include c in
/-- For a homogeneous matrix `Q` and labels `i ≠ j` with `i · j + j · i ≠ 0`, the polynomials
`Q` of two neighbouring labels of a sequence of content `i + j` have no constant term. -/
theorem coeff_zero_of_pair (hij : i ≠ j) (hc : c i j + c j i ≠ 0)
    (u : Seq (({i} : Multiset I) + {j}))
    (a : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1)) :
    (Q (u (lo a)) (u (hi a))).coeff 0 = 0 := by
  by_contra h
  have hxy : u (lo a) ≠ u (hi a) := fun h' =>
    KLRAlgebra.lo_ne_hi a (Seq.injective_of_nodup (nodup_pair hij) u h')
  have h1 := (Fact.out : KLRAlgebra.IsHomogeneous c Q) _ _ hxy 0 (MvPolynomial.mem_support_iff.2 h)
  have hx : u (lo a) ∈ (({i} : Multiset I) + {j}) := KLRAlgebra.Seq.mem u _
  have hy : u (hi a) ∈ (({i} : Multiset I) + {j}) := KLRAlgebra.Seq.mem u _
  rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hx hy
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, add_zero] at h1
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h1 hxy
  · exact hxy rfl
  · exact hc (by linarith)
  · exact hc (by linarith)
  · exact hxy rfl

variable (hij : i ≠ j) (hc : c i j + c j i ≠ 0) (hlam : lam 0 i ≠ 0)

/-- For one red strand with weight `λ` and labels `i ≠ j` with `i · j + j · i ≠ 0` and
`λ^i ≠ 0`, the one-dimensional graded module `L(ij)` of `T^λ_{i + j}`: the module `k`, placed
in degree `0`, on which the idempotent `e(ij)` with both black strands on the right of the red
strand acts as the identity and the other idempotents, the dots and the crossings act as
zero. -/
noncomputable def pairModule : GradedModuleCatB (grading c d Q lam (({i} : Multiset I) + {j})) :=
  pointModule c d Q lam (nodup_pair hij) (seqPair i j) (coeff_zero_of_pair c Q hij hc _)
    (fun a ha => by rw [seqPair_zero a ha]; exact hlam)

/-- The unit of `T^λ_i` with the strand `j` added acts on `L(ij)` as the identity. -/
theorem pointRep_addStrand_one :
    pointRep Q lam (nodup_pair hij) (seqPair i j) (coeff_zero_of_pair c Q hij hc _)
      (fun a ha => by rw [seqPair_zero a ha]; exact hlam)
      (addStrand Q lam ({i} : Multiset I) j 1) = 1 := by
  let s₀ : StendhalTriple lam ({i} : Multiset I) :=
    ⟨Seq.single i, ⟨fun _ => 0, monotone_const⟩⟩
  have h2 := pointRep_idem Q lam (nodup_pair hij) (seqPair i j)
    (coeff_zero_of_pair c Q hij hc _) (fun a ha => by rw [seqPair_zero a ha]; exact hlam)
    (s := s₀.addStrand j) (Fin.ext rfl) rfl
  have h3 : addStrand Q lam ({i} : Multiset I) j 1 * idem Q lam (s₀.addStrand j) =
      idem Q lam (s₀.addStrand j) := by
    rw [← addStrand_idem, ← map_mul, one_mul]
  have h4 := congrArg (pointRep Q lam (nodup_pair hij) (seqPair i j)
    (coeff_zero_of_pair c Q hij hc _) (fun a ha => by rw [seqPair_zero a ha]; exact hlam)) h3
  rwa [map_mul, h2, mul_one] at h4

/-- Restricted to `T^λ_i` along the addition of the strand `j`, the module `L(ij)` is not zero
and sits in degree `0`. -/
theorem restrict_addStrand_pairModule_deg_ne_bot_iff [Nontrivial k]
    (hφ : ∀ n, ∀ x ∈ grading c d Q lam ({i} : Multiset I) n,
      (addStrand Q lam ({i} : Multiset I) j :
        TensorProductAlgebra Q lam ({i} : Multiset I) →ₙ+*
          TensorProductAlgebra Q lam (({i} : Multiset I) + {j}))
        x ∈ grading c d Q lam (({i} : Multiset I) + {j}) n) (n : ℤ) :
    ((GradedModuleCatB.restrict (addStrand Q lam ({i} : Multiset I) j :
          TensorProductAlgebra Q lam ({i} : Multiset I) →ₙ+*
            TensorProductAlgebra Q lam (({i} : Multiset I) + {j}))
        hφ).obj (pairModule c d Q lam hij hc hlam)).deg n ≠ ⊥ ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    refine h ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext ?_)
    exact (GradedModule.mem_concentratedAt_of_ne hn).1 hx
  · rintro rfl h
    rw [AddSubgroup.eq_bot_iff_forall] at h
    have hfix : addStrand Q lam ({i} : Multiset I) j 1 •
        (show (pairModule c d Q lam hij hc hlam : Type u) from (1 : k)) = (1 : k) :=
      (congrArg (· * (1 : k)) (pointRep_addStrand_one c Q lam hij hc hlam)).trans (one_mul 1)
    have h5 := h (⟨(1 : k), hfix⟩ : GradedModuleCatB.restrictCarrier _ _)
      (GradedModule.mem_concentratedAt_self 0 _)
    have h6 : (1 : k) = 0 := congrArg Subtype.val h5
    exact one_ne_zero h6

end Pair

end TensorProductAlgebra

end KLR
