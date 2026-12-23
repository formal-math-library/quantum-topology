import Canon.Lemmas.LieSuper.SuperCenter
import Canon.Lemmas.LieSuper.SuperMatrix
import Canon.LieSuper.Basic

/-!
# Lie superalgebras from graded subspaces of a superalgebra

A graded subspace of a superalgebra that is closed under the supercommutator carries a Lie
superalgebra structure, `LieSuperalgebraB.ofSubmodule`: its even and odd parts are its even and
odd elements and its bracket is the supercommutator.  The matrices of supertrace zero over a super
vector space form such a subspace.  More generally, `LieSuperalgebraB.ofSubspace` makes a Lie
superalgebra of a graded subspace of a module that is closed under a bilinear operation satisfying
the identities of a Lie superalgebra on it.
-/

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R]

/-! ### Graded subspaces closed under the supercommutator -/

section OfSubmodule

variable {A : Type*} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The components of an element of a superalgebra are homogeneous. -/
theorem _root_.LieSuper.proj_mem (i : ZMod 2) (x : A) : GradedAlgebra.proj 𝒜 i x ∈ 𝒜 i := by
  rw [GradedAlgebra.proj_apply]
  exact Submodule.coe_mem _

/-- An element of a superalgebra that is both even and odd is zero. -/
theorem _root_.LieSuper.eq_zero_of_mem_zero_of_mem_one {x : A} (h0 : x ∈ 𝒜 0) (h1 : x ∈ 𝒜 1) :
    x = 0 := by
  have h := LieSuper.proj_of_mem h1 (0 : ZMod 2)
  rw [LieSuper.proj_of_mem h0] at h
  simpa using h

/-- The supercommutator adds degrees. -/
theorem _root_.LieSuper.superCommutator_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i)
    (hy : y ∈ 𝒜 j) : LieSuper.superCommutator 𝒜 x y ∈ 𝒜 (i + j) :=
  superBracket_mem (p := 𝒜) (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
    (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy

/-- The even and the odd elements of a graded subspace are complementary in it. -/
theorem isCompl_comap_subtype (S : Submodule R A) (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) :
    IsCompl ((𝒜 0).comap S.subtype) ((𝒜 1).comap S.subtype) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h0 h1
    exact Subtype.ext (LieSuper.eq_zero_of_mem_zero_of_mem_one 𝒜 h0 h1)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr x.2)
    have hx : x = (⟨u, hu.1⟩ : S) + ⟨v, hv.1⟩ := Subtype.ext huv.symm
    rw [hx]
    exact Submodule.add_mem_sup (show (⟨u, hu.1⟩ : S) ∈ (𝒜 0).comap S.subtype from hu.2)
      (show (⟨v, hv.1⟩ : S) ∈ (𝒜 1).comap S.subtype from hv.2)

/-- A graded subspace `S` of a superalgebra that is closed under the supercommutator is a Lie
superalgebra: its even and odd parts are its even and odd elements and its bracket is the
supercommutator. -/
noncomputable def ofSubmodule (S : Submodule R A)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) : LieSuperalgebraB R S where
  part := fun i => (𝒜 i).comap S.subtype
  isCompl := isCompl_comap_subtype 𝒜 S hgr
  bracket := LinearMap.mk₂ R
    (fun x y => (⟨LieSuper.superCommutator 𝒜 x y, hcl x x.2 y y.2⟩ : S))
    (fun x x' y => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp))
    (fun c x y => Subtype.ext (by simp))
  bracket_mem := fun i j x y hx hy => LieSuper.superCommutator_mem 𝒜 hx hy
  bracket_skew := fun i j x y hx hy => Subtype.ext
    (superBracket_skew (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
      (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy)
  jacobi := fun i j k x y z hx hy hz => Subtype.ext
    (superBracket_jacobi (p := 𝒜) (b := LieSuper.superCommutator 𝒜)
      (fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy)
      (fun _ _ _ _ hx hy => LieSuper.superCommutator_of_mem hx hy) hx hy hz)

/-- The bracket of `ofSubmodule` is the supercommutator. -/
theorem ofSubmodule_bracket (S : Submodule R A)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) (x y : S) :
    ((ofSubmodule 𝒜 S hcl hgr).bracket x y : A) = LieSuper.superCommutator 𝒜 x y :=
  rfl

/-- The supercommutator with the unit vanishes. -/
theorem _root_.LieSuper.superCommutator_one_right (x : A) :
    LieSuper.superCommutator 𝒜 x 1 = 0 := by
  rw [LieSuper.superCommutator_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [LieSuper.proj_of_mem (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0) j]
  split_ifs with hj
  · subst hj
    simp
  · simp

end OfSubmodule

/-! ### Matrices of supertrace zero -/

section Supertrace

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

omit [DecidableEq ι] in
/-- The supertrace of an odd matrix is zero. -/
theorem supertrace_of_mem_parityPart_one {X : Matrix ι ι R} (hX : X ∈ parityPart ε 1) :
    supertrace ε X = 0 := by
  rw [supertrace_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ε a + ε a ≠ 1 := by
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> rw [h] <;> decide
  rw [hX a a h, mul_zero]

/-- The supertrace of a supercommutator is zero. -/
theorem supertrace_superCommutator (X Y : Matrix ι ι R) :
    supertrace ε (LieSuper.superCommutator (parityPart ε) X Y) = 0 := by
  rw [LieSuper.superCommutator_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sub, map_smul,
    supertrace_mul_comm ε (LieSuper.proj_mem (parityPart ε) i X)
      (LieSuper.proj_mem (parityPart ε) j Y), smul_eq_mul, sub_self]

/-- The matrices of supertrace zero are closed under the supercommutator. -/
theorem ker_supertrace_closed (X : Matrix ι ι R) (_ : X ∈ LinearMap.ker (supertrace (R := R) ε))
    (Y : Matrix ι ι R) (_ : Y ∈ LinearMap.ker (supertrace (R := R) ε)) :
    LieSuper.superCommutator (parityPart ε) X Y ∈ LinearMap.ker (supertrace (R := R) ε) :=
  supertrace_superCommutator ε X Y

/-- The matrices of supertrace zero form a graded subspace. -/
theorem ker_supertrace_graded :
    LinearMap.ker (supertrace (R := R) ε) ≤
      (LinearMap.ker (supertrace (R := R) ε) ⊓ parityPart ε 0) ⊔
        (LinearMap.ker (supertrace (R := R) ε) ⊓ parityPart ε 1) := by
  intro X hX
  have h1 := LieSuper.proj_mem (parityPart (R := R) ε) 1 X
  have h0 := LieSuper.proj_mem (parityPart (R := R) ε) 0 X
  have hsum := LieSuper.proj_zero_add_proj_one (parityPart (R := R) ε) X
  have hs1 := supertrace_of_mem_parityPart_one ε h1
  have hs0 : supertrace ε (GradedAlgebra.proj (parityPart (R := R) ε) 0 X) = 0 := by
    have h := LinearMap.mem_ker.1 hX
    rwa [← hsum, map_add, hs1, add_zero] at h
  rw [← hsum]
  exact Submodule.add_mem_sup ⟨LinearMap.mem_ker.2 hs0, h0⟩ ⟨LinearMap.mem_ker.2 hs1, h1⟩

end Supertrace

/-! ### Subspaces closed under a bracket -/

section OfSubspace

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A subspace `S` of a module `M` with submodules `p 0`, `p 1` of even and odd elements and a
bilinear operation `b` is a Lie superalgebra, with the even and odd elements of `S` as parts and
`b` as bracket, if `S` is closed under `b` and is the direct sum of its even and odd elements, and
`b` satisfies the three identities of a Lie superalgebra on the homogeneous elements of `S`. -/
def ofSubspace (p : ZMod 2 → Submodule R M) (b : M → M → M) (S : Submodule R M)
    (hadd_left : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (hsmul_left : ∀ (c : R) x y, b (c • x) y = c • b x y)
    (hadd_right : ∀ x y y', b x (y + y') = b x y + b x y')
    (hsmul_right : ∀ (c : R) x y, b x (c • y) = c • b x y)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, b x y ∈ S)
    (hdisj : ∀ x, x ∈ p 0 → x ∈ p 1 → x = 0)
    (hgr : S ≤ (S ⊓ p 0) ⊔ (S ⊓ p 1))
    (hmem : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j → b x y ∈ p (i + j))
    (hskew : ∀ (i j : ZMod 2) (x y : M), x ∈ S → y ∈ S → x ∈ p i → y ∈ p j →
      b x y = -((-1 : R) ^ (i.val * j.val) • b y x))
    (hjac : ∀ (i j k : ZMod 2) (x y z : M), x ∈ S → y ∈ S → z ∈ S → x ∈ p i → y ∈ p j → z ∈ p k →
      (-1 : R) ^ (k.val * i.val) • b x (b y z) + (-1 : R) ^ (j.val * k.val) • b z (b x y) +
        (-1 : R) ^ (i.val * j.val) • b y (b z x) = 0) :
    LieSuperalgebraB R S where
  part := fun i => (p i).comap S.subtype
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h0 h1
      exact Subtype.ext (hdisj x h0 h1)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hgr x.2)
      have hx : x = (⟨u, hu.1⟩ : S) + ⟨v, hv.1⟩ := Subtype.ext huv.symm
      rw [hx]
      exact Submodule.add_mem_sup (show (⟨u, hu.1⟩ : S) ∈ (p 0).comap S.subtype from hu.2)
        (show (⟨v, hv.1⟩ : S) ∈ (p 1).comap S.subtype from hv.2)
  bracket := LinearMap.mk₂ R (fun x y => (⟨b x y, hcl x x.2 y y.2⟩ : S))
    (fun x x' y => Subtype.ext (hadd_left x x' y))
    (fun c x y => Subtype.ext (hsmul_left c x y))
    (fun x y y' => Subtype.ext (hadd_right x y y'))
    (fun c x y => Subtype.ext (hsmul_right c x y))
  bracket_mem := fun i j x y hx hy => hmem i j x y x.2 y.2 hx hy
  bracket_skew := fun i j x y hx hy => Subtype.ext (hskew i j x y x.2 y.2 hx hy)
  jacobi := fun i j k x y z hx hy hz => Subtype.ext (hjac i j k x y z x.2 y.2 z.2 hx hy hz)

end OfSubspace

end LieSuperalgebraB
