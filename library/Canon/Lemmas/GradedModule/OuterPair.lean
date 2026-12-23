/-
Isomorphic outer tensor products of graded modules with local endomorphism rings.
-/
import Canon.Lemmas.GradedModule.OuterProduct
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.GradedModule.SimpleBasic
import Canon.Lemmas.GradedModule.Top
import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Outer tensor products determine their factors up to shift

Let `A` and `B` be graded algebras over a field `k`. If `P`, `P'` are finitely generated
projective graded `A`-modules and `Q`, `Q'` finitely generated projective graded `B`-modules,
all with local endomorphism rings, then an isomorphism `P ⊠ Q ≅ P' ⊠ Q'` of outer tensor
products comes from isomorphisms `P ≅ P'{r}` and `Q ≅ Q'{-r}` for some integer `r`
(`GradedModuleCatB.exists_iso_shift_of_outer_iso`).

The proof composes the isomorphism with the outer product of the quotient maps of `P'` and `Q'`
onto their tops `L'` and `L''`, takes a tensor `p ⊗ q` of homogeneous elements on which the
composite `h` does not vanish, and contracts `L' ⊠ L''` with linear forms: for a linear form
`l` on `L''` that vanishes outside one degree, `x ↦ (id ⊗ l) (h (x ⊗ q))` is a morphism from
`P` to a shift of `L'`, and likewise on the other side. A suitable choice makes both morphisms
nonzero, and two projectives with local endomorphism rings that map nontrivially to the same
graded simple module are isomorphic.

## Main definitions

* `TensorProduct.sliceRight l`, `TensorProduct.sliceLeft μ`: the contractions
  `v ⊗ w ↦ l(w) v` and `v ⊗ w ↦ μ(v) w` of a tensor product with a linear form on a factor.
* `GradedModuleCatB.Base.proj M a`: the homogeneous component of degree `a`, as a linear map
  over the ground ring.

## Main results

* `GradedModuleCatB.exists_hom_shift_apply_ne_zero`: a morphism `P ⊠ Q ⟶ M ⊠ N` that does not
  vanish on a tensor `p ⊗ q` of homogeneous elements gives morphisms `P ⟶ M{r}` and
  `Q ⟶ N{-r}` that do not vanish at `p` and at `q`.
* `GradedModuleCatB.exists_iso_shift_of_outer_iso`: the factors of an outer product of
  projectives with local endomorphism rings are determined up to opposite shifts.
-/

universe u v w

open CategoryTheory

open scoped TensorProduct

namespace TensorProduct

section Slice

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The contraction of the second factor of `V ⊗ W` with a linear form `l` on `W`: the linear
map `V ⊗ W → V` that sends `v ⊗ w` to `l(w) v`. -/
noncomputable def sliceRight (l : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ l.lTensor V

/-- The contraction with `l` sends `v ⊗ w` to `l(w) v`. -/
theorem sliceRight_tmul (l : W →ₗ[k] k) (v : V) (w : W) :
    sliceRight l (v ⊗ₜ[k] w) = l w • v :=
  rfl

/-- The contraction of the first factor of `V ⊗ W` with a linear form `μ` on `V`: the linear
map `V ⊗ W → W` that sends `v ⊗ w` to `μ(v) w`. -/
noncomputable def sliceLeft (μ : V →ₗ[k] k) : V ⊗[k] W →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap ∘ₗ μ.rTensor W

/-- The contraction with `μ` sends `v ⊗ w` to `μ(v) w`. -/
theorem sliceLeft_tmul (μ : V →ₗ[k] k) (v : V) (w : W) :
    sliceLeft μ (v ⊗ₜ[k] w) = μ v • w :=
  rfl

/-- The contractions of the two factors commute: both `l ∘ (μ ⊗ id)` and `μ ∘ (id ⊗ l)` are
the linear form `μ ⊗ l`. -/
theorem apply_sliceLeft (l : W →ₗ[k] k) (μ : V →ₗ[k] k) (t : V ⊗[k] W) :
    l (sliceLeft μ t) = μ (sliceRight l t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul v w =>
    rw [sliceLeft_tmul, sliceRight_tmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- A nonzero element of `V ⊗ W`, for `W` free, has a nonzero contraction with a linear form
on `W`. -/
theorem exists_sliceRight_ne_zero [Module.Free k W] {t : V ⊗[k] W} (ht : t ≠ 0) :
    ∃ l : W →ₗ[k] k, sliceRight l t ≠ 0 := by
  classical
  by_contra h
  push Not at h
  refine ht ((equivFinsuppOfBasisRight (Module.Free.chooseBasis k W)).map_eq_zero_iff.1
    (Finsupp.ext fun β => ?_))
  rw [equivFinsuppOfBasisRight_apply]
  exact h ((Module.Free.chooseBasis k W).coord β)

end Slice

section OuterAction

variable {k A B M N : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

/-- The contraction of `M ⊗ N` with a linear form on `N` commutes with the action of `A`. -/
theorem sliceRight_outerAction (l : N →ₗ[k] k) (a : A) (t : M ⊗[k] N) :
    sliceRight l (outerAction k A B M N (a ⊗ₜ[k] 1) t) = a • sliceRight l t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul m n =>
    rw [outerAction_tmul_tmul, one_smul, sliceRight_tmul, sliceRight_tmul, smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

/-- The contraction of `M ⊗ N` with a linear form on `M` commutes with the action of `B`. -/
theorem sliceLeft_outerAction (μ : M →ₗ[k] k) (b : B) (t : M ⊗[k] N) :
    sliceLeft μ (outerAction k A B M N (1 ⊗ₜ[k] b) t) = b • sliceLeft μ t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul m n =>
    rw [outerAction_tmul_tmul, one_smul, sliceLeft_tmul, sliceLeft_tmul, smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]

end OuterAction

end TensorProduct

namespace GradedModuleCatB

section Shift

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A shift of a graded module with local endomorphism ring has a local endomorphism ring:
`CategoryTheory.isLocalRing_end_shift` for the module `M.shift a`. -/
theorem isLocalRing_end_shift {M : GradedModuleCatB 𝒜} (hM : IsLocalRing (End M)) (a : ℤ) :
    IsLocalRing (End (M.shift a)) :=
  CategoryTheory.isLocalRing_end_shift M a

end Shift

section Proj

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (M : GradedModuleCatB 𝒜)

/-- The homogeneous component of degree `a` of the elements of a graded module over a graded
`k`-algebra, as a `k`-linear map. -/
noncomputable def Base.proj (a : ℤ) : Base M →ₗ[k] Base M :=
  letI := (Base.isInternal_deg M).chooseDecomposition
  (Base.deg M a).subtype ∘ₗ DirectSum.component k ℤ (fun i => Base.deg M i) a ∘ₗ
    (DirectSum.decomposeLinearEquiv (Base.deg M)).toLinearMap

/-- The component of degree `a` has degree `a`. -/
theorem Base.proj_mem (a : ℤ) (x : Base M) : Base.proj M a x ∈ Base.deg M a := by
  let _ := (Base.isInternal_deg M).chooseDecomposition
  exact SetLike.coe_mem (DirectSum.decompose (Base.deg M) x a)

variable {M}

/-- An element of degree `a` is its own component of degree `a`. -/
theorem Base.proj_of_mem {a : ℤ} {x : Base M} (hx : x ∈ Base.deg M a) :
    Base.proj M a x = x := by
  let _ := (Base.isInternal_deg M).chooseDecomposition
  exact DirectSum.decompose_of_mem_same (Base.deg M) hx

/-- An element of degree `c` has no component of another degree. -/
theorem Base.proj_of_mem_ne {a c : ℤ} {x : Base M} (hx : x ∈ Base.deg M c) (h : c ≠ a) :
    Base.proj M a x = 0 := by
  let _ := (Base.isInternal_deg M).chooseDecomposition
  exact DirectSum.decompose_of_mem_ne (Base.deg M) hx h

/-- A nonzero element has a nonzero homogeneous component. -/
theorem Base.exists_proj_ne_zero {x : Base M} (hx : x ≠ 0) : ∃ a, Base.proj M a x ≠ 0 := by
  classical
  let _ := (Base.isInternal_deg M).chooseDecomposition
  by_contra h
  push Not at h
  refine hx ?_
  rw [← DirectSum.sum_support_decompose (Base.deg M) x]
  exact Finset.sum_eq_zero fun a _ => h a

end Proj

section Slice

variable {k : Type v} [CommRing k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ] {P M : GradedModuleCatB 𝒜} {Q N : GradedModuleCatB ℬ}

/-- On the elements of degree `d` of `M ⊠ N`, the contraction with the part of degree `b` of a
linear form on `N` is the component of degree `d - b` of the contraction with the form. -/
theorem sliceRight_comp_proj (l : Base N →ₗ[k] k) (b : ℤ) {d : ℤ} {t : Base M ⊗[k] Base N}
    (ht : t ∈ Submodule.tensorGrading (Base.deg M) (Base.deg N) d) :
    TensorProduct.sliceRight (l ∘ₗ Base.proj N b) t =
      Base.proj M (d - b) (TensorProduct.sliceRight l t) := by
  refine Submodule.tensorGrading_induction_add (P := Base.deg M) (Q := Base.deg N)
    (p := fun t => TensorProduct.sliceRight (l ∘ₗ Base.proj N b) t =
      Base.proj M (d - b) (TensorProduct.sliceRight l t)) ?_ ?_ ?_ ht
  · rw [map_zero, map_zero, map_zero]
  · intro i j hij m hm n hn
    rw [TensorProduct.sliceRight_tmul, TensorProduct.sliceRight_tmul, LinearMap.comp_apply,
      map_smul]
    by_cases hb : j = b
    · have hi : d - b = i := by omega
      rw [hi, ← hb, Base.proj_of_mem hn, Base.proj_of_mem hm]
    · have hi : i ≠ d - b := by omega
      rw [Base.proj_of_mem_ne hn hb, Base.proj_of_mem_ne hm hi, map_zero, zero_smul, smul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, map_add, map_add]

/-- On the elements of degree `d` of `M ⊠ N`, the contraction with the part of degree `a` of a
linear form on `M` is the component of degree `d - a` of the contraction with the form. -/
theorem sliceLeft_comp_proj (μ : Base M →ₗ[k] k) (a : ℤ) {d : ℤ} {t : Base M ⊗[k] Base N}
    (ht : t ∈ Submodule.tensorGrading (Base.deg M) (Base.deg N) d) :
    TensorProduct.sliceLeft (μ ∘ₗ Base.proj M a) t =
      Base.proj N (d - a) (TensorProduct.sliceLeft μ t) := by
  refine Submodule.tensorGrading_induction_add (P := Base.deg M) (Q := Base.deg N)
    (p := fun t => TensorProduct.sliceLeft (μ ∘ₗ Base.proj M a) t =
      Base.proj N (d - a) (TensorProduct.sliceLeft μ t)) ?_ ?_ ?_ ht
  · rw [map_zero, map_zero, map_zero]
  · intro i j hij m hm n hn
    rw [TensorProduct.sliceLeft_tmul, TensorProduct.sliceLeft_tmul, LinearMap.comp_apply,
      map_smul]
    by_cases ha : i = a
    · have hj : d - a = j := by omega
      rw [hj, ← ha, Base.proj_of_mem hm, Base.proj_of_mem hn]
    · have hj : j ≠ d - a := by omega
      rw [Base.proj_of_mem_ne hm ha, Base.proj_of_mem_ne hn hj, map_zero, zero_smul, smul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, map_add, map_add]

/-- For a morphism `h : P ⊠ Q ⟶ M ⊠ N`, an element `q` of degree `j` of `Q` and a linear form
`l` on `N`, the map `x ↦ (id ⊗ l') (h (x ⊗ q))`, where `l'` is the part of degree `j + r` of
`l`, is a morphism from `P` to `M{r}`. -/
theorem exists_hom_shift_sliceRight (h : outer P Q ⟶ outer M N) {j : ℤ} {q : Q}
    (hq : q ∈ Q.deg j) (l : Base N →ₗ[k] k) (r : ℤ) :
    ∃ F : P ⟶ M.shift r, ∀ x : P, F.1 x =
      TensorProduct.sliceRight (l ∘ₗ Base.proj N (j + r)) (h.1 (outerMk P Q x q)) := by
  refine ⟨⟨{ toFun := fun x =>
      (TensorProduct.sliceRight (l ∘ₗ Base.proj N (j + r)) (h.1 (outerMk P Q x q)) : Base M)
             map_add' := fun x y => ?_
             map_smul' := fun a x => ?_ }, fun n x hx => ?_⟩, fun x => rfl⟩
  · rw [map_add, AddMonoidHom.add_apply, map_add]
    exact map_add (TensorProduct.sliceRight (V := Base M) (l ∘ₗ Base.proj N (j + r))) _ _
  · have h1 : h.1 (outerMk P Q (a • x) q) = (a ⊗ₜ[k] (1 : B)) • h.1 (outerMk P Q x q) := by
      rw [← map_smul, outerMk_smul, one_smul]
    rw [RingHom.id_apply, h1]
    exact TensorProduct.sliceRight_outerAction (M := Base M) (N := Base N) _ a _
  · have h1 := sliceRight_comp_proj l (j + r) (h.2 _ _ (outerMk_mem_deg hx hq))
    have h2 : n + j - (j + r) = n - r := by ring
    rw [h2] at h1
    change TensorProduct.sliceRight (l ∘ₗ Base.proj N (j + r)) (h.1 (outerMk P Q x q)) ∈
      Base.deg M (n - r)
    rw [h1]
    exact Base.proj_mem M (n - r) _

/-- For a morphism `h : P ⊠ Q ⟶ M ⊠ N`, an element `p` of degree `i` of `P` and a linear form
`μ` on `M`, the map `y ↦ (μ' ⊗ id) (h (p ⊗ y))`, where `μ'` is the part of degree `i - r` of
`μ`, is a morphism from `Q` to `N{-r}`. -/
theorem exists_hom_shift_sliceLeft (h : outer P Q ⟶ outer M N) {i : ℤ} {p : P}
    (hp : p ∈ P.deg i) (μ : Base M →ₗ[k] k) (r : ℤ) :
    ∃ G : Q ⟶ N.shift (-r), ∀ y : Q, G.1 y =
      TensorProduct.sliceLeft (μ ∘ₗ Base.proj M (i - r)) (h.1 (outerMk P Q p y)) := by
  refine ⟨⟨{ toFun := fun y =>
      (TensorProduct.sliceLeft (μ ∘ₗ Base.proj M (i - r)) (h.1 (outerMk P Q p y)) : Base N)
             map_add' := fun x y => ?_
             map_smul' := fun b y => ?_ }, fun n y hy => ?_⟩, fun y => rfl⟩
  · rw [map_add, map_add]
    exact map_add (TensorProduct.sliceLeft (W := Base N) (μ ∘ₗ Base.proj M (i - r))) _ _
  · have h1 : h.1 (outerMk P Q p (b • y)) = ((1 : A) ⊗ₜ[k] b) • h.1 (outerMk P Q p y) := by
      rw [← map_smul, outerMk_smul, one_smul]
    rw [RingHom.id_apply, h1]
    exact TensorProduct.sliceLeft_outerAction (M := Base M) (N := Base N) _ b _
  · have h1 := sliceLeft_comp_proj μ (i - r) (h.2 _ _ (outerMk_mem_deg hp hy))
    have h2 : i + n - (i - r) = n - -r := by ring
    rw [h2] at h1
    change TensorProduct.sliceLeft (μ ∘ₗ Base.proj M (i - r)) (h.1 (outerMk P Q p y)) ∈
      Base.deg N (n - -r)
    rw [h1]
    exact Base.proj_mem N (n - -r) _

end Slice

section Pair

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ]

/-- A morphism `h : P ⊠ Q ⟶ M ⊠ N` that does not vanish on a tensor `p ⊗ q` of homogeneous
elements yields, for some integer `r`, a morphism `P ⟶ M{r}` that does not vanish at `p` and a
morphism `Q ⟶ N{-r}` that does not vanish at `q`. -/
theorem exists_hom_shift_apply_ne_zero {P M : GradedModuleCatB 𝒜} {Q N : GradedModuleCatB ℬ}
    (h : outer P Q ⟶ outer M N) {i j : ℤ} {p : P} {q : Q} (hp : p ∈ P.deg i)
    (hq : q ∈ Q.deg j) (hpq : h.1 (outerMk P Q p q) ≠ 0) :
    ∃ (r : ℤ) (F : P ⟶ M.shift r) (G : Q ⟶ N.shift (-r)), F.1 p ≠ 0 ∧ G.1 q ≠ 0 := by
  have hw : h.1 (outerMk P Q p q) ∈
      Submodule.tensorGrading (Base.deg M) (Base.deg N) (i + j) :=
    h.2 _ _ (outerMk_mem_deg hp hq)
  obtain ⟨l, hl⟩ := TensorProduct.exists_sliceRight_ne_zero (V := Base M) (W := Base N) hpq
  obtain ⟨a, ha⟩ := Base.exists_proj_ne_zero hl
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero k ha
  have h1 : TensorProduct.sliceRight (l ∘ₗ Base.proj N (j + (i - a))) (h.1 (outerMk P Q p q)) =
      Base.proj M a (TensorProduct.sliceRight l (h.1 (outerMk P Q p q))) := by
    rw [sliceRight_comp_proj l _ hw]
    congr 2
    ring
  obtain ⟨F, hF⟩ := exists_hom_shift_sliceRight h hq l (i - a)
  obtain ⟨G, hG⟩ := exists_hom_shift_sliceLeft h hp μ (i - a)
  refine ⟨i - a, F, G, ?_, fun h0 => hμ ?_⟩
  · rw [hF, h1]
    exact ha
  · have h3 : TensorProduct.sliceLeft (μ ∘ₗ Base.proj M (i - (i - a)))
        (h.1 (outerMk P Q p q)) = (0 : Base N) := (hG q).symm.trans h0
    have h2 := TensorProduct.apply_sliceLeft (l ∘ₗ Base.proj N (j + (i - a)))
      (μ ∘ₗ Base.proj M a) (h.1 (outerMk P Q p q))
    rw [sub_sub_cancel] at h3
    rw [h3, map_zero, h1, LinearMap.comp_apply, Base.proj_of_mem (Base.proj_mem M a _)] at h2
    exact h2.symm

/-- An isomorphism `P ⊠ Q ≅ P' ⊠ Q'` of outer products of finitely generated projectives with
local endomorphism rings comes from isomorphisms of the factors up to opposite shifts. -/
theorem exists_iso_shift_of_outer_iso {P P' : GradedModuleCatB 𝒜} {Q Q' : GradedModuleCatB ℬ}
    (hP : isFGProjective 𝒜 P) (hP' : isFGProjective 𝒜 P') (hQ : isFGProjective ℬ Q)
    (hQ' : isFGProjective ℬ Q') (hlocP : IsLocalRing (End P)) (hlocP' : IsLocalRing (End P'))
    (hlocQ : IsLocalRing (End Q)) (hlocQ' : IsLocalRing (End Q')) (e : outer P Q ≅ outer P' Q') :
    ∃ r : ℤ, Nonempty (P ≅ P'.shift r) ∧ Nonempty (Q ≅ Q'.shift (-r)) := by
  have hL' : P'.top.IsSimple := isSimple_top hP'
  have hL'' : Q'.top.IsSimple := isSimple_top hQ'
  obtain ⟨x', hx'⟩ := hL'.1
  obtain ⟨y', hy'⟩ := hL''.1
  obtain ⟨p', rfl⟩ := topπ_surjective P' x'
  obtain ⟨q', rfl⟩ := topπ_surjective Q' y'
  -- the tensor of the classes of `p'` and `q'` in the tops is not zero
  have h0 : (e.inv ≫ e.hom ≫ outerMap (topπ P') (topπ Q')).1 (outerMk P' Q' p' q') ≠ 0 := by
    rw [Iso.inv_hom_id_assoc, outerMap_outerMk]
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k
      (V := Base Q'.top) (x := (topπ Q').1 q') hy'
    intro h
    have h1 : TensorProduct.sliceRight l ((show Base P'.top from (topπ P').1 p') ⊗ₜ[k]
        (show Base Q'.top from (topπ Q').1 q')) = 0 :=
      (congrArg (TensorProduct.sliceRight (V := Base P'.top) l) h).trans (map_zero _)
    rw [TensorProduct.sliceRight_tmul] at h1
    exact (smul_eq_zero.1 h1).elim hl hx'
  -- hence the composite `P ⊠ Q ⟶ P'.top ⊠ Q'.top` does not vanish on some tensor of
  -- homogeneous elements
  obtain ⟨i, j, p, q, hp, hq, hpq⟩ : ∃ (i j : ℤ) (p : P) (q : Q), p ∈ P.deg i ∧ q ∈ Q.deg j ∧
      (e.hom ≫ outerMap (topπ P') (topπ Q')).1 (outerMk P Q p q) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (outer_induction
      (motive := fun z => (e.hom ≫ outerMap (topπ P') (topπ Q')).1 z = 0) (map_zero _)
      (fun i j p q hp hq => hcon i j p q hp hq)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) _)
  obtain ⟨r, F, G, hF, hG⟩ := exists_hom_shift_apply_ne_zero _ hp hq hpq
  refine ⟨r, ?_, ?_⟩
  · exact nonempty_iso_of_hom_ne_zero hP ((isFGProjective_shift_iff r P').2 hP') hlocP
      (isLocalRing_end_shift hlocP' r) (hL'.shift r) F ((shiftFunctor 𝒜 r).map (topπ P'))
      (fun h => hF (by rw [h]; rfl))
      (fun h => hx' (congrArg (fun t : P'.shift r ⟶ P'.top.shift r => t.1 p') h))
  · exact nonempty_iso_of_hom_ne_zero hQ ((isFGProjective_shift_iff (-r) Q').2 hQ') hlocQ
      (isLocalRing_end_shift hlocQ' (-r)) (hL''.shift (-r)) G
      ((shiftFunctor ℬ (-r)).map (topπ Q')) (fun h => hG (by rw [h]; rfl))
      (fun h => hy' (congrArg (fun t : Q'.shift (-r) ⟶ Q'.top.shift (-r) => t.1 q') h))

end Pair

end GradedModuleCatB
