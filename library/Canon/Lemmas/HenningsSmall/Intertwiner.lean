/-
Elements of tensor powers that intertwine coproducts along lists up to a formal Cartan factor.
-/
import Canon.Lemmas.HenningsSmall.CoproductList
import Canon.Lemmas.HenningsSmall.Reduction

/-!
# Intertwiners

An intertwiner from a list `l` to a list `l'` is an element `Θ` of a tensor power of a graded
bialgebra with a symmetric matrix `X` such that `Θ` followed by the formal factor of `X` carries
the coproduct along `l` to that along `l'`. Braids give such elements.

## Main definitions

* `HenningsSmall.Intertwiner`: the structure, with `id`, `comp` and `pad`.
* `HenningsSmall.Intertwiner.ev`: its image under a reduction.

## Main results

* `HenningsSmall.Intertwiner.ev_comp`: images multiply.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function WithConv Coalgebra

namespace HenningsSmall

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace CartanGrading

variable (D : CartanGrading q 𝒜)

/-- The conjugation by the zero matrix is the identity. -/
theorem conjLinear_zero (x : ⨂[k] _ : ι, A) :
    D.conjLinear (0 : Matrix ι ι ℤ) x = x := by
  revert x
  refine induction_homogeneous 𝒜 (fun d a ha => ?_) (by simp)
    (fun u v hu hv => by simp only [map_add, hu, hv]) (fun c u hu => by simp only [map_smul, hu])
  have h1 : D.KzVec (0 : ι → ℤ) = 1 := by
    simp only [KzVec, Pi.zero_apply, D.Kz_zero]
    rfl
  rw [D.conjLinear_tprod _ ha]
  simp [h1]

/-- The conjugations add up. -/
theorem conjLinear_conjLinear (X Y : Matrix ι ι ℤ) (x : ⨂[k] _ : ι, A) :
    D.conjLinear X (D.conjLinear Y x) = D.conjLinear (X + Y) x := by
  revert x
  refine induction_homogeneous 𝒜 (fun d a ha => ?_) (by simp)
    (fun u v hu hv => by simp only [map_add, hu, hv]) (fun c u hu => by simp only [map_smul, hu])
  have hb : ∀ p, (fun p => a p * D.Kz ((-(Y *ᵥ d)) p)) p ∈ 𝒜 (d p) := fun p => by
    simpa using SetLike.mul_mem_graded (ha p) (D.Kz_mem ((-(Y *ᵥ d)) p))
  rw [D.conjLinear_tprod Y ha, map_smul, KzVec, PiTensorProduct.tprod_mul_tprod,
    show a * (fun p => D.Kz ((-(Y *ᵥ d)) p)) = fun p => a p * D.Kz ((-(Y *ᵥ d)) p) from rfl,
    D.conjLinear_tprod X hb, D.conjLinear_tprod _ ha, smul_smul, ← qp_add]
  rw [show (fun p => a p * D.Kz ((-(Y *ᵥ d)) p)) = a * (fun p => D.Kz ((-(Y *ᵥ d)) p)) from rfl,
    ← PiTensorProduct.tprod_mul_tprod, mul_assoc, ← KzVec, ← D.KzVec_add]
  congr 2
  · rw [add_mulVec, dotProduct_add]
    ring
  · rw [add_mulVec]
    abel_nf

omit [Fintype ι] in
/-- The degrees of a bead. -/
theorem mulSingle_mem {p : ι} {d : ℤ} {a : A} (ha : a ∈ 𝒜 d) (r : ι) :
    (Pi.mulSingle p a : ι → A) r ∈ 𝒜 ((Pi.single p d : ι → ℤ) r) := by
  rcases eq_or_ne r p with rfl | hr
  · simpa using ha
  · simpa [hr] using SetLike.one_mem_graded 𝒜

/-- The conjugation of a homogeneous bead. -/
theorem conjLinear_bead (X : Matrix ι ι ℤ) {p : ι} {d : ℤ} {a : A} (ha : a ∈ 𝒜 d) :
    D.conjLinear X (bead k p a) =
      qp q (-(d * d * X p p)) • (bead k p a * D.KzVec fun r => -(d * X r p)) := by
  rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    D.conjLinear_tprod X (mulSingle_mem ha)]
  have hv : (X *ᵥ Pi.single p d) = fun r => d * X r p := by
    funext r
    simp [mul_comm]
  congr 2
  · rw [hv, single_dotProduct]
    ring
  · rw [hv]
    rfl

/-- A matrix with a zero column fixes the beads at that index. -/
theorem conjLinear_bead_eq_self {X : Matrix ι ι ℤ} {p : ι} (h : ∀ r, X r p = 0) (a : A) :
    D.conjLinear X (bead k p a) = bead k p a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, map_zero]
  | homogeneous a =>
    rw [D.conjLinear_bead X a.2]
    simp [h, KzVec, D.Kz_zero, ← Pi.one_def]
  | add a b ha hb => simp only [map_add, ha, hb]

end CartanGrading

/-- An element that, followed by the formal factor of a symmetric matrix, carries the coproduct
along `l` to that along `l'`. -/
structure Intertwiner (D : CartanGrading q 𝒜) (l l' : List ι) where
  /-- The element. -/
  Θ : ⨂[k] _ : ι, A
  /-- The matrix. -/
  X : Matrix ι ι ℤ
  isSymm : X.IsSymm
  intertwines : ∀ a : A,
    Θ * D.conjLinear X (coprodList k A l a) = coprodList k A l' a * Θ

namespace Intertwiner

variable {D : CartanGrading q 𝒜} {l l' l'' : List ι}

/-- The identity. -/
def id (D : CartanGrading q 𝒜) (l : List ι) : Intertwiner D l l where
  Θ := 1
  X := 0
  isSymm := Matrix.isSymm_zero
  intertwines a := by rw [one_mul, mul_one, D.conjLinear_zero]

/-- The composite. -/
def comp (f : Intertwiner D l' l'') (g : Intertwiner D l l') : Intertwiner D l l'' where
  Θ := f.Θ * D.conjLinear f.X g.Θ
  X := f.X + g.X
  isSymm := f.isSymm.add g.isSymm
  intertwines a := by
    rw [mul_assoc, ← D.conjLinear_conjLinear, ← D.conjLinear_mul f.isSymm, g.intertwines,
      D.conjLinear_mul f.isSymm, ← mul_assoc, f.intertwines, mul_assoc]

/-- The element of the composite. -/
@[simp] theorem comp_Θ (f : Intertwiner D l' l'') (g : Intertwiner D l l') :
    (f.comp g).Θ = f.Θ * D.conjLinear f.X g.Θ := rfl

/-- The matrix of the composite. -/
@[simp] theorem comp_X (f : Intertwiner D l' l'') (g : Intertwiner D l l') :
    (f.comp g).X = f.X + g.X := rfl

/-- An intertwiner between longer lists, when the element and the matrix do not touch the added
indices. -/
def pad (f : Intertwiner D l l') (u w : List ι)
    (hΘ : ∀ p ∈ u, ∀ a : A, Commute f.Θ (bead k p a))
    (hu : ∀ p ∈ u, ∀ r, f.X r p = 0) (hw : ∀ p ∈ w, ∀ r, f.X r p = 0)
    (hΘw : ∀ p ∈ w, ∀ a : A, Commute f.Θ (bead k p a)) :
    Intertwiner D (u ++ l ++ w) (u ++ l' ++ w) where
  Θ := f.Θ
  X := f.X
  isSymm := f.isSymm
  intertwines a := by
    have fix : ∀ {m : List ι}, (∀ p ∈ m, ∀ r, f.X r p = 0) → ∀ a,
        D.conjLinear f.X (coprodList k A m a) = coprodList k A m a := by
      intro m hm
      induction m with
      | nil =>
        intro a
        rw [coprodList_nil]
        exact (D.conj f.X f.isSymm).commutes _
      | cons p m ih =>
        intro a
        rw [coprodList_cons a, map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [D.conjLinear_mul f.isSymm, D.conjLinear_bead_eq_self (hm p List.mem_cons_self),
            ih fun r hr => hm r (List.mem_cons_of_mem _ hr)]
    have cu := commute_coprodList hΘ
    have cw := commute_coprodList hΘw
    rw [coprodList_append a, coprodList_append a, map_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.conjLinear_mul f.isSymm, fix hw, coprodList_append _, coprodList_append _,
      map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.conjLinear_mul f.isSymm, fix hu, ← mul_assoc, ← mul_assoc, (cu _).eq,
      mul_assoc (coprodList k A u _) f.Θ, f.intertwines, ← mul_assoc, mul_assoc _ f.Θ, (cw _).eq,
      ← mul_assoc]

variable {H : Type*} [Semiring H] [Algebra k H] {ℓ : ℕ} [NeZero ℓ] (r : CartanReduction D H ℓ)

/-- The image under a reduction. -/
def ev (f : Intertwiner D l l') : ⨂[k] _ : ι, H := r.redPi ι f.Θ * r.gauss f.X

/-- The image of the identity. -/
theorem ev_id : (Intertwiner.id D l).ev r = 1 := by simp [ev, Intertwiner.id, r.gauss_zero]

/-- Images multiply. -/
theorem ev_comp (f : Intertwiner D l' l'') (g : Intertwiner D l l') :
    (f.comp g).ev r = f.ev r * g.ev r := by
  rw [ev, ev, ev, comp_Θ, comp_X, map_mul, r.gauss_add, mul_assoc (r.redPi ι f.Θ),
    ← mul_assoc _ (r.gauss f.X), ← r.gauss_mul_redPi f.isSymm, mul_assoc, mul_assoc]

end Intertwiner

end HenningsSmall
