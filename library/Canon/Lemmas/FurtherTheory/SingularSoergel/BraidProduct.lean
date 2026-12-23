import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Canon.Soergel.Singular.BraidComplex

/-!
# The complex of a product of coloured braid words

The complex of singular Soergel bimodules of a word `u v` is the tensor product of that of `u`
and that of `v`, in this order, over the ring of the colours at the end of `u`.

## Main results

* `FurtherTheory.SingularSoergel.endColours_append`: the colours at the end of `u v`.
* `FurtherTheory.SingularSoergel.braidComplex_append`: `F(u v) = F(u) ⊗ F(v)`.
-/

noncomputable section

namespace FurtherTheory.SingularSoergel

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid.BraidGroup

variable {k : Type} [CommRing k] {ι κ μ ν : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  {wn : ν → ℤ}

/-- Two complexes of graded bimodules are isomorphic: a bijection commutes with both actions and
the differentials and keeps both degrees. -/
def IsIsomorphic (M N : GradedBimoduleComplex k wl wr) : Prop :=
  ∃ e : M.carrier ≃ₗ[k] N.carrier, IsBimodHom M N 0 0 e.toLinearMap ∧ ∀ m, e (M.d m) = N.d (e m)

namespace IsIsomorphic

variable {M N P : GradedBimoduleComplex k wl wr}

/-- Every complex is isomorphic to itself. -/
protected theorem refl (M : GradedBimoduleComplex k wl wr) : IsIsomorphic M M :=
  ⟨LinearEquiv.refl k _, IsBimodHom.id M, fun _ => rfl⟩

/-- Isomorphy is symmetric. -/
protected theorem symm (h : IsIsomorphic M N) : IsIsomorphic N M := by
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e.symm, he.symm, fun m => e.injective (by simp [hd])⟩

/-- Isomorphy is transitive. -/
protected theorem trans (h : IsIsomorphic M N) (h' : IsIsomorphic N P) : IsIsomorphic M P := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨e', he', hd'⟩ := h'
  exact ⟨e.trans e', (he'.comp he).congr_deg (add_zero 0) (add_zero 0), fun m => by simp [hd, hd']⟩

/-- Isomorphic complexes are homotopy equivalent. -/
theorem htpyEquiv (h : IsIsomorphic M N) : HtpyEquiv M N := by
  obtain ⟨e, he, hd⟩ := h
  exact HtpyEquiv.ofEquiv e he hd

end IsIsomorphic

/-- The tensor product with a fixed complex on the left respects isomorphy. -/
theorem IsIsomorphic.tensorLeft (A : GradedBimoduleComplex k wl wm)
    {M N : GradedBimoduleComplex k wm wr} (h : IsIsomorphic M N) :
    IsIsomorphic (A.tensor M) (A.tensor N) := by
  obtain ⟨e, he, hd⟩ := h
  refine ⟨LinearEquiv.ofLinearMap
    (tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl)
    (tensorMap LinearMap.id e.symm.toLinearMap (fun _ _ => rfl) he.symm.xl)
    (tensor_ext _ _ fun a m => by simp) (tensor_ext _ _ fun a m => by simp),
    ((IsBimodHom.id A).tensorMap he).congr_deg (add_zero 0) (add_zero 0), fun t => ?_⟩
  refine LinearMap.congr_fun (tensor_ext A M
    (f := tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl ∘ₗ (A.tensor M).d)
    (g := (A.tensor N).d ∘ₗ tensorMap LinearMap.id e.toLinearMap (fun _ _ => rfl) he.xl)
    fun a m => ?_) t
  have := hd m
  simp [tensor_d_tmul, this]

/-- The tensor product is associative up to isomorphism. -/
theorem isIsomorphic_assoc (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)
    (P : GradedBimoduleComplex k wr wn) :
    IsIsomorphic ((M.tensor N).tensor P) (M.tensor (N.tensor P)) := by
  have key : ∀ {f : ((M.tensor N).tensor P).carrier →ₗ[k] ((M.tensor N).tensor P).carrier}
      {g : (M.tensor (N.tensor P)).carrier →ₗ[k] (M.tensor (N.tensor P)).carrier},
      (∀ m m' p, assocEquiv M N P (f (tmul (M.tensor N) P (tmul M N m m') p)) =
        g (tmul M (N.tensor P) m (tmul N P m' p))) →
      ∀ t, assocEquiv M N P (f t) = g (assocEquiv M N P t) := fun {f g} h t =>
    LinearMap.congr_fun (tensor_ext_left M N P (f := (assocEquiv M N P).toLinearMap ∘ₗ f)
      (g := g ∘ₗ (assocEquiv M N P).toLinearMap) h) t
  refine ⟨assocEquiv M N P, ⟨fun i => key fun m m' p => by simp, fun i => key fun m m' p => by simp,
    fun a b t ht => ?_⟩, key fun m m' p => ?_⟩
  · rw [add_zero, add_zero]
    refine tensor_piece_le (M.tensor N) P
      (S := ((M.tensor (N.tensor P)).piece a b).comap (assocEquiv M N P).toLinearMap)
      (fun p q u x hu hx => ?_) ht
    refine tensor_piece_le M N (S := ((M.tensor (N.tensor P)).piece a b).comap
      ((assocEquiv M N P).toLinearMap ∘ₗ (tmulₗ (M.tensor N) P).flip x))
      (fun p' q' m m' hm hm' => ?_) hu
    have h := tmul_mem_piece M (N.tensor P) hm (tmul_mem_piece N P hm' hx)
    rwa [show p' + (p - p' + (a - p)) = a by ring, show q' + (q - q' + (b - q)) = b by ring] at h
  · simp only [tensor_d_tmul, tensor_sign_tmul, add_tmul, tmul_add, map_add, assocEquiv_tmul]
    abel

/-- The ring is a left unit of the tensor product up to isomorphism. -/
theorem isIsomorphic_leftUnit (M : GradedBimoduleComplex k wl wr) :
    IsIsomorphic M ((regularGraded k wl).tensor M) := by
  refine ⟨leftUnitEquiv M, ⟨fun i m => ?_, fun _ _ => rfl, fun p q m hm => ?_⟩, fun m => ?_⟩
  · change tmul _ M (ofPoly k wl 1) (M.xl i m) = tmul _ M ((regularGraded k wl).xl i _) m
    rw [← xr_tmul]
    rfl
  · rw [add_zero, add_zero]
    have := tmul_mem_piece (regularGraded k wl) M ofPoly_one_mem hm
    rwa [zero_add, zero_add] at this
  · change tmul _ M (ofPoly k wl 1) (M.d m) =
      ((regularGraded k wl).tensor M).d (tmul _ M (ofPoly k wl 1) m)
    rw [tensor_d_tmul, sign_ofPoly_one, regular_d, zero_tmul, zero_add]

section Words

variable {n : ℕ}

/-- A complex whose right ring is that of the colours `c`, when `c` is written in another way. -/
def recolour {c c' : Fin n → ℕ} (h : c = c') (M : GradedBimoduleComplex k wl (colourWeight c)) :
    GradedBimoduleComplex k wl (colourWeight c') := h ▸ M

/-- Recolouring commutes with the tensor product. -/
theorem recolour_tensor {c c' : Fin n → ℕ} (h : c = c') (A : GradedBimoduleComplex k wl wm)
    (M : GradedBimoduleComplex k wm (colourWeight c)) :
    recolour h (A.tensor M) = A.tensor (recolour h M) := by
  subst h
  rfl

/-- The colours at the end of a product of words are those after the second word from those after
the first. -/
theorem endColours_append (u v : List (Fin (n - 1) × Bool)) (c : Fin n → ℕ) :
    endColours (u ++ v) c = endColours v (endColours u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons l u ih => exact ih _

/-- The complex of a product of coloured braid words is the tensor product of the complexes of the
two words, in the same order, over the ring of the colours between them. -/
theorem braidComplex_append (u v : List (Fin (n - 1) × Bool)) (c : Fin n → ℕ) :
    IsIsomorphic (recolour (endColours_append u v c) (braidComplex k c (u ++ v)))
      ((braidComplex k c u).tensor (braidComplex k (endColours u c) v)) := by
  induction u generalizing c with
  | nil => exact isIsomorphic_leftUnit _
  | cons l u ih =>
    obtain ⟨j, e⟩ := l
    have h := (ih (c ∘ adjSwap n j)).tensorLeft (letterComplex c j k e)
    rw [← recolour_tensor] at h
    exact h.trans (isIsomorphic_assoc _ _ _).symm

end Words

end FurtherTheory.SingularSoergel
