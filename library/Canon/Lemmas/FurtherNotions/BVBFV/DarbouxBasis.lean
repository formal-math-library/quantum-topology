/-
Darboux bases exist, and those of two spaces give one of the product.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian
import Canon.Lemmas.FurtherNotions.BVBFV.OddSymplecticSpaces

/-!
# Darboux bases

Every odd symplectic space has a Darboux basis.  Darboux bases of two spaces are together one of
their product, so the Laplacian of the product is the sum of those of the factors.

## Main results

* `FurtherNotions.OddSymplectic.exists_isDarbouxBasis`
* `FurtherNotions.OddSymplectic.exists_isDarbouxBasis_even`
* `FurtherNotions.OddSymplectic.IsDarbouxBasis.prod`
* `FurtherNotions.OddSymplectic.IsDarbouxBasis.laplacian_prodForm`
-/

open Module BVBFV

universe u w

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}

/-- A Darboux basis with another index set. -/
theorem IsDarbouxBasis.comp_equiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {deg deg' : ι → ℤ}
    {x : ∀ i, V (deg i)} {ξ : ∀ i, V (deg' i)} (h : IsDarbouxBasis b x ξ fun _ => 1) (e : κ ≃ ι) :
    IsDarbouxBasis b (fun k => x (e k)) (fun k => ξ (e k)) fun _ => 1 where
  degree k := h.degree (e k)
  sign _ := Or.inl rfl
  pairing k l := (h.pairing (e k) (e l)).trans (by simp)
  pairing_left k l := h.pairing_left (e k) (e l)
  pairing_right k l := h.pairing_right (e k) (e l)
  span g := by
    rw [← h.span g]
    refine congrArg _ (Set.ext fun v => ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨i, hi⟩ => ?_⟩)
    obtain ⟨k, rfl⟩ := e.surjective i
    exact ⟨k, hi⟩

/-- **Every odd symplectic space has a Darboux basis**, with all signs one and the vectors `x i` of
even degree. -/
theorem exists_isDarbouxBasis_even (hb : IsOddSymplectic b) :
    ∃ (n : ℕ) (deg deg' : Fin n → ℤ) (x : ∀ i, V (deg i)) (ξ : ∀ i, V (deg' i)),
      IsDarbouxBasis b x ξ (fun _ => 1) ∧ ∀ i, Even (deg i) := by
  have := hb.1
  let e : GradedBasis V := fun g => finBasis ℝ (V g)
  obtain ⟨e', he', -⟩ := exists_dual_gradedBasis hb e
  have hr : ∀ g, finrank ℝ (V g) = finrank ℝ (V (-1 - g)) := fun g =>
    finrank_conjugate hb (by ring)
  suffices h : IsDarbouxBasis b
      (fun i : Σ g : ↥(hb.2.1.toFinset.filter Even), Fin (finrank ℝ (V g)) => e i.1 i.2)
      (fun i => e' (-1 - i.1) (Fin.cast (hr i.1) i.2)) fun _ => 1 from
    ⟨_, _, _, _, _, h.comp_equiv (Fintype.equivFin _).symm, fun i =>
      (Finset.mem_filter.1 ((Fintype.equivFin _).symm i).1.2).2⟩
  refine ⟨fun i => by ring, fun _ => Or.inl rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_,
    fun g => ?_⟩
  · obtain ⟨g, i⟩ := i
    obtain ⟨h, j⟩ := j
    by_cases hgh : g = h
    · subst hgh
      rw [he' _ _ (by ring)]
      exact if_congr (by simp [Fin.ext_iff]) rfl rfl
    · rw [if_neg fun H => hgh (congrArg Sigma.fst H), hb.2.2.1 _ _ fun H => hgh (Subtype.ext ?_),
        LinearMap.zero_apply, LinearMap.zero_apply]
      linarith
  · rw [hb.2.2.1 _ _ ?_, LinearMap.zero_apply, LinearMap.zero_apply]
    have := (Finset.mem_filter.1 i.1.2).2.add (Finset.mem_filter.1 j.1.2).2
    exact fun H => absurd (H ▸ this) (by decide)
  · rw [hb.2.2.1 _ _ ?_, LinearMap.zero_apply, LinearMap.zero_apply]
    have := (Finset.mem_filter.1 i.1.2).2.add (Finset.mem_filter.1 j.1.2).2
    intro H
    have h' : (i.1 : ℤ) + j.1 = -1 := by linarith
    exact absurd (h' ▸ this) (by decide)
  · by_cases hg : Nontrivial (V g)
    · rcases Int.even_or_odd g with heven | hodd
      · refine top_le_iff.1 ((e g).span_eq.ge.trans (Submodule.span_mono ?_))
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨⟨g, Finset.mem_filter.2 ⟨hb.2.1.mem_toFinset.2 hg, heven⟩⟩, i⟩, Or.inl rfl⟩
      · obtain ⟨h, rfl⟩ : ∃ h, g = -1 - h := ⟨-1 - g, by ring⟩
        have hh : Nontrivial (V h) := by
          rw [← finrank_pos_iff (R := ℝ), hr h]
          exact finrank_pos
        refine top_le_iff.1 ((e' (-1 - h)).span_eq.ge.trans (Submodule.span_mono ?_))
        rintro _ ⟨j, rfl⟩
        refine ⟨⟨⟨h, Finset.mem_filter.2 ⟨hb.2.1.mem_toFinset.2 hh, ?_⟩⟩, Fin.cast (hr h).symm j⟩,
          Or.inr rfl⟩
        by_contra hne
        exact Int.not_even_iff_odd.2 hodd (by
          rw [Int.not_even_iff_odd] at hne
          simpa using (odd_neg_one).sub_odd hne)
    · have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 hg
      exact Subsingleton.elim _ _

/-- **Every odd symplectic space has a Darboux basis**, with all signs one. -/
theorem exists_isDarbouxBasis (hb : IsOddSymplectic b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (deg deg' : ι → ℤ) (x : ∀ i, V (deg i))
      (ξ : ∀ i, V (deg' i)), IsDarbouxBasis b x ξ fun _ => 1 :=
  let ⟨n, deg, deg', x, ξ, h, _⟩ := exists_isDarbouxBasis_even hb
  ⟨Fin n, inferInstance, inferInstance, deg, deg', x, ξ, h⟩

/-- Vectors of two graded spaces as vectors of their product. -/
def sumFamily {κ κ' : Type*} {d : κ → ℤ} {d' : κ' → ℤ} (x : ∀ i, V (d i)) (x' : ∀ j, V' (d' j)) :
    ∀ k : κ ⊕ κ', V (Sum.elim d d' k) × V' (Sum.elim d d' k)
  | Sum.inl i => (x i, 0)
  | Sum.inr j => (0, x' j)

variable {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {d e : κ → ℤ} {d' e' : κ' → ℤ}
  {x : ∀ i, V (d i)} {ξ : ∀ i, V (e i)} {x' : ∀ j, V' (d' j)} {ξ' : ∀ j, V' (e' j)} {ε : κ → ℝ}
  {ε' : κ' → ℝ}

omit [DecidableEq κ] [DecidableEq κ'] in
/-- Families whose vectors pair to zero are together such a family in the product. -/
theorem prodForm_sumFamily (h : ∀ i j, b (d i) (d j) (x i) (x j) = 0)
    (h' : ∀ i j, b' (d' i) (d' j) (x' i) (x' j) = 0) (k l : κ ⊕ κ') :
    prodForm b b' _ _ (sumFamily x x' k) (sumFamily x x' l) = 0 := by
  rcases k with i | i <;> rcases l with j | j
  · show b (d i) (d j) (x i) (x j) + b' (d i) (d j) 0 0 = 0
    simpa using h i j
  · show b (d i) (d' j) (x i) 0 + b' (d i) (d' j) 0 (x' j) = 0
    simp
  · show b (d' i) (d j) 0 (x j) + b' (d' i) (d j) (x' i) 0 = 0
    simp
  · show b (d' i) (d' j) 0 0 + b' (d' i) (d' j) (x' i) (x' j) = 0
    simpa using h' i j

/-- **Darboux bases of two odd symplectic spaces are together one of their product.** -/
theorem IsDarbouxBasis.prod (h : IsDarbouxBasis b x ξ ε) (h' : IsDarbouxBasis b' x' ξ' ε') :
    IsDarbouxBasis (V := fun g => V g × V' g) (prodForm b b') (sumFamily x x') (sumFamily ξ ξ')
      (Sum.elim ε ε') where
  degree := by rintro (i | j); exacts [h.degree i, h'.degree j]
  sign := by rintro (i | j); exacts [h.sign i, h'.sign j]
  pairing := by
    rintro (i | i) (j | j)
    · show b (d i) (e j) (x i) (ξ j) + b' (d i) (e j) 0 0 = _
      simpa using h.pairing i j
    · show b (d i) (e' j) (x i) 0 + b' (d i) (e' j) 0 (ξ' j) = _
      simp
    · show b (d' i) (e j) 0 (ξ j) + b' (d' i) (e j) (x' i) 0 = _
      simp
    · show b (d' i) (e' j) 0 0 + b' (d' i) (e' j) (x' i) (ξ' j) = _
      simpa using h'.pairing i j
  pairing_left := prodForm_sumFamily h.pairing_left h'.pairing_left
  pairing_right := prodForm_sumFamily h.pairing_right h'.pairing_right
  span g := by
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = LinearMap.inl ℝ (V g) (V' g) v.1 + LinearMap.inr ℝ (V g) (V' g) v.2 := by simp
    rw [hv]
    refine Submodule.add_mem _ ?_ ?_
    · have := Submodule.mem_map_of_mem (f := LinearMap.inl ℝ (V g) (V' g)) (h.span g ▸
        Submodule.mem_top (x := v.1))
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨w, ⟨i, hi | hi⟩, rfl⟩ <;> refine ⟨Sum.inl i, ?_⟩ <;>
        obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hi <;> obtain rfl := eq_of_heq hi
      exacts [Or.inl rfl, Or.inr rfl]
    · have := Submodule.mem_map_of_mem (f := LinearMap.inr ℝ (V g) (V' g)) (h'.span g ▸
        Submodule.mem_top (x := v.2))
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨w, ⟨i, hi | hi⟩, rfl⟩ <;> refine ⟨Sum.inr i, ?_⟩ <;>
        obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1 hi <;> obtain rfl := eq_of_heq hi
      exacts [Or.inl rfl, Or.inr rfl]

/-- **The Laplacian of a product is the sum of the Laplacians of the factors.** -/
theorem IsDarbouxBasis.laplacian_prodForm [Fintype κ] [Fintype κ'] {B : GradedSpace.{u}}
    {R : Type w} [CommRing R] [Algebra ℝ R] (h : IsDarbouxBasis b x ξ ε)
    (h' : IsDarbouxBasis b' x' ξ' ε') (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    {f : List ((GradedSpace.ofDegrees fun g => V g × V' g).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees fun g => V g × V' g).prod B) R) :
    laplacian (prodForm b b') f =
      ∑ i, algebraMap ℝ R (ε i) •
        insertion (leftPoint (V := fun g => V g × V' g) B (g := d i) (x i, 0))
          (insertion (leftPoint (V := fun g => V g × V' g) B (g := e i) (ξ i, 0)) f) +
      ∑ j, algebraMap ℝ R (ε' j) •
        insertion (leftPoint (V := fun g => V g × V' g) B (g := d' j) (0, x' j))
          (insertion (leftPoint (V := fun g => V g × V' g) B (g := e' j) (0, ξ' j)) f) := by
  rw [(h.prod h').laplacian_eq (isOddSymplectic_prodForm hb hb') hf, Fintype.sum_sum_type]
  rfl

end FurtherNotions.OddSymplectic
