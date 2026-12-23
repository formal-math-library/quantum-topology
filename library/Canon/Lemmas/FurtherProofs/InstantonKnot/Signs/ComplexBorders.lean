/-
Signs of complex borders.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTogether
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns

/-!
# Signs of complex borders

A complex border of a complex linear operator is read by a complex linear operator, so it has the
complex sign one.

## Main definition

* `FurtherProofs.InstantonKnot.complexSigns J J'`: the complex signs.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.hasSign_complexSigns`: complex borders.
-/

open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FarFloer.Taubes PropertyP

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem part_divNat_modNat {k : ℕ} (i : Fin (k * 2)) : part i.divNat i.modNat = i :=
  finProdFinEquiv.apply_symm_apply i

private theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

private theorem val_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x : ℕ) = x + 2 * a := rfl

private theorem sum_part {β : Type*} [AddCommMonoid β] {k : ℕ} (f : Fin (k * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- The complex sign of operators with further unknowns and equations. -/
def complexSigns {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (J : E →L[ℝ] E) (J' : F →L[ℝ] F) : BorderFunction E F :=
  ⟨fun S => complexSign (J.prodMap Tail.I) (J'.prodMap Tail.I) (padded S)⟩

section Border

variable {U T : Type*} {I : U → U} {J : T → T} {k l : ℕ} {ψ : Fin k → T} {Q : U → Fin l → ℂ}
  {M : Matrix (Fin l) (Fin k) ℂ}

theorem pairI_part_zero (p : Fin (k * 2) → ℝ) (a : Fin k) :
    pairI (k * 2) p (part a 0) = -p (part a 1) := by
  have h : (part a 0 : ℕ) + 1 = part a 1 := by
    rw [val_part, val_part]
    exact (add_right_comm _ _ _)
  rw [pairI_apply, if_pos (by simp), dif_pos (h ▸ (part a 1).2)]
  exact congrArg (fun i => -p i) (Fin.ext h)

theorem pairI_part_one (p : Fin (k * 2) → ℝ) (a : Fin k) :
    pairI (k * 2) p (part a 1) = p (part a 0) := by
  rw [pairI_apply, if_neg (by simp [Nat.even_add])]
  exact congrArg p (Fin.ext (by simp))

/-- The vectors of the real border of a complex one. -/
theorem ofComplex_ψ (a : Fin k) :
    (Border.ofComplex J k l ψ Q M).ψ (part a 1) =
      J ((Border.ofComplex J k l ψ Q M).ψ (part a 0)) := by
  simp [Border.ofComplex, Border.ψ, divNat_part]

/-- The functions of the real border of a complex one. -/
theorem ofComplex_Q {u : U} (h : ∀ i, Q (I u) i = Complex.I * Q u i) :
    (Border.ofComplex J k l ψ Q M).Q (I u) =
      pairI (l * 2) ((Border.ofComplex J k l ψ Q M).Q u) := by
  have h1 (u : U) (a : Fin l) : (Border.ofComplex J k l ψ Q M).Q u (part a 0) = (Q u a).re := by
    simp [Border.ofComplex, Border.Q, divNat_part]
  have h2 (u : U) (a : Fin l) : (Border.ofComplex J k l ψ Q M).Q u (part a 1) = (Q u a).im := by
    simp [Border.ofComplex, Border.Q, divNat_part]
  refine funext fun i => ?_
  rw [← part_divNat_modNat i]
  rcases Fin.exists_fin_two.1 ⟨i.modNat, rfl⟩ with hi | hi <;> rw [hi]
  · refine (h1 _ _).trans (Eq.trans ?_ (pairI_part_zero _ _).symm)
    rw [h, h2]
    simp
  · refine (h2 _ _).trans (Eq.trans ?_ (pairI_part_one _ _).symm)
    rw [h, h1]
    simp

/-- The matrix of the real border of a complex one. -/
theorem ofComplex_M (p : Fin (k * 2) → ℝ) :
    (Border.ofComplex J k l ψ Q M).M.mulVec (pairI (k * 2) p) =
      pairI (l * 2) ((Border.ofComplex J k l ψ Q M).M.mulVec p) := by
  have h1 (p : Fin (k * 2) → ℝ) (b : Fin l) (x : Fin 2) :
      (Border.ofComplex J k l ψ Q M).M.mulVec p (part b x) =
        ∑ a, if x = 0 then (M b a).re * p (part a 0) - (M b a).im * p (part a 1) else
          (M b a).im * p (part a 0) + (M b a).re * p (part a 1) := by
    refine (sum_part _).trans (Finset.sum_congr rfl fun a _ => ?_)
    fin_cases x <;> simp [Border.ofComplex, Border.M, divNat_part, sub_eq_add_neg]
  refine funext fun i => ?_
  rw [← part_divNat_modNat i]
  rcases Fin.exists_fin_two.1 ⟨i.modNat, rfl⟩ with hi | hi <;> rw [hi]
  · refine (h1 _ _ _).trans (Eq.trans ?_ (pairI_part_zero _ _).symm)
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pairI_part_zero, pairI_part_one, if_pos rfl, if_neg one_ne_zero]
    ring
  · refine (h1 _ _ _).trans (Eq.trans ?_ (pairI_part_one _ _).symm)
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pairI_part_zero, pairI_part_one, if_pos rfl, if_neg one_ne_zero]
    ring

end Border

/-- Operators which agree up to last components, and fully where the first component is zero, are
invertible together. -/
private theorem isInvertible_of_eq {G F W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {S R : G →L[ℝ] F × W}
    (hS : S.IsInvertible) (h : ∀ z, (R z).1 = (S z).1) (h0 : ∀ z, (S z).1 = 0 → R z = S z) :
    R.IsInvertible := by
  have h1 : R.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz => by
    have h2 : R z = 0 := hz
    refine hS.injective ?_
    rw [map_zero, ← h0 z (by rw [← h, h2, Prod.fst_zero]), h2]
  have h2 : R.range = ⊤ := LinearMap.range_eq_top.2 fun w => by
    obtain ⟨z, hz⟩ := hS.surjective (w.1, 0)
    obtain ⟨y, hy⟩ := hS.surjective (0, w.2 - (R z).2)
    refine ⟨z + y, ?_⟩
    show R (z + y) = w
    rw [map_add, h0 y (by rw [hy]), hy]
    exact Prod.ext (by simp [h, hz]) (by simp)
  exact ⟨.ofBijective R h1 h2, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

namespace WeakSpaces

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Submodule ℝ X}
  {W : WeakSpaces U E F} {D : X → X} {L : E →L[ℝ] F} (h : W.Realises D L) (hL : L.IsFredholm)
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  (hLJ : L ∘L J = J' ∘L L) (hincl : ∀ x, W.incl (J x) = J' (W.incl x)) {I : X → X}
  (hI : ∀ u : U, ∃ v : U, v = I u ∧ W.value v = J' (W.value u))

include h hL hJ hJ' hLJ hincl hI

/-- Complex borders are read by complex linear operators. -/
private theorem exists_reads_comm {k l : ℕ} {ψ : Fin (k * 2) → X} {Q : X → Fin (l * 2) → ℝ}
    {M : Matrix (Fin (l * 2)) (Fin (k * 2)) ℝ}
    (hb : SingularInstanton.Border.IsUniquelySolvable D U U ψ Q M)
    (hψ : ∀ a, ψ (part a 1) = I (ψ (part a 0)))
    (hQ : ∀ u ∈ U, Q (I u) = pairI (l * 2) (Q u))
    (hM : ∀ p, M.mulVec (pairI (k * 2) p) = pairI (l * 2) (M.mulVec p)) :
    ∃ R : E × (Fin (k * 2) → ℝ) →L[ℝ] F × (Fin (l * 2) → ℝ), W.Reads L ψ Q M R ∧
      R ∘L J.prodMap (pairI (k * 2)) = J'.prodMap (pairI (l * 2)) ∘L R := by
  have hJJ' : ∀ y, J' (J' y) = -y := DFunLike.congr_fun hJ'
  have hpp : ∀ y, pairI (l * 2) (pairI (l * 2) y) = -y :=
    DFunLike.congr_fun (pairI_comp_pairI (even_two.mul_left l))
  let V : Submodule ℝ U := .span ℝ (Set.range fun j => ⟨ψ j, hb.mem j⟩)
  have hV (j) : ⟨ψ j, hb.mem j⟩ ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have : FiniteDimensional ℝ V := .span_of_finite ℝ (Set.finite_range _)
  obtain ⟨S, hS, hS'⟩ := h.exists_reads hL hb V hV
  have hlast (z : E × (Fin (k * 2) → ℝ)) (u : U) (hu : W.incl z.1 = W.value u)
      (hz : (S z).1 = 0) : (S z).2 = Q u + M.mulVec z.2 :=
    hS' z.1 u (-∑ j, z.2 j • ⟨ψ j, hb.mem j⟩) z.2 hu
      (neg_mem (sum_mem fun j _ => V.smul_mem _ (hV j))) (by
        rw [eq_neg_of_add_eq_zero_left
          ((hS.fst_eq_iff h (x := z.1) hu z.2 0).2 (hz.trans (map_zero _).symm))]
        simp)
  have hval (a : Fin k) : W.value ⟨ψ (part a 1), hb.mem _⟩ =
      J' (W.value ⟨ψ (part a 0), hb.mem _⟩) := by
    obtain ⟨v, hv, hv'⟩ := hI ⟨ψ (part a 0), hb.mem _⟩
    rw [← hv']
    exact congrArg W.value (Subtype.ext ((hψ a).trans hv.symm))
  have h1 (z : E × (Fin (k * 2) → ℝ)) : (S (J z.1, pairI (k * 2) z.2)).1 = J' (S z).1 := by
    rw [hS.fst_eq, show S z = S (z.1, z.2) from rfl, hS.fst_eq, map_add, map_sum, sum_part,
      sum_part]
    refine congrArg₂ (· + ·) (DFunLike.congr_fun hLJ z.1) (Finset.sum_congr rfl fun a _ => ?_)
    rw [pairI_part_zero, pairI_part_one, map_smul, map_smul, hval, hJJ']
    module
  have h2 (z : E × (Fin (k * 2) → ℝ)) (hz : (S z).1 = 0) :
      (S (J z.1, pairI (k * 2) z.2)).2 = pairI (l * 2) (S z).2 := by
    obtain ⟨u, hu, -⟩ := hS.exists_good h (x := z.1) (p := z.2) (f := 0)
      (hz.trans (map_zero _).symm)
    obtain ⟨v, hv, hv'⟩ := hI u
    rw [hlast z u hu hz, hlast _ v (by rw [hv', ← hu, hincl]) (by rw [h1, hz, map_zero]), hv,
      hQ u u.2, hM, map_add]
  set K := J.prodMap (pairI (k * 2))
  set K' := J'.prodMap (pairI (l * 2))
  have h3 (z) : (complexPart K K' S z).1 = (S z).1 := by
    change (2⁻¹ : ℝ) • ((S z).1 - J' (S (J z.1, pairI (k * 2) z.2)).1) = _
    rw [h1, hJJ']
    module
  have h4 (z) (hz : (S z).1 = 0) : complexPart K K' S z = S z := by
    refine Prod.ext (h3 z) ?_
    change (2⁻¹ : ℝ) • ((S z).2 - pairI (l * 2) (S (J z.1, pairI (k * 2) z.2)).2) = _
    rw [h2 z hz, hpp]
    module
  refine ⟨complexPart K K' S, ⟨⟨hb.mem, fun x p => (h3 _).trans (hS.fst_eq x p)⟩,
    isInvertible_of_eq hS.isInvertible h3 h4, .id ℝ _, by simp [ContinuousLinearMap.det],
    fun z u y hu hz => ?_⟩, complexPart_comp (prodMap_comp_self hJ (pairI_comp_pairI
      (even_two.mul_left k))) (prodMap_comp_self hJ' (pairI_comp_pairI (even_two.mul_left l))) S⟩
  have h5 : (S z).1 = 0 := (h3 z).symm.trans (congrArg Prod.fst hz)
  exact (hlast z u hu h5).symm.trans (congrArg Prod.snd ((h4 z h5).symm.trans hz))

/-- **Complex borders** have the sign one. -/
theorem Realises.hasSign_complexSigns {Q₀ : Set (X → ℝ)} {c : Border X X}
    (hc : c.IsComplexFraming D I I U U Q₀) : W.HasSign L (complexSigns J J') c 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hc⟩ := hc
  obtain ⟨R, hR, hR'⟩ := exists_reads_comm h hL hJ hJ' hLJ hincl hI
    ⟨hc.1, ⟨fun u v => hc.2.2.1 u u.2 v v.2, fun a u => hc.2.2.2.1 a u u.2⟩, hc.2.2.2.2⟩
      ofComplex_ψ (fun u hu => ofComplex_Q (hQ u hu)) ofComplex_M
  refine ⟨R, hR, complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => L) (fun _ => ?_)
    (even_two.mul_left k) (even_two.mul_left l) hR.isInvertible hR' ()⟩
  rw [IsAlmostComplex, hLJ, sub_self]
  exact zero_mem _

end WeakSpaces

end FurtherProofs.InstantonKnot
