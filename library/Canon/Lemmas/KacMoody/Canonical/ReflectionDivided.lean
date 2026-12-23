/-
The reflection of `U` on the idempotents of divided powers.
-/
import Canon.Lemmas.KacMoody.Canonical.Reflection
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.KacMoody.DividedPower

/-!
# The divided powers are self-dual

By cyclicity the reflection fixes the dots and crossings of strands of one colour in both
directions, hence the staircases of dots and the crossings of all the strands of the blocks. The
idempotent `e_w` is the product of these two factors, so their two composites identify the image
of `e_w` with the image of its reflection, with the shift `2 · divShift C w`.

* `KacMoody.flipU_strandDot_sub_mem`, `KacMoody.flipU_strandCross_sub_mem`: strands.
* `KacMoody.U.exists_iso_reflect_divIdem`: the two factors.
-/

universe u v w

open CategoryTheory PresentedBicategory KLRAlgebra

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The reflection fixes the dot on a strand up to relations. -/
theorem flipU_strandDot_sub_mem (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    flipU (strandDot k α lam ε i u v) - strandDot k α lam ε i u v ∈
      idealU α h Q c lam (u ++ (ε, i) :: v) (u ++ (ε, i) :: v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [strandDot]
  · have h1 := whisk_mem_ideal (a := lam) u v (mem_idealU_of_ext (α := α) (h := h) (Q := Q)
      (c := c) (lam := wordAct (act α) v lam) (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
    refine neg_mem_iff.1 ?_
    simpa [strandDot, whisk_gen, mul_assoc] using h1

/-- The reflection fixes the crossing of two strands of one colour up to relations. -/
theorem flipU_strandCross_sub_mem (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    flipU (strandCross k α lam ε i u v) - strandCross k α lam ε i u v ∈
      idealU α h Q c lam (u ++ (ε, i) :: (ε, i) :: v) (u ++ (ε, i) :: (ε, i) :: v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [strandCross]
  · have h1 := whisk_mem_ideal (a := lam) u v (mem_idealU_of_ext (α := α) (h := h) (Q := Q)
      (c := c) (lam := wordAct (act α) v lam)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩)))))
    refine neg_mem_iff.1 ?_
    simpa [strandCross, whisk_gen, mul_assoc] using h1

variable (k α) in
/-- The crossing of all the strands of a block with the sign of the idempotent of the block. -/
abbrev signedLong (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) • longCross k α lam ε i m u v

theorem isBlockFamily_signedLong :
    IsBlockFamily α leftReg leftDom leftCod (signedLong k α) where
  mem_cells lam ε i m u v := Submodule.smul_mem _ _ (longCross_mem_cells lam ε i m u v)
  whisk_eq ε i m u' v' u v hv := by
    rw [map_smul, whisk_longCross ε i m u' v' u v hv]

theorem isBlockFamily_stairDots :
    IsBlockFamily α leftReg leftDom leftCod (stairDots k α (Ex := LeftGen I X)) where
  mem_cells lam ε i m u v := stairDots_mem_cells lam ε i m u v
  whisk_eq ε i m u' v' u v hv := whisk_stairDots ε i m u' v' u v hv

variable {A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
  PreCell k (Letter I) (Gen I X (LeftGen I X))}

/-- The reflections of the diagrams of a family of blocks form a family. -/
theorem isBlockFamily_flipU (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (c : X → I → kˣ) (hA : IsBlockFamily α leftReg leftDom leftCod A) :
    IsBlockFamily α leftReg leftDom leftCod fun lam ε i m u v => flipU (A lam ε i m u v) where
  mem_cells lam ε i m u v := (isReflection_gen α h Q c).mem_cells (hA.mem_cells lam ε i m u v)
  whisk_eq ε i m u' v' u v hv := by
    rw [← flipCell_whisk, hA.whisk_eq ε i m u' v' u v hv]

section EndFlip

variable {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
  (relU α h Q c)}

/-- The reflection on the 2-endomorphisms of a 1-morphism. -/
def endFlip (f : a ⟶ b) (x : End f) : End f :=
  Hom₂.flipMap (isReflection_gen α h Q c) a.as f.1 f.1 x

theorem endFlip_mul (f : a ⟶ b) (x y : End f) : endFlip f (x * y) = endFlip f y * endFlip f x :=
  Hom₂.flipMap_comp (isReflection_gen α h Q c) y x

theorem endFlip_comp (f : a ⟶ b) (x y : f ⟶ f) :
    endFlip f (x ≫ y) = endFlip f y ≫ endFlip f x :=
  Hom₂.flipMap_comp (isReflection_gen α h Q c) x y

theorem endFlip_one (f : a ⟶ b) : endFlip f 1 = 1 :=
  Hom₂.flipMap_one (isReflection_gen α h Q c) a.as f.1

theorem endFlip_neg (f : a ⟶ b) (x : End f) : endFlip f (-x) = -endFlip f x :=
  map_neg (Hom₂.flipMap (isReflection_gen α h Q c) a.as f.1 f.1) x

theorem endFlip_toEnd (f : a ⟶ b) {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      a.as f.1 f.1) : endFlip f (toEnd f m) = toEnd f (flipU m) := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f ((isReflection_gen α h Q c).mem_cells hm)]
  rfl

variable (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

theorem endFlip_blockDot (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ} (hr : r < m) :
    endFlip f (blockDot f ε i u v m r) = blockDot f ε i u v m r := by
  have hm := strandDot_mem_of_eq f ε i u v m hf hr
  have h1 := flipU_strandDot_sub_mem (α := α) (h := h) (Q := Q) (c := c) a.as ε i
    (u ++ List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i) ++ v)
  rw [replicate_append_cons_append _ _ _ hr, ← hf] at h1
  rw [blockDot, endFlip_toEnd f hm]
  exact toEnd_eq_of_sub_mem f ((isReflection_gen α h Q c).mem_cells hm) h1

theorem endFlip_blockCross (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ}
    (hr : r + 1 < m) : endFlip f (blockCross f ε i u v m r) = blockCross f ε i u v m r := by
  have hm := strandCross_mem_of_eq f ε i u v m hf hr
  have h1 := flipU_strandCross_sub_mem (α := α) (h := h) (Q := Q) (c := c) a.as ε i
    (u ++ List.replicate r (ε, i)) (List.replicate (m - 2 - r) (ε, i) ++ v)
  rw [replicate_append_cons_cons_append _ _ _ hr, ← hf] at h1
  rw [blockCross, endFlip_toEnd f hm]
  exact toEnd_eq_of_sub_mem f ((isReflection_gen α h Q c).mem_cells hm) h1

theorem toEnd_flipU_stairDots (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (flipU (stairDots k α a.as ε i m u v)) = toEnd f (stairDots k α a.as ε i m u v) := by
  rw [← endFlip_toEnd f (isBlockFamily_stairDots.mem_of_eq f ε i m u v hf),
    toEnd_stairDots f ε i u v m hf]
  rw [map_nilStair_of_antiHom (endFlip f) (endFlip_mul f) (endFlip_one f) fun r r' hr hr' => ?_]
  · exact nilStair_congr fun r hr => endFlip_blockDot f ε i u v m hf (by omega)
  · rcases lt_trichotomy r r' with hlt | rfl | hlt
    · exact blockDot_comm_of_lt f ε i u v m hf hlt hr'
    · rfl
    · exact (blockDot_comm_of_lt f ε i u v m hf hlt hr).symm

theorem toEnd_flipU_signedLong (hQ0 : Q i i = 0)
    (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    toEnd f (flipU (signedLong k α a.as ε i m u v)) =
      toEnd f (signedLong k α a.as ε i m u v) := by
  have hR : ∀ lam x y, coreRel k α Q lam x y ⊆ relU α h Q c lam x y :=
    fun _ _ _ => Set.subset_union_left
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [← endFlip_toEnd f (isBlockFamily_signedLong.mem_of_eq f 1 i m u v hf), signedLong,
      if_pos rfl, one_smul, toEnd_longCross f 1 i u v m hf,
      (isNilHecke_blockUp f i u v m Q hR hQ0 hf).map_nilLong_of_antiHom (endFlip f) (endFlip_mul f)
        (endFlip_one f)]
    exact nilLong_congr fun r hr => endFlip_blockCross f 1 i u v m hf hr
  · refine (isBlockFamily_flipU h Q c isBlockFamily_signedLong).toEnd_eq_of_toEnd_Fb_eq
      isBlockFamily_signedLong (fun lam => ?_) f u v hf
    set F := Fb α leftReg leftDom leftCod (relU α h Q c) i lam m
    have hF : F.1 = [] ++ List.replicate m (-1, i) ++ [] := Fb_val' ..
    have e : toEnd F (signedLong k α (wtUp α i lam m) (-1) i m [] []) =
        nilLong (fun r => -blockCross F (-1) i [] [] m r) m := by
      rw [signedLong, if_neg (by decide), nilLong_neg, ← toEnd_longCross F (-1) i [] [] m hF,
        toEnd_smul F _ (by rw [hF]; exact longCross_mem_cells _ _ _ _ _ _)]
      exact neg_one_pow_smul _ _
    rw [← endFlip_toEnd F (isBlockFamily_signedLong.mem_of_eq F (-1) i m [] [] hF), e,
      (isNilHecke_Fb Q hR i lam m hQ0).map_nilLong_of_antiHom (endFlip F) (endFlip_mul F)
        (endFlip_one F)]
    exact nilLong_congr fun r hr =>
      (endFlip_neg F _).trans (congrArg Neg.neg (endFlip_blockCross F (-1) i [] [] m hF hr))

/-- A family of blocks fixed by the reflection gives fixed products on signed sequences. -/
theorem toEnd_flipU_seqOf (hA : IsBlockFamily α leftReg leftDom leftCod A)
    (hfix : ∀ (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)),
      f.1 = u ++ List.replicate m (ε, i) ++ v →
        toEnd f (flipU (A a.as ε i m u v)) = toEnd f (A a.as ε i m u v))
    (w : List (ℤˣ × I × ℕ)) :
    ∀ u : List (Letter I), f.1 = u ++ plainWord w →
      toEnd f (flipU (seqOf A a.as w u)) = toEnd f (seqOf A a.as w u) := by
  induction w with
  | nil =>
    intro u _
    rw [seqOf, flipCell_one]
  | cons s w ih =>
    intro u hf
    have hf1 : f.1 = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      rw [hf, List.append_assoc]
      simp [plainWord]
    have hB := hA.mem_of_eq f s.1 s.2.1 s.2.2 u (plainWord w) hf1
    have hS : seqOf A a.as w (u ++ List.replicate s.2.2 (s.1, s.2.1)) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 f.1 := by
      rw [hf1]; exact hA.seqOf_mem_cells _ _ _
    have hS0 : seqOf A a.as w [] ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) a.as (plainWord w) (plainWord w) := by
      simpa using hA.seqOf_mem_cells a.as w []
    have hB0 : A (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] [] ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (wordAct (act α) (plainWord w) a.as) (List.replicate s.2.2 (s.1, s.2.1))
          (List.replicate s.2.2 (s.1, s.2.1)) := by
      simpa using hA.mem_cells (wordAct (act α) (plainWord w) a.as) s.1 s.2.1 s.2.2 [] []
    have h1 := whisk_mem_ideal (a := a.as) u [] (comm_mem_ideal (R := relU α h Q c) hS0 hB0)
    rw [map_sub, map_mul, map_mul, whisk_whisk, whisk_whisk] at h1
    simp only [List.append_nil] at h1
    rw [hA.whisk_eq s.1 s.2.1 s.2.2 u (plainWord w) [] [] rfl, hA.whisk_seqOf] at h1
    simp only [List.append_nil] at h1
    rw [← List.append_assoc, ← hf1] at h1
    rw [seqOf, flipCell_mul, toEnd_mul f ((isReflection_gen α h Q c).mem_cells hS)
      ((isReflection_gen α h Q c).mem_cells hB), toEnd_mul f hB hS, ih _ hf1,
      hfix s.1 s.2.1 s.2.2 u (plainWord w) hf1]
    exact toEnd_comm hB hS h1

end EndFlip

/-- The products of the factors of `e_w` on a signed sequence have the degrees `± 2 · divShift`. -/
theorem sum_map_divShift (C : QuantumGroup.CartanDatum I) (w : List (ℤˣ × I × ℕ)) :
    (w.map fun s => (s.2.2.choose 2 : ℤ) * -(2 * (C.d s.2.1 : ℤ))).sum = 2 * divShift C w ∧
      (w.map fun s => (s.2.2.choose 2 : ℤ) * (2 * (C.d s.2.1 : ℤ))).sum =
        -(2 * divShift C w) := by
  induction w with
  | nil => simp [divShift]
  | cons s w ih =>
    simp only [divShift, List.map_cons, List.sum_cons] at ih ⊢
    constructor
    · rw [ih.1]; ring
    · rw [ih.2]; ring

variable (h c) in
/-- The factors of `e_w` in the presented 2-category: the crossings and the staircases. -/
theorem exists_factor_divIdem (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    ∃ x y : (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
          PresentedBicategory.mk mu) ⟶ divHom w lam mu hw,
      x ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) (relU α h Q c) lam (plainWord w) (plainWord w)
          (2 * divShift C w) ∧
      y ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) (relU α h Q c) lam (plainWord w) (plainWord w)
          (-(2 * divShift C w)) ∧
      x ≫ y = KacMoody.divIdem w lam mu hw ∧ endFlip _ x = x ∧ endFlip _ y = y := by
  let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶ PresentedBicategory.mk mu :=
    divHom w lam mu hw
  have hf : f.1 = [] ++ plainWord w := (List.nil_append _).symm
  have hL := isBlockFamily_signedLong (k := k) (α := α)
  have hS := isBlockFamily_stairDots (k := k) (α := α)
  have hmL : seqOf (signedLong k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w) :=
    hL.seqOf_mem_cells lam w []
  have hmS : seqOf (stairDots k α) lam w [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) lam (plainWord w) (plainWord w) :=
    hS.seqOf_mem_cells lam w []
  let x : f ⟶ f := cell f f _ hmL
  let y : f ⟶ f := cell f f _ hmS
  have hxy : x ≫ y = (KacMoody.divIdem w lam mu hw : f ⟶ f) := by
    have h1 := hS.toEnd_seqOf_mul hL f w [] hf
    have h2 := (hL.mul hS).toEnd_seqOf_congr (R := relU α h Q c) isBlockFamily_blockIdem f
      (fun ε i m u v _ => by rw [blockIdem, signedLong, smul_mul_assoc]) w [] hf
    rw [h2, ← seqIdem_eq_seqOf, toEnd_of_mem f hmL, toEnd_of_mem f hmS,
      toEnd_of_mem f (seqIdem_mem_cells lam w [])] at h1
    exact h1
  have hxf : endFlip f x = x := by
    have h1 := toEnd_flipU_seqOf f hL
      (fun ε i m u v hf' => toEnd_flipU_signedLong f ε i u v m (hQ0 i) hf') w [] hf
    rwa [← endFlip_toEnd f hmL, toEnd_of_mem f hmL] at h1
  have hyf : endFlip f y = y := by
    have h1 := toEnd_flipU_seqOf f hS
      (fun ε i m u v hf' => toEnd_flipU_stairDots f ε i u v m hf') w [] hf
    rwa [← endFlip_toEnd f hmS, toEnd_of_mem f hmS] at h1
  refine ⟨x, y, ?_, ?_, hxy, hxf, hyf⟩
  · refine Hom₂.mk_mem_degree hmL ?_
    rw [← (sum_map_divShift C w).1]
    refine seqOf_mem_homogeneousPart (A := signedLong k α)
      (d := fun _ i m => (m.choose 2 : ℤ) * -(2 * (C.d i : ℤ)))
      (fun lam ε i m u v => Submodule.smul_mem _ _ ?_) lam w []
    rw [← sum_range_long]
    exact list_prod_mem_homogeneousPart _ _ _ fun j _ =>
      list_prod_mem_homogeneousPart _ _ _ fun r _ =>
        strandCross_mem_homogeneousPart C (leftDeg C h) hα lam ε i _ _
  · refine Hom₂.mk_mem_degree hmS ?_
    rw [← (sum_map_divShift C w).2]
    refine seqOf_mem_homogeneousPart (A := stairDots k α)
      (d := fun _ i m => (m.choose 2 : ℤ) * (2 * (C.d i : ℤ)))
      (fun lam ε i m u v => ?_) lam w []
    rw [← sum_range_stair]
    exact list_prod_mem_homogeneousPart _ _ _ fun r _ =>
      pow_mem_homogeneousPart (strandDot_mem_homogeneousPart C (leftDeg C h) hα lam ε i _ _) _

variable [Fact (IsBubbleCompatible α h Q c)]

/-- There are 2-morphisms `u`, `v` of degrees `± 2 · divShift C w`, fixed by the reflection, with
`u ≫ v = e_w`; hence `v ≫ u` is the reflection of `e_w`. -/
theorem U.exists_iso_reflect_divIdem (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    ∃ u ∈ U.degreeSubmodule C hα hQ0 hQ (U.word k α h Q c w lam mu hw)
        (U.word k α h Q c w lam mu hw) (2 * divShift C w),
    ∃ v ∈ U.degreeSubmodule C hα hQ0 hQ (U.word k α h Q c w lam mu hw)
        (U.word k α h Q c w lam mu hw) (-(2 * divShift C w)),
      u ≫ v = U.divIdem k α h Q c w lam mu hw ∧
        v ≫ u = U.reflect (U.divIdem k α h Q c w lam mu hw) := by
  obtain ⟨x, y, hx, hy, hxy, hxf, hyf⟩ := exists_factor_divIdem h c C hα hQ0 w lam mu hw
  have h3 := endFlip_comp _ x y
  rw [hxf, hyf, hxy] at h3
  exact ⟨x, hx, y, hy, hxy, h3.symm⟩

end KacMoody
