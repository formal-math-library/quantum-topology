/-
`n` strands of one colour in a Kac–Moody 2-category: the 1-morphisms `E_i^n` and `F_i^n` are sums
of `n!` shifted copies of the `n`-th divided powers.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial
import Canon.Lemmas.KacMoody.DividedPowerThree

/-!
# The divided powers in a Kac–Moody 2-category

Let `f` be a 1-morphism of a graded locally preadditive 2-category with 2-endomorphisms `X r`
of degree `c` and `T r` that satisfy the relations of the nilHecke ring on `n` strands, such
that the staircase `S` of the `X r` has degree `n (n - 1) / 2 * c` and the longest word `L` in
the `T r` the opposite degree. The dual families of `n!` polynomials in the `X r` of
`Canon.Lemmas.KLR.NilHeckeFactorial` give 2-morphisms `proj j`, a polynomial `v_j` followed by
the idempotent `S * L`, and `incl j`, `L` followed by a polynomial `u_j` of degree `e_j`, such
that `incl j ≫ proj j'` is `S * L` for `j = j'` and zero otherwise and the sum of the
`proj j ≫ incl j` is the identity (`KacMoody.exists_factor_of_isNilHecke`). Hence `f` is the
sum of `n!` copies of the image of `S * L`, shifted by `(n (n - 1) / 2 - e_j) c`, as classes and
as an isomorphism in the category of shifted 1-morphisms completed by formal finite direct sums
and images of idempotents (`KacMoody.exists_classOfShiftedIdem_eq_sum_of_isNilHecke`), where
the generating function of the `e_j` is the product of the `1 + q + ⋯ + q ^ j`, `j < n`.

In a 2-category presented with the generators `KacMoody.Gen` whose relations contain the common
ones for a matrix `Q` with `Q i i = 0` and are homogeneous, this applies to `E_i^n 1_λ` with
its dots and crossings (`KacMoody.isNilHecke_blockUp`), where `S * L` is the idempotent
`e_{+i,n}` (`KacMoody.exists_classOfShiftedIdem_divHom_single`), and to `F_i^n 1_λ` with its
dots and the opposites of its crossings (`KacMoody.isNilHecke_divHom_down`), where `S * L` is
the idempotent `e_{-i,n}` with its sign `(-1) ^ (n (n - 1) / 2)`
(`KacMoody.divIdem_single_down`, `KacMoody.exists_classOfShiftedIdem_divHom_single_down`).
With the shift `-d_i n (n - 1) / 2` of the divided power the multiplicity is the quantum
factorial `[n]_i ! = ∏ j < n, (q_i ^ (-j) + q_i ^ (2 - j) + ⋯ + q_i ^ j)`
(`KacMoody.sum_T_eq_prod_quantum`).
-/

namespace KacMoody

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra SplitGrothendieck

section General

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}

/-- Let `X r` of degree `c` and `T r` be 2-endomorphisms of a 1-morphism `f` with the relations
of the nilHecke ring on `n` strands, such that the staircase `S` of the `X r` has degree
`n (n - 1) / 2 * c` and the longest word `L` in the `T r` the opposite degree. Then there are
`n!` pairs of 2-endomorphisms `proj j`, `incl j` of `f` such that `incl j ≫ proj j'` is the
idempotent `S * L` for `j = j'` and zero otherwise, and the sum of the `proj j ≫ incl j` is the
identity; `proj j` has degree `(n (n - 1) / 2 - e_j) c` and `incl j` the opposite degree, where
the generating function of the `e_j` is the product of the `1 + q + ⋯ + q ^ j` for `j < n`. -/
theorem exists_factor_of_isNilHecke (f : a ⟶ b) {X T : ℕ → End f} {n : ℕ}
    (hN : IsNilHecke X T n) (c : ℤ) (hX : ∀ r, r < n → (X r : f ⟶ f) ∈ Grading.deg f f c)
    (hS : ((nilStair X n : End f) : f ⟶ f) ∈ Grading.deg f f ((n.choose 2 : ℕ) * c))
    (hL : ((nilLong T n : End f) : f ⟶ f) ∈ Grading.deg f f ((n.choose 2 : ℕ) * -c)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → ℕ) (proj incl : ι → (f ⟶ f)),
      (∀ j j', incl j ≫ proj j' = if j = j' then (nilStair X n * nilLong T n : End f) else 0) ∧
      ∑ j, proj j ≫ incl j = 𝟙 f ∧
      (∀ j, proj j ∈ Grading.deg f f (((n.choose 2 : ℕ) - (e j : ℤ)) * c)) ∧
      (∀ j, incl j ∈ Grading.deg f f (-(((n.choose 2 : ℕ) - (e j : ℤ)) * c))) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s := by
  obtain ⟨ι, _, _, u, v, e, ho, hs, hu, hv, hc⟩ := hN.exists_dual_bases
    (fun m => (Grading.deg f f m : AddSubgroup (End f))) c (Grading.id_mem f)
    (fun m n x y hx hy => end_mul_mem_deg hx hy) hX (le_refl n)
  have hLSL := hN.mul_nilStair_mul_nilLong (le_refl n) (nilLong T n)
    fun a ha => hN.nilLong_mul_cross ha (le_refl n)
  have h₁ : ∀ j j', nilStair X n * nilLong T n * v j' * (u j * nilLong T n) =
      if j = j' then nilStair X n * nilLong T n else 0 := by
    intro j j'
    have e1 : nilStair X n * nilLong T n * v j' * (u j * nilLong T n) =
        nilStair X n * (nilLong T n * v j' * u j * nilLong T n) := by
      simp only [mul_assoc]
    rw [e1, ho j' j]
    by_cases hjj : j = j'
    · rw [if_pos hjj, if_pos hjj.symm]
    · rw [if_neg hjj, if_neg (Ne.symm hjj), mul_zero]
  have h₂ : ∑ j, u j * nilLong T n * (nilStair X n * nilLong T n * v j) = 1 := by
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : u j * nilLong T n * (nilStair X n * nilLong T n * v j) =
        u j * (nilLong T n * nilStair X n * nilLong T n) * v j := by
      simp only [mul_assoc]
    rw [e2, hLSL]
  refine ⟨ι, inferInstance, inferInstance, e,
    fun j => (nilStair X n * nilLong T n * v j : End f),
    fun j => (u j * nilLong T n : End f), h₁, h₂, ?_, ?_, hc⟩
  · intro j
    exact Grading.mem_of_eq (by ring) (end_mul_mem_deg (end_mul_mem_deg hS hL) (hv j))
  · intro j
    exact Grading.mem_of_eq (by ring) (end_mul_mem_deg (hu j) hL)

/-- Let `X r` of degree `c` and `T r` be 2-endomorphisms of a 1-morphism `f` with the relations
of the nilHecke ring on `n` strands, such that the staircase `S` of the `X r` has degree
`n (n - 1) / 2 * c`, the longest word `L` in the `T r` the opposite degree, and let `e₀` be the
idempotent `S * L`. Then `f` is the sum of `n!` shifted copies of the image of `e₀`: there are a
finite type `ι` and degrees `e : ι → ℕ`, with generating function the product of the
`1 + q + ⋯ + q ^ j` for `j < n`, such that the class of `f` shifted by `t` is the sum over `ι`
of the classes of the image of `e₀` shifted by `t - (n (n - 1) / 2 - e_j) c`, and such that `f`
shifted by `t` is the direct sum of these images in the category of shifted 1-morphisms
completed by formal finite direct sums and images of idempotents. -/
theorem exists_classOfShiftedIdem_eq_sum_of_isNilHecke (f : a ⟶ b) {X T : ℕ → End f} {n : ℕ}
    (hN : IsNilHecke X T n) (c : ℤ) (hX : ∀ r, r < n → (X r : f ⟶ f) ∈ Grading.deg f f c)
    (hS : ((nilStair X n : End f) : f ⟶ f) ∈ Grading.deg f f ((n.choose 2 : ℕ) * c))
    (hL : ((nilLong T n : End f) : f ⟶ f) ∈ Grading.deg f f ((n.choose 2 : ℕ) * -c))
    {e₀ : f ⟶ f} (he₀ : e₀ ≫ e₀ = e₀) (hdeg₀ : e₀ ∈ Grading.deg f f 0)
    (h₀ : e₀ = (nilStair X n * nilLong T n : End f)) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      (∀ t : ℤ, classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem _) =
        ∑ j, classOfShiftedIdem f (t - ((n.choose 2 : ℕ) - (e j : ℤ)) * c) e₀ he₀ hdeg₀) ∧
      ∀ (t : ℤ) (s : ι → ℤ), (∀ j, s j = t - ((n.choose 2 : ℕ) - (e j : ℤ)) * c) →
        Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f t) (𝟙 _) (Category.id_comp _) ≅
          ⨁ fun j : ι => karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f (s j)) ⟨e₀, Grading.mem_of_eq (sub_self (s j)).symm hdeg₀⟩
            (Subtype.ext he₀)) := by
  obtain ⟨ι, _, _, e, proj, incl, h₁, h₂, hp, hi, hc⟩ :=
    exists_factor_of_isNilHecke f hN c hX hS hL
  rw [← h₀] at h₁
  refine ⟨ι, inferInstance, e, hc, fun t => ?_, fun t s hs => ?_⟩
  · exact classOfShiftedIdem_eq_sum_of_factor t
      (fun j : ι => ((n.choose 2 : ℕ) - (e j : ℤ)) * c) he₀ hdeg₀ proj incl hp hi h₁ h₂
  · refine nonempty_karOfIdem_iso_biproduct (B := Shifted B) (a := Shifted.mk a)
      (b := Shifted.mk b) (f := Shifted.Hom.mk f t) (fun j => Shifted.Hom.mk f (s j)) _ _
      (fun j => ⟨proj j, Grading.mem_of_eq (by rw [hs j]; ring) (hp j)⟩)
      (fun j => ⟨incl j, Grading.mem_of_eq (by rw [hs j]; ring) (hi j)⟩)
      (fun j => Subtype.ext ((h₁ j j).trans (if_pos rfl)))
      (fun j j' hjj => Subtype.ext ((h₁ j j').trans (if_neg hjj))) (Subtype.ext ?_)
    refine (AddSubgroup.val_finsetSum _ _ _).trans ?_
    exact h₂

end General

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The plain sequence of `n` letters `(ε, i, 1)` and that of the one letter `(ε, i, n)` are the
same block of `n` letters `(ε, i)`: for `ε = 1` the 1-morphisms `E_i ⋯ E_i 1_λ` and `E_i^n 1_λ`
agree, and for `ε = -1` the 1-morphisms `F_i ⋯ F_i 1_λ` and `F_i^n 1_λ`. -/
theorem divHom_replicate_eq (ε : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + QuantumGroup.Udot.wtDiv α (List.replicate n (ε, i, 1)) = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, n)] = mu) :
    (divHom (List.replicate n (ε, i, 1)) lam mu hw' : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu) = divHom [(ε, i, n)] lam mu hw := by
  refine Subtype.ext ?_
  show plainWord (List.replicate n (ε, i, 1)) = plainWord [(ε, i, n)]
  have h1 : ∀ m : ℕ, plainWord (List.replicate m (ε, i, 1)) = List.replicate m (ε, i) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.replicate_succ]
      show List.replicate 1 (ε, i) ++ plainWord (List.replicate m (ε, i, 1)) = _
      rw [ih]
      rfl
  rw [h1]
  simp [plainWord]

section Factorial

variable (i : I) (n : ℕ) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, `E_i^n 1_λ` is
the sum of `n!` shifted copies of the image of the idempotent `e_{+i,n}`: there are a finite
type `ι` and degrees `e : ι → ℕ`, with generating function the product of the
`1 + q + ⋯ + q ^ j` for `j < n`, such that the class of `E_i^n 1_λ` shifted by `t` is the sum
over `ι` of the classes of the image of `e_{+i,n}` shifted by
`t - (n (n - 1) / 2 - e_j) 2 d_i`, and such that `E_i^n 1_λ` shifted by `t` is the direct sum of
these images in the category of shifted 1-morphisms completed by formal finite direct sums and
images of idempotents. -/
theorem exists_classOfShiftedIdem_divHom_single :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      (∀ t : ℤ, classOfShiftedIdem (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
            PresentedBicategory.mk mu) t (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
        ∑ j, classOfShiftedIdem (divHom [(1, i, n)] lam mu hw)
          (t - ((n.choose 2 : ℕ) - (e j : ℤ)) * (2 * (C.d i : ℤ)))
          (KacMoody.divIdem [(1, i, n)] lam mu hw)
          (divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw)
          (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, n)] lam mu hw)) ∧
      ∀ (t : ℤ) (s : ι → ℤ),
        (∀ j, s j = t - ((n.choose 2 : ℕ) - (e j : ℤ)) * (2 * (C.d i : ℤ))) →
        Nonempty (karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
            (b := Shifted.mk (PresentedBicategory.mk mu))
            (Shifted.Hom.mk (divHom [(1, i, n)] lam mu hw) t) (𝟙 _) (Category.id_comp _) ≅
          ⨁ fun j : ι => karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
            (b := Shifted.mk (PresentedBicategory.mk mu))
            (Shifted.Hom.mk (divHom [(1, i, n)] lam mu hw) (s j))
            ⟨KacMoody.divIdem [(1, i, n)] lam mu hw, Grading.mem_of_eq (sub_self (s j)).symm
              (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, n)] lam mu hw)⟩
            (Subtype.ext (divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  have hf : (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
        PresentedBicategory.mk mu).1 = [] ++ List.replicate n (1, i) ++ [] :=
    divHom_single_val i n lam mu hw
  exact exists_classOfShiftedIdem_eq_sum_of_isNilHecke _
    (isNilHecke_blockUp _ i [] [] n Q hR (hQ0 i) hf) (2 * (C.d i : ℤ))
    (fun r hr => blockDot_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf hr)
    (nilStair_blockDot_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf)
    (nilLong_blockCross_mem_grading_deg C exDeg hα hRh _ 1 i [] [] n hf)
    (divIdem_comp_self Q hR hQ0 [(1, i, n)] lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, n)] lam mu hw)
    (divIdem_single_up i n lam mu hw)

end Factorial

section Down

variable (i : I) (n : ℕ) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n)] = mu)
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

/-- The word of the 1-morphism of a sequence of one letter `(-1, i, n)` is a block of `n`
letters `F_i`. -/
theorem divHom_single_down_val :
    (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu).1 =
      [] ++ List.replicate n (-1, i) ++ [] := by
  simp [divHom, plainWord, homMk]

include hR hQ0 in
/-- The dots and the opposites of the crossings of the 1-morphism `F_i^n 1_λ` of a sequence of
one letter `(-1, i, n)` satisfy the relations of the nilHecke ring, in any 2-category whose
relations contain the common ones. -/
theorem isNilHecke_divHom_down :
    IsNilHecke (blockDot (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) (-1) i [] [] n)
      (fun r => -blockCross (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) (-1) i [] [] n r) n := by
  obtain ⟨lam', rfl⟩ : ∃ lam', wtUp α i lam' n = lam := ⟨lam - n • α i, by rw [wtUp_eq]; abel⟩
  obtain rfl : lam' = mu := by
    rw [← hw, wtUp_eq]
    simp [QuantumGroup.Udot.wtDiv]
  have hfF : (divHom [(-1, i, n)] (wtUp α i lam' n) lam' hw :
      (PresentedBicategory.mk (wtUp α i lam' n) : PresentedBicategory k (act α) (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk lam') =
      Fb α regEx domEx codEx R i lam' n :=
    Subtype.ext ((divHom_single_down_val i n _ _ hw).trans
      (Fb_val' i lam' n).symm)
  rw [hfF]
  exact isNilHecke_Fb Q hR i lam' n (hQ0 i)

/-- The idempotent of a sequence of one letter `(-1, i, n)` is the product of the staircase of
the dots and the longest word in the opposites of the crossings of the block, in the ring of
2-endomorphisms of `F_i^n 1_λ`: the sign `(-1) ^ (n (n - 1) / 2)` of `e_{-i,n}` is the sign of
the longest word. -/
theorem divIdem_single_down :
    (KacMoody.divIdem [(-1, i, n)] lam mu hw : End (divHom [(-1, i, n)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)) =
      nilStair (blockDot (divHom [(-1, i, n)] lam mu hw) (-1) i [] [] n) n *
        nilLong (fun r => -blockCross (divHom [(-1, i, n)] lam mu hw) (-1) i [] [] n r) n := by
  have h1 := divIdem_single (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx)
    (R := R) (-1) i n lam mu hw
  rw [if_neg (by decide)] at h1
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(-1, i, n)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate n (-1, i) ++ [] := divHom_single_down_val i n lam mu hw
  have e1 := toEnd_stairDots f (-1) i [] [] n hf
  have e2 := toEnd_longCross f (-1) i [] [] n hf
  rw [toEnd_of_mem f (stairDots_mem_cells_single (-1) i n lam)] at e1
  rw [toEnd_of_mem f (longCross_mem_cells_single (-1) i n lam)] at e2
  rw [nilLong_neg, ← mul_assoc,
    ← ((Commute.neg_one_left (nilStair (blockDot f (-1) i [] [] n) n)).pow_left _).eq, mul_assoc,
    ← neg_one_pow_smul (k := k), ← e1, ← e2]
  exact h1

include hR hQ0 hα in
/-- In a 2-category whose relations contain the common ones and are homogeneous, `F_i^n 1_λ` is
the sum of `n!` shifted copies of the image of the idempotent `e_{-i,n}`: there are a finite
type `ι` and degrees `e : ι → ℕ`, with generating function the product of the
`1 + q + ⋯ + q ^ j` for `j < n`, such that the class of `F_i^n 1_λ` shifted by `t` is the sum
over `ι` of the classes of the image of `e_{-i,n}` shifted by
`t - (n (n - 1) / 2 - e_j) 2 d_i`, and such that `F_i^n 1_λ` shifted by `t` is the direct sum of
these images in the category of shifted 1-morphisms completed by formal finite direct sums and
images of idempotents. -/
theorem exists_classOfShiftedIdem_divHom_single_down :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), q ^ s) ∧
      (∀ t : ℤ, classOfShiftedIdem (divHom [(-1, i, n)] lam mu hw : (PresentedBicategory.mk lam :
          PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
            PresentedBicategory.mk mu) t (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
        ∑ j, classOfShiftedIdem (divHom [(-1, i, n)] lam mu hw)
          (t - ((n.choose 2 : ℕ) - (e j : ℤ)) * (2 * (C.d i : ℤ)))
          (KacMoody.divIdem [(-1, i, n)] lam mu hw)
          (divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw)
          (divIdem_mem_grading_deg C exDeg hα hRh [(-1, i, n)] lam mu hw)) ∧
      ∀ (t : ℤ) (s : ι → ℤ),
        (∀ j, s j = t - ((n.choose 2 : ℕ) - (e j : ℤ)) * (2 * (C.d i : ℤ))) →
        Nonempty (karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
            (b := Shifted.mk (PresentedBicategory.mk mu))
            (Shifted.Hom.mk (divHom [(-1, i, n)] lam mu hw) t) (𝟙 _) (Category.id_comp _) ≅
          ⨁ fun j : ι => karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
            (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
            (b := Shifted.mk (PresentedBicategory.mk mu))
            (Shifted.Hom.mk (divHom [(-1, i, n)] lam mu hw) (s j))
            ⟨KacMoody.divIdem [(-1, i, n)] lam mu hw, Grading.mem_of_eq (sub_self (s j)).symm
              (divIdem_mem_grading_deg C exDeg hα hRh [(-1, i, n)] lam mu hw)⟩
            (Subtype.ext (divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(-1, i, n)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate n (-1, i) ++ [] := divHom_single_down_val i n lam mu hw
  have hLc := nilLong_blockCross_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf
  have hL : ((nilLong (fun r => -blockCross f (-1) i [] [] n r) n : End f) : f ⟶ f) ∈
      Grading.deg f f ((n.choose 2 : ℕ) * -(2 * (C.d i : ℤ))) := by
    rw [nilLong_neg]
    rcases neg_one_pow_eq_or (End f) (n.choose 2) with h1 | h1
    · rw [h1, one_mul]
      exact hLc
    · rw [h1, neg_one_mul]
      exact (Grading.deg f f _).neg_mem hLc
  exact exists_classOfShiftedIdem_eq_sum_of_isNilHecke f
    (isNilHecke_divHom_down i n lam mu hw Q hR hQ0) (2 * (C.d i : ℤ))
    (fun r hr => blockDot_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf hr)
    (nilStair_blockDot_mem_grading_deg C exDeg hα hRh f (-1) i [] [] n hf) hL
    (divIdem_comp_self Q hR hQ0 [(-1, i, n)] lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh [(-1, i, n)] lam mu hw)
    (divIdem_single_down i n lam mu hw)

end Down

section Transport

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

open Idempotents in
/-- Equal 1-morphisms with the same shift give isomorphic objects of the completed category of
shifted 1-morphisms. -/
theorem nonempty_karOfIdem_id_iso_of_eq {a b : B} {f f' : a ⟶ b} (hff : f = f') (t : ℤ) :
    Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f t) (𝟙 _) (Category.id_comp _) ≅
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f' t) (𝟙 _) (Category.id_comp _)) := by
  subst hff
  exact ⟨Iso.refl _⟩

end Transport

section Quantum

/-- The product of the `T (-j d)` for `j < n` is `T (-(n (n - 1) / 2) d)`. -/
theorem prod_T_neg_mul (d : ℤ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (LaurentPolynomial.T (-((j : ℤ) * d)) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-(((n.choose 2 : ℕ) : ℤ) * d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← LaurentPolynomial.T_add, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right]
    congr 1
    push_cast
    ring

/-- If the degrees `e j` have the generating function `∏ j < n, (1 + q + ⋯ + q ^ j)`, then the
sum of the `T ((2 e_j - n (n - 1) / 2) d)` is the balanced quantum factorial
`∏ j < n, ∑ s ≤ j, T ((2 s - j) d)` in the variable `T d`. -/
theorem sum_T_eq_prod_quantum (d : ℤ) (n : ℕ) {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (hc : ∑ j, (LaurentPolynomial.T (2 * d) : LaurentPolynomial ℤ) ^ e j =
      ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T (2 * d) : LaurentPolynomial ℤ) ^ s) :
    ∑ j, (LaurentPolynomial.T ((2 * (e j : ℤ) - (n.choose 2 : ℕ)) * d) : LaurentPolynomial ℤ) =
      ∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * d) : LaurentPolynomial ℤ) := by
  have h1 : ∀ (a : ℕ) (b : ℤ), (LaurentPolynomial.T ((2 * (a : ℤ) - b) * d) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T (-(b * d)) * LaurentPolynomial.T (2 * d) ^ a := by
    intro a b
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1
    ring
  have h2 : ∀ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1),
      (LaurentPolynomial.T ((2 * (s : ℤ) - (j : ℤ)) * d) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-((j : ℤ) * d)) * ∑ s ∈ Finset.range (j + 1),
        (LaurentPolynomial.T (2 * d) : LaurentPolynomial ℤ) ^ s := by
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => h1 s j
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, prod_T_neg_mul, ← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h1 (e j) _

end Quantum

end KacMoody
