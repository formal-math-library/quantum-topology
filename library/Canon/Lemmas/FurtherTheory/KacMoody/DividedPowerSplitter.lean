/-
The splitter and the merger of two divided powers of `E_i`.
-/
import Canon.Lemmas.FurtherTheory.KLR.NilSplitter
import Canon.Lemmas.KacMoody.BlockDegrees
import Canon.Lemmas.KacMoody.DividedPowerFactorial
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Splitting divided powers

* `FurtherTheory.exists_splitter`: for dots and crossings of degrees `2 d` and `-2 d` on a
  1-morphism of a graded bicategory, the image of the idempotent of `p + q` strands is a summand
  of the image of the idempotent of two blocks of `p` and `q` strands.
* `FurtherTheory.exists_splitter_divPowObj`: so `E_i^(p + q)` is a summand of `E_i^(p) E_i^(q)`, by
  two 2-morphisms of degree `-p q d_i` and dots of degree `2 p q d_i` between them.
-/

open CategoryTheory Bicategory KacMoody PresentedBicategory KLRAlgebra

universe w v u

namespace FurtherTheory

/-- Pairs in a disjoint union. -/
theorem choose_two_add (p q : ℕ) : (p + q).choose 2 = p.choose 2 + q.choose 2 + p * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (p + q) 1, Nat.choose_succ_succ' q 1, ih]
    simp
    ring

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}
  {f : a ⟶ b} {X T : ℕ → End f} {d : ℤ}

/-- The degree of a power of a 2-endomorphism. -/
theorem pow_mem_deg {x : End f} {m : ℤ} (hx : x ∈ Grading.deg f f m) (n : ℕ) :
    x ^ n ∈ Grading.deg f f (n * m) := by
  induction n with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ n ih =>
    rw [pow_succ]
    exact Grading.mem_of_eq (by push_cast; ring) (end_mul_mem_deg ih hx)

/-- The degree of one dot on each of `m` strands. -/
theorem nilDots_mem_deg {m : ℕ} (hX : ∀ r, r < m → X r ∈ Grading.deg f f d) :
    nilDots X m ∈ Grading.deg f f (m * d) := by
  induction m with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ m ih =>
    exact Grading.mem_of_eq (by push_cast; ring)
      (end_mul_mem_deg (ih fun r hr => hX r (by omega)) (hX m (by omega)))

/-- The degree of the staircase of dots. -/
theorem nilStair_mem_deg {m : ℕ} (hX : ∀ r, r < m → X r ∈ Grading.deg f f d) :
    nilStair X m ∈ Grading.deg f f (m.choose 2 * d) := by
  induction m with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ m ih =>
    exact Grading.mem_of_eq (by rw [Nat.choose_succ_succ' m 1]; push_cast; simp; ring)
      (end_mul_mem_deg (nilDots_mem_deg fun r hr => hX r (by omega))
        (ih fun r hr => hX r (by omega)))

/-- The degree of the crossing of `m` strands. -/
theorem nilLong_mem_deg {m : ℕ} (hT : ∀ r, r + 1 < m → T r ∈ Grading.deg f f d) :
    nilLong T m ∈ Grading.deg f f (m.choose 2 * d) := by
  have hc : ∀ j, j < m → nilCyc T j ∈ Grading.deg f f (j * d) := fun j hj => by
    induction j with
    | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
    | succ j ih =>
      exact Grading.mem_of_eq (by push_cast; ring) (end_mul_mem_deg (hT j hj) (ih (by omega)))
  induction m with
  | zero => exact Grading.mem_of_eq (by simp) (Grading.id_mem f)
  | succ m ih =>
    exact Grading.mem_of_eq (by rw [Nat.choose_succ_succ' m 1]; push_cast; simp; ring)
      (end_mul_mem_deg (ih (fun r hr => hT r (by omega)) fun j hj => hc j (by omega))
        (hc m (by omega)))

/-- A 2-endomorphism between two idempotents of a 1-morphism, as a 2-morphism of their images. -/
noncomputable def idemHom {s t : ℤ} {e e' : f ⟶ f} {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0}
    {he' : e' ≫ e' = e'} {hd' : e' ∈ Grading.deg f f 0} (x : f ⟶ f)
    (hx : x ∈ Grading.deg f f (s - t)) (h₁ : e ≫ x = x) (h₂ : x ≫ e' = x) :
    Shifted.idemObj f s e he hd ⟶ Shifted.idemObj f t e' he' hd' where
  f := matOfMap (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
    (f := Shifted.Hom.mk f s) (g := Shifted.Hom.mk f t) ⟨x, hx⟩
  comm := by
    refine (congrArg (_ ≫ ·) (matOfMap_comp _ _)).trans ((matOfMap_comp _ _).trans ?_)
    exact congrArg matOfMap (Subtype.ext ((congrArg (e ≫ ·) h₂).trans h₁))

variable {p q : ℕ}

/-- The image of the idempotent of `p + q` strands is a summand of the image of the idempotent of
the two blocks of `p` and of `q` strands: the splitter and the merger. -/
theorem exists_splitter (h : IsNilHecke X T (p + q))
    (hX : ∀ r, r < p + q → X r ∈ Grading.deg f f (2 * d))
    (hT : ∀ r, r + 1 < p + q → T r ∈ Grading.deg f f (-(2 * d))) {s u v : ℤ}
    (hu : u = s + 2 * (p * q * d)) (hv : v = s) {e e' : End f}
    (he : e = nilStair X (p + q) * nilLong T (p + q)) (he' : e' = blockPair X T p q)
    (hi : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) (hi' : e' ≫ e' = e')
    (hd' : e' ∈ Grading.deg f f 0) :
    ∃ (split : Shifted.idemObj f s e hi hd ⟶ Shifted.idemObj f u e' hi' hd')
      (dots : Shifted.idemObj f u e' hi' hd' ⟶ Shifted.idemObj f v e' hi' hd')
      (merge : Shifted.idemObj f v e' hi' hd' ⟶ Shifted.idemObj f s e hi hd),
      split ≫ dots ≫ merge = 𝟙 _ := by
  subst hu hv
  let S : f ⟶ f := (splitter X T p q : End f)
  let P : f ⟶ f := (nilDots X p ^ q : End f)
  have hs₁ : e ≫ S = S := by
    subst he
    exact splitter_mul_idem h
  have hs₂ : S ≫ e' = S := by
    subst he'
    exact blockPair_mul_splitter h
  have hm : e' ≫ e = e := by
    subst he he'
    exact idem_mul_blockPair h
  have hp : (S ≫ P) ≫ e = e := by
    subst he
    exact idem_mul_dots_mul_splitter h
  have hS : S ∈ Grading.deg f f (v - (v + 2 * (p * q * d))) := by
    refine Grading.mem_of_eq ?_ (end_mul_mem_deg (end_mul_mem_deg
      (nilStair_mem_deg fun r hr => hX r (by omega)) (nilStair_mem_deg fun r hr => hX _ (by omega)))
      (nilLong_mem_deg hT))
    have hc : ((p + q).choose 2 : ℤ) = p.choose 2 + q.choose 2 + p * q := by
      exact_mod_cast choose_two_add p q
    rw [hc]
    ring
  have hP : P ∈ Grading.deg f f (v + 2 * (p * q * d) - v) :=
    Grading.mem_of_eq (by ring) (pow_mem_deg (nilDots_mem_deg fun r hr => hX r (by omega)) q)
  refine ⟨idemHom S hS hs₁ hs₂, idemHom (e' ≫ P ≫ e') ?_ ?_ ?_, idemHom e ?_ hm hi, ?_⟩
  · exact Grading.mem_of_eq (by ring) (Grading.comp_mem hd' (Grading.comp_mem hP hd'))
  · rw [← Category.assoc, hi']
  · simp only [Category.assoc, hi']
  · exact Grading.mem_of_eq (sub_self v).symm hd
  · refine Idempotents.Karoubi.Hom.ext ?_
    refine (congrArg (_ ≫ ·) (matOfMap_comp _ _)).trans ((matOfMap_comp _ _).trans ?_)
    refine congrArg matOfMap (Subtype.ext ?_)
    show S ≫ (e' ≫ P ≫ e') ≫ e = e
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc, hs₂, ← Category.assoc, hp]

end Graded

section Presented

universe w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (i : I) (p q : ℕ)

/-- The idempotent of two blocks of upward strands of one colour. -/
theorem toEnd_seqIdem_pair (hf : f.1 = List.replicate (p + q) (1, i)) :
    toEnd f (seqIdem k α a.as [(1, i, p), (1, i, q)] []) =
      blockPair (blockDot f 1 i [] [] (p + q)) (blockCross f 1 i [] [] (p + q)) p q := by
  have h₁ : f.1 = [] ++ List.replicate p (1, i) ++ List.replicate q (1, i) := by
    rw [hf, List.replicate_add, List.nil_append]
  have h₂ : f.1 = List.replicate p (1, i) ++ List.replicate q (1, i) ++ [] := by
    rw [hf, List.replicate_add, List.append_nil]
  have e₁ := toEnd_blockIdem f 1 i [] (List.replicate q (1, i)) p h₁
  have e₂ := toEnd_blockIdem f 1 i (List.replicate p (1, i)) [] q h₂
  rw [if_pos rfl, one_smul] at e₁ e₂
  have d₁ : ∀ r, r < p → blockDot f 1 i [] (List.replicate q (1, i)) p r =
      blockDot f 1 i [] [] (p + q) r := fun r hr => by
    rw [blockDot, blockDot, ← List.replicate_add, List.append_nil]
    congr 3
    omega
  have c₁ : ∀ r, r + 1 < p → blockCross f 1 i [] (List.replicate q (1, i)) p r =
      blockCross f 1 i [] [] (p + q) r := fun r hr => by
    rw [blockCross, blockCross, ← List.replicate_add, List.append_nil]
    congr 3
    omega
  have d₂ : ∀ r, r < q → blockDot f 1 i (List.replicate p (1, i)) [] q r =
      blockDot f 1 i [] [] (p + q) (p + r) := fun r hr => by
    rw [blockDot, blockDot, ← List.replicate_add, List.nil_append]
    congr 4
    omega
  have c₂ : ∀ r, r + 1 < q → blockCross f 1 i (List.replicate p (1, i)) [] q r =
      blockCross f 1 i [] [] (p + q) (p + r) := fun r hr => by
    rw [blockCross, blockCross, ← List.replicate_add, List.nil_append]
    congr 4
    omega
  rw [nilStair_congr fun r hr => d₁ r (by omega), nilLong_congr c₁] at e₁
  rw [nilStair_congr fun r hr => d₂ r (by omega), nilLong_congr c₂] at e₂
  rw [blockPair, ← e₁, ← e₂, ← toEnd_mul]
  · simp [seqIdem, plainWord]
  · rw [h₁]
    exact blockIdem_mem_cells _ _ _ _ _ _
  · rw [h₂]
    exact blockIdem_mem_cells _ _ _ _ _ _

end Presented

section U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  [Fact (IsBubbleCompatible α h Q c)]

/-- The divided power `E_i^(p + q)` is a summand of `E_i^(p) E_i^(q)`. -/
theorem exists_splitter_divPowObj (i : I) (p q : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, p + q)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α [(1, i, p), (1, i, q)] = mu) (t : ℤ) :
    let E := U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, p + q)] lam mu hw
    let EE := U.divPowObj k α h Q c C hα hQ0 hQ [(1, i, p), (1, i, q)] lam mu hw'
    ∃ (split : E t ⟶ EE (t + C.d i * (p * q)))
      (dots : EE (t + C.d i * (p * q)) ⟶ EE (t - C.d i * (p * q)))
      (merge : EE (t - C.d i * (p * q)) ⟶ E t), split ≫ dots ≫ merge = 𝟙 _ := by
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n := fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (extendedRel_homogeneous hα c lam x y)
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := PresentedBicategory.grading (Gen.deg C h (leftDeg C h)) hRh
  intro E EE
  let f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) fun lam x y => coreRel k α Q lam x y ∪
      extendedRel k α h c lam x y) ⟶ PresentedBicategory.mk mu := divHom [(1, i, p + q)] lam mu hw
  have hf : f.1 = List.replicate (p + q) (1, i) := by
    show plainWord [((1 : ℤˣ), i, p + q)] = _
    simp [plainWord]
  have hf' : f.1 = [] ++ List.replicate (p + q) (1, i) ++ [] := by simpa using hf
  have hN := isNilHecke_blockUp f i [] [] (p + q) Q (fun _ _ _ => Set.subset_union_left) (hQ0 i) hf'
  have hshift : divShift C [(1, i, p), (1, i, q)] =
      divShift C [(1, i, p + q)] + C.d i * (p * q) := by
    simp only [divShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, choose_two_add]
    push_cast
    ring
  suffices H : ∀ (g : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) fun lam x y => coreRel k α Q lam x y ∪
        extendedRel k α h c lam x y) ⟶ PresentedBicategory.mk mu) (_ : f = g) (e' : End g)
      (_ : e' = toEnd g (seqIdem k α lam [(1, i, p), (1, i, q)] [])) (hi' : e' ≫ e' = e')
      (hd' : e' ∈ Grading.deg g g 0) (u v : ℤ)
      (_ : u = divShift C [(1, i, p + q)] + t + 2 * (p * q * C.d i))
      (_ : v = divShift C [(1, i, p + q)] + t),
      ∃ (split : E t ⟶ Shifted.idemObj g u e' hi' hd')
        (dots : Shifted.idemObj g u e' hi' hd' ⟶ Shifted.idemObj g v e' hi' hd')
        (merge : Shifted.idemObj g v e' hi' hd' ⟶ E t), split ≫ dots ≫ merge = 𝟙 _ by
    refine H (divHom [(1, i, p), (1, i, q)] lam mu hw') (Subtype.ext (hf.trans ?_))
      (KacMoody.divIdem [(1, i, p), (1, i, q)] lam mu hw') (toEnd_of_mem _ _).symm
      (U.divIdem_comp_self k α h Q c hQ0 _ lam mu hw')
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ lam mu hw') _ _
      (by rw [hshift]; ring) (by rw [hshift]; ring)
    show _ = plainWord [((1 : ℤˣ), i, p), (1, i, q)]
    simp [plainWord]
  rintro g rfl e' he' hi' hd' u v hu hv
  exact exists_splitter hN (fun r hr => blockDot_mem_grading_deg C _ hα hRh f 1 i [] [] _ hf' hr)
    (fun r hr => blockCross_mem_grading_deg C _ hα hRh f 1 i [] [] _ hf' hr) hu hv
    (divIdem_single_up i (p + q) lam mu hw) (he'.trans (toEnd_seqIdem_pair f i p q hf))
    (U.divIdem_comp_self k α h Q c hQ0 [(1, i, p + q)] lam mu hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, p + q)] lam mu hw) hi' hd'

end U

end FurtherTheory
