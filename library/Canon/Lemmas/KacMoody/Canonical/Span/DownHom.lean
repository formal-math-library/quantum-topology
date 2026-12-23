/-
The lift to downward strands as a map to the 2-morphisms.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.DownLift
import Canon.Lemmas.KacMoody.Spanning.EndoFDBase

/-!
# The lift to downward strands as 2-morphisms

* `KacMoody.Spanning.opEntry`: the 2-morphism by which an operator acts.
* `KacMoody.Spanning.downHom`: the 2-morphism of an arrow of `B` bent to downward strands;
  `KacMoody.Spanning.downHom_comp`, `KacMoody.Spanning.downHom_one`: functoriality;
  `KacMoody.Spanning.downHom_mem_degree`: it keeps the degrees.
-/

universe u v w u₁ u₂ u₃ u₄

open PresentedBicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a : X}

/-- The projected operator of a span of diagrams acts by the class of the span. -/
theorem actsOn_of_wordProj_rep {T : Module.End k (Fam k act reg dom cod R a)} {m : PreCell k L G}
    {x y : List L} (hm : m ∈ cells k act reg dom cod a x y)
    (hT : T = wordProj k act reg dom cod R a x * rep k act reg dom cod R a m) :
    ActsOn T x y (Hom₂.mk R m hm) := by
  intro g _
  refine ⟨?_, fun w => ?_⟩
  · rw [hT, Module.End.mul_apply, wordProj_wordProj]
  · rw [hT, Module.End.mul_apply, wordProj_apply_self, rep_apply_of_mem_cells hm]

/-- An operator that acts by a class acts at equal words by the class of an equal span. -/
theorem ActsOn.congr_mk {T : Module.End k (Fam k act reg dom cod R a)} {x y x' y' : List L}
    {m m' : PreCell k L G} {hm : m ∈ cells k act reg dom cod a x y}
    (hT : ActsOn T x y (Hom₂.mk R m hm)) (hx : x = x') (hy : y = y')
    (hm' : m' ∈ cells k act reg dom cod a x' y') (h : m' = m) :
    ActsOn T x' y' (Hom₂.mk R m' hm') := by
  subst hx hy h
  exact hT

/-- An operator that acts by a 2-morphism acts at equal words by a 2-morphism of the same
degrees. -/
theorem ActsOn.exists_congr {gdeg : G → ℤ} {T : Module.End k (Fam k act reg dom cod R a)}
    {x y x' y' : List L} {τ : Hom₂ k act reg dom cod R a x y} (hT : ActsOn T x y τ)
    (hx : x = x') (hy : y = y') :
    ∃ τ', ActsOn T x' y' τ' ∧ ∀ n, τ ∈ Hom₂.degree gdeg R a x y n →
      τ' ∈ Hom₂.degree gdeg R a x' y' n := by
  subst hx hy
  exact ⟨τ, hT, fun _ h => h⟩

end PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The entry at `(x, y)` of the value of an operator on the identity of the word `y`: the
2-morphism by which it acts, if it acts by one. -/
noncomputable def opEntry (a : X) (x y : List (Letter I)) :
    Module.End k (UFam k α R a) →ₗ[k]
      Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a x y where
  toFun T := T (PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) R a y (idFam k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a)) x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An operator that acts by a 2-morphism has it as its entry. -/
theorem _root_.PresentedBicategory.ActsOn.opEntry_eq {a : X} {x y : List (Letter I)}
    {T : Module.End k (UFam k α R a)}
    {τ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a x y}
    (hT : ActsOn T x y τ) : opEntry a x y T = τ := by
  have hg := hT (PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
    (Gen.cod leftCod) R a y (idFam k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a)) (wordProj_wordProj _ _ _)
  show _ = τ
  rw [opEntry, LinearMap.coe_mk, AddHom.coe_mk, hg.2 y, wordProj_apply_self, idFam_self,
    Hom₂.comp_one]

/-- The word `E_x F_(x.reverse)` goes from a weight to itself. -/
theorem wordAct_Eword_Fword_reverse (x : List I) (μ : X) :
    wordAct (act α) (Eword x) (wordAct (act α) (Fword x).reverse μ) = μ := by
  induction x generalizing μ with
  | nil => rfl
  | cons j x ih => simp [act, wordAct_append, ih]

section Degree

variable (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)

variable (α) in
/-- The degree of the nested cups `η'` to `E_x F_(x.reverse)` over the weight `μ`. -/
def cupsDeg : List I → X → ℤ
  | [], _ => 0
  | j :: x, μ => (C.d j : ℤ) * (1 - h j μ) + cupsDeg x (μ - α j)

/-- The degree of the nested cups depends only on the letters of the word. -/
theorem cupsDeg_perm {x y : List I} (hα : ∀ i j, h i (α j) = C.cartan i j) (hxy : x.Perm y)
    (μ : X) : cupsDeg α C h x μ = cupsDeg α C h y μ := by
  induction hxy generalizing μ with
  | nil => rfl
  | cons i _ ih => rw [cupsDeg, cupsDeg, ih]
  | swap i j l =>
    have e : (C.d i : ℤ) * h i (α j) = (C.d j : ℤ) * h j (α i) := by
      rw [hα, hα]
      exact C.symm i j
    simp only [cupsDeg, map_sub, mul_sub, mul_one, e, show μ - α j - α i = μ - α i - α j by abel]
    linarith
  | trans _ _ ih₁ ih₂ => exact (ih₁ μ).trans (ih₂ μ)

/-- The nested cups are a 2-morphism of degree `cupsDeg` over each weight, written between the
two words. -/
theorem exists_cups_cell (x : List I) (b : X) :
    ∃ γ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R b [] (Eword x ++ (Fword x).reverse)
        (cupsDeg α C h x b),
      ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
        ActsOn (cupsP a ur v x : Module.End k (UFam k α R a)) (ur.reverse ++ v)
          (ur.reverse ++ (Eword x ++ (Fword x).reverse) ++ v)
          (Hom₂.whisker ur.reverse v hv (by simp) rfl γ) := by
  induction x generalizing b with
  | nil =>
    refine ⟨Hom₂.one R b [], Hom₂.one_mem_degree b [], fun a ur v hv => ?_⟩
    refine actsOn_of_wordProj_rep _ ?_
    rw [map_one, map_one, mul_one, cupsP, P]
  | cons j x ih =>
    obtain ⟨γ, hγ, hact⟩ := ih (b - α j)
    have hw : wordAct (act α) [(-1, j)] b = b - α j := by simp [act, sub_eq_add_neg]
    have hdeg := gen_lunit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h) b [] j []
    rw [wordAct_nil] at hdeg
    refine ⟨Hom₂.comp (Hom₂.mk R _ (gen_lunit_mem_cells b [] j []))
      (Hom₂.whisker [(1, j)] [(-1, j)] hw (by simp) (by simp) γ),
      Hom₂.comp_mem_degree (Hom₂.mk_mem_degree _ hdeg) (Hom₂.whisker_mem_degree _ _ _ _ _ hγ),
      fun a ur v hv => ?_⟩
    have h2 := hact a ((1, j) :: ur) ((-1, j) :: v) (by rw [wordAct_cons, hv, ← hw]; rfl)
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk γ
    rw [cupsP, Hom₂.whisker_mk, Hom₂.comp_mk, Hom₂.whisker_mk]
    have hl := actsOn_of_rep (R := R)
      (T := (Zlunit a ur j v : Module.End k (UFam k α R a)))
      (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv (x' := ur.reverse ++ v)
        (y' := ((1, j) :: ur).reverse ++ (-1, j) :: v) (by simp) (by simp)
        (gen_lunit_mem_cells b [] j [])) (by
        rw [rep_whisk_gen k α a _ ur.reverse v [] [] (Gen.lunit j) hv, List.reverse_reverse]
        rfl)
      fun g => P_Zlunit a ur [] j v _ (by simp) g
    rw [Hom₂.whisker_mk] at h2
    refine (hl.mul h2).congr_mk rfl (by simp) _ ?_
    show _ = _ * whisk k ((1, j) :: ur).reverse ((-1, j) :: v) m
    simp only [map_mul, whisk_whisk, List.reverse_cons, List.cons_append, List.nil_append]

/-- The nested caps are a 2-morphism of the opposite degree over each weight, written between
the two words. -/
theorem exists_caps_cell (hα : ∀ i j, h i (α j) = C.cartan i j) (x : List I) (b : X) :
    ∃ κ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R b ((Fword x).reverse ++ Eword x) []
        (-cupsDeg α C h x (wordAct (act α) (Eword x) b)),
      ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
        ActsOn (capsP a ur v x : Module.End k (UFam k α R a))
          (ur.reverse ++ ((Fword x).reverse ++ Eword x) ++ v) (ur.reverse ++ v)
          (Hom₂.whisker ur.reverse v hv rfl (by simp) κ) := by
  induction x generalizing b with
  | nil =>
    refine ⟨Hom₂.one R b [], ?_, fun a ur v hv => ?_⟩
    · rw [cupsDeg, neg_zero]
      exact Hom₂.one_mem_degree b []
    refine (actsOn_wordProj (ur.reverse ++ v)).congr_mk (by simp) rfl _ ?_
    rw [map_one]
  | cons j x ih =>
    obtain ⟨κ, hκ, hact⟩ := ih b
    obtain ⟨W, hW⟩ : ∃ W, W = wordAct (act α) (Eword x) b := ⟨_, rfl⟩
    have hm : whisk k (Fword x).reverse (Eword x) (gen k α W [] (Gen.lcounit j) []) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b
          ((Fword (j :: x)).reverse ++ Eword (j :: x)) ((Fword x).reverse ++ Eword x) :=
      Hom₂.whisk_mem_cells_of_eq _ _ hW.symm (by simp) (by simp) (gen_lcounit_mem_cells _ [] j [])
    have hdeg := whisk_mem_homogeneousPart (Fword x).reverse (Eword x)
      (gen_lcounit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h) W [] j [])
    rw [wordAct_nil] at hdeg
    refine ⟨Hom₂.comp (Hom₂.mk R _ hm) κ, ?_, fun a ur v hv => ?_⟩
    · have hd := Hom₂.comp_mem_degree (Hom₂.mk_mem_degree (R := R) hm hdeg) hκ
      have hw : wordAct (act α) (Eword (j :: x)) b = W + α j := by simp [hW, act]
      convert hd using 2
      rw [hw, cupsDeg, add_sub_cancel_right, map_add, hα, C.cartan_diag, hW]
      ring
    obtain ⟨m, hm', rfl⟩ := Hom₂.exists_mk κ
    have hl := actsOn_of_rep (R := R)
      (T := (Zlcounit a (Fword x ++ ur) j (Eword x ++ v) : Module.End k (UFam k α R a)))
      (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv
        (x' := ur.reverse ++ ((Fword (j :: x)).reverse ++ Eword (j :: x)) ++ v)
        (y' := ur.reverse ++ ((Fword x).reverse ++ Eword x) ++ v) rfl rfl hm) (by
        rw [whisk_whisk,
          rep_whisk_gen k α a _ (ur.reverse ++ (Fword x).reverse) (Eword x ++ v) [] []
          (Gen.lcounit j) (by rw [wordAct_append, hv, hW]), List.reverse_append,
          List.reverse_reverse, List.reverse_reverse]
        rfl)
      fun g => P_Zlcounit a (Fword x ++ ur) [] j (Eword x ++ v) _ (by simp) g
    have h2 := hact a ur v hv
    rw [Hom₂.whisker_mk] at h2
    rw [capsP, Hom₂.comp_mk, Hom₂.whisker_mk]
    refine (hl.mul h2).congr_mk rfl rfl _ ?_
    rw [map_mul]

end Degree

section DownHom

variable [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The 2-morphism from `F_(y.reverse)` to `F_(x.reverse)` of an arrow of `B` from `x` to `y`,
bent by nested cups and caps. -/
noncomputable def downHom (a : X) (x y : List I) :
    HalfHom Q x y →ₗ[k] Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (Fword y).reverse (Fword x).reverse :=
  opEntry a _ _ ∘ₗ downOp hQ0 hQs a [] [] x y

/-- The operator of an arrow of `B` between two words acts by its whiskered lift. -/
theorem actsOn_upOp (a : X) (ur v : List (Letter I)) {x y : List I} (t : HalfHom Q x y) :
    ActsOn (upOp hQ0 hQs a ur v x y t : Module.End k (UFam k α R a))
      (ur.reverse ++ (Eword x ++ v)) (ur.reverse ++ (Eword y ++ v))
      (Hom₂.whisker ur.reverse v rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (upHom₂ (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hQ0 hQs HasCoreRel.sub
          (wordAct (act α) v a) x y t)) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk t
  exact actsOn_of_wordProj_rep
    (Hom₂.whisk_mem_cells_of_eq ur.reverse v rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (halfUp_mem_cells _ hm)) rfl

/-- The bent operator acts by a 2-morphism, of the degree of the arrow if it is homogeneous. -/
theorem exists_actsOn_downOp (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) {x y : List I} (t : HalfHom Q x y) :
    ∃ τ, ActsOn (downOp hQ0 hQs a [] [] x y t : Module.End k (UFam k α R a))
        (Fword y).reverse (Fword x).reverse τ ∧
      ∀ n, t ∈ halfDegree Q C.pairing x y n →
        τ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a (Fword y).reverse (Fword x).reverse n := by
  obtain ⟨γ, hγ, hγa⟩ := exists_cups_cell (k := k) (α := α) (R := R) C h x (wordAct (act α) [] a)
  obtain ⟨κ, hκ, hκa⟩ := exists_caps_cell (k := k) (α := α) (R := R) C h hα y
    (wordAct (act α) ((Fword x).reverse ++ []) a)
  have ha₁ := hγa a (Fword y ++ []) [] rfl
  have hd₁ := Hom₂.whisker_mem_degree (a := a) (Fword y ++ []).reverse [] rfl
    (x' := (Fword y ++ []).reverse ++ [])
    (y' := (Fword y ++ []).reverse ++ (Eword x ++ (Fword x).reverse) ++ []) (by simp) rfl hγ
  have ha₂ := hκa a [] ((Fword x).reverse ++ []) rfl
  have hd₂ := Hom₂.whisker_mem_degree (a := a) ([] : List (Letter I)).reverse
    ((Fword x).reverse ++ []) rfl
    (x' := ([] : List (Letter I)).reverse ++ ((Fword y).reverse ++ Eword y) ++
      ((Fword x).reverse ++ []))
    (y' := ([] : List (Letter I)).reverse ++ ((Fword x).reverse ++ [])) rfl (by simp) hκ
  have ha := actsOn_upOp (α := α) (R := R) hQ0 hQs a (Fword y ++ []) ((Fword x).reverse ++ []) t
  obtain ⟨σ₁, hs₁, hd₁'⟩ := ha₁.exists_congr (gdeg := Gen.deg C h (leftDeg C h))
    (x' := (Fword y).reverse)
    (y' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp) (by simp)
  obtain ⟨σ₂, hs₂, hd₂'⟩ := ha₂.exists_congr (gdeg := Gen.deg C h (leftDeg C h))
    (x' := (Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) (y' := (Fword x).reverse)
    (by simp) (by simp)
  obtain ⟨σ, hs, hd'⟩ := ha.exists_congr (gdeg := Gen.deg C h (leftDeg C h))
    (x' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse))
    (y' := (Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) (by simp) (by simp)
  have hmul := (hs₁.mul hs).mul hs₂
  rw [mul_assoc] at hmul
  refine ⟨Hom₂.comp (Hom₂.comp σ₁ σ) σ₂, hmul, fun n ht => ?_⟩
  by_cases hxy : (y : Multiset I) = x
  swap
  · have hσ : σ = 0 := hs.opEntry_eq.symm.trans (by
      rw [halfHom_eq_zero_of_ne hxy t, map_zero, map_zero])
    rw [hσ, Hom₂.comp_zero, Hom₂.zero_comp]
    exact zero_mem _
  have hp : y.Perm x := Quotient.exact hxy
  have hw : wordAct (act α) (Eword y ++ ((Fword x).reverse ++ [])) a = a := by
    rw [wordAct_append, List.append_nil, show Eword y = upWord y from rfl,
      wordAct_upWord_of_perm hp]
    exact wordAct_Eword_Fword_reverse x a
  have h3 := Hom₂.comp_mem_degree (Hom₂.comp_mem_degree (hd₁' _ hd₁)
    (hd' n (Hom₂.whisker_mem_degree _ _ _ _ _ (upHom₂_mem_degree hQ0 hQs HasCoreRel.sub C h
      (leftDeg C h) _ ht)))) (hd₂' _ hd₂)
  convert h3 using 2
  rw [← wordAct_append, hw, wordAct_nil, cupsDeg_perm C h hα hp]
  ring

/-- The bent operator acts by the bent 2-morphism. -/
theorem actsOn_downOp (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) {x y : List I} (t : HalfHom Q x y) :
    ActsOn (downOp hQ0 hQs a [] [] x y t : Module.End k (UFam k α R a))
      (Fword y).reverse (Fword x).reverse (downHom hQ0 hQs a x y t) := by
  obtain ⟨τ, hτ, -⟩ := exists_actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a t
  rwa [show downHom (α := α) (R := R) hQ0 hQs a x y t = τ from hτ.opEntry_eq]

/-- The bent 2-morphism has the degree of the arrow. -/
theorem downHom_mem_degree (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) {x y : List I} {t : HalfHom Q x y} {n : ℤ}
    (ht : t ∈ halfDegree Q C.pairing x y n) :
    downHom (α := α) (R := R) hQ0 hQs a x y t ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
      (Fword y).reverse (Fword x).reverse n := by
  obtain ⟨τ, hτ, hd⟩ := exists_actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a t
  rw [show downHom (α := α) (R := R) hQ0 hQs a x y t = τ from hτ.opEntry_eq]
  exact hd n ht

/-- The bent identity is the identity. -/
theorem downHom_one [HasLeftRel α h Q c R] (a : X) (x : List I) :
    downHom (α := α) hQ0 hQs a x x (Hom₂.one _ () x) = Hom₂.one R a (Fword x).reverse := by
  rw [downHom, LinearMap.comp_apply]
  apply ActsOn.opEntry_eq
  rw [downOp_one]
  have e := actsOn_wordProj (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
    (cod := Gen.cod leftCod) (R := R) (a := a) (Fword x).reverse
  simpa [P] using e

/-- Bending reverses composition. -/
theorem downHom_comp [HasLeftRel α h Q c R] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) {x y z : List I} (t : HalfHom Q x y)
    (t' : HalfHom Q y z) :
    downHom (α := α) (R := R) hQ0 hQs a x z (Hom₂.comp t t') =
      Hom₂.comp (downHom hQ0 hQs a y z t') (downHom (R := R) hQ0 hQs a x y t) := by
  rw [downHom, LinearMap.comp_apply]
  apply ActsOn.opEntry_eq
  rw [downOp_comp]
  exact (actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a t').mul
    (actsOn_downOp (α := α) (R := R) hQ0 hQs C hα a t)

end DownHom

end Spanning

end KacMoody
