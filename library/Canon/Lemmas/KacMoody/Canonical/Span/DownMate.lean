/-
The arrows of Rouquier's category `B` on upward strands from their bends to downward strands.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.DownHom

/-!
# The mate of the lift to downward strands

* `KacMoody.Spanning.cupsP_downOp_capsP`: bending the bent operator back gives the operator of
  the arrow.
* `KacMoody.Spanning.exists_upHom₂_eq_downHom`: the 2-morphism of an arrow on upward strands
  factors through its bent 2-morphism, whiskered on both sides, after nested cups.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- Bending the bent operator back between the same words gives the operator of the arrow. -/
theorem cupsP_downOp_capsP [HasLeftRel α h Q c R] (a : X) (ur v : List (Letter I)) {x y : List I}
    (t : HalfHom Q x y) :
    cupsP a ur (Eword x ++ v) y * downOp hQ0 hQs a ((Eword y).reverse ++ ur) (Eword x ++ v) x y t *
        capsP a ((Eword y).reverse ++ ur) v x =
      (upOp hQ0 hQs a ur v x y t : Module.End k (UFam k α R a)) := by
  by_cases hxy : (y : Multiset I) = x
  swap
  · rw [halfHom_eq_zero_of_ne hxy t, map_zero, map_zero, mul_zero, zero_mul]
  ext f : 1
  have hux := isSpanOp_cupsP (α := α) (R := R) a x
  have huy := isSpanOp_cupsP (α := α) (R := R) a y
  have hcx := isSpanOp_capsP (α := α) (R := R) a x
  have hup : IsSpanOp (α := α) (R := R) a (fun ur v => upOp hQ0 hQs a ur v x y t)
      (Eword x) (Eword y) := isSpanOp_upOp hQ0 hQs a hxy t
  -- the cups of `y` move down to its caps
  have e1 := fun g => huy.exch hux ur [] (Eword x ++ v) g
  have e2 := fun g => IsSpanOp.exch_upOp hQ0 hQs huy ur
    ((Fword x).reverse ++ (Eword x ++ v)) t g
  -- the arrow moves down past the caps of `x`
  have e3 := fun g => hup.exch hcx ur [] v g
  simp only [show ∀ l : List I, upWord l = Eword l from fun _ => rfl, List.reverse_append,
    List.reverse_reverse, List.reverse_nil, List.nil_append, List.append_nil,
    List.append_assoc] at e1 e2 e3
  simp only [Module.End.mul_apply, downOp_apply]
  rw [e1, e2, cupsP_capsP']
  have eP := fun g => LinearMap.congr_fun
    (upOp_mul_P (α := α) (R := R) hQ0 hQs a ur ((Fword x).reverse ++ (Eword x ++ v)) t) g
  simp only [Module.End.mul_apply, show ∀ l : List I, upWord l = Eword l from fun _ => rfl] at eP
  rw [eP, e3, cupsP_capsP']
  exact LinearMap.congr_fun (P_mul_upOp hQ0 hQs a ur v t) f

/-- The bent operator between any two words acts by the whiskered bent 2-morphism. -/
theorem actsOn_downOp_whisker (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) {a b : X} (ur v : List (Letter I))
    (hv : wordAct (act α) v a = b) {x y : List I} (t : HalfHom Q x y) :
    ActsOn (downOp hQ0 hQs a ur v x y t : Module.End k (UFam k α R a))
      (ur.reverse ++ (Fword y).reverse ++ v) (ur.reverse ++ (Fword x).reverse ++ v)
      (Hom₂.whisker ur.reverse v hv rfl rfl (downHom hQ0 hQs b x y t)) := by
  obtain ⟨γ, -, hγa⟩ := exists_cups_cell (k := k) (α := α) (R := R) C h x b
  obtain ⟨mγ, hmγ, rfl⟩ := Hom₂.exists_mk γ
  obtain ⟨κ, -, hκa⟩ := exists_caps_cell (k := k) (α := α) (R := R) C h hα y
    (wordAct (act α) (Fword x).reverse b)
  obtain ⟨mκ, hmκ, rfl⟩ := Hom₂.exists_mk κ
  obtain ⟨m₀, hm₀, rfl⟩ := Hom₂.exists_mk t
  let m := whisk k (Fword y).reverse [] mγ *
    whisk k (Fword y).reverse (Fword x).reverse
      (halfUp k α (wordAct (act α) (Fword x).reverse b) m₀) * whisk k [] (Fword x).reverse mκ
  have h₁ : whisk k (Fword y).reverse [] mγ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) b (Fword y).reverse
        ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) :=
    Hom₂.whisk_mem_cells_of_eq _ _ (wordAct_nil b) (by simp) (by simp) hmγ
  have h₀ : whisk k (Fword y).reverse (Fword x).reverse
      (halfUp k α (wordAct (act α) (Fword x).reverse b) m₀) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b
        ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse))
        ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (halfUp_mem_cells _ hm₀)
  have h₂ : whisk k [] (Fword x).reverse mκ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) b ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse))
        (Fword x).reverse :=
    Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) hmκ
  have hm := mul_mem_cells (mul_mem_cells h₁ h₀) h₂
  -- at every position the factors act by the whiskered factors
  have key : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (downOp hQ0 hQs a ur v x y (Hom₂.mk _ m₀ hm₀) : Module.End k (UFam k α R a))
        (ur.reverse ++ (Fword y).reverse ++ v) (ur.reverse ++ (Fword x).reverse ++ v)
        (Hom₂.mk R (whisk k ur.reverse v m)
          (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv rfl rfl hm)) := by
    intro a ur v hv
    have a₁ := hγa a (Fword y ++ ur) v hv
    have a₂ := hκa a ur ((Fword x).reverse ++ v) (by rw [wordAct_append, hv])
    have a₀ := actsOn_upOp (α := α) (R := R) hQ0 hQs a (Fword y ++ ur) ((Fword x).reverse ++ v)
      (Hom₂.mk _ m₀ hm₀)
    rw [Hom₂.whisker_mk] at a₁ a₂
    have b₁ := a₁.congr_mk (x' := ur.reverse ++ (Fword y).reverse ++ v)
      (y' := ur.reverse ++ ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) ++ v)
      (by simp) (by simp) (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv rfl rfl h₁)
      (by simp [whisk_whisk])
    have b₀ := ActsOn.congr_mk a₀
      (x' := ur.reverse ++ ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) ++ v)
      (y' := ur.reverse ++ ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) ++ v)
      (by simp) (by simp) (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv rfl rfl h₀)
      (by rw [wordAct_append, hv, whisk_whisk, List.reverse_append]; rfl)
    have b₂ := a₂.congr_mk
      (x' := ur.reverse ++ ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) ++ v)
      (y' := ur.reverse ++ (Fword x).reverse ++ v)
      (by simp) (by simp) (Hom₂.whisk_mem_cells_of_eq ur.reverse v hv rfl rfl h₂)
      (by simp [whisk_whisk])
    have hmul := (b₁.mul b₀).mul b₂
    rw [mul_assoc, Hom₂.comp_mk, Hom₂.comp_mk] at hmul
    exact hmul.congr_mk rfl rfl _ (by simp only [m, map_mul])
  have hb := (key b [] [] (wordAct_nil b)).congr_mk (x' := (Fword y).reverse)
    (y' := (Fword x).reverse) (by simp) (by simp) hm (whisk_nil m).symm
  rw [show downHom (α := α) (R := R) hQ0 hQs b x y (Hom₂.mk _ m₀ hm₀) = Hom₂.mk R m hm from
    hb.opEntry_eq, Hom₂.whisker_mk]
  exact key a ur v hv

/-- **The mate.** The 2-morphism of an arrow of `B` on upward strands is nested cups, then the
bent 2-morphism between the two upward words, then a fixed 2-morphism. -/
theorem exists_upHom₂_eq_downHom [HasLeftRel α h Q c R] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) {a b : X} (x y : List I)
    (hab : wordAct (act α) (Eword x) b = a) :
    ∃ (γ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a []
        (Eword y ++ (Fword y).reverse))
      (κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b
        (Eword y ++ (Fword x).reverse ++ Eword x) (Eword y)),
      ∀ t : HalfHom Q x y,
        upHom₂ (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hQ0 hQs HasCoreRel.sub
            b x y t =
          Hom₂.comp (Hom₂.comp (Hom₂.whisker [] (Eword x) hab (x' := Eword x)
              (y' := Eword y ++ (Fword y).reverse ++ Eword x) (by simp) (by simp) γ)
            (Hom₂.whisker (Eword y) (Eword x) hab rfl rfl (downHom hQ0 hQs a x y t))) κ := by
  obtain ⟨γ, -, hγa⟩ := exists_cups_cell (k := k) (α := α) (R := R) C h y a
  obtain ⟨κ, -, hκa⟩ := exists_caps_cell (k := k) (α := α) (R := R) C h hα x b
  have hcap := hκa b (Eword y).reverse [] (wordAct_nil b)
  obtain ⟨κ', hκ', -⟩ := hcap.exists_congr (gdeg := Gen.deg C h (leftDeg C h))
    (x' := Eword y ++ (Fword x).reverse ++ Eword x) (y' := Eword y) (by simp) (by simp)
  refine ⟨γ, κ', fun t => ?_⟩
  have hcup := hγa b [] (Eword x ++ []) (by rw [List.append_nil]; exact hab)
  have hdown := actsOn_downOp_whisker (α := α) (R := R) hQ0 hQs C hα ((Eword y).reverse ++ [])
    (Eword x ++ []) (show wordAct (act α) (Eword x ++ []) b = a by rw [List.append_nil]; exact hab)
    t
  have hup := actsOn_upOp (α := α) (R := R) hQ0 hQs b [] [] t
  rw [← cupsP_downOp_capsP (h := h) (c := c)] at hup
  obtain ⟨mγ, hmγ, rfl⟩ := Hom₂.exists_mk γ
  generalize downHom (α := α) (R := R) hQ0 hQs a x y t = δ at hdown ⊢
  obtain ⟨mδ, hmδ, rfl⟩ := Hom₂.exists_mk δ
  obtain ⟨m₀, hm₀, rfl⟩ := Hom₂.exists_mk t
  rw [Hom₂.whisker_mk] at hcup hdown
  have b₁ := hcup.congr_mk (x' := Eword x) (y' := Eword y ++ (Fword y).reverse ++ Eword x)
    (by simp) (by simp)
    (Hom₂.whisk_mem_cells_of_eq [] (Eword x) hab (by simp) (by simp) hmγ) (by simp)
  have b₂ := hdown.congr_mk (x' := Eword y ++ (Fword y).reverse ++ Eword x)
    (y' := Eword y ++ (Fword x).reverse ++ Eword x) (by simp) (by simp)
    (Hom₂.whisk_mem_cells_of_eq (Eword y) (Eword x) hab rfl rfl hmδ) (by simp)
  have hmul := (b₁.mul b₂).mul (by simpa using hκ')
  have b₀ := ActsOn.congr_mk hup (x' := Eword x) (y' := Eword y)
    (by simp) (by simp)
    (halfUp_mem_cells b hm₀) (by simp; rfl)
  simp only [List.append_nil] at hmul b₀
  exact b₀.opEntry_eq.symm.trans hmul.opEntry_eq

end Spanning

end KacMoody
