/-
The 2-morphisms between downward strands: bent arrows and bubbles in the rightmost region.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.Slide

/-!
# Spanning of the 2-morphisms between two words of letters `F`

* `KacMoody.Spanning.isDownModPos_whisker`: a closed diagram on the left of the word is a bent
  arrow up to the ideal of the positive degrees of the rightmost region.
* `KacMoody.Spanning.exists_sub_downHom_mem_rightIdeal`: so is every 2-morphism between two
  such words, when the 2-morphisms to the empty word are spanned by the normal forms.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A positive operator from the empty word to itself is a multiple of the projection. -/
theorem PosOp.exists_smul_one {b : X} {x y : List I} {T : Module.End k (UFam k α R b)}
    (hT : PosOp b [] x y T) (hx : x = []) (hy : y = []) :
    ∃ r : k, ActsOn T [] [] (r • Hom₂.one (act := act α) (reg := Gen.reg leftReg)
      (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) R b []) := by
  induction hT with
  | id x =>
    subst hx
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact actsOn_wordProj []
  | dot x₁ i x₂ y T _ _ => simp at hx
  | cross x₁ i j x₂ y T _ _ => simp at hx
  | add x y T T' _ _ ih ih' =>
    obtain ⟨r, hr⟩ := ih hx hy
    obtain ⟨r', hr'⟩ := ih' hx hy
    exact ⟨r + r', by rw [add_smul]; exact hr.add hr'⟩
  | smul x y r T _ ih =>
    obtain ⟨r', hr'⟩ := ih hx hy
    exact ⟨r * r', by rw [mul_smul]; exact hr'.smul r⟩
  | zero x y => exact ⟨0, by rw [zero_smul]; exact actsOn_zero _ _⟩

variable [HasCoreRel α Q R] [HasLeftRel α h Q c R] (C : QuantumGroup.CartanDatum I)
  (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hα : ∀ i j, h i (α j) = C.cartan i j)

include c hα in
/-- A closed diagram in the leftmost region is a bent arrow up to the ideal of the positive
degrees of the rightmost region. -/
theorem isDownModPos_whisker {a b : X} (x : List I) (hb : wordAct (act α) (Fword x).reverse a = b)
    (hstar : Star k α R b) (hslide : BubbleSlide k α R a)
    (π : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b [] []) :
    IsDownModPos h C hQ0 hQs a x
      (Hom₂.whisker [] (Fword x).reverse hb (by simp) (by simp) π) := by
  obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk π
  obtain ⟨n, T, B, hT, hB, hsum⟩ := hstar [] [] p hp
  choose r hr using fun j => (hT j).exists_smul_one rfl rfl
  have key : ∀ B ∈ Algebra.adjoin k (farBub k α R b), ∃ β, ActsOn B [] [] β ∧
      IsDownModPos h C hQ0 hQs a x
        (Hom₂.whisker [] (Fword x).reverse hb (by simp) (by simp) β) := by
    intro B hB
    induction hB using Algebra.adjoin_induction with
    | mem B hB =>
      obtain ⟨i, m, rfl | rfl⟩ := hB
      · have hm := bubbleCW_mem_cells (k := k) (α := α) b i m
        refine ⟨Hom₂.mk R _ hm, actsOn_of_rep hm ?_ fun g => P_Zlunit b [] [] i [] [] rfl _, ?_⟩
        · have e := rep_whisk_bubbleCW (R := R) k α b b [] [] i m rfl
          rw [whisk_nil] at e
          exact e.symm
        obtain ⟨τ, hτ, hs⟩ := exists_actsOn_bubAt (c := c) C hQ0 hQs hα hslide x [] (i := i)
          (B := ZbubCW a [] i m (Fword x).reverse) ⟨m, Or.inl (by simp)⟩
        have hB' := actsOn_of_rep (R := R) (T := ZbubCW a [] i m (Fword x).reverse)
          (Hom₂.whisk_mem_cells_of_eq [] (Fword x).reverse hb (x' := (Fword x).reverse)
            (y' := (Fword x).reverse) (by simp) (by simp) hm)
          (by rw [rep_whisk_bubbleCW k α a b _ _ _ _ hb]; rfl)
          (fun g => by
            simpa [P] using (isSpanOp_bubCW (α := α) (R := R) a i m).proj [] (Fword x).reverse g)
        revert τ
        rw [List.append_nil]
        intro τ hτ hs
        rwa [Hom₂.whisker_mk, ← hB'.opEntry_eq, hτ.opEntry_eq]
      · have hm := bubbleCCW_mem_cells (k := k) (α := α) b i m
        refine ⟨Hom₂.mk R _ hm, actsOn_of_rep hm ?_ fun g => P_Zunit b [] [] i [] [] rfl _, ?_⟩
        · have e := rep_whisk_bubbleCCW (R := R) k α b b [] [] i m rfl
          rw [whisk_nil] at e
          exact e.symm
        obtain ⟨τ, hτ, hs⟩ := exists_actsOn_bubAt (c := c) C hQ0 hQs hα hslide x [] (i := i)
          (B := ZbubCCW a [] i m (Fword x).reverse) ⟨m, Or.inr (by simp)⟩
        have hB' := actsOn_of_rep (R := R) (T := ZbubCCW a [] i m (Fword x).reverse)
          (Hom₂.whisk_mem_cells_of_eq [] (Fword x).reverse hb (x' := (Fword x).reverse)
            (y' := (Fword x).reverse) (by simp) (by simp) hm)
          (by rw [rep_whisk_bubbleCCW k α a b _ _ _ _ hb]; rfl)
          (fun g => by
            simpa [P] using (isSpanOp_bubCCW (α := α) (R := R) a i m).proj [] (Fword x).reverse g)
        revert τ
        rw [List.append_nil]
        intro τ hτ hs
        rwa [Hom₂.whisker_mk, ← hB'.opEntry_eq, hτ.opEntry_eq]
    | algebraMap r =>
      refine ⟨_, actsOn_algebraMap r [], ?_⟩
      have h1 := isDownModPos_smul_one (α := α) (R := R) (h := h) (c := c) C hQ0 hQs a x r
      rw [Hom₂.whisker_smul]
      convert h1 using 2
      exact Hom₂.mk_congr (map_one _)
    | add B B' _ _ ih ih' =>
      obtain ⟨β, hβ, hs⟩ := ih
      obtain ⟨β', hβ', hs'⟩ := ih'
      refine ⟨_, hβ.add hβ', ?_⟩
      rw [Hom₂.whisker_add]
      exact hs.add C hQ0 hQs hs'
    | mul B B' _ _ ih ih' =>
      obtain ⟨β, hβ, hs⟩ := ih
      obtain ⟨β', hβ', hs'⟩ := ih'
      refine ⟨_, hβ.mul hβ', ?_⟩
      rw [Hom₂.whisker_comp]
      exact hs.comp (c := c) C hQ0 hQs hα hs'
  choose β hβ hβs using fun j => key _ (hB j)
  have h1 : Hom₂.mk R p hp = ∑ j, r j • β j := by
    have h2 : (P b [] [] (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b p
        (seed k α R b)) : UFam k α R b) [] [] = Hom₂.mk R p hp := by
      rw [P, List.reverse_nil, List.nil_append, wordProj_apply_self, rep_apply_of_mem_cells hp,
        seed_nil_nil, Hom₂.comp_one]
    rw [← h2]
    have h3 := congrFun (congrFun hsum []) []
    simp only [Fword_nil, Eword_nil, List.reverse_nil, List.append_nil] at h3
    rw [h3, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 := hβ j _ (wordProj_seed b)
    rw [capsOp_nil, Module.End.one_apply, (hr j _ e1.1).2, e1.2, seed_nil_nil, Hom₂.comp_one,
      Hom₂.smul_comp, Hom₂.one_comp]
  rw [h1]
  clear h1 hsum
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty, ← zero_smul k (Hom₂.one (act := act α) (reg := Gen.reg leftReg)
      (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) R b []), Hom₂.whisker_smul, zero_smul,
      map_zero, sub_zero]
    exact zero_mem _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Hom₂.whisker_add, Hom₂.whisker_smul]
    obtain ⟨t, ht⟩ := hβs j
    refine IsDownModPos.add C hQ0 hQs ⟨r j • t, ?_⟩ ih
    rw [map_smul, ← smul_sub]
    exact Hom₂.smul_mem_rightIdeal _ ht

include c hα in
/-- **Spanning.** A 2-morphism between two words of letters `F` is a bent arrow of `B` up to the
ideal of the positive degrees of the rightmost region, when the 2-morphisms to the empty word
over the leftmost region are spanned by the normal forms and bubbles slide through strands. -/
theorem exists_sub_downHom_mem_rightIdeal {a b : X} (x y : List I)
    (hb : wordAct (act α) (Fword x).reverse a = b)
    (hstar : Star k α R b) (hslide : BubbleSlide k α R a)
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (Fword y).reverse (Fword x).reverse) :
    ∃ t : HalfHom Q x y, ξ - downHom hQ0 hQs a x y t ∈
      Hom₂.rightIdeal (Gen.deg C h (leftDeg C h)) R a (Fword y).reverse (Fword x).reverse := by
  have hEx : wordAct (act α) (Eword x) b = a := by
    rw [← hb]
    exact wordAct_Eword_Fword_reverse x a
  obtain ⟨γ, -, hγa⟩ := exists_cups_cell (k := k) (α := α) (R := R) C h x a
  obtain ⟨κx, -, hκx⟩ := exists_caps_cell (k := k) (α := α) (R := R) C h hα x b
  obtain ⟨κy, -, hκy⟩ := exists_caps_cell (k := k) (α := α) (R := R) C h hα y b
  obtain ⟨g, hg, rfl⟩ := Hom₂.exists_mk γ
  obtain ⟨kx, hkx, rfl⟩ := Hom₂.exists_mk κx
  obtain ⟨ky, hky, rfl⟩ := Hom₂.exists_mk κy
  -- the cups on the right of a word `F_z`, and the operators by which they and the caps act
  have hcup : ∀ z : List I,
      ActsOn (cupsP a (Fword z) [] x : Module.End k (UFam k α R a)) (Fword z).reverse
        ((Fword z).reverse ++ (Eword x ++ (Fword x).reverse))
        (Hom₂.whisker (Fword z).reverse [] (wordAct_nil a)
          (List.append_nil _ |>.trans (List.append_nil _))
          (List.append_nil _) (Hom₂.mk R g hg)) := fun z => by
    have e := hγa a (Fword z) [] (wordAct_nil a)
    exact e.congr_mk (List.append_nil _) (List.append_nil _) _ rfl
  have hcap : ∀ (z : List I) (p : PreCell k (Letter I) (Gen I X (LeftGen I X)))
      (hp : p ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b
        ((Fword z).reverse ++ Eword z) []),
      (∀ (a' : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a' = b),
        ActsOn (capsP a' ur v z : Module.End k (UFam k α R a'))
          (ur.reverse ++ ((Fword z).reverse ++ Eword z) ++ v) (ur.reverse ++ v)
          (Hom₂.whisker ur.reverse v hv rfl (by simp) (Hom₂.mk R p hp))) →
      ActsOn (capsP a [] (Fword x).reverse z : Module.End k (UFam k α R a))
          ((Fword z).reverse ++ (Eword z ++ (Fword x).reverse)) (Fword x).reverse
          (Hom₂.whisker [] (Fword x).reverse hb (by simp) rfl (Hom₂.mk R p hp)) ∧
        ActsOn (capsOp b z : Module.End k (UFam k α R b)) ((Fword z).reverse ++ Eword z) []
          (Hom₂.mk R p hp) := fun z p hp hact => by
    constructor
    · have e := hact a [] (Fword x).reverse hb
      rw [Hom₂.whisker_mk] at e ⊢
      exact e.congr_mk (by simp) rfl _ rfl
    · have e := hact b [] [] rfl
      have e' := ActsOn.congr_mk e (x' := (Fword z).reverse ++ Eword z) (y' := []) (by simp) rfl hp
        (by simp [whisk_nil])
      intro f hf
      rw [capsOp_eq_capsP b z f (by rw [P, List.reverse_nil, List.nil_append]; exact hf)]
      exact e' f hf
  obtain ⟨hκxa, -⟩ := hcap x kx hkx hκx
  obtain ⟨hκya, hκyb⟩ := hcap y ky hky hκy
  -- bend the target to the source and apply the normal forms over the leftmost region
  obtain ⟨n, t, β, -, hξ⟩ := exists_eq_sum_comp_of_star C hQ0 hQs HasCoreRel.sub hstar y x hκyb
    (Hom₂.comp (Hom₂.whisker [] (Eword x) hEx (x' := (Fword y).reverse ++ Eword x)
      (y' := (Fword x).reverse ++ Eword x) (by simp) (by simp) ξ) (Hom₂.mk R kx hkx))
  -- unbend
  let U := fun f : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R b
      ((Fword y).reverse ++ Eword x) [] =>
    Hom₂.comp (Hom₂.whisker (Fword y).reverse [] (wordAct_nil a)
        (List.append_nil _ |>.trans (List.append_nil _))
      (List.append_nil _) (Hom₂.mk R g hg))
      (Hom₂.whisker (a := a) [] (Fword x).reverse hb
        (x' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp)
        (y' := (Fword x).reverse) rfl f)
  have hsnake : Hom₂.comp
      (Hom₂.whisker (Fword x).reverse [] (wordAct_nil a)
        (List.append_nil _ |>.trans (List.append_nil _))
        (List.append_nil _) (Hom₂.mk R g hg))
      (Hom₂.whisker [] (Fword x).reverse hb (by simp) rfl (Hom₂.mk R kx hkx)) =
      Hom₂.one R a (Fword x).reverse := by
    rw [← ((hcup x).mul hκxa).opEntry_eq]
    apply ActsOn.opEntry_eq
    intro f hf
    have e := cupsP_capsP (α := α) (R := R) (h := h) (c := c) a [] [] x f
    rw [List.append_nil, List.append_nil, P, List.reverse_nil, List.nil_append, hf] at e
    rw [Module.End.mul_apply, e]
    exact ⟨hf, fun w => (Hom₂.one_comp _).symm⟩
  have h1 : U (Hom₂.comp (Hom₂.whisker [] (Eword x) hEx (x' := (Fword y).reverse ++ Eword x)
      (y' := (Fword x).reverse ++ Eword x) (by simp) (by simp) ξ) (Hom₂.mk R kx hkx)) = ξ := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk ξ
    have ex : Hom₂.comp (Hom₂.whisker (Fword y).reverse [] (wordAct_nil a)
          (List.append_nil _ |>.trans (List.append_nil _)) (List.append_nil _) (Hom₂.mk R g hg))
        (Hom₂.whisker [] (Fword x).reverse hb
          (x' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp)
          (y' := (Fword x).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp)
          (Hom₂.whisker [] (Eword x) hEx (x' := (Fword y).reverse ++ Eword x)
            (y' := (Fword x).reverse ++ Eword x) (by simp) (by simp) (Hom₂.mk R m hm))) =
        Hom₂.comp (Hom₂.mk R m hm) (Hom₂.whisker (Fword x).reverse [] (wordAct_nil a)
          (List.append_nil _ |>.trans (List.append_nil _)) (List.append_nil _)
          (Hom₂.mk R g hg)) := by
      rw [Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.comp_mk,
        Hom₂.comp_mk]
      refine (Hom₂.mk_eq_mk_iff.2 ?_).symm
      have e := exchange_mem_ideal (R := R) hg
        (show m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (wordAct (act α) [] a) (Fword y).reverse (Fword x).reverse from hm)
      simpa [whisk_nil, whisk_whisk] using e
    simp only [U]
    rw [Hom₂.whisker_comp [] (Fword x).reverse hb (by simp)
      (y' := (Fword x).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp) rfl,
      ← Hom₂.comp_assoc, ex, Hom₂.comp_assoc, hsnake, Hom₂.comp_one]
  have h2 : ∀ j, U (Hom₂.comp (Hom₂.comp (posLift hQ0 hQs HasCoreRel.sub b (Fword y) x y (t j))
        (Hom₂.mk R ky hky)) (β j)) =
      Hom₂.comp (downHom hQ0 hQs a x y (t j))
        (Hom₂.whisker [] (Fword x).reverse hb (by simp) (by simp) (β j)) := fun j => by
    simp only [U]
    obtain ⟨p, hp, hpe⟩ := Hom₂.exists_mk (t j)
    rw [Hom₂.whisker_comp [] (Fword x).reverse hb (by simp)
      (y' := (Fword x).reverse) rfl rfl, ← Hom₂.comp_assoc,
      Hom₂.whisker_comp [] (Fword x).reverse hb (by simp)
      (y' := (Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) (by simp) rfl]
    congr 1
    symm
    have hup : ActsOn
        (upOp hQ0 hQs a (Fword y) (Fword x).reverse x y (t j) : Module.End k (UFam k α R a))
        ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse))
        ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse))
        (Hom₂.whisker [] (Fword x).reverse hb (by simp) (by simp)
          (posLift hQ0 hQs HasCoreRel.sub b (Fword y) x y (t j))) := by
      have e := actsOn_upOp (α := α) (R := R) hQ0 hQs a (Fword y) (Fword x).reverse (t j)
      rw [hpe] at e ⊢
      refine ActsOn.congr_mk e rfl rfl _ ?_
      rw [hb]
      exact (whisk_whisk _ _ _ _ _).trans (by rw [List.nil_append, List.nil_append])
    have h3 := (hcup y).mul (hup.mul hκya)
    rw [downHom, LinearMap.comp_apply]
    apply ActsOn.opEntry_eq
    have e : (downOp hQ0 hQs a [] [] x y (t j) : Module.End k (UFam k α R a)) =
        cupsP a (Fword y) [] x *
          (upOp hQ0 hQs a (Fword y) (Fword x).reverse x y (t j) *
            capsP a [] (Fword x).reverse y) := by
      ext f : 1
      rw [downOp_apply, List.append_nil, List.append_nil]
      rfl
    rw [e]
    exact h3
  have hU : ∀ (f : Fin n → Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      R b ((Fword y).reverse ++ Eword x) []) (s : Finset (Fin n)), U (∑ j ∈ s, f j) =
        ∑ j ∈ s, U (f j) := fun f s => by
    simp only [U]
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty,
        ← zero_smul k (0 : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          R b ((Fword y).reverse ++ Eword x) []), Hom₂.whisker_smul, zero_smul, Hom₂.comp_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Hom₂.whisker_add, Hom₂.comp_add, ih]
  have h4 : ξ = ∑ j, Hom₂.comp (downHom hQ0 hQs a x y (t j))
      (Hom₂.whisker [] (Fword x).reverse hb (by simp) (by simp) (β j)) := by
    rw [← h1, hξ, hU]
    exact Finset.sum_congr rfl fun j _ => h2 j
  choose s hs using fun j =>
    isDownModPos_whisker (c := c) C hQ0 hQs hα x hb hstar hslide (β j)
  refine ⟨∑ j, Hom₂.comp (s j) (t j), ?_⟩
  rw [h4, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [downHom_comp (h := h) (c := c) hQ0 hQs C hα]
  have e := Hom₂.comp_mem_rightIdeal' (downHom (α := α) (R := R) hQ0 hQs a x y (t j)) (hs j)
  rwa [sub_eq_add_neg, Hom₂.comp_add,
    ← neg_one_smul k (downHom (α := α) (R := R) hQ0 hQs a x x (s j)), Hom₂.comp_smul,
    neg_one_smul, ← sub_eq_add_neg] at e

end Spanning

end KacMoody
