/-
Properties of the operators of dots and crossings on a word of letters `E`.
-/
import Canon.Lemmas.KacMoody.Spanning.Order

/-!
# Positive operators

The operators `KacMoody.Spanning.PosOp a ul x y T` of combinations of dots and crossings from
`E_x` to `E_y` behind a word `ul.reverse` are concentrated at the word where they start,
compose, and can be moved past operators standing on their left or at the far right of the
word.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A letter `E_i` of a word `F_b E_x` is a letter of `E_x`. -/
theorem exists_of_E_mem {ur : List (Letter I)} {i : I} {v : List (Letter I)} {br x : List I}
    (h : ur.reverse ++ (1, i) :: v = (Fword br).reverse ++ Eword x) :
    ∃ x₁ x₂, x = x₁ ++ i :: x₂ ∧ ur = (Eword x₁).reverse ++ Fword br ∧ v = Eword x₂ := by
  have key : ∀ c' : List (Letter I), ur.reverse = (Fword br).reverse ++ c' →
      Eword x = c' ++ (1, i) :: v →
      ∃ x₁ x₂, x = x₁ ++ i :: x₂ ∧ ur = (Eword x₁).reverse ++ Fword br ∧ v = Eword x₂ := by
    intro c' h1 h2
    obtain ⟨x₁, x₂', rfl, rfl, h3⟩ := List.map_eq_append_iff.1 h2
    obtain ⟨i', x₂, rfl, h4, rfl⟩ := List.map_eq_cons_iff.1 h3
    obtain rfl : i' = i := (Prod.mk.inj h4).2
    refine ⟨x₁, x₂, rfl, ?_, rfl⟩
    have := congrArg List.reverse h1
    simpa [Eword] using this
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · match a', h1, h2 with
    | [], h1, h2 => exact key [] (by simpa using h1.symm) (by simpa using h2.symm)
    | l :: a', h1, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      refine absurd ?_ (not_mem_Fword i br)
      rw [← List.mem_reverse, h1, ← h2.1]
      simp
  · exact key c' h1 h2

/-- A letter `F_j` of a word `F_b E_x` is a letter of `F_b`. -/
theorem exists_of_F_mem {ur : List (Letter I)} {j : I} {v : List (Letter I)} {br x : List I}
    (h : ur.reverse ++ (-1, j) :: v = (Fword br).reverse ++ Eword x) :
    ∃ br₁ br₂, br = br₁ ++ j :: br₂ ∧ ur = Fword br₂ ∧ v = (Fword br₁).reverse ++ Eword x := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · -- `(Fword br).reverse = ur.reverse ++ a'` and `(-1, j) :: v = a' ++ Eword x`
    match a', h1, h2 with
    | [], h1, h2 =>
      exact absurd (by rw [← List.nil_append (Eword x), ← h2]; simp) (not_mem_Eword j x)
    | l :: a', h1, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have h3 : Fword br = a'.reverse ++ (-1, j) :: ur := by
        have := congrArg List.reverse h1
        simpa using this
      obtain ⟨br₁, br₂', rfl, h4, h5⟩ := List.map_eq_append_iff.1 h3
      obtain ⟨j', br₂, rfl, h6, rfl⟩ := List.map_eq_cons_iff.1 h5
      obtain rfl : j' = j := (Prod.mk.inj h6).2
      refine ⟨br₁, br₂, rfl, rfl, ?_⟩
      have h7 : (Fword br₁).reverse = a' := by
        rw [Fword, h4, List.reverse_reverse]
      rw [h7]
  · -- `ur.reverse = (Fword br).reverse ++ c'` and `Eword x = c' ++ (-1, j) :: v`
    exact absurd (h2 ▸ by simp) (not_mem_Eword j x)

section PosOp

variable {a : X} {ul : List (Letter I)}

/-- A positive operator is concentrated in the entries at the word where it starts. -/
theorem PosOp.proj {x y : List I} {T : Module.End k (UFam k α R a)} (hT : PosOp a ul x y T)
    (f : UFam k α R a) : P a ul (Eword x) (T f) = T f := by
  induction hT generalizing f with
  | id x => exact P_P a ul (Eword x) f
  | dot x₁ i x₂ y T _ _ =>
    rw [Module.End.mul_apply]
    exact P_Zdot a _ _ _ _ _ (by simp [Eword]) _
  | cross x₁ i j x₂ y T _ _ =>
    rw [Module.End.mul_apply]
    exact P_Zcross a _ _ _ _ _ _ (by simp [Eword]) _
  | add x y T T' _ _ ih ih' => rw [LinearMap.add_apply, map_add, ih, ih']
  | smul x y r T _ ih => rw [LinearMap.smul_apply, map_smul, ih]
  | zero x y => simp

/-- Positive operators compose. -/
theorem PosOp.comp {x y z : List I} {T T' : Module.End k (UFam k α R a)}
    (hT : PosOp a ul x y T) (hT' : PosOp a ul y z T') : PosOp a ul x z (T * T') := by
  induction hT with
  | id x =>
    have e : P a ul (Eword x) * T' = T' := LinearMap.ext fun f => hT'.proj f
    rw [e]
    exact hT'
  | dot x₁ i x₂ y T _ ih =>
    rw [mul_assoc]
    exact PosOp.dot x₁ i x₂ z _ (ih hT')
  | cross x₁ i j x₂ y T _ ih =>
    rw [mul_assoc]
    exact PosOp.cross x₁ i j x₂ z _ (ih hT')
  | add x y T₁ T₂ _ _ ih ih' =>
    rw [add_mul]
    exact PosOp.add x z _ _ (ih hT') (ih' hT')
  | smul x y r T _ ih =>
    rw [smul_mul_assoc]
    exact PosOp.smul x z r _ (ih hT')
  | zero x y =>
    rw [zero_mul]
    exact PosOp.zero x z

/-- A dot on a strand of the word where a positive operator ends can be added to it. -/
theorem PosOp.mul_dot {x : List I} {T : Module.End k (UFam k α R a)} (y₁ : List I) (i : I)
    (y₂ : List I) (hT : PosOp a ul x (y₁ ++ i :: y₂) T) :
    PosOp a ul x (y₁ ++ i :: y₂) (T * Zdot a ((Eword y₁).reverse ++ ul) i (Eword y₂)) := by
  refine hT.comp ?_
  have h := PosOp.dot (a := a) (ul := ul) (α := α) (R := R) y₁ i y₂ (y₁ ++ i :: y₂) _
    (PosOp.id (y₁ ++ i :: y₂))
  have e : Zdot a ((Eword y₁).reverse ++ ul) i (Eword y₂) * P a ul (Eword (y₁ ++ i :: y₂)) =
      (Zdot a ((Eword y₁).reverse ++ ul) i (Eword y₂) : Module.End k (UFam k α R a)) :=
    LinearMap.ext fun f => Zdot_P a _ _ _ _ _ (by simp [Eword]) f
  rwa [e] at h

/-- A crossing of two strands of the word where a positive operator ends can be added to
it. -/
theorem PosOp.mul_cross {x : List I} {T : Module.End k (UFam k α R a)} (y₁ : List I) (i j : I)
    (y₂ : List I) (hT : PosOp a ul x (y₁ ++ i :: j :: y₂) T) :
    PosOp a ul x (y₁ ++ j :: i :: y₂)
      (T * Zcross a ((Eword y₁).reverse ++ ul) i j (Eword y₂)) := by
  refine hT.comp ?_
  have h := PosOp.cross (a := a) (ul := ul) (α := α) (R := R) y₁ i j y₂ (y₁ ++ j :: i :: y₂) _
    (PosOp.id (y₁ ++ j :: i :: y₂))
  have e : Zcross a ((Eword y₁).reverse ++ ul) i j (Eword y₂) *
        P a ul (Eword (y₁ ++ j :: i :: y₂)) =
      (Zcross a ((Eword y₁).reverse ++ ul) i j (Eword y₂) : Module.End k (UFam k α R a)) :=
    LinearMap.ext fun f => Zcross_P a _ _ _ _ _ _ (by simp [Eword]) f
  rwa [e] at h

/-- Letters `E` at the end of the word on the left of a positive operator can be counted as
strands on which it is the identity. -/
theorem PosOp.whisk_left {x₀ x y : List I} {T : Module.End k (UFam k α R a)}
    (hT : PosOp a ((Eword x₀).reverse ++ ul) x y T) : PosOp a ul (x₀ ++ x) (x₀ ++ y) T := by
  induction hT with
  | id x =>
    have e : (P a ((Eword x₀).reverse ++ ul) (Eword x) : Module.End k (UFam k α R a)) =
        P a ul (Eword (x₀ ++ x)) := by
      rw [P, P]
      simp [Eword]
    rw [e]
    exact PosOp.id (x₀ ++ x)
  | dot x₁ i x₂ y T _ ih =>
    have h := PosOp.dot (ul := ul) (x₀ ++ x₁) i x₂ (x₀ ++ y) T
      (by simpa only [List.append_assoc] using ih)
    simpa only [Eword_append, List.reverse_append, List.append_assoc] using h
  | cross x₁ i j x₂ y T _ ih =>
    have h := PosOp.cross (ul := ul) (x₀ ++ x₁) i j x₂ (x₀ ++ y) T
      (by simpa only [List.append_assoc] using ih)
    simpa only [Eword_append, List.reverse_append, List.append_assoc] using h
  | add x y T T' _ _ ih ih' => exact PosOp.add _ _ _ _ ih ih'
  | smul x y r T _ ih => exact PosOp.smul _ _ r _ ih
  | zero x y => exact PosOp.zero _ _

/-- An operator of spans of diagrams on the left of a positive operator can be moved past it;
the positive operator is then read behind the word where the other operator starts. -/
theorem PosOp.exch_left {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hZ : IsSpanOp a Z d c) (ur₀ q : List (Letter I)) {x y : List I}
    {T : Module.End k (UFam k α R a)} (hT : PosOp a (q.reverse ++ c.reverse ++ ur₀) x y T) :
    ∃ T' : Module.End k (UFam k α R a), PosOp a (q.reverse ++ d.reverse ++ ur₀) x y T' ∧
      ∀ f : UFam k α R a, Z ur₀ (q ++ Eword x) (T f) = T' (Z ur₀ (q ++ Eword y) f) := by
  induction hT with
  | id x =>
    refine ⟨_, PosOp.id x, fun f => ?_⟩
    have e1 := hZ.sees ur₀ (q ++ Eword x) f
    have e2 := hZ.proj ur₀ (q ++ Eword x) f
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc] at e1 e2 ⊢
    rw [e1, e2]
  | dot x₁ i x₂ y T _ ih =>
    obtain ⟨T', hT', e⟩ := ih
    refine ⟨_, PosOp.dot x₁ i x₂ y T' hT', fun f => ?_⟩
    have hd := isCellOp_dot (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) a i
    have e1 := hZ.exch hd.isSpanOp ur₀ (q ++ Eword x₁) (Eword x₂) (T f)
    simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append,
      Eword_append, Eword_cons] at e1 e ⊢
    rw [Module.End.mul_apply, Module.End.mul_apply, e1, e]
  | cross x₁ i j x₂ y T _ ih =>
    obtain ⟨T', hT', e⟩ := ih
    refine ⟨_, PosOp.cross x₁ i j x₂ y T' hT', fun f => ?_⟩
    have hd := isCellOp_cross (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a i j
    have e1 := hZ.exch hd.isSpanOp ur₀ (q ++ Eword x₁) (Eword x₂) (T f)
    simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append,
      Eword_append, Eword_cons] at e1 e ⊢
    rw [Module.End.mul_apply, Module.End.mul_apply, e1, e]
  | add x y T₁ T₂ _ _ ih ih' =>
    obtain ⟨T₁', hT₁', e₁⟩ := ih
    obtain ⟨T₂', hT₂', e₂⟩ := ih'
    exact ⟨_, PosOp.add x y _ _ hT₁' hT₂', fun f => by
      rw [LinearMap.add_apply, map_add, e₁, e₂, LinearMap.add_apply]⟩
  | smul x y r T _ ih =>
    obtain ⟨T', hT', e⟩ := ih
    exact ⟨_, PosOp.smul x y r _ hT', fun f => by
      rw [LinearMap.smul_apply, map_smul, e, LinearMap.smul_apply]⟩
  | zero x y => exact ⟨0, PosOp.zero x y, fun f => by simp⟩

/-- An operator of spans of diagrams from the empty word to itself, standing at the far right
of the word, commutes with a positive operator. -/
theorem PosOp.exch_far {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    (hZ : IsSpanOp a Z [] []) {x y : List I} {T : Module.End k (UFam k α R a)}
    (hT : PosOp a ul x y T) (f : UFam k α R a) :
    T (Z ((Eword y).reverse ++ ul) [] f) = Z ((Eword x).reverse ++ ul) [] (T f) := by
  induction hT generalizing f with
  | id x =>
    have e1 := hZ.sees ((Eword x).reverse ++ ul) [] f
    have e2 := hZ.proj ((Eword x).reverse ++ ul) [] f
    simp only [P, List.reverse_append, List.reverse_reverse, List.append_nil] at e1 e2 ⊢
    rw [e1, e2]
  | dot x₁ i x₂ y T _ ih =>
    have hd := isCellOp_dot (α := α) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      (R := R) a i
    have e1 := hd.isSpanOp.exch hZ ((Eword x₁).reverse ++ ul) (Eword x₂) [] (T f)
    simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, Eword_append, Eword_cons, List.reverse_cons, List.reverse_nil]
      at e1 ih ⊢
    rw [Module.End.mul_apply, Module.End.mul_apply, ih, e1]
  | cross x₁ i j x₂ y T _ ih =>
    have hd := isCellOp_cross (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := R) a i j
    have e1 := hd.isSpanOp.exch hZ ((Eword x₁).reverse ++ ul) (Eword x₂) [] (T f)
    simp only [List.reverse_append, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, Eword_append, Eword_cons, List.reverse_cons, List.reverse_nil]
      at e1 ih ⊢
    rw [Module.End.mul_apply, Module.End.mul_apply, ih, e1]
  | add x y T₁ T₂ _ _ ih ih' =>
    rw [LinearMap.add_apply, LinearMap.add_apply, ih, ih', map_add]
  | smul x y r T _ ih => rw [LinearMap.smul_apply, LinearMap.smul_apply, ih, map_smul]
  | zero x y => simp

end PosOp

end Spanning

end KacMoody
