import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KacMoody.Spanning.Defs
import Canon.Lemmas.Links3.Proofs.KacMoody.SpanningWords
import Canon.Published3.KacMoody.UpwardDiagrams

/-!
# The diagrams of upward strands in the normal forms of 2-morphisms

The proof that the diagrams of Khovanov and Lauda span the 2-morphisms of their 2-category uses the
operators of the diagrams of dots and crossings on the strands `E_i`, on families of 2-morphisms.
They are the operators that compose with the official diagrams of upward strands.

## Main results

* `Published3.Links.UpwardOperators.posOp_iff`: the operators of the diagrams of dots and crossings.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace Published3.Links.UpwardOperators

open KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

variable (k α) in
/-- The vertical composites of dots and crossings that lead from the word `x` to the word `y`. -/
def composites (a : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  {d | d ∈ Submonoid.closure ({d | ∃ u i v, d = gen k α a u (Gen.dot i) v} ∪
      {d | ∃ u i j v, d = gen k α a u (Gen.cross i j) v}) ∧
    d ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y}

/-- The product of a composite and a combination of composites is a combination of composites. -/
theorem mul_mem_span {a : X} {x y z : List (Letter I)}
    {d m : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hd : d ∈ composites k α a x y)
    (hm : m ∈ Submodule.span k (composites k α a y z)) :
    d * m ∈ Submodule.span k (composites k α a x z) := by
  induction hm using Submodule.span_induction with
  | mem m hm => exact Submodule.subset_span ⟨mul_mem hd.1 hm.1, mul_mem_cells hd.2 hm.2⟩
  | zero => simp
  | add m n _ _ ihm ihn => simpa only [mul_add] using add_mem ihm ihn
  | smul r m _ ihm => simpa only [mul_smul_comm] using Submodule.smul_mem _ r ihm

/-- A dot is a composite. -/
theorem dot_mem_composites (a : X) (x₁ : List I) (i : I) (x₂ : List I) :
    gen k α a (Spanning.Eword x₁) (Gen.dot i) (Spanning.Eword x₂) ∈
      composites k α a (Spanning.Eword (x₁ ++ i :: x₂)) (Spanning.Eword (x₁ ++ i :: x₂)) :=
  ⟨Submonoid.subset_closure (Or.inl ⟨_, _, _, rfl⟩), by
    simpa using gen_dot_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a (Spanning.Eword x₁) i (Spanning.Eword x₂)⟩

/-- A crossing is a composite. -/
theorem cross_mem_composites (a : X) (x₁ : List I) (i j : I) (x₂ : List I) :
    gen k α a (Spanning.Eword x₁) (Gen.cross i j) (Spanning.Eword x₂) ∈
      composites k α a (Spanning.Eword (x₁ ++ i :: j :: x₂))
        (Spanning.Eword (x₁ ++ j :: i :: x₂)) :=
  ⟨Submonoid.subset_closure (Or.inr ⟨_, _, _, _, rfl⟩), by
    simpa using gen_cross_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a (Spanning.Eword x₁) i j (Spanning.Eword x₂)⟩

/-- The operator of a dot followed by the operator of a diagram. -/
theorem Zdot_mul (a : X) (ul : List (Letter I)) (x₁ : List I) (i : I) (x₂ : List I)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    Zdot a ((Spanning.Eword x₁).reverse ++ ul) i (Spanning.Eword x₂) *
        (P a ul (Spanning.Eword (x₁ ++ i :: x₂)) * rep k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R a (whisk k ul.reverse [] m)) =
      P a ul (Spanning.Eword (x₁ ++ i :: x₂)) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R a (whisk k ul.reverse []
          (gen k α a (Spanning.Eword x₁) (Gen.dot i) (Spanning.Eword x₂) * m)) := by
  refine LinearMap.ext fun f => ?_
  rw [map_mul, map_mul, rep_whisk_gen k α a a _ _ _ _ _ rfl, Zgen_dot, List.append_nil,
    List.reverse_reverse, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Zdot_P _ _ _ _ _ _ (by simp), P_Zdot _ _ _ _ _ _ (by simp)]

/-- The operator of a crossing followed by the operator of a diagram. -/
theorem Zcross_mul (a : X) (ul : List (Letter I)) (x₁ : List I) (i j : I) (x₂ : List I)
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    Zcross a ((Spanning.Eword x₁).reverse ++ ul) i j (Spanning.Eword x₂) *
        (P a ul (Spanning.Eword (x₁ ++ j :: i :: x₂)) * rep k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) R a (whisk k ul.reverse [] m)) =
      P a ul (Spanning.Eword (x₁ ++ i :: j :: x₂)) * rep k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) R a (whisk k ul.reverse []
          (gen k α a (Spanning.Eword x₁) (Gen.cross i j) (Spanning.Eword x₂) * m)) := by
  refine LinearMap.ext fun f => ?_
  rw [map_mul, map_mul, rep_whisk_gen k α a a _ _ _ _ _ rfl, Zgen_cross, List.append_nil,
    List.reverse_reverse, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Zcross_P _ _ _ _ _ _ _ (by simp), P_Zcross _ _ _ _ _ _ _ (by simp)]

/-- The operators of dots and crossings come from the combinations of their composites. -/
theorem exists_mem_span {a : X} {ul : List (Letter I)} {x y : List I}
    {T : Module.End k (UFam k α R a)} (hT : Spanning.PosOp a ul x y T) :
    ∃ m ∈ Submodule.span k (composites k α a (Spanning.Eword x) (Spanning.Eword y)),
      T = P a ul (Spanning.Eword x) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R a (whisk k ul.reverse [] m) := by
  induction hT with
  | id x => exact ⟨1, Submodule.subset_span ⟨one_mem _, one_mem_cells _ _⟩, by simp⟩
  | dot x₁ i x₂ y T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨_, mul_mem_span (dot_mem_composites a x₁ i x₂) hm, Zdot_mul a ul x₁ i x₂ m⟩
  | cross x₁ i j x₂ y T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨_, mul_mem_span (cross_mem_composites a x₁ i j x₂) hm, Zcross_mul a ul x₁ i j x₂ m⟩
  | add x y T T' _ _ ih ih' =>
    obtain ⟨m, hm, rfl⟩ := ih
    obtain ⟨m', hm', rfl⟩ := ih'
    exact ⟨m + m', add_mem hm hm', by rw [map_add, map_add, mul_add]⟩
  | smul x y r T _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    exact ⟨r • m, Submodule.smul_mem _ r hm, by rw [map_smul, map_smul, mul_smul_comm]⟩
  | zero x y => exact ⟨0, zero_mem _, by simp⟩

/-- The word `E_x` determines `x`. -/
theorem Eword_split {x : List I} {u v : List (Letter I)} {i : I}
    (h : Spanning.Eword x = u ++ (1, i) :: v) :
    ∃ x₁ x₂, x = x₁ ++ i :: x₂ ∧ u = Spanning.Eword x₁ ∧ v = Spanning.Eword x₂ := by
  obtain ⟨x₁, x', rfl, rfl, h'⟩ := List.map_eq_append_iff.1 h
  obtain ⟨j, x₂, rfl, hj, rfl⟩ := List.map_eq_cons_iff.1 h'
  cases hj
  exact ⟨x₁, x₂, rfl, rfl, rfl⟩

/-- The operator of a composite of dots and crossings, given by the list of its layers. -/
theorem posOp_of_isDiag {a : X} (ul : List (Letter I)) {x y : List I}
    (l : List (Layer (Letter I) (Gen I X (LeftGen I X))))
    (hl : ∀ d ∈ l, (∃ u i v, d = (u, Gen.dot i (wordAct (act α) v a), v)) ∨
      ∃ u i j v, d = (u, Gen.cross i j (wordAct (act α) v a), v))
    (hd : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
      (Spanning.Eword x) (Spanning.Eword y) l) :
    Spanning.PosOp a ul x y (P a ul (Spanning.Eword x) * rep k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R a (whisk k ul.reverse []
        (l.map (FreeAlgebra.ι k)).prod)) := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = y := List.map_injective_iff.2 (fun i j h => congrArg Prod.snd h) hd
    simpa using Spanning.PosOp.id x
  | cons d l ih =>
    obtain ⟨-, -, hx, hy⟩ := isDiag_cons_iff.1 hd
    have hl' := fun e he => hl e (List.mem_cons_of_mem _ he)
    rw [List.map_cons, List.prod_cons]
    rcases hl d List.mem_cons_self with ⟨u, i, v, rfl⟩ | ⟨u, i, j, v, rfl⟩
    · obtain ⟨x₁, x₂, rfl, rfl, rfl⟩ := Eword_split (hx.trans (by simp [Gen.dom, Gen.dot]; rfl))
      have h := Spanning.PosOp.dot x₁ i x₂ y _ (ih hl' (by simpa [Gen.cod, Gen.dot] using hy))
      rw [Zdot_mul] at h
      exact h
    · obtain ⟨x₁, x', rfl, rfl, hx'⟩ := Eword_split (x := x) (u := u) (i := i)
        (v := (1, j) :: v) (hx.trans (by simp [Gen.dom, Gen.cross]))
      obtain ⟨_, x₂, rfl, hj, rfl⟩ := List.map_eq_cons_iff.1 hx'.symm
      cases hj
      have h := Spanning.PosOp.cross x₁ i j x₂ y _
        (ih hl' (by simpa [Gen.cod, Gen.cross, Spanning.Eword] using hy))
      rw [Zcross_mul] at h
      exact h

/-- The combinations of composites of dots and crossings give operators of dots and crossings. -/
theorem posOp_of_mem_span {a : X} (ul : List (Letter I)) {x y : List I}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ Submodule.span k (composites k α a (Spanning.Eword x) (Spanning.Eword y))) :
    Spanning.PosOp a ul x y (P a ul (Spanning.Eword x) * rep k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R a (whisk k ul.reverse [] m)) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hm.1
    obtain ⟨l', rfl, hl'⟩ : ∃ l' : List (Layer (Letter I) (Gen I X (LeftGen I X))),
        l = l'.map (FreeAlgebra.ι k) ∧ ∀ d ∈ l',
          (∃ u i v, d = (u, Gen.dot i (wordAct (act α) v a), v)) ∨
            ∃ u i j v, d = (u, Gen.cross i j (wordAct (act α) v a), v) := by
      clear hm
      induction l with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons d l ih =>
        obtain ⟨l', rfl, hl'⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        rcases hl d List.mem_cons_self with ⟨u, i, v, rfl⟩ | ⟨u, i, j, v, rfl⟩
        · exact ⟨(u, Gen.dot i _, v) :: l', rfl,
            List.forall_mem_cons.2 ⟨Or.inl ⟨u, i, v, rfl⟩, hl'⟩⟩
        · exact ⟨(u, Gen.cross i j _, v) :: l', rfl,
            List.forall_mem_cons.2 ⟨Or.inr ⟨u, i, j, v, rfl⟩, hl'⟩⟩
    rcases subsingleton_or_nontrivial k with h | h
    · have := Module.subsingleton k (Module.End k (UFam k α R a))
      rw [Subsingleton.elim (P a ul _ * _) 0]
      exact Spanning.PosOp.zero x y
    · refine posOp_of_isDiag ul l' hl' (by_contra fun hd => ?_)
      have h0 := monomialCoeff_eq_zero_of_mem_cells hd hm.2
      classical
      rw [monomialCoeff_prod, if_pos rfl] at h0
      exact one_ne_zero h0
  | zero => simpa using Spanning.PosOp.zero x y
  | add m n _ _ ihm ihn => simpa only [map_add, mul_add] using Spanning.PosOp.add _ _ _ _ ihm ihn
  | smul r m _ ihm => simpa only [map_smul, mul_smul_comm] using Spanning.PosOp.smul _ _ r _ ihm

/-- The operators that compose with a span of diagrams behind a word. -/
theorem eq_P_mul_iff {a : X} (ul : List (Letter I)) {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y)
    (T : Module.End k (UFam k α R a)) :
    T = P a ul x * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ul.reverse [] m) ↔
      ∀ f, (∀ z, T f (ul.reverse ++ x) z =
          Hom₂.comp (Hom₂.mk R _ (whisk_left_mem_cells ul.reverse hm)) (f (ul.reverse ++ y) z)) ∧
        ∀ w, w ≠ ul.reverse ++ x → T f w = 0 := by
  constructor
  · rintro rfl f
    refine ⟨fun z => ?_, fun w hw => funext fun z => ?_⟩
    · rw [← rep_apply_of_mem_cells]
      exact wordProj_apply_self _ _ _ _
    · exact (wordProj_apply _ _ _ _ _).trans (if_neg hw)
  · refine fun h => LinearMap.ext fun f => funext fun w => funext fun z => ?_
    by_cases hw : w = ul.reverse ++ x
    · subst hw
      rw [(h f).1, ← rep_apply_of_mem_cells]
      exact (wordProj_apply_self _ _ _ _).symm
    · rw [(h f).2 w hw]
      exact ((wordProj_apply _ _ _ _ _).trans (if_neg hw)).symm

variable (k α)
variable (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The official diagrams of upward strands are the classes of the combinations of composites of
dots and crossings. -/
theorem mem_upwardHoms_iff (x y : List I) (a mu : X)
    (hx : a + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu)
    (hy : a + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu)
    (η : U.word k α h Q c (x.map fun i => (1, i, 1)) a mu hx ⟶
      U.word k α h Q c (y.map fun i => (1, i, 1)) a mu hy) :
    η ∈ upwardHoms k α h Q c x y a mu hx hy ↔
      ∃ m ∈ Submodule.span k (composites k α a (plainWord (x.map fun i => (1, i, 1)))
        (plainWord (y.map fun i => (1, i, 1)))), ∃ hm, η = cell _ _ m hm := by
  constructor
  · intro hη
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨d, hd, hm, rfl⟩ := hη
      exact ⟨d, Submodule.subset_span ⟨hd, hm⟩, hm, rfl⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, rfl⟩
    | add η θ _ _ ih ih' =>
      obtain ⟨m, hm, hm', rfl⟩ := ih
      obtain ⟨n, hn, hn', rfl⟩ := ih'
      exact ⟨m + n, add_mem hm hn, add_mem hm' hn', rfl⟩
    | smul r η _ ih =>
      obtain ⟨m, hm, hm', rfl⟩ := ih
      exact ⟨r • m, Submodule.smul_mem _ r hm, Submodule.smul_mem _ r hm', rfl⟩
  · rintro ⟨m, hm, hm', rfl⟩
    have hle : Submodule.span k (composites k α a (plainWord (x.map fun i => (1, i, 1)))
        (plainWord (y.map fun i => (1, i, 1)))) ≤ _ := Submodule.span_le.2 fun d hd => hd.2
    induction hm using Submodule.span_induction with
    | mem d hd => exact Submodule.subset_span ⟨d, hd.1, hm', rfl⟩
    | zero => exact zero_mem _
    | add m n hm hn ihm ihn => exact add_mem (ihm (hle hm)) (ihn (hle hn))
    | smul r m hm ihm => exact Submodule.smul_mem _ r (ihm (hle hm))

/-- The operators of the diagrams of dots and crossings from `E_x` to `E_y` behind the word
`ul.reverse` are those that compose, at this place, with an official diagram of upward strands. -/
theorem posOp_iff (ul : List (Letter I)) (x y : List I) (a mu : X)
    (hx : a + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu)
    (hy : a + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu)
    (T : Module.End k
      (UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)) :
    Spanning.PosOp a ul x y T ↔ ∃ η ∈ upwardHoms k α h Q c x y a mu hx hy,
      ∀ f, (∀ z, T f (ul.reverse ++ (U.word k α h Q c (x.map fun i => (1, i, 1)) a mu hx).1) z =
          Hom₂.comp (η ▷ (homMk ul.reverse rfl :
              U.obj k α h Q c mu ⟶ U.obj k α h Q c (wordAct (act α) ul.reverse mu)))
            (f (ul.reverse ++ (U.word k α h Q c (y.map fun i => (1, i, 1)) a mu hy).1) z)) ∧
        ∀ w, w ≠ ul.reverse ++ (U.word k α h Q c (x.map fun i => (1, i, 1)) a mu hx).1 →
          T f w = 0 := by
  have key := fun m hm => eq_P_mul_iff (k := k) (α := α)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (a := a) ul
    (x := plainWord (x.map fun i => (1, i, 1))) (y := plainWord (y.map fun i => (1, i, 1)))
    (m := m) hm T
  have hle : Submodule.span k (composites k α a (plainWord (x.map fun i => (1, i, 1)))
      (plainWord (y.map fun i => (1, i, 1)))) ≤ _ := Submodule.span_le.2 fun d hd => hd.2
  have ex : Spanning.Eword x = plainWord (x.map fun i => (1, i, 1)) :=
    (SpanningWords.plainWord_map 1 x).symm
  have ey : Spanning.Eword y = plainWord (y.map fun i => (1, i, 1)) :=
    (SpanningWords.plainWord_map 1 y).symm
  constructor
  · intro hT
    obtain ⟨m, hm, h⟩ := exists_mem_span hT
    rw [ex, ey] at hm
    rw [ex] at h
    exact ⟨cell _ _ m (hle hm), (mem_upwardHoms_iff k α _ Q c x y a mu hx hy _).2
      ⟨m, hm, hle hm, rfl⟩, (key m (hle hm)).1 h⟩
  · rintro ⟨η, hη, h⟩
    obtain ⟨m, hm, hm', rfl⟩ := (mem_upwardHoms_iff k α _ Q c x y a mu hx hy η).1 hη
    rw [(key m hm').2 h, ← ex]
    rw [← ex, ← ey] at hm
    exact posOp_of_mem_span ul hm

end Published3.Links.UpwardOperators
