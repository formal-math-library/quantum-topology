/-
The normal forms of the 2-morphisms to the empty word are closed under the cap of the second
duality.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedBub
import Canon.Lemmas.KacMoody.Spanning.ClosedCross
import Canon.Lemmas.KacMoody.Spanning.BubbleSlideSame

/-!
# Closure of the normal forms under the cap `ε'`

Fix a 2-category presented with the generators of the 2-category of Khovanov and Lauda whose
relations contain `KacMoody.extendedRel`, and a base weight `a`. Assume the closure properties
`KacMoody.Spanning.Closed` of the normal forms at every word. Then a cap `ε'_i` placed anywhere
in a word, followed by a normal form, is a normal form (`KacMoody.Spanning.NF.lcounit`).

The cap is moved through one letter at a time:

* `KacMoody.Spanning.NF.lcounit_step_E`: through a letter `E_j` on its left, by the half
  pitchfork `KacMoody.Zsigma'_Zlcounit` and the decomposition of `E_j F_i`;
* `KacMoody.Spanning.NF.lcounit_step_F`: through a letter `F_j` on its right, by the half
  pitchfork `KacMoody.Zsigma'_Zlcounit'` and the decomposition of `E_i F_j`; the dots that the
  decomposition of `E_i F_i` puts on the leg `E_i` of the cap become dots on the strand `F_i`
  (`KacMoody.Zlunit_Zdots_Zlcounit'`).

At the junction of a word `F_b E_x` the cap joins the nested caps of the normal form
(`KacMoody.Spanning.NF.lcounit_junction`), and a sideways crossing or a cap at two letters
around the cut is passed by `KacMoody.Spanning.NF.lcounit_step_E`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The mate of a power of the dot under the second duality is the power of the dot on the
strand `F_i`: `(F_i η') ; (F_i x^m F_i) ; (ε' F_i) = x'^m`. -/
theorem Zlunit_Zdots_Zlcounit' [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (m : ℕ) (f : UFam k α R a) :
    Zlunit a ((-1, i) :: ur) i v ((Zdot a ((-1, i) :: ur) i ((-1, i) :: v) ^ m)
        (Zlcounit a ur i ((-1, i) :: v) f)) =
      (ZdotF a ur i v ^ m) (P a ur ((-1, i) :: v) f) := by
  induction m with
  | zero => simpa using Zlunit_Zlcounit' a ur i v f
  | succ m ih =>
    have e1 : ∀ g : UFam k α R a,
        Zdot a ((-1, i) :: ur) i ((-1, i) :: v) (ZdotF a ur i ((1, i) :: (-1, i) :: v) g) =
          ZdotF a ur i ((1, i) :: (-1, i) :: v) (Zdot a ((-1, i) :: ur) i ((-1, i) :: v) g) :=
      fun g => (ZdotF_Zgen_exch (isGenFam_dot i) a ur [] ((-1, i) :: v) i g).symm
    have e2 : ∀ g : UFam k α R a,
        Zlunit a ((-1, i) :: ur) i v (ZdotF a ur i ((1, i) :: (-1, i) :: v) g) =
          ZdotF a ur i v (Zlunit a ((-1, i) :: ur) i v g) :=
      fun g => (ZdotF_Zgen_exch (isGenFam_lunit i) a ur [] v i g).symm
    rw [pow_succ, Module.End.mul_apply, ← ZdotF_Zlcounit, pow_apply_comm_left e1, e2, ih,
      pow_succ', Module.End.mul_apply]

namespace Spanning

variable {a : X}

/-- The cap `ε'_i` at the junction of a word `F_b E_x`, followed by a normal form at this word
given by a positive operator, the nested caps and bubbles, is a normal form of the same kind
at the word `F_b F_i E_i E_x`. -/
theorem NF.lcounit_junction {br x : List I} (i : I) {T B : Module.End k (UFam k α R a)}
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a)) :
    NF a ((Fword br).reverse ++ (-1, i) :: (1, i) :: Eword x)
      (Zlcounit a (Fword br) i (Eword x) (T (capsOp a br (B (seed k α R a))))) := by
  obtain ⟨T', hT', e⟩ := PosOp.exch_left (isCellOp_lcounit a i).isSpanOp (Fword br) []
    (x := x) (y := br) (T := T) (by simpa using hT)
  have hT'' : PosOp a (Fword (i :: br)) (i :: x) (i :: br) T' :=
    PosOp.whisk_left (x₀ := [i]) (by simpa using hT')
  have e' := e (capsOp a br (B (seed k α R a)))
  rw [List.nil_append, List.nil_append] at e'
  rw [e', ← Module.End.mul_apply (Zlcounit a (Fword br) i (Eword br)), ← capsOp_cons]
  exact (NF.base (i :: br) (i :: x) T' B hT'' hB).congr (by simp)

/-- The cap `ε'_i` passes through a letter `E_j` on its left: if the cap on the left of `E_j`,
followed by a normal form `f`, is a normal form, so is the cap on the right of `E_j` followed
by `f`. -/
theorem NF.lcounit_step_E [HasLeftRel α h Q c R] (hall : ∀ w : List (Letter I), Closed k α R a w)
    (ur : List (Letter I)) (i j : I) (v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (1, j) :: v) f)
    (hA : NF a (ur.reverse ++ (-1, i) :: (1, i) :: (1, j) :: v)
      (Zlcounit a ur i ((1, j) :: v) f)) :
    NF a (ur.reverse ++ (1, j) :: (-1, i) :: (1, i) :: v) (Zlcounit a ((1, j) :: ur) i v f) := by
  have hmain : NF a (ur.reverse ++ (1, j) :: (-1, i) :: (1, i) :: v)
      (Zsigma a ur j i ((1, i) :: v) (Zsigma' a ur j i ((1, i) :: v)
        (Zlcounit a ((1, j) :: ur) i v f))) := by
    rw [Zsigma'_Zlcounit]
    refine NF.sigma ur j i ((1, i) :: v) _ ?_
    exact ((hall _).cross ((-1, i) :: ur) j i v rfl _ (hA.congr (by simp))).congr (by simp)
  have hP : P a ur ((1, j) :: (-1, i) :: (1, i) :: v) (Zlcounit a ((1, j) :: ur) i v f) =
      Zlcounit a ((1, j) :: ur) i v f :=
    P_Zlcounit a _ _ _ _ _ (by simp) _
  by_cases hji : j = i
  · subst hji
    have e := P_add_Zsigma_Zsigma' a ur j ((1, j) :: v) (Zlcounit a ((1, j) :: ur) j v f)
    rw [hP] at e
    rw [eq_sub_of_add_eq e]
    refine NF.sub (NF.sum _ fun f₁ _ => NF.sum _ fun f₂ _ => ?_) hmain
    rw [swU_dots_lcounit_0, Zlunit_Zlcounit, ZccwBub_P a _ _ _ _ _ _ rfl]
    exact NF.cap ur j ((1, j) :: v) f₁ _ (NF.ccwBub
      (fun m g hg => (hall _).bub ur j m ((1, j) :: v) rfl g hg) rfl f₂
      ((hall _).dots ur j v rfl _ hf))
  · rw [← hP, ← Zsigma_Zsigma'_of_ne a ur hji]
    exact hmain

/-- The cap `ε'_i` passes through a letter `F_j` on its right: if the cap on the right of
`F_j`, followed by a normal form `f`, is a normal form, so is the cap on the left of `F_j`
followed by `f`. -/
theorem NF.lcounit_step_F [HasLeftRel α h Q c R] (hall : ∀ w : List (Letter I), Closed k α R a w)
    (ur : List (Letter I)) (i j : I) (v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (-1, j) :: v) f)
    (hA : NF a (ur.reverse ++ (-1, j) :: (-1, i) :: (1, i) :: v)
      (Zlcounit a ((-1, j) :: ur) i v f)) :
    NF a (ur.reverse ++ (-1, i) :: (1, i) :: (-1, j) :: v) (Zlcounit a ur i ((-1, j) :: v) f) := by
  have hmain : NF a (ur.reverse ++ (-1, i) :: (1, i) :: (-1, j) :: v)
      (Zsigma a ((-1, i) :: ur) i j v (Zsigma' a ((-1, i) :: ur) i j v
        (Zlcounit a ur i ((-1, j) :: v) f))) := by
    rw [Zsigma'_Zlcounit']
    refine (NF.sigma ((-1, i) :: ur) i j v _ ?_).congr (by simp)
    exact ((hall _).crossF ur i j ((1, i) :: v) rfl _ hA).congr (by simp)
  have hP : P a ((-1, i) :: ur) ((1, i) :: (-1, j) :: v) (Zlcounit a ur i ((-1, j) :: v) f) =
      Zlcounit a ur i ((-1, j) :: v) f :=
    P_Zlcounit a _ _ _ _ _ (by simp) _
  by_cases hij : i = j
  · subst hij
    have e := P_add_Zsigma_Zsigma' a ((-1, i) :: ur) i v (Zlcounit a ur i ((-1, i) :: v) f)
    rw [hP] at e
    rw [eq_sub_of_add_eq e]
    have hd : ∀ m : ℕ, NF a (ur.reverse ++ (-1, i) :: v) ((ZdotF a ur i v ^ m) f) := fun m => by
      induction m with
      | zero => simpa using hf
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact (hall _).dotF ur i v rfl _ ih
    refine NF.sub (NF.sum _ fun f₁ _ => NF.sum _ fun f₂ _ => ?_) hmain
    rw [Zlunit_Zdots_Zlcounit', hf.proj ur _ rfl]
    exact (NF.cap ((-1, i) :: ur) i v f₁ _ (NF.ccwBub
      (fun m g hg => (hall _).bub ((-1, i) :: ur) i m v rfl g hg) rfl f₂
      ((hd _).congr (by simp)))).congr (by simp)
  · rw [← hP, ← Zsigma_Zsigma'_of_ne a ((-1, i) :: ur) hij]
    exact hmain

/-- The cap `ε'_i` passes through a word `E_x` on its left. -/
theorem NF.lcounit_of_Eword [HasLeftRel α h Q c R]
    (hall : ∀ w : List (Letter I), Closed k α R a w) (i : I) (x : List I)
    (ur v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (Eword x ++ v)) f)
    (hA : NF a (ur.reverse ++ (-1, i) :: (1, i) :: (Eword x ++ v))
      (Zlcounit a ur i (Eword x ++ v) f)) :
    NF a (((Eword x).reverse ++ ur).reverse ++ (-1, i) :: (1, i) :: v)
      (Zlcounit a ((Eword x).reverse ++ ur) i v f) := by
  induction x generalizing ur with
  | nil => simpa using hA
  | cons j x ih =>
    have h1 := NF.lcounit_step_E hall ur i j (Eword x ++ v) hf hA
    have h2 := ih ((1, j) :: ur) (hf.congr (by simp)) (h1.congr (by simp))
    simpa using h2

/-- The cap `ε'_i` passes through a word `F_b` on its right, where `br = b.reverse`. -/
theorem NF.lcounit_of_Fword [HasLeftRel α h Q c R]
    (hall : ∀ w : List (Letter I), Closed k α R a w) (i : I) (br : List I)
    (ur v : List (Letter I)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ ((Fword br).reverse ++ v)) f)
    (hA : NF a ((Fword br ++ ur).reverse ++ (-1, i) :: (1, i) :: v)
      (Zlcounit a (Fword br ++ ur) i v f)) :
    NF a (ur.reverse ++ (-1, i) :: (1, i) :: ((Fword br).reverse ++ v))
      (Zlcounit a ur i ((Fword br).reverse ++ v) f) := by
  induction br generalizing v with
  | nil => simpa using hA
  | cons j br ih =>
    have h1 := NF.lcounit_step_F hall (Fword br ++ ur) i j v (hf.congr (by simp))
      (hA.congr (by simp))
    have h2 := ih ((-1, j) :: v) (hf.congr (by simp)) (h1.congr (by simp))
    simpa using h2

/-- The cap `ε'_i` anywhere in a word `F_b E_x`, followed by a normal form at this word given
by a positive operator, the nested caps and bubbles, is a normal form. -/
theorem NF.lcounit_base [HasLeftRel α h Q c R] (hall : ∀ w : List (Letter I), Closed k α R a w)
    (i : I) {br x : List I} {T B : Module.End k (UFam k α R a)}
    (hT : PosOp a (Fword br) x br T) (hB : B ∈ Algebra.adjoin k (farBub k α R a))
    (ur v : List (Letter I)) (hw : ur.reverse ++ v = (Fword br).reverse ++ Eword x) :
    NF a (ur.reverse ++ (-1, i) :: (1, i) :: v)
      (Zlcounit a ur i v (T (capsOp a br (B (seed k α R a))))) := by
  have hf := NF.base br x T B hT hB
  rcases Nat.le_total ur.length br.length with hl | hl
  · obtain ⟨q, hq, rfl⟩ := exists_append_of_append_eq hw (by simpa [Fword] using hl)
    have hq' : Fword br = q.reverse ++ ur := by
      have := congrArg List.reverse hq
      simpa using this
    obtain ⟨br₂, br₁, rfl, h2, h3⟩ := List.map_eq_append_iff.1 hq'
    obtain rfl : Fword br₁ = ur := h3
    obtain rfl : q = (Fword br₂).reverse := by
      rw [← List.reverse_reverse q]
      exact congrArg List.reverse h2.symm
    refine NF.lcounit_of_Fword hall i br₂ (Fword br₁) (Eword x) (hf.congr (by simp)) ?_
    rw [← Fword_append]
    exact NF.lcounit_junction i hT hB
  · obtain ⟨q, hq, hq2⟩ := exists_append_of_append_eq hw.symm (by simpa [Fword] using hl)
    obtain ⟨x₁, x₂, rfl, h2, h3⟩ := List.map_eq_append_iff.1 hq2
    obtain rfl : Eword x₁ = q := h2
    obtain rfl : Eword x₂ = v := h3
    obtain rfl : ur = (Eword x₁).reverse ++ Fword br := by
      have := congrArg List.reverse hq
      simpa using this
    refine (NF.lcounit_of_Eword hall i x₁ (Fword br) (Eword x₂) (hf.congr (by simp)) ?_).congr
      (by simp)
    rw [← Eword_append]
    exact NF.lcounit_junction i hT hB

/-- The normal forms are closed under the cap `ε'`: if the normal forms at every word have the
closure properties `KacMoody.Spanning.Closed`, then a cap `ε'_i` between the words
`ur.reverse` and `v`, followed by a normal form at the word `ur.reverse ++ v`, is a normal form
at the word `ur.reverse ++ F_i E_i ++ v`. -/
theorem NF.lcounit [HasLeftRel α h Q c R] (a : X)
    (hall : ∀ w : List (Letter I), Closed k α R a w) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) (hf : NF a (ur.reverse ++ v) f) :
    NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) (Zlcounit a ur i v f) := by
  generalize hw : ur.reverse ++ v = w at hf
  induction hf generalizing ur v with
  | base br x T B hT hB => exact NF.lcounit_base hall i hT hB ur v hw
  | sigma ur' i' j' v' f hf ih =>
    have hdis : ∀ ur v : List (Letter I),
        ur.reverse ++ v = ur'.reverse ++ (1, i') :: (-1, j') :: v' →
        ur.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length →
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v)
          (Zlcounit a ur i v (Zsigma a ur' i' j' v' f)) := fun ur v hw h1 => by
      have h2 := NF.step_of_disjoint (isCellOp_lcounit a i).isSpanOp
        (isCellOp_sigma a i' j').isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i' j' v₀ g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h => (ih ur₁ v₁ (by simpa using h)).congr (by simp)) (by simpa using h1)
      simpa using h2
    by_cases h1 : ur.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact hdis ur v hw h1
    · have hw' : ur.reverse ++ v = ((1, i') :: ur').reverse ++ (-1, j') :: v' := by
        simpa using hw
      obtain ⟨h3, rfl⟩ := List.append_inj hw' (by simp; omega)
      obtain rfl := List.reverse_injective h3
      exact (NF.lcounit_step_E hall ur' i i' ((-1, j') :: v') (NF.sigma ur' i' j' v' f hf)
        (hdis ur' ((1, i') :: (-1, j') :: v') rfl (Or.inl le_rfl))).congr (by simp)
  | cap ur' i' v' t f hf ih =>
    have hdis : ∀ ur v : List (Letter I),
        ur.reverse ++ v = ur'.reverse ++ (1, i') :: (-1, i') :: v' →
        ur.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length →
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v)
          (Zlcounit a ur i v ((Zdot a ur' i' ((-1, i') :: v') ^ t) (Zcounit a ur' i' v' f))) :=
        fun ur v hw h1 => by
      have h2 := NF.step_of_disjoint (isCellOp_lcounit a i).isSpanOp
        (isCellOp_cap a i' t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i' v₀ t g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw)
        (fun ur₁ v₁ h => (ih ur₁ v₁ (by simpa using h)).congr (by simp)) (by simpa using h1)
      exact h2.congr (by simp)
    by_cases h1 : ur.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · exact hdis ur v hw h1
    · have hw' : ur.reverse ++ v = ((1, i') :: ur').reverse ++ (-1, i') :: v' := by
        simpa using hw
      obtain ⟨h3, rfl⟩ := List.append_inj hw' (by simp; omega)
      obtain rfl := List.reverse_injective h3
      exact (NF.lcounit_step_E hall ur' i i' ((-1, i') :: v') (NF.cap ur' i' v' t f hf)
        (hdis ur' ((1, i') :: (-1, i') :: v') rfl (Or.inl le_rfl))).congr (by simp)
  | add w f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add _ _ _ (ihf ur v hw) (ihg ur v hw)
  | smul w r f _ ih =>
    rw [map_smul]
    exact NF.smul _ r _ (ih ur v hw)
  | zero w =>
    rw [map_zero]
    exact NF.zero _

end Spanning

end KacMoody
