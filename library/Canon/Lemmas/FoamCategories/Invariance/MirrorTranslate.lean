/-
Translations of the weights and the mirror image of the Kac–Moody 2-category.
-/
import Canon.Lemmas.Bicategory.PresentedLift
import Canon.Lemmas.KacMoody.BubbleRescale
import Canon.Lemmas.FoamCategories.Invariance.MirrorRelations

/-!
# The mirror image followed by a translation of the weights

A weight `v` on which all the coroots vanish translates the diagrams of `U`, and a change of the
bubble parameters rescales the cups and caps, so the mirror image composed with the two maps the
relations for any compatible parameters `c` to those for any compatible `c'`, the weights going
from `λ` to `v - λ` (`FoamCat.isMirror_translated`).  For `gl_m` and `v = (n, …, n)` this keeps
the `n`-bounded weights.

* `FoamCat.regionGen`: a generator in another region; lifting along it moves the regions.
* `FoamCat.lift_regionGen_mem_idealU_of`: it keeps the relations along a change of the weights
  that keeps the coroots and the bubble parameters.
* `FoamCat.lift_regionGen_mem_idealU`: it keeps the relations along a translation.
* `FoamCat.translatedMirrorGen`, `FoamCat.translatedMirrorSign`, `FoamCat.isMirror_translated`.
-/

universe u v v' w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} {X' : Type v'}

/-- The generator of the same kind and colours as `g` whose region on the right has the weight
`x`. -/
def regionGen (g : Gen I X (LeftGen I X)) (x : X') : Gen I X' (LeftGen I X') :=
  match g with
  | Sum.inl (i, _) => Gen.dot i x
  | Sum.inr (Sum.inl (i, j, _)) => Gen.cross i j x
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => Gen.unit i x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))) => Gen.counit i x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _))))) => Gen.lunit i x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, _))))) => Gen.lcounit i x

/-- The region of `regionGen g x` is `x`. -/
theorem reg_regionGen (g : Gen I X (LeftGen I X)) (x : X') :
    Gen.reg leftReg (regionGen g x) = x := by
  rcases g with _ | _ | _ | _ | _ | _ <;> rfl

/-- `regionGen g x` starts where `g` does. -/
theorem dom_regionGen (g : Gen I X (LeftGen I X)) (x : X') :
    Gen.dom leftDom (regionGen g x) = Gen.dom leftDom g := by
  rcases g with _ | _ | _ | _ | _ | _ <;> rfl

/-- `regionGen g x` ends where `g` does. -/
theorem cod_regionGen (g : Gen I X (LeftGen I X)) (x : X') :
    Gen.cod leftCod (regionGen g x) = Gen.cod leftCod g := by
  rcases g with _ | _ | _ | _ | _ | _ <;> rfl

variable [AddCommGroup X] [AddCommGroup X']

omit [AddCommGroup X] in
/-- The two words of a generator carry every weight to the same weight. -/
theorem wordAct_leftDom_eq_leftCod (α : I → X') (g : Gen I X (LeftGen I X)) (x : X') :
    wordAct (act α) (Gen.dom leftDom g) x = wordAct (act α) (Gen.cod leftCod g) x := by
  rcases g with _ | _ | _ | _ | _ | _ <;>
    simp [Gen.dom, Gen.cod, leftDom, leftCod, act, add_comm, add_left_comm]

/-- A translation of the weights commutes with the letters. -/
theorem act_add_translate (α : I → X) (v : X) (l : Letter I) (x : X) :
    act α l (x + v) = act α l x + v := by
  simp only [act]
  abel

variable {k : Type w} [CommRing k] {α : I → X} {α' : I → X'}

section Lift

variable (lam : X) (lam' : X') (u u' : List (Letter I)) (i j : I)

/-- The translation keeps dots. -/
@[simp]
theorem lift_regionGen_dot :
    lift (act α') regionGen lam' (gen k α lam u (Gen.dot i) u' :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) = gen k α' lam' u (Gen.dot i) u' := by
  simp [gen, regionGen, Gen.dot]

/-- The translation keeps crossings. -/
@[simp]
theorem lift_regionGen_cross :
    lift (act α') regionGen lam' (gen k α lam u (Gen.cross i j) u' :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) = gen k α' lam' u (Gen.cross i j) u' := by
  simp [gen, regionGen, Gen.cross]

/-- The translation keeps units. -/
@[simp]
theorem lift_regionGen_unit :
    lift (act α') regionGen lam' (gen k α lam u (Gen.unit i) u' :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) = gen k α' lam' u (Gen.unit i) u' := by
  simp [gen, regionGen, Gen.unit]

/-- The translation keeps counits. -/
@[simp]
theorem lift_regionGen_counit :
    lift (act α') regionGen lam' (gen k α lam u (Gen.counit i) u' :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) = gen k α' lam' u (Gen.counit i) u' := by
  simp [gen, regionGen, Gen.counit]

/-- The translation keeps left units. -/
@[simp]
theorem lift_regionGen_lunit :
    lift (act α') regionGen lam' (gen k α lam u (Gen.lunit i) u') =
      gen k α' lam' u (Gen.lunit i) u' := by
  simp [gen, regionGen, Gen.lunit, Gen.extra]

/-- The translation keeps left counits. -/
@[simp]
theorem lift_regionGen_lcounit :
    lift (act α') regionGen lam' (gen k α lam u (Gen.lcounit i) u') =
      gen k α' lam' u (Gen.lcounit i) u' := by
  simp [gen, regionGen, Gen.lcounit, Gen.extra]

/-- The translation keeps the sideways crossings. -/
@[simp]
theorem lift_regionGen_sigma :
    lift (act α') regionGen lam' (sigma k α lam i j :
      PreCell k (Letter I) (Gen I X (LeftGen I X))) = sigma k α' lam' i j := by
  simp [sigma]

/-- The translation keeps the sideways crossings of the other kind. -/
@[simp]
theorem lift_regionGen_sigma' :
    lift (act α') regionGen lam' (sigma' k α lam i j) = sigma' k α' lam' i j := by
  simp [sigma']

/-- The translation keeps clockwise bubbles. -/
@[simp]
theorem lift_regionGen_bubbleCW (m : ℕ) :
    lift (act α') regionGen lam' (bubbleCW k α lam i m) = bubbleCW k α' lam' i m := by
  simp [bubbleCW]

/-- The translation keeps anticlockwise bubbles. -/
@[simp]
theorem lift_regionGen_bubbleCCW (m : ℕ) :
    lift (act α') regionGen lam' (bubbleCCW k α lam i m) = bubbleCCW k α' lam' i m := by
  simp [bubbleCCW]

variable {lam lam' i} {h : I → X →+ ℤ} {c : X → I → kˣ} {h' : I → X' →+ ℤ} {c' : X' → I → kˣ}

/-- The bubbles, fake or not, of two weights with the same coroot and parameter correspond. -/
theorem lift_regionGen_cwBubble (hh : h' i lam' = h i lam) (hc : c' lam' i = c lam i) (a : ℕ) :
    lift (act α') regionGen lam' (cwBubble k α h c lam i a) = cwBubble k α' h' c' lam' i a := by
  rw [cwBubble, cwBubble, hh, hc]
  split_ifs
  · exact lift_regionGen_bubbleCW _ _ _ _
  · rw [map_invSeries]
    simp only [lift_regionGen_bubbleCCW]

/-- The bubbles, fake or not, of two weights with the same coroot and parameter correspond. -/
theorem lift_regionGen_ccwBubble (hh : h' i lam' = h i lam) (hc : c' lam' i = c lam i) (a : ℕ) :
    lift (act α') regionGen lam' (ccwBubble k α h c lam i a) = ccwBubble k α' h' c' lam' i a := by
  rw [ccwBubble, ccwBubble, hh, hc]
  split_ifs
  · exact lift_regionGen_bubbleCCW _ _ _ _
  · rw [map_invSeries]
    simp only [lift_regionGen_bubbleCW]

end Lift

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

/-- Moving the regions maps relations to relations along a correspondence `P` of weights that is
kept by the letters, the coroots and the parameters. -/
theorem lift_regionGen_mem_idealU_of {h' : I → X' →+ ℤ} {c₂ : X' → I → kˣ} {P : X → X' → Prop}
    (hP : ∀ l b b', P b b' → P (act α l b) (act α' l b'))
    (hh : ∀ b b', P b b' → ∀ i, h' i b' = h i b) (hc : ∀ b b', P b b' → ∀ i, c₂ b' i = c b i)
    {a : X} {a' : X'} (ha : P a a') {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hm : m ∈ idealU α h Q c a x y) :
    lift (act α') regionGen a' m ∈ idealU α' h' Q c₂ a' x y := by
  refine lift_mem_ideal (P := P) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) reg_regionGen dom_regionGen cod_regionGen
    (wordAct_leftDom_eq_leftCod α') hP ?_ ha hm
  rintro lam lam' x y ρ hb hρ -
  have hh₀ : ∀ i, h' i lam' = h i lam := hh lam lam' hb
  have hh' : ∀ i, h' i (act α' (1, i) lam') = h i (act α (1, i) lam) := fun i =>
    hh _ _ (hP _ _ _ hb) i
  have hc₀ : ∀ i, c₂ lam' i = c lam i := hc lam lam' hb
  have hc₁ : ∀ i, c₂ (act α' (1, i) lam') i = c (act α (1, i) lam) i := fun i =>
    hc _ _ (hP _ _ _ hb) i
  rcases hρ with hρ | hρ
  · refine mem_idealU_of_core ?_
    rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, j, l, hil, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩
    · exact Or.inl ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_evalTwo]⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, l, hil, rfl, rfl, by simp⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_divDiff]⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, rfl, rfl, by simp⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, rfl, rfl, by simp⟩)))))))
  refine mem_idealU_of_ext ?_
  rcases hρ with ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, hy, rfl⟩ |
    ⟨i, j, hij, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, rfl, hy, rfl⟩
  all_goals try subst hy
  · exact Or.inl ⟨i, rfl, rfl, by simp⟩
  · exact Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, m, by rwa [hh₀], rfl, rfl, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, m, by rwa [hh₀], rfl, rfl, by simp [hc₀]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, m, by rwa [hh₀], rfl, rfl, by simp⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, m, by rwa [hh₀], rfl, rfl, by simp [hc₀]⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hij, rfl, rfl, by simp⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hij, rfl, rfl, by simp⟩)))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, ?_⟩))))))))))
    simp [lift_whisk, hh₀, lift_regionGen_cwBubble (hh₀ i) (hc₀ i)]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl, ?_⟩)))))))))))
    simp [lift_whisk, hh', lift_regionGen_ccwBubble (hh' i) (hc₁ i), -act_one]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, ?_⟩))))))))))))
    simp [hh₀, lift_regionGen_ccwBubble (hh₀ i) (hc₀ i)]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, ?_⟩))))))))))))
    simp [hh₀, lift_regionGen_cwBubble (hh₀ i) (hc₀ i)]

/-- A translation by a weight `v` on which the coroots vanish maps relations to relations when
the parameters are translated along. -/
theorem lift_regionGen_mem_idealU {v : X} (hv : ∀ i, h i v = 0)
    (hc : ∀ mu i, c' (mu + v) i = c mu i) {a : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hm : m ∈ idealU α h Q c a x y) :
    lift (act α) regionGen (a + v) m ∈ idealU α h Q c' (a + v) x y :=
  lift_regionGen_mem_idealU_of (P := fun b b' => b' = b + v)
    (fun l b b' hb => by rw [hb, act_add_translate])
    (fun b b' hb i => by rw [hb, map_add, hv, add_zero])
    (fun b b' hb i => by rw [hb, hc]) rfl hm

variable (α) in
/-- The mirror image of a generator, translated by `v`. -/
def translatedMirrorGen (v : X) (g : Gen I X (LeftGen I X)) : Gen I X (LeftGen I X) :=
  regionGen (mirrorGen α g) (Gen.reg leftReg (mirrorGen α g) + v)

variable (α c c') in
/-- The scalar of a generator in the translated mirror image: the sign of the mirror image and
the unit that changes the parameters to `c'`. -/
def translatedMirrorSign (v : X) (g : Gen I X (LeftGen I X)) : k :=
  mirrorSign k g *
    (bubbleScale (fun mu i => (c (v - mu) i)⁻¹) c' (translatedMirrorGen α v g) : k)

omit [CommRing k] in
/-- A letter leads from `v` minus its target to `v` minus its source. -/
theorem act_sub_mirror (v : X) (l : Letter I) (lam : X) :
    act α l (v - act α l lam) = v - lam := by
  simp only [act]
  abel

/-- The mirror image of compatible parameters, translated, is compatible. -/
theorem isBubbleCompatible_mirror (v : X) (hb : IsBubbleCompatible α h Q c) :
    IsBubbleCompatible α h Q fun mu i => (c (v - mu) i)⁻¹ := by
  refine ⟨fun mu i => ?_, fun mu i j hij => ?_⟩
  · have := hb.1 (v - (mu + α i)) i
    rw [show v - (mu + α i) + α i = v - mu by abel] at this
    simp only [this]
  · have := hb.2 (v - (mu + α j)) i j hij
    rw [show v - (mu + α j) + α j = v - mu by abel] at this
    rw [Units.eq_mul_inv_iff_mul_eq, this, mul_left_comm, Units.inv_mul, mul_one]

/-- The mirror image of a generator lives over minus its left weight. -/
theorem reg_mirrorGen (g : Gen I X (LeftGen I X)) :
    Gen.reg leftReg (mirrorGen α g) =
      -wordAct (act α) (Gen.dom leftDom g) (Gen.reg leftReg g) := by
  rcases g with _ | _ | _ | _ | _ | _ <;>
    simp [mirrorGen, Gen.reg, Gen.dom, leftReg, leftDom, Gen.dot, Gen.cross, Gen.unit,
      Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra]

omit [CommRing k] in
/-- The translated mirror image of a generator lives over `v` minus its left weight. -/
theorem reg_translatedMirrorGen (v : X) (g : Gen I X (LeftGen I X)) :
    Gen.reg leftReg (translatedMirrorGen α v g) =
      v - wordAct (act α) (Gen.dom leftDom g) (Gen.reg leftReg g) := by
  rw [translatedMirrorGen, reg_regionGen, reg_mirrorGen, neg_add_eq_sub]

/-- On diagrams from `x` the translated mirror image is the mirror image moved to `v` minus the
target and rescaled. -/
theorem translatedMirror_eq_rescale_lift {v : X} {a : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y) :
    mirrorCell k (translatedMirrorGen α v) (translatedMirrorSign α c c' v) m =
      rescale (bubbleScale (fun mu i => (c (v - mu) i)⁻¹) c')
        (lift (act α) regionGen (v - wordAct (act α) x a) (mirrorU α m)) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil => simp
    | cons l d ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hd
      subst h3
      have e : wordAct (act α) (l.1 ++ Gen.cod leftCod l.2.1 ++ l.2.2) a =
          wordAct (act α) (l.1 ++ Gen.dom leftDom l.2.1 ++ l.2.2) a := by
        rw [List.append_assoc, List.append_assoc, wordAct_append, wordAct_append, wordAct_append,
          wordAct_append, ← h1, h2]
      have hreg : wordAct (act α) l.1.reverse
          (v - wordAct (act α) (l.1 ++ Gen.dom leftDom l.2.1 ++ l.2.2) a) =
            Gen.reg leftReg (mirrorGen α l.2.1) + v := by
        rw [reg_mirrorGen,
          List.append_assoc, wordAct_append,
          wordAct_reverse (neg := fun z => v - z) (act_sub_mirror v), wordAct_append, h1,
          neg_add_eq_sub]
      have hl : mirrorCell k (translatedMirrorGen α v) (translatedMirrorSign α c c' v)
          (FreeAlgebra.ι k l) = rescale (bubbleScale (fun mu i => (c (v - mu) i)⁻¹) c')
            (lift (act α) regionGen
              (v - wordAct (act α) (l.1 ++ Gen.dom leftDom l.2.1 ++ l.2.2) a)
              (mirrorU α (FreeAlgebra.ι k l))) := by
        simp only [mirrorCell_ι, map_smul, lift_ι, rescale_ι, hreg, smul_smul]
        rfl
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, map_mul, map_mul, ih h4, hl, e]
  | zero => simp
  | add m m' _ _ ih ih' => simp only [map_add, ih, ih']
  | smul r m _ ih => simp only [map_smul, ih]

variable (α h Q c c') in
/-- **The translated mirror image**: reading diagrams from right to left and sending `λ` to
`v - λ` maps the relations for `c` to those for any compatible parameters `c'`. -/
theorem isMirror_translated (v : X) (hv : ∀ i, h i v = 0)
    (hb : IsBubbleCompatible α h Q c) (hb' : IsBubbleCompatible α h Q c')
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)) :
    IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)
      (relU α h Q c') (fun lam => v - lam) (translatedMirrorGen α v)
      (translatedMirrorSign α c c' v) := by
  have hm := isMirror_gen (k := k) α h Q c (fun mu i => (c (-mu) i)⁻¹) (fun _ _ => rfl) hQs
  refine ⟨act_sub_mirror v, reg_translatedMirrorGen v,
    fun g => (dom_regionGen _ _).trans (hm.dom_eq g),
    fun g => (cod_regionGen _ _).trans (hm.cod_eq g), fun a x y ρ hρ hc => ?_⟩
  rw [translatedMirror_eq_rescale_lift hc, ← neg_add_eq_sub]
  refine (rescaling_bubbleScale (isBubbleCompatible_mirror v hb) hb').rescale_mem_ideal
    (lift_regionGen_mem_idealU hv (fun mu i => ?_) (hm.rel a x y ρ hρ hc))
  simp only [sub_add_cancel_right]

end FoamCat
