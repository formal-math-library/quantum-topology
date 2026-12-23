/-
Signs of operators for two complex structures.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Signs for two complex structures

Two complex structures give signs of the same operators.  An isomorphism which carries the one to
the other and commutes with the operator up to limits of operators of finite rank need not preserve
the signs, but it does if it commutes with a third complex structure.  Applied to isomorphisms which
interchange two spaces, this compares the signs of two operators for two complex structures: their
quotient is the same for both operators.

## Main definitions

* `FurtherProofs.PropertyP.IsInterchange C C' S S'`: blocks of an isomorphism of two spaces.
* `FurtherProofs.PropertyP.Exchanges C C' S S' J J₁ J' J₁'`: it exchanges complex structures.

## Main results

* `FurtherProofs.PropertyP.complexSign_eq_of_comm`: isomorphisms which preserve the sign.
* `FurtherProofs.PropertyP.complexSign_mul_eq_of_isInterchange`: the quotient of the signs.
* `FurtherProofs.PropertyP.complexSign_border_mul_eq`: the same for operators with conditions.
-/

open ContinuousLinearMap (fst snd)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- **Isomorphisms which preserve the sign.**  The isomorphisms `P` and `Q` carry the complex
structures `J` and `K` to `J₁` and `K₁`, and commute with `J₀` and `K₀`. -/
theorem complexSign_eq_of_comm [CompleteSpace E] {J J₁ J₀ : E →L[ℝ] E} {K K₁ K₀ : F →L[ℝ] F}
    (hJ : J ∘L J = -.id ℝ E) (hK : K ∘L K = -.id ℝ F) (hJ₁ : J₁ ∘L J₁ = -.id ℝ E)
    (hK₁ : K₁ ∘L K₁ = -.id ℝ F) (hJ₀ : J₀ ∘L J₀ = -.id ℝ E) (hK₀ : K₀ ∘L K₀ = -.id ℝ F)
    {P : E →L[ℝ] E} {Q : F →L[ℝ] F} (hP : IsComplexIso J J₁ P) (hQ : IsComplexIso K K₁ Q)
    (hP₀ : P ∘L J₀ = J₀ ∘L P) (hQ₀ : Q ∘L K₀ = K₀ ∘L Q) {T : E →L[ℝ] F} (hT : T.IsInvertible)
    (hTP : T ∘L P - Q ∘L T ∈ approximable E F) (h : IsAlmostComplex J K T)
    (h₁ : IsAlmostComplex J₁ K₁ T) (h₀ : IsAlmostComplex J₀ K₀ T) :
    complexSign J₁ K₁ T = complexSign J K T := by
  set T' := Q ∘L T ∘L P.inverse with hT'
  have h1 : T' - T ∈ approximable E F := by
    have h2 : T' - T = -((T ∘L P - Q ∘L T) ∘L P.inverse) := by
      ext x
      simp [hT', hP.isInvertible]
    exact h2 ▸ neg_mem (mem_approximable_comp hTP _)
  have h2 : T'.IsInvertible := hQ.isInvertible.comp (hT.comp hP.isInvertible.inverse)
  have h3 : complexSign J₁ K₁ T' = complexSign J K T := complexSign_comp hJ hK hQ hP.inverse hT h
  have h4 : complexSign J₀ K₀ T' = complexSign J₀ K₀ T :=
    complexSign_comp hJ₀ hK₀ ⟨hQ.isInvertible, hQ₀⟩
      (IsComplexIso.inverse ⟨hP.isInvertible, hP₀⟩) hT h₀
  have h5 : relSign T T' = 1 := by
    have h6 := complexSign_mul_relSign hJ₀ hK₀ hT h2 h₀ h1
    rw [h4] at h6
    rcases complexSign_eq_one_or hJ₀ hK₀ hT h₀ with h7 | h7 <;> rw [h7] at h6 <;> linarith
  have h6 := complexSign_mul_relSign hJ₁ hK₁ hT h2 h₁ h1
  rw [← h3, ← h6, h5, mul_one]

/-- The blocks of an isomorphism of two spaces which interchanges them in part: its inverse has the
blocks `-C`, `-C'`, `S` and `S'`. -/
structure IsInterchange (C : E →L[ℝ] E) (C' : E' →L[ℝ] E') (S : E' →L[ℝ] E) (S' : E →L[ℝ] E') :
    Prop where
  left : S ∘L S' - C ∘L C = .id ℝ E
  right : S' ∘L S - C' ∘L C' = .id ℝ E'
  comm : C ∘L S = S ∘L C'
  comm' : C' ∘L S' = S' ∘L C

/-- The complex structures `J` and `J₁'` are carried to `J₁` and `J'`. -/
structure Exchanges (C : E →L[ℝ] E) (C' : E' →L[ℝ] E') (S : E' →L[ℝ] E) (S' : E →L[ℝ] E')
    (J J₁ : E →L[ℝ] E) (J' J₁' : E' →L[ℝ] E') : Prop where
  left : C ∘L J = J₁ ∘L C
  right : C' ∘L J₁' = J' ∘L C'
  comm : S ∘L J₁' = J₁ ∘L S
  comm' : S' ∘L J = J' ∘L S'

variable {C : E →L[ℝ] E} {C' : E' →L[ℝ] E'} {S : E' →L[ℝ] E} {S' : E →L[ℝ] E'}

/-- The operator with the given blocks. -/
def interchange (C : E →L[ℝ] E) (C' : E' →L[ℝ] E') (S : E' →L[ℝ] E) (S' : E →L[ℝ] E') :
    E × E' →L[ℝ] E × E' :=
  (C ∘L fst ℝ E E' + S ∘L snd ℝ E E').prod (S' ∘L fst ℝ E E' + C' ∘L snd ℝ E E')

@[simp]
theorem interchange_apply (x : E × E') :
    interchange C C' S S' x = (C x.1 + S x.2, S' x.1 + C' x.2) := rfl

theorem IsInterchange.isInvertible (h : IsInterchange C C' S S') :
    (interchange C C' S S').IsInvertible := by
  have h1 := fun x => DFunLike.congr_fun h.left x
  have h2 := fun x => DFunLike.congr_fun h.right x
  have h3 := fun x => DFunLike.congr_fun h.comm x
  have h4 := fun x => DFunLike.congr_fun h.comm' x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2 h3 h4
  refine .of_inverse (g := interchange (-C) (-C') S S') ?_ ?_
  all_goals
    refine ContinuousLinearMap.ext fun x => Prod.ext (Eq.trans ?_ (h1 x.1)) (Eq.trans ?_ (h2 x.2))
    all_goals simp [h3, h4]
  all_goals abel

variable {J J₁ J₀ : E →L[ℝ] E} {J' J₁' J₀' : E' →L[ℝ] E'}

theorem Exchanges.interchange_comp (h : Exchanges C C' S S' J J₁ J' J₁') :
    interchange C C' S S' ∘L J.prodMap J₁' = J₁.prodMap J' ∘L interchange C C' S S' := by
  have h1 := fun x => DFunLike.congr_fun h.left x
  have h2 := fun x => DFunLike.congr_fun h.right x
  have h3 := fun x => DFunLike.congr_fun h.comm x
  have h4 := fun x => DFunLike.congr_fun h.comm' x
  simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3 h4
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · simp [h1, h3]
  · simp [h2, h4]

variable {D : F →L[ℝ] F} {D' : F' →L[ℝ] F'} {R : F' →L[ℝ] F} {R' : F →L[ℝ] F'}
  {K K₁ K₀ : F →L[ℝ] F} {K' K₁' K₀' : F' →L[ℝ] F'} {T : E →L[ℝ] F} {T' : E' →L[ℝ] F'}

/-- **The quotient of the signs** for two complex structures is the same for two operators, if the
spaces can be interchanged so that the operators are carried to each other up to limits of operators
of finite rank. -/
theorem complexSign_mul_eq_of_isInterchange [CompleteSpace E] [CompleteSpace E']
    (h : IsInterchange C C' S S') (h' : IsInterchange D D' R R')
    (hJ : Exchanges C C' S S' J J₁ J' J₁') (hK : Exchanges D D' R R' K K₁ K' K₁')
    (hJ₀ : Exchanges C C' S S' J₀ J₀ J₀' J₀') (hK₀ : Exchanges D D' R R' K₀ K₀ K₀' K₀')
    (hJ2 : J ∘L J = -.id ℝ E) (hJ₁2 : J₁ ∘L J₁ = -.id ℝ E) (hJ₀2 : J₀ ∘L J₀ = -.id ℝ E)
    (hJ'2 : J' ∘L J' = -.id ℝ E') (hJ₁'2 : J₁' ∘L J₁' = -.id ℝ E')
    (hJ₀'2 : J₀' ∘L J₀' = -.id ℝ E') (hK2 : K ∘L K = -.id ℝ F) (hK₁2 : K₁ ∘L K₁ = -.id ℝ F)
    (hK₀2 : K₀ ∘L K₀ = -.id ℝ F) (hK'2 : K' ∘L K' = -.id ℝ F') (hK₁'2 : K₁' ∘L K₁' = -.id ℝ F')
    (hK₀'2 : K₀' ∘L K₀' = -.id ℝ F') (hT : T.IsInvertible) (hT' : T'.IsInvertible)
    (h1 : T ∘L C - D ∘L T ∈ approximable E F) (h2 : T ∘L S - R ∘L T' ∈ approximable E' F)
    (h3 : T' ∘L S' - R' ∘L T ∈ approximable E F') (h4 : T' ∘L C' - D' ∘L T' ∈ approximable E' F')
    (ha : IsAlmostComplex J K T) (ha₁ : IsAlmostComplex J₁ K₁ T) (ha₀ : IsAlmostComplex J₀ K₀ T)
    (ha' : IsAlmostComplex J' K' T') (ha₁' : IsAlmostComplex J₁' K₁' T')
    (ha₀' : IsAlmostComplex J₀' K₀' T') :
    complexSign J K T * complexSign J₁ K₁ T = complexSign J' K' T' * complexSign J₁' K₁' T' := by
  have hTP : T.prodMap T' ∘L interchange C C' S S' - interchange D D' R R' ∘L T.prodMap T' ∈
      approximable (E × E') (F × F') := by
    refine mem_approximable_prod (mem_approximable_coprod ?_ ?_) (mem_approximable_coprod ?_ ?_)
    · convert h1 using 1
      ext x
      simp
    · convert h2 using 1
      ext x
      simp
    · convert h3 using 1
      ext x
      simp
    · convert h4 using 1
      ext x
      simp
  have key := complexSign_eq_of_comm (prodMap_comp_self hJ2 hJ₁'2) (prodMap_comp_self hK2 hK₁'2)
    (prodMap_comp_self hJ₁2 hJ'2) (prodMap_comp_self hK₁2 hK'2) (prodMap_comp_self hJ₀2 hJ₀'2)
    (prodMap_comp_self hK₀2 hK₀'2) ⟨h.isInvertible, hJ.interchange_comp⟩
    ⟨h'.isInvertible, hK.interchange_comp⟩ hJ₀.interchange_comp hK₀.interchange_comp
    (hT.prodMap hT') hTP (ha.prodMap ha₁') (ha₁.prodMap ha') (ha₀.prodMap ha₀')
  rw [complexSign_prodMap hJ2 hK2 hJ₁'2 hK₁'2 hT ha hT' ha₁',
    complexSign_prodMap hJ₁2 hK₁2 hJ'2 hK'2 hT ha₁ hT' ha'] at key
  rcases complexSign_eq_one_or hJ2 hK2 hT ha with h5 | h5 <;>
    rcases complexSign_eq_one_or hJ₁2 hK₁2 hT ha₁ with h6 | h6 <;>
    rcases complexSign_eq_one_or hJ'2 hK'2 hT' ha' with h7 | h7 <;>
    rcases complexSign_eq_one_or hJ₁'2 hK₁'2 hT' ha₁' with h8 | h8 <;>
    simp_all

section Border

variable {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {L : W →L[ℝ] W} {L' : W' →L[ℝ] W'} {N : V →L[ℝ] V} {N' : V' →L[ℝ] V'}

/-- Complex structures on further spaces extend an interchange of two spaces. -/
theorem IsInterchange.prodMap (h : IsInterchange C C' S S') (hL : L ∘L L = -.id ℝ W)
    (hL' : L' ∘L L' = -.id ℝ W') :
    IsInterchange (C.prodMap L) (C'.prodMap L') (S.prodMap 0) (S'.prodMap 0) where
  left := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.left x.1) (by
    simpa using congrArg Neg.neg (DFunLike.congr_fun hL x.2))
  right := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.right x.1) (by
    simpa using congrArg Neg.neg (DFunLike.congr_fun hL' x.2))
  comm := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.comm x.1) (map_zero L)
  comm' := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.comm' x.1) (map_zero L')

theorem Exchanges.prodMap (h : Exchanges C C' S S' J J₁ J' J₁') (L : W →L[ℝ] W)
    (L' : W' →L[ℝ] W') : Exchanges (C.prodMap L) (C'.prodMap L') (S.prodMap 0) (S'.prodMap 0)
      (J.prodMap L) (J₁.prodMap L) (J'.prodMap L') (J₁'.prodMap L') where
  left := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.left x.1) rfl
  right := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.right x.1) rfl
  comm := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.comm x.1)
    (map_zero L).symm
  comm' := ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun h.comm' x.1)
    (map_zero L').symm

private theorem border_comp_prodMap_sub_mem [FiniteDimensional ℝ V] {C : E' →L[ℝ] E}
    {B : F' →L[ℝ] F} (h : T ∘L C - B ∘L T' ∈ approximable E' F) (l : E →L[ℝ] V) (m : W →L[ℝ] V)
    (l' : E' →L[ℝ] V') (m' : W' →L[ℝ] V') (L : W' →L[ℝ] W) (N : V' →L[ℝ] V) :
    border T l m ∘L C.prodMap L - B.prodMap N ∘L border T' l' m' ∈
      approximable (E' × W') (F × V) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  convert mem_approximable_comp h (fst ℝ E' W') using 1
  ext x <;> simp

/-- **The quotient of the signs** for two complex structures is the same for two operators with
conditions, if the spaces can be interchanged. -/
theorem complexSign_border_mul_eq [CompleteSpace E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W']
    {C S S' J J₁ J₀ : E →L[ℝ] E} {D R R' K K₁ K₀ : F →L[ℝ] F} {T T' : E →L[ℝ] F}
    (h : IsInterchange C C S S') (h' : IsInterchange D D R R') (hJ : Exchanges C C S S' J J₁ J J₁)
    (hK : Exchanges D D R R' K K₁ K K₁) (hJ₀ : Exchanges C C S S' J₀ J₀ J₀ J₀)
    (hK₀ : Exchanges D D R R' K₀ K₀ K₀ K₀) (hJ2 : J ∘L J = -.id ℝ E) (hJ₁2 : J₁ ∘L J₁ = -.id ℝ E)
    (hJ₀2 : J₀ ∘L J₀ = -.id ℝ E) (hK2 : K ∘L K = -.id ℝ F) (hK₁2 : K₁ ∘L K₁ = -.id ℝ F)
    (hK₀2 : K₀ ∘L K₀ = -.id ℝ F) (hL : L ∘L L = -.id ℝ W) (hL' : L' ∘L L' = -.id ℝ W')
    (hN : N ∘L N = -.id ℝ V) (hN' : N' ∘L N' = -.id ℝ V') {l : E →L[ℝ] V} {m : W →L[ℝ] V}
    {l' : E →L[ℝ] V'} {m' : W' →L[ℝ] V'} (hT : (border T l m).IsInvertible)
    (hT' : (border T' l' m').IsInvertible) (h1 : T ∘L C - D ∘L T ∈ approximable E F)
    (h2 : T ∘L S - R ∘L T' ∈ approximable E F) (h3 : T' ∘L S' - R' ∘L T ∈ approximable E F)
    (h4 : T' ∘L C - D ∘L T' ∈ approximable E F) (ha : IsAlmostComplex J K T)
    (ha₁ : IsAlmostComplex J₁ K₁ T) (ha₀ : IsAlmostComplex J₀ K₀ T) (ha' : IsAlmostComplex J K T')
    (ha₁' : IsAlmostComplex J₁ K₁ T') (ha₀' : IsAlmostComplex J₀ K₀ T') :
    complexSign (J.prodMap L) (K.prodMap N) (border T l m) *
        complexSign (J₁.prodMap L) (K₁.prodMap N) (border T l m) =
      complexSign (J.prodMap L') (K.prodMap N') (border T' l' m') *
        complexSign (J₁.prodMap L') (K₁.prodMap N') (border T' l' m') := by
  have := FiniteDimensional.complete ℝ W
  have := FiniteDimensional.complete ℝ W'
  exact complexSign_mul_eq_of_isInterchange (h.prodMap hL hL') (h'.prodMap hN hN')
    (hJ.prodMap L L') (hK.prodMap N N') (hJ₀.prodMap L L') (hK₀.prodMap N N')
    (prodMap_comp_self hJ2 hL) (prodMap_comp_self hJ₁2 hL) (prodMap_comp_self hJ₀2 hL)
    (prodMap_comp_self hJ2 hL') (prodMap_comp_self hJ₁2 hL') (prodMap_comp_self hJ₀2 hL')
    (prodMap_comp_self hK2 hN) (prodMap_comp_self hK₁2 hN) (prodMap_comp_self hK₀2 hN)
    (prodMap_comp_self hK2 hN') (prodMap_comp_self hK₁2 hN') (prodMap_comp_self hK₀2 hN')
    hT hT' (border_comp_prodMap_sub_mem h1 l m l m L N)
    (border_comp_prodMap_sub_mem h2 l m l' m' 0 0) (border_comp_prodMap_sub_mem h3 l' m' l m 0 0)
    (border_comp_prodMap_sub_mem h4 l' m' l' m' L' N') (ha.border L N l m) (ha₁.border L N l m)
    (ha₀.border L N l m) (ha'.border L' N' l' m') (ha₁'.border L' N' l' m')
    (ha₀'.border L' N' l' m')

end Border

end FurtherProofs.PropertyP
