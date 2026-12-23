/-
The exchange of two halves, for operators on Banach spaces with conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Constrained

/-!
# The exchange of halves on Banach spaces

Let `E a b` be spaces of functions on manifolds which are made up of a left half `a` and a right
half `b`.  Operators `l a b b'` and `r a a' b` carry the functions on the left half and on the right
half along when the other half is replaced.  A rotation of these is an isomorphism of the functions
on two manifolds and those on the manifolds with exchanged halves.  If it nearly commutes with
operators on the manifolds and with conditions on their kernels, the signs agree.

## Main definitions

* `FurtherProofs.PropertyP.exchange l r a a' b b'`: the exchange.

## Main results

* `FurtherProofs.PropertyP.isComplexIso_exchange`: the exchange is an isomorphism.
* `FurtherProofs.PropertyP.norm_comp_exchange_sub_le`: the exchange and operators.
* `FurtherProofs.PropertyP.complexSign_border_prodMap`: signs of pairs of operators.
* `FurtherProofs.PropertyP.complexSign_border_eq_of_exchange`: the signs agree.
-/

noncomputable section

namespace FurtherProofs.PropertyP

section Exchange

variable {κ κ' : Type*} {E F : κ → κ' → Type*} [∀ a b, NormedAddCommGroup (E a b)]
  [∀ a b, NormedSpace ℝ (E a b)] [∀ a b, NormedAddCommGroup (F a b)] [∀ a b, NormedSpace ℝ (F a b)]

/-- **The exchange of halves**, where `l` and `r` carry the left and the right half along. -/
def exchange (l : ∀ a b b', E a b →L[ℝ] E a b') (r : ∀ a a' b, E a b →L[ℝ] E a' b) (a a' : κ)
    (b b' : κ') : E a b × E a' b' →L[ℝ] E a b' × E a' b :=
  (l a b b' ∘L .fst ℝ _ _ + r a' a b' ∘L .snd ℝ _ _).prod
    (l a' b' b ∘L .snd ℝ _ _ - r a a' b ∘L .fst ℝ _ _)

variable {l : ∀ a b b', E a b →L[ℝ] E a b'} {r : ∀ a a' b, E a b →L[ℝ] E a' b}
  {lF : ∀ a b b', F a b →L[ℝ] F a b'} {rF : ∀ a a' b, F a b →L[ℝ] F a' b}
  {J : ∀ a b, E a b →L[ℝ] E a b} {T : ∀ a b, E a b →L[ℝ] F a b} {θ : ℝ}

theorem exchange_apply (a a' : κ) (b b' : κ') (x : E a b × E a' b') : exchange l r a a' b b' x =
    (l a b b' x.1 + r a' a b' x.2, l a' b' b x.2 - r a a' b x.1) := rfl

section Inverse

variable (hadd : ∀ a a' b b' x, l a b' b (l a b b' x) + r a' a b (r a a' b x) = x)
  (hcomm : ∀ a a' b b' x, l a b' b (r a' a b' x) = r a' a b (l a' b' b x))
include hadd hcomm

/-- The exchange is inverted by that with the opposite sign. -/
theorem exchange_exchange (a a' : κ) (b b' : κ') (x : E a b × E a' b') :
    exchange l (fun a a' b => -r a a' b) a a' b' b (exchange l r a a' b b' x) = x := by
  simp only [exchange_apply, neg_apply, map_add, map_sub, sub_neg_eq_add]
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (hadd a a' b b' x.1)
    rw [hcomm a a' b b' x.2]
    dsimp only
    abel
  · refine Eq.trans ?_ (hadd a' a b' b x.2)
    rw [hcomm a' a b' b x.1]
    dsimp only
    abel

/-- **The exchange is an isomorphism** of complex vector spaces. -/
theorem isComplexIso_exchange (hl : ∀ a b b' x, l a b b' (J a b x) = J a b' (l a b b' x))
    (hr : ∀ a a' b x, r a a' b (J a b x) = J a' b (r a a' b x)) (a a' : κ) (b b' : κ') :
    IsComplexIso ((J a b).prodMap (J a' b')) ((J a b').prodMap (J a' b))
      (exchange l r a a' b b') := by
  refine ⟨.of_inverse (g := exchange l (fun a a' b => -r a a' b) a a' b' b)
    (ContinuousLinearMap.ext fun x => ?_)
    (ContinuousLinearMap.ext (exchange_exchange hadd hcomm a a' b b')),
    ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_⟩
  · have h := exchange_exchange (l := l) (r := fun a a' b => -r a a' b)
      (fun a a' b b' x => by simpa using hadd a a' b b' x)
      (fun a a' b b' x => by simpa using hcomm a a' b b' x) a a' b' b x
    simp only [neg_neg] at h
    exact h
  · simp [exchange_apply, hl, hr]
  · simp [exchange_apply, hl, hr]

/-- The exchange has a lower bound. -/
theorem norm_le_exchange (hl : ∀ a b b' x, ‖l a b b' x‖ ≤ ‖x‖)
    (hr : ∀ a a' b x, ‖r a a' b x‖ ≤ ‖x‖) (a a' : κ) (b b' : κ') (x : E a b × E a' b') :
    ‖x‖ ≤ 2 * ‖exchange l r a a' b b' x‖ := by
  have key : ∀ y : E a b' × E a' b,
      ‖exchange l (fun a a' b => -r a a' b) a a' b' b y‖ ≤ 2 * ‖y‖ := fun y => by
    have h1 := norm_fst_le y
    have h2 := norm_snd_le y
    simp only [exchange_apply, neg_apply, sub_neg_eq_add, ← sub_eq_add_neg]
    exact norm_prod_le_iff.2 ⟨(norm_sub_le _ _).trans (by linarith [hl a b' b y.1, hr a' a b y.2]),
      (norm_add_le _ _).trans (by linarith [hl a' b b' y.2, hr a a' b' y.1])⟩
  have h := key (exchange l r a a' b b' x)
  rwa [exchange_exchange hadd hcomm] at h

end Inverse

/-- **The exchange nearly commutes** with operators on the manifolds. -/
theorem norm_comp_exchange_sub_le (hθ : 0 ≤ θ)
    (hl : ∀ a b b' x, ‖T a b' (l a b b' x) - lF a b b' (T a b x)‖ ≤ θ * ‖x‖)
    (hr : ∀ a a' b x, ‖T a' b (r a a' b x) - rF a a' b (T a b x)‖ ≤ θ * ‖x‖) (a a' : κ)
    (b b' : κ') : ‖((T a b').prodMap (T a' b)) ∘L exchange l r a a' b b' -
      exchange lF rF a a' b b' ∘L ((T a b).prodMap (T a' b'))‖ ≤ 2 * θ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h0 : (((T a b').prodMap (T a' b)) ∘L exchange l r a a' b b' -
      exchange lF rF a a' b b' ∘L ((T a b).prodMap (T a' b'))) x =
      ((T a b' (l a b b' x.1) - lF a b b' (T a b x.1)) +
          (T a b' (r a' a b' x.2) - rF a' a b' (T a' b' x.2)),
        (T a' b (l a' b' b x.2) - lF a' b' b (T a' b' x.2)) -
          (T a' b (r a a' b x.1) - rF a a' b (T a b x.1))) := by
    refine Prod.ext ?_ ?_
    · show T a b' (l a b b' x.1 + r a' a b' x.2) -
        (lF a b b' (T a b x.1) + rF a' a b' (T a' b' x.2)) = _
      rw [map_add, add_sub_add_comm]
    · show T a' b (l a' b' b x.2 - r a a' b x.1) -
        (lF a' b' b (T a' b' x.2) - rF a a' b (T a b x.1)) = _
      rw [map_sub, sub_sub_sub_comm]
  have h1 := mul_le_mul_of_nonneg_left (norm_fst_le x) hθ
  have h2 := mul_le_mul_of_nonneg_left (norm_snd_le x) hθ
  rw [h0]
  exact norm_prod_le_iff.2 ⟨(norm_add_le _ _).trans (by
    linarith [hl a b b' x.1, hr a' a b' x.2]), (norm_sub_le _ _).trans (by
      linarith [hl a' b' b x.2, hr a a' b x.1])⟩

end Exchange

section Border

variable {E F V W E' F' V' W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Pairs of pairs, regrouped. -/
private def regroup (E W E' W' : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] : (E × W) × E' × W' →L[ℝ] (E × E') × W × W' :=
  ((ContinuousLinearMap.fst ℝ E W).prodMap (.fst ℝ E' W')).prod
    ((ContinuousLinearMap.snd ℝ E W).prodMap (.snd ℝ E' W'))

variable {J : E →L[ℝ] E} {K : W →L[ℝ] W} {J' : F →L[ℝ] F} {K' : V →L[ℝ] V} {J₂ : E' →L[ℝ] E'}
  {K₂ : W' →L[ℝ] W'} {J₂' : F' →L[ℝ] F'} {K₂' : V' →L[ℝ] V'}

private theorem isComplexIso_regroup (J : E →L[ℝ] E) (K : W →L[ℝ] W) (J₂ : E' →L[ℝ] E')
    (K₂ : W' →L[ℝ] W') : IsComplexIso ((J.prodMap K).prodMap (J₂.prodMap K₂))
      ((J.prodMap J₂).prodMap (K.prodMap K₂)) (regroup E W E' W') :=
  ⟨.of_inverse (g := regroup E E' W W') rfl rfl, rfl⟩

variable {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {D' : E' →L[ℝ] F'} {l' : E' →L[ℝ] V'}
  {m' : W' →L[ℝ] V'}

private theorem border_prodMap : border (D.prodMap D') (l.prodMap l') (m.prodMap m') =
    regroup F V F' V' ∘L ((border D l m).prodMap (border D' l' m')) ∘L regroup E E' W W' := rfl

/-- Pairs of invertible operators with conditions. -/
theorem isInvertible_border_prodMap (h : (border D l m).IsInvertible)
    (h' : (border D' l' m').IsInvertible) :
    (border (D.prodMap D') (l.prodMap l') (m.prodMap m')).IsInvertible := by
  rw [border_prodMap]
  exact (isComplexIso_regroup (.id ℝ F) (.id ℝ V) (.id ℝ F') (.id ℝ V')).isInvertible.comp
    ((h.prodMap h').comp (isComplexIso_regroup (.id ℝ E) (.id ℝ E') (.id ℝ W)
      (.id ℝ W')).isInvertible)

/-- A lower bound for pairs of operators with conditions. -/
theorem norm_le_border_prodMap {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, ‖z‖ ≤ c * ‖border D l m z‖)
    (h' : ∀ z, ‖z‖ ≤ c * ‖border D' l' m' z‖) (z : (E × E') × W × W') :
    ‖z‖ ≤ c * ‖border (D.prodMap D') (l.prodMap l') (m.prodMap m') z‖ := by
  set y := border (D.prodMap D') (l.prodMap l') (m.prodMap m') z
  have h1 : ‖border D l m (z.1.1, z.2.1)‖ ≤ ‖y‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le y.1).trans (norm_fst_le y), (norm_fst_le y.2).trans (norm_snd_le y)⟩
  have h2 : ‖border D' l' m' (z.1.2, z.2.2)‖ ≤ ‖y‖ := norm_prod_le_iff.2
    ⟨(norm_snd_le y.1).trans (norm_fst_le y), (norm_snd_le y.2).trans (norm_snd_le y)⟩
  have h3 := (h (z.1.1, z.2.1)).trans (mul_le_mul_of_nonneg_left h1 hc)
  have h4 := (h' (z.1.2, z.2.2)).trans (mul_le_mul_of_nonneg_left h2 hc)
  exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(norm_fst_le (z.1.1, z.2.1)).trans h3,
    (norm_fst_le (z.1.2, z.2.2)).trans h4⟩, norm_prod_le_iff.2
      ⟨(norm_snd_le (z.1.1, z.2.1)).trans h3, (norm_snd_le (z.1.2, z.2.2)).trans h4⟩⟩

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V']
  [FiniteDimensional ℝ W'] [CompleteSpace E] [CompleteSpace E']
  (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) (hK : K ∘L K = -.id ℝ W)
  (hK' : K' ∘L K' = -.id ℝ V) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E') (hJ₂' : J₂' ∘L J₂' = -.id ℝ F')
  (hK₂ : K₂ ∘L K₂ = -.id ℝ W') (hK₂' : K₂' ∘L K₂' = -.id ℝ V')
include hJ hJ' hK hK' hJ₂ hJ₂' hK₂ hK₂'

/-- **The sign of a pair of operators with conditions** is the product of the signs. -/
theorem complexSign_border_prodMap (h : (border D l m).IsInvertible) (hD : IsAlmostComplex J J' D)
    (h' : (border D' l' m').IsInvertible) (hD' : IsAlmostComplex J₂ J₂' D') :
    complexSign ((J.prodMap J₂).prodMap (K.prodMap K₂)) ((J'.prodMap J₂').prodMap (K'.prodMap K₂'))
        (border (D.prodMap D') (l.prodMap l') (m.prodMap m')) =
      complexSign (J.prodMap K) (J'.prodMap K') (border D l m) *
        complexSign (J₂.prodMap K₂) (J₂'.prodMap K₂') (border D' l' m') := by
  have := FiniteDimensional.complete ℝ W
  have := FiniteDimensional.complete ℝ W'
  have h1 := hD.border K K' l m
  have h2 := hD'.border K₂ K₂' l' m'
  rw [border_prodMap, complexSign_comp (prodMap_comp_self (prodMap_comp_self hJ hK)
    (prodMap_comp_self hJ₂ hK₂)) (prodMap_comp_self (prodMap_comp_self hJ' hK')
      (prodMap_comp_self hJ₂' hK₂')) (isComplexIso_regroup J' K' J₂' K₂')
      (isComplexIso_regroup J J₂ K K₂) (h.prodMap h') (h1.prodMap h2),
    complexSign_prodMap (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
      (prodMap_comp_self hJ₂ hK₂) (prodMap_comp_self hJ₂' hK₂') h h1 h' h2]

/-- **The signs of operators which an isomorphism carries to each other**, up to a small error and a
small change of the conditions on the kernels. -/
theorem complexSign_border_eq_of_exchange [CompleteSpace F] (h : (border D l m).IsInvertible)
    (hD : IsAlmostComplex J J' D) (h' : (border D' l' m').IsInvertible)
    (hD' : IsAlmostComplex J₂ J₂' D') {c : ℝ} (hc : ∀ z, c * ‖z‖ ≤ ‖border D l m z‖)
    {C : E →L[ℝ] E'} (hC : IsComplexIso J J₂ C)
    {S : F →L[ℝ] F'} (hS : IsComplexIso J' J₂' S) (hSn : ∀ y, ‖y‖ ≤ 2 * ‖S y‖)
    (hDD' : 2 * ‖D' ∘L C - S ∘L D‖ < c) {P : V' →L[ℝ] V} (hP : IsComplexIso K₂' K' P)
    {Q : W →L[ℝ] W'} (hQ : IsComplexIso K K₂ Q) {B : V →L[ℝ] V} (hB : B.IsInvertible)
    (hBd : 0 < LinearMap.det B.toLinearMap) (hnear : ∀ x w, D' (C x) = 0 →
      ‖B (P (l' (C x) + m' (Q w))) - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖) :
    complexSign (J₂.prodMap K₂) (J₂'.prodMap K₂') (border D' l' m') =
      complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  have hSS : ∀ y, S.inverse (S y) = y := hS.isInvertible.inverse_apply_self
  have hSS' : ∀ y, S (S.inverse y) = y := hS.isInvertible.self_apply_inverse
  have hDc : IsAlmostComplex J J' (S.inverse ∘L D' ∘L C) :=
    (hD'.comp_right hC.comm).comp_left hS.inverse.comm
  have h1 : ‖S.inverse ∘L D' ∘L C - D‖ < c := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_) hDD'
    have h1 := hSn ((S.inverse ∘L D' ∘L C - D) x)
    have h2 : S ((S.inverse ∘L D' ∘L C - D) x) = (D' ∘L C - S ∘L D) x := by
      simp [hSS']
    rw [h2] at h1
    linarith [(D' ∘L C - S ∘L D).le_opNorm x]
  obtain ⟨h2, h3⟩ := complexSign_border_eq_of_near hJ hJ' hK hK' h hc hD hDc h1
    (l' := B ∘L P ∘L l' ∘L C) (m' := B ∘L P ∘L m' ∘L Q) fun x w hx => by
      have h4 : D' (C x) = 0 := by
        rw [← hSS' (D' (C x))]
        exact (congrArg S hx).trans (map_zero S)
      have h5 := hnear x w h4
      rw [map_add, map_add] at h5
      exact h5
  have h4 : border (S.inverse ∘L D' ∘L C) (P ∘L l' ∘L C) (P ∘L m' ∘L Q) =
      S.inverse.prodMap P ∘L border D' l' m' ∘L C.prodMap Q :=
    ContinuousLinearMap.ext fun z => by simp
  have h5 : (border (S.inverse ∘L D' ∘L C) (P ∘L l' ∘L C) (P ∘L m' ∘L Q)).IsInvertible := by
    rw [h4]
    exact (hS.inverse.isInvertible.prodMap hP.isInvertible).comp
      (h'.comp (hC.isInvertible.prodMap hQ.isInvertible))
  have h6 := complexSign_border_comp hJ hJ' hK hK' h5 hDc hB
  rw [sign_pos hBd, SignType.coe_one, mul_one] at h6
  rw [← h3, h6, h4]
  exact (complexSign_comp (prodMap_comp_self hJ₂ hK₂) (prodMap_comp_self hJ₂' hK₂')
    (hS.inverse.prodMap hP) (hC.prodMap hQ) h' (hD'.border _ _ _ _)).symm

end Border

end FurtherProofs.PropertyP
