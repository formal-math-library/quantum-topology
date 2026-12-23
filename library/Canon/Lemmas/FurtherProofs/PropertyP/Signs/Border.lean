/-
Operators with finitely many further unknowns and conditions, and their signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex

/-!
# Operators with conditions

Let `D` be an operator from `E` to `F` with a kernel of finite dimension.  Conditions
`l x + m w = 0` with values in a space `V` and with further unknowns `w` in a space `W`, both of
finite dimension, may make an isomorphism of it.  If `D` is almost complex linear and `W` and `V`
are complex vector spaces, the isomorphism has a sign.  It only depends on the restriction of `l` to
the kernel of `D`, and on the orientations of `W` and `V`.

## Main definition

* `FurtherProofs.PropertyP.border D l m`: the operator `D` with the conditions `l` and `m`.

## Main results

* `FurtherProofs.PropertyP.isInvertible_border_iff`: when it is an isomorphism.
* `FurtherProofs.PropertyP.complexSign_border_congr`: the sign only depends on the kernel.
* `FurtherProofs.PropertyP.complexSign_border_comp`: changes of the conditions.
* `FurtherProofs.PropertyP.complexSign_border_comp_right`: changes of the unknowns.
-/

open Set

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m : W →L[ℝ] V}

/-- The operator `D` with the conditions `l x + m w` for `x` and for further unknowns `w`. -/
noncomputable def border (D : E →L[ℝ] F) (l : E →L[ℝ] V) (m : W →L[ℝ] V) : E × W →L[ℝ] F × V :=
  (D ∘L .fst ℝ E W).prod (l.coprod m)

@[simp]
theorem border_apply (D : E →L[ℝ] F) (l : E →L[ℝ] V) (m : W →L[ℝ] V) (x : E × W) :
    border D l m x = (D x.1, l x.1 + m x.2) := rfl

theorem continuous_border : Continuous fun p : (E →L[ℝ] F) × (E →L[ℝ] V) × (W →L[ℝ] V) =>
    border p.1 p.2.1 p.2.2 := by
  have h : ∀ p : (E →L[ℝ] F) × (E →L[ℝ] V) × (W →L[ℝ] V), border p.1 p.2.1 p.2.2 =
      .inl ℝ F V ∘L p.1 ∘L .fst ℝ E W + .inr ℝ F V ∘L (p.2.1 ∘L .fst ℝ E W + p.2.2 ∘L .snd ℝ E W) :=
    fun p => by ext <;> simp
  simp only [h]
  fun_prop

/-- The operator with conditions is an isomorphism if `D` is onto and the conditions are an
isomorphism on its kernel and the further unknowns. -/
theorem isInvertible_border_iff [CompleteSpace E] [CompleteSpace F] [CompleteSpace V]
    [CompleteSpace W] : (border D l m).IsInvertible ↔ Function.Surjective D ∧
      (∀ x w, D x = 0 → l x + m w = 0 → x = 0 ∧ w = 0) ∧ ∀ v, ∃ x w, D x = 0 ∧ l x + m w = v := by
  constructor
  · refine fun h => ⟨fun f => ?_, fun x w hx hw => ?_, fun v => ?_⟩
    · obtain ⟨y, hy⟩ := h.bijective.2 (f, 0)
      exact ⟨y.1, congrArg Prod.fst hy⟩
    · have h1 : (x, w) = (0 : E × W) := h.injective (by simp [hx, hw])
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · obtain ⟨y, hy⟩ := h.bijective.2 (0, v)
      exact ⟨y.1, y.2, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  · rintro ⟨h1, h2, h3⟩
    have hinj : Function.Injective (border D l m) := (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨h4, h5⟩ := h2 x.1 x.2 (congrArg Prod.fst hx) (congrArg Prod.snd hx)
      exact Prod.ext h4 h5
    have hsurj : Function.Surjective (border D l m) := fun y => by
      obtain ⟨x, hx⟩ := h1 y.1
      obtain ⟨x', w, hx', hw⟩ := h3 (y.2 - l x)
      refine ⟨(x + x', w), Prod.ext ?_ ?_⟩
      · simp [hx, hx']
      · simp [add_assoc, hw]
    exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj), rfl⟩

/-- Whether the operator is an isomorphism only depends on the conditions on the kernel. -/
theorem isInvertible_border_congr [CompleteSpace E] [CompleteSpace F] [CompleteSpace V]
    [CompleteSpace W] (h : (border D l m).IsInvertible) (hl : ∀ x, D x = 0 → l' x = l x) :
    (border D l' m).IsInvertible := by
  obtain ⟨h1, h2, h3⟩ := isInvertible_border_iff.1 h
  refine isInvertible_border_iff.2 ⟨h1, fun x w hx hw => h2 x w hx (by rwa [← hl x hx]),
    fun v => ?_⟩
  obtain ⟨x, w, hx, hw⟩ := h3 v
  exact ⟨x, w, hx, by rwa [hl x hx]⟩

private theorem isInvertible_id (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (.id ℝ X : X →L[ℝ] X).IsInvertible := ⟨.refl ℝ X, rfl⟩

section Sign

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : W →L[ℝ] W} {K' : V →L[ℝ] V}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The operator with conditions is almost complex linear if `D` is. -/
theorem IsAlmostComplex.border (h : IsAlmostComplex J J' D) (K : W →L[ℝ] W) (K' : V →L[ℝ] V)
    (l : E →L[ℝ] V) (m : W →L[ℝ] V) :
    IsAlmostComplex (J.prodMap K) (J'.prodMap K') (border D l m) := by
  refine mem_approximable_prod (mem_approximable_coprod ?_ ?_) ?_
  · have h1 : D ∘L J - J' ∘L D ∈ approximable E F := h
    convert h1 using 1
    ext x
    simp
  · exact mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  · exact mem_approximable_of_finiteDimensional _ (.inr inferInstance)

variable [CompleteSpace E] (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  (hK : K ∘L K = -.id ℝ W) (hK' : K' ∘L K' = -.id ℝ V)
include hJ hJ' hK hK'

/-- **The sign only depends on the conditions on the kernel.** -/
theorem complexSign_border_congr [CompleteSpace F] (h : (border D l m).IsInvertible)
    (hD : IsAlmostComplex J J' D) (hl : ∀ x, D x = 0 → l' x = l x) :
    complexSign (J.prodMap K) (J'.prodMap K') (border D l' m) =
      complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  have h1 : Continuous fun t : ℝ => border D (l + t • (l' - l)) m :=
    continuous_border.comp (continuous_const.prodMk ((continuous_const.add
      (continuous_id.smul continuous_const)).prodMk continuous_const))
  have h2 := complexSign_eq_of_isPreconnected (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    isPreconnected_univ h1.continuousOn
    (fun t _ => isInvertible_border_congr h fun x hx => by simp [hl x hx])
    (fun t _ => hD.border K K' _ m) (mem_univ 1) (mem_univ 0)
  simpa using h2

omit [FiniteDimensional ℝ W] [CompleteSpace E] hJ hJ' hK hK' in
/-- The relative sign to the identity is that of the determinant. -/
theorem relSign_id_eq {B : V →L[ℝ] V} (hB : B.IsInvertible) :
    relSign (.id ℝ V) B = SignType.sign (LinearMap.det B.toLinearMap) := by
  have h1 : (.id ℝ V : V →L[ℝ] V).inverse = .id ℝ V := ContinuousLinearMap.inverse_id
  have h2 := detOneAdd_comp (B - .id ℝ V : V →L[ℝ] V).toLinearMap (LinearMap.id (R := ℝ) (M := V))
  rw [LinearMap.comp_id, LinearMap.id_comp, ContinuousLinearMap.toLinearMap_sub] at h2
  rw [relSign, h1, ContinuousLinearMap.id_comp, signOneAdd_of_finiteRank
    (mem_finiteRank_of_finiteDimensional _ (.inl inferInstance)) (by simpa using hB),
    ContinuousLinearMap.toLinearMap_sub, h2]
  congr 3
  ext x
  simp

/-- **Changes of the conditions** multiply the sign by that of their determinant. -/
theorem complexSign_border_comp (h : (border D l m).IsInvertible) (hD : IsAlmostComplex J J' D)
    {B : V →L[ℝ] V} (hB : B.IsInvertible) :
    complexSign (J.prodMap K) (J'.prodMap K') (border D (B ∘L l) (B ∘L m)) =
      complexSign (J.prodMap K) (J'.prodMap K') (border D l m) *
        SignType.sign (LinearMap.det B.toLinearMap) := by
  have h0 : B - .id ℝ V ∈ approximable V V :=
    mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  have h1 : ContinuousLinearMap.prodMap (.id ℝ F) B - .id ℝ (F × V) ∈ approximable _ _ := by
    have h2 := prodMap_mem_approximable (zero_mem (approximable F F)) h0
    convert h2 using 1
    ext <;> simp
  have h2 : border D (B ∘L l) (B ∘L m) = ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m :=
    by ext <;> simp
  have h3 := relSign_comp_right (isInvertible_id _) ((isInvertible_id _).prodMap hB) h1 h
  have h4 := relSign_prodMap (isInvertible_id F) (isInvertible_id F)
    (by rw [sub_self]; exact zero_mem _) (isInvertible_id V) hB h0
  have h5 : (ContinuousLinearMap.id ℝ F).prodMap (.id ℝ V) = .id ℝ (F × V) := by ext <;> simp
  rw [relSign_self, one_mul, relSign_id_eq hB, h5] at h4
  rw [h4, ContinuousLinearMap.id_comp] at h3
  rw [h2, ← complexSign_mul_relSign (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK') h
    (((isInvertible_id _).prodMap hB).comp h) (hD.border K K' l m) ?_, h3]
  have h6 := mem_approximable_comp h1 (border D l m)
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] at h6

/-- **Changes of the further unknowns** multiply the sign by that of their determinant. -/
theorem complexSign_border_comp_right (h : (border D l m).IsInvertible)
    (hD : IsAlmostComplex J J' D) {C : W →L[ℝ] W} (hC : C.IsInvertible) :
    complexSign (J.prodMap K) (J'.prodMap K') (border D l (m ∘L C)) =
      complexSign (J.prodMap K) (J'.prodMap K') (border D l m) *
        SignType.sign (LinearMap.det C.toLinearMap) := by
  have h0 : C - .id ℝ W ∈ approximable W W :=
    mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  have h1 : ContinuousLinearMap.prodMap (.id ℝ E) C - .id ℝ (E × W) ∈ approximable _ _ := by
    have h2 := prodMap_mem_approximable (zero_mem (approximable E E)) h0
    convert h2 using 1
    ext <;> simp
  have h2 : border D l (m ∘L C) = border D l m ∘L ContinuousLinearMap.prodMap (.id ℝ E) C := by
    ext <;> simp
  have h3 := relSign_comp_left h (.id ℝ _) (ContinuousLinearMap.prodMap (.id ℝ E) C)
  have h4 := relSign_prodMap (isInvertible_id E) (isInvertible_id E)
    (by rw [sub_self]; exact zero_mem _) (isInvertible_id W) hC h0
  have h5 : (ContinuousLinearMap.id ℝ E).prodMap (.id ℝ W) = .id ℝ (E × W) := by ext <;> simp
  rw [relSign_self, one_mul, relSign_id_eq hC, h5] at h4
  rw [h4, ContinuousLinearMap.comp_id] at h3
  rw [h2, ← complexSign_mul_relSign (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK') h
    (h.comp ((isInvertible_id _).prodMap hC)) (hD.border K K' l m) ?_, h3]
  have h6 := comp_mem_approximable (border D l m) h1
  rwa [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at h6

end Sign

end FurtherProofs.PropertyP
