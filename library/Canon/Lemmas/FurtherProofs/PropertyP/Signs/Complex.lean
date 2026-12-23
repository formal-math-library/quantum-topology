/-
The sign of an invertible operator which is complex linear up to a compact operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.ComplexPart
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# The sign of an almost complex linear operator

Let `J` and `J'` be complex structures on real Banach spaces `E` and `F`.  An operator `T` from `E`
to `F` is almost complex linear if `T J - J' T` is a limit of operators of finite rank, for
instance compact between Hilbert spaces.  If `T` is invertible, it differs by such a limit from a
complex linear isomorphism, and its relative sign to it does not depend on the choice.

## Main definitions and results

* `FurtherProofs.PropertyP.IsAlmostComplex J J' T`: the operator is almost complex linear.
* `FurtherProofs.PropertyP.complexSign J J' T`: the sign of an invertible such operator.
* `FurtherProofs.PropertyP.complexSign_mul_relSign`: its change with the operator.
* `FurtherProofs.PropertyP.eventually_complexSign_eq`,
  `FurtherProofs.PropertyP.complexSign_eq_of_norm_lt`: it is locally constant.
* `FurtherProofs.PropertyP.complexSign_comp`: complex linear isomorphisms of the source and of the
  target do not change it.
* `FurtherProofs.PropertyP.complexSign_prodMap`: it is multiplicative for direct sums.
* `FurtherProofs.PropertyP.complexSign_eq_of_norm_comp_sub_lt`: operators which complex linear
  isomorphisms carry to each other up to a small error have the same sign.
-/

open Filter Topology Set

namespace FurtherProofs.PropertyP

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {S T P : E →L[ℝ] F}

/-- The operator `T` respects the complex structures `J` and `J'` up to a limit of operators of
finite rank. -/
def IsAlmostComplex (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : E →L[ℝ] F) : Prop :=
  T ∘L J - J' ∘L T ∈ approximable E F

/-- The operator `P` is an isomorphism of complex vector spaces. -/
structure IsComplexIso (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (P : E →L[ℝ] F) : Prop where
  isInvertible : P.IsInvertible
  comm : P ∘L J = J' ∘L P

open scoped Classical in
/-- The sign of an invertible almost complex linear operator `T`: its relative sign to any complex
linear isomorphism that differs from `T` by a limit of operators of finite rank. -/
noncomputable def complexSign (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : E →L[ℝ] F) : ℤ :=
  if h : ∃ P, IsComplexIso J J' P ∧ T - P ∈ approximable E F then relSign h.choose T else 0

theorem IsComplexIso.isAlmostComplex (hP : IsComplexIso J J' P) : IsAlmostComplex J J' P := by
  rw [IsAlmostComplex, hP.comm, sub_self]
  exact zero_mem _

theorem IsAlmostComplex.of_sub_mem (hS : IsAlmostComplex J J' S) (h : T - S ∈ approximable E F) :
    IsAlmostComplex J J' T := by
  have h1 : T ∘L J - J' ∘L T = (S ∘L J - J' ∘L S) + ((T - S) ∘L J - J' ∘L (T - S)) := by
    ext x
    simp
    abel
  rw [IsAlmostComplex, h1]
  exact add_mem hS (sub_mem (mem_approximable_comp h J) (comp_mem_approximable J' h))

theorem convex_setOf_isAlmostComplex (J : E →L[ℝ] E) (J' : F →L[ℝ] F) :
    Convex ℝ {T : E →L[ℝ] F | IsAlmostComplex J J' T} := fun S hS T hT a b _ _ _ => by
  have h1 : (a • S + b • T) ∘L J - J' ∘L (a • S + b • T) =
      a • (S ∘L J - J' ∘L S) + b • (T ∘L J - J' ∘L T) := by
    ext x
    simp
    module
  change (a • S + b • T) ∘L J - J' ∘L (a • S + b • T) ∈ approximable E F
  rw [h1]
  exact add_mem (Submodule.smul_mem _ _ hS) (Submodule.smul_mem _ _ hT)

theorem complexSign_eq_relSign (hJ : J ∘L J = -.id ℝ E) (hP : IsComplexIso J J' P)
    (hT : T.IsInvertible) (h : T - P ∈ approximable E F) : complexSign J J' T = relSign P T := by
  have hex : ∃ P, IsComplexIso J J' P ∧ T - P ∈ approximable E F := ⟨P, hP, h⟩
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have h3 : hex.choose - P ∈ approximable E F := by simpa using sub_mem h h2
  rw [complexSign, dif_pos hex, ← relSign_mul_relSign hP.isInvertible h1.isInvertible hT h3 h2,
    relSign_eq_one_of_complex hJ hP.isInvertible h1.isInvertible h3 hP.comm h1.comm, one_mul]

theorem complexSign_of_isComplexIso (hJ : J ∘L J = -.id ℝ E) (hP : IsComplexIso J J' P) :
    complexSign J J' P = 1 := by
  rw [complexSign_eq_relSign hJ hP hP.isInvertible (by simp), relSign_self]

section

variable [CompleteSpace E] (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
include hJ hJ'

theorem IsAlmostComplex.exists_isComplexIso (hT : T.IsInvertible) (h : IsAlmostComplex J J' T) :
    ∃ P, IsComplexIso J J' P ∧ T - P ∈ approximable E F := by
  obtain ⟨P, h1, h2, h3⟩ := exists_isInvertible_comm hJ hJ' hT h
  exact ⟨P, ⟨h1, h2⟩, h3⟩

theorem complexSign_eq_one_or (hT : T.IsInvertible) (h : IsAlmostComplex J J' T) :
    complexSign J J' T = 1 ∨ complexSign J J' T = -1 := by
  obtain ⟨P, hP, hPT⟩ := h.exists_isComplexIso hJ hJ' hT
  rw [complexSign_eq_relSign hJ hP hT hPT]
  exact relSign_eq_one_or hP.isInvertible hT hPT

/-- The change of the sign with the operator. -/
theorem complexSign_mul_relSign (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : IsAlmostComplex J J' S) (hST : T - S ∈ approximable E F) :
    complexSign J J' S * relSign S T = complexSign J J' T := by
  obtain ⟨P, hP, hPS⟩ := h.exists_isComplexIso hJ hJ' hS
  have hPT : T - P ∈ approximable E F := by simpa using add_mem hST hPS
  rw [complexSign_eq_relSign hJ hP hS hPS, complexSign_eq_relSign hJ hP hT hPT,
    relSign_mul_relSign hP.isInvertible hS hT hPS hST]

/-- The sign is locally constant. -/
theorem eventually_complexSign_eq (hT : T.IsInvertible) (h : IsAlmostComplex J J' T) :
    ∀ᶠ S in 𝓝 T, IsAlmostComplex J J' S → complexSign J J' S = complexSign J J' T := by
  obtain ⟨P, hP, hPT⟩ := h.exists_isComplexIso hJ hJ' hT
  -- the complex linear part of the reference, carried along
  set φ : (E →L[ℝ] F) → E →L[ℝ] F := fun S => complexPart J J' (S - (T - P)) with hφ
  have hφT : φ T = P := by
    simp only [hφ, sub_sub_cancel]
    exact complexPart_eq_self hJ' hP.comm
  have hφc : Continuous φ := by
    simp only [hφ, complexPart]
    fun_prop
  have hinv : ∀ᶠ S in 𝓝 T, (φ S).IsInvertible :=
    hφc.continuousAt.eventually (hφT.symm ▸ hP.isInvertible.eventually_nhds)
  have hpair : Tendsto (fun S => (φ S, S)) (𝓝 T) (𝓝 (P, T)) := by
    simpa [hφT] using (hφc.prodMk continuous_id).tendsto T
  filter_upwards [hinv, hpair.eventually (eventually_relSign_eq hP.isInvertible hT hPT),
    hT.eventually_nhds] with S hS h1 hS' h2
  have h3 : S - φ S ∈ approximable E F := by
    have h4 : IsAlmostComplex J J' (S - (T - P)) := h2.of_sub_mem (by simpa using neg_mem hPT)
    have h5 : S - φ S = (S - (T - P) - complexPart J J' (S - (T - P))) + (T - P) := by
      simp only [hφ]
      abel
    exact h5 ▸ add_mem (sub_complexPart_mem hJ' h4) hPT
  rw [complexSign_eq_relSign hJ hP hT hPT, complexSign_eq_relSign hJ
    ⟨hS, complexPart_comp hJ hJ' _⟩ hS' h3, h1 h3]

/-- The sign is constant along connected families of invertible operators. -/
theorem complexSign_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {T : X → E →L[ℝ] F} (hT : ContinuousOn T s)
    (hinv : ∀ x ∈ s, (T x).IsInvertible) (h : ∀ x ∈ s, IsAlmostComplex J J' (T x)) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : complexSign J J' (T x) = complexSign J J' (T y) := by
  refine hs.constant (f := fun x => complexSign J J' (T x)) (fun z hz => ?_) hx hy
  refine (tendsto_const_nhds (x := complexSign J J' (T z))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (hT z hz).eventually (eventually_complexSign_eq hJ hJ' (hinv z hz) (h z hz))] with w hw hw'
  exact (hw' (h w hw)).symm

/-- Operators near an invertible operator have the same sign. -/
theorem complexSign_eq_of_norm_lt (hT : T.IsInvertible) (h : IsAlmostComplex J J' T)
    (hS : IsAlmostComplex J J' S) {c : ℝ} (hc : ∀ x, c * ‖x‖ ≤ ‖T x‖) (hST : ‖S - T‖ < c) :
    complexSign J J' S = complexSign J J' T :=
  complexSign_eq_of_isPreconnected hJ hJ'
    ((convex_ball T c).inter (convex_setOf_isAlmostComplex J J')).isPreconnected continuousOn_id
    (fun _ hR => isInvertible_of_norm_sub_lt hT hc (mem_ball_iff_norm.1 hR.1)) (fun _ hR => hR.2)
    ⟨mem_ball_iff_norm.2 hST, hS⟩ ⟨Metric.mem_ball_self ((norm_nonneg _).trans_lt hST), h⟩

end

variable {J₂ : G →L[ℝ] G} {J₂' : H →L[ℝ] H}

theorem IsComplexIso.comp {B : F →L[ℝ] G} (hB : IsComplexIso J' J₂ B) (hP : IsComplexIso J J' P) :
    IsComplexIso J J₂ (B ∘L P) :=
  ⟨hB.isInvertible.comp hP.isInvertible, by
    rw [ContinuousLinearMap.comp_assoc, hP.comm, ← ContinuousLinearMap.comp_assoc, hB.comm,
      ContinuousLinearMap.comp_assoc]⟩

theorem IsComplexIso.inverse (hP : IsComplexIso J J' P) : IsComplexIso J' J P.inverse := by
  refine ⟨hP.isInvertible.inverse, ?_⟩
  ext y
  have h1 := DFunLike.congr_fun hP.comm (P.inverse y)
  simp only [ContinuousLinearMap.comp_apply, hP.isInvertible.self_apply_inverse] at h1
  simp [← h1, hP.isInvertible]

theorem IsAlmostComplex.prodMap (h : IsAlmostComplex J J' T) {T' : G →L[ℝ] H}
    (h' : IsAlmostComplex J₂ J₂' T') :
    IsAlmostComplex (J.prodMap J₂) (J'.prodMap J₂') (T.prodMap T') := by
  have h1 : T.prodMap T' ∘L J.prodMap J₂ - J'.prodMap J₂' ∘L T.prodMap T' =
      (T ∘L J - J' ∘L T).prodMap (T' ∘L J₂ - J₂' ∘L T') := by
    ext <;> simp
  rw [IsAlmostComplex, h1]
  exact prodMap_mem_approximable h h'

theorem IsComplexIso.prodMap (hP : IsComplexIso J J' P) {P' : G →L[ℝ] H}
    (hP' : IsComplexIso J₂ J₂' P') :
    IsComplexIso (J.prodMap J₂) (J'.prodMap J₂') (P.prodMap P') := by
  refine ⟨hP.isInvertible.prodMap hP'.isInvertible, ?_⟩
  ext x
  · simpa using DFunLike.congr_fun hP.comm x
  · simp
  · simp
  · simpa using DFunLike.congr_fun hP'.comm x

theorem prodMap_comp_self (hJ : J ∘L J = -.id ℝ E) (hJ₂ : J₂ ∘L J₂ = -.id ℝ G) :
    J.prodMap J₂ ∘L J.prodMap J₂ = -.id ℝ (E × G) := by
  ext x
  · simpa using DFunLike.congr_fun hJ x
  · simp
  · simp
  · simpa using DFunLike.congr_fun hJ₂ x

/-- The sign is multiplicative for direct sums. -/
theorem complexSign_prodMap [CompleteSpace E] [CompleteSpace G] (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hJ₂ : J₂ ∘L J₂ = -.id ℝ G) (hJ₂' : J₂' ∘L J₂' = -.id ℝ H)
    (hT : T.IsInvertible) (h : IsAlmostComplex J J' T) {T' : G →L[ℝ] H} (hT' : T'.IsInvertible)
    (h' : IsAlmostComplex J₂ J₂' T') :
    complexSign (J.prodMap J₂) (J'.prodMap J₂') (T.prodMap T') =
      complexSign J J' T * complexSign J₂ J₂' T' := by
  obtain ⟨P, hP, hPT⟩ := h.exists_isComplexIso hJ hJ' hT
  obtain ⟨P', hP', hPT'⟩ := h'.exists_isComplexIso hJ₂ hJ₂' hT'
  have h2 : T.prodMap T' - P.prodMap P' = (T - P).prodMap (T' - P') := by
    ext <;> simp
  rw [complexSign_eq_relSign hJ hP hT hPT, complexSign_eq_relSign hJ₂ hP' hT' hPT',
    complexSign_eq_relSign (prodMap_comp_self hJ hJ₂) (hP.prodMap hP') (hT.prodMap hT')
      (h2 ▸ prodMap_mem_approximable hPT hPT'),
    relSign_prodMap hP.isInvertible hT hPT hP'.isInvertible hT' hPT']

/-- Complex linear isomorphisms of the target and of the source do not change the sign. -/
theorem complexSign_comp [CompleteSpace E] (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    {B : F →L[ℝ] H} (hB : IsComplexIso J' J₂' B) {C : G →L[ℝ] E} (hC : IsComplexIso J₂ J C)
    (hT : T.IsInvertible) (h : IsAlmostComplex J J' T) :
    complexSign J₂ J₂' (B ∘L T ∘L C) = complexSign J J' T := by
  obtain ⟨P, hP, hPT⟩ := h.exists_isComplexIso hJ hJ' hT
  have hJ₂ : J₂ ∘L J₂ = -.id ℝ G := by
    ext x
    refine hC.isInvertible.injective ?_
    have h1 := DFunLike.congr_fun hC.comm
    simp only [ContinuousLinearMap.comp_apply] at h1
    have h2 := DFunLike.congr_fun hJ (C x)
    simp only [ContinuousLinearMap.comp_apply] at h2
    simp [h1, h2]
  have h1 : B ∘L T ∘L C - B ∘L P ∘L C = B ∘L (T - P) ∘L C := by
    ext x
    simp
  rw [complexSign_eq_relSign hJ hP hT hPT, complexSign_eq_relSign hJ₂ (hB.comp (hP.comp hC))
    (hB.isInvertible.comp (hT.comp hC.isInvertible))
    (h1 ▸ comp_mem_approximable B (mem_approximable_comp hPT C)),
    relSign_comp_left hB.isInvertible, relSign_comp_right hP.isInvertible hT hPT hC.isInvertible]

theorem isComplexIso_id (J : E →L[ℝ] E) : IsComplexIso J J (.id ℝ E) :=
  ⟨⟨.refl ℝ E, rfl⟩, by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]⟩

theorem IsAlmostComplex.comp_left {B : F →L[ℝ] H} (hB : B ∘L J' = J₂' ∘L B)
    (h : IsAlmostComplex J J' T) : IsAlmostComplex J J₂' (B ∘L T) := by
  have h1 : (B ∘L T) ∘L J - J₂' ∘L B ∘L T = B ∘L (T ∘L J - J' ∘L T) := by
    rw [← ContinuousLinearMap.comp_assoc J₂', ← hB, ContinuousLinearMap.comp_sub]
    rfl
  rw [IsAlmostComplex, h1]
  exact comp_mem_approximable B h

theorem IsAlmostComplex.comp_right {C : G →L[ℝ] E} (hC : C ∘L J₂ = J ∘L C)
    (h : IsAlmostComplex J J' T) : IsAlmostComplex J₂ J' (T ∘L C) := by
  have h1 : (T ∘L C) ∘L J₂ - J' ∘L T ∘L C = (T ∘L J - J' ∘L T) ∘L C := by
    rw [ContinuousLinearMap.comp_assoc, hC, ContinuousLinearMap.sub_comp]
    rfl
  rw [IsAlmostComplex, h1]
  exact mem_approximable_comp h C

/-- **Exchange.**  If complex linear isomorphisms of the sources and of the targets carry `T` to
`T'` up to an operator whose norm is smaller than the lower bound of `T`, the signs agree. -/
theorem complexSign_eq_of_norm_comp_sub_lt [CompleteSpace E] [CompleteSpace G]
    (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) (hJ₂ : J₂ ∘L J₂ = -.id ℝ G)
    (hJ₂' : J₂' ∘L J₂' = -.id ℝ H) {C : E →L[ℝ] G} (hC : IsComplexIso J J₂ C) {B : F →L[ℝ] H}
    (hB : IsComplexIso J' J₂' B) (hT : T.IsInvertible) (h : IsAlmostComplex J J' T)
    {T' : G →L[ℝ] H} (hT' : T'.IsInvertible) (h' : IsAlmostComplex J₂ J₂' T') {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ≤ ‖B (T x)‖) (hlt : ‖T' ∘L C - B ∘L T‖ < c) :
    complexSign J₂ J₂' T' = complexSign J J' T := by
  have h1 := complexSign_comp hJ₂ hJ₂' (isComplexIso_id J₂') hC hT' h'
  have h2 := complexSign_comp hJ hJ' hB (isComplexIso_id J) hT h
  rw [ContinuousLinearMap.id_comp] at h1
  rw [ContinuousLinearMap.comp_id] at h2
  rw [← h1, ← h2]
  exact complexSign_eq_of_norm_lt hJ hJ₂' (hB.isInvertible.comp hT) (h.comp_left hB.comm)
    (h'.comp_right hC.comm) hc hlt

end FurtherProofs.PropertyP
