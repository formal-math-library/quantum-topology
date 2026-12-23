/-
Framings of linear maps by lists of vectors and forms.
-/
import Canon.Lemmas.InstantonFloer.Framing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spanning lists

A border without a matrix frames a linear map when its vectors are independent and span the
cokernel, and its forms are coordinates of the space of unknowns that the map sends into the span of
the vectors.

## Main definitions

* `KnotContact.IsSpanning`: independent vectors that span the cokernel of a map.
* `KnotContact.preimageSpan`: the unknowns that a map sends into the span of given vectors.

## Main results

* `KnotContact.isFraming_iff_isSpanning`: framings by lists.
* `KnotContact.IsSpanning.exists_isFraming`: a spanning list is framed by forms.
* `KnotContact.exists_mulVec`, `KnotContact.isFraming_of_mulVec`: the forms of the framings by given
  vectors are the invertible combinations of each other.
-/

open Module Set SingularInstanton

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Submodule ℝ (U → ℝ)} {D : U → T} {m n : ℕ}
  {ψ : Fin m → T} {Q Q' : U → Fin n → ℝ}

/-- The map `D` on combinations. -/
theorem map_combination (hD : IsLinearMap ℝ fun u : U0 => D u) {k : ℕ} {v : Fin k → U}
    (hv : ∀ j, v j ∈ U0) (c : Fin k → ℝ) : D (∑ j, c j • v j) = ∑ j, c j • D (v j) := by
  have h := map_sum (IsLinearMap.mk' _ hD) (fun j => c j • (⟨v j, hv j⟩ : U0)) Finset.univ
  simp only [IsLinearMap.mk'_apply, hD.map_smul] at h
  rw [← h]
  simp

/-- The vectors `ψ` are independent and span the cokernel of the map `D`. -/
structure IsSpanning (D : U → T) (U0 : Submodule ℝ U) (T0 : Submodule ℝ T) (ψ : Fin m → T) :
    Prop where
  mem : ∀ j, ψ j ∈ T0
  exists_eq : ∀ f ∈ T0, ∃ u ∈ U0, ∃ p : Fin m → ℝ, D u + ∑ j, p j • ψ j = f
  eq_zero : ∀ p : Fin m → ℝ, ∑ j, p j • ψ j = 0 → p = 0

/-- The unknowns that are sent to combinations of the vectors `ψ`. -/
def preimageSpan (hD : IsLinearMap ℝ fun u : U0 => D u) (ψ : Fin m → T) : Submodule ℝ U :=
  ((Submodule.span ℝ (range ψ)).comap (IsLinearMap.mk' _ hD)).map U0.subtype

/-- Membership in the preimage of the span. -/
theorem mem_preimageSpan (hD : IsLinearMap ℝ fun u : U0 => D u) {u : U} :
    u ∈ preimageSpan hD ψ ↔ u ∈ U0 ∧ ∃ p : Fin m → ℝ, D u + ∑ j, p j • ψ j = 0 := by
  simp only [preimageSpan, Submodule.mem_map, Submodule.mem_comap,
    Submodule.mem_span_range_iff_exists_fun, IsLinearMap.mk'_apply, Submodule.subtype_apply,
    Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hu, p, hp⟩
    exact ⟨hu, -p, by simp [hp]⟩
  · rintro ⟨hu, p, hp⟩
    exact ⟨hu, -p, by simp [eq_neg_of_add_eq_zero_left hp]⟩

/-- Lists of linear forms are linear. -/
theorem isLinearMap_forms (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q) (hQ : ∀ i, (fun u => Q u i) ∈ Q0) :
    IsLinearMap ℝ Q :=
  ⟨fun u v => funext fun i => (hQ0 _ (hQ i)).map_add u v,
    fun c u => funext fun i => (hQ0 _ (hQ i)).map_smul c u⟩

/-- **Framings by lists.** -/
theorem isFraming_iff_isSpanning (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q) (hQ : ∀ i, (fun u => Q u i) ∈ Q0) :
    Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0 ↔
      IsSpanning D U0 T0 ψ ∧ ∀ y, ∃! u, u ∈ preimageSpan hD ψ ∧ Q u = y := by
  have hl := isLinearMap_forms hQ0 hQ
  have hD0 : D 0 = 0 := hD.map_zero
  have hDadd {u v : U} (hu : u ∈ U0) (hv : v ∈ U0) : D (u + v) = D u + D v :=
    hD.map_add ⟨u, hu⟩ ⟨v, hv⟩
  have hDsub {u v : U} (hu : u ∈ U0) (hv : v ∈ U0) : D (u - v) = D u - D v :=
    hD.map_sub ⟨u, hu⟩ ⟨v, hv⟩
  have key (u : U) (p : Fin m → ℝ) (f : T) (y : Fin n → ℝ) :
      Border.extend D ψ Q 0 (u, p) = (f, y) ↔ D u + ∑ j, p j • ψ j = f ∧ Q u = y := by
    simp [Border.extend, Prod.ext_iff]
  constructor
  · rintro ⟨h1, -, -, -, h2⟩
    refine ⟨⟨h1, fun f hf => ?_, fun p hp => ?_⟩, fun y => ?_⟩
    · obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, -⟩ := h2 f hf 0
      exact ⟨u, hu, p, ((key _ _ _ _).1 hup).1⟩
    · have h3 := (h2 0 T0.zero_mem 0).unique (y₁ := (0, p)) (y₂ := (0, 0))
        ⟨U0.zero_mem, (key _ _ _ _).2 ⟨by rw [hD0, hp, add_zero], hl.map_zero⟩⟩
        ⟨U0.zero_mem, (key _ _ _ _).2 ⟨by simp [hD0], hl.map_zero⟩⟩
      exact congrArg Prod.snd h3
    · obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, huniq⟩ := h2 0 T0.zero_mem y
      have h3 := (key _ _ _ _).1 hup
      refine ⟨u, ⟨(mem_preimageSpan hD).2 ⟨hu, p, h3.1⟩, h3.2⟩, fun v ⟨hv, hvy⟩ => ?_⟩
      obtain ⟨hv, p', hp'⟩ := (mem_preimageSpan hD).1 hv
      exact congrArg Prod.fst (huniq (v, p') ⟨hv, (key _ _ _ _).2 ⟨hp', hvy⟩⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1.mem, hQ, fun u _ v _ => hl.map_add u v, fun c u _ => hl.map_smul c u,
      fun f hf y => ?_⟩
    obtain ⟨u, hu, p, hup⟩ := h1.exists_eq f hf
    obtain ⟨k, ⟨hk, hky⟩, -⟩ := h2 (y - Q u)
    obtain ⟨hk, p', hp'⟩ := (mem_preimageSpan hD).1 hk
    refine ⟨(u + k, p + p'), ⟨U0.add_mem hu hk, (key _ _ _ _).2 ⟨?_, ?_⟩⟩,
      fun ⟨v, r⟩ ⟨hv, hvr⟩ => ?_⟩
    · simp only [hDadd hu hk, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [add_add_add_comm, hup, hp', add_zero]
    · rw [hl.map_add, hky, add_sub_cancel]
    · obtain ⟨h3, h4⟩ := (key _ _ _ _).1 hvr
      have h5 : D (v - (u + k)) + ∑ j, (r - (p + p')) j • ψ j = 0 := by
        simp only [hDsub hv (U0.add_mem hu hk), hDadd hu hk, Pi.add_apply, Pi.sub_apply, sub_smul,
          add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [sub_add_sub_comm, h3, add_add_add_comm, hup, hp', add_zero, sub_self]
      have h6 := (h2 0).unique ⟨(mem_preimageSpan hD).2
        ⟨U0.sub_mem hv (U0.add_mem hu hk), _, h5⟩, by
          rw [hl.map_sub, hl.map_add, hky, h4, add_sub_cancel, sub_self]⟩
        ⟨Submodule.zero_mem _, hl.map_zero⟩
      rw [h6, hD0, zero_add] at h5
      exact Prod.ext (sub_eq_zero.1 h6) (sub_eq_zero.1 (h1.eq_zero _ h5))

/-- A framed map has finite preimages of spaces of finite dimension. -/
theorem finiteDimensional_comap (hD : IsLinearMap ℝ fun u : U0 => D u) {b : Border U T}
    {Q1 : Set (U → ℝ)} (hb : b.IsFraming D U0 T0 Q1) (S : Submodule ℝ T) [FiniteDimensional ℝ S]
    {V : Submodule ℝ U} (hV : V ≤ U0) :
    FiniteDimensional ℝ (S.comap (IsLinearMap.mk' _ hD ∘ₗ Submodule.inclusion hV)) := by
  obtain ⟨-, -, hadd, hsmul, hsol⟩ := hb
  let f : S.comap (IsLinearMap.mk' _ hD ∘ₗ Submodule.inclusion hV) →ₗ[ℝ] S × (Fin b.n → ℝ) :=
    { toFun := fun u => (⟨D u, u.2⟩, b.Q u)
      map_add' := fun u v => Prod.ext (Subtype.ext (hD.map_add ⟨u, hV u.1.2⟩ ⟨v, hV v.1.2⟩))
        (hadd _ (hV u.1.2) _ (hV v.1.2))
      map_smul' := fun c u => Prod.ext (Subtype.ext (hD.map_smul c ⟨u, hV u.1.2⟩))
        (hsmul c _ (hV u.1.2)) }
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).2 fun u hu => ?_)
  have hD0 : D 0 = 0 := hD.map_zero
  have hQ0 : b.Q 0 = 0 := congrArg Prod.snd f.map_zero
  have hu1 : D u = 0 := congrArg (fun x : S × (Fin b.n → ℝ) => (x.1 : T)) hu
  have hu2 : b.Q u = 0 := congrArg Prod.snd hu
  have h1 := (hsol 0 T0.zero_mem 0).unique (y₁ := ((u : U), 0)) (y₂ := (0, 0))
    ⟨hV u.1.2, Prod.ext (by simp [Border.extend, hu1]) (by simp [Border.extend, hu2])⟩
    ⟨U0.zero_mem, Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend, hQ0])⟩
  exact Subtype.ext (Subtype.ext (congrArg Prod.fst h1))

/-- A framed map sends a space of finite dimension into the span of given vectors. -/
theorem finiteDimensional_preimageSpan (hD : IsLinearMap ℝ fun u : U0 => D u) {b : Border U T}
    {Q1 : Set (U → ℝ)} (hb : b.IsFraming D U0 T0 Q1) (ψ : Fin m → T) :
    FiniteDimensional ℝ (preimageSpan hD ψ) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range ψ)
  have : FiniteDimensional ℝ ((Submodule.span ℝ (range ψ)).comap (IsLinearMap.mk' _ hD)) :=
    finiteDimensional_comap hD hb (Submodule.span ℝ (range ψ)) le_rfl
  exact Module.Finite.map _ U0.subtype

/-- Other forms that are an invertible combination of the given ones on the kernel. -/
theorem isFraming_of_mulVec (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q) (hQ' : ∀ i, (fun u => Q' u i) ∈ Q0)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) (hAQ : ∀ u ∈ preimageSpan hD ψ, Q' u = A.mulVec (Q u)) :
    Border.IsFraming (⟨m, n, ψ, Q', 0⟩ : Border U T) D U0 T0 Q0 := by
  have hQ : ∀ i, (fun u => Q u i) ∈ Q0 := h.2.1
  obtain ⟨h1, h2⟩ := (isFraming_iff_isSpanning hD hQ0 hQ).1 h
  refine (isFraming_iff_isSpanning hD hQ0 hQ').2 ⟨h1, fun y => ?_⟩
  have hinv : A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
    ⟨Matrix.mul_nonsing_inv _ hA.isUnit, Matrix.nonsing_inv_mul _ hA.isUnit⟩
  obtain ⟨u, ⟨hu, huy⟩, huniq⟩ := h2 (A⁻¹.mulVec y)
  refine ⟨u, ⟨hu, by rw [hAQ u hu, huy, Matrix.mulVec_mulVec, hinv.1, Matrix.one_mulVec]⟩,
    fun v ⟨hv, hvy⟩ => huniq v ⟨hv, ?_⟩⟩
  rw [← hvy, hAQ v hv, Matrix.mulVec_mulVec, hinv.2, Matrix.one_mulVec]

/-- The forms of two framings by the same vectors are invertible combinations of each other on the
kernel. -/
theorem exists_mulVec (hD : IsLinearMap ℝ fun u : U0 => D u) (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
    (h' : Border.IsFraming (⟨m, n, ψ, Q', 0⟩ : Border U T) D U0 T0 Q0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧ ∀ u ∈ preimageSpan hD ψ, Q' u = A.mulVec (Q u) := by
  have key {Q Q' : U → Fin n → ℝ}
      (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
      (h' : Border.IsFraming (⟨m, n, ψ, Q', 0⟩ : Border U T) D U0 T0 Q0) :
      ∃ A : Matrix (Fin n) (Fin n) ℝ, ∀ u ∈ preimageSpan hD ψ, Q' u = A.mulVec (Q u) := by
    have hQ : ∀ i, (fun u => Q u i) ∈ Q0 := h.2.1
    have hl := isLinearMap_forms hQ0 hQ
    have hl' := isLinearMap_forms (Q := Q') hQ0 h'.2.1
    have h0 := ((isFraming_iff_isSpanning hD hQ0 hQ).1 h).2
    choose k hk hk' using h0
    refine ⟨.of fun i j => Q' (k (Pi.single j 1)) i, fun u hu => ?_⟩
    have h1 : u = ∑ j, Q u j • k (Pi.single j 1) := by
      refine (((isFraming_iff_isSpanning hD hQ0 hQ).1 h).2 (Q u)).unique ⟨hu, rfl⟩
        ⟨Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hk _).1, ?_⟩
      have h2 := map_sum (IsLinearMap.mk' _ hl) (fun j => Q u j • k (Pi.single j 1)) Finset.univ
      simp only [IsLinearMap.mk'_apply, hl.map_smul, (hk _).2] at h2
      rw [h2]
      exact (pi_eq_sum_univ' (Q u)).symm
    have h2 := map_sum (IsLinearMap.mk' _ hl') (fun j => Q u j • k (Pi.single j 1)) Finset.univ
    simp only [IsLinearMap.mk'_apply, hl'.map_smul, ← h1] at h2
    rw [h2]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨A, hA⟩ := key h h'
  obtain ⟨A', hA'⟩ := key h' h
  refine ⟨A, fun h0 => ?_, hA⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hQ : ∀ i, (fun u => Q u i) ∈ Q0 := h.2.1
  obtain ⟨u, ⟨hu, huv⟩, -⟩ := ((isFraming_iff_isSpanning hD hQ0 hQ).1 h).2 v
  refine hv ?_
  rw [← huv, hA' u hu, hA u hu, huv, hv0, Matrix.mulVec_zero]

/-- Forms that separate the elements of a space of finite dimension contain all its forms. -/
theorem exists_form_eq {K : Submodule ℝ U} [FiniteDimensional ℝ K]
    (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q) (hsep : ∀ u ∈ K, (∀ q ∈ Q0, q u = 0) → u = 0)
    (φ : Dual ℝ K) : ∃ q ∈ Q0, ∀ k : K, q k = φ k := by
  let S : Submodule ℝ (Dual ℝ K) :=
    { carrier := {φ | ∃ q ∈ Q0, ∀ k : K, q k = φ k}
      add_mem' := fun ⟨q, hq, h⟩ ⟨q', hq', h'⟩ => ⟨_, Q0.add_mem hq hq', fun k => by simp [h, h']⟩
      zero_mem' := ⟨0, Q0.zero_mem, fun k => rfl⟩
      smul_mem' := fun c _ ⟨q, hq, h⟩ => ⟨_, Q0.smul_mem c hq, fun k => by simp [h]⟩ }
  suffices h : S = ⊤ by
    have h1 : φ ∈ S := h ▸ Submodule.mem_top
    exact h1
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)]
  suffices h : S.dualCoannihilator = ⊥ by simp [h]
  rw [Submodule.eq_bot_iff]
  intro k hk
  rw [Submodule.mem_dualCoannihilator] at hk
  exact Subtype.ext (hsep k k.2 fun q hq => hk ((IsLinearMap.mk' q (hQ0 q hq)).comp K.subtype)
    ⟨q, hq, fun _ => rfl⟩)

/-- **A spanning list is framed by forms** that separate the unknowns. -/
theorem IsSpanning.exists_isFraming (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : IsSpanning D U0 T0 ψ) (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q)
    (hsep : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0) [FiniteDimensional ℝ (preimageSpan hD ψ)] :
    ∃ (n : ℕ) (Q : U → Fin n → ℝ),
      Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0 := by
  let β := finBasis ℝ (preimageSpan hD ψ)
  choose q hq hqβ using fun i => exists_form_eq hQ0
    (fun u hu => hsep u ((mem_preimageSpan hD).1 hu).1) (β.coord i)
  refine ⟨_, fun u i => q i u, (isFraming_iff_isSpanning hD hQ0 hq).2 ⟨h, fun y =>
    ⟨β.equivFun.symm y, ⟨Subtype.mem _, funext fun i => (hqβ i _).trans ?_⟩,
      fun v ⟨hv, hvy⟩ => ?_⟩⟩⟩
  · exact congrFun (β.equivFun.apply_symm_apply y) i
  rw [← hvy, show (fun i => q i v) = β.equivFun ⟨v, hv⟩ from funext fun i => hqβ i ⟨v, hv⟩,
    LinearEquiv.symm_apply_apply]

/-- Independent unknowns have dual forms. -/
theorem exists_dual_forms {k : ℕ} {v : Fin k → U} (hv : LinearIndependent ℝ v)
    (hvU : ∀ i, v i ∈ U0) (hQ0 : ∀ q ∈ Q0, IsLinearMap ℝ q)
    (hsep : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0) :
    ∃ q : Fin k → U → ℝ, (∀ i, q i ∈ Q0) ∧ ∀ i j, q i (v j) = if i = j then 1 else 0 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range v)
  choose q hq hqv using fun i => exists_form_eq (K := Submodule.span ℝ (range v)) hQ0
    (fun u hu => hsep u (Submodule.span_le.2 (range_subset_iff.2 hvU) hu))
    ((Basis.span hv).coord i)
  refine ⟨q, hq, fun i j => ?_⟩
  have h := hqv i (Basis.span hv j)
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    congrArg Subtype.val (Basis.span_apply hv j)] at h
  exact h.trans (if_congr eq_comm rfl rfl)

/-- In a space of infinite dimension there are vectors on which given forms vanish, with images that
are independent of a space of finite preimage. -/
theorem exists_independent {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X]
    [Module ℝ X] (hV : ¬ FiniteDimensional ℝ V) (L : V →ₗ[ℝ] X) (q : V →ₗ[ℝ] Fin n → ℝ)
    (S : Submodule ℝ X) (hS : FiniteDimensional ℝ (S.comap L)) (k : ℕ) :
    ∃ v : Fin k → V, (∀ i, q (v i) = 0) ∧ ∀ c : Fin k → ℝ, ∑ i, c i • L (v i) ∈ S → c = 0 := by
  let f : q.ker →ₗ[ℝ] X ⧸ S := S.mkQ ∘ₗ L ∘ₗ q.ker.subtype
  have h1 : ¬ FiniteDimensional ℝ f.range := fun h => hV ⟨by
    refine Submodule.fg_of_fg_map_of_fg_inf_ker q ((Submodule.fg_iff_finiteDimensional _).2
      inferInstance) (Submodule.fg_of_fg_map_of_fg_inf_ker (S.mkQ ∘ₗ L) ?_ ?_)
    · rw [top_inf_eq, ← Submodule.range_subtype q.ker, ← LinearMap.range_comp]
      exact (Submodule.fg_iff_finiteDimensional _).2 h
    · rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      exact (Submodule.fg_iff_finiteDimensional _).2
        (Submodule.finiteDimensional_of_le inf_le_right)⟩
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_rank (R := ℝ) (M := f.range) (n := k)
    ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans
      (not_lt.1 fun h => h1 (rank_lt_aleph0_iff.1 h)))
  choose v hv using fun i => (g i).2
  refine ⟨fun i => v i, fun i => (v i).2, fun c hc => funext (Fintype.linearIndependent_iff.1 hg c
    (Subtype.ext ?_))⟩
  have h2 : S.mkQ (∑ i, c i • L (v i)) = 0 := (Submodule.Quotient.mk_eq_zero S).2 hc
  simp only [map_sum, map_smul] at h2
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hv, ZeroMemClass.coe_zero]
  exact h2

end KnotContact

end
