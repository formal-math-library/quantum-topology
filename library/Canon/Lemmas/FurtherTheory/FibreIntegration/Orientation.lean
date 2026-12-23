/-
An oriented sphere fibration has a global angular cochain.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.GysinSequence

/-!
# Global angular cochains of oriented sphere fibrations

If the changes of charts of a sphere atlas fix the class of the fibre then the fibration has a
global angular cochain.  The local ones, the class of the second factor, glue: two of them differ
by a coboundary of the mapping cone of the pull-back, by the Gysin sequence over the intersection.

## Main results

* `FurtherTheory.SphereAtlas.exists_isAngular_of_compatible`: existence.
-/

open AlgebraicTopology Set OpenCochains

noncomputable section

namespace FurtherTheory

/-- A cochain of degree two of a point is a cocycle. -/
theorem singularCoboundary_two_point {P : Type} [TopologicalSpace P] [Subsingleton P]
    (φ : singularCochain P ℤ 2) : singularCoboundary ℤ P ℤ 2 φ = 0 :=
  funext fun σ => by
    rw [singularCoboundary_apply_of_subsingleton, if_pos even_two]
    rfl

namespace SphereAtlas

variable {B E S : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace S]
  {p : C(E, B)} (A : SphereAtlas p S) (w : singularCohomologyB ℤ S ℤ 2)

/-- The changes of charts fix `w`. -/
def IsCompatible : Prop :=
  ∀ i j x (hi : x ∈ A.U i) (hj : x ∈ A.U j), ∃ h : C(S, S),
    A.fibre j ⟨x, hj⟩ = (A.fibre i ⟨x, hi⟩).comp h ∧ singularCohomologyB.map ℤ ℤ 2 h w = w

/-- On the fibres over `V` the cochain is a cocycle of the class `w`. -/
def FibreIs (V : Set B) (φ : singularCochain E ℤ 2) : Prop :=
  ∀ i (x : ↥(A.U i)), x.1 ∈ V →
    ∃ h : singularCochainMap ℤ ℤ 2 (A.fibre i x) φ ∈ singularCocyclesB ℤ S ℤ 2,
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ S ℤ 2) = w

variable {A w}

/-- The second part of a cochain of the mapping cone. -/
abbrev snd (a : (pullCone p).M 3) : singularCochain E ℤ 2 := a.2.1

/-- The condition on fibres over a smaller set. -/
theorem FibreIs.mono {U V : Set B} {φ : singularCochain E ℤ 2} (h : A.FibreIs w V φ)
    (hUV : U ⊆ V) : A.FibreIs w U φ := fun i x hx => h i x (hUV hx)

/-- A fibre cochain of a cochain vanishing over `V` is zero. -/
theorem fibre_eq_zero_of_vanish {V : Set B} {n : ℕ} {φ : singularCochain E ℤ n}
    (hφ : IsVanishingOn φ (p ⁻¹' V)) {i : ℕ} {x : ↥(A.U i)} (hx : x.1 ∈ V) :
    singularCochainMap ℤ ℤ n (A.fibre i x) φ = 0 :=
  funext fun σ => hφ _ fun t => by
    change p (A.fibre i x (SingularSimplex.toMap σ t)) ∈ V
    rw [show ∀ s, p (A.fibre i x s) = x.1 from fun s => A.proj_chart i (x, s)]
    exact hx

/-- A pulled back cochain of degree two restricts to a null class on the fibres. -/
theorem fibre_pullback_classOf (i : ℕ) (x : ↥(A.U i))
    (y : singularCochain B ℤ 2) :
    ∃ h : singularCochainMap ℤ ℤ 2 (A.fibre i x) (singularCochainMap ℤ ℤ 2 p y) ∈
      singularCocyclesB ℤ S ℤ 2,
      (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℤ S ℤ 2) = 0 := by
  have hc : singularCochainMap ℤ ℤ 2 (ContinuousMap.const PUnit.{1} x.1) y ∈
      singularCocyclesB ℤ PUnit.{1} ℤ 2 :=
    mem_singularCocycles_iff.2 (singularCoboundary_two_point _)
  have e : singularCochainMap ℤ ℤ 2 (ContinuousMap.const S PUnit.unit.{1})
      (singularCochainMap ℤ ℤ 2 (ContinuousMap.const PUnit.{1} x.1) y) =
        singularCochainMap ℤ ℤ 2 (A.fibre i x) (singularCochainMap ℤ ℤ 2 p y) := by
    rw [cochainMap_map, cochainMap_map]
    exact congrArg (singularCochainMap ℤ ℤ 2 · y)
      (ContinuousMap.ext fun s => (A.proj_chart i (x, s)).symm)
  have h : singularCochainMap ℤ ℤ 2 (A.fibre i x) (singularCochainMap ℤ ℤ 2 p y) ∈
      singularCocyclesB ℤ S ℤ 2 := by
    rw [← e, mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      singularCoboundary_two_point, map_zero]
  have := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{1} ℤ (n := 2) (by omega)
  exact ⟨h, (map_classOf _ hc e h).symm.trans
    ((congrArg _ (@Subsingleton.elim (singularCohomologyB ℤ PUnit.{1} ℤ 2) this _ 0)).trans
      (map_zero _))⟩

/-- The condition on fibres passes to cochains that differ by a differential over the set. -/
theorem FibreIs.congr {V : Set B}
    {a b : (pullCone p).M 3} (h : A.FibreIs w V (snd a)) {z : (pullCone p).M 2}
    (hz : b - (a + (pullCone p).d 2 z) ∈ (pullCone p).vanish V 3) :
    A.FibreIs w V (snd b) := fun i x hx => by
  let y₁ : singularCochain B ℤ 2 := z.1.1
  let y₂ : singularCochain E ℤ 1 := z.2.1
  have e : singularCochainMap ℤ ℤ 2 (A.fibre i x) (snd b - (snd a +
      (singularCochainMap ℤ ℤ 2 p y₁ - singularCoboundary ℤ E ℤ 1 y₂))) = 0 :=
    fibre_eq_zero_of_vanish (mem_pairVanish_iff.1 hz.2) hx
  rw [map_sub, map_add, map_sub, singularCochainMap_singularCoboundary, sub_eq_zero] at e
  obtain ⟨ha, hac⟩ := h i x hx
  obtain ⟨hp, hpc⟩ := fibre_pullback_classOf (A := A) i x y₁
  have hd : singularCoboundary ℤ S ℤ 1 (singularCochainMap ℤ ℤ 1 (A.fibre i x) y₂) ∈
      singularCocyclesB ℤ S ℤ 2 :=
    mem_singularCocycles_iff.2 (singularCoboundary_sq_apply _ _ _ _ _)
  have hb : singularCochainMap ℤ ℤ 2 (A.fibre i x) (snd b) ∈ singularCocyclesB ℤ S ℤ 2 := by
    rw [e]
    exact Submodule.add_mem _ ha (Submodule.sub_mem _ hp hd)
  refine ⟨hb, ?_⟩
  have hdc : (Submodule.Quotient.mk ⟨_, hd⟩ : singularCohomologyB ℤ S ℤ 2) = 0 :=
    singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩)
  refine ((classOf_congr (h' := Submodule.add_mem _ ha (Submodule.sub_mem _ hp hd)) e).trans
    (show _ = (Submodule.Quotient.mk ⟨_, ha⟩ : singularCohomologyB ℤ S ℤ 2) +
      (Submodule.Quotient.mk ⟨_, hp⟩ - Submodule.Quotient.mk ⟨_, hd⟩) from rfl)).trans ?_
  rw [hac, hpc, hdc]
  exact (congrArg (w + ·) (sub_self (0 : singularCohomologyB ℤ S ℤ 2))).trans (add_zero w)

variable (A w)

/-- The properties over a set that glue: the mapping cone is exact in degree two, two angular
cochains differ by a differential, and there is one. -/
def IsGood (V : Set B) : Prop :=
  ((pullCone p).IsExactAt V 0 ∧ (pullCone p).IsExactAt V 1 ∧ (pullCone p).IsExactAt V 2) ∧
    (∀ a b : (pullCone p).M 3, (pullCone p).d 3 a ∈ (pullCone p).vanish V 4 →
      (pullCone p).d 3 b ∈ (pullCone p).vanish V 4 → A.FibreIs w V (snd a) →
      A.FibreIs w V (snd b) → ∃ z, a - b - (pullCone p).d 2 z ∈ (pullCone p).vanish V 3) ∧
    ∃ a : (pullCone p).M 3, (pullCone p).d 3 a ∈ (pullCone p).vanish V 4 ∧
      A.FibreIs w V (snd a)

variable {A w}

/-- The properties glue on a union. -/
theorem isGood_union {U V : Set B} (hU : IsOpen U)
    (hV : IsOpen V) (h₁ : A.IsGood w U) (h₂ : A.IsGood w V) (h₃ : A.IsGood w (U ∩ V)) :
    A.IsGood w (U ∪ V) := by
  obtain ⟨⟨u0, u1, u2⟩, uq, a, ha, haw⟩ := h₁
  obtain ⟨⟨v0, v1, v2⟩, vq, b, hb, hbw⟩ := h₂
  obtain ⟨⟨i0, i1, i2⟩, iq, -⟩ := h₃
  refine ⟨⟨CochainSystem.isExactAt_union hU hV 0 u0 v0 fun m hm => absurd hm (by omega),
    CochainSystem.isExactAt_union hU hV 1 u1 v1 fun m hm => by
      obtain rfl : m = 0 := by omega
      exact i0,
    CochainSystem.isExactAt_union hU hV 2 u2 v2 fun m hm => by
      obtain rfl : m = 1 := by omega
      exact i1⟩, fun x y hx hy hxw hyw => ?_, ?_⟩
  · obtain ⟨z₁, hz₁⟩ := uq x y ((pullCone p).mono subset_union_left _ hx)
      ((pullCone p).mono subset_union_left _ hy) (hxw.mono subset_union_left)
      (hyw.mono subset_union_left)
    obtain ⟨z₂, hz₂⟩ := vq x y ((pullCone p).mono subset_union_right _ hx)
      ((pullCone p).mono subset_union_right _ hy) (hxw.mono subset_union_right)
      (hyw.mono subset_union_right)
    refine CochainSystem.exists_primitive_union hU hV i2 ?_ hz₁ hz₂
    rw [map_sub]
    exact sub_mem hx hy
  · obtain ⟨z, hz⟩ := iq a b ((pullCone p).mono inter_subset_left _ ha)
      ((pullCone p).mono inter_subset_right _ hb) (haw.mono inter_subset_left)
      (hbw.mono inter_subset_right)
    obtain ⟨x, hx, hxa, hxb⟩ :=
      CochainSystem.exists_cocycle_union (S := pullCone p) hU hV (n := 2) ha hb hz
    refine ⟨x, hx, fun i c hc => hc.elim ?_ ?_⟩
    · exact haw.congr (z := 0) (by rwa [map_zero, add_zero]) i c
    · exact hbw.congr (z := z) hxb i c

/-- The properties glue on an increasing union. -/
theorem isGood_iUnion {V : ℕ → Set B} (hm : Monotone V)
    (hV : ∀ k, IsOpen (V k)) (h : ∀ k, A.IsGood w (V k)) : A.IsGood w (⋃ k, V k) := by
  refine ⟨⟨CochainSystem.isExactAt_iUnion hm hV 0 (fun k => (h k).1.1)
      fun m hm => absurd hm (by omega),
    CochainSystem.isExactAt_iUnion hm hV 1 (fun k => (h k).1.2.1) fun m hm => by
      obtain rfl : m = 0 := by omega
      exact fun k => (h k).1.1,
    CochainSystem.isExactAt_iUnion hm hV 2 (fun k => (h k).1.2.2) fun m hm => by
      obtain rfl : m = 1 := by omega
      exact fun k => (h k).1.2.1⟩, fun x y hx hy hxw hyw => ?_, ?_⟩
  · choose z hz using fun k => (h k).2.1 x y ((pullCone p).mono (subset_iUnion V k) _ hx)
      ((pullCone p).mono (subset_iUnion V k) _ hy) (hxw.mono (subset_iUnion V k))
      (hyw.mono (subset_iUnion V k))
    exact CochainSystem.exists_primitive_iUnion hm hV (fun k => (h k).1.2.2) z hz
  · choose a ha haw using fun k => (h k).2.2
    obtain ⟨x, hx, hxa⟩ := CochainSystem.exists_cocycle_iUnion (S := pullCone p) hm hV (n := 2) a ha
      fun k => (h k).2.1 (a (k + 1)) (a k) ((pullCone p).mono (hm k.le_succ) _ (ha (k + 1))) (ha k)
        ((haw (k + 1)).mono (hm k.le_succ)) (haw k)
    refine ⟨x, hx, fun i c hc => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hc
    obtain ⟨z, hz⟩ := hxa k
    exact (haw k).congr (z := z) (by rwa [← sub_sub]) i c hk

/-- A class of degree two of a product with a sphere is zero when it vanishes on a section and
on the fibres. -/
theorem eq_zero_of_section_of_fibres {e₀ : S} (hw : IsSphereClass ℤ 2 w e₀) {Y : Type}
    [TopologicalSpace Y] (x : singularCohomologyB ℤ (Y × S) ℤ 2)
    (hs : singularCohomologyB.map ℤ ℤ 2 (prodSection Y e₀) x = 0)
    (hf : ∀ v, singularCohomologyB.map ℤ ℤ 2
      ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) x = 0) : x = 0 := by
  obtain ⟨α, β, h⟩ := hw.exists_eq Y 0 x
  have hα : α = 0 := by
    have h' := congrArg (singularCohomologyB.map ℤ ℤ (0 + 2) (prodSection Y e₀)) h
    rw [map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map (n := 2),
      show (prodProjFst Y S).comp (prodSection Y e₀) = ContinuousMap.id Y from rfl,
      show (prodProjSnd Y S).comp (prodSection Y e₀) = ContinuousMap.const _ e₀ from rfl,
      hw.map_point, map_zero, singularCohomologyB.map_id, LinearMap.id_apply] at h'
    exact (add_zero α).symm.trans (h'.trans hs)
  subst hα
  rw [map_zero] at h
  replace h := (zero_add _).symm.trans h
  have hβ : β + GradedMonoid.GOne.one = GradedMonoid.GOne.one := eq_one_of_forall_const fun v => by
    rw [map_add, map_one_class, add_eq_right]
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
      (singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const PUnit.{1} v) β)
    set k := φ.1 (SingularSimplex.vertexAt PUnit.unit) with hk
    have hβk : singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const PUnit.{1} v) β =
        k • (GradedMonoid.GOne.one : singularCohomologyB ℤ PUnit.{1} ℤ 0) :=
      hφ.symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => by
        obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
        exact (mul_one k).symm)))
    have h' := congrArg (singularCohomologyB.map ℤ ℤ (0 + 2)
      ((ContinuousMap.const S v).prodMk (ContinuousMap.id S))) h
    rw [singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map (n := 2),
      show (prodProjSnd Y S).comp ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) =
        ContinuousMap.id _ from rfl,
      show (prodProjFst Y S).comp ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) =
        (ContinuousMap.const PUnit.{1} v).comp (ContinuousMap.const S PUnit.unit) from rfl,
      ← singularCohomologyB.map_map, hβk, singularCohomologyB.map_id, LinearMap.id_apply,
      map_zsmul, map_one_class, cup_zsmul_left] at h'
    have hkw : k • w = 0 :=
      (congrArg (k • ·) (one_cup_two w)).symm.trans (h'.trans (hf v))
    have h1 := eq_one_of_smul_eq_self hw (k := k + 1)
      (by rw [add_zsmul, hkw, one_zsmul, zero_add])
    rw [add_zsmul, one_zsmul, add_eq_right] at h1
    exact hβk.trans h1
  rw [add_eq_right.1 hβ, map_zero, map_zero, LinearMap.zero_apply] at h
  exact h.symm

/-- In a product with a sphere a cocycle of the mapping cone of degree one or two is a
differential. -/
theorem exists_primitive_product {e₀ : S} (hw : IsSphereClass ℤ 2 w e₀) {Y : Type}
    [TopologicalSpace Y] {n : ℕ} (hn : n < 2) {c : singularCochain Y ℤ (n + 1)}
    {γ : singularCochain (Y × S) ℤ n}
    (h : singularCochainMap ℤ ℤ (n + 1) (prodProjFst Y S) c =
      singularCoboundary ℤ (Y × S) ℤ n γ) :
    ∃ (y : singularCochain Y ℤ n)
      (h' : γ - singularCochainMap ℤ ℤ n (prodProjFst Y S) y ∈ singularCocyclesB ℤ (Y × S) ℤ n),
      singularCoboundary ℤ Y ℤ n y = c ∧
      (Submodule.Quotient.mk ⟨_, h'⟩ : singularCohomologyB ℤ (Y × S) ℤ n) = 0 := by
  have hps : (prodProjFst Y S).comp (prodSection Y e₀) = ContinuousMap.id Y := rfl
  set y := singularCochainMap ℤ ℤ n (prodSection Y e₀) γ with hy
  have hdy : singularCoboundary ℤ Y ℤ n y = c := by
    rw [hy, ← singularCochainMap_singularCoboundary, ← h, cochainMap_map, hps,
      singularCochainMap_id]
    rfl
  have hc : γ - singularCochainMap ℤ ℤ n (prodProjFst Y S) y ∈
      singularCocyclesB ℤ (Y × S) ℤ n := by
    rw [mem_singularCocycles_iff, map_sub, ← h, ← singularCochainMap_singularCoboundary, hdy,
      sub_self]
  refine ⟨y, hc, hdy, classOf_eq_zero_of_low hw hn hc ?_⟩
  rw [map_sub, cochainMap_map, hps, singularCochainMap_id, LinearMap.id_apply, ← hy, sub_self]

variable (A w)

/-- The properties hold over the parts of the domains of an atlas that fixes the class. -/
theorem isGood_of_subset {e₀ : S} (hw : IsSphereClass ℤ 2 w e₀) (hA : A.IsCompatible w)
    {V : Set B} {i : ℕ} (hV : V ⊆ A.U i) : A.IsGood w V := by
  refine ⟨⟨fun x hx => ⟨(mem_base_iff x.1).2 ?_, trivial⟩, fun x hx => ?_, fun x hx => ?_⟩,
    fun a b ha hb haw hbw => ?_, ?_⟩
  · have h' := (A.mem_total_iff hV _).1 hx.2
    let a₀ : singularCochain B ℤ 0 := x.1.1
    change singularCochainMap ℤ ℤ 0 (A.chartMap hV) (singularCochainMap ℤ ℤ 0 p a₀ - 0) = 0 at h'
    rw [sub_zero, A.chartMap_pullback] at h'
    have h'' := congrArg (singularCochainMap ℤ ℤ 0 (prodSection ↥V e₀)) h'
    rw [cochainMap_map, show (prodProjFst ↥V S).comp (prodSection ↥V e₀) =
      ContinuousMap.id _ from rfl, singularCochainMap_id, map_zero] at h''
    exact h''
  · let a₀ : singularCochain B ℤ 1 := x.1.1
    let b₀ : singularCochain E ℤ 0 := x.2.1
    have h2 := (A.mem_total_iff hV _).1 hx.2
    change singularCochainMap ℤ ℤ 1 (A.chartMap hV)
      (singularCochainMap ℤ ℤ 1 p a₀ - singularCoboundary ℤ E ℤ 0 b₀) = 0 at h2
    rw [map_sub, A.chartMap_pullback, singularCochainMap_singularCoboundary, sub_eq_zero] at h2
    obtain ⟨y, hy, hdy, hcl⟩ := exists_primitive_product hw two_pos h2
    refine ⟨(toBase (extendByZero V y), 0), (mem_base_iff _).2 ?_,
      (A.mem_total_iff hV _).2 ?_⟩
    · change singularCochainMap ℤ ℤ 1 (subsetInclusion V)
        (a₀ - singularCoboundary ℤ B ℤ 0 (extendByZero V y)) = 0
      rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, hdy, sub_self]
    · change singularCochainMap ℤ ℤ 0 (A.chartMap hV)
        (b₀ - (singularCochainMap ℤ ℤ 0 p (extendByZero V y) - 0)) = 0
      rw [sub_zero, map_sub, A.chartMap_pullback, restrict_extendByZero]
      exact mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hcl)
  · let a₀ : singularCochain B ℤ 2 := x.1.1
    let b₀ : singularCochain E ℤ 1 := x.2.1
    have h2 := (A.mem_total_iff hV _).1 hx.2
    change singularCochainMap ℤ ℤ 2 (A.chartMap hV)
      (singularCochainMap ℤ ℤ 2 p a₀ - singularCoboundary ℤ E ℤ 1 b₀) = 0 at h2
    rw [map_sub, A.chartMap_pullback, singularCochainMap_singularCoboundary, sub_eq_zero] at h2
    obtain ⟨y, hy, hdy, hcl⟩ := exists_primitive_product hw one_lt_two h2
    obtain ⟨t, ht⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_zero_iff.1 hcl)
    obtain ⟨t', ht'⟩ := A.exists_extension hV t
    refine ⟨(toBase (extendByZero V y), toBase (-t')), (mem_base_iff _).2 ?_,
      (A.mem_total_iff hV _).2 ?_⟩
    · change singularCochainMap ℤ ℤ 2 (subsetInclusion V)
        (a₀ - singularCoboundary ℤ B ℤ 1 (extendByZero V y)) = 0
      rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, hdy, sub_self]
    · change singularCochainMap ℤ ℤ 1 (A.chartMap hV)
        (b₀ - (singularCochainMap ℤ ℤ 1 p (extendByZero V y) -
          singularCoboundary ℤ E ℤ 0 (-t'))) = 0
      rw [map_sub, map_sub, A.chartMap_pullback, singularCochainMap_singularCoboundary, map_neg,
        ht', map_neg, restrict_extendByZero, ht, sub_neg_eq_add, add_sub_cancel]
      exact sub_self _
  · let εd : singularCochain B ℤ 3 := a.1.1 - b.1.1
    let ψd : singularCochain E ℤ 2 := snd a - snd b
    have hd := sub_mem ha hb
    rw [← map_sub] at hd
    have h2 := (A.mem_total_iff hV _).1 hd.2
    change singularCochainMap ℤ ℤ 3 (A.chartMap hV)
      (singularCochainMap ℤ ℤ 3 p εd - singularCoboundary ℤ E ℤ 2 ψd) = 0 at h2
    rw [map_sub, A.chartMap_pullback, singularCochainMap_singularCoboundary, sub_eq_zero] at h2
    have hps : (prodProjFst ↥V S).comp (prodSection ↥V e₀) = ContinuousMap.id _ := rfl
    set y := singularCochainMap ℤ ℤ 2 (prodSection ↥V e₀)
      (singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψd) with hy
    have hdy : singularCoboundary ℤ ↥V ℤ 2 y =
        singularCochainMap ℤ ℤ 3 (subsetInclusion V) εd := by
      rw [hy, ← singularCochainMap_singularCoboundary, ← h2, cochainMap_map, hps,
        singularCochainMap_id]
      rfl
    set γ := singularCochainMap ℤ ℤ 2 (A.chartMap hV) ψd -
      singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y with hγ
    have hγc : γ ∈ singularCocyclesB ℤ (↥V × S) ℤ 2 := by
      rw [mem_singularCocycles_iff, hγ, map_sub, ← h2, ← singularCochainMap_singularCoboundary,
        hdy, sub_self]
    have hγ0 : (Submodule.Quotient.mk ⟨γ, hγc⟩ : singularCohomologyB ℤ (↥V × S) ℤ 2) = 0 := by
      refine eq_zero_of_section_of_fibres hw _ ((map_classOf _ hγc ?_ (Submodule.zero_mem _)).trans
        rfl) fun v => ?_
      · rw [hγ, map_sub, cochainMap_map 2 (prodProjFst ↥V S), hps, singularCochainMap_id,
          LinearMap.id_apply, ← hy, sub_self]
      obtain ⟨hca, hla⟩ := haw i ⟨v.1, hV v.2⟩ v.2
      obtain ⟨hcb, hlb⟩ := hbw i ⟨v.1, hV v.2⟩ v.2
      obtain ⟨hp, hpc⟩ := fibre_pullback_classOf (A := A) i ⟨v.1, hV v.2⟩ (extendByZero V y)
      have e : singularCochainMap ℤ ℤ 2 ((ContinuousMap.const S v).prodMk (ContinuousMap.id S)) γ =
          singularCochainMap ℤ ℤ 2 (A.fibre i ⟨v.1, hV v.2⟩) (snd a) -
            singularCochainMap ℤ ℤ 2 (A.fibre i ⟨v.1, hV v.2⟩) (snd b) -
            singularCochainMap ℤ ℤ 2 (A.fibre i ⟨v.1, hV v.2⟩)
              (singularCochainMap ℤ ℤ 2 p (extendByZero V y)) := by
        rw [hγ, show singularCochainMap ℤ ℤ 2 (prodProjFst ↥V S) y =
            singularCochainMap ℤ ℤ 2 (A.chartMap hV) (singularCochainMap ℤ ℤ 2 p (extendByZero V y))
          from by rw [A.chartMap_pullback, restrict_extendByZero],
          map_sub, cochainMap_map, cochainMap_map, A.chartMap_comp_prodMk hV v, map_sub]
      refine (map_classOf _ hγc e
        (Submodule.sub_mem _ (Submodule.sub_mem _ hca hcb) hp)).trans ?_
      change (Submodule.Quotient.mk ⟨_, hca⟩ : singularCohomologyB ℤ S ℤ 2) -
        Submodule.Quotient.mk ⟨_, hcb⟩ - Submodule.Quotient.mk ⟨_, hp⟩ = 0
      rw [hla, hlb, hpc]
      exact (congrArg (fun u => u - (0 : singularCohomologyB ℤ S ℤ 2)) (sub_self w)).trans
        (sub_zero _)
    obtain ⟨t, ht⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_zero_iff.1 hγ0)
    obtain ⟨t', ht'⟩ := A.exists_extension hV t
    refine ⟨(toBase (extendByZero V y), toBase (-t')), (mem_base_iff _).2 ?_,
      (A.mem_total_iff hV _).2 ?_⟩
    · change singularCochainMap ℤ ℤ 3 (subsetInclusion V)
        (εd - singularCoboundary ℤ B ℤ 2 (extendByZero V y)) = 0
      rw [map_sub, singularCochainMap_singularCoboundary, restrict_extendByZero, hdy, sub_self]
    · change singularCochainMap ℤ ℤ 2 (A.chartMap hV)
        (ψd - (singularCochainMap ℤ ℤ 2 p (extendByZero V y) -
          singularCoboundary ℤ E ℤ 1 (-t'))) = 0
      rw [map_sub (singularCochainMap ℤ ℤ 2 (A.chartMap hV)) ψd,
        map_sub (singularCochainMap ℤ ℤ 2 (A.chartMap hV)) (singularCochainMap ℤ ℤ 2 p _),
        A.chartMap_pullback,
        singularCochainMap_singularCoboundary, map_neg, ht', map_neg, restrict_extendByZero, ht,
        sub_neg_eq_add]
      change _ - (_ + γ) = 0
      rw [hγ, add_sub_cancel, sub_self]
  · obtain ⟨w₀, hw₀⟩ := singularCohomologyB.exists_mk_eq w
    obtain ⟨ψ₀, hψ₀⟩ := A.exists_extension hV
      (singularCochainMap ℤ ℤ 2 (prodProjSnd ↥V S) w₀.1)
    refine ⟨(0, toBase ψ₀), ⟨(mem_base_iff _).2 ?_, (A.mem_total_iff hV _).2 ?_⟩,
      fun j x hx => ?_⟩
    · change singularCochainMap ℤ ℤ 4 (subsetInclusion V) (singularCoboundary ℤ B ℤ 3 0) = 0
      rw [map_zero, map_zero]
    · change singularCochainMap ℤ ℤ 3 (A.chartMap hV)
        (singularCochainMap ℤ ℤ 3 p 0 - singularCoboundary ℤ E ℤ 2 ψ₀) = 0
      rw [map_zero, zero_sub, map_neg, singularCochainMap_singularCoboundary, hψ₀,
        ← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 w₀.2, map_zero,
        neg_zero]
    obtain ⟨h, hj, hh⟩ := hA i j x.1 (hV hx) x.2
    have e0 : singularCochainMap ℤ ℤ 2 (A.fibre i ⟨x.1, hV hx⟩) ψ₀ = w₀.1 := by
      rw [← A.chartMap_comp_prodMk hV ⟨x.1, hx⟩, ← cochainMap_map, hψ₀, cochainMap_map]
      exact LinearMap.congr_fun (singularCochainMap_id (R := ℤ) (A := ℤ) (n := 2)) w₀.1
    have e : singularCochainMap ℤ ℤ 2 h w₀.1 = singularCochainMap ℤ ℤ 2 (A.fibre j x) ψ₀ := by
      rw [show A.fibre j x = (A.fibre i ⟨x.1, hV hx⟩).comp h from hj, ← cochainMap_map, e0]
    have hc : singularCochainMap ℤ ℤ 2 (A.fibre j x) ψ₀ ∈ singularCocyclesB ℤ S ℤ 2 := by
      rw [← e]
      exact (singularCocycleMap ℤ ℤ 2 h w₀).2
    refine ⟨hc, (map_classOf h w₀.2 e hc).symm.trans ?_⟩
    exact (congrArg (singularCohomologyB.map ℤ ℤ 2 h) hw₀).trans hh

/-- **An oriented sphere fibration has a global angular cochain.** -/
theorem exists_isAngular_of_compatible {e₀ : S} (hw : IsSphereClass ℤ 2 w e₀)
    (hA : A.IsCompatible w) : ∃ ψ ε, A.IsAngular w ψ ε := by
  obtain ⟨-, -, a, ha, haw⟩ := CochainSystem.property_univ (P := fun V => A.IsGood w V)
    (fun _ _ hU hV h₁ h₂ h₃ => isGood_union hU hV h₁ h₂ h₃)
    (fun _ hm hV h => isGood_iUnion hm hV h) A.isOpen A.cover
    fun _ _ _ hsub => A.isGood_of_subset w hw hA hsub
  refine ⟨snd a, a.1.1, isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 ha.1), ?_,
    fun i x => haw i x trivial⟩
  have h2 : singularCochainMap ℤ ℤ 3 p a.1.1 - singularCoboundary ℤ E ℤ 2 (snd a) = 0 :=
    isVanishingOn_univ_iff.1 (mem_pairVanish_iff.1 ha.2)
  exact (sub_eq_zero.1 h2).symm

end SphereAtlas

end FurtherTheory

end
