/-
Complexes of families over a cube, and their isomorphisms up to rescaling of the vertices.
-/
import Canon.Lemmas.Homology.Staircase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Pi

/-!
# Cubes up to scalars

Spaces at the vertices of a cube, each vertex with a degree, and maps between them give a complex
of families.  Vertexwise isomorphisms that commute with the maps up to one scalar for each edge
give isomorphic homology as soon as the scalars are the quotients of scalars at the vertices, and
they are so as soon as the two products around every square agree.

* `GlFoam.CubeHomology`: the homology in one degree.
* `GlFoam.nonempty_cubeHomology_congr`: isomorphisms up to vertex scalars.
* `GlFoam.nonempty_cubeHomology_subquotient`: subquotients at the vertices.
-/

namespace GlFoam

open LinearMap

variable {k : Type*} [Field k] {V V' : Type*} {W : V → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module k (W v)] {W' : V' → Type*} [∀ v, AddCommGroup (W' v)] [∀ v, Module k (W' v)]

section Homology

variable [Fintype V] [Fintype V']

/-- The map of families from the vertices of degree `i` to those of degree `i'`. -/
noncomputable def cubeDiff (deg : V → ℤ) (e : ∀ u v, W u →ₗ[k] W v) (i i' : ℤ) :
    (∀ u : {u // deg u = i}, W u.1) →ₗ[k] ∀ v : {v // deg v = i'}, W v.1 :=
  LinearMap.pi fun v => ∑ u : {u // deg u = i}, (e u.1 v.1).comp (LinearMap.proj u)

/-- The map of families at one vertex. -/
theorem cubeDiff_apply (deg : V → ℤ) (e : ∀ u v, W u →ₗ[k] W v) (i i' : ℤ)
    (x : ∀ u : {u // deg u = i}, W u.1) (v : {v // deg v = i'}) :
    cubeDiff deg e i i' x v = ∑ u, e u.1 v.1 (x u) := by
  simp [cubeDiff]

/-- The homology in degree `i` of families over vertices. -/
abbrev CubeHomology (deg : V → ℤ) (e : ∀ u v, W u →ₗ[k] W v) (i : ℤ) : Type _ :=
  ↥(ker (cubeDiff deg e i (i + 1))) ⧸
    (range (cubeDiff deg e (i - 1) i)).submoduleOf (ker (cubeDiff deg e i (i + 1)))

/-- **Isomorphic cubes.**  Vertexwise isomorphisms that commute with the maps up to the quotient
of scalars at the two vertices give isomorphic homology. -/
theorem nonempty_cubeHomology_congr (deg : V → ℤ) (e : ∀ u v, W u →ₗ[k] W v) (deg' : V' → ℤ)
    (e' : ∀ u v, W' u →ₗ[k] W' v) (σ : V ≃ V') (hσ : ∀ v, deg' (σ v) = deg v)
    (φ : ∀ v, W v ≃ₗ[k] W' (σ v)) (s : V → k) (hs : ∀ v, s v ≠ 0)
    (h : ∀ u v, deg v = deg u + 1 → ∀ x, s u • e' (σ u) (σ v) (φ u x) = s v • φ v (e u v x))
    (i : ℤ) : Nonempty (CubeHomology deg e i ≃ₗ[k] CubeHomology deg' e' i) := by
  let τ : ∀ i, {v // deg v = i} ≃ {v // deg' v = i} := fun i =>
    σ.subtypeEquiv fun v => by rw [hσ]
  let ψ : ∀ i, (∀ v : {v // deg v = i}, W v.1) ≃ₗ[k] ∀ v : {v // deg' v = i}, W' v.1 := fun i =>
    (LinearEquiv.piCongrRight fun v : {v // deg v = i} =>
      (φ v.1).trans (LinearEquiv.smulOfUnit (Units.mk0 (s v.1) (hs v.1)))).trans
      (LinearEquiv.piCongrLeft k (fun v : {v // deg' v = i} => W' v.1) (τ i))
  have hψ : ∀ i x (v : {v // deg v = i}), ψ i x (τ i v) = s v.1 • φ v.1 (x v) := fun i x v => by
    simp only [ψ]
    erw [Equiv.piCongrLeft_apply_apply (fun v : {v // deg' v = i} => W' v.1) (τ i)]
    simp [LinearEquiv.smulOfUnit, Units.smul_def]
    rfl
  have comm : ∀ a b, a + 1 = b → ∀ x,
      cubeDiff deg' e' a b (ψ a x) = ψ b (cubeDiff deg e a b x) := by
    intro a b hab x
    funext w
    obtain ⟨v, rfl⟩ := (τ b).surjective w
    rw [hψ, cubeDiff_apply, cubeDiff_apply, map_sum, Finset.smul_sum, ← (τ a).sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hψ]
    exact (LinearMap.map_smul _ _ _).trans (h u.1 v.1 (by rw [v.2, u.2, hab]) (x u))
  have hker : ∀ x, x ∈ ker (cubeDiff deg e i (i + 1)) ↔
      ψ i x ∈ ker (cubeDiff deg' e' i (i + 1)) := fun x => by
    rw [mem_ker, mem_ker, comm i (i + 1) rfl, LinearEquiv.map_eq_zero_iff]
  have hrange : ∀ x, x ∈ range (cubeDiff deg e (i - 1) i) ↔
      ψ i x ∈ range (cubeDiff deg' e' (i - 1) i) := by
    refine fun x => ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨ψ _ y, comm _ _ (sub_add_cancel i 1) y⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := (ψ _).surjective y
      rw [comm _ _ (sub_add_cancel i 1)] at hy
      exact ⟨z, (ψ i).injective hy⟩
  refine Submodule.nonempty_quotient_equiv_of_map _ _ _ _ (ψ i).toLinearMap
    (fun x hx => (hker x).1 hx) (fun x _ hx => (hrange x).1 hx) (fun x _ hx => (hrange x).2 hx)
    fun y hy => ⟨(ψ i).symm y, (hker _).2 (by simpa using hy), by simp⟩

/-- **Subquotients.**  If the maps keep cycles and boundaries at the vertices, the families of
cycles whose image consists of boundaries, modulo boundaries and images of cycles, are the
homology of the families of the subquotients. -/
theorem nonempty_cubeHomology_subquotient (deg : V → ℤ) {M : V → Type*}
    [∀ v, AddCommGroup (M v)] [∀ v, Module k (M v)] (C B : ∀ v, Submodule k (M v))
    (hBC : ∀ v, B v ≤ C v) (D : (∀ v, M v) →ₗ[k] ∀ v, M v) (e : ∀ u v, M u →ₗ[k] M v)
    (hD : ∀ x v, D x v = ∑ u, e u v (x u))
    (hdeg : ∀ u v, deg v ≠ deg u + 1 → e u v = 0)
    (heC : ∀ u v, ∀ x ∈ C u, e u v x ∈ C v)
    (S : (∀ v, Submodule k (M v)) → ℤ → Submodule k (∀ v, M v))
    (hS : ∀ T i x, x ∈ S T i ↔ ∀ v, (deg v = i → x v ∈ T v) ∧ (deg v ≠ i → x v = 0)) (i : ℤ)
    (f : ∀ v, ↥(C v) →ₗ[k] W v)
    (hf : ∀ v, Function.Surjective (f v)) (hkerf : ∀ v x, f v x = 0 ↔ (x : M v) ∈ B v)
    (e' : ∀ u v, W u →ₗ[k] W v)
    (he' : ∀ u v (x : C u), e' u v (f u x) = f v ⟨e u v x, heC u v x x.2⟩) :
    Nonempty (CubeHomology deg e' i ≃ₗ[k]
      ↥(S C i ⊓ (S B (i + 1)).comap D) ⧸
        (S B i ⊔ (S C (i - 1)).map D).submoduleOf (S C i ⊓ (S B (i + 1)).comap D)) := by
  classical
  -- the value at the vertices of degree `i`, for families of cycles
  let res : ∀ a : ℤ, ↥(S C a) →ₗ[k] ∀ v : {v // deg v = a}, W v.1 := fun a =>
    LinearMap.pi fun v => (f v.1).comp
      (((LinearMap.proj v.1).comp (S C a).subtype).codRestrict (C v.1)
        fun x => (((hS C a x).1 x.2) v.1).1 v.2)
  have hres : ∀ a (x : S C a) (v : {v // deg v = a}),
      res a x v = f v.1 ⟨(x : ∀ v, M v) v.1, (((hS C a x).1 x.2) v.1).1 v.2⟩ :=
    fun a x v => rfl
  have hmapsTo : ∀ a (x : ∀ v, M v), x ∈ S C a → D x ∈ S C (a + 1) := by
    intro a x hx
    refine (hS _ _ _).2 fun v => ⟨fun _ => ?_, fun hv => ?_⟩
    · rw [hD]
      refine Submodule.sum_mem _ fun u _ => ?_
      by_cases hu : deg u = a
      · exact heC u v _ (((hS _ _ _).1 hx u).1 hu)
      · rw [((hS _ _ _).1 hx u).2 hu, map_zero]
        exact zero_mem _
    · rw [hD]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : deg u = a
      · rw [hdeg u v (by rw [hu]; exact hv), LinearMap.zero_apply]
      · rw [((hS _ _ _).1 hx u).2 hu, map_zero]
  have hcomm : ∀ a b, a + 1 = b → ∀ (x : S C a) (hb : D x ∈ S C b),
      cubeDiff deg e' a b (res a x) = res b ⟨D x, hb⟩ := by
    intro a b hab x hb
    funext v
    rw [cubeDiff_apply, hres]
    have hterm : ∀ u, e u v.1 ((x : ∀ v, M v) u) ∈ C v.1 := fun u => by
      by_cases hu : deg u = a
      · exact heC u v.1 _ (((hS _ _ _).1 x.2 u).1 hu)
      · rw [((hS _ _ _).1 x.2 u).2 hu, map_zero]
        exact zero_mem _
    have hsum : (⟨D x v.1, (((hS C b _).1 hb) v.1).1 v.2⟩ : C v.1) =
        ∑ u, (⟨e u v.1 ((x : ∀ v, M v) u), hterm u⟩ : C v.1) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hD _ _
    rw [hsum, map_sum, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun u => deg u = a)) fun u _ hu => ?_]
    · rw [Finset.sum_subtype (p := fun u => deg u = a) _ (by simp)
        (fun u => f v.1 ⟨e u v.1 ((x : ∀ v, M v) u), hterm u⟩)]
      exact Finset.sum_congr rfl fun u _ => by rw [hres, he']
    · refine (hkerf _ _).2 ?_
      have h0 := ((hS _ _ _).1 x.2 u).2 (by simpa using hu)
      simp [h0]
  have hlift : ∀ a (y : ∀ v : {v // deg v = a}, W v.1), ∃ x : S C a, res a x = y := by
    intro a y
    choose c hc using fun v : {v // deg v = a} => hf v.1 (y v)
    refine ⟨⟨fun v => if hv : deg v = a then (c ⟨v, hv⟩ : M v) else 0,
      (hS _ _ _).2 fun v => ⟨fun hv => ?_, fun hv => dif_neg hv⟩⟩, funext fun v => ?_⟩
    · rw [dif_pos hv]
      exact (c ⟨v, hv⟩).2
    · rw [hres, ← hc v]
      congr 1
      exact Subtype.ext (dif_pos v.2)
  have hzero : ∀ a (x : S C a), res a x = 0 ↔ (x : ∀ v, M v) ∈ S B a := by
    intro a x
    rw [hS, funext_iff]
    refine ⟨fun h v => ⟨fun hv => ?_, ((hS _ _ _).1 x.2 v).2⟩, fun h v => ?_⟩
    · exact (hkerf _ _).1 (h ⟨v, hv⟩)
    · exact (hkerf _ _).2 ((h v.1).1 v.2)
  set Z := S C i ⊓ (S B (i + 1)).comap D
  let ρ : ↥Z →ₗ[k] ↥(ker (cubeDiff deg e' i (i + 1))) :=
    ((res i).comp (Submodule.inclusion inf_le_left)).codRestrict _ fun x => by
      rw [mem_ker, LinearMap.comp_apply, hcomm i (i + 1) rfl _ (hmapsTo i _ (inf_le_left (α :=
        Submodule k (∀ v, M v)) x.2))]
      exact (hzero _ _).2 (Submodule.mem_comap.1 (Submodule.mem_inf.1 x.2).2)
  have hρ : Function.Surjective ρ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hlift i y
    rw [mem_ker, hcomm i (i + 1) rfl x (hmapsTo i _ x.2)] at hy
    exact ⟨⟨x, x.2, (hzero _ _).1 hy⟩, rfl⟩
  refine ⟨(LinearEquiv.ofBijective (Submodule.mapQ _ _ ρ ?_) ⟨?_, ?_⟩).symm⟩
  · intro x hx
    obtain ⟨b, hb, _, ⟨c, hc, rfl⟩, hbc⟩ := Submodule.mem_sup.1 hx
    have hbC : b ∈ S C i := (hS _ _ _).2 fun v =>
      ⟨fun hv => hBC v (((hS _ _ _).1 hb v).1 hv), ((hS _ _ _).1 hb v).2⟩
    have hDc : D c ∈ S C i := by simpa using hmapsTo (i - 1) c hc
    refine ⟨res (i - 1) ⟨c, hc⟩, ?_⟩
    rw [hcomm (i - 1) i (sub_add_cancel i 1) _ hDc]
    show _ = res i (Submodule.inclusion inf_le_left x)
    rw [show Submodule.inclusion (inf_le_left (a := S C i)) x = ⟨b, hbC⟩ + ⟨D c, hDc⟩ from
      Subtype.ext hbc.symm, map_add, (hzero i ⟨b, hbC⟩).2 hb, zero_add]
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq
    obtain ⟨c, rfl⟩ := hlift (i - 1) y
    have hDc : D c ∈ S C i := by simpa using hmapsTo (i - 1) _ c.2
    rw [hcomm (i - 1) i (sub_add_cancel i 1) c hDc] at hy
    refine (Submodule.mem_bot k).2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    refine Submodule.mem_sup.2 ⟨(x : ∀ v, M v) - D c, ?_, D c, ⟨c, c.2, rfl⟩, sub_add_cancel _ _⟩
    refine (hzero i (⟨(x : ∀ v, M v), inf_le_left (α := Submodule k (∀ v, M v)) x.2⟩ -
      ⟨D c, hDc⟩)).1 ?_
    rw [map_sub, sub_eq_zero]
    exact hy.symm
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := hρ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩

end Homology

end GlFoam
