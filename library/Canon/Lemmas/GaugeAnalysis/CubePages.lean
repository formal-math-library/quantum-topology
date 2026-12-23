/-
The first and second pages of the spectral sequence of a complex on a cube of chain groups.
-/
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.Homology.PageHomology
import Mathlib.Algebra.DirectSum.Module

/-!
# The spectral sequence of a cube complex

For a complex `(C, d, F)` on a cube of chain groups with `d ∘ d = 0`: the map of every edge
commutes with the differentials of its two vertices, the first page is the sum of the homologies
of the vertices with the differential of the cube of the induced maps, the second page is the
homology of that differential, and the spectral sequence converges.

Kronheimer and Mrowka, *Khovanov homology is an unknot-detector*, Section 6.

## Main results

* `GaugeAnalysis.CubePages.isChainHom_edge`
* `GaugeAnalysis.CubePages.exists_firstPage`
* `GaugeAnalysis.CubePages.nonempty_secondPage`
* `GaugeAnalysis.CubePages.converges`
-/

open SingularInstanton FilteredComplex

noncomputable section

namespace GaugeAnalysis.CubePages

variable {N : ℕ} {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
  {D : ∀ v, M v →+ M v} {m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u}
  {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C} {F : ℤ → Submodule ℤ C}

/-- The height of a vertex of the cube: the sum of its coordinates. -/
def weight (v : Fin N → Fin 2) : ℤ := ∑ k, ((v k : ℕ) : ℤ)

/-- The height is not negative. -/
theorem weight_nonneg (v : Fin N → Fin 2) : 0 ≤ weight v :=
  Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- The height is at most the dimension of the cube. -/
theorem weight_le (v : Fin N → Fin 2) : weight v ≤ N := by
  have h : weight v ≤ ∑ _k : Fin N, (1 : ℤ) := Finset.sum_le_sum fun k _ => by
    have := (v k).isLt
    omega
  simpa using h

/-- The height is monotone. -/
theorem weight_mono {u v : Fin N → Fin 2} (h : u ≤ v) : weight u ≤ weight v :=
  Finset.sum_le_sum fun k _ => Int.ofNat_le.2 (Fin.le_def.1 (h k))

/-- The height is strictly monotone. -/
theorem weight_lt {u v : Fin N → Fin 2} (h : u < v) : weight u < weight v := by
  obtain ⟨hle, k, hk⟩ := Pi.lt_def.1 h
  exact Finset.sum_lt_sum (fun j _ => Int.ofNat_le.2 (Fin.le_def.1 (hle j)))
    ⟨k, Finset.mem_univ k, Int.ofNat_lt.2 (Fin.lt_def.1 hk)⟩

/-- The upper end of an edge lies strictly above the lower one. -/
theorem lt_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    u < Function.update u i 1 :=
  lt_update_self_iff.2 (by rw [h]; decide)

/-- Along an edge the height grows by one. -/
theorem weight_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    weight (Function.update u i 1) = weight u + 1 := by
  have hsum : ∀ v : Fin N → Fin 2, weight v =
      ((v i : ℕ) : ℤ) + ∑ k ∈ Finset.univ.erase i, ((v k : ℕ) : ℤ) := fun v =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hsum u, hsum (Function.update u i 1), Function.update_self, h,
    Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  simp
  ring

/-- Vertices one step apart bound an edge. -/
theorem exists_update_eq {u v : Fin N → Fin 2} (hle : u ≤ v) (hw : weight v = weight u + 1) :
    ∃ i, u i = 0 ∧ Function.update u i 1 = v := by
  have hne : u ≠ v := fun h => by rw [h] at hw; omega
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h01 : u i = 0 ∧ v i = 1 := by
    have h : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
    exact h _ _ (hle i) hi
  refine ⟨i, h01.1, ?_⟩
  have hup : Function.update u i 1 ≤ v := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self, h01.2]
    · rw [Function.update_of_ne hk]; exact hle k
  refine hup.eq_or_lt.resolve_right fun hlt => ?_
  have := weight_lt hlt
  rw [weight_update h01.1] at this
  omega

/-- The sign of a vertex. -/
theorem neg_one_pow_ne_zero_smul {A : Type} [AddCommGroup A] {n : ℕ} {x : A}
    (h : (-1 : ℤ) ^ n • x = 0) : x = 0 := by
  rcases neg_one_pow_eq_or ℤ n with hn | hn <;> simpa [hn] using h

/-- The class of a cycle in the homology of an endomorphism. -/
def classOf {A : Type} [AddCommGroup A] (D : A →+ A) : ↥D.ker →+ homologyOfBoundary D :=
  QuotientAddGroup.mk' _

/-- A class vanishes exactly for a boundary. -/
theorem classOf_eq_zero_iff {A : Type} [AddCommGroup A] {D : A →+ A} {c : ↥D.ker} :
    classOf D c = 0 ↔ ∃ y, D y = c :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Every class has a cycle. -/
theorem classOf_surjective {A : Type} [AddCommGroup A] (D : A →+ A) :
    Function.Surjective (classOf D) :=
  QuotientAddGroup.mk_surjective

variable (m) in
/-- The map of an edge in a family of maps of pairs. -/
abbrev edgeMap (u : Fin N → Fin 2) (i : Fin N) (h : u i = 0) :
    M (Function.update u i 1) →+ M u :=
  m (Function.update u i 1) u (lt_update h)

/-- The exponent of the sign of an edge is that of the height of its upper end. -/
theorem cubeExponent_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    cubeExponent (Function.update u i 1) u = ∑ k, (Function.update u i 1 k : ℕ) := by
  have hd : differing (Function.update u i 1) u = {i} := by
    ext k
    rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]
  simp [cubeExponent, hd]

section

variable (e : C ≃+ DirectSum (Fin N → Fin 2) M)

/-- The component of the differential from one vertex to another. -/
def part (d : C →ₗ[ℤ] C) (v u : Fin N → Fin 2) : M v →+ M u :=
  (DFinsupp.evalAddMonoidHom u).comp
    (e.toAddMonoidHom.comp (d.toAddMonoidHom.comp
      (e.symm.toAddMonoidHom.comp (DirectSum.of M v))))

/-- The value of a component. -/
theorem part_apply (v u : Fin N → Fin 2) (c : M v) :
    part e d v u c = e (d (e.symm (DirectSum.of M v c))) u := rfl

/-- An element is the sum of its components. -/
theorem sum_symm_of (x : C) : ∑ v, e.symm (DirectSum.of M v (e x v)) = x := by
  rw [← map_sum, DirectSum.sum_univ_of, e.symm_apply_apply]

/-- The image of an element, component by component. -/
theorem apply_eq_sum (x : C) (u : Fin N → Fin 2) :
    e (d x) u = ∑ v, part e d v u (e x v) := by
  conv_lhs => rw [← sum_symm_of e x]
  rw [map_sum, map_sum, DFinsupp.finsetSum_apply]
  rfl

end

/-- An isomorphism exhibiting a complex on a cube. -/
structure Exhibits (e : C ≃+ DirectSum (Fin N → Fin 2) M) (D : ∀ v, M v →+ M v)
    (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u) (d : C →ₗ[ℤ] C)
    (F : ℤ → Submodule ℤ C) : Prop where
  /-- The steps are given by the heights. -/
  mem_iff : ∀ (q : ℤ) (x : C), x ∈ F q ↔ ∀ v, -q < weight v → e x v = 0
  /-- No part raises a vertex. -/
  part_eq_zero : ∀ (v u : Fin N → Fin 2) (c : M v), ¬u ≤ v → part e d v u c = 0
  /-- The parts at the vertices. -/
  part_self : ∀ (v : Fin N → Fin 2) (c : M v),
    part e d v v c = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v c
  /-- The parts between distinct vertices. -/
  part_of_lt : ∀ (v u : Fin N → Fin 2) (h : u < v) (c : M v),
    part e d v u c = (-1 : ℤ) ^ cubeExponent v u • m v u h c

/-- A complex on a cube is exhibited by an isomorphism. -/
theorem exists_exhibits (h : IsCubeComplexOf D m d F) : ∃ e, Exhibits e D m d F := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨e, h₁, h₂, h₃, h₄⟩

variable {e : C ≃+ DirectSum (Fin N → Fin 2) M}

namespace Exhibits

variable (H : Exhibits e D m d F)
include H

/-- The filtration decreases. -/
theorem succ_le (q : ℤ) : F (q + 1) ≤ F q := fun x hx =>
  (H.mem_iff q x).2 fun v hv => (H.mem_iff _ x).1 hx v (by omega)

/-- The filtration is everything from `-N` down. -/
theorem eq_top {q : ℤ} (hq : q ≤ -(N : ℤ)) : F q = ⊤ :=
  eq_top_iff.2 fun x _ => (H.mem_iff q x).2 fun v hv => by
    have := weight_le v
    omega

/-- The filtration is zero at one. -/
theorem eq_bot_one : F 1 = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℤ).2 (e.map_eq_zero_iff.1 ?_)
  ext v
  exact (H.mem_iff 1 x).1 hx v (by have := weight_nonneg v; omega)

/-- A generator of a vertex lies in the step of its height. -/
theorem symm_of_mem {q : ℤ} {v : Fin N → Fin 2} (hq : weight v ≤ -q) (c : M v) :
    e.symm (DirectSum.of M v c) ∈ F q := by
  refine (H.mem_iff q _).2 fun u hu => ?_
  rw [e.apply_symm_apply]
  exact DirectSum.of_eq_of_ne _ _ _ fun h => by rw [h] at hu; omega

/-- On the top height of a step only the diagonal part is seen. -/
theorem apply_top {q : ℤ} {x : C} (hx : x ∈ F q) {u : Fin N → Fin 2} (hu : -q ≤ weight u) :
    e (d x) u = (-1 : ℤ) ^ (∑ k, (u k : ℕ)) • D u (e x u) := by
  rw [apply_eq_sum, Finset.sum_eq_single u (fun v _ hvu => ?_)
    (fun h => absurd (Finset.mem_univ u) h), H.part_self]
  by_cases hle : u ≤ v
  · have := weight_lt (lt_of_le_of_ne hle (Ne.symm hvu))
    rw [(H.mem_iff q x).1 hx v (by omega), map_zero]
  · exact H.part_eq_zero v u _ hle

/-- The differential respects the filtration. -/
theorem le_comap (q : ℤ) : F q ≤ (F q).comap d := fun x hx => by
  refine (H.mem_iff q _).2 fun u hu => ?_
  rw [H.apply_top hx hu.le, (H.mem_iff q x).1 hx u hu, map_zero, zsmul_zero]

/-- A cycle of the vertex gives an element of `Z_1`. -/
theorem symm_of_mem_cycles (v : Fin N → Fin 2) (c : ↥(D v).ker) :
    e.symm (DirectSum.of M v c.1) ∈ cycles d F F 1 (-weight v) := by
  have hmem := H.symm_of_mem (q := -weight v) (v := v) (by omega) c.1
  refine mem_cycles.2 ⟨hmem, (H.mem_iff _ _).2 fun u hu => ?_⟩
  rw [H.apply_top hmem (by omega), e.apply_symm_apply]
  rcases eq_or_ne u v with rfl | hne
  · rw [DirectSum.of_eq_same, show D u c.1 = 0 from c.2, zsmul_zero]
  · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero, zsmul_zero]

/-- The components at the top height of an element of `Z_1` are cycles. -/
theorem apply_mem_ker {q : ℤ} {x : C} (hx : x ∈ cycles d F F 1 q) {v : Fin N → Fin 2}
    (hv : weight v = -q) : e x v ∈ (D v).ker := by
  obtain ⟨hxF, hdx⟩ := mem_cycles.1 hx
  have h := (H.mem_iff _ _).1 hdx v (by omega)
  rw [H.apply_top hxF (by omega)] at h
  exact neg_one_pow_ne_zero_smul h

/-- The part along an edge. -/
theorem part_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0)
    (c : M (Function.update u i 1)) :
    part e d (Function.update u i 1) u c =
      (-1 : ℤ) ^ (∑ k, (Function.update u i 1 k : ℕ)) • edgeMap m u i h c := by
  rw [H.part_of_lt _ _ (lt_update h), cubeExponent_update h]

/-- **The map of an edge commutes with the differentials.** -/
theorem isChainHom (hd : d ∘ₗ d = 0) {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    IsChainHom (D (Function.update u i 1)) (D u) (edgeMap m u i h) := by
  set v := Function.update u i 1 with hv
  intro c
  have hne : u ≠ v := (lt_update h).ne
  have h0 : e (d (d (e.symm (DirectSum.of M v c)))) u = 0 := by
    rw [show d (d (e.symm (DirectSum.of M v c))) = 0 from LinearMap.congr_fun hd _, map_zero]
    rfl
  rw [apply_eq_sum, Finset.sum_eq_add u v hne (fun w _ hw => ?_)
    (fun hu => absurd (Finset.mem_univ u) hu) (fun hu => absurd (Finset.mem_univ v) hu),
    ← part_apply, ← part_apply, H.part_update h, H.part_self u, H.part_self v, map_zsmul,
    H.part_update h] at h0
  · have hs : (-1 : ℤ) ^ (∑ k, (v k : ℕ)) = -((-1 : ℤ) ^ (∑ k, (u k : ℕ))) := by
      have hz := weight_update h
      rw [weight, weight, ← Nat.cast_sum, ← Nat.cast_sum] at hz
      rw [show ∑ k, (v k : ℕ) = ∑ k, (u k : ℕ) + 1 by exact_mod_cast hz, pow_succ, mul_neg_one]
    have hsq : (-1 : ℤ) ^ (∑ k, (u k : ℕ)) * (-1) ^ (∑ k, (u k : ℕ)) = 1 := by
      rw [← mul_pow]
      simp
    rw [map_zsmul, hs] at h0
    simp only [neg_zsmul, zsmul_neg, smul_smul, neg_mul, hsq, one_smul, neg_neg] at h0
    exact (neg_add_eq_zero.1 h0)
  · obtain ⟨hwu, hwv⟩ := hw
    by_cases h1 : u ≤ w
    · by_cases h2 : w ≤ v
      · have := weight_lt (lt_of_le_of_ne h1 (Ne.symm hwu))
        have := weight_lt (lt_of_le_of_ne h2 hwv)
        have : weight v = weight u + 1 := weight_update h
        omega
      · rw [← part_apply, H.part_eq_zero v w _ h2, map_zero]
    · exact H.part_eq_zero w u _ h1

/-- The classes in the first page of the cycles of a vertex. -/
def vertexToPage (v : Fin N → Fin 2) :
    homologyOfBoundary (D v) →+ page d d F F F 1 (-weight v) :=
  QuotientAddGroup.lift _
    ((Submodule.mkQ _).toAddMonoidHom.comp
      (AddMonoidHom.codRestrict
        ((e.symm.toAddMonoidHom.comp (DirectSum.of M v)).comp (D v).ker.subtype)
        (cycles d F F 1 (-weight v)).toAddSubgroup (H.symm_of_mem_cycles v)))
    (by
      intro c hc
      obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1 hc)
      refine AddMonoidHom.mem_ker.2 (page_mk_eq_zero.2 ?_)
      set σ : ℤ := (-1) ^ (∑ k, (v k : ℕ)) with hσ
      have hsq : σ * σ = 1 := by rw [hσ, ← mul_pow]; simp
      set b := e.symm (DirectSum.of M v (σ • y)) with hb
      have hbF : b ∈ F (-weight v) := H.symm_of_mem (by omega) _
      refine mem_boundaries.2 ⟨e.symm (DirectSum.of M v c.1) - d b, b, ?_, ?_, ?_, ?_, ?_⟩
      · refine (H.mem_iff _ _).2 fun u hu => ?_
        rw [map_sub, DirectSum.sub_apply, e.apply_symm_apply, H.apply_top hbF (by omega),
          hb, e.apply_symm_apply]
        rcases eq_or_ne u v with rfl | hne
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_same, map_zsmul, ← hσ, smul_smul, hsq,
            one_smul, hy]
          exact sub_self _
        · rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ hne, map_zero,
            zsmul_zero, sub_zero]
      · have hc' := (mem_cycles.1 (H.symm_of_mem_cycles v c)).2
        rw [map_sub]
        refine Submodule.sub_mem _ hc' ?_
        refine (H.mem_iff _ _).2 fun u hu => ?_
        rw [H.apply_top (H.le_comap _ hbF) (by omega), hb, H.apply_top hbF (by omega),
          e.apply_symm_apply, map_zsmul]
        rcases eq_or_ne u v with rfl | hne
        · rw [DirectSum.of_eq_same, map_zsmul, hy, map_zsmul, show D u c.1 = 0 from c.2]
          simp
        · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero, map_zero]
          simp
      · simpa using hbF
      · exact H.le_comap _ hbF
      · exact (sub_add_cancel _ _).symm)

/-- The value on a class. -/
theorem vertexToPage_classOf (v : Fin N → Fin 2) (c : ↥(D v).ker) :
    H.vertexToPage v (classOf (D v) c) =
      Submodule.Quotient.mk ⟨e.symm (DirectSum.of M v c.1), H.symm_of_mem_cycles v c⟩ := rfl

/-- The class at a vertex of an element of `Z_1` of its height, as a map. -/
def componentMap (q : ℤ) (v : Fin N → Fin 2) (hv : weight v = -q) :
    ↥(cycles d F F 1 q) →+ homologyOfBoundary (D v) :=
  (classOf (D v)).comp (AddMonoidHom.codRestrict
    (((DFinsupp.evalAddMonoidHom v).comp e.toAddMonoidHom).comp
      (cycles d F F 1 q).subtype.toAddMonoidHom)
    (D v).ker fun z => H.apply_mem_ker z.2 hv)

/-- The classes of the components at one height. -/
def componentsMap (q : ℤ) :
    ↥(cycles d F F 1 q) →+ DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v) :=
  ∑ v, if hv : weight v = -q then
    (DirectSum.of (fun v => homologyOfBoundary (D v)) v).comp (H.componentMap q v hv) else 0

/-- The component of the classes at a vertex of the height. -/
theorem componentsMap_apply (q : ℤ) (z : ↥(cycles d F F 1 q)) (v : Fin N → Fin 2)
    (hv : weight v = -q) :
    H.componentsMap q z v = classOf (D v) ⟨e z.1 v, H.apply_mem_ker z.2 hv⟩ := by
  rw [componentsMap, AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ v) h), dif_pos hv]
  · exact DirectSum.of_eq_same v _
  · split_ifs
    · exact DirectSum.of_eq_of_ne _ _ _ hw.symm
    · rfl

/-- The classes vanish off the height. -/
theorem componentsMap_apply_of_ne (q : ℤ) (z : ↥(cycles d F F 1 q)) (v : Fin N → Fin 2)
    (hv : weight v ≠ -q) : H.componentsMap q z v = 0 := by
  rw [componentsMap, AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with hw
  · exact DirectSum.of_eq_of_ne _ _ _ fun h => hv (h ▸ hw)
  · rfl

/-- The classes on a term of the first page. -/
def pageToVertices (q : ℤ) :
    page d d F F F 1 q →+ DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v) :=
  QuotientAddGroup.lift _ (H.componentsMap q) (by
    intro z hz
    refine AddMonoidHom.mem_ker.2 ?_
    obtain ⟨a, b, ha, -, hb, -, hab⟩ := mem_boundaries.1 (show z.1 ∈ boundaries d d F F F 1 q from hz)
    ext v
    by_cases hv : weight v = -q
    · rw [H.componentsMap_apply q z v hv, DirectSum.zero_apply, classOf_eq_zero_iff]
      refine ⟨(-1 : ℤ) ^ (∑ k, (v k : ℕ)) • e b v, ?_⟩
      have hb' : b ∈ F q := by simpa using hb
      change _ = e z.1 v
      rw [hab, map_add, DirectSum.add_apply, (H.mem_iff _ _).1 ha v (by omega), zero_add,
        H.apply_top hb' (by omega), map_zsmul]
    · rw [H.componentsMap_apply_of_ne q z v hv, DirectSum.zero_apply])

/-- The value on a class. -/
theorem pageToVertices_mk (q : ℤ) (z : ↥(cycles d F F 1 q)) :
    H.pageToVertices q (Submodule.Quotient.mk z) = H.componentsMap q z := rfl

/-- From the first page to the homologies of the vertices. -/
def fromPages : (DirectSum ℤ fun q => page d d F F F 1 q) →+
    DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v) :=
  DirectSum.toAddMonoid H.pageToVertices

/-- From the homologies of the vertices to the first page. -/
def toPages : (DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v)) →+
    DirectSum ℤ fun q => page d d F F F 1 q :=
  DirectSum.toAddMonoid fun v =>
    (DirectSum.of (fun q => page d d F F F 1 q) (-weight v)).comp (H.vertexToPage v)

/-- The class of a vertex returns to itself. -/
theorem pageToVertices_vertexToPage (v : Fin N → Fin 2) (x : homologyOfBoundary (D v)) :
    H.pageToVertices (-weight v) (H.vertexToPage v x) =
      DirectSum.of (fun v => homologyOfBoundary (D v)) v x := by
  obtain ⟨c, rfl⟩ := classOf_surjective (D v) x
  rw [vertexToPage_classOf, pageToVertices_mk]
  ext u
  rcases eq_or_ne u v with rfl | hne
  · rw [H.componentsMap_apply _ _ _ (by omega), DirectSum.of_eq_same]
    refine congrArg _ (Subtype.ext ?_)
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hne]
    by_cases hu : weight u = -(-weight v)
    · rw [H.componentsMap_apply _ _ _ hu, classOf_eq_zero_iff]
      exact ⟨0, by simp [DirectSum.of_eq_of_ne _ _ _ hne]⟩
    · exact H.componentsMap_apply_of_ne _ _ _ hu

/-- A term of the first page maps injectively. -/
theorem pageToVertices_injective (q : ℤ) : Function.Injective (H.pageToVertices q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pageToVertices_mk] at hx
  have hex : ∀ v : Fin N → Fin 2, ∃ y : M v, weight v = -q → D v y = e z.1 v := fun v => by
    by_cases hv : weight v = -q
    · have h := H.componentsMap_apply q z v hv
      rw [hx, DirectSum.zero_apply] at h
      obtain ⟨y, hy⟩ := classOf_eq_zero_iff.1 h.symm
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose y hy using hex
  let b : C := ∑ v ∈ Finset.univ.filter (fun v => weight v = -q),
    e.symm (DirectSum.of M v ((-1 : ℤ) ^ (∑ k, (v k : ℕ)) • y v))
  have hb : b ∈ F q := Submodule.sum_mem _ fun v hv =>
    H.symm_of_mem (Finset.mem_filter.1 hv).2.le _
  have hbv : ∀ v : Fin N → Fin 2, weight v = -q →
      e b v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • y v := fun v hv => by
    rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single v (fun w _ hw => ?_)
      (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) h),
      e.apply_symm_apply, DirectSum.of_eq_same]
    rw [e.apply_symm_apply, DirectSum.of_eq_of_ne _ _ _ hw.symm]
  have hzF := (mem_cycles.1 z.2)
  refine page_mk_eq_zero.2 (mem_boundaries.2 ⟨z.1 - d b, b, ?_, ?_, by simpa using hb,
    H.le_comap q hb, (sub_add_cancel _ _).symm⟩)
  · refine (H.mem_iff _ _).2 fun v hv => ?_
    rw [map_sub, DirectSum.sub_apply]
    by_cases hv' : weight v = -q
    · rw [H.apply_top hb (by omega), hbv v hv', map_zsmul, hy v hv', smul_smul, ← mul_pow]
      simp
    · rw [(H.mem_iff q _).1 hzF.1 v (by omega), (H.mem_iff q _).1 (H.le_comap q hb) v (by omega),
        sub_zero]
  · refine (H.mem_iff _ _).2 fun v hv => ?_
    rw [map_sub, map_sub, DirectSum.sub_apply, (H.mem_iff _ _).1 hzF.2 v hv,
      H.apply_top (H.le_comap q hb) (by omega)]
    by_cases hv' : weight v = -q
    · rw [H.apply_top hb (by omega), hbv v hv', map_zsmul, map_zsmul, hy v hv', map_zsmul,
        show D v (e z.1 v) = 0 from H.apply_mem_ker z.2 hv']
      simp
    · rw [(H.mem_iff q _).1 (H.le_comap q hb) v (by omega)]
      simp

/-- The maps are inverse: from the vertices. -/
theorem fromPages_toPages (x : DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v)) :
    H.fromPages (H.toPages x) = x := by
  refine DFunLike.congr_fun (f := H.fromPages.comp H.toPages) (g := AddMonoidHom.id _)
    (DirectSum.addHom_ext fun v y => ?_) x
  simp [toPages, fromPages, DirectSum.toAddMonoid_of, H.pageToVertices_vertexToPage]

/-- Only the vertices of height `-q` are reached from the term `q`. -/
theorem toPages_pageToVertices (q : ℤ) (x : page d d F F F 1 q) :
    H.toPages (H.pageToVertices q x) = DirectSum.of (fun q => page d d F F F 1 q) q x := by
  have hfix : H.fromPages (H.toPages (H.pageToVertices q x)) =
      H.fromPages (DirectSum.of (fun q => page d d F F F 1 q) q x) := by
    rw [H.fromPages_toPages, fromPages, DirectSum.toAddMonoid_of]
  set y := H.toPages (H.pageToVertices q x) with hy
  have hsupp : ∀ p, p ≠ q → y p = 0 := fun p hp => by
    rw [hy, ← DirectSum.sum_univ_of (H.pageToVertices q x), map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [toPages, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    rcases eq_or_ne p (-weight v) with rfl | hne
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [pageToVertices_mk, H.componentsMap_apply_of_ne q z v (by omega), map_zero, map_zero]
      rfl
    · exact DirectSum.of_eq_of_ne _ _ _ hne
  have hq : y = DirectSum.of (fun q => page d d F F F 1 q) q (y q) := by
    ext p
    rcases eq_or_ne p q with rfl | hp
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hp, hsupp p hp]
  rw [hq, fromPages, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of] at hfix
  rw [hq, H.pageToVertices_injective q hfix]

/-- The maps are inverse: from the pages. -/
theorem toPages_fromPages (x : DirectSum ℤ fun q => page d d F F F 1 q) :
    H.toPages (H.fromPages x) = x := by
  refine DFunLike.congr_fun (f := H.toPages.comp H.fromPages) (g := AddMonoidHom.id _)
    (DirectSum.addHom_ext fun q y => ?_) x
  simp [fromPages, DirectSum.toAddMonoid_of, H.toPages_pageToVertices]

/-- The first page is the sum of the homologies of the vertices. -/
def pagesEquiv : (DirectSum ℤ fun q => page d d F F F 1 q) ≃+
    DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v) where
  toFun := H.fromPages
  invFun := H.toPages
  left_inv := H.toPages_fromPages
  right_inv := H.fromPages_toPages
  map_add' := map_add _

/-- The induced maps of the edges, as the differential of the cube. -/
def inducedDifferential (D : ∀ v, M v →+ M v)
    (g : ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 → M (Function.update u i 1) →+ M u) :
    DirectSum (Fin N → Fin 2) (fun v => homologyOfBoundary (D v)) →+
      DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v) :=
  cubeDifferential (fun v => homologyOfBoundary (D v)) fun u i hi =>
    inducedHom (D (Function.update u i 1)) (D u) (g u i hi)

end Exhibits

/-- The value of the map induced in homology by a chain homomorphism. -/
theorem inducedHom_classOf {A B : Type} [AddCommGroup A] [AddCommGroup B] {D₁ : A →+ A}
    {D₀ : B →+ B} {f : A →+ B} (hf : IsChainHom D₁ D₀ f) (c : ↥D₁.ker) :
    inducedHom D₁ D₀ f (classOf D₁ c) = classOf D₀ ⟨f c.1, hf.map_cycle_mem c⟩ := by
  unfold inducedHom
  erw [dif_pos hf]
  rfl

/-- The component of the differential of a cube at a vertex, on an element of one vertex. -/
theorem cubeDifferential_of_apply {K : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (K v)]
    (f : ∀ u i, u i = 0 → K (Function.update u i 1) →+ K u) (v u : Fin N → Fin 2) (x : K v) :
    cubeDifferential K f (DirectSum.of K v x) u = ∑ i, if h : u i = 0 then
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) •
        f u i h (DirectSum.of K v x (Function.update u i 1)) else 0 := by
  rw [cubeDifferential, AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single u (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ u) h),
    AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [AddMonoidHom.smul_apply, DirectSum.smul_apply]
      exact congrArg _ (DirectSum.of_eq_same u _)
    · rfl
  · rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · rw [AddMonoidHom.smul_apply, DirectSum.smul_apply, AddMonoidHom.comp_apply,
        DirectSum.of_eq_of_ne _ _ _ hw.symm, zsmul_zero]
    · rfl

section Signs

variable {ε : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤ}
  {g : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u}
  (H : Exhibits e D (fun v u h => ε v u • g v u h) d F) (hε : IsMetricOrientation ε)
  (hd : d ∘ₗ d = 0)
include H hε

/-- The part along an edge with the orientation applied. -/
theorem part_edge {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0)
    (c : M (Function.update u i 1)) :
    part e d (Function.update u i 1) u c =
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) • edgeMap g u i h c := by
  have hsplit : ∑ k, (Function.update u i 1 k : ℕ) =
      (∑ l ∈ Finset.Iio i, (Function.update u i 1 l : ℕ)) +
        ∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ) := by
    rw [← Finset.sum_union
      (Finset.disjoint_left.2 fun a ha hb =>
        absurd (Finset.mem_Ici.1 hb) (not_le.2 (Finset.mem_Iio.1 ha)))]
    refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
    simpa using lt_or_ge a i
  rw [H.part_update h, edgeMap, AddMonoidHom.smul_apply, hε.1 u i h, smul_smul, hsplit, pow_add,
    mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

include hd

/-- **The map of an edge commutes with the differentials**, with the orientation taken off. -/
theorem isChainHom_edge {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    IsChainHom (D (Function.update u i 1)) (D u) (edgeMap g u i h) := by
  intro c
  have hc := H.isChainHom hd h c
  simp only [edgeMap, AddMonoidHom.smul_apply, map_zsmul, hε.1 u i h] at hc
  rcases neg_one_pow_eq_or ℤ (∑ l ∈ Finset.Iio i, (Function.update u i 1 l : ℕ)) with hs | hs <;>
    simpa [hs] using hc

/-- **The first page** is the sum of the homologies of the vertices, with the differential of the
cube of the maps induced along the edges. -/
theorem exists_firstPage :
    ∃ φ : (DirectSum ℤ fun q => page d d F F F 1 q) ≃+
        DirectSum (Fin N → Fin 2) fun v => homologyOfBoundary (D v),
      ∀ (q : ℤ) (x : page d d F F F 1 q),
        φ (DirectSum.of (fun q => page d d F F F 1 q) (q + 1)
            (pageDifferential d d d F F F F hd hd 1 q x)) =
          Exhibits.inducedDifferential D (fun u i h => edgeMap g u i h)
            (φ (DirectSum.of (fun q => page d d F F F 1 q) q x)) := by
  refine ⟨H.pagesEquiv, fun q x => ?_⟩
  let ΔF := H.fromPages.comp ((DirectSum.of (fun q => page d d F F F 1 q) (q + 1)).comp
    (pageDifferential d d d F F F F hd hd 1 q).toAddMonoidHom)
  let δ := Exhibits.inducedDifferential D (fun u i h => edgeMap g u i h)
  show ΔF x = δ (H.fromPages (DirectSum.of (fun q => page d d F F F 1 q) q x))
  rw [Exhibits.fromPages, DirectSum.toAddMonoid_of, ← DirectSum.sum_univ_of (H.pageToVertices q x),
    map_sum]
  have hx : x = ∑ v, if hv : -weight v = q then
      hv ▸ H.vertexToPage v (H.pageToVertices q x v) else 0 := by
    refine H.pageToVertices_injective q ?_
    rw [map_sum]
    conv_lhs => rw [← DirectSum.sum_univ_of (H.pageToVertices q x)]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · subst hv
      exact (H.pageToVertices_vertexToPage v _).symm
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [H.pageToVertices_mk, H.componentsMap_apply_of_ne q z v (by omega)]
      simp
  conv_lhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · subst hv
    obtain ⟨c, hc⟩ := classOf_surjective (D v) (H.pageToVertices (-weight v) x v)
    rw [← hc, H.vertexToPage_classOf]
    show H.fromPages (DirectSum.of _ _ (Submodule.Quotient.mk
      (cyclesMap d d F F F hd 1 (-weight v)
        ⟨e.symm (DirectSum.of M v c.1), H.symm_of_mem_cycles v c⟩))) = _
    rw [Exhibits.fromPages, DirectSum.toAddMonoid_of, H.pageToVertices_mk]
    ext u
    show _ = cubeDifferential (fun v => homologyOfBoundary (D v))
      (fun u i h => inducedHom _ _ (edgeMap g u i h))
      (DirectSum.of (fun v => homologyOfBoundary (D v)) v (classOf (D v) c)) u
    rw [cubeDifferential_of_apply]
    by_cases hu : weight u = -(-weight v + 1)
    · rw [H.componentsMap_apply _ _ u hu]
      by_cases hle : u ≤ v
      · obtain ⟨i, hi, rfl⟩ := exists_update_eq hle (by omega)
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h),
          dif_pos hi, DirectSum.of_eq_same, inducedHom_classOf (isChainHom_edge H hε hd hi),
          ← map_zsmul]
        · exact congrArg _ (Subtype.ext (part_edge H hε hi c.1))
        · split_ifs with hj0
          · rw [DirectSum.of_eq_of_ne _ _ _ ?_, map_zero, zsmul_zero]
            intro heq
            have := congrFun heq j
            rw [Function.update_self, Function.update_of_ne hj, hj0] at this
            exact absurd this (by decide)
          · rfl
      · have h0 : part e d v u c.1 = 0 := H.part_eq_zero v u c.1 hle
        rw [classOf_eq_zero_iff.2 ⟨0, by rw [map_zero]; exact h0.symm⟩, Finset.sum_eq_zero]
        intro j _
        split_ifs
        · rw [DirectSum.of_eq_of_ne _ _ _ ?_, map_zero, zsmul_zero]
          intro heq
          exact hle (heq ▸ le_update_one u j)
        · rfl
    · rw [H.componentsMap_apply_of_ne _ _ u hu, Finset.sum_eq_zero]
      intro j _
      split_ifs with hj
      · rw [DirectSum.of_eq_of_ne _ _ _ ?_, map_zero, zsmul_zero]
        intro heq
        refine hu ?_
        rw [← heq, weight_update hj]
        ring
      · rfl
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [H.pageToVertices_mk, H.componentsMap_apply_of_ne q z v (by omega), map_zero, map_zero,
      map_zero]

omit hε in
/-- **Convergence** of the spectral sequence of a complex on a cube. -/
theorem converges : FilteredComplex.Converges d d F F F :=
  converges_of_bounded d d F F F hd H.succ_le H.succ_le H.succ_le H.le_comap H.le_comap
    (p₀ := -(N : ℤ)) (p₁ := 1) (fun p hp => by rw [H.eq_top hp, H.eq_top le_rfl]) H.eq_bot_one
    fun p => by rw [H.eq_top le_rfl, Submodule.map_top]; exact inf_le_right

end Signs

/-- The homology of the first page at the step `q + 1`. -/
abbrev pageHomology (hd : d ∘ₗ d = 0) (F : ℤ → Submodule ℤ C) (q : ℤ) : Type :=
  ↥(LinearMap.ker (pageDifferential d d d F F F F hd hd 1 (q + 1))) ⧸
    (LinearMap.range (pageDifferential d d d F F F F hd hd 1 q)).submoduleOf
      (LinearMap.ker (pageDifferential d d d F F F F hd hd 1 (q + 1)))

/-- The homology of the sum of the first page is the sum of the second page. -/
theorem nonempty_secondPage {T : Type} [AddCommGroup T] (hd : d ∘ₗ d = 0)
    (hF : ∀ q, F (q + 1) ≤ F q) (δ : T →+ T)
    (φ : (DirectSum ℤ fun q => page d d F F F 1 q) ≃+ T)
    (hφ : ∀ (q : ℤ) (x : page d d F F F 1 q),
      φ (DirectSum.of (fun q => page d d F F F 1 q) (q + 1)
          (pageDifferential d d d F F F F hd hd 1 q x)) =
        δ (φ (DirectSum.of (fun q => page d d F F F 1 q) q x))) :
    Nonempty ((DirectSum ℤ fun q => page d d F F F 2 q) ≃+
      ↥δ.ker ⧸ δ.range.addSubgroupOf δ.ker) := by
  classical
  let Δ : (DirectSum ℤ fun q => page d d F F F 1 q) →+
      DirectSum ℤ fun q => page d d F F F 1 q :=
    DirectSum.toAddMonoid fun q => (DirectSum.of (fun q => page d d F F F 1 q) (q + 1)).comp
      (pageDifferential d d d F F F F hd hd 1 q).toAddMonoidHom
  have hΔ : ∀ x, φ (Δ x) = δ (φ x) := fun x =>
    DFunLike.congr_fun (f := φ.toAddMonoidHom.comp Δ) (g := δ.comp φ.toAddMonoidHom)
      (DirectSum.addHom_ext fun q y => by
        simpa [Δ, DirectSum.toAddMonoid_of] using hφ q y) x
  have hcomp : ∀ (x : DirectSum ℤ fun q => page d d F F F 1 q) (p : ℤ),
      Δ x (p + 1) = pageDifferential d d d F F F F hd hd 1 p (x p) := fun x p => by
    refine DirectSum.induction_on x ?_ (fun q y => ?_) fun a b ha hb => ?_
    · simp
    · rw [show Δ (DirectSum.of _ q y) = _ from DirectSum.toAddMonoid_of _ q y,
        AddMonoidHom.comp_apply]
      rcases eq_or_ne p q with rfl | hne
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero,
          DirectSum.of_eq_of_ne _ _ _ fun h => hne (by omega)]
    · rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb, map_add]
  let f := fun q => pageDifferential d d d F F F F hd hd 1 q
  let ι : ∀ q : ℤ, ↥(LinearMap.ker (f (q + 1))) →+ ↥Δ.ker := fun q =>
    AddMonoidHom.codRestrict ((DirectSum.of (fun q => page d d F F F 1 q) (q + 1)).comp
        (LinearMap.ker (f (q + 1))).subtype.toAddMonoidHom) _ fun y => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        show Δ (DirectSum.of _ (q + 1) _) = _ from DirectSum.toAddMonoid_of _ _ _,
        AddMonoidHom.comp_apply]
      exact (congrArg _ (LinearMap.mem_ker.1 y.2)).trans (map_zero _)
  let H' := ↥Δ.ker ⧸ Δ.range.addSubgroupOf Δ.ker
  let a : ∀ q, pageHomology hd F q →+ H' := fun q => QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' _).comp (ι q)) fun y hy => by
      obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (show (y : page d d F F F 1 (q + 1)) ∈
        LinearMap.range (f q) from hy)
      refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
        ⟨DirectSum.of (fun q => page d d F F F 1 q) q x, ?_⟩)
      rw [show Δ (DirectSum.of _ q x) = _ from DirectSum.toAddMonoid_of _ _ _]
      show DirectSum.of (fun q => page d d F F F 1 q) (q + 1) (f q x) = _
      rw [hx]
      rfl
  let A : DirectSum ℤ (pageHomology hd F) →+ H' := DirectSum.toAddMonoid a
  let back : ∀ q, ↥Δ.ker →+ pageHomology hd F q := fun q => (Submodule.mkQ _).toAddMonoidHom.comp
    (AddMonoidHom.codRestrict ((DFinsupp.evalAddMonoidHom (q + 1)).comp Δ.ker.subtype)
      (LinearMap.ker (f (q + 1))).toAddSubgroup fun x => by
        show f (q + 1) (x.1 (q + 1)) = 0
        rw [← hcomp, show Δ x.1 = 0 from x.2]
        rfl)
  have hA : Function.Bijective A := by
    refine ⟨fun y y' hy => DFinsupp.ext fun p => ?_, fun z => ?_⟩
    · have hb : ∀ z ∈ Δ.range.addSubgroupOf Δ.ker, back p z = 0 := by
        rintro ⟨_, hz⟩ ⟨x, rfl⟩
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        exact ⟨x p, (hcomp x p).symm⟩
      have key : ∀ z : DirectSum ℤ (pageHomology hd F), (QuotientAddGroup.lift _ (back p) hb) (A z) = z p := by
        intro z
        refine DirectSum.induction_on z ?_ (fun q w => ?_) fun u v hu hv => ?_
        · simp
        · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
          rw [show A (DirectSum.of (pageHomology hd F) q _) = _ from DirectSum.toAddMonoid_of _ _ _]
          show back p (ι q w) = _
          rcases eq_or_ne p q with rfl | hne
          · rw [DirectSum.of_eq_same]
            refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
            exact DirectSum.of_eq_same _ _
          · rw [DirectSum.of_eq_of_ne _ _ _ hne]
            refine (Submodule.Quotient.mk_eq_zero _).2 ?_
            refine ⟨0, ?_⟩
            rw [map_zero]
            exact (DirectSum.of_eq_of_ne _ _ _ fun h => hne (by omega)).symm
        · rw [map_add, map_add, hu, hv, DirectSum.add_apply]
      rw [← key y, hy, key y']
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
      have hker : ∀ q : ℤ, x q ∈ LinearMap.ker (f q) := fun q => by
        show f q (x q) = 0
        rw [← hcomp, show Δ x = 0 from hx]
        rfl
      refine ⟨∑ q ∈ DFinsupp.support x, DirectSum.of (pageHomology hd F) (q - 1) (Submodule.Quotient.mk
        ⟨x (q - 1 + 1), hker _⟩), ?_⟩
      rw [map_sum]
      simp only [A, DirectSum.toAddMonoid_of]
      show ∑ q ∈ DFinsupp.support x, (QuotientAddGroup.mk' _) (ι (q - 1) _) = _
      rw [← map_sum]
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      rw [AddSubgroup.val_finsetSum]
      show ∑ q ∈ DFinsupp.support x, DirectSum.of (fun q => page d d F F F 1 q) (q - 1 + 1)
        (x (q - 1 + 1)) = x
      refine (Finset.sum_congr rfl fun q _ => ?_).trans (DirectSum.sum_support_of x)
      generalize hr : q - 1 + 1 = r
      obtain rfl : r = q := by omega
      rfl
  have E : ∀ q, Nonempty (page d d F F F 2 (q + 1) ≃+ pageHomology hd F q) := fun q => by
    obtain ⟨E⟩ := nonempty_homology_pageDifferential_equiv d d d d F F F F F hd hd hd hF hF hF 1 q
    exact ⟨E.toAddEquiv.symm⟩
  let R : (DirectSum ℤ fun q => page d d F F F 2 q) ≃+ DirectSum ℤ (pageHomology hd F) :=
    (DirectSum.equivCongrLeft (β := fun q => page d d F F F 2 q)
      (Equiv.subRight (1 : ℤ))).trans
      (DFinsupp.mapRange.addEquiv fun q => (E q).some)
  let P := QuotientAddGroup.congr (Δ.range.addSubgroupOf Δ.ker) (δ.range.addSubgroupOf δ.ker)
  have hker : Δ.ker.map φ.toAddMonoidHom = δ.ker := by
    ext y
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [AddMonoidHom.mem_ker] at hx ⊢
      simp [← hΔ, hx]
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      refine φ.injective ?_
      rw [hΔ, φ.apply_symm_apply, show δ y = 0 from hy, map_zero]
  refine ⟨R.trans ((AddEquiv.ofBijective A hA).trans (P ((φ.addSubgroupMap Δ.ker).trans
    (AddEquiv.addSubgroupCongr hker)) ?_))⟩
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    refine ⟨φ x, ?_⟩
    rw [← hΔ, hx]
    rfl
  · rintro ⟨x, hx⟩
    refine ⟨⟨φ.symm y.1, ?_⟩, ⟨φ.symm x, ?_⟩, ?_⟩
    · refine φ.injective ?_
      rw [hΔ, φ.apply_symm_apply, show δ y.1 = 0 from y.2, map_zero]
    · refine φ.injective ?_
      show φ (Δ (φ.symm x)) = φ (φ.symm y.1)
      rw [hΔ, φ.apply_symm_apply, φ.apply_symm_apply, hx]
      rfl
    · exact Subtype.ext (φ.apply_symm_apply y.1)

end GaugeAnalysis.CubePages

end
