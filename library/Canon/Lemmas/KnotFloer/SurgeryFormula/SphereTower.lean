/-
Divisible complexes whose part killed by the variable has the homology of the three-sphere.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Towers over the sphere

A *tower* is a graded complex over `F₂[U]` on basis elements in which `U` has a right inverse
raising the degree by two and every element is killed by a power of `U`, as `B⁺ = C{i ≥ 0}`.  If
the homology of the kernel of `U` is one copy of `F₂` in degree zero, the tower is chain homotopy
equivalent to any other such one, and its maps of degree zero are determined up to homotopy by
their value on that class.

## Main results

* `Tower.exists_chainMap`: a map of degree zero carrying the class to the class.
* `Tower.exists_homotopy`: two maps of degree zero that agree on the class are homotopic.
* `Tower.isSphereClass_eq`: the class is unique up to a boundary.
* `Tower.IsSphereClass.map`: maps with a homotopy inverse carry the class to such a class.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

section Degree

variable {B B' B'' : Type*} {gr : B → ℤ} {gr' : B' → ℤ} {gr'' : B'' → ℤ}

/-- Composites of homogeneous maps are homogeneous. -/
theorem IsHomogeneous.comp' {c d e : ℤ} {f : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
    {g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hf : IsHomogeneous gr' gr'' d f)
    (hg : IsHomogeneous gr gr' c g) (h : c + d = e) : IsHomogeneous gr gr'' e (f ∘ₗ g) := by
  intro p r hr
  have h1 : g (single p 1) ∈ supported (ZMod 2) (ZMod 2) {q | gr' q = gr p + c} := hg p
  have h2 : gr'' r = gr p + c + d := apply_mem_supported hf h1 hr
  omega

/-- The sum of two homogeneous maps of one degree is homogeneous. -/
theorem IsHomogeneous.add' {c : ℤ} {f g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' c f) (hg : IsHomogeneous gr gr' c g) :
    IsHomogeneous gr gr' c (f + g) := by
  intro p q hq
  classical
  rcases Finset.mem_union.1 (support_add hq) with h | h
  exacts [hf p q h, hg p q h]

/-- The identity has degree zero. -/
theorem isHomogeneous_id : IsHomogeneous gr gr 0 (LinearMap.id : (B →₀ ZMod 2) →ₗ[ZMod 2] _) := by
  intro p q hq
  rw [Finset.mem_singleton.1 (support_single_subset hq), add_zero]

/-- A multiple of a homogeneous map is homogeneous. -/
theorem IsHomogeneous.smul' {c : ℤ} (a : ZMod 2) {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' c f) : IsHomogeneous gr gr' c (a • f) :=
  fun p q hq => hf p q (support_smul hq)

/-- The part of degree `k` of a linear map between graded spans. -/
def homPart (gr : B → ℤ) (gr' : B' → ℤ) (k : ℤ)
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun p => (f (single p 1)).filter (gr' · = gr p + k)

/-- The part of one degree on a basis element. -/
theorem homPart_single (k : ℤ) (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (p : B) :
    homPart gr gr' k f (single p 1) = (f (single p 1)).filter (gr' · = gr p + k) := by
  simp [homPart]

/-- The part of degree `k` is homogeneous of degree `k`. -/
theorem isHomogeneous_homPart (k : ℤ) (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    IsHomogeneous gr gr' k (homPart gr gr' k f) := by
  intro p q hq
  rw [homPart_single, support_filter] at hq
  exact (Finset.mem_filter.1 hq).2

/-- A homogeneous map is its own part. -/
theorem homPart_eq_self {k : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' k f) : homPart gr gr' k f = f := by
  refine lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, homPart_single]
  exact (filter_eq_self_iff _ _).2 fun q hq => hf p q (mem_support_iff.2 hq)

/-- The part of one degree is additive in the map. -/
theorem homPart_add (k : ℤ) (f g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    homPart gr gr' k (f + g) = homPart gr gr' k f + homPart gr gr' k g := by
  refine lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [homPart_single, filter_add]

/-- A homogeneous map after a part is the part of the composite. -/
theorem homPart_comp_left {c k l : ℤ} {f : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
    (hf : IsHomogeneous gr' gr'' c f) (g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))
    (h : k + c = l) : homPart gr gr'' l (f ∘ₗ g) = f ∘ₗ homPart gr gr' k g := by
  refine lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, homPart_single]
  rw [← filter_apply hf, ← h, add_assoc]

/-- A part after a homogeneous map is the part of the composite. -/
theorem homPart_comp_right {c k l : ℤ} (f : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2))
    {g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hg : IsHomogeneous gr gr' c g)
    (h : c + k = l) : homPart gr gr'' l (f ∘ₗ g) = homPart gr' gr'' k f ∘ₗ g := by
  refine lhom_ext' fun p => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, homPart_single]
  have hv : g (single p 1) ∈ supported (ZMod 2) (ZMod 2) {q | gr' q = gr p + c} := hg p
  rw [supported_eq_span_single] at hv
  generalize g (single p 1) = v at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    rw [homPart_single, show gr' q = gr p + c from hq, add_assoc, h]
  | zero => simp [Finsupp.filter_zero]
  | add x y _ _ hx hy => rw [map_add, filter_add, hx, hy, map_add]
  | smul a x _ hx => rw [map_smul, filter_smul, hx, map_smul]

end Degree

/-- A chain map of vector spaces with endomorphisms of square zero that sends cycles to boundaries
is null homotopic. -/
theorem exists_linearHomotopy {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : V →ₗ[K] V) (d' : W →ₗ[K] W) (f : V →ₗ[K] W)
    (hd : d ∘ₗ d = 0) (hf : f ∘ₗ d = d' ∘ₗ f)
    (hb : ∀ z, d z = 0 → f z ∈ LinearMap.range d') :
    ∃ h : V →ₗ[K] W, f = d' ∘ₗ h + h ∘ₗ d := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (LinearMap.range d)
  obtain ⟨X', hX'⟩ := Submodule.exists_isCompl (LinearMap.range d')
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective d.rangeRestrict
    (LinearMap.range_rangeRestrict d)
  obtain ⟨σ', hσ'⟩ := LinearMap.exists_rightInverse_of_surjective d'.rangeRestrict
    (LinearMap.range_rangeRestrict d')
  let S := σ ∘ₗ (LinearMap.range d).projectionOnto X hX
  let S' := σ' ∘ₗ (LinearMap.range d').projectionOnto X' hX'
  have hS : ∀ v ∈ LinearMap.range d, d (S v) = v := fun v hv =>
    (congrArg Subtype.val (LinearMap.congr_fun hσ _)).trans
      (congrArg Subtype.val (Submodule.projectionOnto_apply_left hX ⟨v, hv⟩))
  have hS' : ∀ v ∈ LinearMap.range d', d' (S' v) = v := fun v hv =>
    (congrArg Subtype.val (LinearMap.congr_fun hσ' _)).trans
      (congrArg Subtype.val (Submodule.projectionOnto_apply_left hX' ⟨v, hv⟩))
  have hdd : ∀ v, d (d v) = 0 := fun v => LinearMap.congr_fun hd v
  clear_value S S'
  refine ⟨S' ∘ₗ f ∘ₗ (LinearMap.id - S ∘ₗ d) ∘ₗ (LinearMap.id - d ∘ₗ S) + f ∘ₗ S,
    LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  have hcyc : ∀ u, d (u - S (d u)) = 0 := fun u => by
    rw [map_sub, hS _ (LinearMap.mem_range_self d u), sub_self]
  rw [map_add, hS' _ (hb _ (hcyc _)), hS _ (LinearMap.mem_range_self d v), sub_self, map_zero,
    map_zero, sub_zero, map_zero, map_zero, zero_add, ← LinearMap.comp_apply d' f, ← hf,
    LinearMap.comp_apply]
  simp only [map_sub, hdd, sub_zero]
  abel

/-- A graded complex over `F₂[U]` on basis elements in which `U` has a right inverse of degree two
and every element is killed by a power of `U`. -/
structure Tower (B : Type*) where
  /-- The differential. -/
  d : Module.End (ZMod 2) (B →₀ ZMod 2)
  /-- The variable. -/
  U : Module.End (ZMod 2) (B →₀ ZMod 2)
  /-- A right inverse of the variable. -/
  S : Module.End (ZMod 2) (B →₀ ZMod 2)
  /-- The grading. -/
  gr : B → ℤ
  /-- The differential squares to zero. -/
  d_sq : ∀ v, d (d v) = 0
  /-- The variable commutes with the differential. -/
  U_d : ∀ v, U (d v) = d (U v)
  /-- `S` is a right inverse. -/
  U_S : ∀ v, U (S v) = v
  /-- Every element is killed by a power of `U`. -/
  exists_pow_eq_zero : ∀ v, ∃ n : ℕ, (U ^ n) v = 0
  /-- The differential lowers the degree by one. -/
  d_hom : IsHomogeneous gr gr (-1) d
  /-- The variable lowers the degree by two. -/
  U_hom : IsHomogeneous gr gr (-2) U
  /-- `S` raises the degree by two. -/
  S_hom : IsHomogeneous gr gr 2 S

namespace Tower

variable {B B' : Type*} (T : Tower B) (T' : Tower B')

/-- The elements of degree `e`. -/
abbrev deg (e : ℤ) : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) {p | T.gr p = e}

/-- Powers of `U` commute with the differential. -/
theorem pow_U_d (n : ℕ) (v : B →₀ ZMod 2) : (T.U ^ n) (T.d v) = T.d ((T.U ^ n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, T.U_d, ih]

/-- Powers of `U` undo those of `S`. -/
theorem pow_U_pow_S (n : ℕ) (v : B →₀ ZMod 2) : (T.U ^ n) ((T.S ^ n) v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ T.U, pow_succ' T.S, Module.End.mul_apply, Module.End.mul_apply,
      T.U_S, ih]

/-- Powers of `U` have even degree. -/
theorem pow_U_hom (n : ℕ) : IsHomogeneous T.gr T.gr (-2 * n) (T.U ^ n) := by
  induction n with
  | zero => intro p q hq; rw [Finset.mem_singleton.1 (support_single_subset hq)]; simp
  | succ n ih => rw [pow_succ]; exact IsHomogeneous.comp' ih T.U_hom (by push_cast; ring)

/-- Powers of `S` have even degree. -/
theorem pow_S_hom (n : ℕ) : IsHomogeneous T.gr T.gr (2 * n) (T.S ^ n) := by
  induction n with
  | zero => intro p q hq; rw [Finset.mem_singleton.1 (support_single_subset hq)]; simp
  | succ n ih => rw [pow_succ]; exact IsHomogeneous.comp' ih T.S_hom (by push_cast; ring)

/-- A power of `U` beyond one that kills an element kills it. -/
theorem pow_U_eq_zero_of_le {m n : ℕ} (h : m ≤ n) {v : B →₀ ZMod 2} (hv : (T.U ^ m) v = 0) :
    (T.U ^ n) v = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, Module.End.mul_apply, hv, map_zero]

/-- A linear map that commutes with the differentials, with `U` and has degree `c`. -/
structure IsChainMap (c : ℤ) (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop where
  /-- It commutes with the differentials. -/
  map_d : ∀ v, f (T.d v) = T'.d (f v)
  /-- It commutes with the variables. -/
  map_U : ∀ v, f (T.U v) = T'.U (f v)
  /-- It is homogeneous. -/
  hom : IsHomogeneous T.gr T'.gr c f

/-- Two maps of degree `c` are homotopic by an equivariant homotopy of degree `c + 1`. -/
def IsHomotopicMap (c : ℤ) (f g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop :=
  ∃ H : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2), H ∘ₗ T.U = T'.U ∘ₗ H ∧
    IsHomogeneous T.gr T'.gr (c + 1) H ∧ f + g = H ∘ₗ T.d + T'.d ∘ₗ H

/-- The element `c` is a class of the sphere: a cycle of degree zero killed by `U` that is not
the boundary of such an element and spans the homology of the kernel of `U`. -/
structure IsSphereClass (c : B →₀ ZMod 2) : Prop where
  /-- It has degree zero. -/
  mem_deg : c ∈ T.deg 0
  /-- It is killed by `U`. -/
  U_eq : T.U c = 0
  /-- It is a cycle. -/
  d_eq : T.d c = 0
  /-- It is no boundary in the kernel of `U`. -/
  not_boundary : ∀ w, T.U w = 0 → T.d w ≠ c
  /-- It spans the homology of the kernel of `U`. -/
  span : ∀ z, T.U z = 0 → T.d z = 0 → ∃ (a : ZMod 2) (w : B →₀ ZMod 2), T.U w = 0 ∧
    z = a • c + T.d w

variable {T T'} {c : B →₀ ZMod 2} {c' : B' →₀ ZMod 2}

/-- A cycle of the kernel of `U` of non-zero degree bounds there, one degree up. -/
theorem exists_boundary_of_ne_zero (hc : T.IsSphereClass c) {e : ℤ} (he : e ≠ 0)
    {z : B →₀ ZMod 2} (hz : z ∈ T.deg e) (hU : T.U z = 0) (hd : T.d z = 0) :
    ∃ w ∈ T.deg (e + 1), T.U w = 0 ∧ T.d w = z := by
  obtain ⟨a, w, hw, rfl⟩ := hc.span z hU hd
  refine ⟨w.filter (T.gr · = e + 1), fun q hq => ?_, ?_, ?_⟩
  · rw [Finset.mem_coe, support_filter] at hq
    exact (Finset.mem_filter.1 hq).2
  · rw [← filter_apply T.U_hom, hw, Finsupp.filter_zero]
  · rw [← filter_apply T.d_hom, show e + 1 + -1 = e by ring]
    have h := (filter_eq_self_iff (fun q => T.gr q = e) _).2
      fun q hq => hz (Finset.mem_coe.2 (mem_support_iff.2 hq))
    rw [filter_add, filter_smul, (filter_eq_zero_iff (fun q => T.gr q = e) c).2
      fun q hq => notMem_support_iff.1 fun h => he (hq.symm.trans (hc.mem_deg h)), smul_zero,
      zero_add] at h
    exact h

/-- The class of the sphere is no boundary at all. -/
theorem IsSphereClass.ne_boundary (hc : T.IsSphereClass c) (v : B →₀ ZMod 2) : T.d v ≠ c := by
  intro hv
  set w := v.filter (T.gr · = 1) with hw
  have hwd : w ∈ T.deg 1 := fun q hq => by
    rw [Finset.mem_coe, support_filter] at hq
    exact (Finset.mem_filter.1 hq).2
  have hdw : T.d w = c := by
    rw [hw, ← filter_apply T.d_hom, hv]
    exact (filter_eq_self_iff _ _).2 fun q hq => hc.mem_deg (mem_support_iff.2 hq)
  clear_value w
  clear hw hv v
  obtain ⟨n, hn⟩ := T.exists_pow_eq_zero w
  induction n generalizing w with
  | zero => exact hc.not_boundary w (by rw [show w = 0 from hn, map_zero]) hdw
  | succ n ih =>
    cases n with
    | zero => exact hc.not_boundary w (by simpa using hn) hdw
    | succ n =>
      obtain ⟨u, hud, huU, hu⟩ := exists_boundary_of_ne_zero hc
        (e := 1 + -2 * ((n + 1 : ℕ) : ℤ)) (by omega) (apply_mem_supported (T.pow_U_hom (n + 1)) hwd)
        (by rw [← Module.End.mul_apply, ← pow_succ', hn])
        (by rw [← T.pow_U_d, hdw, pow_succ, Module.End.mul_apply, hc.U_eq, map_zero])
      refine ih (w := w - T.d ((T.S ^ (n + 1)) u)) ?_ ?_ ?_
      · refine sub_mem hwd ?_
        have := apply_mem_supported T.d_hom (apply_mem_supported (T.pow_S_hom (n + 1)) hud)
        convert this using 4
        ring
      · rw [map_sub, T.d_sq, sub_zero, hdw]
      · rw [map_sub, T.pow_U_d, pow_U_pow_S, hu, sub_self]

/-- Over the sphere a cycle of degree zero in the kernel of `U` is a multiple of the class. -/
theorem IsSphereClass.exists_eq (hc : T.IsSphereClass c) {z : B →₀ ZMod 2} (hU : T.U z = 0)
    (hd : T.d z = 0) (hz : ∀ w, T.U w = 0 → T.d w ≠ z) :
    ∃ w, T.U w = 0 ∧ z + c = T.d w := by
  obtain ⟨a, w, hw, rfl⟩ := hc.span z hU hd
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · exact absurd (by simp) (hz w hw)
  · exact ⟨w, hw, by rw [one_smul, add_right_comm, ZModModule.add_self, zero_add]⟩

/-- The cycles `c k` of degree `2 k` of a tower over the class of the sphere. -/
theorem IsSphereClass.exists_seq (hc : T.IsSphereClass c) :
    ∃ s : ℕ → B →₀ ZMod 2, s 0 = c ∧ (∀ k : ℕ, T.U (s (k + 1)) = s k) ∧ (∀ k, T.d (s k) = 0) ∧
      ∀ k : ℕ, s k ∈ T.deg (2 * k) := by
  have step : ∀ (k : ℕ) (u : B →₀ ZMod 2), T.d u = 0 → u ∈ T.deg (2 * k) →
      ∃ u', T.U u' = u ∧ T.d u' = 0 ∧ u' ∈ T.deg (2 * (k + 1 : ℕ)) := by
    intro k u hu hk
    have hS := apply_mem_supported T.S_hom hk
    obtain ⟨w, hwd, hwU, hw⟩ := exists_boundary_of_ne_zero hc (e := 2 * (k : ℤ) + 2 + -1)
      (by omega) (apply_mem_supported T.d_hom hS) (by rw [T.U_d, T.U_S, hu]) (T.d_sq _)
    refine ⟨T.S u - w, by rw [map_sub, T.U_S, hwU, sub_zero], by rw [map_sub, hw, sub_self],
      sub_mem ?_ ?_⟩
    · convert hS using 4; push_cast; ring
    · convert hwd using 4; push_cast; ring
  choose next h1 h2 h3 using step
  let s : ∀ k : ℕ, {u : B →₀ ZMod 2 // T.d u = 0 ∧ u ∈ T.deg (2 * k)} :=
    Nat.rec ⟨c, hc.d_eq, by simpa using hc.mem_deg⟩
      fun k u => ⟨next k u.1 u.2.1 u.2.2, h2 k _ _ _, h3 k _ _ _⟩
  exact ⟨fun k => (s k).1, rfl, fun k => h1 k _ _ _, fun k => (s k).2.1, fun k => (s k).2.2⟩

/-- A functional of degree zero vanishing on boundaries with value one on the class. -/
theorem IsSphereClass.exists_functional (hc : T.IsSphereClass c) :
    ∃ φ : (B →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2, φ c = 1 ∧ (∀ v, φ (T.d v) = 0) ∧
      ∀ p, T.gr p ≠ 0 → φ (single p 1) = 0 := by
  obtain ⟨ψ, hψc, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range T.d) (x := c) (fun ⟨v, hv⟩ => hc.ne_boundary v hv) inferInstance
  have hψd : ∀ v, ψ (T.d v) = 0 := fun v =>
    (Submodule.mem_bot (ZMod 2)).1 (hψ ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self T.d v))
  let φ : (B →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    linearCombination (ZMod 2) fun p => if T.gr p = 0 then ψ (single p 1) else 0
  have hφ : ∀ e, ∀ v ∈ T.deg e, φ v = if e = 0 then ψ v else 0 := by
    intro e v hv
    rw [deg, supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨p, hp, rfl⟩ := hx; simp [φ, show T.gr p = e from hp]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
    | smul a x _ hx => rw [map_smul, hx]; split_ifs <;> simp
  refine ⟨φ, ?_, fun v => ?_, fun p hp => by simp [φ, hp]⟩
  · rw [hφ 0 c hc.mem_deg, if_pos rfl]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hψc
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, map_add, hu, hw, add_zero]
    | single p a =>
      rw [← smul_single_one p a, map_smul, map_smul, hφ (T.gr p + -1) _
        (apply_mem_supported T.d_hom (single_mem_supported _ _ rfl))]
      split_ifs <;> simp [hψd]

/-- A map of degree zero between towers over the sphere carrying the class to the class. -/
theorem exists_chainMap (hc : T.IsSphereClass c) (hc' : T'.IsSphereClass c') :
    ∃ f, T.IsChainMap T' 0 f ∧ f c = c' := by
  obtain ⟨φ, hφc, hφd, hφ0⟩ := hc.exists_functional
  obtain ⟨s, hs0, hsU, hsd, hsdeg⟩ := hc'.exists_seq
  let f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) := linearCombination (ZMod 2) fun p =>
    φ ((T.U ^ (T.gr p / 2).toNat) (single p 1)) • s (T.gr p / 2).toNat
  have hφe : ∀ e, e ≠ 0 → ∀ v ∈ T.deg e, φ v = 0 := by
    intro e he v hv
    rw [deg, supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨p, hp, rfl⟩ := hx; exact hφ0 p ((show T.gr p = e from hp).trans_ne he)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have hf : ∀ e, ∀ v ∈ T.deg e,
      f v = φ ((T.U ^ (e / 2).toNat) v) • s (e / 2).toNat := by
    intro e v hv
    rw [deg, supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨p, hp, rfl⟩ := hx; simp [f, show T.gr p = e from hp]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, map_add, add_smul]
    | smul a x _ hx => rw [map_smul, hx, map_smul, map_smul, smul_smul, smul_eq_mul]
  have hp : ∀ p, single p (1 : ZMod 2) ∈ T.deg (T.gr p) := fun p => single_mem_supported _ _ rfl
  refine ⟨f, ⟨fun v => ?_, fun v => ?_, fun p q hq => ?_⟩, by
    rw [hf 0 c hc.mem_deg]; simp [hφc, hs0]⟩
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p a =>
      rw [← smul_single_one p a, map_smul, map_smul, map_smul, map_smul, hf _ _ (hp p),
        map_smul T'.d, hsd, smul_zero, hf _ _ (apply_mem_supported T.d_hom (hp p)), T.pow_U_d,
        hφd, zero_smul]
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p a =>
      rw [← smul_single_one p a, map_smul, map_smul, map_smul, map_smul, hf _ _ (hp p),
        map_smul T'.U, hf _ _ (apply_mem_supported T.U_hom (hp p))]
      refine congrArg (a • ·) ?_
      by_cases h : 2 ≤ T.gr p
      · rw [show (T.gr p / 2).toNat = ((T.gr p + -2) / 2).toNat + 1 by omega, hsU, pow_succ,
          Module.End.mul_apply]
      · rw [show (T.gr p / 2).toNat = 0 by omega,
          show ((T.gr p + -2) / 2).toNat = 0 by omega, hs0, hc'.U_eq, smul_zero, pow_zero,
          Module.End.one_apply, hφe _ (by omega) _ (apply_mem_supported T.U_hom (hp p)),
          zero_smul]
  · rw [hf _ _ (hp p)] at hq
    by_contra hne
    refine (Finsupp.mem_support_iff.1 hq) ?_
    rw [Finsupp.smul_apply]
    by_cases h0 : T.gr p + -2 * ((T.gr p / 2).toNat : ℤ) = 0
    · rw [notMem_support_iff.1 fun hh => hne ?_, smul_zero]
      have : T'.gr q = 2 * ((T.gr p / 2).toNat : ℤ) := hsdeg _ hh
      omega
    · rw [hφe _ h0 _ (apply_mem_supported (T.pow_U_hom _) (hp p)), zero_smul]

/-- The maps `G n` after the powers `U ^ n`, added up. -/
def sumMap (T : Tower B) (G : ℕ → (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) :
    (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun p =>
    ∑ n ∈ Finset.range (T.exists_pow_eq_zero (single p 1)).choose, G n ((T.U ^ n) (single p 1))

/-- The sum may be cut at any power that kills the element. -/
theorem sumMap_apply (G : ℕ → (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (v : B →₀ ZMod 2)
    {N : ℕ} (hN : (T.U ^ N) v = 0) :
    T.sumMap G v = ∑ n ∈ Finset.range N, G n ((T.U ^ n) v) := by
  have key : ∀ v, ∀ N ≤ (N : ℕ), (T.U ^ N) v = 0 → ∀ M, N ≤ M →
      ∑ n ∈ Finset.range M, G n ((T.U ^ n) v) = ∑ n ∈ Finset.range N, G n ((T.U ^ n) v) := by
    intro v N _ hN M hM
    refine (Finset.sum_subset (Finset.range_mono hM) fun n _ hn => ?_).symm
    rw [T.pow_U_eq_zero_of_le (by simpa using hn) hN, map_zero]
  let g : B → ℕ := fun p => (T.exists_pow_eq_zero (single p 1)).choose
  set M := max N (v.support.sup g) with hM
  rw [← key v N le_rfl hN M (le_max_left _ _)]
  conv_rhs => enter [2, n]; rw [← sum_single v, Finsupp.sum, map_sum, map_sum]
  rw [Finset.sum_comm, sumMap, linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← key _ _ le_rfl (T.exists_pow_eq_zero (single p 1)).choose_spec M
    ((Finset.le_sup (f := g) hp).trans (le_max_right _ _)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← smul_single_one p (v p), map_smul, map_smul]

/-- A sum of maps of the right degrees is homogeneous. -/
theorem sumMap_hom {m : ℤ} {G : ℕ → (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hG : ∀ n : ℕ, IsHomogeneous T.gr T'.gr (m + 2 * n) (G n)) :
    IsHomogeneous T.gr T'.gr m (T.sumMap G) := by
  intro p
  rw [T.sumMap_apply G _ (T.exists_pow_eq_zero (single p 1)).choose_spec]
  refine fun q hq => ?_
  classical
  obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.1 (support_finsetSum hq)
  have := IsHomogeneous.comp' (hG n) (T.pow_U_hom n) (e := m) (by ring) p q hn
  exact this

/-- A chain map that is null homologous on the kernels of `U` is, after a homotopy, a map that
vanishes there. -/
theorem exists_homotopy_kernel {m : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : T.IsChainMap T' m f)
    (hb : ∀ z, T.U z = 0 → T.d z = 0 → ∃ w, T'.U w = 0 ∧ T'.d w = f z) :
    ∃ H, (∀ v, H (T.U v) = T'.U (H v)) ∧ IsHomogeneous T.gr T'.gr (m + 1) H ∧
      ∀ z, T.U z = 0 → f z + T'.d (H z) + H (T.d z) = 0 := by
  let dZ : LinearMap.ker T.U →ₗ[ZMod 2] LinearMap.ker T.U :=
    T.d.restrict fun v hv => by simp [LinearMap.mem_ker.1 hv, T.U_d]
  let dZ' : LinearMap.ker T'.U →ₗ[ZMod 2] LinearMap.ker T'.U :=
    T'.d.restrict fun v hv => by simp [LinearMap.mem_ker.1 hv, T'.U_d]
  let fZ : LinearMap.ker T.U →ₗ[ZMod 2] LinearMap.ker T'.U :=
    f.restrict fun v hv => by simp [LinearMap.mem_ker.1 hv, ← hf.map_U]
  obtain ⟨h₀, hh₀⟩ := exists_linearHomotopy dZ dZ' fZ
    (LinearMap.ext fun v => Subtype.ext (T.d_sq v.1))
    (LinearMap.ext fun v => Subtype.ext (hf.map_d v.1))
    fun z hz => by
      obtain ⟨w, hw, hwd⟩ := hb z.1 z.2 (congrArg Subtype.val hz)
      exact ⟨⟨w, hw⟩, Subtype.ext hwd⟩
  let π : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) := LinearMap.id + T.S ∘ₗ T.U
  have hπU : ∀ v, T.U (π v) = 0 := fun v => by simp [π, T.U_S, ZModModule.add_self]
  have hπ : ∀ z, T.U z = 0 → π z = z := fun z hz => by simp [π, hz]
  have hπhom : IsHomogeneous T.gr T.gr 0 π :=
    IsHomogeneous.add' isHomogeneous_id (IsHomogeneous.comp' T.S_hom T.U_hom (by ring))
  let h' : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) :=
    (LinearMap.ker T'.U).subtype ∘ₗ h₀ ∘ₗ π.codRestrict _ hπU
  let h := homPart T.gr T'.gr (m + 1) h'
  have hU : ∀ v, T'.U (h v) = 0 := by
    have e : T'.U ∘ₗ h' = 0 := LinearMap.ext fun v => (h₀ (π.codRestrict _ hπU v)).2
    have e2 := homPart_comp_left (gr := T.gr) (k := m + 1) T'.U_hom h' rfl
    rw [e] at e2
    intro v
    rw [show T'.U (h v) = (T'.U ∘ₗ homPart T.gr T'.gr (m + 1) h') v from rfl, ← e2,
      homPart_eq_self (fun p q hq => by simp at hq)]
    rfl
  have hid : f ∘ₗ π = T'.d ∘ₗ h ∘ₗ π + h ∘ₗ (T.d ∘ₗ π) := by
    have e : f ∘ₗ π = T'.d ∘ₗ h' ∘ₗ π + h' ∘ₗ (T.d ∘ₗ π) := LinearMap.ext fun v => by
      have e := congrArg Subtype.val (LinearMap.congr_fun hh₀ ⟨π v, hπU v⟩)
      have h1 : (π.codRestrict _ hπU) (π v) = (⟨π v, hπU v⟩ : LinearMap.ker T.U) :=
        Subtype.ext (hπ _ (hπU v))
      have h2 : (π.codRestrict _ hπU) (T.d (π v)) = dZ ⟨π v, hπU v⟩ :=
        Subtype.ext (hπ _ (by rw [T.U_d, hπU, map_zero]))
      simp only [h', LinearMap.add_apply, LinearMap.comp_apply, h1, h2]
      exact e
    calc f ∘ₗ π = homPart T.gr T'.gr m (f ∘ₗ π) :=
          (homPart_eq_self (IsHomogeneous.comp' hf.hom hπhom (zero_add m))).symm
      _ = _ := by
        rw [e, homPart_add, homPart_comp_left T'.d_hom (h' ∘ₗ π) (k := m + 1) (by ring),
          homPart_comp_right h' hπhom (k := m + 1) (by ring),
          homPart_comp_right h' (IsHomogeneous.comp' T.d_hom hπhom (zero_add (-1))) (k := m + 1)
            (by ring)]
  let H := T.sumMap fun n => (T'.S ^ n) ∘ₗ h ∘ₗ π
  have hHz : ∀ z, T.U z = 0 → H z = h z := fun z hz => by
    simp [H, T.sumMap_apply _ z (N := 1) (by simpa using hz), hπ z hz]
  refine ⟨H, fun v => ?_, sumMap_hom fun n => IsHomogeneous.comp' (T'.pow_S_hom n)
    (IsHomogeneous.comp' (isHomogeneous_homPart _ _) hπhom (zero_add _)) rfl, fun z hz => ?_⟩
  · obtain ⟨N, hN⟩ := T.exists_pow_eq_zero v
    simp only [H]
    rw [T.sumMap_apply _ v (N := N + 1) (T.pow_U_eq_zero_of_le (Nat.le_succ N) hN),
      T.sumMap_apply _ (T.U v) (N := N) (by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact T.pow_U_eq_zero_of_le (Nat.le_succ N) hN),
      Finset.sum_range_succ', map_add, map_sum]
    simp only [LinearMap.comp_apply, pow_zero, Module.End.one_apply, hU, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_succ' T'.S, Module.End.mul_apply, T'.U_S, pow_succ T.U, Module.End.mul_apply]
  · have e := LinearMap.congr_fun hid z
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hπ z hz] at e
    rw [hHz z hz, hHz _ (by rw [T.U_d, hz, map_zero]), e, add_assoc, ZModModule.add_self]

/-- A chain map of non-negative degree that is null homologous on the kernels of `U` is null
homotopic. -/
theorem exists_nullHomotopy (hc : T.IsSphereClass c) (hc' : T'.IsSphereClass c') {m : ℤ}
    (hm : 0 ≤ m) {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hf : T.IsChainMap T' m f)
    (hb : ∀ z, T.U z = 0 → T.d z = 0 → ∃ w, T'.U w = 0 ∧ T'.d w = f z) :
    ∃ H, (∀ v, H (T.U v) = T'.U (H v)) ∧ IsHomogeneous T.gr T'.gr (m + 1) H ∧
      ∀ v, f v = T'.d (H v) + H (T.d v) := by
  have step : ∀ (n : ℕ) (g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)),
      (T.IsChainMap T' (m + 2 * n) g ∧
        ∀ z, T.U z = 0 → T.d z = 0 → ∃ w, T'.U w = 0 ∧ T'.d w = g z) →
      ∃ K g' : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2), (∀ v, K (T.U v) = T'.U (K v)) ∧
        IsHomogeneous T.gr T'.gr (m + 2 * n + 1) K ∧
        (∀ v, g v = T'.d (K v) + K (T.d v) + g' (T.U v)) ∧
        T.IsChainMap T' (m + 2 * (n + 1 : ℕ)) g' ∧
          ∀ z, T.U z = 0 → T.d z = 0 → ∃ w, T'.U w = 0 ∧ T'.d w = g' z := by
    rintro n g ⟨hg, hgb⟩
    obtain ⟨K, hKU, hKh, hK⟩ := exists_homotopy_kernel hg hgb
    let r := g + T'.d ∘ₗ K + K ∘ₗ T.d
    have hr : T.IsChainMap T' (m + 2 * n) r := by
      refine ⟨fun v => ?_, fun v => ?_, IsHomogeneous.add' (IsHomogeneous.add' hg.hom
        (IsHomogeneous.comp' T'.d_hom hKh (by ring))) (IsHomogeneous.comp' hKh T.d_hom (by ring))⟩
      · simp [r, hg.map_d, T.d_sq, T'.d_sq]
      · simp [r, hg.map_U, hKU, ← T.U_d, ← T'.U_d]
    let g' := r ∘ₗ T.S
    have hg'U : ∀ v, g' (T.U v) = r v := fun v => by
      have h0 : r (v + T.S (T.U v)) = 0 :=
        hK _ (by rw [map_add, T.U_S, ZModModule.add_self])
      rw [map_add] at h0
      exact (eq_of_sub_eq_zero (by rwa [ZModModule.sub_eq_add])).symm
    have hg' : T.IsChainMap T' (m + 2 * (n + 1 : ℕ)) g' := by
      refine ⟨fun v => ?_, fun v => ?_,
        IsHomogeneous.comp' hr.hom T.S_hom (by push_cast; ring)⟩
      · calc g' (T.d v) = g' (T.U (T.d (T.S v))) := by rw [T.U_d, T.U_S]
          _ = T'.d (g' v) := by rw [hg'U, hr.map_d]; rfl
      · rw [hg'U, ← LinearMap.comp_apply T'.U g']
        show r v = T'.U (r (T.S v))
        rw [← hr.map_U, T.U_S]
    refine ⟨K, g', hKU, hKh, fun v => ?_, hg', fun z hzU hzd => ?_⟩
    · rw [hg'U]
      show g v = _ + (g v + T'.d (K v) + K (T.d v))
      rw [add_assoc (g v), add_comm (g v), ← add_assoc, ZModModule.add_self, zero_add]
    · obtain ⟨a, w, hw, rfl⟩ := hc.span z hzU hzd
      obtain ⟨u, -, huU, hud⟩ := exists_boundary_of_ne_zero hc'
        (e := 0 + (m + 2 * ((n + 1 : ℕ) : ℤ))) (by omega)
        (apply_mem_supported hg'.hom hc.mem_deg)
        (by rw [← hg'.map_U, hc.U_eq, map_zero]) (by rw [← hg'.map_d, hc.d_eq, map_zero])
      exact ⟨a • u + g' w, by rw [map_add, map_smul, huU, smul_zero, zero_add, ← hg'.map_U, hw,
        map_zero], by rw [map_add, map_smul, hud, ← hg'.map_d, map_add, map_smul]⟩
  choose K g' hKU hKh hsplit hg' hg'b using step
  let F : ∀ n : ℕ, {g // T.IsChainMap T' (m + 2 * (n : ℕ)) g ∧
      ∀ z, T.U z = 0 → T.d z = 0 → ∃ w, T'.U w = 0 ∧ T'.d w = g z} :=
    Nat.rec ⟨f, by simpa using hf, hb⟩
      fun n g => ⟨g' n g.1 g.2, hg' n g.1 g.2, hg'b n g.1 g.2⟩
  let L : ℕ → (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2) := fun n => K n (F n).1 (F n).2
  have hF : ∀ (N : ℕ) v, f v = ∑ n ∈ Finset.range N, (T'.d (L n ((T.U ^ n) v)) +
      L n ((T.U ^ n) (T.d v))) + (F N).1 ((T.U ^ N) v) := by
    intro N v
    induction N with
    | zero => simp [F]
    | succ N ih =>
      rw [ih, Finset.sum_range_succ, add_assoc, hsplit N (F N).1 (F N).2, T.pow_U_d,
        pow_succ' T.U N, Module.End.mul_apply]
  refine ⟨T.sumMap L, fun v => ?_, sumMap_hom fun n => ?_, fun v => ?_⟩
  · obtain ⟨N, hN⟩ := T.exists_pow_eq_zero v
    rw [T.sumMap_apply L v hN, T.sumMap_apply L (T.U v) (N := N) (by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact T.pow_U_eq_zero_of_le (Nat.le_succ N) hN), map_sum]
    exact Finset.sum_congr rfl fun n _ => by
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hKU]
  · convert hKh n (F n).1 (F n).2 using 1
    ring
  · obtain ⟨N, hN⟩ := T.exists_pow_eq_zero v
    rw [hF N v, hN, map_zero, add_zero, T.sumMap_apply L v hN,
      T.sumMap_apply L (T.d v) (N := N) (by rw [T.pow_U_d, hN, map_zero]), map_sum,
      ← Finset.sum_add_distrib]

/-- Two maps of degree zero between towers over the sphere that agree on the class up to a
boundary are homotopic. -/
theorem exists_homotopy (hc : T.IsSphereClass c) (hc' : T'.IsSphereClass c')
    {f g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hf : T.IsChainMap T' 0 f)
    (hg : T.IsChainMap T' 0 g) (h : ∃ w, T'.U w = 0 ∧ f c + g c = T'.d w) :
    T.IsHomotopicMap T' 0 f g := by
  obtain ⟨w, hwU, hwd⟩ := h
  have hfg : T.IsChainMap T' 0 (f + g) := ⟨fun v => by simp [hf.map_d, hg.map_d],
    fun v => by simp [hf.map_U, hg.map_U], IsHomogeneous.add' hf.hom hg.hom⟩
  obtain ⟨H, hU, hh, hH⟩ := exists_nullHomotopy hc hc' le_rfl hfg fun z hzU hzd => by
    obtain ⟨a, u, hu, rfl⟩ := hc.span z hzU hzd
    exact ⟨a • w + (f + g) u, by rw [map_add, map_smul, hwU, smul_zero, zero_add, ← hfg.map_U,
      hu, map_zero], by rw [map_add, map_smul, ← hfg.map_d, ← hwd, map_add, map_smul]; rfl⟩
  exact ⟨H, LinearMap.ext hU, hh, LinearMap.ext fun v => (hH v).trans (add_comm _ _)⟩

/-- The composite of chain maps of degree zero. -/
theorem IsChainMap.comp {B'' : Type*} {T'' : Tower B''}
    {f : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
    {g : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)} (hf : T'.IsChainMap T'' 0 f)
    (hg : T.IsChainMap T' 0 g) : T.IsChainMap T'' 0 (f ∘ₗ g) :=
  ⟨fun v => by simp [hg.map_d, hf.map_d], fun v => by simp [hg.map_U, hf.map_U],
    IsHomogeneous.comp' hf.hom hg.hom (add_zero 0)⟩

/-- The identity is a chain map. -/
theorem isChainMap_id : T.IsChainMap T 0 LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl, isHomogeneous_id⟩

/-- Maps of degree zero with a homotopy inverse carry the class to the class. -/
theorem isSphereClass_eq (hc : T.IsSphereClass c) (hc' : T'.IsSphereClass c')
    {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} (hf : T.IsChainMap T' 0 f)
    (hg : T'.IsChainMap T 0 g) (hgf : T.IsHomotopicMap T 0 (g ∘ₗ f) LinearMap.id) :
    ∃ w, T'.U w = 0 ∧ f c + c' = T'.d w := by
  refine hc'.exists_eq (by rw [← hf.map_U, hc.U_eq, map_zero])
    (by rw [← hf.map_d, hc.d_eq, map_zero]) fun w hw hwc => ?_
  obtain ⟨H, hHU, -, hH⟩ := hgf
  have e := LinearMap.congr_fun hH c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hc.d_eq, map_zero,
    zero_add, ← hwc, hg.map_d] at e
  refine hc.not_boundary (g w + H c) ?_ ?_
  · have := LinearMap.congr_fun hHU c
    simp only [LinearMap.comp_apply, hc.U_eq, map_zero] at this
    rw [map_add, ← hg.map_U, hw, map_zero, ← this, add_zero]
  · rw [map_add, ← e, ← add_assoc, ZModModule.add_self, zero_add]

/-- A chain map of degree zero with a homotopy inverse carries a class of the sphere to one. -/
theorem IsSphereClass.map (hc : T.IsSphereClass c)
    {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} (hf : T.IsChainMap T' 0 f)
    (hg : T'.IsChainMap T 0 g) (hgf : T.IsHomotopicMap T 0 (g ∘ₗ f) LinearMap.id)
    (hfg : T'.IsHomotopicMap T' 0 (f ∘ₗ g) LinearMap.id) : T'.IsSphereClass (f c) := by
  refine ⟨apply_mem_supported (e := 0) hf.hom hc.mem_deg,
    by rw [← hf.map_U, hc.U_eq, map_zero], by rw [← hf.map_d, hc.d_eq, map_zero],
    fun w hw hwc => ?_, fun z hzU hzd => ?_⟩
  · obtain ⟨H, hHU, -, hH⟩ := hgf
    have e := LinearMap.congr_fun hH c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hc.d_eq, map_zero,
      zero_add, ← hwc, hg.map_d] at e
    refine hc.not_boundary (g w + H c) ?_ ?_
    · have := LinearMap.congr_fun hHU c
      simp only [LinearMap.comp_apply, hc.U_eq, map_zero] at this
      rw [map_add, ← hg.map_U, hw, map_zero, ← this, add_zero]
    · rw [map_add, ← e, ← add_assoc, ZModModule.add_self, zero_add]
  · obtain ⟨H, hHU, -, hH⟩ := hfg
    obtain ⟨a, w, hwU, hgz⟩ := hc.span (g z) (by rw [← hg.map_U, hzU, map_zero])
      (by rw [← hg.map_d, hzd, map_zero])
    refine ⟨a, f w + H z, ?_, ?_⟩
    · have := LinearMap.congr_fun hHU z
      simp only [LinearMap.comp_apply, hzU, map_zero] at this
      rw [map_add, ← hf.map_U, hwU, map_zero, ← this, add_zero]
    · have e := LinearMap.congr_fun hH z
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hzd, map_zero,
        zero_add, hgz, map_add, map_smul, hf.map_d] at e
      rw [map_add, ← e, ← add_assoc, ← add_assoc, ZModModule.add_self, zero_add]

end Tower

end KnotFloer.SurgeryFormula
