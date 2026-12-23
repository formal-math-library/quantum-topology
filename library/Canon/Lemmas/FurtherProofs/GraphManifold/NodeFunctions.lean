/-
Functions on the group of a node that change along half lines.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeKernel
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Functions on the group of a node

A function on the group of a node that is changed by each of the three tori, and by what lies behind
them, in a given way is a crossed homomorphism, so it exists if the changes fit together round the
pair of pants.  There are such functions that change only along half lines of two elements, in given
directions, and have different values on two lines.

## Main results

* `GraphManifold.IsNodeGroup.exists_function`: functions with given changes.
* `GraphManifold.IsNodeGroup.exists_functions`: functions that change along half lines.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G] {p : PantsGroup →* G}

/-- The boundary tori generate the group of the pair of pants times the circle. -/
theorem mem_of_forall_peripheral_mem {K : Subgroup PantsGroup} (h : ∀ j v, peripheral j v ∈ K)
    (x : PantsGroup) : x ∈ K := by
  obtain ⟨w, n⟩ := x
  have hn : (1, n) ∈ K := by simpa [peripheral] using h 0 (.ofAdd ![0, n.toAdd])
  have hj (j : Fin 3) : (boundaryWord j, 1) ∈ K := by
    simpa [peripheral] using h j (.ofAdd ![1, 0])
  suffices (w, 1) ∈ K by simpa using K.mul_mem this hn
  induction w using FreeGroup.induction_on with
  | C1 => exact K.one_mem
  | of j => fin_cases j; exacts [hj 1, hj 2]
  | inv_of j h => simpa using K.inv_mem h
  | mul x y hx hy => simpa using K.mul_mem hx hy

variable (G) in
/-- The group acts on the functions on it by translations. -/
def translation : G →* MulAut (Multiplicative (G → ℤ)) where
  toFun g :=
    { toFun m := .ofAdd fun γ => m.toAdd (γ * g)
      invFun m := .ofAdd fun γ => m.toAdd (γ * g⁻¹)
      left_inv m := by simp
      right_inv m := by simp
      map_mul' _ _ := rfl }
  map_one' := by
    ext m
    simp
  map_mul' g g' := by
    ext m
    simp [mul_assoc]


/-- The change of a function under translations. -/
def coboundary (m : G → ℤ) : G →* Multiplicative (G → ℤ) ⋊[translation G] G where
  toFun s := ⟨.ofAdd fun γ => m γ - m (γ * s), s⟩
  map_one' := SemidirectProduct.ext (by ext; simp) rfl
  map_mul' s s' := SemidirectProduct.ext (funext fun γ => by
    change m γ - m (γ * (s * s')) = m γ - m (γ * s) + (m (γ * s) - m (γ * s * s'))
    rw [mul_assoc, sub_add_sub_cancel]) rfl

/-- **Functions on the group of a node.**  If functions `f j`, which the fibre does not change, fit
together round the pair of pants, then there is a function `χ` such that `χ + f j` is unchanged by
what lies behind the torus `j`. -/
theorem IsNodeGroup.exists_function (h : IsNodeGroup A c G p) {f : Fin 3 → G → ℤ}
    (hf : ∀ j γ, f j (γ * p (1, .ofAdd 1)) = f j γ) (i : Fin 3) (a b : G)
    (ha : a = p (boundaryWord (i + 1), 1)) (hb : b = p (boundaryWord (i + 2), 1))
    (hab : ∀ γ, f i γ - f i (γ * (a * b)) =
      f (i + 1) γ - f (i + 1) (γ * a) + (f (i + 2) (γ * a) - f (i + 2) (γ * (a * b)))) :
    ∃ χ : G → ℤ, χ 1 = 0 ∧
      (∀ j v γ, χ (γ * p (peripheral j v)) + f j (γ * p (peripheral j v)) = χ γ + f j γ) ∧
        ∀ s, ∃ Φ : Set G, Φ.Finite ∧ ∀ γ, χ (γ * s) ≠ χ γ → ∃ g ∈ Φ, ∃ j, f j (γ * g) ≠ 0 := by
  obtain ⟨S, _, g, k, -, -, hk, hu⟩ := h
  have ht (j : Fin 3) (n : Multiplicative ℤ) :
      coboundary (f j) (p (1, n)) = SemidirectProduct.inr (p (1, n)) :=
    DFunLike.congr_fun (f := (coboundary (f j)).comp (p.comp (MonoidHom.inr _ _)))
      (g := SemidirectProduct.inr.comp (p.comp (MonoidHom.inr _ _))) (MonoidHom.ext_mint
        (SemidirectProduct.ext (funext fun γ => (sub_eq_zero.2 (hf j γ).symm :)) rfl)) n
  have hw : p (boundaryWord i, 1) = (a * b)⁻¹ := by
    rw [ha, hb, ← map_mul, ← map_inv, Prod.mk_mul_mk,
      eq_inv_of_mul_eq_one_left (boundaryWord_mul i)]
    simp
  obtain ⟨q, hq⟩ := exists_map_boundaryWord
      (x := fun j => coboundary (f j) (p (boundaryWord j, 1))) i (by
    rw [hw, ← ha, ← hb, map_inv, inv_mul_eq_one]
    refine SemidirectProduct.ext (funext fun γ => (hab γ).trans ?_) rfl
    rw [← mul_assoc]
    rfl)
  have hT (w : FreeGroup (Fin 2)) (n : Multiplicative ℤ) :
      Commute (p (w, 1)) (p (1, n)) := by
    rw [commute_iff_eq, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one,
      one_mul, mul_one]
  have hq' (j : Fin 3) (n : Multiplicative ℤ) :
      Commute (q (boundaryWord j)) (.inr (p (1, n))) := by
    rw [hq, ← ht j]
    exact (hT _ n).map _
  let r : PantsGroup →* Multiplicative (G → ℤ) ⋊[translation G] G := q.noncommCoprod
    (SemidirectProduct.inr.comp (p.comp (MonoidHom.inr _ _))) fun w n => by
      induction w using FreeGroup.induction_on with
      | C1 => exact (map_one q).symm ▸ Commute.one_left _
      | of j => fin_cases j; exacts [hq' 1 n, hq' 2 n]
      | inv_of j h => exact (map_inv q _).symm ▸ h.inv_left
      | mul x y hx hy => exact (map_mul q _ _).symm ▸ hx.mul_left hy
  have hr (j : Fin 3) :
      r.comp (peripheral j) = (coboundary (f j)).comp (p.comp (peripheral j)) := by
    refine MonoidHom.ext fun v => ?_
    change q (boundaryWord j ^ v.toAdd 0) * .inr (p (1, .ofAdd (v.toAdd 1))) = coboundary (f j)
      (p (boundaryWord j ^ v.toAdd 0, .ofAdd (v.toAdd 1)))
    rw [map_zpow, hq, ← ht j, ← map_zpow, ← map_mul, ← map_zpow, ← map_mul]
    simp
  obtain ⟨θ, ⟨h1, h2⟩, -⟩ := hu _ r (fun j => (coboundary (f j)).comp (k j)) fun j hj => by
    rw [hr, MonoidHom.comp_assoc, hk j hj]
    rfl
  have hθ (s : G) : (θ s).right = s := by
    refine DFunLike.congr_fun (f := SemidirectProduct.rightHom.comp θ) (g := MonoidHom.id G)
      ((hu G p k hk).unique ⟨?_, fun j => ?_⟩ ⟨rfl, fun _ => rfl⟩) s
    · rw [MonoidHom.comp_assoc, h1]
      exact MonoidHom.ext fun x => mem_of_forall_peripheral_mem
        (K := (SemidirectProduct.rightHom.comp r).eqLocus p)
        (fun j v => congrArg SemidirectProduct.right (DFunLike.congr_fun (hr j) v)) x
    · rw [MonoidHom.comp_assoc, h2]
      rfl
  let χ (γ : G) : ℤ := (θ γ).left.toAdd 1
  have hχ (γ s : G) : χ (γ * s) = χ γ + (θ s).left.toAdd γ := by
    have : (θ (γ * s)).left.toAdd 1 = (θ γ).left.toAdd 1 + (θ s).left.toAdd (1 * (θ γ).right) := by
      rw [map_mul]
      rfl
    rwa [one_mul, hθ] at this
  have hχ' (j : Fin 3) {s : G} (hs : θ s = coboundary (f j) s) (γ : G) :
      χ (γ * s) = χ γ + (f j γ - f j (γ * s)) := by
    rw [hχ, hs]
    rfl
  have hp (j : Fin 3) (v : Lattice) :
      θ (p (peripheral j v)) = coboundary (f j) (p (peripheral j v)) :=
    (DFunLike.congr_fun h1 _).trans (DFunLike.congr_fun (hr j) v)
  refine ⟨χ, ?_, fun j v γ => ?_, fun s => ?_⟩
  · show (θ 1).left.toAdd 1 = 0
    rw [map_one]
    rfl
  · rw [hχ' j (hp j v)]
    ring
  · let K : Subgroup G :=
      { carrier := {s | ∃ Φ : Set G, Φ.Finite ∧
          ∀ γ, χ (γ * s) ≠ χ γ → ∃ g ∈ Φ, ∃ j, f j (γ * g) ≠ 0}
        one_mem' := ⟨∅, Set.finite_empty, fun γ h => absurd (congrArg χ (mul_one γ)) h⟩
        mul_mem' := by
          rintro s t ⟨Φ, hΦ, hs⟩ ⟨Ψ, hΨ, ht⟩
          refine ⟨Φ ∪ (s * ·) '' Ψ, hΦ.union (hΨ.image _), fun γ h => ?_⟩
          by_cases h' : χ (γ * s) = χ γ
          · obtain ⟨g, hg, j, hj⟩ := ht (γ * s) (by rwa [mul_assoc, h'])
            exact ⟨s * g, .inr ⟨g, hg, rfl⟩, j, by rwa [← mul_assoc]⟩
          · obtain ⟨g, hg, hj⟩ := hs γ h'
            exact ⟨g, .inl hg, hj⟩
        inv_mem' := by
          rintro s ⟨Φ, hΦ, hs⟩
          refine ⟨(s⁻¹ * ·) '' Φ, hΦ.image _, fun γ h => ?_⟩
          obtain ⟨g, hg, j, hj⟩ := hs (γ * s⁻¹) (by rwa [inv_mul_cancel_right, ne_comm])
          exact ⟨s⁻¹ * g, ⟨g, hg, rfl⟩, j, by rwa [← mul_assoc]⟩ }
    have hK (j : Fin 3) {s : G} (hs : θ s = coboundary (f j) s) : s ∈ K := by
      refine ⟨{1, s}, Set.toFinite _, fun γ h => ?_⟩
      rw [hχ' j hs] at h
      by_cases h0 : f j γ = 0
      · exact ⟨s, .inr rfl, j, fun h1 => h (by rw [h0, h1]; simp)⟩
      · exact ⟨1, .inl rfl, j, by rwa [mul_one]⟩
    have hK₁ (x) : p x ∈ K :=
      mem_of_forall_peripheral_mem (K := K.comap p) (fun j v => hK j (hp j v)) x
    have hK₂ (j) (y) : k j y ∈ K := hK j (DFunLike.congr_fun (h2 j) y)
    obtain ⟨e, ⟨h3, h4⟩, -⟩ := hu K (p.codRestrict K hK₁) (fun j => (k j).codRestrict K (hK₂ j))
      fun j hj => MonoidHom.ext fun v => Subtype.ext (DFunLike.congr_fun (hk j hj) v)
    have h5 : K.subtype.comp e = MonoidHom.id G := (hu G p k hk).unique
      ⟨by rw [MonoidHom.comp_assoc, h3]; rfl, fun j => by rw [MonoidHom.comp_assoc, h4]; rfl⟩
      ⟨rfl, fun _ => rfl⟩
    have h6 : (e s : G) = s := DFunLike.congr_fun h5 s
    exact h6 ▸ (e s).2

open Classical in
/-- The function that is `1` on the fibre and `0` elsewhere. -/
def fibreIndicator (q : Lattice →* G) (γ : G) : ℤ :=
  if ∃ m, γ = q (.ofAdd ![0, m]) then 1 else 0

/-- The function has the same value on two elements that lie in the fibre together. -/
theorem fibreIndicator_congr {q : Lattice →* G} {γ γ' : G}
    (h : (∃ m, γ = q (.ofAdd ![0, m])) ↔ ∃ m, γ' = q (.ofAdd ![0, m])) :
    fibreIndicator q γ = fibreIndicator q γ' := by
  classical
  exact if_congr h rfl rfl

/-- The function is `0` off the torus. -/
theorem fibreIndicator_eq_zero {q : Lattice →* G} {γ : G} (h : γ ∉ q.range) :
    fibreIndicator q γ = 0 :=
  if_neg fun ⟨_, hm⟩ => h ⟨_, hm.symm⟩

/-- The function on the torus. -/
theorem fibreIndicator_apply {q : Lattice →* G} (hq : Injective q) (v : Lattice) :
    fibreIndicator q (q v) = if v.toAdd 0 = 0 then 1 else 0 := by
  classical
  refine if_congr ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨v.toAdd 1, congrArg q ?_⟩⟩ rfl rfl
  · rw [hq hm]
    rfl
  · ext j
    fin_cases j
    · exact h
    · rfl

/-- The function is not changed by the fibre. -/
theorem fibreIndicator_mul {q : Lattice →* G} (hq : Injective q) (γ : G) :
    fibreIndicator q (γ * q (.ofAdd ![0, 1])) = fibreIndicator q γ := by
  by_cases h : γ ∈ q.range
  · obtain ⟨v, rfl⟩ := h
    rw [← map_mul, fibreIndicator_apply hq, fibreIndicator_apply hq]
    simp
  · rw [fibreIndicator_eq_zero h, fibreIndicator_eq_zero]
    exact fun h' => h ((mul_mem_cancel_right (q.mem_range.2 ⟨_, rfl⟩)).1 h')

/-- **Functions on a half plane of a torus.**  There is a function on the group, supported on a half
plane of the torus on a given side, that changes only at the fibre. -/
theorem exists_halfPlane {q : Lattice →* G} (hq : Injective q) (σ : ℤˣ) :
    ∃ f : G → ℤ, (∀ γ, f (γ * q (.ofAdd ![0, 1])) = f γ) ∧
      (∀ γ, f (γ * q (.ofAdd ![-1, 0])) - f γ = fibreIndicator q γ) ∧
        ∀ γ, f γ ≠ 0 → ∃ (n : ℕ) (m : ℤ), γ = q (.ofAdd ![σ * n, m]) := by
  let φ (v : Lattice) : ℤ := if σ = 1 then if 0 ≤ v.toAdd 0 then -1 else 0 else
    if v.toAdd 0 < 0 then 1 else 0
  have h1 (γ : G) (h : γ ∉ q.range) (v : Lattice) : extend q φ 0 (γ * q v) = 0 :=
    extend_apply' _ _ _ fun ⟨w, hw⟩ =>
      h ⟨w * v⁻¹, by rw [map_mul, hw, map_inv, mul_inv_cancel_right]⟩
  have h1' (γ : G) (h : γ ∉ q.range) : extend q φ 0 γ = 0 := extend_apply' _ _ _ h
  have h2 (v : Lattice) : extend q φ 0 (q v) = φ v := hq.extend_apply ..
  refine ⟨extend q φ 0, fun γ => ?_, fun γ => ?_, fun γ h => ?_⟩
  · by_cases h : γ ∈ q.range
    · obtain ⟨w, rfl⟩ := h
      rw [← map_mul, h2, h2]
      simp [φ]
    · rw [h1 γ h, h1' γ h]
  · by_cases h : γ ∈ q.range
    · obtain ⟨w, rfl⟩ := h
      rw [← map_mul, h2, h2, fibreIndicator_apply hq]
      simp [φ]
      split_ifs <;> omega
    · rw [h1 γ h, h1' γ h, fibreIndicator_eq_zero h, sub_zero]
  · obtain ⟨w, rfl⟩ : γ ∈ q.range := by_contra fun h' => h (h1' γ h')
    rw [h2] at h
    refine ⟨(w.toAdd 0).natAbs, w.toAdd 1, congrArg q ?_⟩
    ext j
    fin_cases j
    · change w.toAdd 0 = σ * ((w.toAdd 0).natAbs : ℤ)
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simp [φ] at h
        simp [abs_of_nonneg h]
      · simp [φ] at h
        simp [abs_of_neg h]
    · rfl

/-- Half planes are covered by finitely many lines parallel to the fibre and their translates by the
positive powers of a vector off the fibre. -/
theorem exists_ofAdd_eq {M : ℕ} (hM : 0 < M) (l : ℤ) (σ : ℤˣ) (n : ℕ) (m : ℤ) :
    ∃ (j : ℕ) (m' r : ℤ), r ∈ Set.Icc (-M : ℤ) M ∧ (.ofAdd ![σ * n, m] : Lattice) =
      ((.ofAdd ![(M : ℤ), l]) ^ (σ : ℤ)) ^ j * (.ofAdd ![0, 1]) ^ m' * .ofAdd ![r, 0] := by
  obtain ⟨d, r, rfl, hr⟩ : ∃ d r : ℕ, n = M * d + r ∧ r < M :=
    ⟨n / M, n % M, (Nat.div_add_mod n M).symm, Nat.mod_lt n hM⟩
  refine ⟨d, m - σ * d * l, σ * r, ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · constructor <;> push_cast <;> omega
    · constructor <;> push_cast <;> omega
  · ext j
    fin_cases j
    · simp
      ring
    · simp
      ring

/-- **Functions that change along half lines.**  At a node whose fibre is not in the kernel of `φ`,
with a torus `i` that carries no solid torus, there are such functions that have different values on
two lines in the kernel of `φ`, unless the other tori carry solid tori around which the fibre winds
twice. -/
theorem IsNodeGroup.exists_functions (h : IsNodeGroup A c G p) (hc : IsReducedAt A c) {i : Fin 3}
    (hi : i ∉ solidSlots c) (h2 : ¬ ∀ j ≠ i, j ∈ solidSlots c ∧ |(A j).1 0 0| = 2)
    {φ : PantsGroup →* Multiplicative ℤ} (hφ : φ (1, .ofAdd 1) ≠ 1) :
    ∃ (x y : Fin 2 → PantsGroup) (γ : Fin 2 → G) (χ : (Fin 2 → ℤˣ) → G → ℤ),
      (∀ k, φ (x k) = 1 ∧ φ (y k) = 1) ∧
      (∀ k l (n j m : ℤ), p (y k) ^ n = p (x l) ^ j * p (1, .ofAdd 1) ^ m → n = 0) ∧
      (∀ ε s, ∃ Φ : Set G, Φ.Finite ∧ ∀ g, χ ε (g * s) ≠ χ ε g →
        ∃ k, ∃ j : ℕ, ∃ m : ℤ, ∃ f ∈ Φ, g = (p (x k) ^ (ε k : ℤ)) ^ j * p (1, .ofAdd 1) ^ m * f) ∧
      ∀ ε (k : Fin 2) (n : ℤ), χ ε (p (y k) ^ n * γ k) = k := by
  set a : PantsGroup := (boundaryWord (i + 1), 1) with ha
  set b : PantsGroup := (boundaryWord (i + 2), 1) with hb
  obtain ⟨γ, hγ, hγ'⟩ := h.exists_conj hc hi h2 ha hb
  let q : Lattice →* G := p.comp (peripheral i)
  have hq : Injective q := h.injective hc
    (fun i s hi hs S _ f hf => hf.injective (hc i s hi).1 hs) i hi
  -- the vector
  obtain ⟨M, l, hM, hx⟩ : ∃ (M : ℕ) (l : ℤ), 0 < M ∧
      φ (peripheral i (.ofAdd ![(M : ℤ), l])) = 1 := by
    have h1 : (φ (1, .ofAdd 1)).toAdd ≠ 0 := hφ
    refine ⟨(φ (1, .ofAdd 1)).toAdd.natAbs ^ 2,
      -(φ (boundaryWord i, 1)).toAdd * (φ (1, .ofAdd 1)).toAdd, by positivity, ?_⟩
    have h2 (m l : ℤ) : peripheral i (.ofAdd ![m, l]) =
        (boundaryWord i, 1) ^ m * (1, .ofAdd 1) ^ l := by
      simp [peripheral, ← ofAdd_zsmul]
    rw [h2, map_mul, map_zpow, map_zpow]
    refine Multiplicative.toAdd.injective ?_
    simp
    ring
  set x : PantsGroup := peripheral i (.ofAdd ![(M : ℤ), l]) with hx'
  -- the functions
  choose f hf hf' hf'' using exists_halfPlane hq
  let w (ε : Fin 2 → ℤˣ) (g : G) : ℤ := fibreIndicator q g + f (ε 0) g - f (ε 1) (p a * g)
  let F (ε : Fin 2 → ℤˣ) (j : Fin 3) : G → ℤ :=
    if j = i then w ε else if j = i + 2 then fibreIndicator q else 0
  have hF0 (ε) : F ε i = w ε := if_pos rfl
  have hF1 (ε) : F ε (i + 1) = 0 := by simp [F]
  have hF2 (ε) : F ε (i + 2) = fibreIndicator q := by simp [F]
  have hcomm (m : ℤ) : Commute (p a) (q (.ofAdd ![0, m])) := by
    change p a * p _ = p _ * p a
    rw [← map_mul, ← map_mul]
    simp [peripheral, ha]
  have hu (g : G) : fibreIndicator q (p a * g) = fibreIndicator q (g * p a) := by
    refine fibreIndicator_congr (exists_congr fun m => ?_)
    rw [← eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq, (hcomm m).inv_left.eq]
  have hab : p a * p b = q (.ofAdd ![-1, 0]) := by
    rw [← map_mul]
    refine congrArg p ?_
    rw [ha, hb, Prod.mk_mul_mk, eq_inv_of_mul_eq_one_right (boundaryWord_mul i)]
    simp [peripheral]
  choose χ hχ1 hχ2 hχ3 using fun ε => h.exists_function (f := F ε) (fun j g => by
    have ht : p (1, .ofAdd 1) = q (.ofAdd ![0, 1]) := by simp [q, peripheral]
    rw [ht]
    simp only [F]
    split_ifs
    · simp only [w, ← mul_assoc, hf, fibreIndicator_mul hq]
    · exact fibreIndicator_mul hq g
    · rfl) i (p a) (p b) rfl rfl fun g => by
      rw [hF0, hF1, hF2, hab]
      simp only [w, Pi.zero_apply]
      have h1 := hf' (ε 0) g
      have h2 := hf' (ε 1) (p a * g)
      rw [mul_assoc] at h2
      rw [← hu]
      linarith
  refine ⟨![x, a⁻¹ * x * a], fun k => γ k * x * (γ k)⁻¹, fun k => p (γ k), χ, fun k => ⟨?_, ?_⟩,
    fun k r n j m hn => ?_, fun ε s => ?_, fun ε k n => ?_⟩
  · fin_cases k <;> simp [hx]
  · simp [hx]
  · by_contra hn0
    have h1 : (((.ofAdd ![(M : ℤ), l] : Lattice)) ^ n).toAdd 0 ≠ 0 := by
      simpa using ⟨hn0, hM.ne'⟩
    have h3 := hγ' k _ ((.ofAdd ![(M : ℤ), l]) ^ j * .ofAdd ![0, m]) h1
    have h4 : peripheral i (.ofAdd ![0, m]) = (1, .ofAdd 1) ^ m := by
      simp [peripheral, ← ofAdd_zsmul]
    have h5 : Commute a ((1, .ofAdd 1) ^ m) := by
      rw [commute_iff_eq]
      simp [ha]
    have h7 : peripheral i ((.ofAdd ![(M : ℤ), l]) ^ j * .ofAdd ![0, m]) =
        x ^ j * (1, .ofAdd 1) ^ m := by
      rw [map_mul, map_zpow, h4]
    rw [map_zpow (peripheral i), h7, ← conj_zpow, map_zpow p, hn] at h3
    fin_cases r
    · exact h3.1 (by rw [map_mul, map_zpow, map_zpow]; rfl)
    · refine h3.2 ?_
      rw [← map_zpow, ← map_zpow, ← map_mul]
      refine congrArg p ?_
      have h6 : (a⁻¹ * x * a) ^ j = a⁻¹ * x ^ j * a := by
        simpa using conj_zpow (i := j) (a := a⁻¹) (b := x)
      change (a⁻¹ * x * a) ^ j * _ = _
      rw [h6, mul_assoc, h5.eq, ← mul_assoc, ← mul_assoc]
  · -- the half lines
    obtain ⟨Φ, hΦ, h1⟩ := hχ3 ε s
    let Ψ : Set G := (fun z : ℤ × G => q (.ofAdd ![z.1, 0]) * z.2⁻¹) '' (Set.Icc (-M : ℤ) M ×ˢ Φ)
    have hΨ : Ψ.Finite := ((Set.finite_Icc _ _).prod hΦ).image _
    have ht : p (1, .ofAdd 1) = q (.ofAdd ![0, 1]) := by simp [q, peripheral]
    refine ⟨Ψ ∪ ((p a)⁻¹ * ·) '' Ψ, hΨ.union (hΨ.image _), fun g hg => ?_⟩
    obtain ⟨g', hg', r, hr⟩ := h1 g hg
    have key : (∃ (n : ℕ) (m : ℤ), g * g' = q (.ofAdd ![ε 0 * n, m])) ∨
        ∃ (n : ℕ) (m : ℤ), p a * (g * g') = q (.ofAdd ![ε 1 * n, m]) := by
      have h3 : fibreIndicator q (g * g') ≠ 0 → ∃ (n : ℕ) (m : ℤ),
          g * g' = q (.ofAdd ![ε 0 * n, m]) := fun h3 => by
        obtain ⟨m, hm⟩ : ∃ m, g * g' = q (.ofAdd ![0, m]) := by_contra fun h4 => h3 (if_neg h4)
        exact ⟨0, m, by simpa using hm⟩
      simp only [F] at hr
      split_ifs at hr
      · simp only [w] at hr
        by_cases h4 : fibreIndicator q (g * g') = 0
        · by_cases h5 : f (ε 0) (g * g') = 0
          · exact .inr (hf'' _ _ fun h6 => hr (by rw [h4, h5, h6]; rfl))
          · exact .inl (hf'' _ _ h5)
        · exact .inl (h3 h4)
      · exact .inl (h3 hr)
      · exact absurd rfl hr
    rcases key with ⟨n, m, h3⟩ | ⟨n, m, h3⟩
    · obtain ⟨j, m', r, hr, h4⟩ := exists_ofAdd_eq hM l (ε 0) n m
      refine ⟨0, j, m', _, .inl ⟨(r, g'), ⟨hr, hg'⟩, rfl⟩, ?_⟩
      rw [eq_mul_inv_of_mul_eq h3, h4, map_mul, map_mul, map_pow, map_zpow, map_zpow, ht, mul_assoc]
      rfl
    · obtain ⟨j, m', r, hr, h4⟩ := exists_ofAdd_eq hM l (ε 1) n m
      refine ⟨1, j, m', _, .inr ⟨_, ⟨(r, g'), ⟨hr, hg'⟩, rfl⟩, rfl⟩, ?_⟩
      have h5 : g = (p a)⁻¹ * q (.ofAdd ![ε 1 * n, m]) * g'⁻¹ := by
        rw [← h3, inv_mul_cancel_left, mul_inv_cancel_right]
      have h6 : (p (a⁻¹ * x * a) ^ (ε 1 : ℤ)) ^ j = (p a)⁻¹ * (p x ^ (ε 1 : ℤ)) ^ j * p a := by
        have h7 := conj_zpow (a := (p a)⁻¹) (b := p x) (i := ε 1)
        have h8 := conj_pow (a := (p a)⁻¹) (b := p x ^ (ε 1 : ℤ)) (i := j)
        rw [inv_inv] at h7 h8
        rw [map_mul, map_mul, map_inv, h7, h8]
      have h9 := ((hcomm 1).zpow_right m').eq
      change g = (p (a⁻¹ * x * a) ^ (ε 1 : ℤ)) ^ j * _ * _
      rw [h6, ht, mul_assoc _ (p a), h9, h5, h4, map_mul, map_mul, map_pow, map_zpow, map_zpow]
      simp only [mul_assoc, mul_inv_cancel_left]
      rfl
  · -- the values
    have h0 {g : G} (h1 : g ∉ q.range) (h3 : p a * g ∉ q.range) : F ε i g = 0 := by
      rw [hF0]
      have h4 (σ : ℤˣ) {g : G} (hg : g ∉ q.range) : f σ g = 0 :=
        by_contra fun h => hg (by
          obtain ⟨n, m, h⟩ := hf'' σ g h
          exact ⟨_, h.symm⟩)
      simp only [w, fibreIndicator_eq_zero h1, h4 _ h1, h4 _ h3, add_zero, sub_zero]
    have hk (k) : p (γ k) ∉ q.range ∧ p a * p (γ k) ∉ q.range := by
      have h1 := hγ' k (.ofAdd ![(M : ℤ), l]) (.ofAdd ![(M : ℤ), l]) (by simpa using hM.ne')
      rw [← hx'] at h1
      have h3 (v : Lattice) : q v * p x = p x * q v := by
        change p _ * p _ = p _ * p _
        rw [← map_mul, ← map_mul, hx', ← map_mul, ← map_mul, mul_comm]
      refine ⟨fun ⟨v, hv⟩ => h1.1 ?_, fun ⟨v, hv⟩ => h1.2 ?_⟩
      · rw [map_mul, map_mul, map_inv, ← hv, h3, mul_inv_cancel_right]
      · have h4 : p (γ k) = (p a)⁻¹ * q v := eq_inv_mul_of_mul_eq hv.symm
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h4, mul_inv_rev, inv_inv,
          ← mul_assoc, mul_assoc _ (q v), h3, ← mul_assoc, mul_inv_cancel_right]
    have h1 : χ ε (p (γ k * x * (γ k)⁻¹) ^ n * p (γ k)) = χ ε (p (γ k)) := by
      have h3 : p (γ k * x * (γ k)⁻¹) ^ n * p (γ k) =
          p (γ k) * p (peripheral i ((.ofAdd ![(M : ℤ), l]) ^ n)) := by
        rw [← map_zpow, conj_zpow, ← map_mul, inv_mul_cancel_right, map_mul,
          map_zpow (peripheral i)]
      have h4 := hχ2 ε i ((.ofAdd ![(M : ℤ), l]) ^ n) (p (γ k))
      have h5 {g : G} (hg : g ∉ q.range) (v : Lattice) : g * q v ∉ q.range := fun h =>
        hg ((mul_mem_cancel_right (q.mem_range.2 ⟨_, rfl⟩)).1 h)
      rw [h0 (hk k).1 (hk k).2, h0 (g := p (γ k) * p (peripheral i _)) (h5 (hk k).1 _)
        (by rw [← mul_assoc]; exact h5 (hk k).2 _), add_zero, add_zero] at h4
      rw [h3, h4]
    have hc' : p a * p b ∈ q.range := ⟨_, hab.symm⟩
    have ha' : p a ∉ q.range := fun ha' => (hk 0).1 (by
      have hb' : p b ∈ q.range := (mul_mem_cancel_left ha').1 hc'
      rcases hγ with h3 | h3 <;> rw [h3]
      · simpa using mul_mem ha' (inv_mem hb')
      · exact ha')
    have hb' : p b ∉ q.range := fun h3 => ha' ((mul_mem_cancel_right h3).1 hc')
    have h3 (g) : χ ε (g * p a) = χ ε g := by
      have := hχ2 ε (i + 1) (.ofAdd ![1, 0]) g
      rw [hF1] at this
      simpa [peripheral] using this
    have h4 (g) : χ ε (g * p b) + fibreIndicator q (g * p b) = χ ε g + fibreIndicator q g := by
      have := hχ2 ε (i + 2) (.ofAdd ![1, 0]) g
      rw [hF2] at this
      simpa [peripheral] using this
    have h5 : χ ε (p b)⁻¹ = 1 := by
      have h6 : fibreIndicator q 1 = 1 := by simpa using fibreIndicator_apply hq 1
      have h7 : fibreIndicator q (p b)⁻¹ = 0 := fibreIndicator_eq_zero (by rwa [inv_mem_iff])
      have := h4 (p b)⁻¹
      rw [inv_mul_cancel, hχ1, h6, h7] at this
      omega
    rw [h1]
    rcases hγ with rfl | rfl
    · fin_cases k
      · have h6 := h4 (p a * (p b)⁻¹)
        have h7 := h3 1
        have h8 := fibreIndicator_eq_zero (hk 0).1
        simp at h8
        rw [inv_mul_cancel_right, fibreIndicator_eq_zero ha', h8] at h6
        rw [one_mul, hχ1] at h7
        simp
        omega
      · simpa using h5
    · fin_cases k
      · have h7 := h3 1
        rw [one_mul, hχ1] at h7
        exact h7
      · simp [h3, h5]

end FurtherProofs.GraphManifold
