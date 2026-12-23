import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.Published.HodgeTheory.RelativeHardLefschetz
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The perverse filtration and the perverse cohomology groups

For an operator `N` of degree two on a graded module, the step `P^p H^r` of the perverse filtration
is the part of degree `r` of the step `n - p - r` of the monodromy filtration of `N`. The powers of
`N` are isomorphisms between opposite pieces of this filtration, so one half of the hard Lefschetz
property of the perverse cohomology groups holds for every graded algebra.

## Main results

* `Published.HodgeTheory.perverseFiltration_eq`
* `Published.HodgeTheory.isPerverseIso_iff`
* `Published.HodgeTheory.isPerverseIso_pow`
-/

namespace Published.HodgeTheory

open LinearMap (range ker)

section Module

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {H : ℤ → Submodule R V}
  {N : Module.End R V}

/-- The steps of the perverse filtration lie in those of the monodromy filtration. -/
theorem perverseFiltration_le (n p r : ℤ) :
    perverseFiltration H n N p r ≤ N.monodromyFiltration (n - p - r) ⊓ H r := by
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  rintro x ⟨⟨hx, ha⟩, hb⟩
  refine ⟨?_, hx⟩
  rcases lt_or_ge a 0 with h | h
  · rw [show (a + 1).toNat = 0 by omega, pow_zero] at ha
    rw [show x = 0 from ha]
    exact zero_mem _
  · exact Submodule.mem_iSup_of_mem (-b).toNat (Submodule.mem_iSup_of_mem (a + 1).toNat
      (Submodule.mem_iSup_of_mem (by omega) ⟨hb, ha⟩))

/-- The step `P^p H^r` is spanned by the vectors `N ^ k y` of `H^r` that `N ^ j` kills, where
`j ≤ n - p - r + k + 1`. -/
theorem perverseFiltration_le_iff {n p r : ℤ} {S : Submodule R V} :
    perverseFiltration H n N p r ≤ S ↔ ∀ (j k : ℕ) (y : V), (j : ℤ) ≤ n - p - r + k + 1 →
      (N ^ k) y ∈ H r → (N ^ (j + k)) y = 0 → (N ^ k) y ∈ S := by
  constructor
  · intro h j k y hjk hy h0
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (show j ≤ (n - p - r + k + 1).toNat by omega)
    refine h (Submodule.mem_iSup_of_mem (n - p - r + k) (Submodule.mem_iSup_of_mem (-k)
      (Submodule.mem_iSup_of_mem (by ring) ⟨⟨hy, LinearMap.mem_ker.2 ?_⟩, y, by simp⟩)))
    rw [hi, ← Module.End.mul_apply, ← pow_add, add_assoc, pow_add, Module.End.mul_apply, h0,
      map_zero]
  · intro h
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    rintro _ ⟨⟨hx, ha⟩, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add] at ha
    rcases lt_or_ge a (-1) with h1 | h1
    · rw [show (a + 1).toNat = 0 by omega, zero_add] at ha
      rw [ha]
      exact zero_mem _
    · exact h _ _ y (by omega) hx ha

/-- An operator `N` of degree two on a graded module shifts the projections by two. -/
theorem exists_proj [DirectSum.Decomposition H] (hN : ∀ r, H r ≤ (H (r + 2)).comap N) :
    ∃ π : ℤ → Module.End R V, (∀ r x, π r x ∈ H r) ∧ (∀ r, ∀ x ∈ H r, π r x = x) ∧
      ∀ r x, N (π r x) = π (r + 2) (N x) := by
  refine ⟨fun r => (H r).subtype ∘ₗ DirectSum.component R ℤ (fun i => H i) r ∘ₗ
    (DirectSum.decomposeLinearEquiv H).toLinearMap, fun r x => SetLike.coe_mem _,
    fun r x hx => DirectSum.decompose_of_mem_same H hx, fun r x => ?_⟩
  induction x using DirectSum.Decomposition.inductionOn H with
  | zero => simp
  | @homogeneous i m =>
    change N (DirectSum.decompose H (m : V) r) = DirectSum.decompose H (N m) (r + 2)
    by_cases h : i = r
    · subst h
      rw [DirectSum.decompose_of_mem_same H m.2, DirectSum.decompose_of_mem_same H (hN _ m.2)]
    · rw [DirectSum.decompose_of_mem_ne H m.2 h,
        DirectSum.decompose_of_mem_ne H (hN _ m.2) (by omega), map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {n p r : ℤ} {π : ℤ → Module.End R V}

/-- The powers of `N` shift the projections. -/
theorem pow_apply_proj (hN : ∀ r x, N (π r x) = π (r + 2) (N x)) (j : ℕ) (r : ℤ) (x : V) :
    (N ^ j) (π r x) = π (r + 2 * j) ((N ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hN]
    congr 2
    push_cast
    ring

/-- The perverse filtration in terms of the monodromy filtration, for an operator `N` that shifts
the projections `π r` to the submodules `H r` by two. -/
theorem perverseFiltration_eq_of_proj (n p r : ℤ) (hπ : ∀ r x, π r x ∈ H r)
    (hπ' : ∀ r, ∀ x ∈ H r, π r x = x) (hN : ∀ r x, N (π r x) = π (r + 2) (N x)) :
    perverseFiltration H n N p r = N.monodromyFiltration (n - p - r) ⊓ H r := by
  refine le_antisymm (perverseFiltration_le n p r) ?_
  have h : N.monodromyFiltration (n - p - r) ≤ (perverseFiltration H n N p r).comap (π r) := by
    refine iSup_le fun j => iSup_le fun l => iSup_le fun hl => ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    have h0 := pow_apply_proj hN j (r - 2 * j) x
    have h1 := pow_apply_proj hN (l + j) (r - 2 * j) x
    rw [sub_add_cancel] at h0
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add] at hx
    rw [Submodule.mem_comap, ← h0]
    refine perverseFiltration_le_iff.1 le_rfl l j _ (by omega) (by rw [h0]; exact hπ _ _) ?_
    rw [h1, hx, map_zero]
  intro x hx
  rw [← hπ' r x hx.2]
  exact h hx.1

/-- **The perverse filtration.** On a graded module with an operator `N` of degree two, the step
`P^p H^r` is the part of degree `r` of the step `n - p - r` of the monodromy filtration. -/
theorem perverseFiltration_eq [DirectSum.Decomposition H] (n p r : ℤ)
    (hN : ∀ r, H r ≤ (H (r + 2)).comap N) :
    perverseFiltration H n N p r = N.monodromyFiltration (n - p - r) ⊓ H r := by
  obtain ⟨π, hπ, hπ', hN'⟩ := exists_proj hN
  exact perverseFiltration_eq_of_proj n p r hπ hπ' hN'

section Powers

variable (hπ : ∀ r x, π r x ∈ H r) (hπ' : ∀ r, ∀ x ∈ H r, π r x = x)
  (hN : ∀ r x, N (π r x) = π (r + 2) (N x))

include hπ hπ' hN

/-- The powers of `N` keep the steps of the perverse filtration. -/
theorem pow_apply_mem_perverseFiltration {x : V} (hx : x ∈ perverseFiltration H n N p r) (l : ℕ) :
    (N ^ l) x ∈ perverseFiltration H n N p (r + 2 * l) := by
  refine perverseFiltration_le_iff (S := (perverseFiltration H n N p (r + 2 * l)).comap (N ^ l)).2
    (fun j k y hjk hy h0 => ?_) hx
  have hly := pow_apply_proj hN l r ((N ^ k) y)
  rw [hπ' r _ hy] at hly
  rw [Submodule.mem_comap]
  rcases le_total j l with h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [← Module.End.mul_apply, ← pow_add, add_assoc, pow_add, Module.End.mul_apply, h0, map_zero]
    exact zero_mem _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 := perverseFiltration_le_iff (H := H) (N := N) (n := n) (p := p)
      (r := r + 2 * l).1 le_rfl i (l + k) y (by push_cast at hjk ⊢; omega)
      (by rw [pow_add, Module.End.mul_apply, hly]; exact hπ _ _) (by rwa [← add_assoc])
    rwa [pow_add, Module.End.mul_apply] at h1

/-- The power `N ^ l` maps `P^p H^r` onto `P^p H^{r+2l}`, if `p + r + l = n`. -/
theorem exists_pow_apply_eq {l : ℕ} (h : p + r + l = n) {x : V}
    (hx : x ∈ perverseFiltration H n N p (r + 2 * l)) :
    ∃ u ∈ perverseFiltration H n N p r, (N ^ l) u = x := by
  refine Submodule.mem_map.1 (perverseFiltration_le_iff
    (S := (perverseFiltration H n N p r).map (N ^ l)).2 (fun j k y hjk hy h0 => ?_) hx)
  rcases lt_or_ge k l with hkl | hkl
  · rw [show j = 0 by omega, zero_add] at h0
    rw [h0]
    exact zero_mem _
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hz := pow_apply_proj hN i (r - 2 * i) y
    have hlz := pow_apply_proj hN (l + i) (r - 2 * i) y
    have h0z := pow_apply_proj hN (j + (l + i)) (r - 2 * i) y
    rw [sub_add_cancel] at hz
    refine ⟨(N ^ i) (π (r - 2 * i) y), perverseFiltration_le_iff.1 le_rfl (j + l) i _
      (by push_cast at hjk ⊢; omega) (by rw [hz]; exact hπ _ _) ?_, ?_⟩
    · rw [add_assoc, h0z, h0, map_zero]
    · rw [← Module.End.mul_apply, ← pow_add, hlz,
        show r - 2 * i + 2 * ((l + i : ℕ) : ℤ) = r + 2 * l by push_cast; ring, hπ' _ _ hy]

/-- The power `N ^ l` is injective from `H^r / P^{p+1} H^r` to `H^{r+2l} / P^{p+1} H^{r+2l}`, if
`p + r + l = n`. -/
theorem mem_perverseFiltration_of_pow_apply_mem {l : ℕ} (h : p + r + l = n) {x : V} (hx : x ∈ H r)
    (hlx : (N ^ l) x ∈ perverseFiltration H n N (p + 1) (r + 2 * l)) :
    x ∈ perverseFiltration H n N (p + 1) r := by
  rw [show r + 2 * (l : ℤ) = r - 2 + 2 * ((l + 1 : ℕ) : ℤ) by push_cast; ring] at hlx
  obtain ⟨u, hu, hux⟩ := exists_pow_apply_eq hπ hπ' hN (by push_cast; omega) hlx
  have hNu := pow_apply_mem_perverseFiltration hπ hπ' hN hu 1
  rw [pow_one, Nat.cast_one, mul_one, sub_add_cancel] at hNu
  have hNu' : N u ∈ H r := (perverseFiltration_le _ _ _ hNu).2
  have h0 : (N ^ l) (x - N u) = 0 := by
    rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hux, sub_self]
  have := perverseFiltration_le_iff (H := H) (n := n) (p := p + 1) (r := r).1 le_rfl l 0 (x - N u)
    (by push_cast; omega) (by simpa using sub_mem hx hNu') h0
  simpa using add_mem this hNu

end Powers

end Module

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {H : ℤ → Submodule R A} {n : ℤ}
  {L : H 2}

/-- An isomorphism of perverse cohomology groups in terms of the filtration. -/
theorem isPerverseIso_iff {x : A} {a b c d : ℤ} : IsPerverseIso H n L x a b c d ↔
    (∀ u ∈ perverseFiltration H n (Algebra.lmul R A L) (-b) a,
      x * u ∈ perverseFiltration H n (Algebra.lmul R A L) (-d) c ∧
        (x * u ∈ perverseFiltration H n (Algebra.lmul R A L) (-d + 1) c ↔
          u ∈ perverseFiltration H n (Algebra.lmul R A L) (-b + 1) a)) ∧
    ∀ v ∈ perverseFiltration H n (Algebra.lmul R A L) (-d) c,
      ∃ u ∈ perverseFiltration H n (Algebra.lmul R A L) (-b) a,
        v - x * u ∈ perverseFiltration H n (Algebra.lmul R A L) (-d + 1) c := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · obtain ⟨⟨v, hv⟩, h1, rfl⟩ := hφ ⟨u, hu⟩
      refine ⟨hv, ?_⟩
      have h2 := φ.map_eq_zero_iff (x := Submodule.Quotient.mk ⟨u, hu⟩)
      rwa [h1, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at h2
    · obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk ⟨v, hv⟩))
      obtain ⟨w, h1, h2⟩ := hφ u
      rw [hu, φ.apply_symm_apply, Submodule.Quotient.eq] at h1
      exact ⟨u, u.2, by rw [← h2]; exact h1⟩
  · rintro ⟨h1, h2⟩
    let f := (LinearMap.mulLeft R x).restrict fun u hu => (h1 u hu).1
    let g : PerverseCohomology H n L a b →ₗ[R] PerverseCohomology H n L c d :=
      Submodule.mapQ _ _ f fun u hu => (h1 u u.2).2.2 hu
    have hg (u) : g (Submodule.Quotient.mk u) = Submodule.Quotient.mk (f u) := rfl
    refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩, fun u => ⟨f u, rfl, rfl⟩⟩
    · refine (injective_iff_map_eq_zero g).2 fun z hz => ?_
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [hg, Submodule.Quotient.mk_eq_zero] at hz
      exact (Submodule.Quotient.mk_eq_zero _).2 ((h1 u u.2).2.1 hz)
    · intro z
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨u, hu, huv⟩ := h2 v v.2
      refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, ?_⟩
      rw [hg, eq_comm, Submodule.Quotient.eq]
      exact huv

/-- The powers of `L` are isomorphisms between opposite perverse cohomology groups, if the product
with `L` shifts the projections `π r` to the submodules `H r` by two. -/
theorem isPerverseIso_pow_of_proj {π : ℤ → Module.End R A} (hπ : ∀ r x, π r x ∈ H r)
    (hπ' : ∀ r, ∀ x ∈ H r, π r x = x) (hL : ∀ r x, L * π r x = π (r + 2) (L * x)) (l : ℕ) (i : ℤ) :
    IsPerverseIso H n L ((L : A) ^ l) (n + i - l) i (n + i + l) i := by
  have hpow (x : A) : (Algebra.lmul R A L ^ l) x = (L : A) ^ l * x := by
    rw [← map_pow]
    rfl
  have hr : n + i + l = n + i - l + 2 * l := by ring
  rw [isPerverseIso_iff, hr]
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · simp only [← hpow]
    exact ⟨pow_apply_mem_perverseFiltration hπ hπ' hL hu l,
      mem_perverseFiltration_of_pow_apply_mem hπ hπ' hL (by ring)
        (perverseFiltration_le _ _ _ hu).2,
      fun h => pow_apply_mem_perverseFiltration hπ hπ' hL h l⟩
  · obtain ⟨u, hu, rfl⟩ := exists_pow_apply_eq hπ hπ' hL (by ring) hv
    exact ⟨u, hu, by rw [hpow, sub_self]; exact zero_mem _⟩

/-- **The powers of `L`** are isomorphisms between opposite perverse cohomology groups of every
graded algebra. -/
theorem isPerverseIso_pow [GradedAlgebra H] (l : ℕ) (i : ℤ) :
    IsPerverseIso H n L ((L : A) ^ l) (n + i - l) i (n + i + l) i := by
  obtain ⟨π, hπ, hπ', hL⟩ := exists_proj (H := H) (N := Algebra.lmul R A L)
    fun r x hx => by simpa [add_comm] using SetLike.mul_mem_graded L.2 hx
  exact isPerverseIso_pow_of_proj hπ hπ' hL l i

end Algebra

end Published.HodgeTheory
