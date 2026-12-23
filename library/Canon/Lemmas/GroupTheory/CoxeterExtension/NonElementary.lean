/-
Right-angled Coxeter groups which are not virtually commutative.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Edgeless
import Canon.Lemmas.GroupTheory.CoxeterExtension.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# Reflection groups that are not virtually commutative

A group with two elements of which no non-zero powers commute has no commutative subgroup of
finite index.  If a reflection is adjacent to neither of two others, the products of the first
with each of the other two are such elements: this is how the groups of the surfaces of a
hierarchy are seen to be hyperbolic once enough faces cross the surface.

## Main results

* `Subgroup.exists_mul_ne_of_relIndex_ne_zero`: the criterion.
* `CoxeterExtension.not_commute_gen_mul_gen_pow`: the two elements.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

/-- A group with two elements of which no non-zero powers commute has no commutative subgroup of
finite index. -/
theorem Subgroup.exists_mul_ne_of_relIndex_ne_zero {W : Type*} [Group W] {A H : Subgroup W}
    (hA : A.relIndex H ≠ 0) {a b : W} (ha : a ∈ H) (hb : b ∈ H)
    (hab : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) :
    ∃ x ∈ A, ∃ y ∈ A, x * y ≠ y * x := by
  obtain ⟨m, hm, -, hma⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hA ha
  obtain ⟨n, hn, -, hnb⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hA hb
  exact ⟨_, hma.1, _, hnb.1, fun h => hab m n hm.ne' hn.ne' h⟩

namespace CoxeterExtension

/-- The list of `m` repetitions of a pair, before a list that can follow it. -/
private theorem isChain_replicate_append {S : Type*} {x y : S} (hxy : x ≠ y) {l : List S}
    (hl : l.IsChain (· ≠ ·)) (hx : ∀ h ∈ l.head?, h = x) : ∀ m : ℕ,
    ((List.replicate m [x, y]).flatten ++ l).IsChain (· ≠ ·) ∧
      ∀ h ∈ ((List.replicate m [x, y]).flatten ++ l).head?, h = x
  | 0 => by simpa using ⟨hl, hx⟩
  | m + 1 => by
    obtain ⟨h₁, h₂⟩ := isChain_replicate_append hxy hl hx m
    rw [List.replicate_succ, List.flatten_cons]
    refine ⟨?_, by simp⟩
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
    exact ⟨hxy, List.isChain_cons.2 ⟨fun h hh => (h₂ h hh).trans_ne hxy |>.symm, h₁⟩⟩

/-- The product of a repeated list is the power. -/
private theorem word_replicate {S : Type*} (l : List S) : ∀ m : ℕ,
    word (List.replicate m l).flatten = word l ^ m
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, word_append, word_replicate l m, pow_succ']

/-- In a free product of three groups of order two the products of one generator with the two
others have no commuting powers. -/
theorem not_commute_word_pair_pow {S : Type*} {x y z : S} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ¬ Commute (word [x, y] ^ m) (word [x, z] ^ n) := by
  intro h
  have hc : ∀ {y z : S}, x ≠ y → x ≠ z → ∀ m n : ℕ,
      ((List.replicate m [x, y]).flatten ++ (List.replicate n [x, z]).flatten).IsChain (· ≠ ·) :=
    fun {y z} hy hz m n => by
      have h₀ := isChain_replicate_append (l := ([] : List S)) hz List.isChain_nil (by simp) n
      rw [List.append_nil] at h₀
      exact (isChain_replicate_append hy h₀.1 h₀.2 m).1
  have e : word ((List.replicate m [x, y]).flatten ++ (List.replicate n [x, z]).flatten) =
      word ((List.replicate n [x, z]).flatten ++ (List.replicate m [x, y]).flatten) := by
    simp only [word_append, word_replicate, h.eq]
  have h1 := pushHom_word _ (hc hxy hxz m n)
  have h2 := pushHom_word _ (hc hxz hxy n m)
  rw [e, h2] at h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine hyz ?_
  simpa [List.replicate_succ] using congrArg (fun l : Reduced S => l.1.tail.head?) h1.symm

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} (hD : IsInvariant G D)

/-- If a vertex is adjacent to neither of two others, the products of its reflection with theirs
have no commuting non-zero powers. -/
theorem not_commute_gen_mul_gen_pow {u v w : F} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hv : ¬ D.Adj u v) (hw : ¬ D.Adj u w) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ¬ Commute ((gen hD u * gen hD v) ^ m) ((gen hD u * gen hD w) ^ n) := by
  intro h
  let _ := Classical.decEq F
  -- pull the relation back to the Coxeter group
  have hl : ∀ (x : F) (k : ℕ), (gen hD u * gen hD x) ^ k = SemidirectProduct.inl
      ((D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple x) ^ k) :=
    fun x k => by rw [map_pow, map_mul]; rfl
  have hW := h.eq
  rw [hl, hl, ← map_mul, ← map_mul, SemidirectProduct.inl_inj] at hW
  -- send it into the free product on the four cosets of the two others
  let H := Multiplicative (ZMod 2 × ZMod 2)
  let hI : IsInvariant H (⊥ : SimpleGraph H) := fun _ _ _ h => h.elim
  let a : H := Multiplicative.ofAdd (1, 0)
  let b : H := Multiplicative.ofAdd (0, 1)
  let f : F → Ext hI := fun x =>
    if x = u then gen hI 1 else if x = v then incl hI a else if x = w then incl hI b else 1
  have hsq : ∀ c : H, c * c = 1 := by decide
  have h₂ : ∀ x, f x * f x = 1 := fun x => by
    simp only [f]
    split_ifs <;> simp [← map_mul, hsq]
  have hfu : f u = gen hI 1 := if_pos rfl
  have hfv : f v = incl hI a := by simp [f, huv.symm]
  have hfw : f w = incl hI b := by simp [f, huw.symm, hvw.symm]
  have hone : ∀ x, x ≠ u → x ≠ v → x ≠ w → f x = 1 := fun x h₁ h₂ h₃ => by simp [f, h₁, h₂, h₃]
  have hcomm : ∀ x y, D.Adj x y → Commute (f x) (f y) := fun x y hxy => by
    by_cases hxu : x = u
    · subst hxu
      have hy : y ≠ v ∧ y ≠ w := ⟨fun e => hv (e ▸ hxy), fun e => hw (e ▸ hxy)⟩
      rw [hone y hxy.ne' hy.1 hy.2]
      exact Commute.one_right _
    by_cases hyu : y = u
    · subst hyu
      have hx : x ≠ v ∧ x ≠ w := ⟨fun e => hv (e ▸ hxy).symm, fun e => hw (e ▸ hxy).symm⟩
      rw [hone x hxu hx.1 hx.2]
      exact Commute.one_left _
    have hincl : ∀ z, z ≠ u → ∃ c, f z = incl hI c := fun z hz => by
      by_cases hzv : z = v
      · exact ⟨a, hzv ▸ hfv⟩
      by_cases hzw : z = w
      · exact ⟨b, hzw ▸ hfw⟩
      · exact ⟨1, by rw [hone z hz hzv hzw, map_one]⟩
    obtain ⟨c, hc⟩ := hincl x hxu
    obtain ⟨c', hc'⟩ := hincl y hyu
    rw [hc, hc']
    exact (Commute.all _ _).map _
  have key := congrArg (D.coxeterLift f h₂ hcomm) hW
  simp only [map_mul, map_pow, SimpleGraph.coxeterLift_simple] at key
  have hk : ∀ c : H, (gen hI 1 * incl hI c) ^ 2 =
      SemidirectProduct.inl (word [1, c]) := fun c => by
    rw [pow_two, mul_assoc, ← mul_assoc (incl hI c) (gen hI 1)]
    rw [show incl hI c * gen hI 1 * incl hI c = gen hI c by
      nth_rw 2 [show (incl hI c : Ext hI) = (incl hI c)⁻¹ by
        rw [eq_inv_iff_mul_eq_one, ← map_mul, hsq, map_one]]
      rw [incl_mul_gen_mul_inv, smul_eq_mul, mul_one]]
    rw [word_cons, word_cons, map_mul, map_mul]
    simp [gen]
  rw [hfu, hfv, hfw] at key
  have key' : Commute (SemidirectProduct.inl (word [1, a] ^ m) : Ext hI)
      (SemidirectProduct.inl (word [1, b] ^ n)) := by
    rw [map_pow, map_pow, ← hk, ← hk, ← pow_mul, ← pow_mul, mul_comm 2 m, mul_comm 2 n, pow_mul,
      pow_mul]
    exact (Commute.pow_pow key 2 2 :)
  refine not_commute_word_pair_pow (S := H) (x := 1) (y := a) (z := b) (by decide) (by decide)
    (by decide) hm hn (SemidirectProduct.inl_injective (φ := autHom hI) ?_)
  simpa only [map_mul] using key'.eq

end CoxeterExtension

end
