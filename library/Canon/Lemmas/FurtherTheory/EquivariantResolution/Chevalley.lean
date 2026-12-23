import Canon.Lemmas.FurtherTheory.EquivariantResolution.Enveloping
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# The Chevalley–Eilenberg differential of a module over `𝔫^ℓ`

The forms on `𝔫^ℓ` with values in a vector space on which the root vectors act.  The differential is
an odd derivation of products, commutes with equivariant linear maps, and squares to zero.

## Main definitions

* `FurtherTheory.EquivariantResolution.ceForm`: the differential.

## Main results

* `FurtherTheory.EquivariantResolution.ceForm_mul`: it is a derivation.
* `FurtherTheory.EquivariantResolution.ceForm_ceForm`: it squares to zero.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ} {Z : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] [AddCommGroup V''] [Module ℂ V'']

/-- The bracket terms of the root `(i, l)`: `∑_{i<j<l} ξ_{ij} ξ_{jl} ι_{il}`. -/
def bracketTerm (a : Root n ℓ) (m : Finset (Root n ℓ) → Z → V) : Finset (Root n ℓ) → Z → V :=
  ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
    Forms.ext (Root.mk a.copy a.row j j.2.1)
      (Forms.ext (Root.mk a.copy j a.col j.2.2) (Forms.int a m))

/-- The Chevalley–Eilenberg differential of forms with values in a vector space, for operators by
which the root vectors act. -/
def ceForm (x : Root n ℓ → V →ₗ[ℂ] V) (m : Finset (Root n ℓ) → Z → V) :
    Finset (Root n ℓ) → Z → V :=
  ∑ a, (Forms.ext a (fun T z => x a (m T z)) - bracketTerm a m)

theorem bracketTerm_add (a : Root n ℓ) (m m' : Finset (Root n ℓ) → Z → V) :
    bracketTerm a (m + m') = bracketTerm a m + bracketTerm a m' := by
  simp only [bracketTerm, Forms.int_add, Forms.ext_add, Finset.sum_add_distrib]

theorem ceForm_add (x : Root n ℓ → V →ₗ[ℂ] V) (m m' : Finset (Root n ℓ) → Z → V) :
    ceForm x (m + m') = ceForm x m + ceForm x m' := by
  simp only [ceForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (fun T z => x a ((m + m') T z)) = (fun T z => x a (m T z)) + fun T z => x a (m' T z) from
    funext fun T => funext fun z => map_add _ _ _, Forms.ext_add, bracketTerm_add]
  abel

/-- The differential as an additive map. -/
def ceHom (x : Root n ℓ → V →ₗ[ℂ] V) :
    (Finset (Root n ℓ) → Z → V) →+ (Finset (Root n ℓ) → Z → V) :=
  AddMonoidHom.mk' (ceForm x) (ceForm_add x)

theorem ceForm_sum (x : Root n ℓ → V →ₗ[ℂ] V) {α : Type*} (s : Finset α)
    (m : α → Finset (Root n ℓ) → Z → V) : ceForm x (∑ i ∈ s, m i) = ∑ i ∈ s, ceForm x (m i) :=
  map_sum (ceHom x) m s

theorem ext_map (L : V →ₗ[ℂ] V') (a : Root n ℓ) (m : Finset (Root n ℓ) → Z → V) :
    Forms.ext a (fun T z => L (m T z)) = fun T z => L (Forms.ext a m T z) := by
  funext T z
  simp [Forms.ext, Forms.mul]

theorem int_map (L : V →ₗ[ℂ] V') (a : Root n ℓ) (m : Finset (Root n ℓ) → Z → V) :
    Forms.int a (fun T z => L (m T z)) = fun T z => L (Forms.int a m T z) := by
  funext T z
  by_cases h : a ∈ T <;> simp [Forms.int, h]

/-- The differential commutes with equivariant linear maps. -/
theorem ceForm_map {x : Root n ℓ → V →ₗ[ℂ] V} {x' : Root n ℓ → V' →ₗ[ℂ] V'} (L : V →ₗ[ℂ] V')
    (hL : ∀ a v, L (x a v) = x' a (L v)) (m : Finset (Root n ℓ) → Z → V) :
    ceForm x' (fun T z => L (m T z)) = fun T z => L (ceForm x m T z) := by
  have hs : ∀ {α : Type} (s : Finset α) (m : α → Finset (Root n ℓ) → Z → V),
      (fun T z => L ((∑ i ∈ s, m i) T z)) = ∑ i ∈ s, fun T z => L (m i T z) := fun s m => by
    funext T z
    simp [Finset.sum_apply]
  rw [ceForm, ceForm, hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : bracketTerm a (fun T z => L (m T z)) = fun T z => L (bracketTerm a m T z) := by
    rw [bracketTerm, bracketTerm, hs]
    exact Finset.sum_congr rfl fun j _ => by rw [int_map, ext_map, ext_map]
  rw [hb, show (fun T z => x' a (L (m T z))) = fun T z => L (x a (m T z)) from
    funext fun T => funext fun z => (hL a _).symm, ext_map L]
  funext T z
  simp

/-- The differential is an odd derivation of products along equivariant bilinear maps. -/
theorem ceForm_mul {x : Root n ℓ → V →ₗ[ℂ] V} {x' : Root n ℓ → V' →ₗ[ℂ] V'}
    {x'' : Root n ℓ → V'' →ₗ[ℂ] V''} (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'')
    (hB : ∀ a v w, x'' a (B v w) = B (x a v) w + B v (x' a w)) {σ : V →ₗ[ℂ] V}
    (hσ : ∀ v, σ (σ v) = v) (hσx : ∀ a v, σ (x a v) = x a (σ v))
    (m : Finset (Root n ℓ) → Z → V) (m' : Finset (Root n ℓ) → Z → V') :
    ceForm x'' (Forms.mul B σ m m') =
      Forms.mul B σ (ceForm x m) m' + Forms.mul B σ (Forms.totalSign σ m) (ceForm x' m') := by
  simp only [ceForm, Forms.sum_mul, Forms.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpow : ∀ (k : ℕ) v, (σ ^ k) (x a v) = x a ((σ ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro v; simp [pow_succ', ih, hσx]
  have hlie : (fun T z => x'' a (Forms.mul B σ m m' T z)) =
      Forms.mul B σ (fun T z => x a (m T z)) m' + Forms.mul B σ m fun T z => x' a (m' T z) := by
    funext T z
    simp [Forms.mul, hB, hpow, smul_add, Finset.sum_add_distrib]
  have hts : ∀ m : Finset (Root n ℓ) → Z → V, Forms.totalSign σ (Forms.totalSign σ m) = m := by
    intro m
    funext T z
    simp [Forms.totalSign, hσ, smul_smul, ← mul_pow]
  rw [Forms.sub_mul, Forms.mul_sub, hlie, Forms.ext_add, Forms.ext_mul B σ a,
    Forms.ext_mul' B σ hσ a m]
  simp only [bracketTerm, Forms.int_mul B σ a m m', Forms.sum_mul, Forms.mul_sum, Forms.ext_add,
    Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by rw [Forms.ext_mul B σ, Forms.ext_mul B σ]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [Forms.ext_mul' B σ hσ, Forms.ext_mul' B σ hσ, hts]

/-- The differential of a form that is zero below a degree. -/
theorem ceForm_apply_eq_zero (x : Root n ℓ → V →ₗ[ℂ] V) {m : Finset (Root n ℓ) → Z → V}
    {T : Finset (Root n ℓ)} (h : ∀ U : Finset (Root n ℓ), U.card < T.card → m U = 0) (z : Z) :
    ceForm x m T z = 0 := by
  rw [ceForm, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Forms.ext_apply, bracketTerm, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_zero fun j _ => ?_, sub_zero]
  · split_ifs with ha
    · rw [h _ (Finset.card_erase_lt_of_mem ha), Pi.zero_apply, map_zero, smul_zero]
    · rfl
  · rw [Forms.ext_apply, Forms.ext_apply]
    split_ifs with h₁ h₂
    · have hc : (insert a ((T.erase (⟨a.copy, a.row, j, j.2.1⟩ : Root n ℓ)).erase
          ⟨a.copy, j, a.col, j.2.2⟩)).card < T.card := by
        have e₁ := Finset.card_erase_add_one h₁
        have e₂ := Finset.card_erase_add_one h₂
        have e₃ := Finset.card_insert_le a ((T.erase (⟨a.copy, a.row, j, j.2.1⟩ : Root n ℓ)).erase
          ⟨a.copy, j, a.col, j.2.2⟩)
        omega
      rw [Forms.int, h _ hc]
      simp
    · simp
    · rfl

/-! ### The square of the differential -/

/-- A point, as a space with an action of `B^ℓ`. -/
abbrev pointSpace (n ℓ : ℕ) : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n ℓ where
  Point := Unit
  ring := ⊤
  regular_inv _ _ := trivial
  regular_smul a _ := (prodRing _ _).algebraMap_mem (a ())

theorem ce_pointSpace (m : Finset (Root n ℓ) → (pointSpace n ℓ).Point → ℂ) :
    (pointSpace n ℓ).ceOn (1 : Representation ℂ (EquivGroup Unit n ℓ) ℂ) Finset.univ m =
      ceForm 0 m := by
  have hl : ∀ (a : Root n ℓ) (f : (pointSpace n ℓ).Point → ℂ),
      (pointSpace n ℓ).lie (1 : Representation ℂ (EquivGroup Unit n ℓ) ℂ) a f = 0 := fun a f =>
    (curveDeriv_const f :)
  simp only [BorelSpace.ceOn, ceForm, Finset.mem_univ, Finset.filter_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  funext T
  exact hl a (m T)

theorem mem_cochains_pointSpace (m : Finset (Root n ℓ) → (pointSpace n ℓ).Point → ℂ) :
    m ∈ (pointSpace n ℓ).cochains ℂ := fun _ => regularMaps_complex.2 trivial

theorem ceForm_ceForm_scalar (m : Finset (Root n ℓ) → Unit → ℂ) : ceForm 0 (ceForm 0 m) = 0 := by
  have h := BorelSpace.ceOn_ceOn (K := Finset.univ) (S := pointSpace n ℓ) isRationalRep_trivial
    (mem_cochains_pointSpace m)
  rwa [ce_pointSpace, ce_pointSpace] at h

theorem totalSign_ext (σ : V →ₗ[ℂ] V) (a : Root n ℓ) (m : Finset (Root n ℓ) → Z → V) :
    Forms.totalSign σ (Forms.ext a m) = -Forms.ext a (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, Pi.neg_apply, Forms.ext_apply]
  split_ifs with h
  · rw [← Finset.card_erase_add_one h, pow_succ]
    simp [smul_smul, mul_comm]
  · simp

theorem totalSign_int (σ : V →ₗ[ℂ] V) (a : Root n ℓ) (m : Finset (Root n ℓ) → Z → V) :
    Forms.totalSign σ (Forms.int a m) = -Forms.int a (Forms.totalSign σ m) := by
  funext T z
  by_cases h : a ∈ T
  · simp [Forms.totalSign, Forms.int, h]
  · simp [Forms.totalSign, Forms.int, h, pow_succ, smul_smul, mul_comm]

/-- The differential anticommutes with the sign of the total degree. -/
theorem totalSign_ceForm {x : Root n ℓ → V →ₗ[ℂ] V} {σ : V →ₗ[ℂ] V}
    (hσx : ∀ a v, σ (x a v) = x a (σ v)) (m : Finset (Root n ℓ) → Z → V) :
    Forms.totalSign σ (ceForm x m) = -ceForm x (Forms.totalSign σ m) := by
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → Finset (Root n ℓ) → Z → V),
      Forms.totalSign σ (∑ i ∈ s, f i) = ∑ i ∈ s, Forms.totalSign σ (f i) := fun s f =>
    map_sum (AddMonoidHom.mk' (Forms.totalSign σ) (Forms.totalSign_add σ)) f s
  have hb : ∀ a, Forms.totalSign σ (bracketTerm a m) = -bracketTerm a (Forms.totalSign σ m) :=
    fun a => by
      rw [bracketTerm, hsum, bracketTerm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [totalSign_ext, totalSign_int, Forms.ext_neg, neg_neg]
  rw [ceForm, ceForm, hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsub : ∀ m m' : Finset (Root n ℓ) → Z → V, Forms.totalSign σ (m - m') =
      Forms.totalSign σ m - Forms.totalSign σ m' := fun m m' =>
    map_sub (AddMonoidHom.mk' (Forms.totalSign σ) (Forms.totalSign_add σ)) m m'
  rw [hsub, totalSign_ext, hb, neg_sub_neg, neg_sub]
  congr 2
  funext T z
  simp [Forms.totalSign, hσx]

theorem totalSign_id_ceForm (x : Root n ℓ → V →ₗ[ℂ] V) (m : Finset (Root n ℓ) → Z → V) :
    Forms.totalSign LinearMap.id (ceForm x m) = -ceForm x (Forms.totalSign LinearMap.id m) :=
  totalSign_ceForm (σ := LinearMap.id) (x := x) (fun _ _ => rfl) m

variable {x : Root n ℓ → Module.End ℂ V}

theorem map_single (L : V →ₗ[ℂ] V') (A : Finset (Root n ℓ)) (f : Z → V) :
    (fun T z => L (Forms.single A f T z)) = Forms.single A fun z => L (f z) := by
  funext T z
  by_cases h : T = A
  · subst h; simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

/-- The differential of a value. -/
theorem ceForm_single_empty (x : Root n ℓ → V →ₗ[ℂ] V) (f : Z → V) :
    ceForm x (Forms.single ∅ f) =
      ∑ a, Forms.ext a (Forms.single ∅ fun z => x a (f z)) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_single, bracketTerm, Finset.sum_eq_zero fun j _ => ?_, sub_zero]
  rw [Forms.int_single, if_neg (Finset.notMem_empty a)]
  simp [Forms.ext]

theorem ceForm_single_empty_singleton (x : Root n ℓ → V →ₗ[ℂ] V) (f : Z → V) (a : Root n ℓ)
    (z : Z) : ceForm x (Forms.single ∅ f) {a} z = x a (f z) := by
  rw [ceForm_single_empty, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a
    (fun b _ hb => by rw [Forms.ext_apply, if_neg (by simpa using hb)])
    fun h => absurd (Finset.mem_univ a) h, Forms.ext_apply, if_pos (Finset.mem_singleton_self a),
    Finset.erase_singleton, Forms.shuffle_empty_right, one_smul, Forms.single_apply_self]

/-- The differential of a value times a generator. -/
theorem ceForm_ext_single_empty (x : Root n ℓ → V →ₗ[ℂ] V) (b : Root n ℓ) (f : Z → V) :
    ceForm x (Forms.ext b (Forms.single ∅ f)) =
      (∑ a, Forms.ext a (Forms.ext b (Forms.single ∅ fun z => x a (f z)))) -
      ∑ j : {j : Fin n // b.row < j ∧ j < b.col}, Forms.ext (Root.mk b.copy b.row j j.2.1)
        (Forms.ext (Root.mk b.copy j b.col j.2.2) (Forms.single ∅ f)) := by
  rw [ceForm, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by
      rw [← Forms.single_singleton, map_single, Forms.single_singleton b]
  · rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Forms.single_singleton b, Forms.int_single, if_pos (Finset.mem_singleton_self b)]
      congr 2
      simp [Finset.erase_singleton]
    · intro a _ ha
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Forms.single_singleton b, Forms.int_single, if_neg (by simpa using ha)]
      simp [Forms.ext]
    · exact fun h => absurd (Finset.mem_univ b) h

/-- The square of the differential kills values. -/
theorem ceForm_ceForm_single_empty (hx : IsRootFamily x) (f : Z → V) :
    ceForm x (ceForm x (Forms.single ∅ f)) = 0 := by
  let E : Root n ℓ → Root n ℓ → (Z → V) → Finset (Root n ℓ) → Z → V :=
    fun a b g => Forms.ext a (Forms.ext b (Forms.single ∅ g))
  have hs : ∀ g g' : Z → V, Forms.single (∅ : Finset (Root n ℓ)) (g - g') =
      Forms.single ∅ g - Forms.single ∅ g' := fun g g' => by
    funext T
    by_cases h : T = ∅
    · subst h; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  have hEsub : ∀ a b g g', E a b (g - g') = E a b g - E a b g' := fun a b g g' => by
    simp only [E, hs, Forms.ext_sub]
  have hE0 : ∀ a b, E a b 0 = 0 := fun a b => by simpa using hEsub a b 0 0
  have hanti : ∀ a b g, E a b g = -E b a g := fun a b g => Forms.ext_ext a b _
  let C : Root n ℓ → Root n ℓ → Z → V := fun a b z =>
    (if h : a.Composes b then x (a.comp b h) else 0) (f z)
  set P := ∑ b, ∑ a, E a b (fun z => x a (x b (f z))) with hP
  set Q := ∑ b : Root n ℓ, ∑ j : {j : Fin n // b.row < j ∧ j < b.col},
    E (Root.mk b.copy b.row j j.2.1) (Root.mk b.copy j b.col j.2.2) (fun z => x b (f z)) with hQ
  have hd : ceForm x (ceForm x (Forms.single ∅ f)) = P - Q := by
    rw [ceForm_single_empty, ceForm_sum, hP, hQ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => ceForm_ext_single_empty x b _
  have hswap : ∑ b, ∑ a, E a b (fun z => x b (x a (f z))) = -P := by
    rw [hP, Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hanti _ _ _
  have hCsum : ∑ b, ∑ a, E a b (C a b) = Q := by
    rw [hQ, ← Finset.sum_product', Finset.sum_sigma']
    rw [← Finset.sum_filter_of_ne (p := fun y : Root n ℓ × Root n ℓ => y.2.Composes y.1)]
    · refine Finset.sum_bij' (fun y hy => ⟨y.2.comp y.1 (Finset.mem_filter.1 hy).2,
          ⟨y.1.row, (Finset.mem_filter.1 hy).2.2 ▸ y.2.row_lt_col, y.1.row_lt_col⟩⟩)
        (fun y _ => (Root.mk y.1.copy y.2.1 y.1.col y.2.2.2,
          Root.mk y.1.copy y.1.row y.2.1 y.2.2.1)) ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => Finset.mem_univ _
      · intro y _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩
      · intro y hy
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hy).2
        exact Prod.ext (Root.ext' h₁ rfl rfl) (Root.ext' rfl rfl h₂.symm)
      · intro y _
        rfl
      · intro y hy
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hy).2
        simp only [C, dif_pos (Finset.mem_filter.1 hy).2]
        congr 1
        · exact Root.ext' rfl rfl h₂
        · exact Root.ext' h₁.symm rfl rfl
    · intro y _ hy
      by_contra h
      refine hy ?_
      simp only [C, dif_neg h, LinearMap.zero_apply]
      exact hE0 _ _
  have hCsum' : ∑ b, ∑ a, E a b (C b a) = -Q := by
    rw [← hCsum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hanti _ _ _
  have h2 : P + P = Q + Q := by
    calc P + P = P - ∑ b, ∑ a, E a b (fun z => x b (x a (f z))) := by rw [hswap, sub_neg_eq_add]
      _ = ∑ b, ∑ a, E a b (C a b - C b a) := by
          rw [hP, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← hEsub]
          congr 1
          funext z
          exact LinearMap.congr_fun (hx a b) (f z)
      _ = Q + Q := by
          simp only [hEsub, Finset.sum_sub_distrib, hCsum, hCsum', sub_neg_eq_add]
  have : (2 : ℂ) • (P - Q) = 0 := by
    rw [two_smul, sub_add_sub_comm, h2, sub_self]
  rw [hd]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- The differential squares to zero. -/
theorem ceForm_ceForm (hx : IsRootFamily x) (m : Finset (Root n ℓ) → Unit → V) :
    ceForm x (ceForm x m) = 0 := by
  rw [← Forms.sum_single m, ceForm_sum, ceForm_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  have hB : ∀ (a : Root n ℓ) (c : ℂ) (v : V), x a (LinearMap.lsmul ℂ V c v) =
      LinearMap.lsmul ℂ V ((0 : Root n ℓ → ℂ →ₗ[ℂ] ℂ) a c) v + LinearMap.lsmul ℂ V c (x a v) :=
    fun a c v => by simp
  have hmul : ∀ (ω : Finset (Root n ℓ) → Unit → ℂ) (m : Finset (Root n ℓ) → Unit → V),
      ceForm x (Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id ω m) =
        Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id (ceForm 0 ω) m +
          Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id (Forms.totalSign LinearMap.id ω)
            (ceForm x m) :=
    ceForm_mul _ hB (fun _ => rfl) fun _ _ => rfl
  have e : Forms.single A (m A) = Forms.mul (LinearMap.lsmul ℂ V) LinearMap.id
      (Forms.single A fun _ => (1 : ℂ)) (Forms.single ∅ (m A)) := by
    rw [Forms.mul_single_empty]
    funext T z
    by_cases h : T = A
    · subst h; simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]
  rw [e, hmul, ceForm_add, hmul, hmul, ceForm_ceForm_scalar, ceForm_ceForm_single_empty hx,
    totalSign_id_ceForm, Forms.zero_mul, Forms.mul_zero, Forms.neg_mul]
  abel

end FurtherTheory.EquivariantResolution
