/-
A module of the Hecke algebra is determined by its restriction to one strand less; density.
-/
import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.KazhdanWenzl.ShapeLemma

/-!
# Modules of the Hecke algebra and their restrictions

Let `q` be a generic parameter of a field `k` and `H_m = HeckeAlgebraB k (q - 1) q m`, with its
Specht modules `HeckeAlgebraB.Seminormal.Specht hq μ` for the Young diagrams `μ` with `m` cells.

* `SimpleFamily.card_filter_eq_of_linearEquiv_pi_fintype`: uniqueness of multiplicities for
  products over arbitrary finite index types.
* `HeckeAlgebraB.Seminormal.Specht.nonempty_linearEquiv_of_restrict`: a module `W` of finite
  dimension over `H_(m+1)` whose restriction to `H_m` is the product of the Specht modules of
  the diagrams obtained from `lam` by removing a cell is isomorphic to the Specht module of
  `lam`, or `lam` is one of `(2, 1)`, `(3, 1)`, `(2, 1, 1)` and `W` is the product of two
  Specht modules, as in `YoungDiagram.shape_lemma`.
* `HeckeAlgebraB.Seminormal.Specht.surjective_of_linearEquiv`,
  `HeckeAlgebraB.Seminormal.Specht.map_eq_zero_iff_of_linearEquiv`: density: an algebra map
  from `H_m` to an algebra `A` that acts faithfully on a family of modules isomorphic, through
  the map, to Specht modules of different diagrams is surjective, and its kernel consists of
  the elements that act by zero on these Specht modules.

The first statement takes as a hypothesis the branching rule of the Specht modules of
`H_(m+1)`: the restriction of the Specht module of `ν` to `H_m` is the product of the Specht
modules of the diagrams obtained from `ν` by removing a cell.
-/

open Module

namespace SimpleFamily

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower k A (V i)] [∀ i, IsSimpleModule A (V i)]

/-- **Uniqueness of multiplicities**, for products over finite index types: for pairwise
non-isomorphic simple modules whose endomorphisms are scalars, two finite products of them that
are isomorphic contain each of them the same number of times. -/
theorem card_filter_eq_of_linearEquiv_pi_fintype (hV : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[A] V j))
    (hend : ∀ i (φ : Module.End A (V i)), ∃ c : k, ∀ v, φ v = c • v) [DecidableEq ι]
    {α β : Type*} [Fintype α] [Fintype β] {l : α → ι} {l' : β → ι}
    (e : (Π a, V (l a)) ≃ₗ[A] (Π b, V (l' b))) (i : ι) :
    (Finset.univ.filter fun a => i = l a).card = (Finset.univ.filter fun b => i = l' b).card := by
  let ea := Fintype.equivFin α
  let eb := Fintype.equivFin β
  let E : (Π a' : Fin (Fintype.card α), V (l (ea.symm a'))) ≃ₗ[A]
      (Π b' : Fin (Fintype.card β), V (l' (eb.symm b'))) :=
    (LinearEquiv.piCongrLeft' A (fun a => V (l a)) ea).symm ≪≫ₗ e ≪≫ₗ
      LinearEquiv.piCongrLeft' A (fun b => V (l' b)) eb
  have h := card_filter_eq_of_linearEquiv_pi hV hend E i
  have h1 : (Finset.univ.filter fun a' : Fin (Fintype.card α) => i = l (ea.symm a')).card =
      (Finset.univ.filter fun a => i = l a).card :=
    Finset.card_equiv ea.symm fun a' => by simp
  have h2 : (Finset.univ.filter fun b' : Fin (Fintype.card β) => i = l' (eb.symm b')).card =
      (Finset.univ.filter fun b => i = l' b).card :=
    Finset.card_equiv eb.symm fun b' => by simp
  rw [← h1, ← h2]
  exact h

end SimpleFamily

namespace HeckeAlgebraB

namespace Seminormal

universe u

variable {k : Type u} [Field k] {q : k} {m : ℕ}

namespace Specht

section Restrict

/-- **A module is determined by its restriction to one strand less.** Let `lam` be a Young
diagram with `m + 1 ≥ 3` cells and `W` a module of finite dimension over the Hecke algebra on
`m + 1` strands, at a generic parameter, whose restriction to the Hecke algebra on `m` strands
is isomorphic to the product of the Specht modules of the diagrams with `m` cells contained in
`lam`.  Then `W` is isomorphic to the Specht module of `lam`, or `lam` has at most four cells
and `W` is isomorphic to the product of two Specht modules, in one of three cases:
`lam = (2, 1)` with `(3)` and `(1, 1, 1)`; `lam = (3, 1)` with `(4)` and `(2, 2)`;
`lam = (2, 1, 1)` with `(2, 2)` and `(1, 1, 1, 1)`.

Hypothesis on the Hecke algebra on `m + 1` strands: the Specht module of `ν` restricts to the
product of the Specht modules of the diagrams with `m` cells contained in `ν` (`hbranch`). -/
theorem nonempty_linearEquiv_of_restrict (hq : IsGeneric q) (m : ℕ) (lam : YD (m + 1))
    (hm : 3 ≤ m + 1)
    (hbranch : ∀ ν : YD (m + 1), ∃ g : Specht hq ν ≃ₗ[k]
      (Π μ : {μ : YD m // μ.1 ≤ ν.1}, Specht hq μ.1),
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (v : Specht hq ν),
        g (incl (q - 1) q (Nat.le_succ m) x • v) = x • g v)
    (W : Type*) [AddCommGroup W] [Module k W] [Module (HeckeAlgebraB k (q - 1) q (m + 1)) W]
    [IsScalarTower k (HeckeAlgebraB k (q - 1) q (m + 1)) W] [Module.Finite k W]
    (f : W ≃ₗ[k] (Π μ : {μ : YD m // μ.1 ≤ lam.1}, Specht hq μ.1))
    (hf : ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : W),
      f (incl (q - 1) q (Nat.le_succ m) x • w) = x • f w) :
    Nonempty (W ≃ₗ[HeckeAlgebraB k (q - 1) q (m + 1)] Specht hq lam) ∨
      (m + 1 ≤ 4 ∧ ∃ A B : YD (m + 1),
        Nonempty (W ≃ₗ[HeckeAlgebraB k (q - 1) q (m + 1)] (Specht hq A × Specht hq B)) ∧
        ((lam.1 = YoungDiagram.ofRowLens [2, 1] (by decide) ∧
            A.1 = YoungDiagram.ofRowLens [3] (by decide) ∧
            B.1 = YoungDiagram.ofRowLens [1, 1, 1] (by decide)) ∨
          (lam.1 = YoungDiagram.ofRowLens [3, 1] (by decide) ∧
            A.1 = YoungDiagram.ofRowLens [4] (by decide) ∧
            B.1 = YoungDiagram.ofRowLens [2, 2] (by decide)) ∨
          (lam.1 = YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∧
            A.1 = YoungDiagram.ofRowLens [2, 2] (by decide) ∧
            B.1 = YoungDiagram.ofRowLens [1, 1, 1, 1] (by decide)))) := by
  classical
  have hfinW : Module.Finite (HeckeAlgebraB k (q - 1) q (m + 1)) W :=
    Module.Finite.of_restrictScalars_finite k _ W
  obtain ⟨n, ν, ⟨eW⟩⟩ :=
    SimpleFamily.exists_linearEquiv_pi_of_bijective (Specht.action_bijective hq (m + 1)) W
  choose g hg using hbranch
  have : ∀ ν : YD (m + 1), Fintype {μ : YD m // μ.1 ≤ ν.1} := fun ν => Fintype.ofFinite _
  -- the two decompositions of the restriction of `W`
  let F₀ : (Π b : {μ : YD m // μ.1 ≤ lam.1}, Specht hq b.1) ≃ₗ[k]
      (Π a : (Σ j : Fin n, {μ : YD m // μ.1 ≤ (ν j).1}), Specht hq a.2.1) :=
    f.symm ≪≫ₗ eW.restrictScalars k ≪≫ₗ LinearEquiv.piCongrRight (fun j => g (ν j)) ≪≫ₗ
      (LinearEquiv.piCurry k
        (fun (j : Fin n) (μ : {μ : YD m // μ.1 ≤ (ν j).1}) => Specht hq μ.1)).symm
  have hF₀ : ∀ (x : HeckeAlgebraB k (q - 1) q m)
      (v : Π b : {μ : YD m // μ.1 ≤ lam.1}, Specht hq b.1), F₀ (x • v) = x • F₀ v := by
    intro x v
    have h1 : f.symm (x • v) = incl (q - 1) q (Nat.le_succ m) x • f.symm v := by
      apply f.injective
      rw [hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext a
    change g (ν a.1) (eW (f.symm (x • v)) a.1) a.2 = x • g (ν a.1) (eW (f.symm v) a.1) a.2
    rw [h1, map_smul, Pi.smul_apply, hg, Pi.smul_apply]
  let F : (Π b : {μ : YD m // μ.1 ≤ lam.1}, Specht hq b.1) ≃ₗ[HeckeAlgebraB k (q - 1) q m]
      (Π a : (Σ j : Fin n, {μ : YD m // μ.1 ≤ (ν j).1}), Specht hq a.2.1) :=
    F₀.toAddEquiv.toLinearEquiv hF₀
  -- multiplicities
  have hcount : ∀ μ : YD m, (if μ.1 ≤ lam.1 then 1 else 0) =
      (Finset.univ.filter fun j : Fin n => μ.1 ≤ (ν j).1).card := by
    intro μ
    have h := SimpleFamily.card_filter_eq_of_linearEquiv_pi_fintype
      (V := fun μ : YD m => Specht hq μ) (fun i j hij => Specht.isEmpty_linearEquiv hq hij)
      (Specht.exists_end_eq_smul hq) (l := fun b : {μ : YD m // μ.1 ≤ lam.1} => b.1)
      (l' := fun a : (Σ j : Fin n, {μ : YD m // μ.1 ≤ (ν j).1}) => a.2.1) F μ
    have hα : (Finset.univ.filter fun b : {μ : YD m // μ.1 ≤ lam.1} => μ = b.1).card =
        if μ.1 ≤ lam.1 then 1 else 0 := by
      by_cases hμ : μ.1 ≤ lam.1
      · rw [if_pos hμ, Finset.card_eq_one]
        refine ⟨⟨μ, hμ⟩, ?_⟩
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hb => Subtype.ext hb.symm, fun hb => by rw [hb]⟩
      · rw [if_neg hμ, Finset.card_eq_zero]
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl
        exact hμ b.2
    have hβ : (Finset.univ.filter fun a : (Σ j : Fin n, {μ : YD m // μ.1 ≤ (ν j).1}) =>
        μ = a.2.1).card = (Finset.univ.filter fun j : Fin n => μ.1 ≤ (ν j).1).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [ha]
        exact a.2.2
      · rintro ⟨j, μ₁, h₁⟩ ha ⟨j', μ₂, h₂⟩ ha' hjj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
        simp only at hjj
        subst hjj
        subst ha
        subst ha'
        rfl
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j, ⟨μ, hj⟩⟩, by simp, rfl⟩
    rw [← hα, h, hβ]
  -- the shape lemma
  have hcardν : ∀ j, (ν j).1.card = lam.1.card := fun j => (ν j).2.trans lam.2.symm
  have ha : ∀ j μ₀, μ₀ ≤ (ν j).1 → (ν j).1.card = μ₀.card + 1 → μ₀ ≤ lam.1 := by
    intro j μ₀ hle hcd
    have hμ₀ : μ₀.card = m := by
      have := (ν j).2
      omega
    by_contra hcon
    have h := hcount ⟨μ₀, hμ₀⟩
    rw [if_neg hcon] at h
    have hmem : j ∈ Finset.univ.filter fun j : Fin n => μ₀ ≤ (ν j).1 := by simpa using hle
    rw [Finset.card_eq_zero.mp h.symm] at hmem
    exact absurd hmem (Finset.notMem_empty j)
  have hb : ∀ μ₀, μ₀ ≤ lam.1 → lam.1.card = μ₀.card + 1 → ∃! j, μ₀ ≤ (ν j).1 := by
    intro μ₀ hle hcd
    have hμ₀ : μ₀.card = m := by
      have := lam.2
      omega
    have h := hcount ⟨μ₀, hμ₀⟩
    rw [if_pos hle] at h
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h.symm
    have hmem : ∀ j, μ₀ ≤ (ν j).1 ↔ j = j₀ := fun j => by
      have := Finset.ext_iff.mp hj₀ j
      simpa using this
    exact ⟨j₀, (hmem j₀).2 rfl, fun j hj => (hmem j).1 hj⟩
  rcases YoungDiagram.shape_lemma lam.1 (fun j => (ν j).1) (by rw [lam.2]; exact hm) hcardν ha hb
    with ⟨j, hj, hall⟩ | ⟨h4, j₁, j₂, hne, hall, hcases⟩
  · left
    have hνj : ν j = lam := Subtype.ext hj
    have hbij' : Function.Bijective
        (LinearMap.proj (R := HeckeAlgebraB k (q - 1) q (m + 1))
          (φ := fun j => Specht hq (ν j)) j) := by
      constructor
      · intro u u' huu
        funext j'
        obtain rfl := hall j'
        exact huu
      · intro v
        exact ⟨Pi.single j v, by simp⟩
    rw [← hνj]
    exact ⟨eW ≪≫ₗ LinearEquiv.ofBijective _ hbij'⟩
  · right
    refine ⟨by rw [← lam.2]; exact h4, ν j₁, ν j₂, ?_, hcases⟩
    have hbij' : Function.Bijective
        ((LinearMap.proj (R := HeckeAlgebraB k (q - 1) q (m + 1))
          (φ := fun j => Specht hq (ν j)) j₁).prod (LinearMap.proj j₂)) := by
      constructor
      · intro u u' huu
        have h1 : u j₁ = u' j₁ := congrArg Prod.fst huu
        have h2 : u j₂ = u' j₂ := congrArg Prod.snd huu
        funext j'
        rcases hall j' with rfl | rfl
        · exact h1
        · exact h2
      · rintro ⟨a, b⟩
        have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
        refine ⟨Pi.single j₁ a + Pi.single j₂ b, Prod.ext ?_ ?_⟩
        · change (Pi.single j₁ a + Pi.single j₂ b : Π j, Specht hq (ν j)) j₁ = a
          rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj, add_zero]
        · change (Pi.single j₁ a + Pi.single j₂ b : Π j, Specht hq (ν j)) j₂ = b
          rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_same, zero_add]
    exact ⟨eW ≪≫ₗ LinearEquiv.ofBijective _ hbij'⟩

end Restrict

section Density

variable (hq : IsGeneric q) {ι : Type*} (lam : ι → YD m) (hlam : Function.Injective lam)
  {A : Type*} [Ring A] [Algebra k A] (φ : HeckeAlgebraB k (q - 1) q m →ₐ[k] A) (W : ι → Type*)
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module A (W i)]
  [∀ i, IsScalarTower k A (W i)] (hA : Function.Injective (SimpleFamily.action k A W))
  (e : ∀ i, W i ≃ₗ[k] Specht hq (lam i))
  (he : ∀ i (x : HeckeAlgebraB k (q - 1) q m) (w : W i), e i (φ x • w) = x • e i w)

include hlam hA he in
/-- **Density.** Let `φ` be an algebra map from the Hecke algebra at a generic parameter to an
algebra `A` that acts faithfully on a family of modules `W i`, each of which is, through `φ`,
isomorphic to the Specht module of a Young diagram `lam i`, the diagrams being different.  Then
`φ` is surjective. -/
theorem surjective_of_linearEquiv : Function.Surjective φ := by
  classical
  have : Finite ι := Finite.of_injective lam hlam
  have := Fintype.ofFinite ι
  intro a
  let y' : Π i, Module.End k (Specht hq (lam i)) := fun i =>
    (e i).toLinearMap ∘ₗ SimpleFamily.action k A W a i ∘ₗ (e i).symm.toLinearMap
  let y : Π μ : YD m, Module.End k (Specht hq μ) := ∑ i, Pi.single (lam i) (y' i)
  have hy : ∀ i, y (lam i) = y' i := by
    intro i
    change (∑ i', Pi.single (lam i') (y' i') : Π μ : YD m, Module.End k (Specht hq μ)) (lam i) = _
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact Pi.single_eq_same _ _
    · intro i' _ hne
      exact Pi.single_eq_of_ne (fun h => hne (hlam h).symm) _
    · exact fun hn => absurd (Finset.mem_univ i) hn
  obtain ⟨x, hx⟩ := Specht.action_surjective hq m y
  refine ⟨x, hA ?_⟩
  funext i
  refine LinearMap.ext fun w => ?_
  apply (e i).injective
  rw [SimpleFamily.action_apply, SimpleFamily.action_apply, he]
  have h2 : x • e i w = y (lam i) (e i w) := by
    rw [← hx]
    rfl
  rw [h2, hy]
  change e i (a • (e i).symm (e i w)) = e i (a • w)
  rw [LinearEquiv.symm_apply_apply]

include hA he in
/-- **The kernel.** Let `φ` be an algebra map from the Hecke algebra at a generic parameter to
an algebra `A` that acts faithfully on a family of modules `W i`, each of which is, through
`φ`, isomorphic to the Specht module of a Young diagram `lam i`.  Then the kernel of `φ`
consists of the elements that act by zero on these Specht modules. -/
theorem map_eq_zero_iff_of_linearEquiv (x : HeckeAlgebraB k (q - 1) q m) :
    φ x = 0 ↔ ∀ i (v : Specht hq (lam i)), x • v = 0 := by
  constructor
  · intro hx i v
    have h := he i x ((e i).symm v)
    rw [LinearEquiv.apply_symm_apply, hx, zero_smul, map_zero] at h
    exact h.symm
  · intro hx
    apply hA
    rw [map_zero]
    funext i
    refine LinearMap.ext fun w => ?_
    apply (e i).injective
    rw [SimpleFamily.action_apply, he, hx, Pi.zero_apply, LinearMap.zero_apply, map_zero]

end Density

end Specht

end Seminormal

end HeckeAlgebraB
