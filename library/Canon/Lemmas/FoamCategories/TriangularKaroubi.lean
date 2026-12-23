/-
Idempotents split in an additive category that is triangular with the integers on the diagonal.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Idempotents in triangular additive categories

Let every identity of an additive category be a sum of composites through objects `S i` with
endomorphism ring `ℤ`, and let a nonzero morphism from `S i` to another `S j` raise a rank
function.  Then every idempotent splits.  This is the situation of the degree-zero morphisms of a
graded category of foams over `ℤ`, into which a 2-functor on a category of divided powers has to
be extended.

## Main results

* `FoamCat.exists_split_of_upper`: an upper triangular idempotent splits if its diagonal does.
* `FoamCat.exists_idempotent_factor`: an idempotent integer matrix is a product `A * B` with
  `B * A = 1`.
* `FoamCat.sumsThrough`: the sums of composites through given objects.
* `FoamCat.isIdempotentComplete_of_triangular`: the theorem.
-/

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- An idempotent of an object made of `A` and `B` with no morphisms from `B` to `A` splits as
soon as its two diagonal entries split. -/
theorem exists_split_of_upper {X A B : C} (iA : A ⟶ X) (pA : X ⟶ A) (iB : B ⟶ X) (pB : X ⟶ B)
    (hA : iA ≫ pA = 𝟙 A) (hB : iB ≫ pB = 𝟙 B) (htot : pA ≫ iA + pB ≫ iB = 𝟙 X)
    (hBA : ∀ g : B ⟶ A, g = 0) (e : X ⟶ X) (he : e ≫ e = e)
    (hsA : ∀ a : A ⟶ A, a ≫ a = a → ∃ (P : C) (i : P ⟶ A) (r : A ⟶ P), i ≫ r = 𝟙 P ∧ r ≫ i = a)
    (hsB : ∀ a : B ⟶ B, a ≫ a = a → ∃ (P : C) (i : P ⟶ B) (r : B ⟶ P), i ≫ r = 𝟙 P ∧ r ≫ i = a) :
    ∃ (P : C) (i : P ⟶ X) (r : X ⟶ P), i ≫ r = 𝟙 P ∧ r ≫ i = e := by
  have hAB : iA ≫ pB = 0 := by
    have h := iA ≫= htot =≫ pB
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hB, Category.comp_id,
      Category.id_comp, reassoc_of% hA] at h
    simpa using h
  have hBA' : iB ≫ pA = 0 := hBA _
  obtain ⟨a, ha⟩ : ∃ a, a = iA ≫ e ≫ pA := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = iA ≫ e ≫ pB := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = iB ≫ e ≫ pB := ⟨_, rfl⟩
  have hdec : ∀ {U V : C} (f : U ⟶ X) (g : X ⟶ V),
      f ≫ g = (f ≫ pA) ≫ iA ≫ g + (f ≫ pB) ≫ iB ≫ g := by
    intro U V f g
    conv_lhs => rw [← Category.id_comp g, ← htot]
    simp
  have h0 : iB ≫ e ≫ pA = 0 := hBA _
  have hcomp : ∀ {U V : C} (f : U ⟶ X) (g : X ⟶ V), f ≫ e ≫ g =
      (f ≫ e ≫ pA) ≫ iA ≫ e ≫ g + (f ≫ e ≫ pB) ≫ iB ≫ e ≫ g := by
    intro U V f g
    conv_lhs => rw [← he]
    simpa using hdec (f ≫ e) (e ≫ g)
  have haa : a ≫ a = a := by
    have h := hcomp iA pA
    rw [h0, comp_zero, add_zero, ← ha] at h
    exact h.symm
  have hcc : c ≫ c = c := by
    have h := hcomp iB pB
    rw [h0, zero_comp, zero_add, ← hc] at h
    exact h.symm
  have hab : b = a ≫ b + b ≫ c := by
    have h := hcomp iA pB
    rwa [← ha, ← hb, ← hc] at h
  obtain ⟨P, i₁, r₁, hir₁, hri₁⟩ := hsA a haa
  obtain ⟨Q, i₂, r₂, hir₂, hri₂⟩ := hsB c hcc
  have habc : a ≫ b ≫ c = 0 := by
    have h := a ≫= hab
    rw [Preadditive.comp_add, reassoc_of% haa] at h
    simpa using h.symm
  have hibr : i₁ ≫ b ≫ r₂ = 0 := by
    have h1 : i₁ ≫ b ≫ r₂ = i₁ ≫ (a ≫ b ≫ c) ≫ r₂ := by
      simp [← hri₁, ← hri₂, reassoc_of% hir₁, hir₂]
    rw [h1, habc, zero_comp, comp_zero]
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  refine ⟨P ⊞ Q, biprod.desc (i₁ ≫ iA + i₁ ≫ b ≫ iB) (i₂ ≫ iB),
    biprod.lift (pA ≫ r₁) (pA ≫ b ≫ r₂ + pB ≫ r₂), ?_, ?_⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [hibr, hir₁, hir₂, reassoc_of% hA, reassoc_of% hB, reassoc_of% hAB, reassoc_of% hBA']
  · have hsplit : e = pA ≫ a ≫ iA + pA ≫ b ≫ iB + pB ≫ c ≫ iB := by
      have h1 : e = (pA ≫ iA + pB ≫ iB) ≫ e ≫ (pA ≫ iA + pB ≫ iB) := by rw [htot]; simp
      rw [h1]
      simp [ha, hb, hc, reassoc_of% h0]
      abel
    rw [hsplit]
    conv_rhs => rw [hab]
    simp [← hri₁, ← hri₂]
    abel

/-- An idempotent integer matrix is a product `A * B` with `B * A = 1`. -/
theorem exists_idempotent_factor {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℤ)
    (hM : M * M = M) :
    ∃ (r : ℕ) (A : Matrix J (Fin r) ℤ) (B : Matrix (Fin r) J ℤ), A * B = M ∧ B * A = 1 := by
  set f : (J → ℤ) →ₗ[ℤ] (J → ℤ) := Matrix.toLin' M
  let bJ := Pi.basisFun ℤ J
  obtain ⟨n, bR⟩ := Submodule.basisOfPid bJ (LinearMap.range f)
  refine ⟨n, LinearMap.toMatrix bR bJ (LinearMap.range f).subtype,
    LinearMap.toMatrix bJ bR f.rangeRestrict, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, show (LinearMap.range f).subtype ∘ₗ f.rangeRestrict = f from rfl,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix_comp, show f.rangeRestrict ∘ₗ (LinearMap.range f).subtype =
      LinearMap.id from ?_, LinearMap.toMatrix_id]
    refine LinearMap.ext fun ⟨v, w, hw⟩ => Subtype.ext ?_
    show f v = v
    rw [← hw, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hM]

/-- An idempotent of a finite direct sum of copies of an object with endomorphism ring `ℤ`
splits. -/
theorem exists_split_of_isotypic {J : Type} [Fintype J] {S : C} (T : J → C) (hT : ∀ j, T j = S)
    (hS : Function.Bijective fun n : ℤ => n • 𝟙 S) (e : ⨁ T ⟶ ⨁ T) (he : e ≫ e = e) :
    ∃ (P : C) (i : P ⟶ ⨁ T) (r : ⨁ T ⟶ P), i ≫ r = 𝟙 P ∧ r ≫ i = e := by
  classical
  obtain rfl : T = fun _ => S := funext hT
  choose m hm using fun j k => hS.2 (biproduct.ι (fun _ : J => S) j ≫ e ≫ biproduct.π _ k)
  simp only at hm
  have hM : Matrix.of m * Matrix.of m = Matrix.of m := by
    ext j k
    apply hS.1
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul]
    rw [hm j k]
    have hins : biproduct.ι (fun _ : J => S) j ≫ e ≫ biproduct.π _ k =
        ∑ l, (biproduct.ι (fun _ : J => S) j ≫ e ≫ biproduct.π _ l) ≫
          biproduct.ι (fun _ : J => S) l ≫ e ≫ biproduct.π _ k := by
      conv_lhs => rw [← he, Category.assoc, ← Category.id_comp (e ≫ biproduct.π _ k),
        ← biproduct.total]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [hins]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hm j l, ← hm l k]
    simp [Preadditive.comp_zsmul, mul_smul, smul_comm (m j l) (m l k)]
  obtain ⟨r, A, B, hAB, hBA⟩ := exists_idempotent_factor _ hM
  refine ⟨⨁ fun _ : Fin r => S, biproduct.matrix fun a j => B a j • 𝟙 S,
    biproduct.matrix fun j a => A j a • 𝟙 S, ?_, ?_⟩
  · refine biproduct.hom_ext _ _ fun b => biproduct.hom_ext' _ _ fun a => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc, Category.id_comp, biproduct.ι_π]
    have h := congrFun (congrFun hBA a) b
    rw [Matrix.mul_apply] at h
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq] at h
      simp [Preadditive.comp_zsmul, smul_smul, ← Finset.sum_smul,
        mul_comm (A _ a), h]
    · rw [Matrix.one_apply_ne hab] at h
      simp [hab, Preadditive.comp_zsmul, smul_smul, ← Finset.sum_smul,
        mul_comm (A _ b), h]
  · refine biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc,
      biproduct.lift_desc]
    rw [← hm j k, ← show (A * B) j k = m j k from congrFun (congrFun hAB j) k, Matrix.mul_apply,
      Finset.sum_smul]
    simp [Preadditive.comp_zsmul, smul_smul, mul_comm]

/-- An idempotent of a finite direct sum of objects `S i` splits, when the endomorphisms of each
`S i` are the integers and a nonzero morphism to another one raises `rk`. -/
theorem exists_split_of_triangular {ι : Type*} (S : ι → C) (rk : ι → ℤ)
    (hend : ∀ i, Function.Bijective fun n : ℤ => n • 𝟙 (S i))
    (htri : ∀ i j, i ≠ j → rk j ≤ rk i → ∀ g : S i ⟶ S j, g = 0) :
    ∀ (n : ℕ) (J : Type) [Fintype J], Fintype.card J = n → ∀ (f : J → ι)
      (e : (⨁ fun j => S (f j)) ⟶ ⨁ fun j => S (f j)), e ≫ e = e →
        ∃ (P : C) (i : P ⟶ ⨁ fun j => S (f j)) (r : (⨁ fun j => S (f j)) ⟶ P),
          i ≫ r = 𝟙 P ∧ r ≫ i = e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J _ hJ f e he
    classical
    rcases isEmpty_or_nonempty J with hJ0 | hJ0
    · exact ⟨_, 𝟙 _, 𝟙 _, Category.comp_id _,
        biproduct.hom_ext _ _ fun j => isEmptyElim j⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => rk (f j)
    let T := fun j => S (f j)
    refine exists_split_of_upper
      (biproduct.fromSubtype T (fun j => f j ≠ f j₀)) (biproduct.toSubtype T (fun j => f j ≠ f j₀))
      (biproduct.fromSubtype T (fun j => f j = f j₀)) (biproduct.toSubtype T (fun j => f j = f j₀))
      (biproduct.fromSubtype_toSubtype _ _) (biproduct.fromSubtype_toSubtype _ _) ?_ ?_ e he
      ?_ ?_
    · refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
      rw [biproduct.toSubtype_fromSubtype, biproduct.toSubtype_fromSubtype]
      by_cases hj : f j = f j₀ <;> by_cases hjk : j = k <;> simp [T, hj, hjk]
      all_goals subst hjk; simp [hj]
    · intro g
      refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
      rw [Category.assoc, comp_zero, zero_comp]
      exact htri (f j.1) (f k.1) (fun h => k.2 (h.symm.trans j.2))
        ((hj₀ k.1).trans_eq (congrArg rk j.2).symm) _
    · intro a ha
      exact ih _ (hJ ▸ Fintype.card_subtype_lt (x := j₀) (by simp)) _ rfl
        (fun j : {j // f j ≠ f j₀} => f j.1) a ha
    · intro a ha
      exact exists_split_of_isotypic (S := S (f j₀)) _
        (fun j : {j // f j = f j₀} => congrArg S j.2) (hend _) a ha

/-- The sums of composites from an object to itself through objects `S i`. -/
def sumsThrough {D : Type*} [Category D] [Preadditive D] {ι : Type*} (S : ι → D) (X : D) :
    AddSubmonoid (X ⟶ X) :=
  AddSubmonoid.closure {g | ∃ (i : ι) (p : X ⟶ S i) (q : S i ⟶ X), p ≫ q = g}

/-- Sums through objects `S i` pass to what factors through. -/
theorem comp_mem_sumsThrough {D : Type*} [Category D] [Preadditive D] {ι : Type*} {S : ι → D}
    {X Y : D} {c : Y ⟶ Y} (hc : c ∈ sumsThrough S Y) (p : X ⟶ Y) (q : Y ⟶ X) :
    p ≫ c ≫ q ∈ sumsThrough S X := by
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨i, p', q', rfl⟩ := hc
    exact AddSubmonoid.subset_closure ⟨i, p ≫ p', q' ≫ q, by simp only [Category.assoc]⟩
  | zero => simp
  | add c c' _ _ ih ih' =>
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem ih ih'

/-- Additive functors keep sums through objects. -/
theorem map_mem_sumsThrough {D E : Type*} [Category D] [Preadditive D] [Category E] [Preadditive E]
    (F : D ⥤ E) [F.Additive] {ι : Type*} {S : ι → D} {X : D} {c : X ⟶ X}
    (hc : c ∈ sumsThrough S X) : F.map c ∈ sumsThrough (fun i => F.obj (S i)) (F.obj X) := by
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨i, p, q, rfl⟩ := hc
    exact AddSubmonoid.subset_closure ⟨i, F.map p, F.map q, (F.map_comp p q).symm⟩
  | zero => simp
  | add c c' _ _ ih ih' =>
    rw [Functor.map_add]
    exact add_mem ih ih'

/-- When every identity is a sum through objects `S i`, so is every identity of formal sums. -/
theorem one_mem_sumsThrough_mat {D : Type*} [Category D] [Preadditive D] {ι : Type*} {S : ι → D}
    (h : ∀ Y : D, 𝟙 Y ∈ sumsThrough S Y) (X : Mat_ D) :
    𝟙 X ∈ sumsThrough (fun i => (Mat_.embedding D).obj (S i)) X := by
  classical
  let φ := Mat_.isoBiproductEmbedding X
  have e : 𝟙 X = ∑ i, (φ.hom ≫ biproduct.π _ i) ≫ (Mat_.embedding D).map (𝟙 (X.X i)) ≫
      biproduct.ι (fun i => (Mat_.embedding D).obj (X.X i)) i ≫ φ.inv := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    simp only [← Category.assoc (biproduct.π _ _), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp, φ.hom_inv_id]
  rw [e]
  exact AddSubmonoid.sum_mem _ fun i _ =>
    comp_mem_sumsThrough (map_mem_sumsThrough (Mat_.embedding D) (h (X.X i))) _ _

/-- A sum of composites through objects `S i` is a composite through a direct sum of them. -/
theorem exists_factor_of_mem_closure {ι : Type*} (S : ι → C) {X : C} {g : X ⟶ X}
    (h : g ∈ sumsThrough S X) :
    ∃ (J : Type) (_ : Fintype J) (f : J → ι) (p : X ⟶ ⨁ fun j => S (f j))
      (q : (⨁ fun j => S (f j)) ⟶ X), p ≫ q = g := by
  induction h using AddSubmonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, p, q, rfl⟩ := hg
    exact ⟨Unit, inferInstance, fun _ => i, biproduct.lift fun _ => p, biproduct.desc fun _ => q,
      by simp [biproduct.lift_desc]⟩
  | zero => exact ⟨Empty, inferInstance, Empty.elim, 0, 0, zero_comp⟩
  | add g g' _ _ ih ih' =>
    obtain ⟨J, _, f, p, q, rfl⟩ := ih
    obtain ⟨J', _, f', p', q', rfl⟩ := ih'
    refine ⟨J ⊕ J', inferInstance, Sum.elim f f',
      biproduct.lift fun j => j.casesOn (fun j => p ≫ biproduct.π _ j)
        (fun j => p' ≫ biproduct.π _ j),
      biproduct.desc fun j => j.casesOn (fun j => biproduct.ι (fun j => S (f j)) j ≫ q)
        (fun j => biproduct.ι (fun j => S (f' j)) j ≫ q'), ?_⟩
    rw [biproduct.lift_desc, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Category.assoc]
    simp only [← Category.assoc (biproduct.π _ _), ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp]

/-- An additive category is idempotent complete if all its identities are sums of composites
through objects `S i` whose endomorphisms are the integers and between which a nonzero morphism,
unless from one to itself, raises `rk`. -/
theorem isIdempotentComplete_of_triangular {ι : Type*} (S : ι → C) (rk : ι → ℤ)
    (hend : ∀ i, Function.Bijective fun n : ℤ => n • 𝟙 (S i))
    (htri : ∀ i j, i ≠ j → rk j ≤ rk i → ∀ g : S i ⟶ S j, g = 0)
    (hgen : ∀ X : C, 𝟙 X ∈ sumsThrough S X) :
    IsIdempotentComplete C := by
  refine ⟨fun X e he => ?_⟩
  obtain ⟨J, _, f, p, q, hpq⟩ := exists_factor_of_mem_closure S (hgen X)
  obtain ⟨P, i, r, hir, hri⟩ := exists_split_of_triangular S rk hend htri _ J rfl f (q ≫ e ≫ p)
    (by simp [reassoc_of% hpq, reassoc_of% he])
  have hi : i ≫ q ≫ p = i := by
    have h : i = i ≫ q ≫ e ≫ p := by rw [← hri, reassoc_of% hir]
    rw [h]
    simp [reassoc_of% hpq]
  refine ⟨P, i ≫ q, p ≫ r, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% hi, hir]
  · rw [Category.assoc, reassoc_of% hri, hpq, reassoc_of% hpq, Category.comp_id]

end FoamCat
