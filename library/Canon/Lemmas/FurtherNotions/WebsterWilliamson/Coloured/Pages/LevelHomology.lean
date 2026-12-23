import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Convolution.Total
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelKoszul
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of the total complex of a coloured braid word

For all levels of the letters of a coloured braid word let objects be given, with maps that change
the level of one letter. An additive functor with values in modules takes their total complex to the
complex of the modules for all levels.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsLetterFamily.mapTotalComplexIso`: the values of two functors at
  total complexes.
* `FurtherNotions.WebsterWilliamson.letterSign w`: whether a letter raises or lowers its level.

## Main result

* `FurtherNotions.WebsterWilliamson.nonempty_homology_equiv_levelHomology`
-/

open CategoryTheory Limits WebsterWilliamson

universe u v w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Comparison

variable {C C' D : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] [Category* C']
  [Preadditive C'] [HasFiniteBiproducts C'] [Category* D] [Preadditive D] (T : C ⥤ D) [T.Additive]
  (T' : C' ⥤ D) [T'.Additive]

/-- Two additive functors have isomorphic values at finite sums, if they do at the terms. -/
def mapBiproductIso {ι : Type} [Fintype ι] {X : ι → C} {Y : ι → C'}
    (e : ∀ i, T.obj (X i) ≅ T'.obj (Y i)) : T.obj (⨁ X) ≅ T'.obj (⨁ Y) where
  hom := ∑ i, T.map (biproduct.π X i) ≫ (e i).hom ≫ T'.map (biproduct.ι Y i)
  inv := ∑ i, T'.map (biproduct.π Y i) ≫ (e i).inv ≫ T.map (biproduct.ι X i)
  hom_inv_id := by
    classical
    simp_rw [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ← T'.map_comp_assoc]
    rw [← T.map_id, ← biproduct.total, T.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [biproduct.ι_π_ne _ hj.symm]) (by simp)]
    simp
  inv_hom_id := by
    classical
    simp_rw [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ← T.map_comp_assoc]
    rw [← T'.map_id, ← biproduct.total, T'.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [biproduct.ι_π_ne _ hj.symm]) (by simp)]
    simp

variable {Λ : Type} [Fintype Λ] {X : Λ → C} {Y : Λ → C'} {deg : Λ → ℤ} {d : ∀ I J, X I ⟶ X J}
  {d' : ∀ I J, Y I ⟶ Y J}

/-- Two additive functors have isomorphic values at total complexes, if they do at the terms and at
the maps between them. -/
def mapTotalComplexIso (h : ∀ I J, deg I + 1 ≠ deg J → d I J = 0)
    (h' : ∀ I J, ∑ L, d I L ≫ d L J = 0) (g : ∀ I J, deg I + 1 ≠ deg J → d' I J = 0)
    (g' : ∀ I J, ∑ L, d' I L ≫ d' L J = 0) (e : ∀ I, T.obj (X I) ≅ T'.obj (Y I))
    (he : ∀ I J, T.map (d I J) ≫ (e J).hom = (e I).hom ≫ T'.map (d' I J)) :
    (T.mapHomologicalComplex _).obj (totalComplex h h') ≅
      (T'.mapHomologicalComplex (ComplexShape.up ℤ)).obj (totalComplex g g') :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ mapBiproductIso T T' fun I ↦ e I) fun p q _ ↦ by
    let Λ' (p : ℤ) := {I // deg I = p}
    change (mapBiproductIso T T' fun I : Λ' p ↦ e I).hom ≫
        T'.map (biproduct.matrix fun (I : Λ' p) (J : Λ' q) ↦ d' I J) =
      T.map (biproduct.matrix fun (I : Λ' p) (J : Λ' q) ↦ d I J) ≫
        (mapBiproductIso T T' fun I : Λ' q ↦ e I).hom
    simp only [mapBiproductIso, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      ← T.map_comp_assoc, ← T'.map_comp, biproduct.ι_matrix, biproduct.matrix_π, biproduct.desc_eq,
      biproduct.lift_eq, T.map_sum, T'.map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [T.map_comp, T'.map_comp, Category.assoc, reassoc_of% he]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ε : ι → ℤˣ} {l : Λ → ι → ℤ}
  {f : ι → ∀ I J, X I ⟶ X J} {g : ι → ∀ I J, Y I ⟶ Y J}

/-- Two additive functors have isomorphic values at the total complexes of several letters. -/
def IsLetterFamily.mapTotalComplexIso (hf : IsLetterFamily ε l f) (hg : IsLetterFamily ε l g)
    (e : ∀ I, T.obj (X I) ≅ T'.obj (Y I))
    (he : ∀ t I J, T.map (f t I J) ≫ (e J).hom = (e I).hom ≫ T'.map (g t I J)) :
    (T.mapHomologicalComplex _).obj (totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp) ≅
      (T'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (totalComplex hg.letterSum_eq_zero hg.sum_letterSum_comp) :=
  FurtherNotions.WebsterWilliamson.mapTotalComplexIso T T' _ _ _ _ e fun I J ↦ by
    simp only [letterSum, T.map_sum, T'.map_sum, Preadditive.sum_comp, Preadditive.comp_sum,
      Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul, he]

end Comparison

section Levels

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

variable (w) in
/-- A negative letter raises its level, and a positive one lowers it. -/
def letterSign (t : Fin w.length) : ℤˣ := if w[t].2 then -1 else 1

theorem sum_letterSign (I : Levels μ w) : ∑ t, letterSign w t * ((I t : ℕ) : ℤ) = I.degree := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [letterSign]
  split_ifs <;> simp

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {K : Type u} [CommRing K]
  (H : C ⥤ ModuleCat.{v} K) [H.Additive] {X : Levels μ w → C} {f : Fin w.length → ∀ I J, X I ⟶ X J}
  {Y : Levels μ w → Type w'} [∀ I, AddCommGroup (Y I)] [∀ I, Module K (Y I)]
  {g : Fin w.length → ∀ I J, Y I →ₗ[K] Y J} {P : ∀ I, ℤ → Submodule K (Y I)}

/-- **The homology of the total complex**: let an additive functor take the objects for all levels
to the parts of modules in an internal degree. Then it takes their total complex to the complex of
these modules in this degree. -/
theorem nonempty_homology_equiv_levelHomology
    (hf : IsLetterFamily (letterSign w) (fun (I : Levels μ w) t ↦ ((I t : ℕ) : ℤ)) f) {p : ℤ}
    (φ : ∀ I, H.obj (X I) →ₗ[K] Y I) (hφ : ∀ I, Function.Injective (φ I))
    (hP : ∀ I, LinearMap.range (φ I) = P I (p - I.shift))
    (hg : ∀ t I J x, φ J (H.map (f t I J) x) = g t I J (φ I x)) (b : ℤ) :
    Nonempty (((H.mapHomologicalComplex _).obj
      (totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp)).homology b ≃ₗ[K]
        levelHomology g P p b) := by
  classical
  let deg (I : Levels μ w) : ℤ := ∑ t, letterSign w t * ((I t : ℕ) : ℤ)
  let F (I J : Levels μ w) : X I ⟶ X J := letterSum (fun I t ↦ ((I t : ℕ) : ℤ)) f I J
  let Λ (b : ℤ) := {I // deg I = b}
  let A (b : ℤ) : C := ⨁ fun I : Λ b ↦ X I
  let π {b : ℤ} (I : Λ b) : A b ⟶ X I := biproduct.π (fun I : Λ b ↦ X I) I
  let σ {b : ℤ} (I : Λ b) : X I ⟶ A b := biproduct.ι (fun I : Λ b ↦ X I) I
  let D (b c : ℤ) : A b ⟶ A c := biproduct.matrix fun (I : Λ b) (J : Λ c) ↦ F I J
  let θ (b : ℤ) : H.obj (A b) →ₗ[K] ∀ I, Y I := LinearMap.pi fun I ↦
    if h : deg I = b then φ I ∘ₗ (H.map (π ⟨I, h⟩)).hom else 0
  have hθ (b : ℤ) (x : H.obj (A b)) (I : Λ b) : θ b x I = φ I (H.map (π I) x) := by
    simp only [θ, LinearMap.pi_apply, dif_pos I.2]
    rfl
  have hθ' (b : ℤ) (x : H.obj (A b)) (I : Levels μ w) (h : deg I ≠ b) : θ b x I = 0 := by
    simp [θ, dif_neg h]
  have hl {b : ℤ} {y : ∀ I, Y I} : y ∈ levelPiece P p b ↔
      ∀ I, (deg I = b → y I ∈ LinearMap.range (φ I)) ∧ (deg I ≠ b → y I = 0) := by
    refine Submodule.mem_pi.trans ⟨fun h I ↦ ?_, fun h I _ ↦ ?_⟩
    · have := h I trivial
      rw [← sum_letterSign] at this
      split_ifs at this with hI
      · exact ⟨fun _ ↦ hP I ▸ this, fun h ↦ (h hI).elim⟩
      · exact ⟨fun h ↦ (hI h).elim, fun _ ↦ this⟩
    · rw [← sum_letterSign]
      split_ifs with hI
      · exact hP I ▸ (h I).1 hI
      · exact (h I).2 hI
  have h₁ (b : ℤ) : Function.Injective (θ b) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have h₁ : x = ∑ I : Λ b, H.map (σ I) (H.map (π I) x) := by
      have := congr($(eq_sum_map_biproduct H (fun I : Λ b ↦ X I) (𝟙 (H.obj (A b)))) x)
      simpa [ModuleCat.hom_sum] using this
    rw [h₁]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [(injective_iff_map_eq_zero _).1 (hφ I.1) _ ((hθ b x I).symm.trans (congrFun hx I)),
      map_zero]
  have h₂ (b : ℤ) : LinearMap.range (θ b) = levelPiece P p b := by
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, rfl⟩
      exact hl.2 fun I ↦ ⟨fun h ↦ ⟨_, (hθ b x ⟨I, h⟩).symm⟩, hθ' b x I⟩
    · choose x hx using fun I : Λ b ↦ (hl.1 hy I.1).1 I.2
      refine ⟨∑ I : Λ b, H.map (σ I) (x I), funext fun I ↦ ?_⟩
      by_cases hI : deg I = b
      · rw [hθ b _ ⟨I, hI⟩, ← hx ⟨I, hI⟩, map_sum, Finset.sum_eq_single ⟨I, hI⟩]
        · have := congr(H.map $(biproduct.ι_π_self (fun I : Λ b ↦ X I) ⟨I, hI⟩) (x ⟨I, hI⟩))
          rw [H.map_comp, H.map_id] at this
          exact congrArg (φ I) this
        · intro J _ hJ
          have := congr(H.map $(biproduct.ι_π_ne (fun I : Λ b ↦ X I) hJ) (x J))
          rw [H.map_comp, H.map_zero] at this
          exact this
        · simp
      · rw [hθ' b _ I hI, (hl.1 hy I).2 hI]
  have h₃ (I J : Levels μ w) (z : H.obj (X I)) :
      ∑ t, (-1 : K) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ)) • g t I J (φ I z) =
        φ J (H.map (F I J) z) := by
    have h₃ : (H.map (F I J)).hom =
        ∑ t, (-1 : K) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ)) • (H.map (f t I J)).hom := by
      simp only [F, letterSum, H.map_sum, ModuleCat.hom_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h₄ : ∑ s with s < t, ((I s : ℕ) : ℤ) = (∑ s ∈ Finset.Iio t, (I s : ℕ) : ℕ) := by
        push_cast
        exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
      rw [Functor.map_units_smul, h₄]
      obtain h | h := Nat.even_or_odd (∑ s ∈ Finset.Iio t, (I s : ℕ))
      · rw [h.neg_one_pow, Int.negOnePow_even _ (by exact_mod_cast h), one_smul, one_smul]
      · rw [h.neg_one_pow, Int.negOnePow_odd _ (by exact_mod_cast h), neg_smul, one_smul,
          Units.neg_smul, one_smul, ModuleCat.hom_neg]
    refine .trans ?_ congr(φ J ($h₃ z)).symm
    rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (congrArg _ (hg t I J z).symm).trans (map_smul _ _ _).symm
  have h₄ (b : ℤ) (x : H.obj (A b)) : levelDiff g (θ b x) = θ (b + 1) (H.map (D b (b + 1)) x) := by
    refine funext fun J ↦ ?_
    have h₄ : levelDiff g (θ b x) J = ∑ I : Λ b, φ J (H.map (F I J) (H.map (π I) x)) := by
      simp only [levelDiff, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.proj_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun I ↦ deg I = b),
        Finset.sum_eq_zero (s := (Finset.univ : Finset {I // ¬ deg I = b})) fun I _ ↦ ?_, add_zero]
      · exact Finset.sum_congr rfl fun I _ ↦ by rw [hθ b x I, h₃]
      · simp [hθ' b x I.1 I.2]
    rw [h₄]
    by_cases hJ : deg J = b + 1
    · have h₅ : D b (b + 1) ≫ π ⟨J, hJ⟩ = ∑ I : Λ b, π I ≫ F I J := by
        rw [biproduct.matrix_π, biproduct.desc_eq]
      have h₆ := congr(φ J (H.map $h₅ x))
      rw [H.map_comp, H.map_sum] at h₆
      refine .trans ?_ (h₆.symm.trans (hθ (b + 1) _ ⟨J, hJ⟩).symm)
      change _ = φ J ((∑ I : Λ b, _ : H.obj (A b) ⟶ H.obj (X J)).hom x)
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun I _ ↦ by rw [H.map_comp]; rfl
    · rw [hθ' (b + 1) _ J hJ]
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have h₅ : F I J = 0 :=
        hf.letterSum_eq_zero I J fun h ↦ hJ (h.symm.trans (congrArg (· + 1) I.2))
      rw [h₅, H.map_zero]
      exact map_zero (φ J)
  have h₅ := h₄ (b - 1)
  rw [sub_add_cancel] at h₅
  obtain ⟨e⟩ := nonempty_ker_quotient_equiv (h₂ (b - 1)) (h₂ b) (h₁ b) (h₁ (b + 1)) h₅ (h₄ b)
  let M := (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp)
  let i := M.homologyIsoSc' (b - 1) b (b + 1) (by simp) (by simp) ≪≫
    ShortComplex.moduleCatHomologyIso _
  exact ⟨i.toLinearEquiv.trans ((Submodule.quotEquivOfEq _ _
    (LinearMap.range_codRestrict _ _ _)).trans e)⟩

end Levels

end FurtherNotions.WebsterWilliamson
