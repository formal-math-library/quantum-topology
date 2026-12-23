/-
A braided functor that sends a determinant object to the unit object.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Bijective
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Kernel
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Line

/-!
# A category over an orthogonal fusion category

Let the objects `V` and `X` have power towers with the same parameters, and let the tangles between
the powers of `V` be all morphisms. Let `D` be a simple object that is a line in a power of `V`,
with `D ⊗ D` the unit object, and let the powers of `X` have a line with the same values of tangles
whose source is the unit object. If the unit object is no more often in a power of `X` than the unit
object and `D` together in the power of `V`, there is a braided functor from the category of `V` to
that of `X` for which every morphism between images is the sum of an image and a twisted image.

* `TubaWenzl.Tower.IsPowerTower.exists_twisted_functor`: the functor.
* `TubaWenzl.Tower.IsPowerTower.exists_twisted_functor_of_halves`: the same when the line of `X` is
  given by two simple objects in a power half as large.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TubaWenzl.Tower.IsPowerTower

universe w v u v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  {X : C} {p : ExactPairing X X} {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] [IsTensor k O] [IsSemisimple O]
  {V : O} {p' : ExactPairing V V} {T' : Tower P fun n => End (lpow V n)} {D : O} [Simple D]

omit [IsAlgClosed k] [CharZero k] in
/-- In the reference category a line that tangles keep is all of the morphisms of its source, and
there are none to two strands fewer. -/
theorem finrank_le_of_isTangleLine (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) {l : ℕ} {c : k} {i : D ⟶ lpow V (l + 2)}
    (hi : T'.IsTangleLine p' i c) :
    finrank k (D ⟶ lpow V (l + 2)) ≤ 1 ∧ finrank k (D ⟶ lpow V l) = 0 := by
  have := IsLocallyFinite.hasKernels k O
  have h1 : ∀ h : D ⟶ lpow V (l + 2), ∃ t : k, t • i = h := fun h => by
    obtain ⟨x, rfl⟩ := T'.act_surjective hgen hi.ne_zero h
    obtain ⟨t, ht⟩ := hi.exists_smul x
    exact ⟨t, ht.symm⟩
  refine ⟨finrank_le_one i h1, ?_⟩
  have : Subsingleton (D ⟶ lpow V l) := subsingleton_of_forall_eq 0 fun h => by
    obtain ⟨t, ht⟩ := h1 (h ≫ lastCup p' l)
    have h2 := congrArg (· ≫ lastCap p' l) ht
    simp only [Linear.smul_comp, hi.comp_lastCap, smul_zero, Category.assoc, hT'.lastCup_lastCap,
      Linear.comp_smul, Category.comp_id] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left (div_ne_zero P.d_ne (pow_ne_zero 2 hγ))
  exact finrank_zero_of_subsingleton

/-- **The functor from the reference category**, with the twist by the determinant. -/
theorem exists_twisted_functor (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow V m ⟶ lpow V m', f = 0)
    (g : RetractPres.Generates (lpow V)) {l : ℕ} (hl : Even l) {c : k} {f : 𝟙_ C ⟶ lpow X (l + 2)}
    {i : D ⟶ lpow V (l + 2)} (hf : T.IsTangleLine p f c) (hfo : f ∈ orth T p (l + 2))
    (hi : T'.IsTangleLine p' i c)
    (hdim : ∀ m, finrank k (𝟙_ C ⟶ lpow X m) ≤
      finrank k (𝟙_ O ⟶ lpow V m) + finrank k (D ⟶ lpow V m))
    (hD : IsEmpty (D ≅ 𝟙_ O)) (e : D ⊗ D ≅ 𝟙_ O) :
    ∃ (F : O ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (u : 𝟙_ C ⟶ F.obj D),
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map e.inv ∧
      (∀ A B : O, Function.Bijective fun x : (A ⟶ B) × (D ⊗ A ⟶ B) =>
        F.map x.1 + twisted F u x.2) ∧ ∀ m, Nonempty (F.obj (lpow V m) ≅ lpow X m) := by
  have := TensorCat.simple_unit k (C := C)
  have := TensorCat.simple_unit k (C := O)
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k O
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C :=
    letI := IsLocallyFinite.toAbelian k C
    Idempotents.isIdempotentComplete_of_abelian C
  have : ∀ A B : C, Module.Finite k (A ⟶ B) := IsLocallyFinite.finite_hom
  have hk : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, t = s • 𝟙 _ := fun t => by
    obtain ⟨s, hs⟩ := (IsTensor.unit_end (k := k) (C := C)).2 t
    exact ⟨s, hs.symm.trans (Algebra.algebraMap_eq_smul_one s)⟩
  -- tangles that vanish in the reference category vanish
  have hχ := hf.exists_smul_smul hT hi hT'
  have hker : ∀ m x, T'.genHom m x = 0 → T.genHom m x = 0 := fun m x =>
    hT.genHom_eq_zero hT' hγ hgen hf.ne_zero hi.ne_zero hfo (hl.add even_two) hχ fun m _ => hdim m
  obtain ⟨F, hB, hA, h, hL, hF⟩ := hT'.exists_braided_functor hT hγ hgen hker hzero g
  -- the determinant becomes the unit object
  obtain ⟨r, hr⟩ := exists_retraction hi.ne_zero
  obtain ⟨x, hx⟩ := hgen (l + 2) (r ≫ i)
  obtain ⟨t, ht, ht'⟩ := hχ x
  have ht1 : t = 1 := by
    rw [hx, reassoc_of% hr] at ht'
    exact smul_left_injective k hi.ne_zero (ht'.symm.trans (one_smul k i).symm)
  have hu : f ≫ (h (l + 2)).inv ≫ F.map r ≠ 0 := fun h0 => hf.ne_zero <| by
    have h1 := congrArg (· ≫ F.map i ≫ (h (l + 2)).hom) h0
    simp only [Category.assoc, zero_comp] at h1
    rw [← F.map_comp_assoc, ← hx, hF, Iso.inv_hom_id_assoc, ht, ht1, one_smul] at h1
    exact h1
  obtain ⟨s, hs, hs'⟩ := exists_smul_tensorHom_eq F hk e hu
  refine ⟨F, hB, hA, hL, s • (f ≫ (h (l + 2)).inv ≫ F.map r), hs', fun A B => ?_,
    fun m => ⟨h m⟩⟩
  let := (IsMultitensor.rigid (k := k) (C := O)).some
  refine bijective_twistedSum (k := k) F _ hs' A Aᘁ B <| bijective_twistedSum_unit (k := k) F _ hD
    hs (id_nonzero _) g (fun m => ?_) _
  exact (Linear.homCongr k (Iso.refl _) (h m)).finrank_eq.trans_le (hdim m)

/-- The same, with the determinant given by two halves of the middle column. -/
theorem exists_twisted_functor_of_halves (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hγ : γ ≠ 0) (hgen : ∀ n, Function.Surjective (T'.genHom n))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow V m ⟶ lpow V m', f = 0)
    (g : RetractPres.Generates (lpow V)) {a : ℕ} {c : k} {S₁ S₂ : C} [Simple S₁] [Simple S₂]
    (hS : IsEmpty (S₁ ≅ S₂)) {f₁ : S₁ ⟶ lpow X (a + 2)} {f₂ : S₂ ⟶ lpow X (a + 2)}
    (h₁ : T.IsTangleLine p f₁ c) (h₂ : T.IsTangleLine p f₂ c) {i : D ⟶ lpow V (a + 2 + a + 2)}
    (hi : T'.IsTangleLine p' i c)
    (hdim : ∀ m, finrank k (𝟙_ C ⟶ lpow X m) ≤
      finrank k (𝟙_ O ⟶ lpow V m) + finrank k (D ⟶ lpow V m))
    (hD : IsEmpty (D ≅ 𝟙_ O)) (e : D ⊗ D ≅ 𝟙_ O) :
    ∃ (F : O ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (u : 𝟙_ C ⟶ F.obj D),
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map e.inv ∧
      (∀ A B : O, Function.Bijective fun x : (A ⟶ B) × (D ⊗ A ⟶ B) =>
        F.map x.1 + twisted F u x.2) ∧ ∀ m, Nonempty (F.obj (lpow V m) ≅ lpow X m) := by
  have := TensorCat.simple_unit k (C := C)
  have := TensorCat.simple_unit k (C := O)
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k O
  have : ∀ A B : C, Module.Finite k (A ⟶ B) := IsLocallyFinite.finite_hom
  obtain ⟨h3, h4⟩ := hT'.finrank_le_of_isTangleLine hγ hgen hi
  have hk : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, t = s • 𝟙 _ := fun t => by
    obtain ⟨s, hs⟩ := (IsTensor.unit_end (k := k) (C := C)).2 t
    exact ⟨s, hs.symm.trans (Algebra.algebraMap_eq_smul_one s)⟩
  obtain ⟨f, hf, hfo⟩ := hT.exists_isTangleLine hT' hγ hgen (id_nonzero (𝟙_ C)) hk hS h₁ h₂
    ((hdim _).trans (by omega)) ((hdim _).trans (by omega))
  exact hT.exists_twisted_functor hT' hγ hgen hzero g (Nat.even_iff.2 (by omega)) hf hfo hi hdim hD
    e

end TubaWenzl.Tower.IsPowerTower
