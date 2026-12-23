/-
Semisimple bimodule categories between a separable tensor category and vector spaces have both
adjoints in every reading.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingAdjunction
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitPureTensors
import Canon.Lemmas.FusionFieldTheory.Dualizable.ZigzagObjects
import Canon.Lemmas.FusionFieldTheory.Separable.Composite
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.Dual.SemisimpleVect
import Canon.Lemmas.TensorCat.TCSep.VectSeparable

/-!
# Both adjoints at level one

Let `E` be a separable tensor category over a perfect field whose simple objects have scalar
endomorphisms, let `R` read bimodule categories in a bicategory and let `M` be a semisimple
bimodule category between `E` and vector spaces with the same property.  By naturality the
associator of `R` moves fixed objects `sⱼ`, `tⱼ` of `E` into pure tensors, so the zigzags of an
adjunction of `M` act as `⨁ sⱼ ⊗ tⱼ`.  At the regular module category this object is central, hence
invertible, and so the zigzags are invertible at `M`.

## Main results

* `FusionFieldTheory.Dualizable.exists_adjunction_and_swap_of_adjunction`: with the counit.
* `FusionFieldTheory.Dualizable.exists_swap_adjunctions_toVect`,
  `FusionFieldTheory.Dualizable.exists_swap_adjunctions_fromVect`: both adjunctions.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w w₁ v₁ u₁

variable {k : Type w} [Field k]

section Split

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- If the simple objects of the first factor have scalar endomorphisms, every object of a
composite along vector spaces of semisimple bimodule categories is a finite sum of pure tensors. -/
theorem exists_iso_biproduct_pureTensor_of_scalar_endomorphisms_left [PerfectField k]
    {M : FinBimodCat k A (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) B}
    {P : FinBimodCat k A B} (c : Composite M N P) [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] [HasFiniteBiproducts P.carrier]
    (hM : ∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) (p : P.carrier) :
    ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (p ≅ ⨁ fun i => pureTensor c (m i) (n i)) := by
  have hT : IsDeligneTensorProduct k c.functor.functor := c.isDeligneTensorProduct_vect
  have : IsSemisimple P.carrier := hT.isSemisimple
  obtain ⟨t, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k p
  choose n m _ _ φ using fun i =>
    have := hS i
    exists_simple_iso_of_scalar_endomorphisms hT.flip hM (S i)
  exact ⟨Fin t, inferInstance, m, n, ⟨e ≪≫ biproduct.uniqueUpToIso S hb ≪≫
    biproduct.mapIso fun i => (φ i).some.symm⟩⟩

end Split

section Formula

variable {E : FinTensorCat.{w, w, w + 1} k} {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (R : TCReading k B)

/-- The associator of a reading on three composable bimodule categories from `E`, to `E` and from
`E` again moves fixed objects of `E` into pure tensors. -/
theorem exists_assoc_formula [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ (J : Type) (_ : Finite J) (s t : J → E.carrier),
      ∀ {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
        {P : FinBimodCat k E E} {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {X Y : FinBimodCat k E (FinTensorCat.vect k)} [HasFiniteBiproducts Y.carrier]
        {cP : Composite M N P} {cX : Composite P M X} {cQ : Composite N M Q}
        {cY : Composite M Q Y} {θ : X ⟶ Y} (_ : R.two θ = (R.assocIso cP cX cQ cY).hom)
        (m : M.carrier) (n : N.carrier) (x : M.carrier),
        Nonempty (θ.toFunctor.obj (pureTensor cX (pureTensor cP m n) x) ≅
          ⨁ fun j => pureTensor cY (s j ⊙ₗ m) (pureTensor cQ (n ⊙ᵣ t j) x)) := by
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (regularVect E).carrier := hEs
  have : IsSemisimple (vectRegular E).carrier := hEs
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite P₀ (regularVect E)
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite (regularVect E) Q₀
  obtain ⟨θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor cP₀ cX₀ cQ₀ cY₀
  have : IsSemisimple Q₀.carrier := Separable.isSemisimple_composite hE cQ₀
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  let u : E.carrier := 𝟙_ E.carrier
  obtain ⟨J, _, s, q, ⟨e⟩⟩ := exists_iso_biproduct_pureTensor_of_scalar_endomorphisms_left cY₀
    hs (θ₀.toFunctor.obj (pureTensor cX₀ (pureTensor cP₀ u u) u))
  choose t et using fun j => exists_iso_pureTensor_unit_right cQ₀ (q j)
  refine ⟨J, inferInstance, s, t, fun {M N P Q X Y} _ {cP cX cQ cY θ} hθ m n x => ?_⟩
  obtain ⟨f, hf⟩ := exists_regularVect_hom m
  obtain ⟨g, hg⟩ := exists_vectRegular_hom n
  obtain ⟨h, hh⟩ := exists_regularVect_hom x
  obtain ⟨ψ⟩ := TCReading.nonempty_assoc_pure_iso R f g h hθ₀ hθ
    (e ≪≫ biproduct.mapIso fun j => pureTensorIso cY₀ (Iso.refl _) (et j).some)
  exact ⟨θ.toFunctor.mapIso (pureTensorIso cX
      (pureTensorIso cP ((hf u).some ≪≫ λₗ m) ((hg u).some ≪≫ ρᵣ n))
      ((hh u).some ≪≫ λₗ x)).symm ≪≫ ψ ≪≫
    biproduct.mapIso fun j => pureTensorIso cY (hf (s j)).some
      (pureTensorIso cQ (hg (t j)).some ((hh u).some ≪≫ λₗ x))⟩

/-- The inverse of the associator of a reading on three composable bimodule categories from `E`,
to `E` and from `E` again moves fixed objects of `E` into pure tensors. -/
theorem exists_assocInv_formula [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ (L : Type) (_ : Finite L) (a b : L → E.carrier),
      ∀ {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
        {P : FinBimodCat k E E} {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {X Y : FinBimodCat k E (FinTensorCat.vect k)} [HasFiniteBiproducts X.carrier]
        {cP : Composite M N P} {cX : Composite P M X} {cQ : Composite N M Q}
        {cY : Composite M Q Y} {θi : Y ⟶ X} (_ : R.two θi = (R.assocIso cP cX cQ cY).inv)
        (m : M.carrier) (n : N.carrier) (x : M.carrier),
        Nonempty (θi.toFunctor.obj (pureTensor cY m (pureTensor cQ n x)) ≅
          ⨁ fun i => pureTensor cX (pureTensor cP (a i ⊙ₗ m) (n ⊙ᵣ b i)) x) := by
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (regularVect E).carrier := hEs
  have : IsSemisimple (vectRegular E).carrier := hEs
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite P₀ (regularVect E)
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite (regularVect E) Q₀
  obtain ⟨-, θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor cP₀ cX₀ cQ₀ cY₀
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := X₀.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := P₀.carrier)
  let u : E.carrier := 𝟙_ E.carrier
  obtain ⟨r, ⟨er⟩⟩ := exists_iso_pureTensor_unit_right cX₀
    (θ₀.toFunctor.obj (pureTensor cY₀ u (pureTensor cQ₀ u u)))
  obtain ⟨L, _, a, b, ⟨e⟩⟩ :=
    exists_iso_biproduct_pureTensor_of_scalar_endomorphisms cP₀ hs r
  have := (cX₀.functor.isRightExactBilinear.2 u).1
  refine ⟨L, inferInstance, a, b, fun {M N P Q X Y} _ {cP cX cQ cY θi} hθ m n x => ?_⟩
  obtain ⟨f, hf⟩ := exists_regularVect_hom m
  obtain ⟨g, hg⟩ := exists_vectRegular_hom n
  obtain ⟨h, hh⟩ := exists_regularVect_hom x
  obtain ⟨ψ⟩ := TCReading.nonempty_assocInv_pure_iso R f g h hθ₀ hθ
    (er ≪≫ (cX₀.functor.functor.flip.obj u).mapIso e ≪≫
      (cX₀.functor.functor.flip.obj u).mapBiproduct _)
  exact ⟨θi.toFunctor.mapIso (pureTensorIso cY ((hf u).some ≪≫ λₗ m)
      (pureTensorIso cQ ((hg u).some ≪≫ ρᵣ n) ((hh u).some ≪≫ λₗ x))).symm ≪≫ ψ ≪≫
    biproduct.mapIso fun i => pureTensorIso cX
      (pureTensorIso cP (hf (a i)).some (hg (b i)).some) ((hh u).some ≪≫ λₗ x)⟩

/-- The inverse of the associator of a reading on three composable bimodule categories to `E`,
from `E` and to `E` again moves fixed objects of `E` into pure tensors. -/
theorem exists_assocInv_formula_mirror [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ (J : Type) (_ : Finite J) (s t : J → E.carrier),
      ∀ {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
        {P : FinBimodCat k E E} {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {X Y : FinBimodCat k (FinTensorCat.vect k) E} [HasFiniteBiproducts Y.carrier]
        {cP : Composite M N P} {cX : Composite N P X} {cQ : Composite N M Q}
        {cY : Composite Q N Y} {θ : X ⟶ Y} (_ : R.two θ = (R.assocIso cQ cY cP cX).inv)
        (n : N.carrier) (m : M.carrier) (n' : N.carrier),
        Nonempty (θ.toFunctor.obj (pureTensor cX n (pureTensor cP m n')) ≅
          ⨁ fun j => pureTensor cY (pureTensor cQ n (s j ⊙ₗ m)) (n' ⊙ᵣ t j)) := by
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (regularVect E).carrier := hEs
  have : IsSemisimple (vectRegular E).carrier := hEs
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite (vectRegular E) P₀
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite Q₀ (vectRegular E)
  obtain ⟨-, θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor cQ₀ cY₀ cP₀ cX₀
  have : IsSemisimple Q₀.carrier := Separable.isSemisimple_composite hE cQ₀
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  let u : E.carrier := 𝟙_ E.carrier
  obtain ⟨J, _, q, t, ⟨e⟩⟩ := exists_iso_biproduct_pureTensor_of_scalar_endomorphisms cY₀
    hs (θ₀.toFunctor.obj (pureTensor cX₀ u (pureTensor cP₀ u u)))
  choose s es using fun j => exists_iso_pureTensor_unit_left cQ₀ (q j)
  refine ⟨J, inferInstance, s, t, fun {M N P Q X Y} _ {cP cX cQ cY θ} hθ n m n' => ?_⟩
  obtain ⟨f, hf⟩ := exists_vectRegular_hom n
  obtain ⟨g, hg⟩ := exists_regularVect_hom m
  obtain ⟨h, hh⟩ := exists_vectRegular_hom n'
  obtain ⟨ψ⟩ := TCReading.nonempty_assocInv_pure_iso R f g h hθ₀ hθ
    (e ≪≫ biproduct.mapIso fun j => pureTensorIso cY₀ (es j).some (Iso.refl _))
  exact ⟨θ.toFunctor.mapIso (pureTensorIso cX ((hf u).some ≪≫ ρᵣ n)
      (pureTensorIso cP ((hg u).some ≪≫ λₗ m) ((hh u).some ≪≫ ρᵣ n'))).symm ≪≫ ψ ≪≫
    biproduct.mapIso fun j => pureTensorIso cY
      (pureTensorIso cQ ((hf u).some ≪≫ ρᵣ n) (hg (s j)).some) (hh (t j)).some⟩

/-- The associator of a reading on three composable bimodule categories to `E`, from `E` and to
`E` again moves fixed objects of `E` into pure tensors. -/
theorem exists_assoc_formula_mirror [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ (L : Type) (_ : Finite L) (a b : L → E.carrier),
      ∀ {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
        {P : FinBimodCat k E E} {Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
        {X Y : FinBimodCat k (FinTensorCat.vect k) E} [HasFiniteBiproducts X.carrier]
        {cP : Composite M N P} {cX : Composite N P X} {cQ : Composite N M Q}
        {cY : Composite Q N Y} {θi : Y ⟶ X} (_ : R.two θi = (R.assocIso cQ cY cP cX).hom)
        (n : N.carrier) (m : M.carrier) (n' : N.carrier),
        Nonempty (θi.toFunctor.obj (pureTensor cY (pureTensor cQ n m) n') ≅
          ⨁ fun i => pureTensor cX n (pureTensor cP (a i ⊙ₗ m) (n' ⊙ᵣ b i))) := by
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (regularVect E).carrier := hEs
  have : IsSemisimple (vectRegular E).carrier := hEs
  obtain ⟨P₀, ⟨cP₀⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₀, ⟨cX₀⟩⟩ := exists_composite (vectRegular E) P₀
  obtain ⟨Q₀, ⟨cQ₀⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₀, ⟨cY₀⟩⟩ := exists_composite Q₀ (vectRegular E)
  obtain ⟨θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor cQ₀ cY₀ cP₀ cX₀
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := X₀.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := P₀.carrier)
  let u : E.carrier := 𝟙_ E.carrier
  obtain ⟨r, ⟨er⟩⟩ := exists_iso_pureTensor_unit_left cX₀
    (θ₀.toFunctor.obj (pureTensor cY₀ (pureTensor cQ₀ u u) u))
  obtain ⟨L, _, a, b, ⟨e⟩⟩ :=
    exists_iso_biproduct_pureTensor_of_scalar_endomorphisms cP₀ hs r
  have := (cX₀.functor.isRightExactBilinear.1 u).1
  refine ⟨L, inferInstance, a, b, fun {M N P Q X Y} _ {cP cX cQ cY θi} hθ n m n' => ?_⟩
  obtain ⟨f, hf⟩ := exists_vectRegular_hom n
  obtain ⟨g, hg⟩ := exists_regularVect_hom m
  obtain ⟨h, hh⟩ := exists_vectRegular_hom n'
  obtain ⟨ψ⟩ := TCReading.nonempty_assoc_pure_iso R f g h hθ₀ hθ
    (er ≪≫ (cX₀.functor.functor.obj u).mapIso e ≪≫
      (cX₀.functor.functor.obj u).mapBiproduct _)
  exact ⟨θi.toFunctor.mapIso (pureTensorIso cY
      (pureTensorIso cQ ((hf u).some ≪≫ ρᵣ n) ((hg u).some ≪≫ λₗ m))
      ((hh u).some ≪≫ ρᵣ n')).symm ≪≫ ψ ≪≫
    biproduct.mapIso fun i => pureTensorIso cX ((hf u).some ≪≫ ρᵣ n)
      (pureTensorIso cP (hg (a i)).some (hh (b i)).some)⟩

/-- The zigzag on the left factor formed with the associator of a reading is invertible. -/
theorem isIso_leftZigzag_of_adjunction [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] [HasFiniteBiproducts E.carrier]
    (adj : Adjunction M N) [HasFiniteBiproducts adj.GF.carrier]
    (hW : ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (adj.unit.toFunctor.obj (𝟙_ E.carrier) ≅
        ⨁ fun i => pureTensor adj.compGF (m i) (n i)))
    {X Y : FinBimodCat k E (FinTensorCat.vect k)} {cX : Composite adj.GF M X}
    {cY : Composite M adj.FG Y} {h₁ : M ⟶ X} {a : X ⟶ Y} {h₂ : Y ⟶ M}
    (e₁ : (Composite.leftUnit M).IsInduced cX adj.unit (𝟙 M) h₁)
    (ea : Composite.IsAssociator adj.compGF cX adj.compFG cY a)
    (hz : Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 M)) :
    IsIso (R.two h₁ ≫ (R.assocIso adj.compGF cX adj.compFG cY).hom ≫ R.two h₂) := by
  obtain ⟨J, _, s, t, hst⟩ := exists_assoc_formula R hE hs
  obtain ⟨L, _, s', t', hst'⟩ := exists_assocInv_formula R hE hs
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y.carrier)
  obtain ⟨θ, -, hθ, -⟩ := R.exists_assocFunctor adj.compGF cX adj.compFG cY
  have hobj := nonempty_leftZigzag_obj_iso e₁ ea hz hW (hst hθ)
  -- the regular module category shows that the sum is central
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (regularVect E).carrier := hEs
  obtain ⟨N₀, adj₀, _⟩ :=
    (Separable.exists_adjunction hE FinTensorCat.isSeparable_vect (regularVect E)).1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := adj₀.GF.carrier)
  obtain ⟨X₀, Y₀, cX₀, cY₀, g₁, a₀, g₂, e₁', ea', -, hz'⟩ := adj₀.left_zigzag
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  obtain ⟨θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor adj₀.compGF cX₀ adj₀.compFG cY₀
  have hc : ∀ c, Nonempty (c ⊗ (⨁ fun j => s j ⊗ t j) ≅ (⨁ fun j => s j ⊗ t j) ⊗ c) :=
    fun c => nonempty_tensor_comm_regularVect (g₁ ≫ θ₀ ≫ g₂)
      (nonempty_leftZigzag_obj_iso e₁' ea' hz'
        (exists_iso_biproduct_pureTensor_of_scalar_endomorphisms_left adj₀.compGF hs _)
        (hst hθ₀)) c
  -- the regular triple shows that it is invertible
  obtain ⟨P₁, ⟨cP₁⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₁, ⟨cX₁⟩⟩ := exists_composite P₁ (regularVect E)
  obtain ⟨Q₁, ⟨cQ₁⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₁, ⟨cY₁⟩⟩ := exists_composite (regularVect E) Q₁
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := X₁.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₁.carrier)
  obtain ⟨θ₁, θi₁, hθ₁, hθi₁, hi₁, -⟩ := R.exists_assocFunctor cP₁ cX₁ cQ₁ cY₁
  obtain ⟨hP, hP'⟩ := nonempty_inverse_regularVect hi₁ (hst hθ₁) (hst' hθi₁) hc
  rw [← hθ, ← R.two_comp, ← R.two_comp]
  exact (R.isIso_two_iff _).2 (exists_inverse_of_obj_iso_actionLeft _ hP hP' hobj)

/-- The zigzag on the right factor formed with the associator of a reading is invertible. -/
theorem isIso_rightZigzag_of_adjunction [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] [HasFiniteBiproducts E.carrier]
    (adj : Adjunction M N) [HasFiniteBiproducts adj.GF.carrier]
    (hW : ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (adj.unit.toFunctor.obj (𝟙_ E.carrier) ≅
        ⨁ fun i => pureTensor adj.compGF (m i) (n i)))
    {X Y : FinBimodCat k (FinTensorCat.vect k) E} {cX : Composite N adj.GF X}
    {cY : Composite adj.FG N Y} {h₁ : N ⟶ X} {a : Y ⟶ X} {a' : X ⟶ Y} {h₂ : Y ⟶ N}
    (e₁ : (Composite.rightUnit N).IsInduced cX (𝟙 N) adj.unit h₁)
    (ea : Composite.IsAssociator adj.compFG cY adj.compGF cX a)
    (hi : Nonempty (a ≫ a' ≅ 𝟙 Y)) (hz : Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 N)) :
    IsIso (R.two h₁ ≫ (R.assocIso adj.compFG cY adj.compGF cX).inv ≫ R.two h₂) := by
  obtain ⟨J, _, s, t, hst⟩ := exists_assocInv_formula_mirror R hE hs
  obtain ⟨L, _, s', t', hst'⟩ := exists_assoc_formula_mirror R hE hs
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y.carrier)
  obtain ⟨-, θ, -, hθ, -⟩ := R.exists_assocFunctor adj.compFG cY adj.compGF cX
  have hobj := nonempty_rightZigzag_obj_iso e₁ ea hi hz hW (hst hθ)
  -- the regular module category shows that the sum is central
  have hEs : IsSemisimple E.carrier := hE.2.1.toIsSemisimple
  have : IsSemisimple (vectRegular E).carrier := hEs
  obtain ⟨M₀, adj₀, _⟩ :=
    (Separable.exists_adjunction FinTensorCat.isSeparable_vect hE (vectRegular E)).2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := adj₀.GF.carrier)
  obtain ⟨X₀, Y₀, cX₀, cY₀, g₁, a₀, a₀', g₂, e₁', ea', -, hi', -, hz'⟩ := adj₀.right_zigzag
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₀.carrier)
  obtain ⟨-, θ₀, -, hθ₀, -⟩ := R.exists_assocFunctor adj₀.compFG cY₀ adj₀.compGF cX₀
  have hc : ∀ c, Nonempty (c ⊗ (⨁ fun j => s j ⊗ t j) ≅ (⨁ fun j => s j ⊗ t j) ⊗ c) :=
    fun c => nonempty_tensor_comm_vectRegular (g₁ ≫ θ₀ ≫ g₂)
      (nonempty_rightZigzag_obj_iso e₁' ea' hi' hz'
        (exists_iso_biproduct_pureTensor_of_scalar_endomorphisms adj₀.compGF hs _)
        (hst hθ₀)) c
  -- the regular triple shows that it is invertible
  obtain ⟨P₁, ⟨cP₁⟩⟩ := exists_composite (regularVect E) (vectRegular E)
  obtain ⟨X₁, ⟨cX₁⟩⟩ := exists_composite (vectRegular E) P₁
  obtain ⟨Q₁, ⟨cQ₁⟩⟩ := exists_composite (vectRegular E) (regularVect E)
  obtain ⟨Y₁, ⟨cY₁⟩⟩ := exists_composite Q₁ (vectRegular E)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := X₁.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := Y₁.carrier)
  obtain ⟨θi₁, θ₁, hθi₁, hθ₁, -, hi₁⟩ := R.exists_assocFunctor cQ₁ cY₁ cP₁ cX₁
  obtain ⟨hP, hP'⟩ := nonempty_inverse_vectRegular hi₁ (hst hθ₁) (hst' hθi₁) hc
  rw [← hθ, ← R.two_comp, ← R.two_comp]
  exact (R.isIso_two_iff _).2 (exists_inverse_of_obj_iso_actionRight _ hP hP' hobj)

/-- The readings of two adjoint semisimple bimodule categories between a separable tensor category
and vector spaces, one of them with simples of scalar endomorphisms, are adjoint in both orders,
the counit of one read from the counit `ε` and the unit of the other from a right adjoint of
`ε`. -/
theorem exists_adjunction_and_swap_of_adjunction [PerfectField k]
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] (adj : Adjunction M N)
    (hMN : (∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) ∨
      ∀ S : N.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ (adj₁ : Bicategory.Adjunction (R.one M) (R.one N))
      (adj₂ : Bicategory.Adjunction (R.one N) (R.one M)) (φ : R.one M ⟶ R.one M)
      (ε' : FinBimodCat.regular (FinTensorCat.vect k) ⟶ adj.FG),
      IsIso φ ∧ Nonempty (Bicategory.Adjunction adj.counit ε') ∧
        adj₁.counit = Bicategory.whiskerLeft (R.one N) φ ≫ R.counitCell adj.compFG adj.counit ∧
          adj₂.unit = R.unitCell adj.compFG ε' := by
  have hV := FinTensorCat.isSeparable_vect (k := k)
  have : IsSemisimple (FinTensorCat.vect k).carrier := hV.2.1.toIsSemisimple
  have : IsSemisimple adj.GF.carrier := adj.compGF.isSemisimple_of_vect
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := E.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := adj.GF.carrier)
  have hW : ∃ (I : Type) (_ : Finite I) (m : I → M.carrier) (n : I → N.carrier),
      Nonempty (adj.unit.toFunctor.obj (𝟙_ E.carrier) ≅
        ⨁ fun i => pureTensor adj.compGF (m i) (n i)) :=
    hMN.elim
      (fun h => exists_iso_biproduct_pureTensor_of_scalar_endomorphisms_left adj.compGF h _)
      (fun h => exists_iso_biproduct_pureTensor_of_scalar_endomorphisms adj.compGF h _)
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, e₁, ea, e₂, hz⟩ := adj.left_zigzag
  obtain ⟨X', Y', cX', cY', k₁, b, b', k₂, f₁, fb, -, hi, f₂, hz'⟩ := adj.right_zigzag
  have : IsSemisimple X.carrier := Separable.isSemisimple_composite hE cX
  have : IsSemisimple X'.carrier := Separable.isSemisimple_composite hE cX'
  exact R.exists_adjunction_and_swap e₁ e₂
    (isIso_leftZigzag_of_adjunction R hE hs adj hW e₁ ea hz) f₁ f₂
    (isIso_rightZigzag_of_adjunction R hE hs adj hW f₁ fb hi hz')

/-- The readings of two adjoint semisimple bimodule categories between a separable tensor category
and vector spaces, one of them with simples of scalar endomorphisms, are adjoint in both orders. -/
theorem nonempty_adjunction_and_swap_of_adjunction [PerfectField k]
    (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    {M : FinBimodCat k E (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) E}
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] (adj : Adjunction M N)
    (hMN : (∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) ∨
      ∀ S : N.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    Nonempty (Bicategory.Adjunction (R.one M) (R.one N)) ∧
      Nonempty (Bicategory.Adjunction (R.one N) (R.one M)) :=
  let ⟨adj₁, adj₂, _⟩ := exists_adjunction_and_swap_of_adjunction R hE hs adj hMN
  ⟨⟨adj₁⟩, ⟨adj₂⟩⟩

/-- A semisimple bimodule category with scalar simples from a separable tensor category to vector
spaces has a semisimple partner that is its left and right adjoint in every reading. -/
theorem exists_swap_adjunctions_toVect [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (M : FinBimodCat k E (FinTensorCat.vect k)) [IsSemisimple M.carrier]
    (hM : ∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ N : FinBimodCat k (FinTensorCat.vect k) E, IsSemisimple N.carrier ∧
      Nonempty (Bicategory.Adjunction (R.one M) (R.one N)) ∧
      Nonempty (Bicategory.Adjunction (R.one N) (R.one M)) := by
  obtain ⟨N, adj, hN⟩ := (Separable.exists_adjunction hE FinTensorCat.isSeparable_vect M).1
  exact ⟨N, hN, nonempty_adjunction_and_swap_of_adjunction R hE hs adj (Or.inl hM)⟩

/-- A semisimple bimodule category with scalar simples from vector spaces to a separable tensor
category has a semisimple partner that is its left and right adjoint in every reading. -/
theorem exists_swap_adjunctions_fromVect [PerfectField k] (hE : IsSeparable k E.carrier)
    (hs : ∀ S : E.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S)
    (M : FinBimodCat k (FinTensorCat.vect k) E) [IsSemisimple M.carrier]
    (hM : ∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    ∃ N : FinBimodCat k E (FinTensorCat.vect k), IsSemisimple N.carrier ∧
      Nonempty (Bicategory.Adjunction (R.one M) (R.one N)) ∧
      Nonempty (Bicategory.Adjunction (R.one N) (R.one M)) := by
  obtain ⟨N, adj, hN⟩ := (Separable.exists_adjunction FinTensorCat.isSeparable_vect hE M).2
  obtain ⟨h, h'⟩ := nonempty_adjunction_and_swap_of_adjunction R hE hs adj (Or.inr hM)
  exact ⟨N, hN, h', h⟩

end Formula

end

end FusionFieldTheory.Dualizable
