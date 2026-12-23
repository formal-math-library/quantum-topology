import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.LanglandsSatake.Fibre.RenameSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# The retraction near one lattice ambient inside the next

Near the ambient of level `N` in that of level `N + 1` a subspace projects onto the new top slots
and meets the new bottom ones in zero.  On the affine charts of this kind forgetting the entries
outside the old block glues to a retraction onto the ambient of level `N`, smooth of relative
dimension the codimension.

## Main definitions

* `MatrixRealisation.retractionOpen`: the neighbourhood.
* `MatrixRealisation.retraction`: the retraction.

## Main results

* `MatrixRealisation.smoothOfRelativeDimension_retraction`
* `MatrixRealisation.exists_section_retraction`: the inclusion factors through the neighbourhood
  as a section.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι ι' : Type u} [Fintype ι] [Fintype ι'] {d b : ℕ}
  (s : ι ⊕ Fin b → ι') {R : Type u} [CommRing R] [Algebra k R]

/-- The columns `J` and the new ones. -/
abbrev extendedColumns (J : Fin d → ι) : Fin (d + b) → ι' :=
  s ∘ Sum.map J id ∘ finSumFinEquiv.symm

/-- The entries of the first rows in the old columns. -/
abbrev upperBlock (M : Matrix (Fin (d + b)) ι' R) : Matrix (Fin d) ι R :=
  M.submatrix (Fin.castAdd b) (s ∘ Sum.inl)

omit [Fintype ι] [Fintype ι'] in
theorem upperBlock_submatrix {M : Matrix (Fin (d + b)) ι' R} {J : Fin d → ι}
    (hM : M.submatrix id (extendedColumns s J) = 1) : (upperBlock s M).submatrix id J = 1 := by
  ext a c
  have h := congrFun (congrFun hM (Fin.castAdd b a)) (Fin.castAdd b c)
  simpa [Matrix.one_apply, Fin.castAdd_inj] using h

omit [Fintype ι] [Fintype ι'] in
/-- A change of basis between matrices normalised on extended columns changes the old blocks by its
first block, which has the same determinant. -/
theorem upperBlock_eq_mul {M₁ M₂ : Matrix (Fin (d + b)) ι' R} {J₁ J₂ : Fin d → ι}
    (h₁ : M₁.submatrix id (extendedColumns s J₁) = 1)
    (h₂ : M₂.submatrix id (extendedColumns s J₂) = 1) {g : Matrix (Fin (d + b)) (Fin (d + b)) R}
    (hM : M₁ = g * M₂) :
    g.det = (g.submatrix (Fin.castAdd b) (Fin.castAdd b)).det ∧
      upperBlock s M₁ = g.submatrix (Fin.castAdd b) (Fin.castAdd b) * upperBlock s M₂ := by
  have hg : g = M₁.submatrix id (extendedColumns s J₂) := by
    rw [hM, Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id, h₂,
      Matrix.mul_one]
  have hnew : ∀ i y, g i (Fin.natAdd d y) = (1 : Matrix _ _ R) i (Fin.natAdd d y) := fun i y => by
    rw [← congrFun (congrFun h₁ i) (Fin.natAdd d y), hg]
    simp
  have hblock : g.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (g.submatrix (Fin.castAdd b) (Fin.castAdd b)) 0
        (g.submatrix (Fin.natAdd d) (Fin.castAdd b)) 1 := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · simpa [Matrix.one_apply, Fin.ext_iff, (Nat.lt_of_lt_of_le x.2 (Nat.le_add_right d y.1)).ne]
        using hnew (Fin.castAdd b x) y
    · rfl
    · simpa [Matrix.one_apply, Fin.ext_iff] using hnew (Fin.natAdd d x) y
  refine ⟨?_, Matrix.ext fun a x => ?_⟩
  · rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]
  show M₁ (Fin.castAdd b a) (s (Sum.inl x)) = _
  rw [hM, Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
  refine add_eq_left.2 (Finset.sum_eq_zero fun y _ => ?_)
  rw [hnew, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega), zero_mul]

omit [Fintype ι] in
/-- Matrices normalised on extended columns that give the same point have old blocks that give
the same point. -/
theorem chartPoint_upperBlock_eq {M₁ M₂ : Matrix (Fin (d + b)) ι' R} {J₁ J₂ : Fin d → ι}
    (h₁ : M₁.submatrix id (extendedColumns s J₁) = 1)
    (h₂ : M₂.submatrix id (extendedColumns s J₂) = 1)
    (u₁ : IsUnit (M₁.submatrix id (extendedColumns s J₁)).det)
    (u₂ : IsUnit (M₂.submatrix id (extendedColumns s J₂)).det)
    (he : chartPoint (k := k) M₁ _ u₁ = chartPoint M₂ _ u₂)
    (v₁ : IsUnit ((upperBlock s M₁).submatrix id J₁).det)
    (v₂ : IsUnit ((upperBlock s M₂).submatrix id J₂).det) :
    chartPoint (k := k) (upperBlock s M₁) J₁ v₁ = chartPoint (upperBlock s M₂) J₂ v₂ := by
  have hu := isUnit_minor_of_chartPoint_eq he
  have key := normalize_eq_of_chartPoint_eq (k := k) (M := M₁) (M' := M₂)
    (J := extendedColumns s J₂) (h := hu) (h' := u₂) ((point_eq_point M₁ _ _ _ _ _ _).trans he)
  rw [h₂, inv_one, Matrix.one_mul] at key
  set g := M₁.submatrix id (extendedColumns s J₂)
  have hM : M₁ = g * M₂ := by rw [← key, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mul]
  obtain ⟨hdet, hA⟩ := upperBlock_eq_mul s h₁ h₂ hM
  set g₀ := g.submatrix (Fin.castAdd b) (Fin.castAdd b)
  have hg₀ : IsUnit g₀.det := hdet ▸ hu
  have hA' : IsUnit ((g₀ * upperBlock s M₂).submatrix id J₂).det := by
    rw [Matrix.submatrix_mul _ _ id id J₂ Function.bijective_id, Matrix.submatrix_id_id,
      upperBlock_submatrix s h₂, Matrix.mul_one]
    exact hg₀
  rw [← chartPoint_mul (k := k) (upperBlock s M₂) hg₀ J₂ v₂ hA']
  simp only [← hA]
  exact point_eq_point _ _ _ _ _ _ _

end Grassmannian

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The dimensions with the new top slots added. -/
def extendDim (d : ρ.AmbientDim N) : ρ.AmbientDim (N + 1) :=
  fun j => ⟨d j + ρ.size j, ρ.add_size_lt N j (d j)⟩

/-- The columns of a chart of level `N` and the new top slots. -/
def extendColumns {d : ρ.AmbientDim N} (J : ∀ j, Fin (d j) → ρ.Slots j N) :
    ∀ j, Fin (ρ.extendDim N d j) → ρ.Slots j (N + 1) :=
  fun j => Grassmannian.extendedColumns (ρ.slotInclusion j N) (J j)

theorem injective_extendColumns {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (j : Fin ρ.count) :
    Function.Injective (ρ.extendColumns N J j) :=
  (ρ.slotInclusion_injective j N).comp
    (((hJ j).sumMap Function.injective_id).comp finSumFinEquiv.symm.injective)

theorem slotInclusion_inl_notMem {d : ρ.AmbientDim N} (J : ∀ j, Fin (d j) → ρ.Slots j N)
    (j : Fin ρ.count) {i : ρ.Slots j N} (hi : i ∉ Set.range (J j)) :
    ρ.slotInclusion j N (Sum.inl i) ∉ Set.range (ρ.extendColumns N J j) := by
  rintro ⟨b, hb⟩
  have h : Sum.map (J j) id (finSumFinEquiv.symm b) = Sum.inl i :=
    ρ.slotInclusion_injective j N hb
  rcases hs : finSumFinEquiv.symm b with x | y
  · rw [hs] at h
    exact hi ⟨x, Sum.inl_injective h⟩
  · rw [hs] at h
    exact absurd h (by simp)

/-- An entry of a chart of level `N` as one of the chart of level `N + 1`. -/
def entryInclusion {d : ρ.AmbientDim N} (J : ∀ j, Fin (d j) → ρ.Slots j N)
    (p : Grassmannian.ProductVariables J) :
    Grassmannian.ProductVariables (ρ.extendColumns N J) :=
  ⟨p.1, Fin.castAdd (ρ.size p.1) p.2.1,
    ⟨ρ.slotInclusion p.1 N (Sum.inl p.2.2.1), ρ.slotInclusion_inl_notMem N J p.1 p.2.2.2⟩⟩

theorem injective_entryInclusion {d : ρ.AmbientDim N} (J : ∀ j, Fin (d j) → ρ.Slots j N) :
    Function.Injective (ρ.entryInclusion N J) := by
  rintro ⟨j, a, x, hx⟩ ⟨j', a', x', hx'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq h)
  obtain rfl := Fin.castAdd_injective _ _ h1
  obtain rfl := Sum.inl_injective (ρ.slotInclusion_injective j N (congrArg Subtype.val h2))
  rfl

/-- The number of entries of a chart. -/
theorem natCard_productVariables {M : ℕ} {d : ρ.AmbientDim M} {J : ∀ j, Fin (d j) → ρ.Slots j M}
    (hJ : ∀ j, Function.Injective (J j)) :
    Nat.card (Grassmannian.ProductVariables J) =
      ∑ j, (d j : ℕ) * (Fintype.card (ρ.Slots j M) - d j) := by
  classical
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  congr 2
  exact (Set.card_range_of_injective (hJ j)).trans (Fintype.card_fin _)

/-- The chart of level `N + 1` has as many entries more as the codimension. -/
theorem natCard_extendColumns {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) :
    Nat.card (Grassmannian.ProductVariables J) +
        ∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j) =
      Nat.card (Grassmannian.ProductVariables (ρ.extendColumns N J)) := by
  rw [ρ.natCard_productVariables hJ, ρ.natCard_productVariables (ρ.injective_extendColumns N hJ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : Fintype.card (ρ.Slots j (N + 1)) =
      Fintype.card (ρ.Slots j N) + 2 * ρ.size j := by
    simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
    ring
  obtain ⟨e, he⟩ := Nat.le.dest (Nat.lt_succ_iff.1 (d j).2)
  simp only [extendDim, hs]
  generalize (d j : ℕ) = a at he ⊢
  rw [← he, show a + e + 2 * ρ.size j - (a + ρ.size j) = e + ρ.size j by omega,
    Nat.add_sub_cancel_left]
  ring

variable (K : Type u) [CommRing K]

/-- Forgetting the new entries on matrices. -/
theorem map_rename_productNormal {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (j : Fin ρ.count) :
    (Grassmannian.productNormal J K j).map (rename (R := K) (ρ.entryInclusion N J)) =
      Grassmannian.upperBlock (ρ.slotInclusion j N)
        (Grassmannian.productNormal (ρ.extendColumns N J) K j) :=
  Grassmannian.map_productNormal J hJ _
    (Grassmannian.upperBlock_submatrix (ρ.slotInclusion j N)
      (Grassmannian.productNormal_submatrix (ρ.injective_extendColumns N hJ) j))
    fun _ => (rename_X _ _).trans (Grassmannian.productNormal_apply _ j _ _).symm

/-- A choice of dimensions and columns in level `N`. -/
abbrev ChartColumns : Type u :=
  Σ d : ρ.AmbientDim N, {J : ∀ j, Fin (d j) → ρ.Slots j N // ∀ j, Function.Injective (J j)}

/-- A chart near the ambient of level `N` in that of level `N + 1`. -/
def retractionChart (a : ρ.ChartColumns N) :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables
      (ρ.extendColumns N a.2.1)) K)) ⟶ (ρ.latticeAmbient (N + 1) K).left :=
  ρ.standardChart (N + 1) K (ρ.injective_extendColumns N a.2.2)

instance isOpenImmersion_retractionChart (a : ρ.ChartColumns N) :
    IsOpenImmersion (ρ.retractionChart N K a) :=
  ρ.isOpenImmersion_standardChart (N + 1) K _

/-- A chart of the retraction. -/
def chartRetraction (a : ρ.ChartColumns N) :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables
      (ρ.extendColumns N a.2.1)) K)) ⟶ (ρ.latticeAmbient N K).left :=
  Spec.map (CommRingCat.ofHom (rename (R := K) (ρ.entryInclusion N a.2.1)).toRingHom) ≫
    ρ.standardChart N K a.2.2

/-- The matrices of a point of a chart of level `N + 1` are normalised on its columns. -/
theorem map_productNormal_submatrix {R : Type u} [CommRing R] [Algebra K R] {d : ρ.AmbientDim N}
    {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
    (f : MvPolynomial (Grassmannian.ProductVariables (ρ.extendColumns N J)) K →ₐ[K] R)
    (j : Fin ρ.count) :
    ((Grassmannian.productNormal (ρ.extendColumns N J) K j).map f).submatrix id
      (ρ.extendColumns N J j) = 1 := by
  rw [Matrix.submatrix_map]
  exact (congrArg (fun M : Matrix _ _ _ => M.map f)
    (Grassmannian.productNormal_submatrix (ρ.injective_extendColumns N hJ) j)).trans
      (Matrix.map_one _ (map_zero _) (map_one _))

theorem mono_latticeFactor (ι : Type u) [Fintype ι] (e : Fin (Fintype.card ι + 1)) :
    Mono (latticeFactorι K ι e) :=
  inferInstance

/-- Two ways of writing one point in charts of level `N + 1` give the same point of level `N`. -/
theorem map_chartRetraction_eq {R : Type u} [CommRing R] [Nontrivial R] [Algebra K R]
    (a b : ρ.ChartColumns N)
    (f₁ : MvPolynomial (Grassmannian.ProductVariables (ρ.extendColumns N a.2.1)) K →ₐ[K] R)
    (f₂ : MvPolynomial (Grassmannian.ProductVariables (ρ.extendColumns N b.2.1)) K →ₐ[K] R)
    (h : Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ ρ.retractionChart N K a =
      Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ ρ.retractionChart N K b) :
    Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ ρ.chartRetraction N K a =
      Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ ρ.chartRetraction N K b := by
  obtain ⟨da, Ja, hJa⟩ := a
  obtain ⟨db, Jb, hJb⟩ := b
  simp only [retractionChart, standardChart] at h
  rw [ρ.map_ambientPoint (N + 1) _ _ _ f₁
      (ρ.isUnit_det_map_productNormal (N + 1) K (ρ.injective_extendColumns N hJa) f₁),
    ρ.map_ambientPoint (N + 1) _ _ _ f₂
      (ρ.isUnit_det_map_productNormal (N + 1) K (ρ.injective_extendColumns N hJb) f₂)] at h
  have hfac := fun j => (ρ.ambientPoint_factor (N + 1) _ _ _ j).symm.trans
    ((congrArg (· ≫ ρ.ambientFactor (N + 1) K j) h).trans (ρ.ambientPoint_factor (N + 1) _ _ _ j))
  obtain rfl : da = db := funext fun j => by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of R)) := inferInstance
    have h := congrArg (fun F : Spec (CommRingCat.of R) ⟶ _ => F x) (hfac j)
    simp only [Scheme.Hom.comp_apply] at h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (latticeFactorι_eq K _ h)))
  simp only [chartRetraction, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  show Spec.map (CommRingCat.ofHom (f₁.comp (rename (ρ.entryInclusion N Ja))).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (f₂.comp (rename (ρ.entryInclusion N Jb))).toRingHom) ≫ _
  rw [standardChart, standardChart,
    ρ.map_ambientPoint N _ _ _ _ (ρ.isUnit_det_map_productNormal N K hJa _),
    ρ.map_ambientPoint N _ _ _ _ (ρ.isUnit_det_map_productNormal N K hJb _)]
  refine ρ.ambient_hom_ext N (by rw [ambientPoint_hom, ambientPoint_hom]) fun j => ?_
  rw [ambientPoint_factor, ambientPoint_factor]
  congr 1
  simp only [AlgHom.coe_comp, ← Matrix.map_map, ρ.map_rename_productNormal N K hJa,
    ρ.map_rename_productNormal N K hJb]
  have h₁ := (mono_latticeFactor K (ρ.Slots j (N + 1)) _).right_cancellation _ _ (hfac j)
  have key := Grassmannian.chartPoint_upperBlock_eq (k := K) (d := da j) (b := ρ.size j)
    (ρ.slotInclusion j N) (J₁ := Ja j) (J₂ := Jb j)
    (M₁ := (Grassmannian.productNormal (ρ.extendColumns N Ja) K j).map f₁)
    (M₂ := (Grassmannian.productNormal (ρ.extendColumns N Jb) K j).map f₂)
    (ρ.map_productNormal_submatrix N K hJa f₁ j) (ρ.map_productNormal_submatrix N K hJb f₂ j)
    (ρ.isUnit_det_map_productNormal (N + 1) K (ρ.injective_extendColumns N hJa) f₁ j)
    (ρ.isUnit_det_map_productNormal (N + 1) K (ρ.injective_extendColumns N hJb) f₂ j) h₁
  exact key _ _

/-- Two maps of rings to one target that give one point of level `N + 1` give one of level `N`. -/
theorem specMap_chartRetraction_eq {R : CommRingCat.{u}} (a b : ρ.ChartColumns N)
    (φ₁ : CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables
      (ρ.extendColumns N a.2.1)) K) ⟶ R)
    (φ₂ : CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables
      (ρ.extendColumns N b.2.1)) K) ⟶ R)
    (h : Spec.map φ₁ ≫ ρ.retractionChart N K a = Spec.map φ₂ ≫ ρ.retractionChart N K b) :
    Spec.map φ₁ ≫ ρ.chartRetraction N K a = Spec.map φ₂ ≫ ρ.chartRetraction N K b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact isInitialOfIsEmpty.hom_ext _ _
  have hC : φ₂.hom.comp C = φ₁.hom.comp C := by
    have h' := congrArg (· ≫ (ρ.latticeAmbient (N + 1) K).hom) h
    simp only [retractionChart, Category.assoc, standardChart_hom, ← Spec.map_comp] at h'
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h')).symm
  let _ : Algebra K R := (φ₁.hom.comp C).toAlgebra
  exact ρ.map_chartRetraction_eq N K a b { φ₁.hom with commutes' := fun r => rfl }
    { φ₂.hom with commutes' := fun r => RingHom.congr_fun hC r } h

/-- The charts of the retraction agree where they meet. -/
theorem chartRetraction_compatible (a b : ρ.ChartColumns N) :
    pullback.fst (ρ.retractionChart N K a) (ρ.retractionChart N K b) ≫ ρ.chartRetraction N K a =
      pullback.snd _ _ ≫ ρ.chartRetraction N K b := by
  have key : ∀ {R : CommRingCat.{u}}
      (T : Spec R ⟶ pullback (ρ.retractionChart N K a) (ρ.retractionChart N K b)),
      T ≫ pullback.fst _ _ ≫ ρ.chartRetraction N K a =
        T ≫ pullback.snd _ _ ≫ ρ.chartRetraction N K b := fun {R} T => by
    obtain ⟨φ₁, h₁⟩ : ∃ φ, Spec.map φ = T ≫ pullback.fst _ _ := ⟨_, Spec.map_preimage _⟩
    obtain ⟨φ₂, h₂⟩ : ∃ φ, Spec.map φ = T ≫ pullback.snd _ _ := ⟨_, Spec.map_preimage _⟩
    rw [← Category.assoc, ← Category.assoc, ← h₁, ← h₂]
    refine ρ.specMap_chartRetraction_eq N K a b φ₁ φ₂ ?_
    rw [h₁, h₂, Category.assoc, Category.assoc, pullback.condition]
  exact (pullback (ρ.retractionChart N K a) (ρ.retractionChart N K b)).affineCover.hom_ext _ _
    fun i => key _

/-- The neighbourhood of the ambient of level `N` in that of level `N + 1`. -/
def retractionOpen : (ρ.latticeAmbient (N + 1) K).left.Opens :=
  ⨆ a : ρ.ChartColumns N, (ρ.retractionChart N K a).opensRange

/-- A chart as a chart of the neighbourhood. -/
def openChart (a : ρ.ChartColumns N) :
    Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables
      (ρ.extendColumns N a.2.1)) K)) ⟶ (ρ.retractionOpen N K).toScheme :=
  IsOpenImmersion.lift (ρ.retractionOpen N K).ι (ρ.retractionChart N K a) (by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun a => (ρ.retractionChart N K a).opensRange) a)

theorem openChart_ι (a : ρ.ChartColumns N) :
    ρ.openChart N K a ≫ (ρ.retractionOpen N K).ι = ρ.retractionChart N K a :=
  IsOpenImmersion.lift_fac _ _ _

instance isOpenImmersion_openChart (a : ρ.ChartColumns N) :
    IsOpenImmersion (ρ.openChart N K a) := by
  have : IsOpenImmersion (ρ.openChart N K a ≫ (ρ.retractionOpen N K).ι) := by
    rw [openChart_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (ρ.retractionOpen N K).ι

/-- The charts cover the neighbourhood. -/
def openChartCover : (ρ.retractionOpen N K).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers (ρ.ChartColumns N) _ (ρ.openChart N K)
    (fun x => by
      obtain ⟨a, y, hy⟩ := Opens.mem_iSup.1 x.2
      exact ⟨a, y, (ρ.retractionOpen N K).ι.isOpenEmbedding.injective
        (by rw [← Scheme.Hom.comp_apply, openChart_ι]; exact hy)⟩)
    fun a => inferInstance

/-- The retraction of the neighbourhood. -/
def retractionMap : (ρ.retractionOpen N K).toScheme ⟶ (ρ.latticeAmbient N K).left :=
  (ρ.openChartCover N K).glueMorphisms (ρ.chartRetraction N K) fun a b => by
    have h := ρ.chartRetraction_compatible N K a b
    let F : pullback (ρ.openChart N K a) (ρ.openChart N K b) ⟶
        pullback (ρ.retractionChart N K a) (ρ.retractionChart N K b) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← ρ.openChart_ι N K a, ← ρ.openChart_ι N K b, pullback.condition_assoc])
    show pullback.fst (ρ.openChart N K a) (ρ.openChart N K b) ≫ _ =
      pullback.snd (ρ.openChart N K a) (ρ.openChart N K b) ≫ _
    have h' := congrArg (F ≫ ·) h
    simp only [F, pullback.lift_fst_assoc, pullback.lift_snd_assoc] at h'
    exact h'

theorem openChart_retractionMap (a : ρ.ChartColumns N) :
    ρ.openChart N K a ≫ ρ.retractionMap N K = ρ.chartRetraction N K a :=
  (ρ.openChartCover N K).ι_glueMorphisms _ _ a

/-- The neighbourhood over the base. -/
abbrev retractionSource : Over (Spec (CommRingCat.of K)) :=
  Over.mk ((ρ.retractionOpen N K).ι ≫ (ρ.latticeAmbient (N + 1) K).hom)

/-- The neighbourhood in the ambient of level `N + 1`. -/
abbrev retractionSourceι : ρ.retractionSource N K ⟶ ρ.latticeAmbient (N + 1) K :=
  Over.homMk (ρ.retractionOpen N K).ι

/-- **The retraction** onto the ambient of level `N`. -/
def retraction : ρ.retractionSource N K ⟶ ρ.latticeAmbient N K :=
  Over.homMk (ρ.retractionMap N K) ((ρ.openChartCover N K).hom_ext _ _
    fun (a : ρ.ChartColumns N) => by
    show ρ.openChart N K a ≫ ρ.retractionMap N K ≫ (ρ.latticeAmbient N K).hom =
      ρ.openChart N K a ≫ (ρ.retractionOpen N K).ι ≫ (ρ.latticeAmbient (N + 1) K).hom
    rw [← Category.assoc, openChart_retractionMap, chartRetraction, Category.assoc,
      standardChart_hom, ← Category.assoc, openChart_ι, retractionChart, standardChart_hom,
      ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => rename_C _ r))

/-- **The retraction is smooth** of relative dimension the codimension. -/
theorem smoothOfRelativeDimension_retraction :
    SmoothOfRelativeDimension (∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j))
      (ρ.retraction N K).left := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u}
      (∑ j, ρ.size j * (Fintype.card (ρ.Slots j N) + ρ.size j))) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension _))
  refine (IsZariskiLocalAtSource.iff_of_openCover (ρ.openChartCover N K)).2
    fun (a : ρ.ChartColumns N) => ?_
  show SmoothOfRelativeDimension _ (ρ.openChart N K a ≫ ρ.retractionMap N K)
  rw [openChart_retractionMap, chartRetraction]
  have := LanglandsSatake.smoothOfRelativeDimension_rename K
    (ρ.injective_entryInclusion N a.2.1) (ρ.natCard_extendColumns N a.2.2)
  have := ρ.isOpenImmersion_standardChart N K a.2.2
  have : SmoothOfRelativeDimension 0 (ρ.standardChart N K a.2.2) := inferInstance
  simpa using smoothOfRelativeDimension_comp (n := ∑ j, ρ.size j *
    (Fintype.card (ρ.Slots j N) + ρ.size j)) (m := 0)
    (Spec.map (CommRingCat.ofHom (rename (R := K) (ρ.entryInclusion N a.2.1)).toRingHom))
    (ρ.standardChart N K a.2.2)

/-- Killing the new entries gives the old matrix with the new top slots added. -/
theorem map_killCompl_productNormal {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
    (hJ : ∀ j, Function.Injective (J j)) (j : Fin ρ.count) :
    (Grassmannian.productNormal (ρ.extendColumns N J) K j).map
      (killCompl (R := K) (ρ.injective_entryInclusion N J)) =
    Grassmannian.blockMatrix (Grassmannian.productNormal J K j) (ρ.size j) *
      ρ.slotMatrix j N (MvPolynomial (Grassmannian.ProductVariables J) K) := by
  classical
  have hblock : (Matrix.fromBlocks (Grassmannian.productNormal J K j) 0 0
      (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) _)).submatrix id (Sum.map (J j) id) = 1 := by
    rw [← Matrix.fromBlocks_one, ← Grassmannian.productNormal_submatrix (K := K) hJ j]
    ext (i | i) (l | l) <;> rfl
  have hB : (Grassmannian.blockMatrix (Grassmannian.productNormal J K j) (ρ.size j) *
      ρ.slotMatrix j N (MvPolynomial (Grassmannian.ProductVariables J) K)).submatrix id
      (Grassmannian.extendedColumns (ρ.slotInclusion j N) (J j)) = 1 := by
    rw [← Matrix.submatrix_one_equiv (finSumFinEquiv (m := (d j : ℕ)) (n := ρ.size j)).symm,
      ← hblock]
    exact Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N _ j _ i _
  refine Grassmannian.map_productNormal _ (ρ.injective_extendColumns N hJ) _ hB fun p => ?_
  obtain ⟨i, y, hy⟩ := p
  rw [killCompl, aeval_X]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  have hcases : (∃ x, ρ.slotInclusion j N (Sum.inl x) = y ∧ x ∉ Set.range (J j)) ∨
      ∃ a, y = ⟨a, ⟨0, by omega⟩⟩ := by
    obtain ⟨⟨a, s, hs⟩⟩ := y
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · exact Or.inr ⟨a, rfl⟩
    rcases Nat.lt_or_ge s (2 * N + 1) with h2 | h2
    · refine Or.inl ⟨⟨a, ⟨s - 1, by omega⟩⟩, by simp [slotInclusion]; omega, ?_⟩
      rintro ⟨b, hb⟩
      refine hy ⟨finSumFinEquiv (Sum.inl b), ?_⟩
      simp only [extendColumns, Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inl, hb]
      simp [slotInclusion]
      omega
    · refine absurd ⟨finSumFinEquiv (Sum.inr a), ?_⟩ hy
      simp only [extendColumns, Function.comp_apply, Equiv.symm_apply_apply, Sum.map_inr]
      simp [slotInclusion]
      omega
  rcases hcases with ⟨x, rfl, hx⟩ | ⟨a, rfl⟩
  · rw [mul_slotMatrix_slotInclusion]
    rcases i with i | i
    · have he : ρ.entryInclusion N J ⟨j, i, x, hx⟩ =
          ⟨j, finSumFinEquiv (Sum.inl i), ⟨_, hy⟩⟩ := rfl
      rw [dif_pos ⟨_, he⟩]
      refine Eq.trans (congrArg X ((Equiv.ofInjective _ _).symm_apply_eq.2
        (Subtype.ext he.symm))) ?_
      simp [Grassmannian.blockMatrix, Grassmannian.productNormal_apply J j i hx]
    · rw [dif_neg]
      · simp [Grassmannian.blockMatrix]
      rintro ⟨⟨j', i', x', hx'⟩, he⟩
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      have h1 : (i' : ℕ) = d j' + i := congrArg Fin.val (Prod.ext_iff.1 (eq_of_heq he)).1
      have : (i' : ℕ) < d j' := i'.2
      omega
  · rw [mul_slotMatrix_bottom, dif_neg]
    rintro ⟨⟨j', i', x', hx'⟩, he⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    have h2 : ρ.slotInclusion j' N (Sum.inl x') = _ :=
      congrArg Subtype.val (Prod.ext_iff.1 (eq_of_heq he)).2
    simp [slotInclusion] at h2

/-- The inclusion in a chart. -/
theorem standardChart_ambientInclusion (a : ρ.ChartColumns N) :
    ρ.standardChart N K a.2.2 ≫ (ρ.ambientInclusion N K).left =
      Spec.map (CommRingCat.ofHom
        (killCompl (R := K) (ρ.injective_entryInclusion N a.2.1)).toRingHom) ≫
        ρ.retractionChart N K a := by
  classical
  obtain ⟨d, J, hJ⟩ := a
  have hJ' := ρ.injective_extendColumns N hJ
  rw [retractionChart, standardChart, standardChart,
    ρ.map_ambientPoint (N + 1) _ _ _ _ (ρ.isUnit_det_map_productNormal (N + 1) K hJ' _)]
  refine ρ.ambient_hom_ext (N + 1) ?_ fun j => ?_
  · rw [Category.assoc, Over.w, ambientPoint_hom, ambientPoint_hom]
  have hmap : (ρ.slotMatrix j N K).map (algebraMap K
      (MvPolynomial (Grassmannian.ProductVariables J) K)) = ρ.slotMatrix j N _ := by
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.map_apply, slotMatrix, Matrix.of_apply]
    split_ifs <;> simp
  have hu : IsUnit ((Grassmannian.blockMatrix (Grassmannian.productNormal J K j)
      (ρ.size j)).submatrix id (Sum.map (J j) id ∘ finSumFinEquiv.symm)).det := by
    rw [Grassmannian.det_blockMatrix_submatrix]
    exact ρ.isUnit_det_productNormal N K hJ j
  refine (Category.assoc _ _ _).trans ((congrArg (ρ.ambientPoint N _ J
    (ρ.isUnit_det_productNormal N K hJ) ≫ ·) (ρ.ambientInclusion_factor N K j)).trans ?_)
  rw [← Category.assoc, ambientPoint_factor, Category.assoc, latticeFactorι_factorInclusion,
    ambientPoint_factor, ← Category.assoc, ← Category.assoc,
    Grassmannian.chartPoint_extend _ _ _ _ hu,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) (ρ.slotMatrix j N K)
      (ρ.slotMatrix_rightInverse j N K) _ _ hu
      (Grassmannian.extendedColumns (ρ.slotInclusion j N) (J j))
      (by rw [hmap, ← ρ.map_killCompl_productNormal N K hJ j]
          exact ρ.isUnit_det_map_productNormal (N + 1) K hJ' _ j)]
  simp only [hmap, ← ρ.map_killCompl_productNormal N K hJ j]
  rfl

/-- **The inclusion factors through the neighbourhood as a section of the retraction.** -/
theorem exists_section_retraction :
    ∃ i : ρ.latticeAmbient N K ⟶ ρ.retractionSource N K, IsClosedImmersion i.left ∧
      i ≫ ρ.retractionSourceι N K = ρ.ambientInclusion N K ∧
      i ≫ ρ.retraction N K = 𝟙 (ρ.latticeAmbient N K) := by
  have hrange : Set.range (ρ.ambientInclusion N K).left ⊆
      Set.range (ρ.retractionOpen N K).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨d, J, hJ, y, rfl⟩ := ρ.exists_mem_range_standardChart N K x
    refine Opens.mem_iSup.2 ⟨⟨d, J, hJ⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, ρ.standardChart_ambientInclusion N K ⟨d, J, hJ⟩]
    exact ⟨_, rfl⟩
  let l := IsOpenImmersion.lift (ρ.retractionOpen N K).ι (ρ.ambientInclusion N K).left hrange
  have hl : l ≫ (ρ.retractionOpen N K).ι = (ρ.ambientInclusion N K).left :=
    IsOpenImmersion.lift_fac _ _ _
  let i : ρ.latticeAmbient N K ⟶ ρ.retractionSource N K :=
    Over.homMk l ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (Over.w _)))
  refine ⟨i, ?_, Over.OverMorphism.ext hl, Over.OverMorphism.ext ?_⟩
  · have := ρ.isClosedImmersion_ambientInclusion N K
    have : IsClosedImmersion (l ≫ (ρ.retractionOpen N K).ι) := by rwa [hl]
    exact IsClosedImmersion.of_comp l (ρ.retractionOpen N K).ι
  let 𝒰 : (ρ.latticeAmbient N K).left.OpenCover :=
    Scheme.Cover.mkOfCovers (ρ.ChartColumns N) _ (fun a => ρ.standardChart N K a.2.2)
      (fun x => by
        obtain ⟨d, J, hJ, y, hy⟩ := ρ.exists_mem_range_standardChart N K x
        exact ⟨⟨d, J, hJ⟩, y, hy⟩)
      fun a => ρ.isOpenImmersion_standardChart N K a.2.2
  refine 𝒰.hom_ext _ _ fun (a : ρ.ChartColumns N) => ?_
  show ρ.standardChart N K a.2.2 ≫ l ≫ ρ.retractionMap N K =
    ρ.standardChart N K a.2.2 ≫ 𝟙 _
  have hlift : ρ.standardChart N K a.2.2 ≫ l = Spec.map (CommRingCat.ofHom
      (killCompl (R := K) (ρ.injective_entryInclusion N a.2.1)).toRingHom) ≫
        ρ.openChart N K a := by
    rw [← cancel_mono (ρ.retractionOpen N K).ι, Category.assoc, Category.assoc, hl, openChart_ι,
      standardChart_ambientInclusion]
  rw [← Category.assoc, hlift, Category.assoc, openChart_retractionMap, chartRetraction,
    ← Category.assoc, ← Spec.map_comp, Category.comp_id, ← CommRingCat.ofHom_comp]
  have h : (killCompl (R := K) (ρ.injective_entryInclusion N a.2.1)).toRingHom.comp
      (rename (R := K) (ρ.entryInclusion N a.2.1)).toRingHom = RingHom.id _ :=
    RingHom.ext fun p => killCompl_rename_app _ p
  rw [h, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

end LanglandsStatement.MatrixRealisation

end
