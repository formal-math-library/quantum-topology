import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientFamilies
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Data.Matrix.Block

/-!
# The lattice ambient of a direct sum

The direct sum of the representations of a realisation is a faithful representation. Direct sums
of subspaces make the ambient of the family a closed subscheme of the ambient of the direct sum, and
the point of a loop in the first is its point in the second. So it does not matter which of the two
the affine Grassmannian is embedded in.

## Main definitions and results

* `MainEquivalence.LatticeModel.directSum`: the direct sum, as a family of one.
* `MainEquivalence.LatticeModel.exists_isClosedImmersion_directSum`: the closed immersion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Grassmannian LanglandsStatement Opposite

namespace MainEquivalence.LatticeModel

section Sum

variable {A : Type u} [CommRing A] {m : Type} {ι : m → Type u} {κ : Type u} (e : (Σ j, ι j) ≃ κ)

/-- The direct sum of submodules of coordinate modules. -/
def sumSubmodule (L : ∀ j, Submodule A (ι j → A)) : Submodule A (κ → A) :=
  ⨅ j, (L j).comap (LinearMap.funLeft A A fun i => e ⟨j, i⟩)

variable (A) in
/-- The inclusion of a summand. -/
abbrev sumInclusion (j : m) : (ι j → A) →ₗ[A] (κ → A) :=
  Function.ExtendByZero.linearMap A fun i => e ⟨j, i⟩

variable {e}

theorem mem_sumSubmodule {L : ∀ j, Submodule A (ι j → A)} {w : κ → A} :
    w ∈ sumSubmodule e L ↔ ∀ j, (fun i => w (e ⟨j, i⟩)) ∈ L j :=
  Submodule.mem_iInf _

theorem sumInclusion_same (j : m) (v : ι j → A) (i : ι j) : sumInclusion A e j v (e ⟨j, i⟩) = v i :=
  Function.Injective.extend_apply (fun a b h => by simpa using h) v (0 : κ → A) i

theorem sumInclusion_ne {j j' : m} (h : j' ≠ j) (v : ι j → A) (i : ι j') :
    sumInclusion A e j v (e ⟨j', i⟩) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, ha⟩ => h (congrArg Sigma.fst (e.injective ha)).symm

theorem sumInclusion_mem_iff (L : ∀ j, Submodule A (ι j → A)) (j : m) (v : ι j → A) :
    sumInclusion A e j v ∈ sumSubmodule e L ↔ v ∈ L j := by
  refine mem_sumSubmodule.trans ⟨fun h => ?_, fun h j' => ?_⟩
  · simpa only [sumInclusion_same] using h j
  · rcases eq_or_ne j' j with rfl | hj
    · simpa only [sumInclusion_same]
    · simp only [sumInclusion_ne hj]
      exact zero_mem (L j')

/-- A direct sum determines its summands. -/
theorem sumSubmodule_injective : Function.Injective (sumSubmodule (A := A) e) := fun L L' h =>
  funext fun j => Submodule.ext fun v => by
    rw [← sumInclusion_mem_iff (e := e), h, sumInclusion_mem_iff]

variable [Fintype m]

/-- A direct sum is spanned by its summands. -/
theorem sumSubmodule_eq_iSup (L : ∀ j, Submodule A (ι j → A)) :
    sumSubmodule e L = ⨆ j, (L j).map (sumInclusion A e j) := by
  refine le_antisymm (fun w hw => ?_) (iSup_le fun j => ?_)
  · have : w = ∑ j, sumInclusion A e j fun i => w (e ⟨j, i⟩) := by
      refine funext fun p => ?_
      obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective p
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun j' _ hj => sumInclusion_ne hj.symm _ i)
        (by simp), sumInclusion_same]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
      ⟨_, mem_sumSubmodule.1 hw j, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (sumInclusion_mem_iff L j v).2 hv

/-- A direct sum of direct summands is a direct summand. -/
theorem projective_quotient_sumSubmodule {L : ∀ j, Submodule A (ι j → A)}
    (hL : ∀ j, Module.Projective A ((ι j → A) ⧸ L j)) :
    Module.Projective A ((κ → A) ⧸ sumSubmodule e L) := by
  classical
  let F : (κ → A) →ₗ[A] ∀ j, (ι j → A) ⧸ L j :=
    LinearMap.pi fun j => (L j).mkQ ∘ₗ LinearMap.funLeft A A fun i => e ⟨j, i⟩
  have hker : LinearMap.ker F = sumSubmodule e L := by
    ext w
    rw [LinearMap.mem_ker, mem_sumSubmodule, funext_iff]
    exact forall_congr' fun j => Submodule.Quotient.mk_eq_zero _
  have hF : Function.Surjective F := fun y => by
    choose v hv using fun j => (L j).mkQ_surjective (y j)
    refine ⟨fun p => v (e.symm p).1 (e.symm p).2, funext fun j => ?_⟩
    rw [← hv j]
    refine congrArg (L j).mkQ (funext fun i => ?_)
    change v (e.symm (e ⟨j, i⟩)).1 (e.symm (e ⟨j, i⟩)).2 = v j i
    rw [e.symm_apply_apply]
  have : Module.Projective A (∀ j, (ι j → A) ⧸ L j) :=
    .of_equiv' (DirectSum.linearEquivFunOnFintype A m fun j => (ι j → A) ⧸ L j)
  rw [← hker]
  exact .of_equiv' (F.quotKerEquivOfSurjective hF).symm

/-- Direct sums commute with extension of scalars. -/
theorem extendSubmodule_sumSubmodule (B : Type u) [CommRing B] [Algebra A B]
    (L : ∀ j, Submodule A (ι j → A)) :
    extendSubmodule B (sumSubmodule e L) = sumSubmodule e fun j => extendSubmodule B (L j) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_sumSubmodule.2 fun j => vectorMap_mem_extendSubmodule (mem_sumSubmodule.1 hv j)
  · rw [sumSubmodule_eq_iSup]
    refine iSup_le fun j => Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨v, hv, rfl⟩
    have h : sumInclusion B e j (vectorMap B v) = vectorMap B (sumInclusion A e j v) := by
      refine funext fun p => ?_
      obtain ⟨⟨j', i⟩, rfl⟩ := e.surjective p
      rcases eq_or_ne j' j with rfl | hj
      · simp only [vectorMap_apply, sumInclusion_same]
      · simp only [vectorMap_apply, sumInclusion_ne hj, map_zero]
    rw [SetLike.mem_coe, Submodule.mem_comap, h]
    exact vectorMap_mem_extendSubmodule ((sumInclusion_mem_iff L j v).2 hv)

end Sum

/-- **A natural injection on points in algebras from a proper scheme to a separated one is a closed
immersion.** -/
theorem exists_isClosedImmersion_of_points {K : Type u} [CommRing K]
    {X Y : Over (Spec (CommRingCat.of K))} [IsProper X.hom] [IsSeparated Y.hom]
    (t : ∀ (R : Type u) [CommRing R] [Algebra K R], (algebraPoint K R ⟶ X) → (algebraPoint K R ⟶ Y))
    (hinj : ∀ (R : Type u) [CommRing R] [Algebra K R], Function.Injective (t R))
    (hnat : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
      [IsScalarTower K R S] (x : algebraPoint K R ⟶ X),
      t S (algebraPointMap K R S ≫ x) = algebraPointMap K R S ≫ t R x) :
    ∃ f : X ⟶ Y, IsClosedImmersion f.left ∧
      ∀ (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ X), x ≫ f = t R x := by
  obtain ⟨f, hf⟩ := Scheme.exists_hom_schemePoints (k := .of K) (Z := X) (Z' := Y)
    { app R := ↾(t R)
      naturality R S φ := by
        ext x
        let _ : Algebra R S := φ.hom.toAlgebra
        have : IsScalarTower K R S := .of_algebraMap_eq fun r => (φ.hom.commutes r).symm
        exact hnat R S x }
  have hft (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ X) : x ≫ f = t R x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf (.of K R)) x
  have : Mono f := ⟨fun {T} a b h => Scheme.schemePoints_hom_ext fun R s => hinj R <|
    (hft R (s ≫ a)).symm.trans <| (Category.assoc _ _ _).trans <| (congrArg (s ≫ ·) h).trans <|
      (Category.assoc _ _ _).symm.trans (hft R (s ≫ b))⟩
  have : IsProper (f.left ≫ Y.hom) := by rwa [Over.w]
  exact ⟨f, (IsClosedImmersion.iff_isProper_and_mono _).2
    ⟨IsProper.of_comp _ Y.hom, inferInstance⟩, hft⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The coefficients of the direct sum of the representations of a realisation. -/
def sumCoeff (a b : Fin (∑ j, ρ.size j)) : H :=
  Matrix.blockDiagonal' (fun j => Matrix.of (ρ.coeff j)) (finSigmaFinEquiv.symm a)
    (finSigmaFinEquiv.symm b)

theorem sumCoeff_same (j : Fin ρ.count) (a b : Fin (ρ.size j)) :
    sumCoeff ρ (finSigmaFinEquiv ⟨j, a⟩) (finSigmaFinEquiv ⟨j, b⟩) = ρ.coeff j a b := by
  rw [sumCoeff, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
  rfl

theorem sumCoeff_ne {j j' : Fin ρ.count} (h : j ≠ j') (a : Fin (ρ.size j)) (b : Fin (ρ.size j')) :
    sumCoeff ρ (finSigmaFinEquiv ⟨j, a⟩) (finSigmaFinEquiv ⟨j', b⟩) = 0 := by
  rw [sumCoeff, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The **direct sum** of the representations of a realisation, as a family of one. -/
def directSum : MatrixRealisation k H where
  count := 1
  size _ := ∑ j, ρ.size j
  coeff _ := sumCoeff ρ
  isComatrix _ := by
    refine ⟨fun p q => ?_, fun p q => ?_⟩ <;>
    obtain ⟨⟨j, a⟩, rfl⟩ := finSigmaFinEquiv.surjective p <;>
    obtain ⟨⟨j', b⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    · rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
      refine Eq.trans ?_ (Finset.sum_eq_single j
        (fun i _ hi => by simp [sumCoeff_ne ρ hi.symm]) (by simp)).symm
      rcases eq_or_ne j j' with rfl | hj
      · simp [sumCoeff_same, (ρ.isComatrix j).1]
      · simp [sumCoeff_ne ρ hj]
    · rcases eq_or_ne j j' with rfl | hj
      · simp [sumCoeff_same, (ρ.isComatrix j).2]
      · simp [sumCoeff_ne ρ hj, hj]
  generates := by
    refine eq_top_iff.2 (ρ.generates.ge.trans (Algebra.adjoin_mono ?_))
    simp only [Set.iUnion_subset_iff]
    intro j a b x hx
    simp only [Set.mem_iUnion]
    exact ⟨0, finSigmaFinEquiv ⟨j, a⟩, finSigmaFinEquiv ⟨j, b⟩, by rwa [sumCoeff_same]⟩

variable (N : ℕ)

/-- The coordinates of the direct sum are those of all the representations together. -/
def directSumSlots (i : Fin (directSum ρ).count) : (Σ j, ρ.Slots j N) ≃ (directSum ρ).Slots i N where
  toFun p := ⟨finSigmaFinEquiv ⟨p.1, p.2.down.1⟩, p.2.down.2⟩
  invFun q := ⟨(finSigmaFinEquiv.symm q.down.1).1, ⟨(finSigmaFinEquiv.symm q.down.1).2, q.down.2⟩⟩
  left_inv p := congrArg (fun q : Σ j, Fin (ρ.size j) =>
    (⟨q.1, ⟨q.2, p.2.down.2⟩⟩ : Σ j, ρ.Slots j N)) (finSigmaFinEquiv.symm_apply_apply _)
  right_inv q := congrArg (fun a => (⟨a, q.down.2⟩ : (directSum ρ).Slots i N))
    (finSigmaFinEquiv.apply_symm_apply q.down.1)

/-- **Direct sums of subspaces** form a closed immersion in the ambient of the direct sum. -/
theorem exists_directSum_hom (K : Type u) [CommRing K] :
    ∃ f : ρ.latticeAmbient N K ⟶ (directSum ρ).latticeAmbient N K, IsClosedImmersion f.left ∧
      ∀ (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) (i),
        (summandsEquiv (directSum ρ) N (x ≫ f) i).1 =
          sumSubmodule (directSumSlots ρ N i) fun j => (summandsEquiv ρ N x j).1 := by
  let t (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ ρ.latticeAmbient N K) :
      algebraPoint K R ⟶ (directSum ρ).latticeAmbient N K :=
    (summandsEquiv (directSum ρ) N).symm fun i =>
      ⟨sumSubmodule (directSumSlots ρ N i) fun j => (summandsEquiv ρ N x j).1,
        projective_quotient_sumSubmodule fun j => (summandsEquiv ρ N x j).2⟩
  have ht (R : Type u) [CommRing R] [Algebra K R] (x : algebraPoint K R ⟶ ρ.latticeAmbient N K)
      (i) : (summandsEquiv (directSum ρ) N (t R x) i).1 =
        sumSubmodule (directSumSlots ρ N i) fun j => (summandsEquiv ρ N x j).1 := by
    rw [Equiv.apply_symm_apply]
  obtain ⟨f, hf, hft⟩ := exists_isClosedImmersion_of_points t
    (fun R _ _ x y h => (summandsEquiv ρ N).injective <| funext fun j => Subtype.ext <|
      congrFun (sumSubmodule_injective ((ht R x (0 : Fin 1)).symm.trans
        ((congrArg (fun z => (summandsEquiv (directSum ρ) N z (0 : Fin 1)).1) h).trans
          (ht R y (0 : Fin 1))))) j)
    fun R S _ _ _ _ _ _ x => (summandsEquiv (directSum ρ) N).injective <| funext fun i =>
      Subtype.ext <| by
        rw [ht, summandsEquiv_map, ht, extendSubmodule_sumSubmodule]
        exact congrArg _ (funext fun j => summandsEquiv_map x S j)
  exact ⟨f, hf, fun R _ _ x i => (hft R x).symm ▸ ht R x i⟩

/-- The window of a loop in the direct sum is the direct sum of its windows. -/
theorem window_directSum {L : Type u} [Field L] [Algebra k L] (g : LoopGroup k H L)
    (i : Fin (directSum ρ).count) :
    (directSum ρ).window N g i = sumSubmodule (directSumSlots ρ N i) (ρ.window N g) := by
  have key (j : Fin ρ.count) (b : Fin (ρ.size j)) (r : ℕ) :
      (fun p : (directSum ρ).Slots i N => ((directSum ρ).matrix g i p.down.1
        (finSigmaFinEquiv ⟨j, b⟩)).coeff ((p.down.2.1 : ℤ) - N - r)) =
      sumInclusion L (directSumSlots ρ N i) j fun p : ρ.Slots j N =>
        (ρ.matrix g j p.down.1 b).coeff ((p.down.2.1 : ℤ) - N - r) := by
    refine funext fun q => ?_
    obtain ⟨⟨j', a⟩, rfl⟩ := (directSumSlots ρ N i).surjective q
    change (g.val.ofConv (sumCoeff ρ (finSigmaFinEquiv ⟨j', a.down.1⟩)
      (finSigmaFinEquiv ⟨j, b⟩))).coeff ((a.down.2.1 : ℤ) - N - r) = _
    rcases eq_or_ne j' j with rfl | hj
    · rw [sumInclusion_same, sumCoeff_same]
      rfl
    · rw [sumInclusion_ne hj, sumCoeff_ne ρ hj, map_zero]
      rfl
  rw [sumSubmodule_eq_iSup]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun j => ?_)
  · rintro _ ⟨⟨b, r⟩, rfl⟩
    obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    exact Submodule.mem_iSup_of_mem j ⟨_, Submodule.subset_span ⟨(b, r), rfl⟩, (key j b r).symm⟩
  · rw [Submodule.map_le_iff_le_comap, MatrixRealisation.window, Submodule.span_le]
    rintro _ ⟨⟨b, r⟩, rfl⟩
    exact Submodule.subset_span ⟨(finSigmaFinEquiv ⟨j, b⟩, r), key j b r⟩

/-- **The lattice ambient is closed in that of the direct sum**, and the points of loops are the
same in both. -/
theorem exists_isClosedImmersion_directSum :
    ∃ f : ρ.latticeAmbient N k ⟶ (directSum ρ).latticeAmbient N k, IsClosedImmersion f.left ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (g : LoopGroup k H L),
        ρ.loopPoint N g ≫ f = (directSum ρ).loopPoint N g := by
  obtain ⟨f, hf, hsum⟩ := exists_directSum_hom ρ N k
  refine ⟨f, hf, fun L _ _ g =>
    (summandsEquiv (directSum ρ) N).injective (funext fun i => Subtype.ext ?_)⟩
  rw [hsum, summandsEquiv_loopPoint, window_directSum]
  exact congrArg _ (funext fun j => summandsEquiv_loopPoint g j)

end MainEquivalence.LatticeModel

end
