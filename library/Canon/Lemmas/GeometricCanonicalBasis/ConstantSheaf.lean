import Canon.Lemmas.GeometricCanonicalBasis.FreeSheaf
import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Supports, free sheaves and the constant sheaf

Basic facts on the notions beneath perverse sheaves: supports of sheaves of `ℚ̄_ℓ`-modules, free
sheaves of finite rank as lisse and constructible sheaves, and the cohomology sheaves of the shifted
constant sheaf. On an irreducible scheme, a morphism to the constant sheaf from a sheaf with smaller
support is zero.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

section Support

/-- A point outside the support has an open neighbourhood on which the sheaf vanishes. -/
theorem exists_subsingleton_of_notMem_support {F : AdicSheaf ℓ X} {x : X} (hx : x ∉ F.support) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.ProEt, (V ⟶ Scheme.ProEt.mk U.ι) →
      Subsingleton (F.val.obj (op V)) := by
  simpa [AdicSheaf.support, not_nontrivial_iff_subsingleton] using hx

/-- The support of a subsheaf is contained in the support of the sheaf. -/
theorem support_subset_of_mono {F G : AdicSheaf ℓ X} (f : F ⟶ G) [Mono f] :
    F.support ⊆ G.support := fun x hx U hU ↦ by
  obtain ⟨V, g, h⟩ := hx U hU
  have h' : Function.Injective (f.val.app (op V)) := (ModuleCat.mono_iff_injective _).1
    (inferInstance : Mono ((SheafOfModules.evaluation (coefficientSheaf ℓ X) (op V)).map f))
  exact ⟨V, g, h'.nontrivial⟩

/-- Isomorphic sheaves have the same support. -/
theorem support_eq_of_iso {F G : AdicSheaf ℓ X} (e : F ≅ G) : F.support = G.support :=
  (support_subset_of_mono e.hom).antisymm (support_subset_of_mono e.inv)

/-- The support of a sheaf is empty if and only if the sheaf is zero. -/
theorem support_eq_empty_iff {F : AdicSheaf ℓ X} : F.support = ∅ ↔ IsZero F := by
  refine ⟨fun h ↦ isZero_of_forall_subsingleton fun x ↦
    exists_subsingleton_of_notMem_support (by simp [h]),
    fun h ↦ Set.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  obtain ⟨V, g, h'⟩ := hx ⊤ trivial
  exact not_subsingleton_iff_nontrivial.2 h' (subsingleton_of_isZero h V)

/-- The constant sheaf has full support. -/
theorem support_unit :
    AdicSheaf.support (SheafOfModules.unit (coefficientSheaf ℓ X)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x U hx ↦ ⟨_, 𝟙 _, (0 : ULift.{u + 1} (adicFunctions ℓ U)),
    (1 : ULift.{u + 1} (adicFunctions ℓ U)), fun h ↦ ?_⟩
  exact zero_ne_one (α := PadicAlgCl ℓ)
    (congrArg (fun f : ULift.{u + 1} (adicFunctions ℓ U) ↦ f.down.1 ⟨x, hx⟩) h)

/-- On an irreducible scheme, a morphism to the constant sheaf from a sheaf whose support is smaller
than the scheme is zero. -/
theorem eq_zero_of_support_ne_univ [IrreducibleSpace X] {G : AdicSheaf ℓ X}
    (hG : G.support ≠ Set.univ) (f : G ⟶ SheafOfModules.unit _) : f = 0 := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hG
  obtain ⟨U, hxU, hU⟩ := exists_subsingleton_of_notMem_support hx
  ext ⟨V⟩ s
  refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun v ↦ ?_))
  obtain ⟨v', h, hv'⟩ : ∃ v' : V.left, v' ⤳ v ∧ V.hom v' = genericPoint X :=
    Flat.generalizingMap V.hom (genericPoint_specializes (α := X) _)
  have hW : v' ∈ V.hom ⁻¹ᵁ U := by
    change V.hom v' ∈ U
    rw [hv']
    exact ((genericPoint_spec X).mem_open_set_iff U.2).2 ⟨x, trivial, hxU⟩
  have := hU _ (proEtOpenPreimageHom V U)
  have h₀ : (SheafOfModules.unit (coefficientSheaf ℓ X)).val.map (proEtOpenι V (V.hom ⁻¹ᵁ U)).op
      (f.val.app (op V) s) = 0 :=
    (PresheafOfModules.naturality_apply f.val (proEtOpenι V (V.hom ⁻¹ᵁ U)).op s).symm.trans
      ((congrArg _ (this.elim _ 0)).trans (map_zero _))
  have h₁ := congrArg
    (fun g : ULift.{u + 1} (adicFunctions ℓ (V.hom ⁻¹ᵁ U)) ↦ g.down.1 ⟨v', hW⟩) h₀
  have h₂ := h.map (f.val.app (op V) s : ULift.{u + 1} (adicFunctions ℓ V.left)).down.1.continuous
  exact h₂.eq.symm.trans h₁

end Support

section Constructible

/-- A free sheaf of finite rank is lisse. -/
theorem isLisse_free (I : Type (u + 1)) [Finite I] :
    AdicSheaf.IsLisse (SheafOfModules.free I : AdicSheaf ℓ X) :=
  ⟨PUnit, _, coversTop_id, fun _ ↦ ⟨I, ‹_›, ⟨overFreeIso (R := coefficientSheaf ℓ X) _ _⟩⟩⟩

/-- A sheaf isomorphic to a lisse sheaf is lisse. -/
theorem isLisse_of_iso {F G : AdicSheaf ℓ X} (e : F ≅ G) (h : F.IsLisse) : G.IsLisse := by
  obtain ⟨J, V, hV, h⟩ := h
  refine ⟨J, V, hV, fun j ↦ ?_⟩
  obtain ⟨I, hI, ⟨e'⟩⟩ := h j
  exact ⟨I, hI, ⟨(SheafOfModules.overFunctor _ (V j)).mapIso e.symm ≪≫ e'⟩⟩

/-- A sheaf isomorphic to a constructible sheaf is constructible. -/
theorem isConstructible_of_iso {F G : AdicSheaf ℓ X} (e : F ≅ G) (h : F.IsConstructible) :
    G.IsConstructible := by
  obtain ⟨n, Z, i, h₁, h₂, h₃⟩ := h
  exact ⟨n, Z, i, h₁, h₂, fun j ↦ isLisse_of_iso ((AdicSheaf.pullback ℓ (i j)).mapIso e) (h₃ j)⟩

/-- A free sheaf of finite rank is constructible. -/
theorem isConstructible_free (I : Type (u + 1)) [Finite I] :
    AdicSheaf.IsConstructible (SheafOfModules.free I : AdicSheaf ℓ X) :=
  ⟨1, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ inferInstance, fun x ↦ ⟨0, x, rfl⟩, fun _ ↦
    isLisse_of_iso (pullbackFreeIso (𝟙 X) I).symm (isLisse_free I)⟩

/-- The zero sheaf is constructible. -/
theorem isConstructible_of_isZero {F : AdicSheaf ℓ X} (h : IsZero F) : F.IsConstructible :=
  isConstructible_of_iso ((isZero_free (R := coefficientSheaf ℓ X) PEmpty).iso h)
    (isConstructible_free PEmpty)

/-- A free sheaf on a nonempty scheme is lisse only if its rank is finite. -/
theorem finite_of_isLisse_free [Nonempty X] {I : Type (u + 1)}
    (h : AdicSheaf.IsLisse (SheafOfModules.free I : AdicSheaf ℓ X)) : Finite I := by
  obtain ⟨J, V, hV, h⟩ := h
  obtain ⟨j, ⟨v⟩⟩ := exists_nonempty_of_coversTop ℓ hV
  obtain ⟨I', _, ⟨e⟩⟩ := h j
  exact finite_of_free_iso (R := (coefficientSheaf ℓ X).over (V j)) (T := Over.mk (𝟙 (V j)))
    (coefficientEval (V j) v) ((overFreeIso (R := coefficientSheaf ℓ X) (V j) I).symm ≪≫ e)

/-- A free sheaf on a nonempty scheme is constructible only if its rank is finite. -/
theorem finite_of_isConstructible_free [Nonempty X] {I : Type (u + 1)}
    (h : AdicSheaf.IsConstructible (SheafOfModules.free I : AdicSheaf ℓ X)) : Finite I := by
  obtain ⟨n, Z, i, _, hi, h⟩ := h
  obtain ⟨j, z, -⟩ := hi (Classical.arbitrary X)
  have : Nonempty (Z j) := ⟨z⟩
  exact finite_of_isLisse_free (isLisse_of_iso (pullbackFreeIso (i j) I) (h j))

end Constructible

section Complex

open DerivedCategory Pretriangulated

variable {K L : AdicComplex ℓ X}

/-- A complex isomorphic to a constructible complex is constructible. -/
theorem isConstructible_complex_of_iso (e : K ≅ L) (h : K.IsConstructible) : L.IsConstructible := by
  obtain ⟨⟨n, hn⟩, h⟩ := h
  exact ⟨⟨n, Plus.TStructure.t.isLE_of_iso e n⟩, fun i ↦
    isConstructible_of_iso ((Plus.homologyFunctor _ i).mapIso e) (h i)⟩

/-- The support condition depends only on the isomorphism class of the complex. -/
theorem supportLE_of_iso (e : K ≅ L) {n : ℤ} (h : K.SupportLE n) : L.SupportLE n := fun i d hd ↦
  h i d (by rwa [support_eq_of_iso ((Plus.homologyFunctor _ i).mapIso e)])

/-- The support condition becomes weaker as the bound grows. -/
theorem supportLE_mono {m n : ℤ} (hmn : m ≤ n) (h : K.SupportLE m) : K.SupportLE n :=
  fun i d hd ↦ (h i d hd).trans (by lia)

/-- A complex isomorphic to a perverse sheaf is a perverse sheaf. -/
theorem isPerverse_of_iso (e : K ≅ L) (h : K.IsPerverse) : L.IsPerverse where
  isConstructible := isConstructible_complex_of_iso e h.isConstructible
  supportLE := supportLE_of_iso e h.supportLE
  eq_zero M f hM hM' := by
    rw [← cancel_mono e.inv, zero_comp, h.eq_zero M (f ≫ e.inv) hM hM']

/-- The middle object of a distinguished triangle may be replaced by an isomorphic one. -/
theorem mk_mem_distTriang_of_iso {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A P Q B : C}
    {f : A ⟶ Q} {g : Q ⟶ B} {h : B ⟶ A⟦(1 : ℤ)⟧} (e : P ≅ Q)
    (hT : Triangle.mk f g h ∈ distTriang C) :
    Triangle.mk (f ≫ e.inv) (e.hom ≫ g) h ∈ distTriang C :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl A) e (Iso.refl B)
    (show (f ≫ e.inv) ≫ e.hom = 𝟙 A ≫ f by simp) (show (e.hom ≫ g) ≫ 𝟙 B = e.hom ≫ g by simp)
    (show h ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 A) = 𝟙 B ≫ h by simp))

/-- A complex isomorphic to a simple perverse sheaf is a simple perverse sheaf. -/
theorem isSimplePerverse_of_iso (e : K ≅ L) (h : K.IsSimplePerverse) : L.IsSimplePerverse where
  isPerverse := isPerverse_of_iso e h.isPerverse
  not_isZero h' := h.not_isZero (h'.of_iso e)
  isZero_or_isZero _ _ _ hT := h.isZero_or_isZero _ _ _ (mk_mem_distTriang_of_iso e hT)

/-- A constructible direct summand of a perverse sheaf is perverse. -/
theorem isPerverse_of_retract (hL : L.IsPerverse) (hK : K.IsConstructible) (r : Retract K L) :
    K.IsPerverse where
  isConstructible := hK
  supportLE i d hd := hL.supportLE i d (hd.trans
    (Topology.IsEmbedding.inclusion (support_subset_of_mono
      ((Plus.homologyFunctor _ i).map r.i))).isInducing.topologicalKrullDim_le)
  eq_zero M f hM hM' := by
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc, hL.eq_zero M (f ≫ r.i) hM hM',
      zero_comp]

/-- The shifts of a constructible complex are constructible. -/
theorem isConstructible_shift (h : K.IsConstructible) (n : ℤ) :
    AdicComplex.IsConstructible (K⟦n⟧) := by
  obtain ⟨⟨m, hm⟩, h⟩ := h
  exact ⟨⟨m - n, Plus.TStructure.t.isLE_shift K m n (m - n) (by lia)⟩, fun i ↦
    isConstructible_of_iso (homologyShiftIso K n i (n + i) rfl).symm (h _)⟩

/-- A shift of the complex moves the bound in the support condition. -/
theorem supportLE_shift_iff {m n : ℤ} :
    AdicComplex.SupportLE (K⟦n⟧) m ↔ K.SupportLE (m + n) := by
  refine ⟨fun h i d hd ↦ ?_, fun h i d hd ↦ ?_⟩
  · have := h (i - n) d (by rwa [support_eq_of_iso (homologyShiftIso K n (i - n) i (by lia))])
    lia
  · have := h (n + i) d (by rwa [← support_eq_of_iso (homologyShiftIso K n i (n + i) rfl)])
    lia

/-- A constructible sheaf, placed in one degree, is a constructible complex. -/
theorem isConstructible_single {F : AdicSheaf ℓ X} (h : F.IsConstructible) (n : ℤ) :
    AdicComplex.IsConstructible ((Plus.singleFunctor _ n).obj F) := by
  refine ⟨⟨n, inferInstance⟩, fun i ↦ ?_⟩
  obtain rfl | hi := eq_or_ne i n
  · exact isConstructible_of_iso (homologySingleIso F i).symm h
  · exact isConstructible_of_isZero (isZero_homology_single F hi)

/-- For a sheaf placed in degree `n`, the support condition bounds the dimension of its support. -/
theorem supportLE_single_iff {F : AdicSheaf ℓ X} {m n : ℤ} :
    AdicComplex.SupportLE ((Plus.singleFunctor _ n).obj F) m ↔
      ∀ d : ℕ, d ≤ topologicalKrullDim F.support → d ≤ m - n := by
  refine ⟨fun h d hd ↦ h n d (by rwa [support_eq_of_iso (homologySingleIso F n)]),
    fun h i d hd ↦ ?_⟩
  obtain rfl | hi := eq_or_ne i n
  · exact h d (by rwa [← support_eq_of_iso (homologySingleIso F i)])
  · rw [support_eq_empty_iff.2 (isZero_homology_single F hi), topologicalKrullDim_of_isEmpty] at hd
    exact absurd hd (by simp)

/-- The cohomology sheaves of a complex vanish in the degrees excluded by the support condition. -/
theorem isZero_homology_of_supportLE {n : ℤ} (h : K.SupportLE n) {i : ℤ} (hi : n < i) :
    IsZero ((Plus.homologyFunctor _ i).obj K) := by
  by_contra h'
  have := (Set.nonempty_iff_ne_empty.2 fun h'' ↦ h' (support_eq_empty_iff.1 h'')).to_subtype
  have := h i 0 topologicalKrullDim_nonneg
  push_cast at this
  lia

/-- A complex that satisfies the support condition shifted by `n` lies in degrees at most `n`. -/
theorem isLE_of_supportLE {n : ℤ} (h : K.SupportLE n) : K.IsLE n :=
  (Plus.isLE_ι_obj_iff _ _).1 ((isLE_iff _ _).2 fun _ hi ↦ isZero_homology_of_supportLE h hi)

end Complex

end ComparisonTheorems.GeometricCanonicalBasis
