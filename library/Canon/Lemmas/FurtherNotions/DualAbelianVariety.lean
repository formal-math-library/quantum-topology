import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.TrivialOnReduced
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Existence

/-!
# The dual abelian variety in the category of varieties

`AlgebraicGeometry.IsDualAbelianVariety A B P` asks for the universal property of the dual abelian
variety among all schemes over the ground field. Milne's definition stays among varieties, that is
geometrically reduced separated schemes of finite type: `B` is a variety, `P` is an invertible
sheaf on `A × B` and the families `L` that it induces are parametrised by varieties. The families
are invertible sheaves whose restrictions to `A × t` lie in `Pic⁰` for the closed points `t` of the
parameter variety and whose restriction to `0 × T` is trivial; no trivialisation is chosen, and a
morphism is determined by an isomorphism of invertible sheaves.

This file writes that definition down, as `FurtherNotions.DualAbelianVariety.IsDual`, and proves that
the two agree over an algebraically closed field of characteristic zero. In particular a scheme
with the universal property among schemes is a variety.

## Main results

* `FurtherNotions.DualAbelianVariety.isFamily_iff`: over a variety the conditions on a family agree.
* `FurtherNotions.DualAbelianVariety.exists_isAbelianVariety`: a scheme with the universal property
  among schemes is an abelian variety.
* `FurtherNotions.DualAbelianVariety.isDual_iff`: the two definitions agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.Scheme.LineClass

noncomputable section

namespace FurtherNotions.DualAbelianVariety

variable {k : Type u} [Field k]

/-- The point of `T` with values in its residue field at `t`. -/
def residuePoint (T : Over (Spec (CommRingCat.of k))) (t : T.left) :
    Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
  Over.homMk (T.left.fromSpecResidueField t)

variable (A : Over (Spec (CommRingCat.of k))) [GrpObj A]

/-- The conditions of Milne's definition on a sheaf `L` on `A × T`: it is invertible, its
restriction to `A × t` lies in `Pic⁰(A_t)` for every closed point `t` of `T`, and its restriction
to `0 × T` is trivial. -/
structure IsFamily (T : Over (Spec (CommRingCat.of k))) (L : (A ⊗ T).left.Modules) : Prop where
  /-- The sheaf is invertible. -/
  isInvertible : L.IsInvertible
  /-- The restrictions to the fibres over closed points lie in `Pic⁰`. -/
  isPicZero : ∀ t : T.left, IsClosed ({t} : Set T.left) →
    IsPicZero A ((Scheme.Modules.pullback (A ◁ residuePoint T t).left).obj L)
  /-- The restriction to `0 × T` is trivial. -/
  trivial : Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] T).left).obj L ≅
    SheafOfModules.unit T.left.ringCatSheaf)

/-- Milne's definition of the dual abelian variety `B` of `A` with its Poincaré sheaf `P`: `B` is a
variety, `P` satisfies the conditions on a family, and for every variety `T` and every sheaf `L` on
`A × T` that satisfies them there is exactly one morphism `α : T ⟶ B` for which `(1 × α)^* P` is
isomorphic to `L`. -/
structure IsDual (B : Over (Spec (CommRingCat.of k))) (P : (A ⊗ B).left.Modules) : Prop where
  /-- The scheme `B` is a variety. -/
  isAlgebraicVariety : IsAlgebraicVariety B.hom
  /-- The Poincaré sheaf satisfies the conditions on a family. -/
  isFamily : IsFamily A B P
  /-- The universal property among varieties. -/
  universal : ∀ (T : Over (Spec (CommRingCat.of k))), IsAlgebraicVariety T.hom →
    ∀ L : (A ⊗ T).left.Modules, IsFamily A T L →
      ∃! α : T ⟶ B, Nonempty ((Scheme.Modules.pullback (A ◁ α).left).obj P ≅ L)

variable {A}

/-- The conditions on a family do not change along an isomorphism of sheaves. -/
theorem IsFamily.of_iso {T : Over (Spec (CommRingCat.of k))} {L L' : (A ⊗ T).left.Modules}
    (h : IsFamily A T L) (e : L ≅ L') : IsFamily A T L' where
  isInvertible := h.isInvertible.of_iso e
  isPicZero t ht := (h.isPicZero t ht).of_iso ((Scheme.Modules.pullback _).mapIso e)
  trivial := h.trivial.map fun z => ((Scheme.Modules.pullback _).mapIso e).symm ≪≫ z

/-- `Pic⁰` is stable under base change. -/
theorem isPicZero_pullback {T T' : Over (Spec (CommRingCat.of k))} {L : (A ⊗ T).left.Modules}
    (h : IsPicZero A L) (f : T' ⟶ T) :
    IsPicZero A ((Scheme.Modules.pullback (A ◁ f).left).obj L) := by
  let c := mk L h.1
  suffices e : along (μ[A] ▷ T') (along (A ◁ f) c) =
      along (fst A A ▷ T') (along (A ◁ f) c) * along (snd A A ▷ T') (along (A ◁ f) c) from
    ⟨h.1.pullback _, mk_eq_mk_iff.1 e⟩
  have h' : along (μ[A] ▷ T) c = along (fst A A ▷ T) c * along (snd A A ▷ T) c :=
    mk_eq_mk_iff.2 h.2
  have key := congrArg (along ((A ⊗ A) ◁ f)) h'
  rw [along_mul, along_along, along_along, along_along, whisker_exchange, whisker_exchange,
    whisker_exchange] at key
  rwa [along_along, along_along, along_along]

/-- A rational point of a separated scheme is closed. -/
theorem isClosed_rationalPoint {T : Over (Spec (CommRingCat.of k))} [IsSeparated T.hom]
    (s : 𝟙_ _ ⟶ T) : IsClosed ({s.left (IsLocalRing.closedPoint k)} : Set T.left) := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsClosedImmersion s.left := isClosedImmersion_of_comp_eq_id _ _ (Over.w s)
  convert s.left.isClosedEmbedding.isClosed_range using 1
  exact (Set.range_eq_singleton_iff.2 fun x => congrArg _ (Subsingleton.elim _ _)).symm

/-- A rational point factors through the point with values in the residue field. -/
theorem exists_comp_residuePoint {T : Over (Spec (CommRingCat.of k))} (s : 𝟙_ _ ⟶ T) :
    ∃ f, f ≫ residuePoint T (s.left (IsLocalRing.closedPoint k)) = s := by
  obtain ⟨g, hg⟩ : ∃ g, g ≫ T.left.fromSpecResidueField (s.left (IsLocalRing.closedPoint k)) =
      s.left := ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k T.left s.left⟩
  have hw : g ≫ T.left.fromSpecResidueField _ ≫ T.hom = (𝟙_ (Over _)).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) hg).trans (Over.w s))
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext hg⟩

/-- A geometrically reduced scheme over a field is reduced. -/
theorem isReduced_of_geometricallyReduced {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [GeometricallyReduced f] : IsReduced X :=
  GeometricallyReduced.geometrically_isReduced (𝟙 (Spec (CommRingCat.of k))) (𝟙 X) f .of_id_fst

/-- A finitely generated algebra over a field has finite dimension. -/
theorem exists_ringKrullDim_le {R : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ R)
    (hφ : φ.hom.FiniteType) : ∃ n : ℕ, ringKrullDim R ≤ n := by
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  refine ⟨n, (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- A non-empty scheme of finite type over a field has finite dimension. -/
theorem exists_topologicalKrullDim_eq {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty X] :
    ∃ g : ℕ, topologicalKrullDim X = g := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have h (i : 𝒰.I₀) : ∃ n : ℕ, topologicalKrullDim (𝒰.X i) ≤ n := by
    let R : CommRingCat.{u} := Γ(𝒰.X i, ⊤)
    let g : Spec R ⟶ Spec (CommRingCat.of k) := (𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ f
    obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g := ⟨Spec.preimage g, Spec.map_preimage g⟩
    have hg : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
    obtain ⟨n, hn⟩ := exists_ringKrullDim_le φ
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hg)
    refine ⟨n, ?_⟩
    rw [(𝒰.X i).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le hn
  choose n hn using h
  have : Fintype 𝒰.I₀ := Fintype.ofFinite _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, n i ≤ N :=
    ⟨∑ i, n i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  have hle : topologicalKrullDim X ≤ N :=
    topologicalKrullDim_le_of_isOpenEmbedding_cover (fun i => 𝒰.f i)
      (fun i => (𝒰.f i).isOpenEmbedding) (fun x => ⟨_, 𝒰.covers x⟩)
      fun i => (hn i).trans (by exact_mod_cast hN i)
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hge : 0 ≤ topologicalKrullDim X := Order.krullDim_nonneg
  generalize topologicalKrullDim X = d at hle hge
  lift d to ℕ∞ using ne_bot_of_le_ne_bot (by simp) hge
  lift d to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top N) (WithBot.coe_le_coe.1 hle)
  exact ⟨d, rfl⟩

/-- Over a variety the restriction of a family to `A × s` lies in `Pic⁰` for every rational
point `s`. -/
theorem IsFamily.isPicZero_point {T : Over (Spec (CommRingCat.of k))} [IsSeparated T.hom]
    {L : (A ⊗ T).left.Modules} (h : IsFamily A T L) (s : 𝟙_ _ ⟶ T) :
    IsPicZero A ((Scheme.Modules.pullback (A ◁ s).left).obj L) := by
  obtain ⟨f, hf⟩ := exists_comp_residuePoint s
  have e : (A ◁ f).left ≫ (A ◁ residuePoint T _).left = (A ◁ s).left := by
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, hf]
  exact (isPicZero_pullback (h.isPicZero _ (isClosed_rationalPoint s)) f).of_iso
    ((Scheme.Modules.pullbackComp _ _).app L ≪≫ (Scheme.Modules.pullbackCongr e).app L)

variable [IsAlgClosed k] [IsAbelianVariety A]

/-- Over a variety a family in Milne's sense satisfies the condition of `Pic⁰` over the whole
base, by the seesaw theorem. -/
theorem IsFamily.isPicZero_self {T : Over (Spec (CommRingCat.of k))} [IsSeparated T.hom]
    [IsReduced T.left] [LocallyOfFiniteType T.hom] {L : (A ⊗ T).left.Modules}
    (h : IsFamily A T L) : IsPicZero A L := by
  have := IsAbelianVariety.smooth A
  have : ConnectedSpace A.left := IsAbelianVariety.connectedSpace (A := A)
  have : IsIntegral (A ⊗ A).left := isIntegral_pullback_of_smooth A.hom A.hom
  have : IsProper (snd A A).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom A.hom)
      inferInstance
  have : IsProper (A ⊗ A).hom := by rw [← Over.w (snd A A)]; infer_instance
  let n := Scheme.LineClass.mk L h.isInvertible
  let d := along (μ[A] ▷ T) n / (along (fst A A ▷ T) n * along (snd A A ▷ T) n)
  suffices hd : d = 1 from ⟨h.isInvertible, mk_eq_mk_iff.1 (div_eq_one.1 hd)⟩
  have hn : along (sectionAlong η[A] T) n = 1 := mk_eq_one_iff.2 h.trivial
  refine eq_one_of_forall_rational_point (lift η[A] η[A]) d ?_ fun s => ?_
  · have hc : ∀ f : A ⊗ A ⟶ A, lift η[A] η[A] ≫ f = η[A] →
        lift (toUnit T ≫ lift η[A] η[A]) (𝟙 T) ≫ f ▷ T = sectionAlong η[A] T := fun f hf => by
      ext1
      · rw [sectionAlong, lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
          Category.assoc, hf]
      · simp [sectionAlong]
    have hμ : lift η[A] η[A] ≫ μ[A] = η[A] := by
      have : (η[A] : 𝟙_ _ ⟶ A) = 1 := by simp [Hom.one_def]
      rw [← Hom.mul_def, this, _root_.mul_one]
    simp only [d, along_div, along_mul, along_along, hc _ hμ, hc _ (lift_fst _ _),
      hc _ (lift_snd _ _), hn, _root_.mul_one, div_one]
  · have hs : along (μ[A] ▷ 𝟙_ _) (along (A ◁ s) n) = along (fst A A ▷ 𝟙_ _) (along (A ◁ s) n) *
        along (snd A A ▷ 𝟙_ _) (along (A ◁ s) n) :=
      mk_eq_mk_iff.2 (h.isPicZero_point s).2
    have hc : ∀ f : A ⊗ A ⟶ A, ((A ⊗ A) ◁ s) ≫ f ▷ T = f ▷ 𝟙_ _ ≫ A ◁ s := fun f =>
      whisker_exchange f s
    simp only [along_along] at hs
    simp only [d, along_div, along_mul, along_along, hc, hs, div_self']

/-- **The conditions on a family agree over a variety**: it is enough to test the closed points. -/
theorem isFamily_iff {T : Over (Spec (CommRingCat.of k))} [IsAlgebraicVariety T.hom]
    {L : (A ⊗ T).left.Modules} :
    IsFamily A T L ↔ L.IsInvertible ∧ HasPicZeroFibres L ∧
      Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] T).left).obj L ≅
        SheafOfModules.unit T.left.ringCatSheaf) := by
  refine ⟨fun h => ⟨h.isInvertible, fun K _ b s => ?_, h.trivial⟩,
    fun h => ⟨h.1, fun t _ => ?_, h.2.2⟩⟩
  · have : IsReduced T.left := isReduced_of_geometricallyReduced T.hom
    exact isPicZero_pullback h.isPicZero_self s
  · exact h.2.1 (T.left.residueField t) _ (residuePoint T t)

/-- Rigidified bundles over an abelian variety are isomorphic when their bundles are. -/
theorem isomorphic_iff {T : Over (Spec (CommRingCat.of k))} {L L' : RigidifiedLineBundle η[A] T} :
    L.Isomorphic L' ↔ Nonempty (L.bundle.1 ≅ L'.bundle.1) := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsIntegral A.left := IsAbelianVariety.isIntegral A
  exact ⟨fun ⟨e, _⟩ => ⟨e⟩, fun ⟨e⟩ =>
    RigidifiedLineBundle.isomorphic_of_iso (surjective_app_snd_of_isIntegral η[A]) e⟩

variable {B D : Over (Spec (CommRingCat.of k))} {P : RigidifiedLineBundle η[A] B}
  {Q : RigidifiedLineBundle η[A] D}

omit [IsAlgClosed k] in
/-- The universal property among schemes does not change along an isomorphism. -/
theorem isDualAbelianVariety_of_iso (h : IsDualAbelianVariety A D Q) (φ : B ≅ D)
    (e : (Q.pullback φ.hom).Isomorphic P) : IsDualAbelianVariety A B P where
  hasPicZeroFibres K _ b s := by
    obtain ⟨e, -⟩ := e
    exact (h.hasPicZeroFibres.pullback φ.hom K b s).of_iso ((Scheme.Modules.pullback _).mapIso e)
  universal T L hL := by
    obtain ⟨f, hf, huniq⟩ := h.universal T L hL
    have key (g : T ⟶ B) : (P.pullback g).Isomorphic (Q.pullback (g ≫ φ.hom)) :=
      (e.symm.pullback g).trans (Q.pullback_comp φ.hom g)
    refine ⟨f ≫ φ.inv, (key _).trans (by simpa using hf), fun g hg => ?_⟩
    rw [← huniq (g ≫ φ.hom) ((key g).symm.trans hg), Category.assoc, φ.hom_inv_id,
      Category.comp_id]

omit [IsAlgClosed k] in
/-- A family that induces the universal one, and is induced from itself by the identity only, is
universal. -/
theorem exists_iso_pullback (h : IsDualAbelianVariety A D Q) (hP : HasPicZeroFibres P.bundle.1)
    (g : D ⟶ B) (hg : (P.pullback g).Isomorphic Q)
    (huniq : ∀ f : B ⟶ B, (P.pullback f).Isomorphic P → f = 𝟙 B) :
    ∃ φ : B ≅ D, (Q.pullback φ.hom).Isomorphic P := by
  obtain ⟨f, hf, -⟩ := h.universal B P hP
  refine ⟨⟨f, g, huniq _ ?_, (h.universal D Q h.hasPicZeroFibres).unique ?_ Q.pullback_id⟩, hf⟩
  · exact (P.pullback_comp g f).symm.trans ((hg.pullback f).trans hf)
  · exact (Q.pullback_comp f g).symm.trans ((hf.pullback g).trans hg)

variable [CharZero k]

/-- **The scheme with the universal property among schemes is an abelian variety**, with the tensor
product of line bundles as its addition. -/
theorem exists_isAbelianVariety (h : IsDualAbelianVariety A B P) :
    ∃ _ : GrpObj B, IsAbelianVariety B ∧ P.IsTensorLaw := by
  have : Nonempty A.left := (IsAbelianVariety.connectedSpace (A := A)).toNonempty
  obtain ⟨g, hg⟩ := exists_topologicalKrullDim_eq A.hom
  obtain ⟨D, _, Q, hQ, hT, hD, -⟩ := exists_isDualAbelianVariety hg
  obtain ⟨f, hf, -⟩ := h.universal D Q hQ.hasPicZeroFibres
  obtain ⟨φ, he⟩ := exists_iso_pullback hQ h.hasPicZeroFibres f hf fun f' hf' =>
    (h.universal B P h.hasPicZeroFibres).unique hf' P.pullback_id
  let : GrpObj B := .ofIso φ.symm
  have : IsMonHom φ.hom := inferInstanceAs (IsMonHom φ.symm.inv)
  have : IsIso φ.hom.left := ((Over.forget _).mapIso φ).isIso_hom
  have sq : IsPullback φ.hom.left B.hom D.hom (𝟙 _) :=
    .of_horiz_isIso ⟨(Over.w φ.hom).trans (Category.comp_id _).symm⟩
  have : GeometricallyReduced B.hom := MorphismProperty.of_isPullback sq inferInstance
  have : IsProper B.hom := by rw [← Over.w φ.hom]; infer_instance
  have : ConnectedSpace D.left := IsAbelianVariety.connectedSpace (A := D)
  refine ⟨inferInstance, { connectedSpace := ?_ }, fun T a b => ?_⟩
  · let ψ : D.left ≃ₜ B.left := Scheme.homeoOfIso ((Over.forget _).mapIso φ.symm)
    exact ψ.surjective.connectedSpace ψ.continuous
  · -- both sides are inverse images of the corresponding sheaves for `D`
    have c (a : T ⟶ B) :
        Nonempty ((P.pullback a).bundle.1 ≅ (Q.pullback (a ≫ φ.hom)).bundle.1) :=
      isomorphic_iff.1 ((he.symm.pullback a).trans (Q.pullback_comp φ.hom a))
    obtain ⟨t⟩ := hT T (a ≫ φ.hom) (b ≫ φ.hom)
    obtain ⟨m⟩ := c (a * b)
    rw [MonObj.mul_comp] at m
    exact ⟨m ≪≫ t ≪≫ (Scheme.Modules.tensorMapIso (c a).some (c b).some).symm⟩

/-- **The two definitions of the dual abelian variety agree**: the universal property among all
schemes over `k` is the universal property of a variety among varieties. -/
theorem isDual_iff : IsDual A B P.bundle.1 ↔ IsDualAbelianVariety A B P := by
  have : Nonempty A.left := (IsAbelianVariety.connectedSpace (A := A)).toNonempty
  obtain ⟨g, hg⟩ := exists_topologicalKrullDim_eq A.hom
  obtain ⟨D, _, Q, hQ, -, hD, -⟩ := exists_isDualAbelianVariety hg
  have hDv : IsAlgebraicVariety D.hom := inferInstance
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.isAlgebraicVariety
    obtain ⟨f, ⟨e⟩, -⟩ := h.universal D hDv Q.bundle.1
      (isFamily_iff.2 ⟨Q.bundle.2, hQ.hasPicZeroFibres, ⟨Q.rigidification⟩⟩)
    obtain ⟨φ, hφ⟩ := exists_iso_pullback (P := P) hQ (isFamily_iff.1 h.isFamily).2.1 f
      (isomorphic_iff.2 ⟨e⟩) fun f' hf' => (h.universal B this P.bundle.1 h.isFamily).unique
        (isomorphic_iff.1 hf') (isomorphic_iff.1 P.pullback_id)
    exact isDualAbelianVariety_of_iso hQ φ hφ
  · obtain ⟨_, hB, -⟩ := exists_isAbelianVariety h
    have hBv : IsAlgebraicVariety B.hom := inferInstance
    refine ⟨hBv, isFamily_iff.2 ⟨P.bundle.2, h.hasPicZeroFibres, ⟨P.rigidification⟩⟩,
      fun T hT L hL => ?_⟩
    obtain ⟨hL₁, hL₂, ⟨z⟩⟩ := isFamily_iff.1 hL
    obtain ⟨α, hα, huniq⟩ := h.universal T ⟨⟨L, hL₁⟩, z⟩ hL₂
    exact ⟨α, isomorphic_iff.1 hα, fun β hβ => huniq β (isomorphic_iff.2 hβ)⟩

/-- A Poincaré sheaf in Milne's sense has a trivialisation along `0 × B` with which it has the
universal property among schemes. -/
theorem IsDual.exists_isDualAbelianVariety {L : (A ⊗ B).left.Modules} (h : IsDual A B L) :
    ∃ P : RigidifiedLineBundle η[A] B, P.bundle.1 = L ∧ IsDualAbelianVariety A B P :=
  h.isFamily.trivial.elim fun z =>
    ⟨⟨⟨L, h.isFamily.isInvertible⟩, z⟩, rfl, isDual_iff.1 h⟩

end FurtherNotions.DualAbelianVariety
