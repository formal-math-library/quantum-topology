/-
The canonical algebra as the algebra of internal endomorphisms of the unit object.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.Links.TensorCategory.CanonicalAlgebra
import Canon.Lemmas.Links.TensorCategory.ExternalEvaluation

/-!
# The canonical algebra as an algebra of internal endomorphisms

Let `T : A × A ⥤ A ⊠ A` be the external product of a braided fusion category `A` with itself, and
let `Φ : A ⊠ A ⥤ A` be the monoidal functor that extends the tensor product of `A`.

* `Published.TensorCategory.CanonicalAlgebra.exists_isUnitEnd`: the canonical algebra is the algebra
  of internal endomorphisms of the unit object of `A`, for the action of `A ⊠ A` on `A` along `Φ`.
* `Published.TensorCategory.CanonicalAlgebra.existsUnique_iso_coendAlgebra`: its image under `Φ` is
  the coend algebra of `A`.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.CanonicalAlgebra Checks.InternalEnd
open scoped MonObj

namespace Published.TensorCategory.CanonicalAlgebra

universe v

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [IsFusion k A]
  {P : Type*} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {T : A × A ⥤ P} [T.Monoidal]

/-- Every map from an external product `V ⊠ W` to the canonical algebra comes from a map
`V ⟶ W*`. -/
theorem exists_eq_map_comp (F : CanonicalAlgebra k T) (V W : A) [HasRightDual W]
    (g : T.obj (V, W) ⟶ F.X) :
    ∃ a : V ⟶ Wᘁ, g = T.map (Prod.mkHom a (𝟙 W)) ≫ F.ι W := by
  have := SimpleClass.finite_of_isFiniteAbelian k A
  have := Fintype.ofFinite (SimpleClass A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  have hE := F.isDeligneProduct.isBilinear
  obtain ⟨π, h₁, -⟩ := F.exists_projection (isSplitSemisimple_out k (C := A) inferInstance)
    fun s => s.outᘁ
  have key : ∀ (s : SimpleClass A) (t : T.obj (V, W) ⟶ T.obj (s.outᘁ, s.out)),
      ∃ a : V ⟶ Wᘁ, t ≫ F.ι s.out = emap T a (𝟙 W) ≫ F.ι W := fun s t => by
    refine FurtherTheory.RTDefect.pair_hom_induction F.isDeligneProduct
      (motive := fun t => ∃ a : V ⟶ Wᘁ, t ≫ F.ι s.out = emap T a (𝟙 W) ≫ F.ι W)
      ⟨0, ?_⟩ (fun f => ⟨f.1 ≫ rightAdjointMate f.2, ?_⟩) (fun φ ψ => ?_) t
    · rw [emap_zero_left hE, zero_comp, zero_comp]
    · have h : T.map f = emap T f.1 (𝟙 W) ≫ emap T (𝟙 s.outᘁ) f.2 := by
        rw [emap_comp, Category.comp_id, Category.id_comp]
        rfl
      have hd : emap T (rightAdjointMate f.2) (𝟙 W) ≫ F.ι W =
          emap T (𝟙 (s.outᘁ : A)) f.2 ≫ F.ι s.out := F.dinatural W s.out f.2
      rw [h, Category.assoc, ← hd, emap_comp_assoc, Category.comp_id]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [Preadditive.add_comp, ha, hb, emap_add_left hE, Preadditive.add_comp]⟩
  choose a ha using fun s => key s (g ≫ π s)
  refine ⟨∑ s, a s, ?_⟩
  change _ = emap T (∑ s, a s) (𝟙 W) ≫ F.ι W
  rw [emap_sum_left hE, Preadditive.sum_comp, ← Category.comp_id g, ← h₁, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun s _ => (Category.assoc _ _ _).symm.trans (ha s)

/-- The evaluations of the objects `V* ⊗ V` make a map of algebras from the image of the canonical
algebra to the unit object. -/
theorem exists_counit (F : CanonicalAlgebra k T) {Φ : P ⥤ A} [Φ.Monoidal] [Φ.Additive]
    (e : T ⋙ Φ ≅ tensor A) [NatTrans.IsMonoidal e.hom] :
    ∃ c : Φ.obj F.X ⟶ 𝟙_ A, (∀ (V V' : A) [ExactPairing V V'], F.mapLeg e V V' ≫ c = ε_ V V') ∧
      Functor.LaxMonoidal.ε Φ ≫ Φ.map η[F.X] ≫ c = 𝟙 _ ∧
      Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ A)).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := SimpleClass.finite_of_isFiniteAbelian k A
  have := Fintype.ofFinite (SimpleClass A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  obtain ⟨c, hc, -⟩ := F.existsUnique_mapLeg_comp (isBilinear_tensor k A) e
    (g := fun V _ => ε_ V (Vᘁ : A)) fun V W _ _ f => by
      simpa [tensorHom_id, id_tensorHom] using rightAdjointMate_comp_evaluation f
  have hleg (V V' : A) [ExactPairing V V'] : F.mapLeg e V V' ≫ c = ε_ V V' := @hc V ⟨V'⟩
  refine ⟨c, fun V V' _ => hleg V V', ?_, ?_⟩
  · have h₁ := F.ε_comp_map_one e
    rw [reassoc_of% h₁, hleg]
    change (λ_ (𝟙_ A)).inv ≫ (ρ_ (𝟙_ A)).hom = 𝟙 _
    rw [← unitors_equal, Iso.inv_hom_id]
  · obtain ⟨π, hπ, -⟩ := F.exists_map_projection (fun s : SimpleClass A => s.outᘁ) e
      (isSplitSemisimple_out k (C := A) inferInstance)
    refine hom_ext_of_sum (sum_tensorHom_comp hπ hπ) fun ⟨s, t⟩ => ?_
    have h₁ := F.mapLeg_mul e s.out (s.outᘁ) t.out (t.outᘁ)
    have h₂ := coendBraid_evaluation s.out (s.outᘁ) t.out (t.outᘁ)
    rw [← tensorμ_comp_braiding, Category.assoc, ← tensorHom_id] at h₂
    dsimp only
    rw [reassoc_of% h₁, hleg, tensorHom_comp_tensorHom_assoc, hleg, hleg, ← h₂]
    rfl

/-- **The canonical algebra is the algebra of internal endomorphisms of the unit object** of `A`,
for the action of `A ⊠ A` on `A` along the functor `Φ` that extends the tensor product: the map
`Φ F ⟶ 𝟙` is the evaluation on each object `V* ⊗ V`. -/
theorem exists_isUnitEnd (F : CanonicalAlgebra k T) {Φ : P ⥤ A} [Φ.Monoidal] [Φ.Additive]
    (e : T ⋙ Φ ≅ tensor A) [NatTrans.IsMonoidal e.hom] :
    ∃ ev : Φ.obj F.X ⟶ 𝟙_ A, IsUnitEnd Φ F.X ev ∧
      ∀ (V : A) [HasRightDual V], Φ.map (F.ι V) ≫ ev = e.hom.app (Vᘁ, V) ≫ ε_ V (Vᘁ : A) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  obtain ⟨ev, hleg, hone, hmul⟩ := F.exists_counit e
  have hev (V : A) [HasRightDual V] :
      Φ.map (F.ι V) ≫ ev = e.hom.app (Vᘁ, V) ≫ ε_ V (Vᘁ : A) := by
    rw [← hleg, mapLeg, Category.assoc, e.hom_inv_id_app_assoc]
  have ext₁ : ∀ (V W : A) (f g : T.obj (V, W) ⟶ F.X), Φ.map f ≫ ev = Φ.map g ≫ ev → f = g :=
    fun V W f g h => by
    obtain ⟨a, rfl⟩ := F.exists_eq_map_comp V W f
    obtain ⟨b, rfl⟩ := F.exists_eq_map_comp V W g
    rw [map_comp_evaluation e (hev W), map_comp_evaluation e (hev W), cancel_epi] at h
    rw [eq_of_whiskerRight_evaluation h]
  refine ⟨ev, ⟨fun {p} f => ?_, ?_, ?_⟩, hev⟩
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨s⟩⟩ := F.isDeligneProduct.exists_biproduct p
    obtain ⟨u, w, huw⟩ : ∃ (u : ∀ j, p ⟶ T.obj (X j, Y j)) (w : ∀ j, T.obj (X j, Y j) ⟶ p),
        ∑ j, u j ≫ w j = 𝟙 p := by
      refine ⟨fun j => s.inv ≫ b.π j, fun j => b.ι j ≫ s.hom, ?_⟩
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc, ← Preadditive.sum_comp]
      rw [IsBilimit.total hb, Category.comp_id, s.inv_hom_id]
    have hg : ∀ j, ∃ g : T.obj (X j, Y j) ⟶ F.X, Φ.map g ≫ ev = Φ.map (w j) ≫ f := fun j => by
      obtain ⟨a, ha⟩ := exists_whiskerRight_evaluation (V' := ((Y j)ᘁ : A))
        (e.inv.app (X j, Y j) ≫ Φ.map (w j) ≫ f)
      refine ⟨T.map (Prod.mkHom a (𝟙 (Y j))) ≫ F.ι (Y j), ?_⟩
      rw [map_comp_evaluation e (hev (Y j)), ha]
      exact e.hom_inv_id_app_assoc _ _
    choose g hg using hg
    have hf : Φ.map (∑ j, u j ≫ g j) ≫ ev = f := by
      simp only [Φ.map_sum, Φ.map_comp, Preadditive.sum_comp, Category.assoc, hg]
      simp only [← Category.assoc, ← Φ.map_comp, ← Preadditive.sum_comp, ← Φ.map_sum]
      rw [huw, Φ.map_id, Category.id_comp]
    have hw : ∀ (j : Fin n) (g : p ⟶ F.X), Φ.map (w j ≫ g) ≫ ev = Φ.map (w j) ≫ Φ.map g ≫ ev :=
      fun j g => by rw [Φ.map_comp, Category.assoc]
    exact ⟨_, hf, fun g' hg' => hom_ext_of_sum huw fun j => ext₁ _ _ _ _
      ((hw j g').trans ((congrArg (Φ.map (w j) ≫ ·) (hg'.trans hf.symm)).trans (hw j _).symm))⟩
  · rw [← cancel_epi (Functor.LaxMonoidal.μ Φ F.X F.X), hmul, Functor.Monoidal.μ_δ_assoc]
  · rw [← cancel_epi (Functor.LaxMonoidal.ε Φ), hone, Functor.Monoidal.ε_η]

/-- The canonical algebra is isomorphic to the algebra of internal endomorphisms of the unit object
of `A`. -/
theorem nonempty_iso_unitEnd (F : CanonicalAlgebra k T) {Φ : P ⥤ A} [Φ.Monoidal] [Φ.Additive]
    [Φ.IsLeftAdjoint] (e : T ⋙ Φ ≅ tensor A) [NatTrans.IsMonoidal e.hom] :
    Nonempty (F.toMon ≅ unitEnd Φ) := by
  obtain ⟨ev, h, -⟩ := F.exists_isUnitEnd e
  obtain ⟨ev', h'⟩ := Checks.InternalEnd.exists_isUnitEnd Φ
  obtain ⟨i, -⟩ := exists_iso_of_isUnitEnd h h'
  exact ⟨i⟩

/-- The image of the canonical algebra under the functor `Φ` that extends the tensor product is the
coend algebra `∫ V* ⊗ V` of `A`. -/
theorem existsUnique_iso_coendAlgebra (F : CanonicalAlgebra k T)
    (B : BraidedCategory.CoendAlgebra A) {Φ : P ⥤ A} [Φ.Monoidal] [Φ.Additive]
    (e : T ⋙ Φ ≅ tensor A) [NatTrans.IsMonoidal e.hom] :
    ∃! i : B.toMon ≅ Φ.mapMon.obj F.toMon, ∀ (V : A) [HasRightDual V],
      B.ι V ≫ i.hom.hom = e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have hE := isBilinear_tensor k A
  obtain ⟨f, hf, hff⟩ := B.universal (Φ.obj F.X) (fun V _ => F.mapLeg e V (Vᘁ : A))
    fun V W _ _ f => by
      simpa [tensorHom_id, id_tensorHom] using F.mapLeg_dinatural e V W f
  obtain ⟨g, hg, -⟩ := F.existsUnique_mapLeg_comp hE e (g := fun V _ => B.ι V)
    fun V W _ _ f => by
      simpa [tensorHom_id, id_tensorHom] using B.dinatural V W f
  have hfg : f ≫ g = 𝟙 B.X := (B.universal B.X (fun V _ => B.ι V) B.dinatural).unique
    (fun V _ => by rw [← Category.assoc, hf, hg]) fun V _ => Category.comp_id _
  have hgf : g ≫ f = 𝟙 (Φ.obj F.X) := (F.existsUnique_mapLeg_comp hE e
    (F.mapLeg_dinatural e)).unique (fun V _ => by rw [← Category.assoc, hg, hf])
      fun V _ => Category.comp_id _
  have hone : B.one ≫ f = Functor.LaxMonoidal.ε Φ ≫ Φ.map η[F.X] := by
    rw [F.ε_comp_map_one e, B.one_eq, Category.assoc, hf]
    rfl
  have hmul : B.mul ≫ f = (f ⊗ₘ f) ≫ Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] :=
    B.tensor_ext fun V W _ _ => by
      have hVW : @B.ι (V ⊗ W) hasRightDualTensor ≫ f = F.mapLeg e (V ⊗ W) ((Wᘁ : A) ⊗ Vᘁ) :=
        @hf (V ⊗ W) hasRightDualTensor
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (B.mul_ι V W)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hVW).trans ?_)))
      rw [tensorHom_comp_tensorHom_assoc, hf, hf, F.mapLeg_mul, ← tensorμ_comp_braiding,
        ← tensorHom_id]
      exact Category.assoc _ _ _
  refine ⟨Mon.mkIso ⟨f, g, hfg, hgf⟩ hone hmul, hf, fun i hi => ?_⟩
  ext1
  ext1
  exact hff _ hi

end Published.TensorCategory.CanonicalAlgebra
