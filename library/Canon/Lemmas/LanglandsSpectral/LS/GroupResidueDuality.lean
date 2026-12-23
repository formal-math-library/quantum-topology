import Canon.Lemmas.LanglandsSpectral.LS.ConstantScalarsSections
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.FieldExtension
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.PairingRepresentation

/-!
# Residue duality under maps of groups

Let a torsor with connection of `Spec H'` map to one of `Spec H` on `X × S` along a map of Hopf
algebras, compatibly with the connections.  Restriction of sections and of one-forms then commutes
with the derivatives, and residue pairings with one identification of the differentials and one
residue take at the restrictions of a horizontal section and of a form their value at the section
and the form.

## Main definitions

* `LanglandsSpectral.TorsorMapAlong.pullback`, `LanglandsSpectral.TorsorMapAlong.IsCompatible`.
* `LanglandsSpectral.TorsorMapAlong.formsRestrict`: the restriction of one-forms.

## Main results

* `LanglandsSpectral.TorsorMapAlong.formsRestrict_derivative`.
* `LanglandsSpectral.TorsorMapAlong.apply_formsRestrict`.
* `LanglandsSpectral.isFormsMap_unique`, `LanglandsSpectral.residue_unique`.
* `LanglandsSpectral.IsResidueDuality.apply_formsRestrict`: over a field, with one residue on the
  curve.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral.TorsorMapAlong

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Pullback

variable {Y Y' : Over (Spec (CommRingCat.of k))}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (w : TorsorMapAlong π P' P) (f : Y' ⟶ Y)

/-- The inverse image of a map of torsors along a map of groups. -/
def pullback : TorsorMapAlong π (P'.pullback f) (P.pullback f) where
  hom := (P.isPullback_pullbackFst f).lift (P'.pullbackFst f ≫ w.hom) (P'.pullback f).proj
    (by rw [Category.assoc, w.hom_proj, P'.pullbackFst_proj])
  hom_proj := IsPullback.lift_snd _ _ _ _
  act_hom := by
    apply (P.isPullback_pullbackFst f).hom_ext
    · simp only [Category.assoc, IsPullback.lift_fst, P.act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, P'.act_pullbackFst_assoc, w.act_hom]
      simp
    · simp only [Category.assoc, IsPullback.lift_snd, (P.pullback f).act_proj,
        (P'.pullback f).act_proj, lift_fst_assoc]

/-- The inverse image commutes with the projections. -/
theorem pullback_hom_pullbackFst :
    (MapOver.ofPullback P' f).hom ≫ w.hom =
      (w.pullback f).hom ≫ (MapOver.ofPullback P f).hom :=
  (IsPullback.lift_fst _ _ _ _).symm

end Pullback

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (w : TorsorMapAlong π P' P)

/-- A map of torsors along a map of groups is compatible with connections if it carries one
transport to the other. -/
def IsCompatible (c' : P'.ConnectionAlongFst) (c : P.ConnectionAlongFst) : Prop :=
  c'.transport.hom ≫ w.hom = (w.pullback (firstFst X ▷ S)).hom ≫ c.transport.hom

/-- It carries the restriction to the diagonal to that of the target. -/
theorem onDiagonal_comp :
    (onDiagonal P').hom ≫ (w.pullback (firstFst X ▷ S)).hom = w.hom ≫ (onDiagonal P).hom := by
  apply (P.isPullback_pullbackFst (firstFst X ▷ S)).hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg ((onDiagonal P').hom ≫ ·)
      (w.pullback_hom_pullbackFst _).symm).trans ?_)
    exact ((reassoc_of% (onDiagonal_ofPullback P')) w.hom).trans
      ((Category.comp_id _).symm.trans ((congrArg (w.hom ≫ ·)
        (onDiagonal_ofPullback P).symm).trans (Category.assoc _ _ _).symm))
  · rw [Category.assoc, (w.pullback _).hom_proj, (onDiagonal P').isPullback.w, Category.assoc,
      (onDiagonal P).isPullback.w, reassoc_of% w.hom_proj]

/-- The restriction of one-forms. -/
def formsRestrict (V : FDComod.{u, u} k H) :
    formsModule P V ⟶ formsModule P' (restrictRep π V) :=
  kernel.map _ _
    ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
      ((w.pullback (firstFst X ▷ S)).bundleRestrict V))
    ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
      ((Scheme.Modules.pushforward (firstDiag X ▷ S).left).map (w.bundleRestrict V)))
    (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ ((w.pullback (firstFst X ▷ S)).bundleRestrict_comparison w
        (onDiagonal P') (onDiagonal P) w.onDiagonal_comp V).symm)

/-- Restriction of one-forms on the neighbourhood. -/
theorem formValue_formsRestrict (V : FDComod.{u, u} k H) {U : (X ⊗ S).left.Opens}
    (m : Γ(formsModule P V, U)) :
    formValue (restrictRep π V) ((w.formsRestrict V).app U m) =
      ((w.pullback (firstFst X ▷ S)).bundleRestrict V).app _ (formValue V m) := by
  have h : w.formsRestrict V ≫ kernel.ι ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
      (bundleComparison (onDiagonal P') (restrictRep π V))) =
      kernel.ι ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
        (bundleComparison (onDiagonal P) V)) ≫ (Scheme.Modules.pushforward
          (firstFst X ▷ S).left).map ((w.pullback (firstFst X ▷ S)).bundleRestrict V) :=
    kernel.lift_ι _ _ _
  exact ConcreteCategory.congr_hom (congrArg (fun a => Scheme.Modules.Hom.app a U) h) m

omit [IsSeparated X.hom] in
/-- Restriction commutes with inverse images. -/
theorem pullSection_bundleRestrict {Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ X ⊗ S}
    {Q' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y'}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    (v : TorsorMapAlong π Q' Q) (m' : MapOver f Q' P') (m : MapOver f Q P)
    (h : m'.hom ≫ w.hom = v.hom ≫ m.hom) (V : FDComod.{u, u} k H) {U : (X ⊗ S).left.Opens}
    (s : Γ(P.associatedBundle V, U)) :
    pullSection m' (restrictRep π V) ((w.bundleRestrict V).app U s) =
      (v.bundleRestrict V).app _ (pullSection m V s) :=
  ConcreteCategory.congr_hom (congrArg (fun a => Scheme.Modules.Hom.app a U)
    (w.bundleRestrict_comparison v m' m h V)) s

variable {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}

/-- **Restriction commutes with the derivative.** -/
theorem formsRestrict_derivative (hc : w.IsCompatible c' c) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H) (U : (X ⊗ S).left.Opens)
    (s : Γ(P.associatedBundle V, U)) :
    (w.formsRestrict V).app U (c.derivativeApp sA V U s) =
      c'.derivativeApp sA (restrictRep π V) U ((w.bundleRestrict V).app U s) := by
  apply formValue_injective (restrictRep π V) U
  rw [formValue_formsRestrict, formValue_derivativeApp, formValue_derivativeApp, map_sub,
    transportSection, transportSection,
    w.pullSection_bundleRestrict _ _ _ hc,
    w.pullSection_bundleRestrict _ _ _ (w.pullback_hom_pullbackFst _)]
  exact congrArg (· - _) (ConcreteCategory.congr_hom
    (((w.pullback (firstFst X ▷ S)).bundleRestrict V).mapPresheaf.naturality
      (homOfLE (preimage_firstSnd_whisker U)).op) (pullSection c.transport V s))

/-- A horizontal section restricts to a horizontal section. -/
theorem bundleRestrict_mem_ker (hc : w.IsCompatible c' c) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H) {U : (X ⊗ S).left.Opens}
    {s : ((scalars (X := X) sA).obj (P.associatedBundle V)).obj.obj (op U)}
    (hs : s ∈ LinearMap.ker ((c.derivative sA V).hom.app (op U)).hom) :
    (((scalars (X := X) sA).map (w.bundleRestrict V)).hom.app (op U)).hom s ∈
      LinearMap.ker ((c'.derivative sA (restrictRep π V)).hom.app (op U)).hom :=
  (w.formsRestrict_derivative hc sA V U s).symm.trans
    ((congrArg ((w.formsRestrict V).app U) hs).trans (map_zero _))

/-- Restriction sends relations among one-forms to relations. -/
theorem map_chartRelations_le (hc : w.IsCompatible c' c) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H) (U₀ U₁ : (X ⊗ S).left.Opens) :
    (c.chartRelations sA V U₀ U₁).map
        (((scalars (X := X) sA).map (w.formsRestrict V)).hom.app (op (U₀ ⊓ U₁))).hom ≤
      c'.chartRelations sA (restrictRep π V) U₀ U₁ := by
  rw [chartRelations, Submodule.map_sup, Submodule.map_sup]
  refine sup_le_sup (sup_le_sup ?_ ?_) ?_
  all_goals rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  · exact ⟨_, (ConcreteCategory.congr_hom (((scalars (X := X) sA).map
      (w.formsRestrict V)).hom.naturality (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op) x).symm⟩
  · exact ⟨_, (ConcreteCategory.congr_hom (((scalars (X := X) sA).map
      (w.formsRestrict V)).hom.naturality (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op) x).symm⟩
  · exact ⟨_, (w.formsRestrict_derivative hc sA V (U₀ ⊓ U₁) x).symm⟩

variable {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- Restriction keeps the pairing with one-forms. -/
theorem formPairing_formsRestrict (U : (X ⊗ S).left.Opens) (s' : Γ(P.associatedBundle V', U))
    (m : Γ(formsModule P V, U)) :
    formPairing (V := restrictRep π V) (V' := restrictRep π V') B (pairTensor_restrictRep π hB) U
        ((w.bundleRestrict V').app U s') ((w.formsRestrict V).app U m) =
      formPairing B hB U s' m := by
  refine (congrArg₂ (fun a b => (P'.pullback (firstFst X ▷ S)).bundlePairing
    (V := restrictRep π V) (V' := restrictRep π V') B (pairTensor_restrictRep π hB) _ a b)
      (w.pullSection_bundleRestrict (w.pullback _) _ _ (w.pullback_hom_pullbackFst _) V' s')
      (w.formValue_formsRestrict V m)).trans ?_
  exact (w.pullback (firstFst X ▷ S)).bundlePairing_bundleRestrict B hB _ _ _

variable {A : CommRingCat.{u}} {sA : S.left ⟶ Spec A} {U₀ U₁ : (X ⊗ S).left.Opens}
  [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
  {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
  {e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
    (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
      c.chartRelations sA V U₀ U₁)}
  {e' : LinearMap.ker ((c'.derivative sA (restrictRep π V')).hom.app (op ⊤)).hom ≃ₗ[A]
    Module.Dual A
      (((scalars (X := X) sA).obj (formsModule P' (restrictRep π V))).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c'.chartRelations sA (restrictRep π V) U₀ U₁)}

/-- **The residue duality is natural in the group**: at the restrictions of a horizontal section
and of a form it has its value at the section and the form. -/
theorem apply_formsRestrict (he : IsResiduePairing c B hB sA θ ρ e)
    (he' : IsResiduePairing (V := restrictRep π V) (V' := restrictRep π V') c' B
      (pairTensor_restrictRep π hB) sA θ ρ e') (hθ : IsFormsMap θ)
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA (restrictRep π V')).hom.app (op ⊤)).hom)
    (hs : (((scalars (X := X) sA).map (w.bundleRestrict V')).hom.app (op ⊤)).hom s.1 = s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁))) :
    e' s' (Submodule.Quotient.mk
        ((((scalars (X := X) sA).map (w.formsRestrict V)).hom.app (op (U₀ ⊓ U₁))).hom m)) =
      e s (Submodule.Quotient.mk m) := by
  let σ : Γ(P.associatedBundle V', ⊤) := ofConstantScalars s.1
  let σ' : Γ(P'.associatedBundle (restrictRep π V'), ⊤) := ofConstantScalars s'.1
  let μ : Γ(formsModule P V, U₀ ⊓ U₁) := ofConstantScalars m
  obtain ⟨χ, hχ⟩ := hθ.exists_pairingMap B hB (V := V)
    ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ)
  have hres : (w.bundleRestrict V').app (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ) =
      (P'.associatedBundle (restrictRep π V')).presheaf.map
        (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op σ' :=
    (ConcreteCategory.congr_hom ((w.bundleRestrict V').mapPresheaf.naturality
      (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op) σ).trans
        (congrArg (fun t : Γ(P'.associatedBundle (restrictRep π V'), ⊤) =>
          (P'.associatedBundle (restrictRep π V')).presheaf.map
            (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op t) hs)
  refine (he' s' _ (χ μ) ?_).trans (he s m (χ μ) (hχ μ)).symm
  rw [hχ μ, ← formPairing_formsRestrict w B hB, hres]
  rfl

end LanglandsSpectral.TorsorMapAlong

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- Two identifications of differentials with functions on the neighbourhood agree. -/
theorem isFormsMap_unique {A : Type u} [CommRing A] {W : (X ⊗ S).left.Opens}
    [Algebra A Γ((X ⊗ S).left, W)] {θ θ' : Ω[Γ((X ⊗ S).left, W)⁄A] →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W)}
    (hθ : IsFormsMap θ) (hθ' : IsFormsMap θ') : θ = θ' := by
  refine AddMonoidHom.ext fun ω => ?_
  induction (span_range_derivation A Γ((X ⊗ S).left, W) ▸ Submodule.mem_top :
    ω ∈ Submodule.span Γ((X ⊗ S).left, W) (Set.range (D A Γ((X ⊗ S).left, W))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [hθ.D_eq, hθ'.D_eq]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [hθ.smul_eq, hθ'.smul_eq, hx]

omit [IsSeparated X.hom] in
/-- Two residues over a field with the same values on the functions of the curve agree. -/
theorem residue_unique {K : Type u} [Field K] [Algebra k K] {U₀ U₁ : X.left.Opens}
    (hU : IsAffineOpen (U₀ ⊓ U₁)) :
    let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let π := (CartesianMonoidalCategory.fst X T).left
    letI := (CurveBridge.constants (CartesianMonoidalCategory.snd X T).left
      (π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁)).toAlgebra
    ∀ (F : Γ(X.left, U₀ ⊓ U₁) → Γ(X.left, U₀ ⊓ U₁) → k)
      (ρ ρ' : Ω[Γ((X ⊗ T).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁)⁄K] →ₗ[K] K),
      (∀ a b, ρ ((show Γ((X ⊗ T).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) from π.app (U₀ ⊓ U₁) a) •
        D K Γ((X ⊗ T).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) (π.app (U₀ ⊓ U₁) b)) =
          algebraMap k K (F a b)) →
      (∀ a b, ρ' ((show Γ((X ⊗ T).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) from π.app (U₀ ⊓ U₁) a) •
        D K Γ((X ⊗ T).left, π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁) (π.app (U₀ ⊓ U₁) b)) =
          algebraMap k K (F a b)) → ρ = ρ' := by
  intro T π F ρ ρ' hρ hρ'
  let f := (CartesianMonoidalCategory.snd X T).left
  let W := π ⁻¹ᵁ U₀ ⊓ π ⁻¹ᵁ U₁
  let _ := (CurveBridge.constants f W).toAlgebra
  let _ := DerivedGeometry.sectionsAlgebra X (U₀ ⊓ U₁)
  let _ : Algebra Γ(X.left, U₀ ⊓ U₁) Γ((X ⊗ T).left, W) :=
    preimageAlgebra (Y := Over.mk f) π (U₀ ⊓ U₁)
  let _ : Algebra k Γ((X ⊗ T).left, W) := groundAlgebra k (Over.mk f) W
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  have : IsScalarTower k K Γ((X ⊗ T).left, W) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Γ(X.left, U₀ ⊓ U₁) Γ((X ⊗ T).left, W) :=
    isScalarTower_preimage (Y := Over.mk f) π hπ (U₀ ⊓ U₁)
  have hP : Algebra.IsPushout k K Γ(X.left, U₀ ⊓ U₁) Γ((X ⊗ T).left, W) :=
    isPushout_sections (Y := Over.mk f) π hπ hU
  refine LinearMap.ext fun ω => ?_
  have hb : ∀ (a : Γ(X.left, U₀ ⊓ U₁)) b,
      ρ ((show Γ((X ⊗ T).left, W) from π.app _ a) • D K Γ((X ⊗ T).left, W) b) =
        ρ' ((show Γ((X ⊗ T).left, W) from π.app _ a) • D K Γ((X ⊗ T).left, W) b) := fun a b => by
    refine hP.out.inductionOn b _ ?_ (fun m => (hρ a m).trans (hρ' a m).symm)
      (fun r n hn => ?_) (fun n m hn hm => ?_)
    · rw [map_zero]
      exact ((congrArg ρ (smul_zero _)).trans (map_zero ρ)).trans
        ((congrArg ρ' (smul_zero _)).trans (map_zero ρ')).symm
    rotate_left
    · rw [map_add]
      exact ((congrArg ρ (smul_add _ _ _)).trans (map_add ρ _ _)).trans
        ((congrArg₂ (· + ·) hn hm).trans
          ((congrArg ρ' (smul_add _ _ _)).trans (map_add ρ' _ _)).symm)
    rw [Derivation.map_smul]
    exact ((congrArg ρ (smul_comm _ r _)).trans (ρ.map_smul r _)).trans
      ((congrArg (r • ·) hn).trans ((congrArg ρ' (smul_comm _ r _)).trans (ρ'.map_smul r _)).symm)
  have hab : ∀ a b, ρ (a • D K Γ((X ⊗ T).left, W) b) = ρ' (a • D K Γ((X ⊗ T).left, W) b) :=
    fun a b => hP.out.inductionOn a _ (by simp) (fun m => hb m b)
      (fun r n hn => by simp only [smul_assoc, map_smul, hn])
      (fun n m hn hm => by simp only [add_smul, map_add, hn, hm])
  suffices ∀ a : Γ((X ⊗ T).left, W), ρ (a • ω) = ρ' (a • ω) by simpa using this 1
  induction (span_range_derivation K Γ((X ⊗ T).left, W) ▸ Submodule.mem_top :
    ω ∈ Submodule.span Γ((X ⊗ T).left, W) (Set.range (D K Γ((X ⊗ T).left, W))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact fun a => hab a b
  | zero => simp
  | add x y _ _ hx hy => exact fun a => by simp only [smul_add, map_add, hx, hy]
  | smul c x _ hx => exact fun a => by rw [smul_smul]; exact hx _

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} (C : Picard.TwoChartCover X.hom) {V V' : FDComod.{u, u} k H}
  (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- **Residue dualities over a field with one residue on the curve agree along maps of groups.** -/
theorem IsResidueDuality.apply_formsRestrict {K : Type u} [Field K] [Algebra k K]
    {sA : S.left ⟶ Spec (CommRingCat.of K)} (hS : IsSpecBase K S sA)
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (w : TorsorMapAlong π P' P) {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA)
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (hU : IsAffineOpen (C.U₀ ⊓ C.U₁)) {e e'}
    (he : IsResidueDuality C B hB (sA := sA) c f F e)
    (he' : IsResidueDuality (V := restrictRep π V) (V' := restrictRep π V') C B
      (pairTensor_restrictRep π hB) (sA := sA) c' f F e')
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA (restrictRep π V')).hom.app (op ⊤)).hom)
    (hs : (((scalars (X := X) sA).map (w.bundleRestrict V')).hom.app (op ⊤)).hom s.1 = s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))) :
    e' s' (Submodule.Quotient.mk
        ((((scalars (X := X) sA).map (w.formsRestrict V)).hom.app
          (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
            (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))).hom m)) =
      e s (Submodule.Quotient.mk m) := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  rw [Category.comp_id] at hf
  subst hf
  obtain ⟨θ, ρ, hθ, hρ, he⟩ := he
  obtain ⟨θ', ρ', hθ', hρ', he'⟩ := he'
  let _ := (baseScalars (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
      ((CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁)).toAlgebra
  obtain rfl := isFormsMap_unique hθ hθ'
  obtain rfl := residue_unique hU F ρ ρ' hρ hρ'
  exact w.apply_formsRestrict B hB he he' hθ s s' hs m

end LanglandsSpectral

end
