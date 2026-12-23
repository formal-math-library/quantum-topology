import Canon.Lemmas.ClassicalLanglands.CurveBridge.DifferentialFibre
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.TwoChartDuality

/-!
# The residue pairing as a duality

On two charts with a residue the horizontal sections of the bundle of `V'` are, linearly over
the constants, the functionals on the one-forms on the overlap with values in the bundle of `V`
that kill those of the charts and the derivatives.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.chartRelations`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.IsResiduePairing`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formPairing_smul_left`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_residueEquiv`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec R) {M : Y.Modules} {U : Y.Opens}

/-- An element over the constants, as a section of the module. -/
def sectionOfConstants (m : ((toConstantScalars f).obj M).obj.obj (op U)) : Γ(M, U) := m

/-- The constants act on sections as functions. -/
theorem sectionOfConstants_smul (r : R) (m : ((toConstantScalars f).obj M).obj.obj (op U)) :
    sectionOfConstants f (r • m) =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (globalScalars f r) • sectionOfConstants f m :=
  rfl

/-- Maps of modules act on sections as over the constants. -/
theorem sectionOfConstants_map {N : Y.Modules} (φ : M ⟶ N)
    (m : ((toConstantScalars f).obj M).obj.obj (op U)) :
    sectionOfConstants f ((((toConstantScalars f).map φ).hom.app (op U)).hom m) =
      φ.app U (sectionOfConstants f m) :=
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open DeRhamPairing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) {U₀ U₁ : (X ⊗ S).left.Opens}
  [Algebra A Γ((X ⊗ S).left, U₀)] [Algebra A Γ((X ⊗ S).left, U₁)]
  [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  (hres₀ : ∀ a, algebraMap Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_left).op a)
  (hres₁ : ∀ a, algebraMap Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_right).op a)
  {θ₀ : Ω[Γ((X ⊗ S).left, U₀)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₀)}
  {θ₁ : Ω[Γ((X ⊗ S).left, U₁)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₁)}
  {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
  (hθ₀ : IsFormsMap θ₀) (hθ₁ : IsFormsMap θ₁) (hθ : IsFormsMap θ)
  {v : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ} {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
  (hρ : IsResidue (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
    (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
    (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀)
      Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A))
    (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁)
      Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A))
    v (KaehlerDifferential.D A Γ((X ⊗ S).left, U₀ ⊓ U₁)) ρ)

omit c [Algebra A Γ((X ⊗ S).left, U₀)] [Algebra A Γ((X ⊗ S).left, U₁)]
  [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)] [Algebra Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)] in
/-- The pairing is semilinear in the section. -/
theorem formPairing_smul_left {W : (X ⊗ S).left.Opens} (a : Γ((X ⊗ S).left, W))
    (s' : Γ(P.associatedBundle V', W)) (m : Γ(formsModule P V, W)) :
    formPairing B hB W (a • s') m =
      (firstFst X ▷ S).left.appLE W _ le_rfl a * formPairing B hB W s' m := by
  rw [formPairing_apply, formPairing_apply, pullSection_ofPullback_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

omit c [Algebra A Γ((X ⊗ S).left, U₀)] [Algebra A Γ((X ⊗ S).left, U₁)]
  [Algebra Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)] in
include hθ in
/-- The residue of the pairing, biadditively in the section and the form. -/
theorem exists_residueMap (hA : ∀ r, algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r =
    (X ⊗ S).left.presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op
      (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r)) :
    ∃ Φ : Γ(P.associatedBundle V', ⊤) →+ Γ(formsModule P V, U₀ ⊓ U₁) →+ A,
      (∀ s m ω, θ ω = formPairing B hB (U₀ ⊓ U₁)
          ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m → Φ s m = ρ ω) ∧
      (∀ r s m, Φ s (algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r • m) = r * Φ s m) ∧
      ∀ r s m, Φ (Scheme.Modules.globalScalars
        ((CartesianMonoidalCategory.snd X S).left ≫ sA) r • s) m = r * Φ s m := by
  choose ψ hψ using fun s : Γ(P.associatedBundle V', ⊤) => hθ.exists_pairingMap B hB (V := V)
    ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op s)
  let Φ : Γ(P.associatedBundle V', ⊤) →+ Γ(formsModule P V, U₀ ⊓ U₁) →+ A :=
    AddMonoidHom.mk' (fun s => ρ.toAddMonoidHom.comp (ψ s).toAddMonoidHom) fun s s' =>
      AddMonoidHom.ext fun m => (congrArg ρ (hθ.injective (show θ (ψ (s + s') m) =
        θ (ψ s m + ψ s' m) by simp only [map_add, hψ, AddMonoidHom.add_apply]))).trans
          (map_add ρ _ _)
  have hr : ∀ r s m, ρ (algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r • ψ s m) = r * Φ s m :=
    fun r s m => (congrArg ρ (algebraMap_smul _ r _)).trans (ρ.map_smul r _)
  refine ⟨Φ, fun s m ω h => congrArg ρ (hθ.injective ((hψ s m).trans h.symm)), fun r s m => ?_,
    fun r s m => ?_⟩
  · exact (congrArg ρ ((ψ s).map_smul _ m)).trans (hr r s m)
  · refine (congrArg ρ (hθ.injective ?_)).trans (hr r s m)
    refine (hψ _ m).trans ?_
    rw [hθ.smul_eq, hψ, Scheme.Modules.map_smul, formPairing_smul_left, hA]

/-- The one-forms on the overlap of two opens that come from one of them or are derivatives. -/
def chartRelations (V : FDComod.{u, u} k H) (W₀ W₁ : (X ⊗ S).left.Opens) :
    Submodule A (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (W₀ ⊓ W₁))) :=
  LinearMap.range (((scalars (X := X) sA).obj (formsModule P V)).obj.map
      (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op).hom ⊔
    LinearMap.range (((scalars (X := X) sA).obj (formsModule P V)).obj.map
      (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op).hom ⊔
    LinearMap.range ((c.derivative sA V).hom.app (op (W₀ ⊓ W₁))).hom

/-- A duality of horizontal sections and the forms on an overlap modulo `chartRelations` is the
residue of the pairing. -/
def IsResiduePairing {W₀ W₁ : (X ⊗ S).left.Opens} [Algebra A Γ((X ⊗ S).left, W₀ ⊓ W₁)]
    (θ : Ω[Γ((X ⊗ S).left, W₀ ⊓ W₁)⁄A] →+
      Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (W₀ ⊓ W₁)))
    (ρ : Ω[Γ((X ⊗ S).left, W₀ ⊓ W₁)⁄A] →ₗ[A] A)
    (e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
      (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (W₀ ⊓ W₁)) ⧸
        c.chartRelations sA V W₀ W₁)) : Prop :=
  ∀ (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (m : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (W₀ ⊓ W₁)))
    (ω : Ω[Γ((X ⊗ S).left, W₀ ⊓ W₁)⁄A]),
    θ ω = formPairing B hB (W₀ ⊓ W₁)
        ((P.associatedBundle V').presheaf.map (homOfLE le_top).op
          (Scheme.Modules.sectionOfConstants _ s.1)) m →
      e s (Submodule.Quotient.mk m) = ρ ω

variable (hperf : Function.Bijective B) (hgood : HasFormFrames P V)
  (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (hcover : ∀ y, y ∈ U₀ ∨ y ∈ U₁)
  (hinj₀ : Function.Injective (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀)
    Γ((X ⊗ S).left, U₀ ⊓ U₁)))
  (hinj₁ : Function.Injective (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁)
    Γ((X ⊗ S).left, U₀ ⊓ U₁)))

variable (t₀ : Γ((X ⊗ S).left, U₀)) (t₁ : Γ((X ⊗ S).left, U₁))
  (ht₀ : U₀ ⊓ U₁ = (X ⊗ S).left.basicOpen t₀) (ht₁ : U₀ ⊓ U₁ = (X ⊗ S).left.basicOpen t₁)
  (hv₀ : (v : Γ((X ⊗ S).left, U₀ ⊓ U₁)) =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_left).op t₀)
  (hv₁ : ((v⁻¹ : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ) : Γ((X ⊗ S).left, U₀ ⊓ U₁)) =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_right).op t₁)

variable (hA : ∀ r, algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r =
  (X ⊗ S).left.presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op
    (Scheme.Modules.globalScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA) r))

omit hA in
include hρ hθ hθ₀ hθ₁ hres₀ hres₁ hperf hgood hU₀ hU₁ hinj₀ hinj₁ ht₀ ht₁ hv₀ hv₁ hcover in
/-- Every linear functional killing the charts and the derivatives is a value of the residue
pairing at a horizontal section. -/
theorem exists_residueMap_eq
    {Φ : Γ(P.associatedBundle V', ⊤) →+ Γ(formsModule P V, U₀ ⊓ U₁) →+ A}
    (hΦ : ∀ s m ω, θ ω = formPairing B hB (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m → Φ s m = ρ ω)
    (μ : Γ(formsModule P V, U₀ ⊓ U₁) →+ A)
    (hμ : ∀ r m, μ (algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r • m) = r * μ m)
    (h₀ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_left).op m) = 0)
    (h₁ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_right).op m) = 0)
    (hD : ∀ e, μ (c.derivativeApp sA V (U₀ ⊓ U₁) e) = 0) :
    ∃ s, c.derivativeApp sA V' ⊤ s = 0 ∧ ∀ m, Φ s m = μ m := by
  let _ : Module A Γ(formsModule P V, U₀ ⊓ U₁) :=
    Module.compHom _ (algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁))
  have : IsScalarTower A Γ((X ⊗ S).left, U₀ ⊓ U₁) Γ(formsModule P V, U₀ ⊓ U₁) :=
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨s, φ, hs, hφ, hμ'⟩ := exists_horizontal_of_functional c B hB sA hres₀ hres₁
    hθ₀ hθ₁ hθ hρ hperf hgood hU₀ hU₁ hcover hinj₀ hinj₁ t₀ t₁ ht₀ ht₁ hv₀ hv₁
    { toFun := μ, map_add' := map_add μ, map_smul' := hμ } h₀ h₁ hD
  exact ⟨s, hs, fun m => (hΦ s m _ (hφ m)).trans (hμ' m).symm⟩

include hρ hθ hθ₀ hθ₁ hres₀ hres₁ hperf hgood hU₀ hU₁ hinj₀ hinj₁ ht₀ ht₁ hv₀ hv₁ hcover hA in
/-- **The residue of the pairing is a duality of horizontal sections and top classes.** -/
theorem exists_residueEquiv :
    ∃ e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A]
        Module.Dual A (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
          c.chartRelations sA V U₀ U₁),
      IsResiduePairing c B hB sA θ ρ e := by
  let M := (scalars (X := X) sA).obj (formsModule P V)
  let N := c.chartRelations sA V U₀ U₁
  obtain ⟨Φ, hΦ, hΦr, hΦl⟩ := exists_residueMap B hB sA hθ (ρ := ρ) (V := V) (V' := V') hA
  let K₀ := LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom
  let toS : K₀ → Γ(P.associatedBundle V', ⊤) := fun s => Scheme.Modules.sectionOfConstants _ s.1
  let toM : M.obj.obj (op (U₀ ⊓ U₁)) → Γ(formsModule P V, U₀ ⊓ U₁) :=
    Scheme.Modules.sectionOfConstants _
  have hsm : ∀ r m, toM (r • m) = algebraMap A Γ((X ⊗ S).left, U₀ ⊓ U₁) r • toM m :=
    fun r m => (Scheme.Modules.sectionOfConstants_smul _ r m).trans
      (congrArg (· • toM m) (hA r).symm)
  have hsl : ∀ r (s : K₀), toS (r • s) = Scheme.Modules.globalScalars
      ((CartesianMonoidalCategory.snd X S).left ≫ sA) r • toS s := fun r s =>
    (Scheme.Modules.sectionOfConstants_smul _ r s.1).trans (congrArg (· • toS s)
      (ConcreteCategory.congr_hom ((X ⊗ S).left.presheaf.map_id _) _))
  let L : K₀ → Module.Dual A (M.obj.obj (op (U₀ ⊓ U₁))) := fun s =>
    { toFun := fun m => Φ (toS s) (toM m)
      map_add' := fun a b => map_add (Φ (toS s)) (toM a) (toM b)
      map_smul' := fun r m => (congrArg (Φ (toS s)) (hsm r m)).trans (hΦr r _ _) }
  have hN : ∀ s : K₀, N ≤ LinearMap.ker (L s) := fun s => by
    obtain ⟨ψ, hψ⟩ := hθ.exists_pairingMap B hB (V := V)
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op (toS s))
    obtain ⟨h₀, h₁, hd⟩ := residue_pairingMap_eq_zero c B hB sA hres₀ hres₁
      hθ₀ hθ₁ hθ hρ (s := toS s) s.2 hψ
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨m, rfl⟩ <;>
      refine (hΦ _ _ _ (hψ _)).trans ?_
    exacts [h₀ m, h₁ m, hd m]
  let E : K₀ →ₗ[A] Module.Dual A (M.obj.obj (op (U₀ ⊓ U₁)) ⧸ N) :=
    { toFun := fun s => N.liftQ (L s) (hN s)
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun m =>
        DFunLike.congr_fun (map_add Φ (toS a) (toS b)) (toM m))
      map_smul' := fun r s => Submodule.linearMap_qext _ (LinearMap.ext fun m => by
        exact (DFunLike.congr_fun (congrArg Φ (hsl r s)) (toM m)).trans
          (hΦl r (toS s) (toM m))) }
  refine ⟨LinearEquiv.ofBijective E ⟨?_, fun μ => ?_⟩, fun s m ω h => hΦ _ _ _ h⟩
  · refine (injective_iff_map_eq_zero E).2 fun s hs => Subtype.ext ?_
    obtain ⟨ψ, hψ⟩ := hθ.exists_pairingMap B hB (V := V)
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ⊓ U₁ ≤ ⊤)).op (toS s))
    exact eq_zero_of_residue_pairingMap B hB hres₀ hres₁ hθ₀ hθ₁ hθ hρ hperf
      hgood hU₀ hU₁ hcover hinj₀ hinj₁ (s := toS s) hψ fun m =>
        (hΦ _ _ _ (hψ m)).symm.trans (LinearMap.congr_fun hs (Submodule.Quotient.mk m))
  · let ν := μ.comp N.mkQ
    have hmem : ∀ x ∈ N, ν x = 0 := fun x hx =>
      (congrArg μ ((Submodule.Quotient.mk_eq_zero N).2 hx)).trans (map_zero μ)
    let μ' : Γ(formsModule P V, U₀ ⊓ U₁) →+ A :=
      AddMonoidHom.mk' (fun m => ν m) fun a b => map_add ν a b
    obtain ⟨s, hs, hsμ⟩ := exists_residueMap_eq c B hB sA hres₀ hres₁ hθ₀ hθ₁ hθ hρ hperf hgood
      hU₀ hU₁ hcover hinj₀ hinj₁ t₀ t₁ ht₀ ht₁ hv₀ hv₁ hΦ μ'
      (fun r m => (congrArg ν (hsm r m).symm).trans (map_smul ν r _))
      (fun m => hmem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨m, rfl⟩)))
      (fun m => hmem _ (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨m, rfl⟩)))
      fun e => hmem _ (Submodule.mem_sup_right ⟨e, rfl⟩)
    exact ⟨⟨s, hs⟩, Submodule.linearMap_qext _ (LinearMap.ext fun m => hsμ (toM m))⟩

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
