import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.FirstOrderPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder
import Mathlib.Algebra.DualNumber

/-!
# The derivation of a connection on a torsor

Let a torsor with connection on `X` be described over `j : Spec S → X` by a comodule algebra `A`.
A vector field `d` on `Spec S` gives two infinitesimally close points of `X` with values in
`A[ε]`, and the transport of the tautological point between them is a point `a ↦ a + E a ε`. So
the connection gives a derivation `E` of `A` that extends `d` and commutes with the coaction, and
`E` is natural in `(S, A)` and linear in `d`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.Connection.exists_isTransportHom`: the transported point.
* `AlgebraicGeometry.SchemeTorsor.Connection.exists_derivation`: the derivation.
* `AlgebraicGeometry.SchemeTorsor.Connection.derivation_map_eq`: naturality and linearity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TrivSqZeroExt WithConv
open scoped TensorProduct MonObj

namespace DualNumber

variable {k A A' : Type*} [CommRing k] [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']

/-- The map `a + b ε ↦ f a + f b h ε`. -/
def mapAlgHom (f : A →ₐ[k] A') (h : A') : DualNumber A →ₐ[k] DualNumber A' :=
  DualNumber.lift ⟨((inlAlgHom k A' A').comp f, inr h), inr_mul_inr _ _ _,
    fun _ => Commute.all _ _⟩

/-- The constant part of the image. -/
@[simp]
theorem fst_mapAlgHom (f : A →ₐ[k] A') (h : A') (z : DualNumber A) :
    fst (mapAlgHom f h z) = f (fst z) := by
  simp [mapAlgHom, lift_apply_apply, inlAlgHom]

/-- The `ε`-part of the image. -/
@[simp]
theorem snd_mapAlgHom (f : A →ₐ[k] A') (h : A') (z : DualNumber A) :
    snd (mapAlgHom f h z) = f (snd z) * h := by
  simp [mapAlgHom, lift_apply_apply, inlAlgHom, mul_comm]

end DualNumber

namespace AlgebraicGeometry.SchemeTorsor.Connection

open Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag firstDiag_firstFst
  firstDiag_firstSnd firstOver_hom_ext exists_firstOver_point ker_SpecMap_sq_eq_bot)

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X} (C : P.Connection)
  {S A : Type u} [CommRing S] [Algebra k S] [CommRing A] [Algebra k A] [Algebra S A]
  [IsScalarTower k S A] (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)
  (e : (P.pullback j).tot ≅ (Spec (.of A)).asOver (Spec (.of k)))

/-- `g : A → A[ε]` lies over the displacement by `d` and is the transport of the tautological
point along the connection. -/
def IsTransportHom (d : Derivation k S S) (g : A →ₐ[k] DualNumber A) : Prop :=
  (∀ s, g (algebraMap S A s) = inl (algebraMap S A s) + inr (algebraMap S A (d s))) ∧
    ∀ (c : (Spec (.of (DualNumber A))).asOver (Spec (.of k)) ⟶ firstOver X)
      (hp : (algHomEquivSpec (inlAlgHom k A A) ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj =
        c ≫ firstSnd X),
      c ≫ firstFst X = (algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj →
        C.transport c _ hp = algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j

variable {ρ : RightComodule k H A} {hρ : ρ.IsAlgebraCoaction} {j e}
  (hM : IsModel (P.pullback j) hρ e)

omit [IsSeparated X.hom] in
include hM in
/-- A point of the model lies over the point of the base under it. -/
theorem point_proj {T : Type u} [CommRing T] [Algebra k T] (g : A →ₐ[k] T) :
    (algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj =
      algHomEquivSpec (g.comp (IsScalarTower.toAlgHom k S A)) ≫ j := by
  rw [Category.assoc, Category.assoc, pullbackFst_proj, ← Category.assoc e.inv, hM.inv_proj,
    ← Category.assoc, ← algHomEquivSpec_comp]

omit [IsSeparated X.hom] in
include hM in
/-- Two maps out of the model agree if they agree on the base and give the same points. -/
theorem point_ext {T : Type u} [CommRing T] [Algebra k T] {g g' : A →ₐ[k] T}
    (h₁ : algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j =
      algHomEquivSpec g' ≫ e.inv ≫ P.pullbackFst j)
    (h₂ : g.comp (IsScalarTower.toAlgHom k S A) = g'.comp (IsScalarTower.toAlgHom k S A)) :
    g = g' := by
  refine algHomEquivSpec_inv_injective (e := e) ((P.isPullback_pullbackFst j).hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, h₁]
  · rw [Category.assoc, Category.assoc, hM.inv_proj, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_comp, h₂]

include hM in
/-- The tautological point and a displacement of it form a point of the first neighbourhood. -/
theorem exists_close_pair {u : S →ₐ[k] DualNumber A} (hu : ∀ s, fst (u s) = algebraMap S A s) :
    ∃ c : (Spec (.of (DualNumber A))).asOver (Spec (.of k)) ⟶ firstOver X,
      c ≫ firstFst X = algHomEquivSpec u ≫ j ∧
        c ≫ firstSnd X =
          (algHomEquivSpec (inlAlgHom k A A) ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj := by
  have : IsAffine ((Spec (.of (DualNumber A))).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of (DualNumber A))))
  refine exists_firstOver_point (X := X) (algHomEquivSpec (fstHom k A A))
    (ker_SpecMap_sq_eq_bot (CommRingCat.ofHom (fstHom k A A).toRingHom) ?_) ?_
  · rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker] at hx hy
    change fst x = 0 at hx
    change fst y = 0 at hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx, hy]
  · rw [point_proj hM, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    congr 2
    exact AlgHom.ext fun s => by simp [hu, inlAlgHom]

include hM in
/-- **The transported point.** -/
theorem exists_isTransportHom (d : Derivation k S S) :
    ∃ g : A →ₐ[k] DualNumber A, C.IsTransportHom j e d g ∧ ∀ a, fst (g a) = a := by
  obtain ⟨gd, hgd⟩ := d.exists_algHom_dualNumber
  let σ : S →ₐ[k] DualNumber A :=
    (DualNumber.mapAlgHom (IsScalarTower.toAlgHom k S A) 1).comp gd
  have hσ : ∀ s, σ s = inl (algebraMap S A s) + inr (algebraMap S A (d s)) := fun s => by
    ext <;> simp [σ, hgd, -DualNumber.inr_eq_smul_eps]
  let red : (Spec (.of A)).asOver (Spec (.of k)) ⟶
      (Spec (.of (DualNumber A))).asOver (Spec (.of k)) := algHomEquivSpec (fstHom k A A)
  have hredσ : (fstHom k A A).comp σ = IsScalarTower.toAlgHom k S A := AlgHom.ext fun s => by
    simp [hσ]
  obtain ⟨c, hca, hcb⟩ := exists_close_pair hM (u := σ) fun s => by simp [hσ]
  let w := (P.isPullback_pullbackFst j).lift (C.transport c _ hcb.symm) (algHomEquivSpec σ)
    (by rw [transport_proj, hca])
  let g : A →ₐ[k] DualNumber A := algHomEquivSpec.symm (w ≫ e.hom)
  have hg : algHomEquivSpec g ≫ e.inv = w := by simp [g]
  have hbase : g.comp (IsScalarTower.toAlgHom k S A) = σ := algHomEquivSpec.injective (by
    rw [algHomEquivSpec_comp, ← hM.inv_proj, ← Category.assoc, hg, IsPullback.lift_snd])
  have hpt : algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j = C.transport c _ hcb.symm := by
    rw [← Category.assoc, hg, IsPullback.lift_fst]
  refine ⟨g, ⟨fun s => (DFunLike.congr_fun hbase s).trans (hσ s), fun c' hp' hc' => ?_⟩,
    fun a => ?_⟩
  · have : c' = c :=
      firstOver_hom_ext (by rw [hc', point_proj hM, hbase, hca]) (hp'.symm.trans hcb.symm)
    subst this
    exact hpt.symm
  · have hdiag : red ≫ c =
        (algHomEquivSpec (IsScalarTower.toAlgHom k S A) ≫ j) ≫ firstDiag X := by
      refine firstOver_hom_ext ?_ ?_
      · rw [Category.assoc, hca, ← algHomEquivSpec_comp_assoc, hredσ, Category.assoc,
          firstDiag_firstFst, Category.comp_id]
      · rw [Category.assoc, hcb, point_proj hM, ← algHomEquivSpec_comp_assoc, Category.assoc,
          firstDiag_firstSnd, Category.comp_id]
        congr 2
    have hid : (fstHom k A A).comp g = AlgHom.id k A := by
      refine point_ext hM ?_ (by rw [AlgHom.comp_assoc, hbase, hredσ, AlgHom.id_comp])
      rw [algHomEquivSpec_comp, Category.assoc, hpt, C.comp_transport,
        C.transport_diag _ _ _ hdiag, ← algHomEquivSpec_comp_assoc]
      congr 2
    exact DFunLike.congr_fun hid a

variable {S' A' : Type u} [CommRing S'] [Algebra k S'] [CommRing A'] [Algebra k A'] [Algebra S' A']
  [IsScalarTower k S' A'] {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X}
  {e' : (P.pullback j').tot ≅ (Spec (.of A')).asOver (Spec (.of k))}
  {ρ' : RightComodule k H A'} {hρ' : ρ'.IsAlgebraCoaction}
  (hM' : IsModel (P.pullback j') hρ' e')

include hM hM' in
/-- **Transport is natural in the model and linear in the vector field**: along a map of models
over `φ₀ : S → S'` with `d' ∘ φ₀ = h (φ₀ ∘ d)`, the transports differ by `ε ↦ h ε`. -/
theorem IsTransportHom.comp_eq {d : Derivation k S S} {d' : Derivation k S' S'}
    {g : A →ₐ[k] DualNumber A} {g' : A' →ₐ[k] DualNumber A'} (hg : C.IsTransportHom j e d g)
    (hfst : ∀ a, fst (g a) = a)
    (hg' : C.IsTransportHom j' e' d' g') {φ₀ : S →ₐ[k] S'} {φ : A →ₐ[k] A'}
    (hj : algHomEquivSpec φ₀ ≫ j = j')
    (hφ : ∀ s, φ (algebraMap S A s) = algebraMap S' A' (φ₀ s))
    (hφe : algHomEquivSpec φ ≫ e.inv ≫ P.pullbackFst j = e'.inv ≫ P.pullbackFst j') {h : S'}
    (hd : ∀ s, d' (φ₀ s) = φ₀ (d s) * h) :
    g'.comp φ = (DualNumber.mapAlgHom φ (algebraMap S' A' h)).comp g := by
  set Ψ := DualNumber.mapAlgHom φ (algebraMap S' A' h) with hΨ
  have hbase : (g'.comp φ).comp (IsScalarTower.toAlgHom k S A) =
      (Ψ.comp g).comp (IsScalarTower.toAlgHom k S A) := AlgHom.ext fun s => by
    ext <;> simp [hΨ, hφ, hg.1, hg'.1, hd, -DualNumber.inr_eq_smul_eps]
  refine point_ext hM ?_ hbase
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hφe]
  obtain ⟨c, hc₀, hc₂⟩ := exists_close_pair hM (u := g.comp (IsScalarTower.toAlgHom k S A))
    fun s => hfst _
  have hc₁ : c ≫ firstFst X = (algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj := by
    rw [hc₀, point_proj hM]
  have hΨinl : Ψ.comp (inlAlgHom k A A) = (inlAlgHom k A' A').comp φ :=
    AlgHom.ext fun a => by ext <;> simp [hΨ, inlAlgHom]
  have hpq : algHomEquivSpec Ψ ≫ algHomEquivSpec (inlAlgHom k A A) ≫ e.inv ≫ P.pullbackFst j =
      algHomEquivSpec (inlAlgHom k A' A') ≫ e'.inv ≫ P.pullbackFst j' := by
    rw [← algHomEquivSpec_comp_assoc, hΨinl, algHomEquivSpec_comp, Category.assoc, hφe]
  have hp' : (algHomEquivSpec (inlAlgHom k A' A') ≫ e'.inv ≫ P.pullbackFst j') ≫ P.proj =
      (algHomEquivSpec Ψ ≫ c) ≫ firstSnd X := by
    rw [Category.assoc (algHomEquivSpec Ψ), hc₂, ← Category.assoc (algHomEquivSpec Ψ), hpq]
  have hc' : (algHomEquivSpec Ψ ≫ c) ≫ firstFst X =
      (algHomEquivSpec g' ≫ e'.inv ≫ P.pullbackFst j') ≫ P.proj := by
    rw [Category.assoc, hc₁, point_proj hM, point_proj hM', ← algHomEquivSpec_comp_assoc, ← hj,
      ← algHomEquivSpec_comp_assoc]
    congr 2
    rw [← AlgHom.comp_assoc, ← hbase, AlgHom.comp_assoc, AlgHom.comp_assoc]
    exact congrArg g'.comp (AlgHom.ext fun s => hφ s)
  rw [← hg'.2 _ hp' hc', ← hg.2 c hc₂.symm hc₁, C.comp_transport]
  congr 1
  exact hpq.symm

include hM hM' in
/-- **Naturality of the derivations**: along a map `φ` of models over `φ₀` with
`d' ∘ φ₀ = h (φ₀ ∘ d)` they satisfy `E' ∘ φ = h (φ ∘ E)`. -/
theorem derivation_map_eq {d : Derivation k S S} {d' : Derivation k S' S'}
    {g : A →ₐ[k] DualNumber A} {g' : A' →ₐ[k] DualNumber A'} {E : Derivation k A A}
    {E' : Derivation k A' A'} (hgE : ∀ a, g a = inl a + inr (E a))
    (hgE' : ∀ a, g' a = inl a + inr (E' a)) (hg : C.IsTransportHom j e d g)
    (hg' : C.IsTransportHom j' e' d' g') {φ₀ : S →ₐ[k] S'} {φ : A →ₐ[k] A'}
    (hj : algHomEquivSpec φ₀ ≫ j = j')
    (hφ : ∀ s, φ (algebraMap S A s) = algebraMap S' A' (φ₀ s))
    (hφe : algHomEquivSpec φ ≫ e.inv ≫ P.pullbackFst j = e'.inv ≫ P.pullbackFst j') {h : S'}
    (hd : ∀ s, d' (φ₀ s) = φ₀ (d s) * h) (a : A) :
    E' (φ a) = φ (E a) * algebraMap S' A' h := by
  simpa [hgE, hgE', -DualNumber.inr_eq_smul_eps] using congrArg snd (DFunLike.congr_fun
    (hg.comp_eq C hM hM' (fun a => by simp [hgE]) hg' hj hφ hφe hd) a)

include hM in
/-- **A connection gives equivariant derivations extending the vector fields.** -/
theorem exists_derivation (d : Derivation k S S) :
    ∃ E : Derivation k A A, (∀ s, E (algebraMap S A s) = algebraMap S A (d s)) ∧
      (∀ a, ρ.coact (E a) = (E : A →ₗ[k] A).rTensor H (ρ.coact a)) ∧
        ∀ g : A →ₐ[k] DualNumber A, (∀ a, g a = inl a + inr (E a)) →
          C.IsTransportHom j e d g := by
  obtain ⟨g, hg, hfst⟩ := C.exists_isTransportHom hM d
  obtain ⟨E, ⟨hgE, hEd⟩, -⟩ := d.exists_of_algHom_dualNumber g hfst hg.1
  refine ⟨E, hEd, fun a => ?_, fun g' hg' => ?_⟩
  swap
  · rwa [show g' = g from AlgHom.ext fun a => by rw [hg', hgE]]
  -- compare the pullbacks of the transport along the coaction and along the inclusion
  let incl : A →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let Φl := DualNumber.mapAlgHom incl 1
  let Φr := DualNumber.mapAlgHom hρ.algHom 1
  let γ : WithConv (H →ₐ[k] DualNumber (A ⊗[k] H)) := toConv
    ((inlAlgHom k (A ⊗[k] H) (A ⊗[k] H)).comp Algebra.TensorProduct.includeRight)
  have hinv : ∀ s, ρ.coact (algebraMap S A s) = algebraMap S A s ⊗ₜ (1 : H) := fun s =>
    RightComodule.mem_invariants.mp (hM.isTorsor.isInvariantOver s)
  have hactinl : hρ.act (Φl.comp (inlAlgHom k A A)) γ = Φr.comp (inlAlgHom k A A) := by
    refine AlgHom.ext fun b => ?_
    rw [RightComodule.IsAlgebraCoaction.act_apply, AlgHom.comp_apply]
    have hr : Φr (inlAlgHom k A A b) = inl (ρ.coact b) := by ext <;> simp [Φr, inlAlgHom]
    rw [hr]
    induction ρ.coact b using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, inl_add]
    | tmul p q => ext <;> simp [Φl, γ, incl, inlAlgHom]
  have hbase : (Φr.comp g).comp (IsScalarTower.toAlgHom k S A) =
      (hρ.act (Φl.comp g) γ).comp (IsScalarTower.toAlgHom k S A) := AlgHom.ext fun s => by
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
      hρ.act_apply_of_mem_invariants _ _ (hM.isTorsor.isInvariantOver s)]
    ext <;> simp [Φl, Φr, incl, hg.1, hinv, -DualNumber.inr_eq_smul_eps]
  have key : Φr.comp g = hρ.act (Φl.comp g) γ := by
    refine point_ext hM ?_ hbase
    obtain ⟨c, hc₀, hc₂⟩ := exists_close_pair hM (u := g.comp (IsScalarTower.toAlgHom k S A))
      fun s => hfst _
    have hc₁ : c ≫ firstFst X = (algHomEquivSpec g ≫ e.inv ≫ P.pullbackFst j) ≫ P.proj := by
      rw [hc₀, point_proj hM]
    have hact : ∀ x : A →ₐ[k] DualNumber (A ⊗[k] H),
        lift (algHomEquivSpec x ≫ e.inv ≫ P.pullbackFst j) (algHomEquivSpec γ.ofConv) ≫ P.act =
          algHomEquivSpec (hρ.act x γ) ≫ e.inv ≫ P.pullbackFst j := fun x => by
      rw [← Category.assoc (algHomEquivSpec (hρ.act x γ)), ← hM.lift_act x γ, Category.assoc,
        act_pullbackFst, comp_lift_assoc]
      simp
    have hcc : algHomEquivSpec Φr ≫ c = algHomEquivSpec Φl ≫ c := by
      refine firstOver_hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hc₁, point_proj hM, ← algHomEquivSpec_comp_assoc,
          ← algHomEquivSpec_comp_assoc]
        congr 2
        exact AlgHom.ext fun s => by
          ext <;> simp [Φl, Φr, incl, hg.1, hinv, -DualNumber.inr_eq_smul_eps]
      · rw [Category.assoc, Category.assoc, hc₂, point_proj hM, ← algHomEquivSpec_comp_assoc,
          ← algHomEquivSpec_comp_assoc]
        congr 2
        exact AlgHom.ext fun s => by ext <;> simp [Φl, Φr, incl, inlAlgHom, hinv]
    have hp : algHomEquivSpec Φr ≫ algHomEquivSpec (inlAlgHom k A A) ≫ e.inv ≫ P.pullbackFst j =
        lift (algHomEquivSpec Φl ≫ algHomEquivSpec (inlAlgHom k A A) ≫ e.inv ≫ P.pullbackFst j)
          (algHomEquivSpec γ.ofConv) ≫ P.act := by
      rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, hact, hactinl]
    rw [← hact, algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
      ← hg.2 c hc₂.symm hc₁, C.comp_transport, C.comp_transport,
      ← C.transport_act _ _ _ (algHomEquivSpec γ.ofConv)]
    congr 1
  have h := congrArg snd (DFunLike.congr_fun key a)
  have hl : snd ((Φr.comp g) a) = ρ.coact (E a) := by simp [Φr, hgE, -DualNumber.inr_eq_smul_eps]
  rw [hl, RightComodule.IsAlgebraCoaction.act_apply] at h
  rw [h]
  induction ρ.coact a using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, snd_add, hp, hq]
  | tmul p q => simp [Φl, γ, incl, hgE, inlAlgHom, -DualNumber.inr_eq_smul_eps]

end AlgebraicGeometry.SchemeTorsor.Connection
