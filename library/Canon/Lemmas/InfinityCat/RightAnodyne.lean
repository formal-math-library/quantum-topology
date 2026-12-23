/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Pairing.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou, Jack McKoen
-/
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Homotopy lifting for right fibrations and cofinality of deformation retracts

* `InfinityCat.exists_homotopy_lift`: relative homotopy lifting from the end `1` for right
  fibrations.  It rests on the pairing of Moss for `(Λ[1, 1] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, whose
  horns all have a non-initial index, and on the adjunction between products and internal
  homs.
* `InfinityCat.exists_extension_of_deformation`: maps into a right fibration extend along
  the inclusion of a deformation retract, in families and over any base.
* `InfinityCat.mapOver.ev`, `InfinityCat.mapOver.curry`: maps into `Map_T(S, X)` are maps
  `S ⊗ Z ⟶ X` over `T`; `InfinityCat.mapOver.precomp` is composition with a map over the base.
* `InfinityCat.exists_section_of_hasLiftingProperty_boundary`: a map with the right lifting
  property against boundary inclusions has a section that is a homotopy inverse.
* `InfinityCat.isCofinal_of_retraction`: a map with a retraction `r` and a homotopy from the
  identity to `r ≫ p` that is stationary on the source is cofinal.
* `InfinityCat.isSifted_nerve_of_semilatticeSup`: the nerve of a nonempty join-semilattice is
  sifted.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty HomotopicalAlgebra

namespace SSet.S.IsUniquelyCodimOneFace

variable {X : SSet.{u}} {x y : X.S}

set_option backward.isDefEq.respectTransparency.types false in
/-- The index of the opposite of a face relation is the reverse of its index. -/
lemma index_op (hxy : x.IsUniquelyCodimOneFace y) {d : ℕ} (hd : x.dim = d)
    (hd' : (S.opEquiv.symm x).dim = d) :
    hxy.op.index hd' = (hxy.index hd).rev := by
  obtain ⟨dx, x, rfl⟩ := x.mk_surjective
  obtain ⟨dy, y, rfl⟩ := y.mk_surjective
  obtain rfl : dy = dx + 1 := hxy.dim_eq
  obtain rfl : dx = d := hd
  symm
  refine (hxy.op.δ_eq_iff hd' _).1 ?_
  have h := hxy.δ_index rfl
  simp only [cast_simplex_rfl] at h
  simp only [op_δ, Fin.rev_rev]
  exact congrArg opObjEquiv.symm h

end SSet.S.IsUniquelyCodimOneFace

namespace SSet.Subcomplex.Pairing

variable {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing)

/-- A proper pairing has *no initial index* if no type (II) simplex is the face of index `0`
of its type (I) simplex, so that only horns `Λ[d + 1, i]` with `i ≠ 0` occur. -/
def IndexNeZero [P.IsProper] : Prop :=
  ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ 0

/-- A proper pairing has *no final index* if no type (II) simplex is the last face of its
type (I) simplex. -/
def IndexNeLast [P.IsProper] : Prop :=
  ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d), (P.isUniquelyCodimOneFace x).index hd ≠ Fin.last _

/-- The opposite of a pairing without final index has no initial index. -/
lemma IndexNeLast.op [P.IsProper] (h : P.IndexNeLast) : P.op.IndexNeZero := by
  intro x d hd
  have h₁ := h ⟨Subcomplex.N.opEquiv x.1, x.2⟩ (d := d) hd
  have h₂ := (P.isUniquelyCodimOneFace ⟨Subcomplex.N.opEquiv x.1, x.2⟩).index_op hd hd
  intro h₀
  apply h₁
  rw [← Fin.rev_rev (Fin.last _), Fin.rev_last, ← h₀]
  exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev h₂.symm)

/-- Transport along an isomorphism preserves the absence of an initial index. -/
lemma IndexNeZero.ofIso [P.IsProper] (h : P.IndexNeZero) {Y : SSet.{u}} {B : Y.Subcomplex}
    (e : Y ≅ X) (hA : A.preimage e.hom = B) : (P.ofIso e hA).IndexNeZero := by
  rintro ⟨b, hb⟩ d hd
  obtain ⟨a, rfl⟩ := (N.orderIsoOfIso e hA).symm.surjective b
  simp only [ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hb
  simpa only [P.ofIso_index e hA ⟨a, hb⟩ hd] using h ⟨a, hb⟩ hd

end SSet.Subcomplex.Pairing

namespace SSet.Subcomplex.PairingCore

variable {X : SSet.{u}} {A : X.Subcomplex} (h : A.PairingCore)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pairing of a pairing core whose indices are never final has no final index. -/
lemma indexNeLast_pairing [h.IsProper] (hh : ∀ s, h.index s ≠ Fin.last _) :
    h.pairing.IndexNeLast := by
  intro x d hd
  obtain ⟨s, rfl⟩ := h.equivII.surjective x
  subst hd
  simpa using hh s

end SSet.Subcomplex.PairingCore

namespace SSet.prodStdSimplex

open Subcomplex

/-- The pairing for `(Λ[m + 1, k] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` with `k` not final has no
final index. -/
lemma indexNeLast_pairingCore {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    (pairingCore.{u} k n).pairing.IndexNeLast :=
  (pairingCore.{u} k n).indexNeLast_pairing fun s ↦ by
    dsimp [pairingCore]
    simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The pairing for `(Λ[m + 1, m + 1] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` has no initial index. -/
lemma indexNeZero_pairing_last (m n : ℕ) :
    (pairing.{u} (Fin.last (m + 1)) n).IndexNeZero := by
  have key : ∀ (P : (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).Pairing)
      [P.IsProper], P = pairing.{u} (Fin.last (m + 1)) n → P.IndexNeZero := by
    intro P _ hP
    dsimp only [pairing] at hP
    rw [dif_pos rfl] at hP
    subst hP
    exact ((indexNeLast_pairingCore 0 n).op).ofIso _ _ _
  exact key _ rfl

end SSet.prodStdSimplex

namespace InfinityCat

variable {S T X B : SSet.{u}}

/-- The inclusions of the horns `Λ[n + 1, i]` with `i ≠ 0` into the standard simplices. -/
inductive rightHornInclusions : MorphismProperty SSet.{u}
  | mk {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) : rightHornInclusions Λ[n + 1, i].ι

/-- A map is a right fibration exactly when it has the right lifting property against the
inclusions of the horns `Λ[n + 1, i]` with `i ≠ 0`. -/
lemma isRightFibration_iff_rlp (q : X ⟶ T) :
    IsRightFibration q ↔ rightHornInclusions.{u}.rlp q := by
  constructor
  · rintro hq _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := hq _ i (Fin.pos_of_ne_zero hi) f g sq.w
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩
  · intro hq n i hi σ₀ τ h
    have := hq _ (rightHornInclusions.mk i (Fin.pos_iff_ne_zero.mp hi))
    have sq : CommSq σ₀ Λ[n + 1, i].ι q τ := ⟨h⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The inclusion of a subcomplex with a regular pairing all of whose horns `Λ[d + 1, i]`
have `i ≠ 0` has the left lifting property against right fibrations. -/
lemma llp_of_pairing {Y : SSet.{u}} {A : Y.Subcomplex} (P : A.Pairing) [P.IsRegular]
    (hP : ∀ x : P.II, (P.isUniquelyCodimOneFace x).index rfl ≠ 0) :
    rightHornInclusions.{u}.rlp.llp A.ι :=
  transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact le_llp_rlp _ _ (rightHornInclusions.mk c.index (hP c.s))⟩


/-- The inclusion of `(Λ[m + 1, m + 1] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n])` into `Δ[m + 1] ⊗ Δ[n]`
has the left lifting property against right fibrations. -/
lemma llp_unionProd_horn_boundary (m n : ℕ) :
    rightHornInclusions.{u}.rlp.llp
      (Subcomplex.unionProd.{u} Λ[m + 1, Fin.last (m + 1)] ∂Δ[n]).ι :=
  llp_of_pairing (prodStdSimplex.pairing _ n)
    (fun x ↦ prodStdSimplex.indexNeZero_pairing_last m n x rfl)

open MonoidalClosed in
/-- The pushout-product of a monomorphism with the inclusion of the horn `Λ[m + 1, m + 1]`
has the left lifting property against right fibrations. -/
lemma llp_pushoutObjObj_ι {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (m : ℕ)
    (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i Λ[m + 1, Fin.last (m + 1)].ι) :
    rightHornInclusions.{u}.rlp.llp sq₁₂.ι := by
  intro E B' p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    Λ[m + 1, Fin.last (m + 1)].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact llp_unionProd_horn_boundary m n _ hp

/-- Relative homotopy lifting for right fibrations, from the end `1`: a homotopy `H` in the
base, a lift `v` of its end at `1`, and a lift `u` of `H` on the source of a monomorphism `i`,
compatible with `v`, extend to a lift of `H`. -/
theorem exists_homotopy_lift {q : X ⟶ T} (hq : IsRightFibration q) {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] (H : B ⊗ Δ[1] ⟶ T) (u : A ⊗ Δ[1] ⟶ X) (v : B ⟶ X)
    (hu : u ≫ q = (i ▷ Δ[1]) ≫ H) (hv : v ≫ q = ι₁ ≫ H) (huv : i ≫ v = ι₁ ≫ u) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ q = H ∧ (i ▷ Δ[1]) ≫ L = u ∧ ι₁ ≫ L = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hl : HasLiftingProperty sq.ι q :=
    llp_pushoutObjObj_ι i 0 sq q ((isRightFibration_iff_rlp q).1 hq)
  have e : ∀ Z : SSet.{u}, Z ◁ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = fst _ _ ≫ ι₁ :=
    fun Z ↦ by rw [horn_one_one_ι, whiskerLeft_const_one]
  have hinl : sq.inl ≫ sq.ι = fst _ _ ≫ ι₁ := sq.inl_ι.trans (e B)
  have hinr : sq.inr ≫ sq.ι = i ▷ Δ[1] := sq.inr_ι
  let top : sq.pt ⟶ X := sq.isPushout.desc (fst _ _ ≫ v) u (by
    change (i ▷ _) ≫ fst _ _ ≫ v = (A ◁ _) ≫ u
    rw [e A, whiskerRight_fst_assoc, huv, Category.assoc])
  have htl : sq.inl ≫ top = fst _ _ ≫ v := sq.isPushout.inl_desc _ _ _
  have htr : sq.inr ≫ top = u := sq.isPushout.inr_desc _ _ _
  have sqc : CommSq top sq.ι q H := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% htl, reassoc_of% hinl, hv]
    · rw [reassoc_of% htr, reassoc_of% hinr, hu]⟩
  refine ⟨sqc.lift, sqc.fac_right, ?_, ?_⟩
  · rw [← hinr, Category.assoc, sqc.fac_left, htr]
  · have h₁ : (ι₁ : B ⟶ B ⊗ Δ[1]) = lift (𝟙 B) (const hornOneVertex) ≫ sq.inl ≫ sq.ι := by
      rw [hinl, lift_fst_assoc, Category.id_comp]
    rw [h₁, Category.assoc, Category.assoc, sqc.fac_left, htl, lift_fst_assoc, Category.id_comp]

/-- Extension along a deformation retract.  Let `A` be a simplicial subset of `T` and
`H : T ⊗ Δ[1] ⟶ T` a homotopy from the identity to a map `r` into `A` that is stationary on
`A`.  For a right fibration `q : X ⟶ B`, a map `π : T ⟶ B`, a simplicial set `Z` and a
simplicial subset `C` of `Z`, every map `(T ⊗ C) ∪ (A ⊗ Z) ⟶ X` over `B` extends to a map
`T ⊗ Z ⟶ X` over `B`. -/
theorem exists_extension_of_deformation {q : X ⟶ B} (hq : IsRightFibration q) (π : T ⟶ B)
    {A : T.Subcomplex} (r : T ⟶ (A : SSet.{u})) (H : T ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = 𝟙 T)
    (h₁ : ι₁ ≫ H = r ≫ A.ι) (hA : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι)
    {Z : SSet.{u}} (C : Z.Subcomplex) (a : (A.unionProd C : SSet.{u}) ⟶ X)
    (ha : a ≫ q = (A.unionProd C).ι ≫ fst T Z ≫ π) :
    ∃ c : T ⊗ Z ⟶ X, c ≫ q = fst T Z ≫ π ∧ (A.unionProd C).ι ≫ c = a := by
  let j := (A.unionProd C).ι
  let D : (T ⊗ Z) ⊗ Δ[1] ⟶ T ⊗ Z := lift ((fst T Z ▷ Δ[1]) ≫ H) (fst _ _ ≫ snd T Z)
  have hDfst : D ≫ fst T Z = (fst T Z ▷ Δ[1]) ≫ H := lift_fst _ _
  have hD₀ : ι₀ ≫ D = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hDfst, ← Category.assoc, ι₀_comp, Category.assoc, h₀,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ι₀_fst, Category.id_comp]
  have hD₁ : ι₁ ≫ D = (r ≫ A.ι) ▷ Z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hDfst, ← Category.assoc, ι₁_comp, Category.assoc, h₁,
        whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ι₁_fst, Category.id_comp,
        whiskerRight_snd]
  have hρ : Subcomplex.range ((j ▷ Δ[1]) ≫ D) ≤ A.unionProd C := by
    rintro n _ ⟨⟨⟨y, hy⟩, τ⟩, rfl⟩
    obtain hy | hy := (Subcomplex.mem_unionProd_iff A C y).1 hy
    · exact (Subcomplex.mem_unionProd_iff A C _).2 (Or.inl hy)
    · refine (Subcomplex.mem_unionProd_iff A C _).2 (Or.inr ?_)
      have e : H.app n (y.1, τ) = y.1 :=
        congrArg (fun f : (A : SSet.{u}) ⊗ Δ[1] ⟶ T ↦ f.app n (⟨y.1, hy⟩, τ)) hA
      exact (show H.app n (y.1, τ) ∈ A.obj n by rw [e]; exact hy)
  have hρ₁ : Subcomplex.range ((r ≫ A.ι) ▷ Z) ≤ A.unionProd C := by
    rintro n _ ⟨⟨t, z⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A C _).2 (Or.inr (r.app n t).2)
  let ρ : (A.unionProd C : SSet.{u}) ⊗ Δ[1] ⟶ (A.unionProd C : SSet.{u}) :=
    Subcomplex.lift _ hρ
  let ρ₁ : T ⊗ Z ⟶ (A.unionProd C : SSet.{u}) := Subcomplex.lift _ hρ₁
  have hρj : ρ ≫ j = (j ▷ Δ[1]) ≫ D := Subcomplex.lift_ι _ _
  have hρ₁j : ρ₁ ≫ j = (r ≫ A.ι) ▷ Z := Subcomplex.lift_ι _ _
  have e₁ : j ≫ ρ₁ = ι₁ ≫ ρ := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hρ₁j, hρj, ← Category.assoc, ι₁_comp,
      Category.assoc, hD₁]
  have e₀ : ι₀ ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hρj, ← Category.assoc, ι₀_comp, Category.assoc, hD₀,
      Category.comp_id, Category.id_comp]
  obtain ⟨L, hL, hLu, -⟩ := exists_homotopy_lift hq j (D ≫ fst T Z ≫ π) (ρ ≫ a) (ρ₁ ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hρj])
    (by rw [Category.assoc, ha, reassoc_of% hρ₁j, reassoc_of% hD₁])
    (by rw [← Category.assoc, e₁, Category.assoc])
  refine ⟨ι₀ ≫ L, ?_, ?_⟩
  · rw [Category.assoc, hL, reassoc_of% hD₀]
  · change j ≫ ι₀ ≫ L = a
    rw [← Category.assoc, ← ι₀_comp, Category.assoc, hLu, ← Category.assoc, e₀, Category.id_comp]

namespace mapOver

variable (p : S ⟶ T) (q : X ⟶ T)

/-- The evaluation map `S ⊗ Map_T(S, X) ⟶ X`. -/
noncomputable def ev : S ⊗ mapOver p q ⟶ X where
  app n := ↾fun sh ↦ sh.2.1.app n
    ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun sh ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply sh.2.1 φ
      ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n))
    change sh.2.1.app m ((S.map φ sh.1, stdSimplex.objEquiv.symm (𝟙 _ ≫ φ.unop)) :
        (S ⊗ stdSimplex.obj n.unop).obj m) =
      sh.2.1.app m ((S.map φ sh.1, stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 _)) :
        (S ⊗ stdSimplex.obj n.unop).obj m)
    rw [Category.id_comp, Category.comp_id]

/-- The evaluation map lies over `T`. -/
lemma ev_comp : ev p q ≫ q = fst _ _ ≫ p := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun sh ↦ ?_
  exact congrArg (fun f : S ⊗ stdSimplex.obj n.unop ⟶ T ↦ f.app n
    ((sh.1, stdSimplex.objEquiv.symm (𝟙 n.unop)) : (S ⊗ stdSimplex.obj n.unop).obj n)) sh.2.2

/-- The map `Z ⟶ Map_T(S, X)` classified by a map `S ⊗ Z ⟶ X` over `T`. -/
noncomputable def curry {Z : SSet.{u}} (Φ : S ⊗ Z ⟶ X) (hΦ : Φ ≫ q = fst S Z ≫ p) :
    Z ⟶ mapOver p q where
  app n := ↾fun z ↦ ⟨(S ◁ SSet.yonedaEquiv.symm z) ≫ Φ, by
    rw [Category.assoc, hΦ, whiskerLeft_fst_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    change (S ◁ SSet.yonedaEquiv.symm (Z.map φ z)) ≫ Φ =
      (S ◁ stdSimplex.map φ.unop) ≫ (S ◁ SSet.yonedaEquiv.symm z) ≫ Φ
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- A simplex of `Map_T(S, X)` is recovered from its classifying map by evaluation. -/
lemma whiskerLeft_yonedaEquiv_symm_ev {n : SimplexCategoryᵒᵖ} (h : (mapOver p q).obj n) :
    (S ◁ SSet.yonedaEquiv.symm h) ≫ ev p q = h.1 := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun sα ↦ ?_
  obtain ⟨s, α⟩ := sα
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective α
  change h.1.app m ((s, stdSimplex.objEquiv.symm (𝟙 _ ≫ f)) :
    (S ⊗ stdSimplex.obj n.unop).obj m) = _
  rw [Category.id_comp]

/-- Two maps into `Map_T(S, X)` with the same composite with the evaluation are equal. -/
lemma hom_ext {Z : SSet.{u}} {z z' : Z ⟶ mapOver p q}
    (h : (S ◁ z) ≫ ev p q = (S ◁ z') ≫ ev p q) : z = z' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
  rw [← whiskerLeft_yonedaEquiv_symm_ev p q (z.app n w),
    ← whiskerLeft_yonedaEquiv_symm_ev p q (z'.app n w), ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, h]

/-- Evaluating the map classified by `Φ` gives back `Φ`. -/
lemma whiskerLeft_curry_ev {Z : SSet.{u}} (Φ : S ⊗ Z ⟶ X) (hΦ : Φ ≫ q = fst S Z ≫ p) :
    (S ◁ curry p q Φ hΦ) ≫ ev p q = Φ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun sz ↦ ?_
  obtain ⟨s, z⟩ := sz
  change Φ.app n ((s, Z.map (𝟙 _) z) : (S ⊗ Z).obj n) = Φ.app n ((s, z) : (S ⊗ Z).obj n)
  rw [show Z.map (𝟙 n) = 𝟙 _ from Z.map_id n]
  rfl

/-- Restriction along `p` is compatible with the evaluation maps. -/
lemma whiskerLeft_restrict_ev :
    (S ◁ restrict p q) ≫ ev p q = (p ▷ _) ≫ ev (𝟙 T) q :=
  rfl

/-- Composition with a map `i : S ⟶ T` over `B`, as a map `Map_B(T, X) ⟶ Map_B(S, X)`. -/
noncomputable def precomp (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B} (hi : i ≫ π = p) (q : X ⟶ B) :
    mapOver π q ⟶ mapOver p q where
  app n := ↾fun h ↦ ⟨(i ▷ _) ≫ h.1, by
    rw [Category.assoc, h.2, whiskerRight_fst_assoc, hi]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (i ▷ _) ≫ (T ◁ stdSimplex.map φ.unop) ≫ x.1 =
      (S ◁ stdSimplex.map φ.unop) ≫ (i ▷ _) ≫ x.1
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Composition with a map over the base is compatible with the evaluation maps. -/
lemma whiskerLeft_precomp_ev (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B} (hi : i ≫ π = p)
    (q : X ⟶ B) : (S ◁ precomp i hi q) ≫ ev p q = (i ▷ _) ≫ ev π q :=
  rfl

/-- Restriction along a composite `j ≫ ρ` is restriction along `ρ` followed by composition
with `j`. -/
lemma restrict_comp_precomp (j : S ⟶ T) (ρ : T ⟶ B) (q : X ⟶ B) :
    restrict ρ q ≫ precomp j rfl q = restrict (j ≫ ρ) q := by
  apply hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_restrict_ev, whiskerLeft_restrict_ev,
    comp_whiskerRight, Category.assoc]

end mapOver

/-- Let `i : S ⟶ T` be a map over `B` that has a retraction `r` together with a homotopy `H`
from the identity of `T` to `r ≫ i` that is stationary on `S`.  Then for every right fibration
`q : X ⟶ B` composition with `i`, as a map `Map_B(T, X) ⟶ Map_B(S, X)`, has the right lifting
property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]`. -/
theorem hasLiftingProperty_boundary_precomp {q : X ⟶ B} (hq : IsRightFibration q)
    (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B} (hi : i ≫ π = p) (r : T ⟶ S) (hr : i ≫ r = 𝟙 S)
    (H : T ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = r ≫ i)
    (hH : (i ▷ Δ[1]) ≫ H = fst _ _ ≫ i) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (mapOver.precomp i hi q) := by
  let A : T.Subcomplex := Subcomplex.range i
  have hiA : Subcomplex.toRange i ≫ A.ι = i := Subcomplex.toRange_ι i
  have hA₁ : A.ι ≫ r ≫ i = A.ι := by
    rw [← cancel_epi (Subcomplex.toRange i), reassoc_of% hiA, reassoc_of% hr, hiA]
  have hA : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι := by
    rw [← hA₁, ← Category.assoc A.ι, comp_whiskerRight, Category.assoc, hH,
      whiskerRight_fst_assoc, Category.assoc]
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let a₁ : T ⊗ (∂Δ[n] : SSet.{u}) ⟶ X := (T ◁ top) ≫ mapOver.ev π q
  let a₂ : (A : SSet.{u}) ⊗ Δ[n] ⟶ X := ((A.ι ≫ r) ▷ Δ[n]) ≫ (S ◁ bot) ≫ mapOver.ev p q
  have h₁₂ : (A.ι ▷ (∂Δ[n] : SSet.{u})) ≫ a₁ = ((A : SSet.{u}) ◁ ∂Δ[n].ι) ≫ a₂ := by
    change _ ≫ _ ≫ _ = _ ≫ _ ≫ _ ≫ _
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w,
      MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, Category.assoc, hA₁]
  let a : (A.unionProd ∂Δ[n] : SSet.{u}) ⟶ X :=
    (Subcomplex.unionProd.isPushout A ∂Δ[n]).desc a₁ a₂ h₁₂
  have ha₁ : Subcomplex.unionProd.ι₁ A ∂Δ[n] ≫ a = a₁ := IsPushout.inl_desc _ _ _ _
  have ha₂ : Subcomplex.unionProd.ι₂ A ∂Δ[n] ≫ a = a₂ := IsPushout.inr_desc _ _ _ _
  have ha : a ≫ q = (A.unionProd ∂Δ[n]).ι ≫ fst T Δ[n] ≫ π := by
    apply (Subcomplex.unionProd.isPushout A ∂Δ[n]).hom_ext
    · rw [reassoc_of% ha₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
      change (T ◁ top) ≫ mapOver.ev π q ≫ q = _
      rw [mapOver.ev_comp, whiskerLeft_fst_assoc]
    · rw [reassoc_of% ha₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc]
      change (_ ≫ (S ◁ bot) ≫ mapOver.ev p q) ≫ q = _
      rw [Category.assoc, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
        whiskerRight_fst_assoc, Category.assoc, ← hi, reassoc_of% hA₁]
  obtain ⟨c, hc, hca⟩ := exists_extension_of_deformation hq π (r ≫ Subcomplex.toRange i) H h₀
    (by rw [h₁, Category.assoc, hiA]) hA ∂Δ[n] a ha
  have hc₁ : (T ◁ ∂Δ[n].ι) ≫ c = a₁ := by
    rw [← Subcomplex.unionProd.ι₁_ι_assoc A ∂Δ[n], hca, ha₁]
  have hc₂ : (A.ι ▷ Δ[n]) ≫ c = a₂ := by
    rw [← Subcomplex.unionProd.ι₂_ι_assoc A ∂Δ[n], hca, ha₂]
  refine ⟨⟨⟨mapOver.curry π q c hc, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hc₁]
  · apply mapOver.hom_ext
    have hin : i ▷ Δ[n] = Subcomplex.toRange i ▷ Δ[n] ≫ A.ι ▷ Δ[n] := by
      rw [← comp_whiskerRight, hiA]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hin, Category.assoc, hc₂]
    change _ ≫ _ ≫ _ ≫ _ = _
    rw [← comp_whiskerRight_assoc, reassoc_of% hiA, hr, id_whiskerRight, Category.id_comp]

open modelCategoryQuillen in
/-- A map with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]` has a
section that is a homotopy inverse. -/
theorem exists_section_of_hasLiftingProperty_boundary {N M : SSet.{u}} (f : N ⟶ M)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    ∃ g : M ⟶ N, g ≫ f = 𝟙 M ∧ Nonempty (Homotopy (f ≫ g) (𝟙 N)) := by
  have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hf n
  have hemp₀ : IsEmpty (((⊥ : M.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x ↦ x.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : M.Subcomplex) : SSet.{u})) N
  have sq₀ : CommSq e (⊥ : M.Subcomplex).ι f (𝟙 M) := ⟨hom_ext_of_isEmpty_vertex _ _⟩
  have := hmono _ (MorphismProperty.monomorphisms.infer_property (⊥ : M.Subcomplex).ι)
  have hg : sq₀.lift ≫ f = 𝟙 M := sq₀.fac_right
  let W₀ : (N ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : N ⟶ N ⊗ Δ[1])
  let W₁ : (N ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : N ⟶ N ⊗ Δ[1])
  have bsq : Subcomplex.BicartSq (W₀ ⊓ W₁) W₀ W₁ (W₀ ⊔ W₁) := ⟨rfl, rfl⟩
  have hemp : IsEmpty (((W₀ ⊓ W₁ : (N ⊗ Δ[1]).Subcomplex) : SSet.{u}) _⦋0⦌) := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := w
    have h01 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
      (congrArg Prod.snd ((ι₀_app_zero x).symm.trans (hx.trans
        (hy.symm.trans (ι₁_app_zero y)))))
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)
  let θ : ((W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ N :=
    bsq.isPushout.desc (W₀.ι ≫ fst _ _ ≫ f ≫ sq₀.lift) (W₁.ι ≫ fst _ _)
      (hom_ext_of_isEmpty_vertex _ _)
  have hθ₀ : Subcomplex.homOfLE bsq.le₂₄ ≫ θ = W₀.ι ≫ fst _ _ ≫ f ≫ sq₀.lift :=
    bsq.isPushout.inl_desc _ _ _
  have hθ₁ : Subcomplex.homOfLE bsq.le₃₄ ≫ θ = W₁.ι ≫ fst _ _ :=
    bsq.isPushout.inr_desc _ _ _
  have sq₁ : CommSq θ (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι f (fst _ _ ≫ f) := ⟨by
    apply bsq.isPushout.hom_ext
    · rw [reassoc_of% hθ₀, hg, Category.comp_id]
      rfl
    · rw [reassoc_of% hθ₁]
      rfl⟩
  have := hmono _ (MorphismProperty.monomorphisms.infer_property
    (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι)
  have e₀ : (ι₀ : N ⟶ N ⊗ Δ[1]) = (Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE bsq.le₂₄) ≫
      (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι := rfl
  have e₁ : (ι₁ : N ⟶ N ⊗ Δ[1]) = (Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE bsq.le₃₄) ≫
      (W₀ ⊔ W₁ : (N ⊗ Δ[1]).Subcomplex).ι := rfl
  refine ⟨sq₀.lift, hg, ⟨homotopyMk sq₁.lift ?_ ?_⟩⟩
  · rw [e₀, Category.assoc, sq₁.fac_left, Category.assoc, hθ₀]
    change ι₀ ≫ fst _ _ ≫ f ≫ sq₀.lift = _
    rw [ι₀_fst_assoc]
  · rw [e₁, Category.assoc, sq₁.fac_left, Category.assoc, hθ₁]
    change ι₁ ≫ fst _ _ = _
    rw [ι₁_fst]

/-- A map with the right lifting property against the boundary inclusions `∂Δ[n] ⟶ Δ[n]` is a
homotopy equivalence. -/
theorem isHomotopyEquivalence_of_hasLiftingProperty_boundary {N M : SSet.{u}} (f : N ⟶ M)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    IsHomotopyEquivalence f := by
  obtain ⟨g, hg, h⟩ := exists_section_of_hasLiftingProperty_boundary f hf
  exact ⟨g, h, ⟨homotopyMk (fst _ _ ≫ 𝟙 _) (by rw [hg, Category.comp_id, ι₀_fst])
    (by rw [Category.comp_id, ι₁_fst])⟩⟩

/-- A map `p : S ⟶ T` with a retraction `r` and a homotopy from the identity of `T` to
`r ≫ p` that is stationary on `S` is cofinal. -/
theorem isCofinal_of_retraction (p : S ⟶ T) (r : T ⟶ S) (hr : p ≫ r = 𝟙 S)
    (H : T ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = r ≫ p)
    (hp : (p ▷ Δ[1]) ≫ H = fst _ _ ≫ p) : IsCofinal p :=
  fun _ q hq ↦ isHomotopyEquivalence_of_hasLiftingProperty_boundary (mapOver.restrict p q)
    (hasLiftingProperty_boundary_precomp hq p (Category.comp_id p) r hr H h₀ h₁ hp)

/-- The nerve of a nonempty join-semilattice is sifted: the diagonal has the join as a
retraction, and every pair lies below the pair of its joins. -/
theorem isSifted_nerve_of_semilatticeSup (P : Type u) [SemilatticeSup P] [Nonempty P] :
    IsSifted (nerve P) := by
  refine ⟨⟨nerveEquiv.symm (Classical.arbitrary P)⟩, ?_⟩
  let K : SSet.{u} := nerve P
  let r : K ⊗ K ⟶ K := nerveHomMk (fun w ↦ nerveEquiv w.1 ⊔ nerveEquiv w.2) (fun e ↦
    sup_le_sup (nerve_le_of_edge (fst K K) e) (nerve_le_of_edge (snd K K) e))
  have hr₀ : ∀ w : (K ⊗ K) _⦋0⦌, nerveEquiv (r.app _ w) = nerveEquiv w.1 ⊔ nerveEquiv w.2 :=
    fun w ↦ by
      rw [nerveHomMk_app_zero, Equiv.apply_symm_apply]
  have hr : lift (𝟙 K) (𝟙 K) ≫ r = 𝟙 K := nerve_hom_ext fun x ↦ nerveEquiv.injective (by
    exact (hr₀ ((x, x) : (K ⊗ K) _⦋0⦌)).trans (sup_idem _))
  obtain ⟨H₁, h₁₀, h₁₁⟩ := exists_nerve_homotopy (fst K K) r (fun w ↦ by
    rw [hr₀]; exact le_sup_left)
  obtain ⟨H₂, h₂₀, h₂₁⟩ := exists_nerve_homotopy (snd K K) r (fun w ↦ by
    rw [hr₀]; exact le_sup_right)
  refine isCofinal_of_retraction _ r hr (lift H₁ H₂) ?_ ?_ ?_
  · rw [comp_lift, h₁₀, h₂₀, lift_fst_snd]
  · rw [comp_lift, h₁₁, h₂₁, comp_lift, Category.comp_id]
  · have e₁ : (lift (𝟙 K) (𝟙 K) ▷ Δ[1]) ≫ H₁ = fst _ _ := nerve_homotopy_ext
      (by rw [← Category.assoc, ι₀_comp, Category.assoc, h₁₀, lift_fst, ι₀_fst])
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, h₁₁, hr, ι₁_fst])
    have e₂ : (lift (𝟙 K) (𝟙 K) ▷ Δ[1]) ≫ H₂ = fst _ _ := nerve_homotopy_ext
      (by rw [← Category.assoc, ι₀_comp, Category.assoc, h₂₀, lift_snd, ι₀_fst])
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, h₂₁, hr, ι₁_fst])
    rw [comp_lift, e₁, e₂, comp_lift, Category.comp_id]

end InfinityCat
