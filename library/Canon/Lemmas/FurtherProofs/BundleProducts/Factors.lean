/-
Line bundles on the stack of bundles of a product of several groups.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.FurtherProofs.BundleProducts.GroupProducts
import Canon.Lemmas.FurtherProofs.BundleProducts.InducedMaps
import Canon.Lemmas.FurtherProofs.BundleProducts.Seesaw
import Canon.Lemmas.StatementNotions.InducedBundle.TrivialFamily

/-!
# Line bundles on the stack of bundles of a product of groups

A line bundle on the stack of bundles of a product of several groups is trivial if its restrictions
to the bundles of the factors are: the seesaw theorem for two factors, and induction.

## Main results

* `ClassicalLanglands.Bun.isCoveredByAffineSpaces_of_factors`
* `ClassicalLanglands.Bun.nonempty_iso_const_of_factors`
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open StatementNotions

namespace AlgebraicGeometry

/-- Affine space of dimension zero is a point. -/
theorem nonempty_iso_affineSpace_zero {k : Type u} [Field k] {S : Over (Spec (.of k))}
    (hS : IsIso S.hom) :
    Nonempty (S ≅ (Spec (.of (MvPolynomial (Fin 0) k))).asOver (Spec (.of k))) := by
  have h : Function.Bijective (algebraMap k (MvPolynomial (Fin 0) k)) :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.bijective
  have : IsIso (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 0) k))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  let f : Spec (.of (MvPolynomial (Fin 0) k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k _))
  exact ⟨Over.isoMk (asIso S.hom ≪≫ (asIso f).symm)
    ((Category.assoc _ _ _).trans ((congrArg (S.hom ≫ ·) (IsIso.inv_hom_id f)).trans
      (Category.comp_id _)))⟩

/-- A stack with a terminal object over the base is covered by it. -/
theorem isCoveredByAffineSpaces_of_isTerminal {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
    {p : Y ⥤ Over (Spec (.of k))} {o : Y} (ho : IsTerminal o) (h : IsIso (p.obj o).hom) :
    IsCoveredByAffineSpaces p o := by
  obtain ⟨e⟩ := nonempty_iso_affineSpace_zero h
  refine ⟨h, PUnit, fun _ ↦ o, ⟨fun _ t ↦ ⟨t, ho.from t, 𝟙 t, ⟨BinaryFan.IsLimit.mk _ (fun _ g ↦ g)
      (fun _ _ ↦ ho.hom_ext _ _) (fun _ _ ↦ Category.comp_id _)
      fun _ _ _ _ h ↦ (Category.comp_id _).symm.trans h⟩, ?_⟩,
    fun _ ↦ inferInstance, fun t s ↦ ⟨⟨⟩, t, ho.from t, 𝟙 t, by simp⟩⟩,
    fun _ ↦ ⟨0, o, e, 𝟙 o, ⟨𝟙 o⟩⟩⟩
  rw [p.map_id]
  exact inferInstanceAs (Smooth (𝟙 _))

end AlgebraicGeometry

namespace ClassicalLanglands.Bun

/-- Every bundle under a trivial group has one map to the trivial bundle over the base. -/
theorem nonempty_isTerminal_trivialPoint {B : Scheme.{u}} {C G : Over B} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (hG : ∀ {T : Over B} (f g : T ⟶ G), f = g) :
    Nonempty (IsTerminal (trivialPoint C G)) := by
  let m (a : Bun C G) : a.torsor.tot ⟶ (C ⊗ 𝟙_ _) ⊗ G :=
    lift (a.torsor.proj ≫ C ◁ toUnit a.base) (toUnit _ ≫ MonObj.one)
  have hm (a : Bun C G) : a.torsor.act ≫ m a = lift (fst _ _ ≫ m a) (snd _ _) ≫
      (SchemeTorsor.trivial G (C ⊗ 𝟙_ _)).act := by
    refine CartesianMonoidalCategory.hom_ext _ _ (Eq.trans ?_ (Category.assoc _ _ _).symm) (hG _ _)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (lift_fst _ _).symm)
    simp [m, reassoc_of% a.torsor.act_proj]
  let e (a : Bun C G) : SchemeTorsor.MapOver (C ◁ toUnit a.base) a.torsor
      (.trivial G (C ⊗ 𝟙_ _)) :=
    ⟨m a, SchemeTorsor.isPullback_of_equivariant (P := .trivial G _) (Q := a.torsor) (m a)
      (lift_fst _ _) (hm a), hm a⟩
  refine ⟨IsTerminal.ofUniqueHom (fun a ↦ ⟨toUnit a.base, e a⟩) fun a f ↦ ?_⟩
  refine Hom.ext' (toUnit_unique _ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ (hG _ _))
  refine f.map.isPullback.w.trans (Eq.trans ?_ (lift_fst _ _).symm)
  rw [toUnit_unique f.base (toUnit _)]
  rfl

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- The stack of bundles of a product of groups is covered by affine spaces through the trivial
bundle if those of the factors are. -/
theorem isCoveredByAffineSpaces_of_factors {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {r : ℕ}
    {H : Fin r → Over (Spec (CommRingCat.of k))} [∀ j, GrpObj (H j)] [∀ j, IsAffineHom (H j).hom]
    [∀ j, Flat (H j).hom] [∀ j, LocallyOfFinitePresentation (H j).hom] {p : ∀ j, G ⟶ H j}
    [∀ j, IsMonHom (p j)] (hp : IsLimit (Fan.mk G p))
    (hc : ∀ j, IsCoveredByAffineSpaces (toBase : Bun C (H j) ⥤ _) (trivialPoint C (H j))) :
    IsCoveredByAffineSpaces (toBase : Bun C G ⥤ _) (trivialPoint C G) := by
  induction r generalizing G with
  | zero =>
    obtain ⟨h⟩ := nonempty_isTerminal_trivialPoint (C := C) (G := G)
      fun f g ↦ Fan.IsLimit.hom_ext hp f g fun i ↦ i.elim0
    exact isCoveredByAffineSpaces_of_isTerminal h inferInstance
  | succ r ih =>
    obtain ⟨G', _, q, _, p', _, ⟨hp'⟩, hq, _⟩ := exists_tail p hp
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp'
    obtain ⟨e₁, -⟩ := exists_inducedAlong_trivial (C := C) (p 0) (𝟙_ _)
    obtain ⟨e₂, -⟩ := exists_inducedAlong_trivial (C := C) q (𝟙_ _)
    exact (isProductStack C (p 0) q).isCoveredByAffineSpaces (hc 0) (ih hp' fun j ↦ hc j.succ)
      inferInstance e₁.hom e₂.hom

/-- **Line bundles on the stack of bundles of a product of groups** are trivial if they are on the
bundles of each factor. -/
theorem nonempty_iso_const_of_factors [IsAlgClosed k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {r : ℕ}
    {H : Fin r → Over (Spec (CommRingCat.of k))} [∀ j, GrpObj (H j)] [∀ j, IsAffineHom (H j).hom]
    [∀ j, Flat (H j).hom] [∀ j, LocallyOfFinitePresentation (H j).hom] {p : ∀ j, G ⟶ H j}
    [∀ j, IsMonHom (p j)] (hp : IsLimit (Fan.mk G p)) {i : ∀ j, H j ⟶ G} [∀ j, IsMonHom (i j)]
    (hi : ∀ j, i j ≫ p j = 𝟙 _) (hi' : ∀ j l, l ≠ j → i j ≫ p l = toUnit _ ≫ MonObj.one)
    (hc : ∀ j, IsCoveredByAffineSpaces (toBase : Bun C (H j) ⥤ _) (trivialPoint C (H j)))
    {M : StackModule (toBase : Bun C G ⥤ _)} (hM : M.IsLineBundle)
    (h : ∀ j, Nonempty (M.pullbackAlong (inducedBundle C (i j)) rfl ≅
      StackModule.const (toBase : Bun C (H j) ⥤ _) (Scheme.Modules.structureModule _))) :
    Nonempty (M ≅ StackModule.const (toBase : Bun C G ⥤ _) (Scheme.Modules.structureModule _)) := by
  induction r generalizing G with
  | zero =>
    obtain ⟨t⟩ := nonempty_isTerminal_trivialPoint (C := C) (G := G)
      fun f g ↦ Fan.IsLimit.hom_ext hp f g fun i ↦ i.elim0
    have hO := StackModule.isLocallyFreeOfRank_one_structureModule (Spec (.of k))
    obtain ⟨u⟩ := nonempty_iso_of_field (hM.isLocallyFree (trivialPoint C G))
      ((StackModule.isLineBundle_const (toBase : Bun C G ⥤ _) hO).isLocallyFree (trivialPoint C G))
    exact StackModule.nonempty_pullbackAlong_iso_const hM hO (F := 𝟭 _) rfl t.from
      (fun _ ↦ t.hom_ext _ _) u
  | succ r ih =>
    obtain ⟨G', _, q, _, p', _, ⟨hp'⟩, hq, _⟩ := exists_tail p hp
    obtain ⟨_, _, _⟩ := isAffineHom_of_isLimit hp'
    have hq' {T : Over (Spec (CommRingCat.of k))} {f g : T ⟶ G'}
        (h : ∀ l, f ≫ p' l = g ≫ p' l) : f = g := Fan.IsLimit.hom_ext hp' f g h
    -- the section of `q`
    let s : G' ⟶ G := lift (toUnit _ ≫ MonObj.one) (𝟙 _) ≫ (asIso (lift (p 0) q)).inv
    have hs : s ≫ lift (p 0) q = lift (toUnit _ ≫ MonObj.one) (𝟙 _) := by
      rw [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
    have hs₀ : s ≫ p 0 = toUnit _ ≫ MonObj.one := by
      simpa using congrArg (· ≫ fst _ _) hs
    have hs₁ : s ≫ q = 𝟙 _ := by simpa using congrArg (· ≫ snd _ _) hs
    have : IsMonHom s := inferInstanceAs (IsMonHom (_ ≫ (asIso (lift (p 0) q)).inv))
    have hi₁ (j : Fin r) : (i j.succ ≫ q) ≫ s = i j.succ := by
      rw [← cancel_mono (lift (p 0) q), Category.assoc, hs, comp_lift, comp_lift,
        hi' _ _ (Fin.succ_ne_zero j).symm]
      simp
    obtain ⟨e⟩ := ih hp' (i := fun j ↦ i j.succ ≫ q)
      (fun j ↦ by rw [Category.assoc, hq, hi])
      (fun j l hl ↦ by rw [Category.assoc, hq, hi' _ _ (Fin.succ_injective _ |>.ne hl)])
      (fun j ↦ hc j.succ) (M := M.pullbackAlong (inducedBundle C s) rfl) (hM.pullbackAlong _ _)
      fun j ↦ ⟨(nonempty_pullbackAlong_comp (hi₁ j) hM).some ≪≫ (h j.succ).some⟩
    have h₁ : M.IsTrivialOver (inducedBundle C q) (trivialPoint C G') :=
      isTrivialOver_of_section (p 0) (hi 0) (hq' fun l ↦ by
        rw [Category.assoc, hq, hi' _ _ (Fin.succ_ne_zero l), Category.assoc,
          IsMonHom.one_hom]) hM (h 0)
    have : IsIso (lift q (p 0)) := by
      rw [show lift q (p 0) = lift (p 0) q ≫ (β_ (H 0) G').hom by
        apply CartesianMonoidalCategory.hom_ext <;> simp]
      infer_instance
    have h₂ : M.IsTrivialOver (inducedBundle C (p 0)) (trivialPoint C (H 0)) :=
      isTrivialOver_of_section q hs₁ hs₀ hM ⟨e⟩
    have := isStackInGroupoids (C := C) (G := G)
    exact (isProductStack C (p 0) q).nonempty_iso_const (hc 0)
      (isCoveredByAffineSpaces_of_factors hp' fun j ↦ hc j.succ) hM h₂ h₁

end ClassicalLanglands.Bun
