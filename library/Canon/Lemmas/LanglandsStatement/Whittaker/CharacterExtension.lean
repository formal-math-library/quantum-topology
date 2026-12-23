import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The extension of the structure sheaf by a section on an overlap

For a module `L`, opens `A`, `B` covering `X` and a section `c` of `L` on `A ⊓ B`, the sections on
`U` of the extension of `O` by `L` are the triples of `s` on `U ⊓ A`, `s'` on `U ⊓ B` and a
function `t` on `U` with `s' - s = t c`. It is split only when `c` is a Čech difference.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cocycleExtension`: the extension, with its lifts of `1`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules) (A B : X.Opens) (c : Γ(L, A ⊓ B))

/-- The triples `(s, s', t)` with `s' - s = t c`. -/
def cocycleSections (U : X.Opens) : AddSubgroup (Γ(L, U ⊓ A) × Γ(L, U ⊓ B) × Γ(X, U)) where
  carrier := {z | sectionRes L (inf_le_inf_left U inf_le_right : U ⊓ (A ⊓ B) ≤ U ⊓ B) z.2.1 -
      sectionRes L (inf_le_inf_left U inf_le_left : U ⊓ (A ⊓ B) ≤ U ⊓ A) z.1 =
    resRing inf_le_left z.2.2 • sectionRes L (inf_le_right : U ⊓ (A ⊓ B) ≤ A ⊓ B) c}
  zero_mem' :=
    ((congrArg₂ (· - ·) (map_zero _) (map_zero _)).trans (sub_self _)).trans
      ((congrArg (· • _) (map_zero _)).trans (zero_smul _ _)).symm
  add_mem' {z z'} hz hz' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at hz hz' ⊢
    rw [add_sub_add_comm, hz, hz']
    exact (add_smul (R := Γ(X, U ⊓ (A ⊓ B))) _ _ _).symm
  neg_mem' {z} hz := by
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at hz ⊢
    rw [neg_sub_neg, ← neg_sub, hz]
    exact (neg_smul (R := Γ(X, U ⊓ (A ⊓ B))) _ _).symm

variable {L A B c}

/-- Functions multiply the triples. -/
instance (U : X.Opens) : SMul Γ(X, U) (cocycleSections L A B c U) where
  smul r z := ⟨(resRing inf_le_left r • z.1.1, resRing inf_le_left r • z.1.2.1, r * z.1.2.2), by
    have h : _ = _ := z.2
    change sectionRes L (inf_le_inf_left U inf_le_right : U ⊓ (A ⊓ B) ≤ U ⊓ B)
        (resRing (inf_le_left : U ⊓ B ≤ U) r • z.1.2.1) -
      sectionRes L (inf_le_inf_left U inf_le_left : U ⊓ (A ⊓ B) ≤ U ⊓ A)
        (resRing (inf_le_left : U ⊓ A ≤ U) r • z.1.1) =
      resRing (inf_le_left : U ⊓ (A ⊓ B) ≤ U) (r * z.1.2.2) •
        sectionRes L (inf_le_right : U ⊓ (A ⊓ B) ≤ A ⊓ B) c
    simp only [sectionRes_smul, resRing_resRing]
    rw [← smul_sub, h, ← mul_smul, ← map_mul]⟩

instance (U : X.Opens) : Module Γ(X, U) (cocycleSections L A B c U) where
  one_smul z := Subtype.ext (Prod.ext ((congrArg (· • z.1.1) (map_one _)).trans (one_smul _ _))
    (Prod.ext ((congrArg (· • z.1.2.1) (map_one _)).trans (one_smul _ _)) (one_mul _)))
  mul_smul r r' z := Subtype.ext (Prod.ext
    ((congrArg (· • z.1.1) (map_mul _ _ _)).trans (mul_smul _ _ _))
    (Prod.ext ((congrArg (· • z.1.2.1) (map_mul _ _ _)).trans (mul_smul _ _ _)) (mul_assoc _ _ _)))
  smul_zero r := Subtype.ext (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) (mul_zero _)))
  smul_add r z z' := Subtype.ext (Prod.ext (smul_add _ _ _)
    (Prod.ext (smul_add _ _ _) (mul_add _ _ _)))
  add_smul r r' z := Subtype.ext (Prod.ext
    ((congrArg (· • z.1.1) (map_add _ _ _)).trans (add_smul _ _ _))
    (Prod.ext ((congrArg (· • z.1.2.1) (map_add _ _ _)).trans (add_smul _ _ _)) (add_mul _ _ _)))
  zero_smul z := Subtype.ext (Prod.ext ((congrArg (· • z.1.1) (map_zero _)).trans (zero_smul _ _))
    (Prod.ext ((congrArg (· • z.1.2.1) (map_zero _)).trans (zero_smul _ _))
      (zero_mul (M₀ := Γ(X, U)) _)))

/-- Restriction of triples. -/
def cocycleRes {U V : X.Opens} (h : V ≤ U) :
    cocycleSections L A B c U →+ cocycleSections L A B c V where
  toFun z := ⟨(sectionRes L (inf_le_inf_right A h) z.1.1,
    sectionRes L (inf_le_inf_right B h) z.1.2.1, resRing h z.1.2.2), by
      have e := congrArg (sectionRes L (inf_le_inf_right (A ⊓ B) h)) (show _ = _ from z.2)
      simp only [map_sub, sectionRes_smul, sectionRes_sectionRes, resRing_resRing] at e
      show _ = _
      simp only [sectionRes_sectionRes, resRing_resRing]
      exact e⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (Prod.ext (map_zero _) (map_zero _)))
  map_add' z z' := Subtype.ext (Prod.ext (map_add _ _ _)
    (Prod.ext (map_add _ _ _) (map_add _ _ _)))

variable (L A B c)

/-- The presheaf of triples. -/
def cocyclePresheaf : TopCat.Presheaf Ab.{u} X where
  obj U := AddCommGrpCat.of (cocycleSections L A B c U.unop)
  map i := AddCommGrpCat.ofHom (cocycleRes i.unop.le)
  map_id U := AddCommGrpCat.ext fun z ↦ Subtype.ext (Prod.ext (sectionRes_self L _)
    (Prod.ext (sectionRes_self L _) (ConcreteCategory.congr_hom (X.presheaf.map_id U) _)))
  map_comp i j := AddCommGrpCat.ext fun z ↦ Subtype.ext
    (Prod.ext (sectionRes_sectionRes L _ _ _).symm
      (Prod.ext (sectionRes_sectionRes L _ _ _).symm (resRing_resRing _ _ _).symm))

instance (U : (Opens X)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((cocyclePresheaf L A B c).obj U) :=
  inferInstanceAs (Module Γ(X, U.unop) (cocycleSections L A B c U.unop))

/-- Compatible triples glue uniquely. -/
theorem cocyclePresheaf_isSheaf : (cocyclePresheaf L A B c).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let sL : TopCat.Sheaf Ab.{u} X := ⟨L.presheaf, L.isSheaf⟩
  let sO : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
  have cov (D : X.Opens) : iSup U ⊓ D ≤ ⨆ i, U i ⊓ D := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx.1
    exact Opens.mem_iSup.2 ⟨i, hi, hx.2⟩
  have hle (i) : U i ≤ iSup U := le_iSup U i
  have hLc : ∀ (D : X.Opens) (f : ∀ i, Γ(L, U i ⊓ D)),
      (∀ i j, sectionRes L (inf_le_inf_right D (inf_le_left : U i ⊓ U j ≤ U i)) (f i) =
        sectionRes L (inf_le_inf_right D (inf_le_right : U i ⊓ U j ≤ U j)) (f j)) →
      ∃! g : Γ(L, iSup U ⊓ D), ∀ i, sectionRes L (inf_le_inf_right D (hle i)) g = f i := by
    intro D f hf
    refine sL.existsUnique_gluing' (fun i ↦ U i ⊓ D) (iSup U ⊓ D)
      (fun i ↦ homOfLE (inf_le_inf_right D (hle i))) (cov D) f fun i j ↦ ?_
    have e := congrArg (sectionRes L (show (U i ⊓ D) ⊓ (U j ⊓ D) ≤ (U i ⊓ U j) ⊓ D from
      le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right))) (hf i j)
    exact ((sectionRes_sectionRes L _ _ _).symm.trans e).trans (sectionRes_sectionRes L _ _ _)
  obtain ⟨g, hg, hg'⟩ := hLc A (fun i ↦ (s i).1.1) fun i j ↦
    congrArg (fun z ↦ z.1.1) (hs i j)
  obtain ⟨g', hg₁, hg₁'⟩ := hLc B (fun i ↦ (s i).1.2.1) fun i j ↦
    congrArg (fun z ↦ z.1.2.1) (hs i j)
  obtain ⟨t, ht, ht'⟩ := sO.existsUnique_gluing' U (iSup U) (fun i ↦ homOfLE (hle i)) le_rfl
    (fun i ↦ (s i).1.2.2) fun i j ↦ congrArg (fun z ↦ z.1.2.2) (hs i j)
  refine ⟨⟨(g, g', t), ?_⟩, fun i ↦ Subtype.ext (Prod.ext (hg i) (Prod.ext (hg₁ i) (ht i))),
    fun z hz ↦ Subtype.ext (Prod.ext (hg' _ fun i ↦ congrArg (fun z ↦ z.1.1) (hz i))
      (Prod.ext (hg₁' _ fun i ↦ congrArg (fun z ↦ z.1.2.1) (hz i))
        (ht' _ fun i ↦ congrArg (fun z ↦ z.1.2.2) (hz i))))⟩
  refine sL.eq_of_locally_eq' (fun i ↦ U i ⊓ (A ⊓ B)) (iSup U ⊓ (A ⊓ B))
    (fun i ↦ homOfLE (inf_le_inf_right _ (hle i))) (cov _) _ _ fun i ↦ ?_
  have e : _ = _ := (s i).2
  rw [← hg i, ← hg₁ i, ← show resRing (hle i) t = _ from ht i] at e
  simp only [sectionRes_sectionRes, resRing_resRing] at e
  change sectionRes L _ (_ - _) = sectionRes L _ (_ • _)
  simp only [map_sub, sectionRes_smul, sectionRes_sectionRes, resRing_resRing]
  exact e

/-- The extension of the structure sheaf by `L` given by `c`. -/
def cocycleExtension : X.Modules where
  val := PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (cocyclePresheaf L A B c)
    fun U V i r z ↦ Subtype.ext (Prod.ext
      ((sectionRes_smul L _ _ _).trans (congrArg (· • _)
        ((resRing_resRing _ _ _).trans (resRing_resRing _ _ _).symm)))
      (Prod.ext ((sectionRes_smul L _ _ _).trans (congrArg (· • _)
        ((resRing_resRing _ _ _).trans (resRing_resRing _ _ _).symm))) (map_mul _ _ _)))
  isSheaf := cocyclePresheaf_isSheaf L A B c

/-- The inclusion of `L` in the extension. -/
def cocycleExtensionι : L ⟶ cocycleExtension L A B c :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (X := L.val.obj U) (Y := (cocycleExtension L A B c).val.obj U)
      { toFun := fun η : Γ(L, U.unop) ↦ (⟨(sectionRes L inf_le_left η, sectionRes L inf_le_left η,
          0), by
            show _ = _
            simp only [sectionRes_sectionRes, map_zero, zero_smul, sub_self]⟩ :
            cocycleSections L A B c U.unop)
        map_add' := fun (η η' : Γ(L, U.unop)) ↦ Subtype.ext
          (Prod.ext (map_add _ η η') (Prod.ext (map_add _ η η') (add_zero _).symm))
        map_smul' := fun r (η : Γ(L, U.unop)) ↦ Subtype.ext (Prod.ext (sectionRes_smul L _ r η)
          (Prod.ext (sectionRes_smul L _ r η) (mul_zero _).symm)) }
     naturality := fun {U V} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun (η : Γ(L, U.unop)) ↦
      Subtype.ext (Prod.ext
        ((sectionRes_sectionRes L _ _ η).trans (sectionRes_sectionRes L _ _ η).symm)
        (Prod.ext ((sectionRes_sectionRes L _ _ η).trans (sectionRes_sectionRes L _ _ η).symm)
          (map_zero _).symm)) }⟩

/-- The projection of the extension to the structure sheaf. -/
def cocycleExtensionπ : cocycleExtension L A B c ⟶ structureModule X :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (X := (cocycleExtension L A B c).val.obj U)
        (Y := (structureModule X).val.obj U)
      { toFun := fun z : cocycleSections L A B c U.unop ↦ (z.1.2.2 : Γ(X, U.unop))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
     naturality := fun _ ↦ rfl }⟩

/-- The composite vanishes. -/
theorem cocycleExtensionι_π : cocycleExtensionι L A B c ≫ cocycleExtensionπ L A B c = 0 :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

variable {A B}

/-- The extension is short exact. -/
theorem cocycleExtension_shortExact (hcov : A ⊔ B = ⊤) :
    (ShortComplex.mk _ _ (cocycleExtensionι_π L A B c)).ShortExact := by
  let sL : TopCat.Sheaf Ab.{u} X := ⟨L.presheaf, L.isSheaf⟩
  have cov (U : X.Opens) : U ≤ (U ⊓ A) ⊔ (U ⊓ B) := by rw [← inf_sup_left, hcov, inf_top_eq]
  refine SheafOfModules.shortExact_of_sections _ (fun U η η' h ↦ ?_) (fun U z hz ↦ ?_)
    fun U (t : Γ(X, U)) x hx ↦ ?_
  · refine sL.eq_of_locally_eq₂ (homOfLE inf_le_left) (homOfLE inf_le_left) (cov U.unop)
      (show Γ(L, U.unop) from η) (show Γ(L, U.unop) from η') ?_ ?_
    · exact congrArg (fun z : cocycleSections L A B c U.unop ↦ z.1.1) h
    · exact congrArg (fun z : cocycleSections L A B c U.unop ↦ z.1.2.1) h
  · let z' : cocycleSections L A B c U.unop := z
    have ht : z'.1.2.2 = 0 := hz
    have e : _ = _ := z'.2
    rw [ht, map_zero, zero_smul, sub_eq_zero] at e
    let f : Bool → X.Opens := fun i ↦ if i then U.unop ⊓ A else U.unop ⊓ B
    obtain ⟨η, hη, -⟩ := sL.existsUnique_gluing' f U.unop
      (fun i ↦ homOfLE (by cases i <;> exact inf_le_left))
      ((cov _).trans (sup_le (le_iSup f true) (le_iSup f false)))
      (fun i ↦ match i with | true => z'.1.1 | false => z'.1.2.1) fun i j ↦ by
        have e' := congrArg (sectionRes L (show (U.unop ⊓ A) ⊓ (U.unop ⊓ B) ≤ U.unop ⊓ (A ⊓ B) from
          le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right))) e
        simp only [sectionRes_sectionRes] at e'
        change sectionRes L (U := f i) (V := f i ⊓ f j) inf_le_left _ =
          sectionRes L (U := f j) (V := f i ⊓ f j) inf_le_right _
        cases i <;> cases j
        · rfl
        · have := congrArg (sectionRes L (inf_comm (U.unop ⊓ B) (U.unop ⊓ A)).le) e'
          simp only [sectionRes_sectionRes] at this
          exact this
        · exact e'.symm
        · rfl
    exact ⟨η, Subtype.ext (Prod.ext (hη true) (Prod.ext (hη false) ht.symm))⟩
  · rcases (show x ∈ (U ⊓ A) ⊔ (U ⊓ B) from cov U hx) with hA | hB
    · refine ⟨U ⊓ A, inf_le_left, hA, (⟨(0,
        resRing (inf_le_left.trans inf_le_left : (U ⊓ A) ⊓ B ≤ U) t •
          sectionRes L (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
            (U ⊓ A) ⊓ B ≤ A ⊓ B) c,
          resRing inf_le_left t), ?_⟩ : cocycleSections L A B c (U ⊓ A)), rfl⟩
      show _ = _
      simp only [map_zero, sub_zero, sectionRes_smul, sectionRes_sectionRes, resRing_resRing]
    · refine ⟨U ⊓ B, inf_le_left, hB, (⟨(
        -(resRing (inf_le_left.trans inf_le_left : (U ⊓ B) ⊓ A ≤ U) t •
          sectionRes L (le_inf inf_le_right (inf_le_left.trans inf_le_right) :
            (U ⊓ B) ⊓ A ≤ A ⊓ B) c), 0,
          resRing inf_le_left t), ?_⟩ : cocycleSections L A B c (U ⊓ B)), rfl⟩
      show _ = _
      simp only [map_zero, zero_sub, map_neg, neg_neg, sectionRes_smul, sectionRes_sectionRes,
        resRing_resRing]

/-- The extension is not split when `c` is no Čech difference. -/
theorem isEmpty_cocycleExtension_splitting
    (hc : ∀ (p : Γ(L, A)) (q : Γ(L, B)),
      sectionRes L inf_le_left p - sectionRes L inf_le_right q ≠ c) :
    IsEmpty {s : structureModule X ⟶ cocycleExtension L A B c //
      s ≫ cocycleExtensionπ L A B c = 𝟙 _} := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_⟩
  let one : Γ(structureModule X, ⊤) := (1 : Γ(X, ⊤))
  let z : cocycleSections L A B c ⊤ := s.app ⊤ one
  have ht : z.1.2.2 = 1 := congrArg (fun q : structureModule X ⟶ structureModule X ↦ q.app ⊤ one) hs
  refine hc (-sectionRes L (le_inf le_top le_rfl) z.1.1)
    (-sectionRes L (le_inf le_top le_rfl) z.1.2.1) ?_
  have e := congrArg (sectionRes L (le_inf le_top le_rfl : A ⊓ B ≤ ⊤ ⊓ (A ⊓ B)))
    (show _ = _ from z.2)
  simp only [map_sub, sectionRes_sectionRes, ht, map_one,
    one_smul, sectionRes_self] at e
  simp only [map_neg, sectionRes_sectionRes, sub_neg_eq_add, neg_add_eq_sub]
  exact e

end AlgebraicGeometry.Scheme.Modules
