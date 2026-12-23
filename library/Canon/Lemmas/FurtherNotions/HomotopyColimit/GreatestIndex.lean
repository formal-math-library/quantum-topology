/-
Homotopy colimits over a preorder with a greatest element.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim

/-!
# Homotopy colimits over a preorder with a greatest element

If the index `t` is greatest, then every sequence `x₀ ≤ ⋯ ≤ xₘ` can be continued by `t`.  This
contracts the rows of the homotopy colimit to the complex at `t`.

## Main results

* `FurtherNotions.HomotopyColimit.quasiIso_hocolimDesc_greatest`.
-/

open CategoryTheory Limits Simplicial ChainFactorization FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.HomotopyColimit

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]
  (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) {t : P} (ht : ∀ x, x ≤ t)

/-- The maps to the complex at a greatest index. -/
def greatestCocone : Cocone F where
  pt := F.obj t
  ι := { app x := F.map (homOfLE (ht x))
         naturality x y f := by
          rw [← F.map_comp]
          exact (Category.comp_id _).symm }

/-- The sequence that is continued by a greatest index. -/
def continued {m : ℕ} (σ : Fin (m + 1) →o P) : Fin (m + 2) →o P where
  toFun := Fin.snoc (α := fun _ => P) σ t
  monotone' i j h := by
    induction j using Fin.lastCases with
    | last => exact (ht _).trans_eq (Fin.snoc_last (α := fun _ => P) t σ).symm
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => simpa using σ.monotone (Fin.castSucc_le_castSucc_iff.1 h)

theorem continued_castSucc {m : ℕ} (σ : Fin (m + 1) →o P) (i : Fin (m + 1)) :
    continued ht σ i.castSucc = σ i :=
  Fin.snoc_castSucc (α := fun _ => P) t σ i

theorem le_continued {m : ℕ} (σ : Fin (m + 1) →o P) : σ 0 ≤ continued ht σ 0 :=
  (continued_castSucc ht σ 0).ge

theorem le_const (x : P) : x ≤ OrderHom.const (Fin 1) x 0 := le_refl x

theorem le_face {m : ℕ} (σ : Fin (m + 2) →o P) (i : Fin (m + 2)) :
    σ 0 ≤ σ.comp (SimplexCategory.δ i).toOrderHom 0 :=
  σ.monotone (Fin.zero_le _)

/-- Omitting the last index gives the sequence back. -/
theorem continued_comp_last {m : ℕ} (σ : Fin (m + 1) →o P) :
    (continued ht σ).comp (SimplexCategory.δ (Fin.last (m + 1))).toOrderHom = σ := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  exact (congrArg (continued ht σ) (Fin.succAbove_last_apply i)).trans (continued_castSucc ht σ i)

/-- Omitting another index commutes with the continuation. -/
theorem continued_comp_castSucc {m : ℕ} (σ : Fin (m + 2) →o P) (j : Fin (m + 2)) :
    (continued ht σ).comp (SimplexCategory.δ j.castSucc).toOrderHom =
      continued ht (σ.comp (SimplexCategory.δ j).toOrderHom) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    exact (congrArg (continued ht σ) (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j))).trans
      ((Fin.snoc_last (α := fun _ => P) t σ).trans (Fin.snoc_last (α := fun _ => P) t _).symm)
  | cast i =>
    exact (congrArg (continued ht σ) (Fin.castSucc_succAbove_castSucc)).trans
      ((continued_castSucc ht σ _).trans
        (continued_castSucc ht (σ.comp (SimplexCategory.δ j).toOrderHom) i).symm)

section Rows

variable (q : ℕ)

/-- The inclusion at a sequence `τ`, after the map from an index below it. -/
def inclFrom {a : P} {m : ℕ} (τ : Fin (m + 1) →o P) (h : a ≤ τ 0) :
    (F.obj a).X q ⟶ sequenceTerm F m q :=
  (F.map (homOfLE h)).f q ≫ sequenceIncl F τ q

variable {F}

theorem inclFrom_self {m : ℕ} (σ : Fin (m + 1) →o P) :
    inclFrom F q σ le_rfl = sequenceIncl F σ q :=
  (congrArg (fun f => HomologicalComplex.Hom.f f q ≫ _) (F.map_id _)).trans (Category.id_comp _)

theorem map_inclFrom {a b : P} {m : ℕ} {τ : Fin (m + 1) →o P} (h : a ≤ b) (h' : b ≤ τ 0) :
    (F.map (homOfLE h)).f q ≫ inclFrom F q τ h' = inclFrom F q τ (h.trans h') := by
  rw [inclFrom, ← Category.assoc, ← HomologicalComplex.comp_f, ← F.map_comp]
  rfl

theorem hom_ext {m : ℕ} {A : ModuleCat.{w} K} {f g : sequenceTerm F m q ⟶ A}
    (h : ∀ σ, inclFrom F q σ le_rfl ≫ f = inclFrom F q σ le_rfl ≫ g) : f = g :=
  sequenceTerm_hom_ext q fun σ => by simpa only [inclFrom_self] using h σ

variable (F) in
/-- The faces of the sequences. -/
def face (m : ℕ) (i : Fin (m + 2)) : sequenceTerm F (m + 1) q ⟶ sequenceTerm F m q :=
  ((sequenceObject F).δ i).f q

theorem inclFrom_face {a : P} {m : ℕ} (σ : Fin (m + 2) →o P) (h : a ≤ σ 0) (i : Fin (m + 2)) :
    inclFrom F q σ h ≫ face F q m i = inclFrom F q (σ.comp (SimplexCategory.δ i).toOrderHom)
      (h.trans (le_face σ i)) := by
  have e : sequenceIncl F σ q ≫ face F q m i =
      inclFrom F q (σ.comp (SimplexCategory.δ i).toOrderHom) (le_face σ i) :=
    (HomologicalComplex.comp_f _ _ q).symm.trans
      ((congrArg (fun f => HomologicalComplex.Hom.f f q) (Sigma.ι_desc _ _)).trans
        (HomologicalComplex.comp_f _ _ q))
  rw [inclFrom, Category.assoc, e, map_inclFrom]

variable (F) in
/-- The continuation of all sequences. -/
def contraction (m : ℕ) : sequenceTerm F m q ⟶ sequenceTerm F (m + 1) q :=
  Cofan.IsColimit.desc (isColimitSequenceTerm q m) fun σ =>
    inclFrom F q (continued ht σ) (le_continued ht σ)

theorem inclFrom_contraction {a : P} {m : ℕ} (σ : Fin (m + 1) →o P) (h : a ≤ σ 0) :
    inclFrom F q σ h ≫ contraction F ht q m =
      inclFrom F q (continued ht σ) (h.trans (le_continued ht σ)) := by
  have e : sequenceIncl F σ q ≫ contraction F ht q m =
      inclFrom F q (continued ht σ) (le_continued ht σ) :=
    Cofan.IsColimit.fac (isColimitSequenceTerm q m) _ σ
  rw [inclFrom, Category.assoc, e, map_inclFrom]

theorem contraction_face_last (m : ℕ) :
    contraction F ht q m ≫ face F q m (Fin.last (m + 1)) = 𝟙 _ := by
  refine hom_ext q fun σ => ?_
  rw [← Category.assoc, inclFrom_contraction, inclFrom_face, Category.comp_id]
  congr 1
  exact continued_comp_last ht σ

theorem contraction_face_castSucc (m : ℕ) (j : Fin (m + 2)) :
    contraction F ht q (m + 1) ≫ face F q (m + 1) j.castSucc =
      face F q m j ≫ contraction F ht q m := by
  refine hom_ext q fun σ => ?_
  rw [← Category.assoc, inclFrom_contraction, inclFrom_face, ← Category.assoc, inclFrom_face,
    inclFrom_contraction]
  congr 1
  exact continued_comp_castSucc ht σ j

variable (F) in
/-- The alternating sum of the faces. -/
def faceSum (m : ℕ) : sequenceTerm F (m + 1) q ⟶ sequenceTerm F m q :=
  ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • face F q m i

/-- The differential of the rows is the alternating sum of the faces. -/
theorem row_d (m : ℕ) (z : sequenceTerm F (m + 1) q) :
    ((sequenceBicomplex F).X q).d (m + 1) m z = faceSum F q m z := by
  let φ : ((sequenceObject F).obj (.op ⦋m + 1⦌) ⟶ (sequenceObject F).obj (.op ⦋m⦌)) →+
      (sequenceTerm F (m + 1) q ⟶ sequenceTerm F m q) := HomologicalComplex.Hom.fAddMonoidHom q
  exact congr($((congrArg φ (AlgebraicTopology.alternatingFaceMapComplex_obj_d _ m)).trans
    ((map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul φ _ _))) z)

/-- The continuation contracts the rows. -/
theorem contraction_faceSum (m : ℕ) : contraction F ht q (m + 1) ≫ faceSum F q (m + 1) =
    faceSum F q m ≫ contraction F ht q m + (-1 : ℤ) ^ (m + 2) • 𝟙 _ := by
  rw [faceSum, faceSum, Preadditive.comp_sum, Fin.sum_univ_castSucc, Preadditive.sum_comp]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, contraction_face_castSucc]
    rfl
  · rw [Preadditive.comp_zsmul, contraction_face_last]
    rfl

variable (F) in
/-- The map from the sequences with one term to the complex at the greatest index. -/
def toGreatest : sequenceTerm F 0 q ⟶ (F.obj t).X q := (pointDesc (greatestCocone F ht)).f q

theorem inclFrom_toGreatest {a : P} (σ : Fin 1 →o P) (h : a ≤ σ 0) :
    inclFrom F q σ h ≫ toGreatest F ht q = (F.map (homOfLE (ht a))).f q := by
  have e : sequenceIncl F σ q ≫ toGreatest F ht q = (F.map (homOfLE (ht (σ 0)))).f q :=
    (HomologicalComplex.comp_f _ _ q).symm.trans
      (congrArg (fun f => HomologicalComplex.Hom.f f q) (Sigma.ι_desc _ σ))
  rw [inclFrom, Category.assoc, e, ← HomologicalComplex.comp_f, ← F.map_comp]
  rfl

/-- The continuation contracts the sequences with one term to the greatest index. -/
theorem contraction_faceSum_zero : contraction F ht q 0 ≫ faceSum F q 0 =
    toGreatest F ht q ≫ inclFrom F q (OrderHom.const (Fin 1) t) (le_const t) - 𝟙 _ := by
  have e : contraction F ht q 0 ≫ face F q 0 0 =
      toGreatest F ht q ≫ inclFrom F q (OrderHom.const (Fin 1) t) (le_const t) := by
    refine hom_ext q fun σ => ?_
    rw [← Category.assoc, inclFrom_contraction, inclFrom_face, ← Category.assoc,
      inclFrom_toGreatest, map_inclFrom]
    congr 1
  rw [faceSum, Fin.sum_univ_two, Preadditive.comp_add, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, e, show (1 : Fin 2) = Fin.last 1 from rfl, contraction_face_last]
  simp [sub_eq_add_neg]

include ht in
/-- The rows are exact. -/
theorem exists_faceSum_eq (m : ℕ) (z : sequenceTerm F (m + 1) q) (hz : faceSum F q m z = 0) :
    ∃ w, faceSum F q (m + 1) w = z := by
  have h : faceSum F q (m + 1) (contraction F ht q (m + 1) z) =
      contraction F ht q m (faceSum F q m z) + (-1 : ℤ) ^ (m + 2) • z :=
    congr($(contraction_faceSum ht q m) z)
  refine ⟨(-1 : ℤ) ^ (m + 2) • contraction F ht q (m + 1) z, ?_⟩
  rw [map_zsmul, h, hz, map_zero, zero_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
    one_smul]

/-- The rows are exact at the sequences with one term. -/
theorem exists_faceSum_zero_eq (z : sequenceTerm F 0 q) (hz : toGreatest F ht q z = 0) :
    ∃ w, faceSum F q 0 w = z := by
  have h : faceSum F q 0 (contraction F ht q 0 z) =
      inclFrom F q (OrderHom.const (Fin 1) t) (le_const t) (toGreatest F ht q z) - z :=
    congr($(contraction_faceSum_zero ht q) z)
  exact ⟨-contraction F ht q 0 z, by rw [map_neg, h, hz, map_zero, zero_sub, neg_neg]⟩

theorem toGreatest_surjective : Function.Surjective (toGreatest F ht q) := fun b =>
  ⟨inclFrom F q (OrderHom.const (Fin 1) t) (le_const t) b,
    (congr($(inclFrom_toGreatest ht q (OrderHom.const (Fin 1) t) (le_const t)) b)).trans
      congr(HomologicalComplex.Hom.f $(F.map_id t) q b)⟩

end Rows

/-- **A greatest index.**  The homotopy colimit is quasi-isomorphic to the complex there. -/
theorem quasiIso_hocolimDesc_greatest : QuasiIso (hocolimDesc (greatestCocone F ht)) := by
  let c := greatestCocone F ht
  have haug (q) (z) : rowAugmentation (hocolimDesc c) q z = toGreatest F ht q z :=
    congr($(ιTotal_zero_hocolimDesc c q) z)
  refine quasiIso_of_exact_rows (hocolimDesc c) (ιTotal_hocolimDesc c) (fun q m z hz => ?_)
    (fun q z hz => ?_) fun q b => ?_
  · obtain ⟨w, hw⟩ := exists_faceSum_eq ht q m z ((row_d q m z).symm.trans hz)
    exact ⟨w, (row_d q (m + 1) w).trans hw⟩
  · obtain ⟨w, hw⟩ := exists_faceSum_zero_eq ht q z ((haug q z).symm.trans hz)
    exact ⟨w, (row_d q 0 w).trans hw⟩
  · obtain ⟨z, hz⟩ := toGreatest_surjective ht q b
    exact ⟨z, (haug q z).trans hz⟩

end FurtherNotions.HomotopyColimit

end
