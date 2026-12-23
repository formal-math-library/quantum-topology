import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Partners
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.TwoOpens

/-!
# The lattice of a modification on two affine opens

On the disc along an ideal sheaf let the sections of a bundle that are multiples by a power of the
ideal have partners among those of a second.  Their partners are the lattice in the second bundle;
sections of the latter on two affine opens with difference on the overlap in the lattice have one
class modulo the lattice on the disc.

## Main results

* `LanglandsSpectral.discImage`
* `LanglandsSpectral.comparisonHom_mem_discImage_iff`
* `LanglandsSpectral.exists_class`, `LanglandsSpectral.class_unique`,
  `LanglandsSpectral.exists_pair_of_class`, `LanglandsSpectral.exists_sub_mem_discImage`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y D Y₀ D₀ : Over (Spec (CommRingCat.of k))} {j : D ⟶ Y} {ι : Y₀ ⟶ Y} {κ : D₀ ⟶ D} {j₀ : D₀ ⟶ Y₀}
  {P P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {P₀ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₀}
  {Q Q' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) D}
  {Q₀ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) D₀}
  (V : FDComod.{u, u} k H) (d : MapOver κ Q₀ Q) (d' : MapOver κ Q₀ Q')
  (J : D.left.IdealSheafData)

/-- The sections of the second bundle on an affine open of the disc that are partners of multiples
by the ideal of sections of the first. -/
def discImage (A : D.left.affineOpens) : Submodule Γ(D.left, A.1) Γ(Q'.associatedBundle V, A.1) :=
  ((J.ideal A • (⊤ : Submodule Γ(D.left, A.1) Γ(Q.associatedBundle V, A.1))).prod ⊤ ⊓
    partners d d' V A.1).map (LinearMap.snd _ _ _)

variable {V d d' J}

/-- A section is in the image when it has such a partner. -/
theorem mem_discImage {A : D.left.affineOpens} {n' : Γ(Q'.associatedBundle V, A.1)} :
    n' ∈ discImage V d d' J A ↔
      ∃ n ∈ J.ideal A • (⊤ : Submodule Γ(D.left, A.1) Γ(Q.associatedBundle V, A.1)),
        (n, n') ∈ partners d d' V A.1 := by
  constructor
  · rintro ⟨⟨n, n''⟩, ⟨⟨hn, -⟩, hp⟩, rfl⟩
    exact ⟨n, hn, hp⟩
  · rintro ⟨n, hn, hp⟩
    exact ⟨(n, n'), ⟨⟨hn, trivial⟩, hp⟩, rfl⟩

/-- Multiples by an ideal sheaf restrict to multiples. -/
theorem res_mem_smul {A B : D.left.affineOpens} (h : B.1 ≤ A.1)
    {n : Γ(Q.associatedBundle V, A.1)}
    (hn : n ∈ J.ideal A • (⊤ : Submodule Γ(D.left, A.1) Γ(Q.associatedBundle V, A.1))) :
    (Q.associatedBundle V).res h n ∈
      J.ideal B • (⊤ : Submodule Γ(D.left, B.1) Γ(Q.associatedBundle V, B.1)) := by
  refine Submodule.smul_induction_on hn (fun r hr x _ => ?_) fun x y hx hy => ?_
  · rw [Scheme.Modules.res_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← J.map_ideal (U := B) (V := A) h]
    exact Ideal.mem_map_of_mem _ hr
  · rw [res_add]
    exact add_mem hx hy

/-- The image restricts into the image. -/
theorem res_mem_discImage {A B : D.left.affineOpens} (h : B.1 ≤ A.1)
    {n' : Γ(Q'.associatedBundle V, A.1)} (hn : n' ∈ discImage V d d' J A) :
    (Q'.associatedBundle V).res h n' ∈ discImage V d d' J B := by
  obtain ⟨n, hn, hp⟩ := mem_discImage.1 hn
  exact mem_discImage.2 ⟨_, res_mem_smul h hn, partners_res V h hp⟩

/-- Every multiple on every affine open has a partner once those on the whole disc have. -/
theorem exists_partner_of_top [IsAffine D.left]
    (h : ∀ n ∈ J.ideal ⟨⊤, isAffineOpen_top D.left⟩ •
      (⊤ : Submodule Γ(D.left, ⊤) Γ(Q.associatedBundle V, ⊤)),
      ∃ n', (n, n') ∈ partners d d' V ⊤)
    {A : D.left.affineOpens} {n : Γ(Q.associatedBundle V, A.1)}
    (hn : n ∈ J.ideal A • (⊤ : Submodule Γ(D.left, A.1) Γ(Q.associatedBundle V, A.1))) :
    ∃ n', (n, n') ∈ partners d d' V A.1 :=
  exists_agree_of_forall_top d d' V J h A.2 hn

variable {I : Y.left.IdealSheafData} (hI : IsDiscAlong j I)
  [IsOpenImmersion ι.left] [IsOpenImmersion κ.left]
  (hι : ι.left.opensRange = I.support.compl)
  (hκ : κ.left.opensRange = j.left ⁻¹ᵁ I.support.compl) (hsq : j₀ ≫ ι = κ ≫ j)
  {e : MapOver ι P₀ P} {e' : MapOver ι P₀ P'} {m : MapOver j Q P} {m' : MapOver j Q' P'}
  {m₀ : MapOver j₀ Q₀ P₀}
  (hm : m₀.hom ≫ e.hom = d.hom ≫ m.hom) (hm' : m₀.hom ≫ e'.hom = d'.hom ≫ m'.hom) {M : ℕ}

/-- The inverse image of an affine open on the disc. -/
abbrev discOpen (hI : IsDiscAlong j I) (W : Y.left.affineOpens) : D.left.affineOpens :=
  ⟨j.left ⁻¹ᵁ W.1, have := hI.isAffineHom; W.2.preimage j.left⟩

include hI hι hκ hsq hm hm' in
/-- **A section on the curve lands in the image on the disc exactly when it is the partner of a
multiple by the power of the ideal.** -/
theorem comparisonHom_mem_discImage_iff (W : Y.left.affineOpens)
    (s' : Γ(P'.associatedBundle V, W.1)) :
    comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W.1)) s' ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W) ↔
      ∃ s ∈ (I ^ M).ideal W • (⊤ : Submodule Γ(Y.left, W.1) Γ(P.associatedBundle V, W.1)),
        (s, s') ∈ partners e e' V W.1 := by
  refine ⟨fun h => ?_, fun ⟨s, hs, hp⟩ => ?_⟩
  · obtain ⟨x, hx, hp⟩ := mem_discImage.1 h
    obtain ⟨s, hs, hms⟩ := hI.exists_partner V hsq hι hκ hm' hm
      ((mem_partners_comm V).1 hp)
    refine ⟨s, (hI.comparisonHom_mem_iff m V W.2 (discOpen hI W).2 M s).1 ?_,
      (mem_partners_comm V).1 hs⟩
    rwa [hms]
  · have hs' := comparisonHom_mem_smul m V (I ^ M) W.2 (discOpen hI W).2 hs
    have hp' := partners_comparisonHom (m := m) (m' := m') (d := d) (d' := d') V hsq hm hm' hp
    exact (mem_discImage (A := discOpen hI W)).2
      ⟨comparisonHom m V (le_refl (j.left ⁻¹ᵁ W.1)) s, hs', hp'⟩

variable [IsAffine D.left] (hlat : ∀ n ∈ ((I ^ M).comap j.left).ideal ⟨⊤, isAffineOpen_top D.left⟩ •
    (⊤ : Submodule Γ(D.left, ⊤) Γ(Q.associatedBundle V, ⊤)), ∃ n', (n, n') ∈ partners d d' V ⊤)

include hI hι hκ hsq hm hm' hlat in
/-- A multiple by the power of the ideal has exactly one partner on the curve. -/
theorem existsUnique_partner (W : Y.left.affineOpens)
    {s : Γ(P.associatedBundle V, W.1)}
    (hs : s ∈ (I ^ M).ideal W • (⊤ : Submodule Γ(Y.left, W.1) Γ(P.associatedBundle V, W.1))) :
    ∃! s', (s, s') ∈ partners e e' V W.1 := by
  obtain ⟨n', hn'⟩ := exists_partner_of_top hlat (A := discOpen hI W)
    (comparisonHom_mem_smul m V (I ^ M) W.2 (discOpen hI W).2 hs)
  obtain ⟨s', hs', -⟩ := hI.exists_partner V hsq hι hκ hm hm' hn'
  exact ⟨s', hs', fun t ht => hI.eq_of_mem_partners V hι ht hs'⟩

section Pair

variable {W : Y.left.Opens} (hW : IsAffineOpen (j.left ⁻¹ᵁ W)) {W₀ W₁ W₀₁ : Y.left.affineOpens}
  (h₀ : W₀.1 ≤ W) (h₁ : W₁.1 ≤ W) (hcov : W ≤ W₀.1 ⊔ W₁.1) (h₀₁₀ : W₀₁.1 ≤ W₀.1)
  (h₀₁₁ : W₀₁.1 ≤ W₁.1) (hinf : W₀.1 ⊓ W₁.1 ≤ W₀₁.1)

include hI hκ hlat hW h₀ h₁ hcov hinf in
/-- The image on the overlap consists of differences of the images on the two opens. -/
theorem exists_discImage_sub 
    {x : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W₀₁.1)}
    (hx : x ∈ discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀₁)) :
    ∃ x₀ ∈ discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀),
      ∃ x₁ ∈ discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₁),
        (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₁) x₁ -
          (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₀) x₀ = x := by
  obtain ⟨n, hn, hp⟩ := mem_discImage.1 hx
  have := Q.isQuasicoherent_associatedBundle V
  obtain ⟨n₀, n₁, hn₀, hn₁, e₁⟩ := exists_res_sub_res_smul (Q.associatedBundle V) hW
    (discOpen hI W₀).2 (discOpen hI W₁).2 (discOpen hI W₀₁).2 (j.left.preimage_mono h₀)
    (j.left.preimage_mono h₁) (j.left.preimage_mono hcov) (j.left.preimage_mono h₀₁₀)
    (j.left.preimage_mono h₀₁₁) (j.left.preimage_mono hinf) _ hn
  obtain ⟨x₀, hx₀⟩ := exists_partner_of_top hlat (A := discOpen hI W₀) hn₀
  obtain ⟨x₁, hx₁⟩ := exists_partner_of_top hlat (A := discOpen hI W₁) hn₁
  refine ⟨x₀, mem_discImage.2 ⟨n₀, hn₀, hx₀⟩, x₁, mem_discImage.2 ⟨n₁, hn₁, hx₁⟩, ?_⟩
  have h := sub_mem (partners_res V (j.left.preimage_mono h₀₁₁) hx₁)
    (partners_res V (j.left.preimage_mono h₀₁₀) hx₀)
  rw [Prod.mk_sub_mk, e₁] at h
  exact hI.injective_on_punctured V hκ d'
    (((mem_partners (V := V)).1 h).symm.trans ((mem_partners (V := V)).1 hp))

include hI hκ hlat hW h₀ h₁ hcov h₀₁₀ h₀₁₁ hinf in
/-- **Two sections on the disc with difference in the image on the overlap come, modulo the
images, from one on the union.** -/
theorem exists_class (n₀ : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W₀.1))
    (n₁ : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W₁.1))
    (h : (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₁) n₁ -
      (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₀) n₀ ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀₁)) :
    ∃ n, (Q'.associatedBundle V).res (j.left.preimage_mono h₀) n - n₀ ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀) ∧
      (Q'.associatedBundle V).res (j.left.preimage_mono h₁) n - n₁ ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₁) := by
  obtain ⟨x₀, hx₀, x₁, hx₁, e₁⟩ :=
    exists_discImage_sub hI hκ hlat hW h₀ h₁ hcov h₀₁₀ h₀₁₁ hinf h
  let F : TopCat.Sheaf Ab.{u} D.left :=
    ⟨(Q'.associatedBundle V).presheaf, (Q'.associatedBundle V).isSheaf⟩
  obtain ⟨n, hn₀, hn₁⟩ : ∃ n : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W),
      (Q'.associatedBundle V).res (j.left.preimage_mono h₀) n = n₀ - x₀ ∧
        (Q'.associatedBundle V).res (j.left.preimage_mono h₁) n = n₁ - x₁ := by
    let U : ULift.{u} Bool → D.left.Opens :=
      fun b => Bool.rec (j.left ⁻¹ᵁ W₀.1) (j.left ⁻¹ᵁ W₁.1) b.down
    let sf : ∀ b, F.obj.obj (op (U b)) := fun b => by
      rcases b with ⟨_ | _⟩
      · exact (n₀ - x₀ : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W₀.1))
      · exact (n₁ - x₁ : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W₁.1))
    have e : (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₁) (n₁ - x₁) =
        (Q'.associatedBundle V).res (j.left.preimage_mono h₀₁₀) (n₀ - x₀) := by
      rw [res_sub, res_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 e₁.symm
    have hle : ∀ b, U b ≤ j.left ⁻¹ᵁ W := fun b => by
      rcases b with ⟨_ | _⟩ <;> exact j.left.preimage_mono ‹_›
    obtain ⟨n, hn, -⟩ := F.existsUnique_gluing' U (j.left ⁻¹ᵁ W) (fun b => homOfLE (hle b))
      ((j.left.preimage_mono hcov).trans (sup_le (le_iSup U ⟨false⟩) (le_iSup U ⟨true⟩))) sf
      (fun a b => by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · rfl
        · have e' := congrArg ((Q'.associatedBundle V).res
            (j.left.preimage_mono hinf : j.left ⁻¹ᵁ W₀.1 ⊓ j.left ⁻¹ᵁ W₁.1 ≤ j.left ⁻¹ᵁ W₀₁.1)) e
          rw [Scheme.Modules.res_res, Scheme.Modules.res_res] at e'
          exact e'.symm
        · have e' := congrArg ((Q'.associatedBundle V).res
            ((inf_comm _ _).le.trans (j.left.preimage_mono hinf) :
              j.left ⁻¹ᵁ W₁.1 ⊓ j.left ⁻¹ᵁ W₀.1 ≤ j.left ⁻¹ᵁ W₀₁.1)) e
          rw [Scheme.Modules.res_res, Scheme.Modules.res_res] at e'
          exact e'
        · rfl)
    exact ⟨n, hn ⟨false⟩, hn ⟨true⟩⟩
  refine ⟨n, ?_, ?_⟩
  · rw [hn₀, sub_sub_cancel_left]
    exact neg_mem hx₀
  · rw [hn₁, sub_sub_cancel_left]
    exact neg_mem hx₁

include hI hκ hcov in
omit [IsAffine D.left] in
/-- **The image on the union is what is in the images on the two opens.** -/
theorem class_unique {n : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W)}
    (hn₀ : (Q'.associatedBundle V).res (j.left.preimage_mono h₀) n ∈
      discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀))
    (hn₁ : (Q'.associatedBundle V).res (j.left.preimage_mono h₁) n ∈
      discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₁)) :
    n ∈ discImage V d d' ((I ^ M).comap j.left) ⟨j.left ⁻¹ᵁ W, hW⟩ := by
  obtain ⟨y₀, hy₀, hp₀⟩ := mem_discImage.1 hn₀
  obtain ⟨y₁, hy₁, hp₁⟩ := mem_discImage.1 hn₁
  let F : TopCat.Sheaf Ab.{u} D.left :=
    ⟨(Q.associatedBundle V).presheaf, (Q.associatedBundle V).isSheaf⟩
  let U : ULift.{u} Bool → D.left.Opens :=
    fun b => Bool.rec (j.left ⁻¹ᵁ W₀.1) (j.left ⁻¹ᵁ W₁.1) b.down
  let sf : ∀ b, F.obj.obj (op (U b)) := fun b => by
    rcases b with ⟨_ | _⟩
    · exact y₀
    · exact y₁
  have hle : ∀ b, U b ≤ j.left ⁻¹ᵁ W := fun b => by
    rcases b with ⟨_ | _⟩ <;> exact j.left.preimage_mono ‹_›
  have hUcov : j.left ⁻¹ᵁ W ≤ ⨆ b, U b :=
    (j.left.preimage_mono hcov).trans (sup_le (le_iSup U ⟨false⟩) (le_iSup U ⟨true⟩))
  have key : (Q.associatedBundle V).res
        (inf_le_left : j.left ⁻¹ᵁ W₀.1 ⊓ j.left ⁻¹ᵁ W₁.1 ≤ j.left ⁻¹ᵁ W₀.1) y₀ =
      (Q.associatedBundle V).res inf_le_right y₁ := by
    refine hI.injective_on_punctured V hκ d (W := W₀.1 ⊓ W₁.1) ?_
    have a₀ := (mem_partners (V := V)).1 (partners_res V
      (inf_le_left : j.left ⁻¹ᵁ W₀.1 ⊓ j.left ⁻¹ᵁ W₁.1 ≤ j.left ⁻¹ᵁ W₀.1) hp₀)
    have a₁ := (mem_partners (V := V)).1 (partners_res V
      (inf_le_right : j.left ⁻¹ᵁ W₀.1 ⊓ j.left ⁻¹ᵁ W₁.1 ≤ j.left ⁻¹ᵁ W₁.1) hp₁)
    refine a₀.trans (Eq.trans ?_ a₁.symm)
    rw [Scheme.Modules.res_res, Scheme.Modules.res_res]
  obtain ⟨y, hy, -⟩ := F.existsUnique_gluing' U (j.left ⁻¹ᵁ W) (fun b => homOfLE (hle b)) hUcov sf
    (fun a b => by
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · rfl
      · exact key
      · have e' := congrArg ((Q.associatedBundle V).res
          ((inf_comm _ _).le : j.left ⁻¹ᵁ W₁.1 ⊓ j.left ⁻¹ᵁ W₀.1 ≤ _)) key
        rw [Scheme.Modules.res_res, Scheme.Modules.res_res] at e'
        exact e'.symm
      · rfl)
  refine mem_discImage.2 ⟨y, ?_, ?_⟩
  · refine mem_smul_of_forall_res_mem Q V _ hW U (fun b => ?_) hle hUcov fun b => ?_
    · rcases b with ⟨_ | _⟩
      exacts [(discOpen hI W₀).2, (discOpen hI W₁).2]
    · rcases b with ⟨_ | _⟩
      · rw [show (Q.associatedBundle V).res (hle ⟨false⟩) y = y₀ from hy ⟨false⟩]
        exact hy₀
      · rw [show (Q.associatedBundle V).res (hle ⟨true⟩) y = y₁ from hy ⟨true⟩]
        exact hy₁
  · refine mem_partners_of_locally V U hle hUcov fun b => ?_
    rcases b with ⟨_ | _⟩
    · rw [show (Q.associatedBundle V).res (hle ⟨false⟩) y = y₀ from hy ⟨false⟩]
      exact hp₀
    · rw [show (Q.associatedBundle V).res (hle ⟨true⟩) y = y₁ from hy ⟨true⟩]
      exact hp₁

variable {M' : ℕ} [Y.left.IsSeparated]
  (hlat' : ∀ n' ∈ ((I ^ M').comap j.left).ideal ⟨⊤, isAffineOpen_top D.left⟩ •
    (⊤ : Submodule Γ(D.left, ⊤) Γ(Q'.associatedBundle V, ⊤)),
      n' ∈ discImage V d d' ((I ^ M).comap j.left) ⟨⊤, isAffineOpen_top D.left⟩)

include hlat' in
omit [IsOpenImmersion κ.left] [Y.left.IsSeparated] in
/-- Multiples by a higher power on affine opens are in the image. -/
theorem mem_discImage_of_mem_smul {A : D.left.affineOpens}
    {n' : Γ(Q'.associatedBundle V, A.1)}
    (hn : n' ∈ ((I ^ M').comap j.left).ideal A •
      (⊤ : Submodule Γ(D.left, A.1) Γ(Q'.associatedBundle V, A.1))) :
    n' ∈ discImage V d d' ((I ^ M).comap j.left) A := by
  have := Q'.isQuasicoherent_associatedBundle V
  have hbc := Scheme.Modules.isBaseChangeMap_res (Q'.associatedBundle V)
    (isAffineOpen_top D.left) A.2 le_top
  rw [← Scheme.IdealSheafData.map_ideal _ (U := A) (V := ⟨⊤, isAffineOpen_top D.left⟩)
    (le_top : A.1 ≤ ⊤), Ideal.map, ← hbc.span_range, Submodule.span_smul_span] at hn
  refine Submodule.span_le.2 ?_ hn
  intro x hx
  obtain ⟨_, ⟨r, hr, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
  have h := res_mem_discImage (B := A) (le_top : A.1 ≤ ⊤)
    (hlat' _ (Submodule.smul_mem_smul hr (Submodule.mem_top (x := y))))
  rw [Scheme.Modules.res_smul] at h
  exact h

include hI hlat' in
omit [IsOpenImmersion κ.left] in
/-- Modulo the image, sections on the disc come from the curve. -/
theorem exists_sub_mem_discImage (m' : MapOver j Q' P') (W : Y.left.affineOpens)
    (n : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W.1)) :
    ∃ s, comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W.1)) s - n ∈
      discImage V d d' ((I ^ M).comap j.left) (discOpen hI W) := by
  obtain ⟨s, hs⟩ := hI.exists_comparisonHom_sub_mem m' V W.2 (discOpen hI W).2 M' n
  exact ⟨s, mem_discImage_of_mem_smul hlat' hs⟩

include hI hlat' h₀₁₀ h₀₁₁ in
omit [IsOpenImmersion κ.left] in
/-- Every section on the union is the class of a pair on the curve. -/
theorem exists_pair_of_class (m' : MapOver j Q' P')
    (n : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W)) :
    ∃ (s₀ : Γ(P'.associatedBundle V, W₀.1)) (s₁ : Γ(P'.associatedBundle V, W₁.1)),
      (Q'.associatedBundle V).res (j.left.preimage_mono h₀) n -
          comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W₀.1)) s₀ ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀) ∧
      (Q'.associatedBundle V).res (j.left.preimage_mono h₁) n -
          comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W₁.1)) s₁ ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₁) ∧
      comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W₀₁.1))
          ((P'.associatedBundle V).res h₀₁₁ s₁ - (P'.associatedBundle V).res h₀₁₀ s₀) ∈
        discImage V d d' ((I ^ M).comap j.left) (discOpen hI W₀₁) := by
  obtain ⟨s₀, hs₀⟩ := exists_sub_mem_discImage hI hlat' m' W₀
    ((Q'.associatedBundle V).res (j.left.preimage_mono h₀) n)
  obtain ⟨s₁, hs₁⟩ := exists_sub_mem_discImage hI hlat' m' W₁
    ((Q'.associatedBundle V).res (j.left.preimage_mono h₁) n)
  refine ⟨s₀, s₁, by simpa using neg_mem hs₀, by simpa using neg_mem hs₁, ?_⟩
  have h := sub_mem (res_mem_discImage (B := discOpen hI W₀₁) (j.left.preimage_mono h₀₁₁) hs₁)
    (res_mem_discImage (B := discOpen hI W₀₁) (j.left.preimage_mono h₀₁₀) hs₀)
  rw [res_sub, res_sub, Scheme.Modules.res_res, Scheme.Modules.res_res, res_comparisonHom,
    res_comparisonHom, sub_sub_sub_cancel_right, ← map_sub] at h
  exact h

end Pair

end LanglandsSpectral

end
