import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.LanglandsSpectral.HK.ComparisonOpen
import Canon.Lemmas.LanglandsSpectral.HK.DiscCurve

/-!
# Modifications seen on the disc

Two torsors on the curve with one restriction off the support of an ideal sheaf `I` have inverse
images on the disc with one restriction to the punctured disc.  If there the multiples by `I ^ e`
of the sections of an associated bundle of the first agree with sections of the second, then so do
those on every affine open of the curve.

## Main results

* `LanglandsSpectral.comparisonHom_agree`
* `LanglandsSpectral.IsDiscAlong.existsUnique_modification`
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
  (e : MapOver ι P₀ P) (e' : MapOver ι P₀ P') (d : MapOver κ Q₀ Q) (d' : MapOver κ Q₀ Q')
  (m : MapOver j Q P) (m' : MapOver j Q' P') (m₀ : MapOver j₀ Q₀ P₀)
  (V : FDComod.{u, u} k H) (hsq : j₀ ≫ ι = κ ≫ j)

include hsq in
/-- The inverse images of an open of the curve along the two sides of the square. -/
theorem preimage_preimage_eq (W : Y.left.Opens) :
    κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W) = j₀.left ⁻¹ᵁ (ι.left ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Over.comp_left,
    hsq]

variable {e e' d d' m m' m₀}

include hsq in
/-- Sections of the two torsors that agree off the support agree on the punctured disc. -/
theorem comparisonHom_agree (hm : m₀.hom ≫ e.hom = d.hom ≫ m.hom)
    (hm' : m₀.hom ≫ e'.hom = d'.hom ≫ m'.hom) {W : Y.left.Opens}
    {s : Γ(P.associatedBundle V, W)} {s' : Γ(P'.associatedBundle V, W)}
    (h : comparisonHom e V (le_refl (ι.left ⁻¹ᵁ W)) s =
      comparisonHom e' V (le_refl (ι.left ⁻¹ᵁ W)) s') :
    comparisonHom d V (le_refl (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)))
        (comparisonHom m V (le_refl (j.left ⁻¹ᵁ W)) s) =
      comparisonHom d' V (le_refl (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)))
        (comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W)) s') := by
  have hle := (preimage_preimage_eq hsq W).le
  rw [comparisonHom_square V m d e m₀ hm.symm le_rfl le_rfl le_rfl hle, h]
  exact comparisonHom_square V e' m₀ m' d' hm' le_rfl hle le_rfl le_rfl s'

variable (d d') in
/-- If the multiples by an ideal of the sections on the whole affine disc agree on the punctured
disc with sections of the other torsor, so do those on every affine open of the disc. -/
theorem exists_agree_of_forall_top [IsAffine D.left] (J : D.left.IdealSheafData)
    (h : ∀ n ∈ J.ideal ⟨⊤, isAffineOpen_top D.left⟩ •
        (⊤ : Submodule Γ(D.left, ⊤) Γ(Q.associatedBundle V, ⊤)),
      ∃ n', comparisonHom d V (le_refl (κ.left ⁻¹ᵁ ⊤)) n =
        comparisonHom d' V (le_refl (κ.left ⁻¹ᵁ ⊤)) n')
    {W : D.left.Opens} (hW : IsAffineOpen W) {n : Γ(Q.associatedBundle V, W)}
    (hn : n ∈ J.ideal ⟨W, hW⟩ • (⊤ : Submodule Γ(D.left, W) Γ(Q.associatedBundle V, W))) :
    ∃ n', comparisonHom d V (le_refl (κ.left ⁻¹ᵁ W)) n =
      comparisonHom d' V (le_refl (κ.left ⁻¹ᵁ W)) n' := by
  let S : Submodule Γ(D.left, W) Γ(Q.associatedBundle V, W) :=
    { carrier := {n | ∃ n', comparisonHom d V (le_refl (κ.left ⁻¹ᵁ W)) n =
        comparisonHom d' V (le_refl (κ.left ⁻¹ᵁ W)) n'}
      add_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
      smul_mem' := by
        rintro c a ⟨a', ha⟩
        exact ⟨c • a', by rw [comparisonHom_smul, comparisonHom_smul, ha]⟩ }
  suffices J.ideal ⟨W, hW⟩ • (⊤ : Submodule Γ(D.left, W) Γ(Q.associatedBundle V, W)) ≤ S from
    this hn
  have := Q.isQuasicoherent_associatedBundle V
  have hbc := Scheme.Modules.isBaseChangeMap_res (Q.associatedBundle V) (isAffineOpen_top D.left) hW
    le_top
  rw [← J.map_ideal (U := ⟨W, hW⟩) (V := ⟨⊤, isAffineOpen_top D.left⟩) (le_top : W ≤ ⊤),
    Ideal.map, ← hbc.span_range, Submodule.span_smul_span, Submodule.span_le]
  intro x hx
  obtain ⟨_, ⟨r, hr, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
  obtain ⟨n', hn'⟩ := h _ (Submodule.smul_mem_smul hr (Submodule.mem_top (x := y)))
  refine ⟨(Q'.associatedBundle V).res le_top n', ?_⟩
  have hres := congrArg
    ((Q₀.associatedBundle V).res (κ.left.preimage_mono (le_top : W ≤ ⊤))) hn'
  rw [res_comparisonHom_le, res_comparisonHom_le,
    ← comparisonHom_res d V le_rfl (le_top : W ≤ ⊤),
    ← comparisonHom_res d' V le_rfl (le_top : W ≤ ⊤)] at hres
  refine Eq.trans (congrArg _ ?_) hres
  exact (Scheme.Modules.res_smul (M := Q.associatedBundle V) le_top r y).symm

variable [IsAffine D.left] [IsOpenImmersion ι.left] [IsOpenImmersion κ.left]
  {I : Y.left.IdealSheafData}

include hsq in
/-- **Multiples by a power of the ideal that agree with sections of the other torsor on the disc do
so on the curve.** -/
theorem IsDiscAlong.existsUnique_modification (hI : IsDiscAlong j I)
    (hι : ι.left.opensRange = I.support.compl)
    (hκ : κ.left.opensRange = j.left ⁻¹ᵁ I.support.compl)
    (hm : m₀.hom ≫ e.hom = d.hom ≫ m.hom) (hm' : m₀.hom ≫ e'.hom = d'.hom ≫ m'.hom) (M : ℕ)
    (h : ∀ n ∈ ((I ^ M).comap j.left).ideal ⟨⊤, isAffineOpen_top D.left⟩ •
        (⊤ : Submodule Γ(D.left, ⊤) Γ(Q.associatedBundle V, ⊤)),
      ∃ n', comparisonHom d V (le_refl (κ.left ⁻¹ᵁ ⊤)) n =
        comparisonHom d' V (le_refl (κ.left ⁻¹ᵁ ⊤)) n')
    {W : Y.left.Opens} (hW : IsAffineOpen W) {s : Γ(P.associatedBundle V, W)}
    (hs : s ∈ (I ^ M).ideal ⟨W, hW⟩ • (⊤ : Submodule Γ(Y.left, W) Γ(P.associatedBundle V, W))) :
    ∃! s', comparisonHom e V (le_refl (ι.left ⁻¹ᵁ W)) s =
      comparisonHom e' V (le_refl (ι.left ⁻¹ᵁ W)) s' := by
  have := hI.isAffineHom
  have hD : IsAffineOpen (j.left ⁻¹ᵁ W) := hW.preimage j.left
  have hWι : ι.left ''ᵁ (ι.left ⁻¹ᵁ W) = W ⊓ I.support.compl := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hι, inf_comm]
  have hWι' : ι.left ⁻¹ᵁ W ≤ ι.left ⁻¹ᵁ (W ⊓ I.support.compl) := fun y hy =>
    ⟨hy, hι.le ⟨y, rfl⟩⟩
  have hWκ : κ.left ''ᵁ (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)) = j.left ⁻¹ᵁ (W ⊓ I.support.compl) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hκ, inf_comm]
    rfl
  have hWκ' : κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W) ≤ κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ (W ⊓ I.support.compl)) :=
    fun y hy => ⟨hy, hκ.le ⟨y, rfl⟩⟩
  obtain ⟨n', hn'⟩ := exists_agree_of_forall_top d d' V _ h hD
    (comparisonHom_mem_smul m V (I ^ M) hW hD hs)
  obtain ⟨a, ha⟩ := (bijective_comparisonHom e' V hWι' hWι).2
    (comparisonHom e V (le_refl (ι.left ⁻¹ᵁ W)) s)
  have key : comparisonHom m' V (le_refl (j.left ⁻¹ᵁ (W ⊓ I.support.compl))) a =
      (Q'.associatedBundle V).res (j.left.preimage_mono inf_le_left) n' := by
    refine (bijective_comparisonHom d' V hWκ' hWκ).1 ?_
    have hle := (preimage_preimage_eq hsq W).le
    rw [comparisonHom_square V m' d' e' m₀ hm'.symm le_rfl hWκ' hWι' hle, ha,
      comparisonHom_square V e m₀ m d hm le_rfl hle le_rfl le_rfl, hn']
    exact (comparisonHom_res d' V hWκ' _ n').symm
  obtain ⟨s', hs', -⟩ := hI.exists_extension m' V key
  refine ⟨s', ?_, fun t ht => hI.eq_of_res_eq V ((bijective_comparisonHom e' V hWι' hWι).1 ?_)⟩
  · exact ha.symm.trans ((congrArg _ hs'.symm).trans (comparisonHom_res e' V hWι' _ s'))
  · refine (comparisonHom_res e' V hWι' _ t).trans
      (Eq.trans ?_ (comparisonHom_res e' V hWι' _ s').symm)
    refine ht.symm.trans ?_
    exact ha.symm.trans ((congrArg _ hs'.symm).trans (comparisonHom_res e' V hWι' _ s'))

end LanglandsSpectral

end
