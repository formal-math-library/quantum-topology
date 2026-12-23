import Canon.Lemmas.LanglandsSpectral.HK.DiscModification

/-!
# Partners: sections of two torsors with one inverse image

For maps of one torsor to two others over a morphism, the pairs of sections of associated bundles
on an open with one inverse image form a submodule that restriction preserves.  For a disc along
an ideal a section on the curve has a partner as soon as its inverse image has one on the disc.

## Main results

* `LanglandsSpectral.partners`
* `LanglandsSpectral.IsDiscAlong.exists_partner`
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
  (e : MapOver ι P₀ P) (e' : MapOver ι P₀ P') (V : FDComod.{u, u} k H)

/-- The pairs of sections on an open with one inverse image. -/
def partners (U : Y.left.Opens) :
    Submodule Γ(Y.left, U) (Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)) where
  carrier := {p | comparisonHom e V (le_refl (ι.left ⁻¹ᵁ U)) p.1 =
    comparisonHom e' V (le_refl (ι.left ⁻¹ᵁ U)) p.2}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [hp, hq]
  zero_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
  smul_mem' c p hp := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, comparisonHom_smul] at *
    rw [hp]

variable {e e'}

/-- A pair is one of partners when the inverse images agree. -/
theorem mem_partners {U : Y.left.Opens}
    {p : Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)} :
    p ∈ partners e e' V U ↔ comparisonHom e V (le_refl (ι.left ⁻¹ᵁ U)) p.1 =
      comparisonHom e' V (le_refl (ι.left ⁻¹ᵁ U)) p.2 :=
  Iff.rfl

/-- Being partners is symmetric. -/
theorem mem_partners_comm {U : Y.left.Opens}
    {p : Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)} :
    p ∈ partners e e' V U ↔ (p.2, p.1) ∈ partners e' e V U :=
  eq_comm

/-- Partners restrict to partners. -/
theorem partners_res {U U' : Y.left.Opens} (h : U' ≤ U)
    {p : Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)} (hp : p ∈ partners e e' V U) :
    ((P.associatedBundle V).res h p.1, (P'.associatedBundle V).res h p.2) ∈
      partners e e' V U' := by
  have e₁ := congrArg ((P₀.associatedBundle V).res (ι.left.preimage_mono h)) hp
  rw [res_comparisonHom e V h, res_comparisonHom e' V h] at e₁
  exact e₁

/-- Being partners is local. -/
theorem mem_partners_of_locally {α : Type u} {U : Y.left.Opens} (W : α → Y.left.Opens)
    (hle : ∀ a, W a ≤ U) (hcov : U ≤ ⨆ a, W a)
    {p : Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)}
    (hp : ∀ a, ((P.associatedBundle V).res (hle a) p.1, (P'.associatedBundle V).res (hle a) p.2) ∈
      partners e e' V (W a)) :
    p ∈ partners e e' V U := by
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨(P₀.associatedBundle V).presheaf,
    (P₀.associatedBundle V).isSheaf⟩ (fun a => ι.left ⁻¹ᵁ W a) _
    (fun a => homOfLE (ι.left.preimage_mono (hle a))) (fun x hx => ?_) _ _ fun a => ?_
  · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hcov hx)
    exact Opens.mem_iSup.2 ⟨a, ha⟩
  · exact (res_comparisonHom e V (hle a) p.1).trans
      ((hp a).trans (res_comparisonHom e' V (hle a) p.2).symm)

variable [IsOpenImmersion ι.left] {I : Y.left.IdealSheafData} {d : MapOver κ Q₀ Q}
  {d' : MapOver κ Q₀ Q'} {m : MapOver j Q P} {m' : MapOver j Q' P'} {m₀ : MapOver j₀ Q₀ P₀}

/-- On the curve a section is known from its inverse image off the support. -/
theorem IsDiscAlong.injective_off_support (hI : IsDiscAlong j I)
    (hι : ι.left.opensRange = I.support.compl) (U : Y.left.Opens) :
    Function.Injective (comparisonHom e V (le_refl (ι.left ⁻¹ᵁ U))) := by
  intro s t h
  have hU : ι.left ''ᵁ (ι.left ⁻¹ᵁ U) = U ⊓ I.support.compl := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hι, inf_comm]
  have hU' : ι.left ⁻¹ᵁ U ≤ ι.left ⁻¹ᵁ (U ⊓ I.support.compl) := fun y hy =>
    ⟨hy, hι.le ⟨y, rfl⟩⟩
  refine hI.eq_of_res_eq V ((bijective_comparisonHom e V hU' hU).1 ?_)
  rw [comparisonHom_res, comparisonHom_res]
  exact h

/-- A section has at most one partner. -/
theorem IsDiscAlong.eq_of_mem_partners (hI : IsDiscAlong j I)
    (hι : ι.left.opensRange = I.support.compl) {U : Y.left.Opens} {s : Γ(P.associatedBundle V, U)}
    {t t' : Γ(P'.associatedBundle V, U)} (h : (s, t) ∈ partners e e' V U)
    (h' : (s, t') ∈ partners e e' V U) : t = t' :=
  hI.injective_off_support V hι U
    ((mem_partners (V := V)).1 h |>.symm.trans ((mem_partners (V := V)).1 h'))

/-- A section that is its own partner with zero vanishes. -/
theorem IsDiscAlong.eq_zero_of_mem_partners (hI : IsDiscAlong j I)
    (hι : ι.left.opensRange = I.support.compl) {U : Y.left.Opens} {s : Γ(P.associatedBundle V, U)}
    (h : (s, (0 : Γ(P'.associatedBundle V, U))) ∈ partners e e' V U) : s = 0 :=
  hI.injective_off_support V hι U (by
    rw [map_zero]
    exact ((mem_partners (V := V)).1 h).trans (map_zero _))

/-- On the disc a section is known from its inverse image on the punctured disc. -/
theorem IsDiscAlong.injective_on_punctured [IsOpenImmersion κ.left] (hI : IsDiscAlong j I)
    (hκ : κ.left.opensRange = j.left ⁻¹ᵁ I.support.compl) (d : MapOver κ Q₀ Q)
    {W : Y.left.Opens} : Function.Injective (comparisonHom d V
      (le_refl (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)))) := by
  intro n n' h
  have hA : κ.left ''ᵁ (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)) = j.left ⁻¹ᵁ (W ⊓ I.support.compl) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hκ, inf_comm]
    rfl
  have hA' : κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W) ≤ κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ (W ⊓ I.support.compl)) :=
    fun y hy => ⟨hy, hκ.le ⟨y, rfl⟩⟩
  have h' : (Q.associatedBundle V).res (j.left.preimage_mono inf_le_left) n =
      (Q.associatedBundle V).res (j.left.preimage_mono
        (inf_le_left : W ⊓ I.support.compl ≤ W)) n' := by
    refine (bijective_comparisonHom d V hA' hA).1 ?_
    rw [comparisonHom_res, comparisonHom_res]
    exact h
  clear h
  choose W' hy hle f hreg hf using fun y : W => exists_equation_le hI.exists_equation y.2
  have := hI.isAffineHom
  have := Q.isQuasicoherent_associatedBundle V
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨(Q.associatedBundle V).presheaf,
    (Q.associatedBundle V).isSheaf⟩ (fun y : W => j.left ⁻¹ᵁ (W' y).1) _
    (fun y => homOfLE (j.left.preimage_mono (hle y)))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨_, hx⟩, hy ⟨_, hx⟩⟩) n n' fun y => ?_
  have hA₁ : IsAffineOpen (j.left ⁻¹ᵁ (W' y).1) := (W' y).2.preimage j.left
  let g : Γ(D.left, j.left ⁻¹ᵁ (W' y).1) := j.left.app (W' y).1 (f y)
  have hg : IsSMulRegular Γ(D.left, j.left ⁻¹ᵁ (W' y).1) g := by
    let := (j.left.app (W' y).1).hom.toAlgebra
    refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun t ht => ?_
    exact (hI.isPowerCompletion (W' y) (f y) (hf y)).regular t
      (show j.left.app (W' y).1 (f y) * t = 0 from ht)
  have hb : D.left.basicOpen g ≤ j.left ⁻¹ᵁ (W ⊓ I.support.compl) := by
    rw [← Scheme.preimage_basicOpen]
    exact j.left.preimage_mono
      ((inf_compl_support_eq_basicOpen (hf y)).ge.trans (inf_le_inf_right _ (hle y)))
  have h0 : (Q.associatedBundle V).res (D.left.basicOpen_le g)
      ((Q.associatedBundle V).res (j.left.preimage_mono (hle y)) n -
        (Q.associatedBundle V).res (j.left.preimage_mono (hle y)) n') = 0 := by
    have e := congrArg ((Q.associatedBundle V).res hb) h'
    rw [Scheme.Modules.res_res, Scheme.Modules.res_res] at e
    rw [res_sub, Scheme.Modules.res_res, Scheme.Modules.res_res, e, sub_self]
  obtain ⟨l, hl⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen hA₁).exists_torsion _ _ h0
  exact sub_eq_zero.1 (((isSMulRegular_sections (P := Q) V hA₁ hg).pow l)
    (hl.trans (smul_zero _).symm))

variable [IsOpenImmersion κ.left] (hsq : j₀ ≫ ι = κ ≫ j)

include hsq in
omit [IsOpenImmersion ι.left] [IsOpenImmersion κ.left] in
/-- Partners on the curve give partners on the disc. -/
theorem partners_comparisonHom (hm : m₀.hom ≫ e.hom = d.hom ≫ m.hom)
    (hm' : m₀.hom ≫ e'.hom = d'.hom ≫ m'.hom) {U : Y.left.Opens}
    {p : Γ(P.associatedBundle V, U) × Γ(P'.associatedBundle V, U)}
    (hp : p ∈ partners e e' V U) :
    (comparisonHom m V (le_refl (j.left ⁻¹ᵁ U)) p.1,
        comparisonHom m' V (le_refl (j.left ⁻¹ᵁ U)) p.2) ∈ partners d d' V (j.left ⁻¹ᵁ U) :=
  comparisonHom_agree V hsq hm hm' hp

include hsq in
/-- **A section whose inverse image has a partner on the disc has one on the curve**, over it. -/
theorem IsDiscAlong.exists_partner (hI : IsDiscAlong j I)
    (hι : ι.left.opensRange = I.support.compl)
    (hκ : κ.left.opensRange = j.left ⁻¹ᵁ I.support.compl)
    (hm : m₀.hom ≫ e.hom = d.hom ≫ m.hom) (hm' : m₀.hom ≫ e'.hom = d'.hom ≫ m'.hom)
    {W : Y.left.Opens} {s : Γ(P.associatedBundle V, W)}
    {n' : Γ(Q'.associatedBundle V, j.left ⁻¹ᵁ W)}
    (h : (comparisonHom m V (le_refl (j.left ⁻¹ᵁ W)) s, n') ∈ partners d d' V (j.left ⁻¹ᵁ W)) :
    ∃ s', (s, s') ∈ partners e e' V W ∧
      comparisonHom m' V (le_refl (j.left ⁻¹ᵁ W)) s' = n' := by
  have hWι : ι.left ''ᵁ (ι.left ⁻¹ᵁ W) = W ⊓ I.support.compl := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hι, inf_comm]
  have hWι' : ι.left ⁻¹ᵁ W ≤ ι.left ⁻¹ᵁ (W ⊓ I.support.compl) := fun y hy =>
    ⟨hy, hι.le ⟨y, rfl⟩⟩
  have hWκ : κ.left ''ᵁ (κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)) = j.left ⁻¹ᵁ (W ⊓ I.support.compl) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hκ, inf_comm]
    rfl
  have hWκ' : κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ W) ≤ κ.left ⁻¹ᵁ (j.left ⁻¹ᵁ (W ⊓ I.support.compl)) :=
    fun y hy => ⟨hy, hκ.le ⟨y, rfl⟩⟩
  obtain ⟨a, ha⟩ := (bijective_comparisonHom e' V hWι' hWι).2
    (comparisonHom e V (le_refl (ι.left ⁻¹ᵁ W)) s)
  have key : comparisonHom m' V (le_refl (j.left ⁻¹ᵁ (W ⊓ I.support.compl))) a =
      (Q'.associatedBundle V).res (j.left.preimage_mono inf_le_left) n' := by
    refine (bijective_comparisonHom d' V hWκ' hWκ).1 ?_
    have hle := (preimage_preimage_eq hsq W).le
    rw [comparisonHom_square V m' d' e' m₀ hm'.symm le_rfl hWκ' hWι' hle, ha,
      comparisonHom_square V e m₀ m d hm le_rfl hle le_rfl le_rfl, (mem_partners (V := V)).1 h]
    exact (comparisonHom_res d' V hWκ' _ n').symm
  obtain ⟨s', hs', hn⟩ := hI.exists_extension m' V key
  refine ⟨s', ?_, hn⟩
  exact ha.symm.trans ((congrArg _ hs'.symm).trans (comparisonHom_res e' V hWι' _ s'))

end LanglandsSpectral

end
