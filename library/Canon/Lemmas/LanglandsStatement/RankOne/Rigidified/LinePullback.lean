import Canon.ClassicalLanglands.ConnectionAlong
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.FrameBundle

/-!
# Inverse images of the sections of the lines along maps of torsors

A map of torsors of the multiplicative group pulls the sections of the lines back, semilinearly,
compatibly with restriction and composition, and generators to generators.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.pullLine`: the inverse image of a section.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isGenerator_of_isUnit_lineFun`: sections with invertible
  function generate.
* `AlgebraicGeometry.SchemeTorsor.pullLine_compOver`: inverse images compose.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace AlgebraicGeometry.SchemeTorsor

open Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {Y Y' Y'' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
  {R : SchemeTorsor (multiplicativeGroup k) Y''} {f : Y' ⟶ Y}

/-- A function on the base invertible on the torsor is invertible. -/
theorem isUnit_of_isUnit_proj {U : Y.left.Opens} {a : Γ(Y.left, U)}
    (ha : IsUnit (P.proj.left.app U a)) : IsUnit a := by
  have : Surjective P.proj.left := P.surjective
  refine Y.left.toRingedSpace.isUnit_of_isUnit_germ U a fun y hy => ?_
  obtain ⟨z, rfl⟩ := P.proj.left.surjective y
  refine (Y.left.mem_basicOpen a _ hy).1 ?_
  have h : z ∈ P.tot.left.basicOpen (P.proj.left.app U a) := by
    rw [Scheme.basicOpen_of_isUnit _ ha]
    exact hy
  rw [← Scheme.preimage_basicOpen] at h
  exact h

/-- **A section with invertible function is a generator.** -/
theorem isGenerator_of_isUnit_lineFun {U : Y.left.Opens} {s : Γ(P.characterLine, U)}
    (hs : IsUnit (P.lineFun s)) : IsGenerator P.characterLine s := by
  refine Scheme.Modules.isGenerator_of_forall_mem fun y hy => ?_
  obtain ⟨V, e, hyV, he, hu⟩ := P.exists_isUnit_lineFun y
  refine ⟨U ⊓ V, inf_le_left, ⟨hy, hyV⟩, ?_⟩
  obtain ⟨a, ha⟩ := (he (U ⊓ V) inf_le_right).2 (P.characterLine.res inf_le_left s)
  dsimp only at ha
  rw [← ha]
  refine (he.res inf_le_right).unit_smul (isUnit_of_isUnit_proj (P := P) ?_)
  have h₁ : IsUnit (P.lineFun (P.characterLine.res (inf_le_left : U ⊓ V ≤ U) s)) := by
    rw [Scheme.Modules.res, lineFun_map]
    exact hs.map _
  rw [← ha, lineFun_smul] at h₁
  exact isUnit_of_mul_isUnit_left h₁

/-- The line of a torsor is invertible. -/
theorem isInvertible_characterLine (P : SchemeTorsor (multiplicativeGroup k) Y) :
    P.characterLine.IsInvertible :=
  Scheme.Modules.isInvertible_of_isGenerator fun y =>
    let ⟨U, e, hy, he, _⟩ := P.exists_isUnit_lineFun y
    ⟨U, hy, e, he⟩

/-- **The inverse image of a section of the line along a map of torsors.** -/
def pullLine (m : MapOver f Q P) {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) : Γ(P.characterLine, U) →+ Γ(Q.characterLine, V) :=
  (Q.characterLine.presheaf.map (homOfLE h).op).hom.comp
    ((bundleComparison m (FDComod.character k (1 : ℤ))).app U).hom

/-- Inverse images are semilinear. -/
theorem pullLine_smul (m : MapOver f Q P) {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) (r : Γ(Y.left, U)) (s : Γ(P.characterLine, U)) :
    pullLine m h (r • s) = ClassicalLanglands.pullSection f h r • pullLine m h s := by
  refine (congrArg (Q.characterLine.presheaf.map (homOfLE h).op)
    (Scheme.Modules.Hom.app_smul (bundleComparison m (FDComod.character k (1 : ℤ))) r s)).trans ?_
  exact Q.characterLine.map_smul (homOfLE h) (f.left.app U r) _

/-- Inverse images restrict. -/
theorem map_pullLine (m : MapOver f Q P) {U : Y.left.Opens} {V V' : Y'.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) (i : V' ≤ V) (s : Γ(P.characterLine, U)) :
    Q.characterLine.res i (pullLine m h s) = pullLine m (i.trans h) s :=
  Q.characterLine.res_res h i _

/-- Inverse images of restricted sections. -/
theorem pullLine_map (m : MapOver f Q P) {U U' : Y.left.Opens} {V : Y'.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U') (i : U' ≤ U) (s : Γ(P.characterLine, U)) :
    pullLine m h (P.characterLine.res i s) =
      pullLine m (h.trans (f.left.preimage_mono i)) s :=
  (congrArg (Q.characterLine.presheaf.map (homOfLE h).op)
    (ConcreteCategory.congr_hom
      ((bundleComparison m (FDComod.character k (1 : ℤ))).mapPresheaf.naturality (homOfLE i).op)
      s)).trans (Q.characterLine.res_res (f.left.preimage_mono i) h _)

/-- Sections are determined by their values at the tautological point. -/
theorem eq_of_lineValue_id {U : Y.left.Opens} {s t : Γ(P.characterLine, U)}
    (h : ∀ h', lineValue (𝟙 P.tot) (W := P.proj.left ⁻¹ᵁ U) h' s =
      lineValue (𝟙 P.tot) (W := P.proj.left ⁻¹ᵁ U) h' t) : s = t := by
  have h' : P.proj.left ⁻¹ᵁ U ≤ (𝟙 P.tot ≫ P.proj).left ⁻¹ᵁ U := by rw [Category.id_comp]
  exact P.lineFun_injective
    ((lineValue_id h' s).symm.trans ((h h').trans (lineValue_id h' t)))

/-- The values of an inverse image are the values at the image. -/
theorem lineValue_pullLine (m : MapOver f Q P) {Z : Over (Spec (CommRingCat.of k))}
    (p : Z ⟶ Q.tot) {U : Y.left.Opens} {V : Y'.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U)
    {W : Z.left.Opens} (hW : W ≤ (p ≫ Q.proj).left ⁻¹ᵁ V)
    (hW' : W ≤ ((p ≫ m.hom) ≫ P.proj).left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    lineValue p hW (pullLine m h s) = lineValue (p ≫ m.hom) hW' s :=
  (lineValue_map p hW h _).trans (lineValue_comp_mapOver m p _ hW' s).symm

/-- **The inverse image of a generator is a generator.** -/
theorem isGenerator_pullLine (m : MapOver f Q P) {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) {s : Γ(P.characterLine, U)} (hs : IsGenerator P.characterLine s) :
    IsGenerator Q.characterLine (pullLine m h s) :=
  (isGenerator_of_isUnit_lineFun (isUnit_lineFun_bundleComparison m hs)).res h

/-- Inverse images along maps of torsors with one map of total spaces agree. -/
theorem pullLine_congr {f' : Y' ⟶ Y} {m : MapOver f Q P} {m' : MapOver f' Q P}
    (hm : m.hom = m'.hom) {U : Y.left.Opens} {V : Y'.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U)
    (h' : V ≤ f'.left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    pullLine m h s = pullLine m' h' s := by
  refine eq_of_lineValue_id fun h₁ => ?_
  have hb : ∀ {g : Y' ⟶ Y} (n : MapOver g Q P), V ≤ g.left ⁻¹ᵁ U →
      Q.proj.left ⁻¹ᵁ V ≤ ((𝟙 Q.tot ≫ n.hom) ≫ P.proj).left ⁻¹ᵁ U := fun {g} n hg => by
    rw [comp_mapOver_proj, Category.id_comp, Over.comp_left, Scheme.Hom.comp_preimage]
    exact Q.proj.left.preimage_mono hg
  rw [lineValue_pullLine m _ h h₁ (hb m h), lineValue_pullLine m' _ h' h₁ (hb m' h')]
  exact lineValue_congr (congrArg (𝟙 Q.tot ≫ ·) hm) _ _

/-- **Inverse images compose.** -/
theorem pullLine_compOver {g : Y'' ⟶ Y'} (m' : MapOver g R Q) (m : MapOver f Q P)
    {f' : Y'' ⟶ Y} (e : g ≫ f = f') {U : Y.left.Opens} {V : Y'.left.Opens}
    {W : Y''.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U) (h' : W ≤ g.left ⁻¹ᵁ V)
    (h'' : W ≤ f'.left ⁻¹ᵁ U) (s : Γ(P.characterLine, U)) :
    pullLine (m'.compOver m e) h'' s = pullLine m' h' (pullLine m h s) := by
  subst e
  refine eq_of_lineValue_id fun h₁ => ?_
  have h₂ : R.proj.left ⁻¹ᵁ W ≤ ((𝟙 R.tot ≫ m'.hom) ≫ Q.proj).left ⁻¹ᵁ V := by
    rw [comp_mapOver_proj, Category.id_comp, Over.comp_left, Scheme.Hom.comp_preimage]
    exact R.proj.left.preimage_mono h'
  have h₃ : R.proj.left ⁻¹ᵁ W ≤
      ((𝟙 R.tot ≫ (m'.compOver m rfl).hom) ≫ P.proj).left ⁻¹ᵁ U := by
    rw [comp_mapOver_proj, Category.id_comp, Over.comp_left, Scheme.Hom.comp_preimage]
    exact R.proj.left.preimage_mono h''
  have h₄ : R.proj.left ⁻¹ᵁ W ≤ (((𝟙 R.tot ≫ m'.hom) ≫ m.hom) ≫ P.proj).left ⁻¹ᵁ U := by
    rw [Category.assoc (𝟙 R.tot)]
    exact h₃
  rw [lineValue_pullLine (m'.compOver m rfl) _ h'' h₁ h₃, lineValue_pullLine m' _ h' h₁ h₂,
    lineValue_pullLine m _ h h₂ h₄]
  exact lineValue_congr (Category.assoc _ _ _).symm _ _

/-- The inverse image along the identity is restriction. -/
theorem pullLine_idMap {g : Y ⟶ Y} (hg : g = 𝟙 Y) {U V : Y.left.Opens}
    (h : V ≤ g.left ⁻¹ᵁ U) (i : V ≤ U) (s : Γ(P.characterLine, U)) :
    pullLine (MapOver.idMap P hg) h s = P.characterLine.res i s := by
  refine eq_of_lineValue_id fun h₁ => ?_
  have h₂ : P.proj.left ⁻¹ᵁ V ≤
      ((𝟙 P.tot ≫ (MapOver.idMap P hg).hom) ≫ P.proj).left ⁻¹ᵁ U := by
    rw [comp_mapOver_proj, Category.id_comp, hg, Category.comp_id]
    exact P.proj.left.preimage_mono i
  rw [lineValue_pullLine _ _ h h₁ h₂, Scheme.Modules.res, lineValue_map _ h₁ i]
  exact lineValue_congr (by simp) _ _

/-- Maps of torsors with equal inverse images of generators are equal. -/
theorem mapOver_ext_pullLine {I : Type*} {U : I → Y.left.Opens} (hU : IsOpenCover U)
    {s : ∀ i, Γ(P.characterLine, U i)} (hs : ∀ i, IsGenerator P.characterLine (s i))
    {m m' : MapOver f Q P}
    (h : ∀ i, pullLine m (le_refl (f.left ⁻¹ᵁ U i)) (s i) = pullLine m' le_rfl (s i)) : m = m' :=
  mapOver_ext hU hs fun i =>
    ((Scheme.Modules.res_self (M := Q.characterLine) _).symm.trans (h i)).trans
      (Scheme.Modules.res_self (M := Q.characterLine) _)

/-- **Maps of torsors from inverse images of generators.** -/
theorem existsUnique_pullLine {I : Type*} {U : I → Y.left.Opens} (hU : IsOpenCover U)
    {s : ∀ i, Γ(P.characterLine, U i)} (hs : ∀ i, IsGenerator P.characterLine (s i))
    (w : ∀ i, Γ(Q.characterLine, f.left ⁻¹ᵁ U i))
    (hw : ∀ i, IsGenerator Q.characterLine (w i))
    (hcompat : ∀ (i j : I) (V : Y.left.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (r : Γ(Y.left, V)),
      P.characterLine.res hj (s j) = r • P.characterLine.res hi (s i) →
        Q.characterLine.res (f.left.preimage_mono hj) (w j) =
          f.left.appLE V _ le_rfl r • Q.characterLine.res (f.left.preimage_mono hi) (w i)) :
    ∃! m : MapOver f Q P, ∀ i, pullLine m le_rfl (s i) = w i := by
  obtain ⟨m, hm, huniq⟩ := existsUnique_mapOver hU hs w (fun i => Q.isUnit_lineFun (hw i)) hcompat
  exact ⟨m, fun i => (Scheme.Modules.res_self (M := Q.characterLine) _).trans (hm i),
    fun m' hm' => huniq m' fun i =>
      (Scheme.Modules.res_self (M := Q.characterLine) _).symm.trans (hm' i)⟩

end AlgebraicGeometry.SchemeTorsor

end
