/-
The comparison of the tensor products of lines with the lines of the products.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Lines
import Canon.Lemmas.HigherFusion.FusionTwo.LinearisationMonoidal

/-!
# The tensor product of lines

The tensor product of the lines of `g` and `h` is the line of `g * h`, and the unit is the line of
`1`.  These comparisons and the relabellings that fill the associativity and the unit diagrams are
the data of a monoidal homomorphism.

## Main definitions

* `HigherFusion.GradedTwoVect.lineData`: these data.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

section

variable {X Y Z X' Y' Z' : GradedTwoVect k G}

theorem IsPlain.mat_eq_one {f g : X ⟶ Y} (η : f ⟶ g) [hη : IsPlain η]
    (hg : Subsingleton g.basis) (b d) : η.mat b d = 1 := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  exact if_pos (Subsingleton.elim _ _)

omit [Field k] in
theorem bijective_src_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Function.Bijective f.src)
    (hg : Function.Bijective g.src) : Function.Bijective (f ≫ g).src := by
  refine ⟨injective_src_comp hf.1 hg.1, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hf.2 x
  obtain ⟨b, hb⟩ := hg.2 (f.tgt a)
  exact ⟨Meet.mk a b hb.symm, rfl⟩

omit [Field k] in
theorem bijective_src_comp₃ {W : GradedTwoVect k G} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (hf : Function.Bijective f.src) (hg : Function.Bijective g.src)
    (hh : Function.Bijective h.src) : Function.Bijective (f ≫ g ≫ h).src :=
  bijective_src_comp hf (bijective_src_comp hg hh)

/-- The relabelling between two 1-morphisms with one basis vector at each summand into an object
with one summand. -/
def srcIso {f g : X ⟶ Y} (hf : Function.Bijective f.src) (hg : Function.Bijective g.src)
    (hY : Subsingleton Y.ι) : f ≅ g :=
  monoIso ((Equiv.ofBijective _ hf).trans (Equiv.ofBijective _ hg).symm) (fun _ => 1)
    (fun _ => (Equiv.ofBijective _ hg).apply_symm_apply _) fun _ => hY.elim _ _

instance isPlain_srcIso {f g : X ⟶ Y} (hf : Function.Bijective f.src)
    (hg : Function.Bijective g.src) (hY : Subsingleton Y.ι) : IsPlain (srcIso hf hg hY).hom :=
  isPlain_monoIso _ _ _

instance isPlain_idNat (f : X ⟶ Y) : IsPlain (idNat f).hom := by
  unfold idNat
  infer_instance

instance isPlain_pasteNat {u : X ⟶ X'} {v : Y ⟶ Y'} {w : Z ⟶ Z'} {x₁ : X ⟶ Y} {x₁' : X' ⟶ Y'}
    {x₂ : Y ⟶ Z} {x₂' : Y' ⟶ Z'} (m : u ≫ x₁' ≅ x₁ ≫ v) (n : v ≫ x₂' ≅ x₂ ≫ w)
    [hm : IsPlain m.hom] [hn : IsPlain n.hom] : IsPlain (pasteNat m n).hom := by
  unfold pasteNat
  infer_instance

variable [Monoid G]

instance isPlain_tensorNat {a b a' b' c d c' d' : GradedTwoVect k G} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (m : u ≫ x' ≅ x ≫ u') (n : v ≫ y' ≅ y ≫ v') [hm : IsPlain m.hom] [hn : IsPlain n.hom] :
    IsPlain ((tensorAssociator k G).tensorNat m n).hom := by
  unfold TensorAssociator.tensorNat
  infer_instance

end

variable [Group G]

instance isPlain_line_comp_mapId
    (a : Linearisation k (Discrete G) × Linearisation k (Discrete G)) :
    IsPlain (((Linearisation.tensorAssociator k (Discrete G)).tensor.comp line).mapId a).hom :=
  inferInstanceAs (IsPlain (lineCell _ 1 ≫ 𝟙 _))

instance isPlain_line_comp_mapComp
    {a b c : Linearisation k (Discrete G) × Linearisation k (Discrete G)} (f : a ⟶ b)
    (g : b ⟶ c) :
    IsPlain (((Linearisation.tensorAssociator k (Discrete G)).tensor.comp line).mapComp f g).hom :=
  inferInstanceAs (IsPlain (lineCell _ 1 ≫ (lineComp _ _ _).hom))

instance isPlain_prod_line_mapId
    (a : Linearisation k (Discrete G) × Linearisation k (Discrete G)) :
    IsPlain (((Pseudofunctor.prod line line).comp (tensorAssociator k G).tensor).mapId a).hom :=
  have : IsPlain ((tensorAssociator k G).tensor.map₂
      ((Pseudofunctor.prod line line).mapId a).hom) :=
    isPlain_tensor₂ (𝟙 _) (𝟙 _)
  isPlain_comp ((tensorAssociator k G).tensor.map₂ ((Pseudofunctor.prod line line).mapId a).hom)
    ((tensorAssociator k G).tensor.mapId _).hom

instance isPlain_prod_line_mapComp
    {a b c : Linearisation k (Discrete G) × Linearisation k (Discrete G)} (f : a ⟶ b)
    (g : b ⟶ c) :
    IsPlain (((Pseudofunctor.prod line line).comp
      (tensorAssociator k G).tensor).mapComp f g).hom :=
  have : IsPlain ((tensorAssociator k G).tensor.map₂
      ((Pseudofunctor.prod line line).mapComp f g).hom) :=
    isPlain_tensor₂ (lineComp _ _ _).hom (lineComp _ _ _).hom
  isPlain_comp ((tensorAssociator k G).tensor.map₂
    ((Pseudofunctor.prod line line).mapComp f g).hom)
    ((tensorAssociator k G).tensor.mapComp _ _).hom

theorem isReindexing_line : IsReindexing
    ((Pseudofunctor.prod line line).comp (tensorAssociator k G).tensor)
    ((Linearisation.tensorAssociator k (Discrete G)).tensor.comp line)
    (fun _ => Equiv.prodPUnit Unit) fun _ => Equiv.prodPUnit Unit := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun η p q => ?_, fun a p x => ?_,
    fun f g p q h => ?_⟩
  · exact (lineCell_mat _ _ _ _).trans
      (congrArg₂ (· * ·) (lineCell_mat _ _ _ _) (lineCell_mat _ _ _ _)).symm
  · exact (IsPlain.mat_eq_one _ (inferInstanceAs (Subsingleton Unit)) _ _).trans
      (IsPlain.mat_eq_one _ (inferInstanceAs (Subsingleton (Unit × Unit))) _ _).symm
  · refine (IsPlain.mat_eq_one _ ?_ _ _).trans (IsPlain.mat_eq_one _ ?_ _ _).symm
    · exact ⟨fun a b => Meet.ext (Subsingleton.elim (α := Unit) _ _)
        (Subsingleton.elim (α := Unit) _ _)⟩
    · exact ⟨fun a b => Meet.ext (Subsingleton.elim (α := Unit × Unit) _ _)
        (Subsingleton.elim (α := Unit × Unit) _ _)⟩

/-- The tensor product of two lines is the line of the product. -/
def lineChi : Bicategory.Equivalence
    ((Pseudofunctor.prod line line).comp (tensorAssociator k G).tensor)
    ((Linearisation.tensorAssociator k (Discrete G)).tensor.comp line) :=
  IsReindexing.toEquivalence (e := fun _ => Equiv.prodPUnit Unit)
    (φ := fun _ => Equiv.prodPUnit Unit) isReindexing_line

/-- The unit is the line of `1`. -/
def lineUnit : Bicategory.Equivalence (tensorUnit k G).unit
    (line.obj (Linearisation.tensorUnit k (Discrete G)).unit) :=
  Bicategory.Equivalence.id (lineObj (1 : G))

/-- The associativity cell of the lines. -/
def lineOmega (A B C : Linearisation k (Discrete G)) :
    TensorComparison.AssocCell (lineChi (k := k) (G := G)).hom A B C :=
  srcIso (bijective_src_comp₃ Function.bijective_id Function.bijective_id Function.bijective_id)
    (bijective_src_comp₃ Function.bijective_id Function.bijective_id Function.bijective_id)
    (inferInstanceAs (Subsingleton Unit))

/-- The left unit cell of the lines. -/
def lineGamma (A : Linearisation k (Discrete G)) :
    TensorComparison.LeftUnitCell (U := Linearisation.tensorUnit k (Discrete G))
      (U' := tensorUnit k G) (lineChi (k := k) (G := G)).hom lineUnit.hom A :=
  srcIso Function.bijective_id
    (bijective_src_comp₃ Function.bijective_id Function.bijective_id Function.bijective_id)
    (inferInstanceAs (Subsingleton Unit))

/-- The right unit cell of the lines. -/
def lineDelta (A : Linearisation k (Discrete G)) :
    TensorComparison.RightUnitCell (U := Linearisation.tensorUnit k (Discrete G))
      (U' := tensorUnit k G) (lineChi (k := k) (G := G)).hom lineUnit.hom A :=
  srcIso (bijective_src_comp₃ Function.bijective_id Function.bijective_id Function.bijective_id)
    Function.bijective_id (inferInstanceAs (Subsingleton Unit))

instance isPlain_lineOmega (A B C : Linearisation k (Discrete G)) : IsPlain (lineOmega A B C).hom :=
  isPlain_srcIso _ _ _

instance isPlain_lineGamma (A : Linearisation k (Discrete G)) : IsPlain (lineGamma A).hom :=
  isPlain_srcIso _ _ _

instance isPlain_lineDelta (A : Linearisation k (Discrete G)) : IsPlain (lineDelta A).hom :=
  isPlain_srcIso _ _ _

instance isPlain_lineChi_nat {A B A' B' : Linearisation k (Discrete G)} (f : A ⟶ A') (g : B ⟶ B') :
    IsPlain (tensorComparisonNat (lineChi (k := k) (G := G)).hom f g).hom :=
  isPlain_reindex_naturality _ _

instance isPlain_lNat {X Y : GradedTwoVect k G} (f : X ⟶ Y) :
    IsPlain ((tensorUnit k G).lNat f).hom :=
  isPlain_reindex_naturality _ _

instance isPlain_rNat {X Y : GradedTwoVect k G} (f : X ⟶ Y) :
    IsPlain ((tensorUnit k G).rNat f).hom :=
  isPlain_reindex_naturality _ _

omit [Group G] in
theorem isPlain_line_mapSquare {a b c d : Linearisation k (Discrete G)} {p : a ⟶ b} {x' : b ⟶ d}
    {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) (h : scalar n.hom = 1) :
    IsPlain (line.mapSquare n).hom := by
  have : IsPlain (line.map₂Iso n).hom := by
    change IsPlain (lineCell _ (scalar n.hom))
    rw [h]
    infer_instance
  unfold Pseudofunctor.mapSquare
  infer_instance

theorem isPlain_lineUnit_square : IsPlain (λ_ (lineUnit (k := k) (G := G)).hom ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (line.mapId (Linearisation.tensorUnit k (Discrete G)).unit).symm).hom :=
  inferInstance

theorem lineOmega_naturality :
    TensorComparison.AssocCellNatural (lineChi (k := k) (G := G)).hom lineOmega := by
  intro A B C A' B' C' f g h
  have := isPlain_line_mapSquare
    ((Linearisation.tensorAssociator k (Discrete G)).assocNat f g h) rfl
  refine @eq_of_isPlain _ _ _ _ _ _ _ (bijective_src_comp (bijective_src_comp₃
    Function.bijective_id Function.bijective_id Function.bijective_id) Function.bijective_id).1
    _ _ ?_ ?_
  · exact isPlain_comp _ _ (hη := isPlain_whiskerLeft _ _ (h := isPlain_lineOmega A' B' C'))
      (hθ := isPlain_pasteNat _ _ (hm := isPlain_assocNat _ _ _)
        (hn := isPlain_pasteNat _ _ (hm := isPlain_tensorNat _ _ (hm := isPlain_idNat _)
          (hn := isPlain_lineChi_nat _ _)) (hn := isPlain_lineChi_nat _ _)))
  · exact isPlain_comp _ _ (hθ := isPlain_whiskerRight _ _ (h := isPlain_lineOmega A B C))
      (hη := isPlain_pasteNat _ _ (hm := isPlain_tensorNat _ _ (hm := isPlain_lineChi_nat _ _)
          (hn := isPlain_idNat _))
        (hn := isPlain_pasteNat _ _ (hm := isPlain_lineChi_nat _ _) (hn := this)))

theorem lineGamma_naturality : TensorComparison.LeftUnitCellNatural
    (U := Linearisation.tensorUnit k (Discrete G)) (U' := tensorUnit k G)
    (lineChi (k := k) (G := G)).hom lineUnit.hom lineGamma := by
  intro A A' f
  have := isPlain_line_mapSquare ((Linearisation.tensorUnit k (Discrete G)).lNat f) rfl
  refine @eq_of_isPlain _ _ _ _ _ _ _ (bijective_src_comp (bijective_src_comp₃
    Function.bijective_id Function.bijective_id Function.bijective_id) Function.bijective_id).1
    _ _ ?_ ?_
  · exact isPlain_comp _ _ (hη := isPlain_whiskerLeft _ _ (h := isPlain_lineGamma A'))
      (hθ := isPlain_pasteNat _ _ (hm := isPlain_tensorNat _ _ (hm := isPlain_lineUnit_square)
          (hn := isPlain_idNat _))
        (hn := isPlain_pasteNat _ _ (hm := isPlain_lineChi_nat _ _) (hn := this)))
  · exact isPlain_comp _ _ (hη := isPlain_lNat _)
      (hθ := isPlain_whiskerRight _ _ (h := isPlain_lineGamma A))

theorem lineDelta_naturality : TensorComparison.RightUnitCellNatural
    (U := Linearisation.tensorUnit k (Discrete G)) (U' := tensorUnit k G)
    (lineChi (k := k) (G := G)).hom lineUnit.hom lineDelta := by
  intro A A' f
  have := isPlain_line_mapSquare ((Linearisation.tensorUnit k (Discrete G)).rNat f) rfl
  refine @eq_of_isPlain _ _ _ _ _ _ _
    (bijective_src_comp Function.bijective_id Function.bijective_id).1 _ _ ?_ ?_
  · exact isPlain_comp _ _ (hη := isPlain_whiskerLeft _ _ (h := isPlain_lineDelta A'))
      (hθ := isPlain_rNat _)
  · exact isPlain_comp _ _ (hθ := isPlain_whiskerRight _ _ (h := isPlain_lineDelta A))
      (hη := isPlain_pasteNat _ _ (hm := isPlain_tensorNat _ _ (hm := isPlain_idNat _)
          (hn := isPlain_lineUnit_square))
        (hn := isPlain_pasteNat _ _ (hm := isPlain_lineChi_nat _ _) (hn := this)))

variable (k G) in
/-- The data of the monoidal homomorphism of lines. -/
def lineData :
    MonoidalHomomorphismData (Linearisation.tensorUnit k (Discrete G)) (tensorUnit k G) where
  toPseudofunctor := line
  χ := lineChi
  ι := lineUnit
  ω := lineOmega
  ω_naturality := lineOmega_naturality
  γ := lineGamma
  γ_naturality := lineGamma_naturality
  δ := lineDelta
  δ_naturality := lineDelta_naturality

end HigherFusion.GradedTwoVect
