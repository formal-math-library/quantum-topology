/-
Kirby-coloured homology with one strand on a sublink in closed form.
-/
import Canon.Lemmas.FurtherNotions.SublinkValue
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Kirby-coloured homology with a sublink in closed form

A multilinear functor of tuples of shifted tensor powers has values at tuples of summands of such
powers, the images of idempotents.  The Kirby colour is the sum of two colimits of such summands,
and one strand is a constant sequence of them.  So the homology of a link with one strand on the
components of a sublink and the Kirby colour on the others is, in each bidegree, the product over
the parities that are odd on the sublink of the colimits of the homologies of cables, symmetrised on
the components outside the sublink and with one strand on the components inside.

## Main definitions

* `FoamCat.KirbyColour.summandValue`: the values at summands of tensor powers.
* `FoamCat.KirbyColour.sublinkSystem`: the sequences of summands of a parity.

## Main results

* `FoamCat.KirbyColour.nonempty_colimitValue_iso`: the value at colimits of summands.
* `FoamCat.KirbyColour.isKirbyColouredKhR_iff_sublink`: the closed form.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped Manifold

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- The tuple of the underlying tensor powers of a tuple of summands. -/
abbrev summandPowers (Y : Fin n → Karoubi (ShiftedDottedTL k)) : Fin n → ShiftedDottedTL k :=
  fun l => (Y l).X

/-- The tuple of the underlying maps of a map between tuples of summands. -/
abbrev summandMap {Y Z : Fin n → Karoubi (ShiftedDottedTL k)} (f : Y ⟶ Z) :
    summandPowers Y ⟶ summandPowers Z :=
  fun l => (f l).f

/-- The idempotents absorb into a map on the right. -/
theorem summandMap_comp_id {Y Z : Fin n → Karoubi (ShiftedDottedTL k)} (f : Y ⟶ Z) :
    summandMap f ≫ summandMap (𝟙 Z) = summandMap f :=
  funext fun l => Karoubi.comp_p (f l)

/-- **Values at summands of tensor powers**: a multilinear functor takes a tuple of idempotents of
shifted tensor powers in each bidegree to the image of its map at these. -/
def summandValue (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) :
    (Fin n → Karoubi (ShiftedDottedTL k)) ⥤ ModuleCat.{0} k where
  obj Y := ModuleCat.of k (LinearMap.range (Φ.toFunctor.map (summandMap (𝟙 Y)) p).hom)
  map {Y Z} f := ModuleCat.ofHom
    (((Φ.toFunctor.map (summandMap f) p).hom.comp (Submodule.subtype _)).codRestrict _ fun x =>
      ⟨(Φ.toFunctor.map (summandMap f) p).hom x, by
        conv_rhs => rw [← summandMap_comp_id f, Φ.toFunctor.map_comp]
        rfl⟩)
  map_id Y := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext (by
    conv_rhs => rw [← summandMap_comp_id (𝟙 Y), Φ.toFunctor.map_comp]
    rfl))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun h : _ ⟶ _ => (h p).hom x.1)
      (Φ.toFunctor.map_comp (summandMap f) (summandMap g))))

variable (k) in
/-- A summand of a shifted tensor power as a colour. -/
def summandColour : Karoubi (ShiftedDottedTL k) ⥤ AnnularColour k :=
  (functorExtension₂ _ _).obj (Mat_.embedding _) ⋙ Ind.yoneda

/-- The inclusion of summands into tensor powers, as colours. -/
def summandIncl (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    (Functor.pi fun _ : Fin n => summandColour k).obj Y ⟶
      (Functor.pi fun _ : Fin n => colourEmbedding k).obj (summandPowers Y) :=
  fun l => Ind.yoneda.map (((functorExtension₂ _ _).obj (Mat_.embedding _)).obj (Y l)).decompId_i

/-- The projection of tensor powers to summands, as colours. -/
def summandProj (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    (Functor.pi fun _ : Fin n => colourEmbedding k).obj (summandPowers Y) ⟶
      (Functor.pi fun _ : Fin n => summandColour k).obj Y :=
  fun l => Ind.yoneda.map (((functorExtension₂ _ _).obj (Mat_.embedding _)).obj (Y l)).decompId_p

/-- Summands are retracts. -/
theorem summandIncl_summandProj (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    summandIncl Y ≫ summandProj Y = 𝟙 _ :=
  funext fun _ => (Ind.yoneda.map_comp _ _).symm.trans
    ((congrArg Ind.yoneda.map (Karoubi.decompId _).symm).trans (Ind.yoneda.map_id _))

/-- The idempotent of the retract is that of the summand. -/
theorem summandProj_summandIncl (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    summandProj Y ≫ summandIncl Y =
      (Functor.pi fun _ : Fin n => colourEmbedding k).map (summandMap (𝟙 Y)) :=
  funext fun _ => (Ind.yoneda.map_comp _ _).symm.trans
    (congrArg Ind.yoneda.map (Karoubi.decomp_p _).symm)

/-- The inclusions are natural. -/
theorem summandIncl_naturality {Y Z : Fin n → Karoubi (ShiftedDottedTL k)} (f : Y ⟶ Z) :
    (Functor.pi fun _ : Fin n => summandColour k).map f ≫ summandIncl Z =
      summandIncl Y ≫ (Functor.pi fun _ : Fin n => colourEmbedding k).map (summandMap f) :=
  funext fun _ => (Ind.yoneda.map_comp _ _).symm.trans ((congrArg Ind.yoneda.map
    (Karoubi.decompId_i_naturality _)).trans (Ind.yoneda.map_comp _ _))

variable {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ)

/-- The value at a tuple of summands, into the value at the tensor powers. -/
def summandValueIncl (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    (Ψ ⋙ GradedObject.eval p).obj ((Functor.pi fun _ : Fin n => summandColour k).obj Y) ⟶
      (Φ.toFunctor ⋙ GradedObject.eval p).obj (summandPowers Y) :=
  (Ψ ⋙ GradedObject.eval p).map (summandIncl Y) ≫
    (powersValueIso hΨ p).hom.app (summandPowers Y)

/-- Back from the value at the tensor powers. -/
def summandValueProj (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    (Φ.toFunctor ⋙ GradedObject.eval p).obj (summandPowers Y) ⟶
      (Ψ ⋙ GradedObject.eval p).obj ((Functor.pi fun _ : Fin n => summandColour k).obj Y) :=
  (powersValueIso hΨ p).inv.app (summandPowers Y) ≫ (Ψ ⋙ GradedObject.eval p).map (summandProj Y)

/-- The value at a tuple of summands is a retract. -/
theorem summandValueIncl_proj (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    summandValueIncl hΨ p Y ≫ summandValueProj hΨ p Y = 𝟙 _ :=
  retract_value (powersValueIso hΨ p) _ _ (summandIncl_summandProj Y)

/-- The retraction is the map of the idempotents. -/
theorem summandValueProj_incl (Y : Fin n → Karoubi (ShiftedDottedTL k)) :
    summandValueProj hΨ p Y ≫ summandValueIncl hΨ p Y =
      (Φ.toFunctor ⋙ GradedObject.eval p).map (summandMap (𝟙 Y)) :=
  retract_idem (powersValueIso hΨ p) _ _ (summandProj_summandIncl Y)

/-- **The extension to colours at summands of tensor powers** is the image of the idempotents. -/
def summandValueIso :
    (Functor.pi fun _ : Fin n => summandColour k) ⋙ Ψ ⋙ GradedObject.eval p ≅ summandValue Φ p :=
  NatIso.ofComponents (fun Y =>
    { hom := ModuleCat.ofHom ((summandValueIncl hΨ p Y).hom.codRestrict _ fun x =>
        ⟨(summandValueIncl hΨ p Y).hom x, by
          change ((Φ.toFunctor ⋙ GradedObject.eval p).map (summandMap (𝟙 Y))).hom _ = _
          rw [← summandValueProj_incl hΨ p Y, ← ConcreteCategory.comp_apply,
            ← Category.assoc, summandValueIncl_proj, Category.id_comp]⟩)
      inv := ModuleCat.ofHom ((summandValueProj hΨ p Y).hom.comp (Submodule.subtype _))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (fun f => f.hom x)
        (summandValueIncl_proj hΨ p Y))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext (by
        change (summandValueIncl hΨ p Y).hom ((summandValueProj hΨ p Y).hom
          (((Φ.toFunctor ⋙ GradedObject.eval p).map (summandMap (𝟙 Y))).hom y)) =
            ((Φ.toFunctor ⋙ GradedObject.eval p).map (summandMap (𝟙 Y))).hom y
        rw [← summandValueProj_incl hΨ p Y]
        exact congrArg (fun f => (summandValueIncl hΨ p Y).hom
          (f.hom ((summandValueProj hΨ p Y).hom y))) (summandValueIncl_proj hΨ p Y))) })
    fun {Y Z} f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (congrArg (fun g => g.hom x) (retract_naturality (powersValueIso hΨ p) (summandIncl Y)
        (summandIncl Z) _ (summandIncl_naturality f))))

include hΨ in
/-- **The value at colimits of summands** is the colimit of the values at the summands. -/
theorem nonempty_colimitValue_iso (τ : Fin n → ℕ ⥤ Karoubi (ShiftedDottedTL k)) :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => colimit (τ l ⋙ summandColour k)) ≅
      colimit (Functor.pi' τ ⋙ summandValue Φ p)) := by
  obtain ⟨h⟩ := Indization.preservesColimit_of_isPointwiseLeftKanExtension
    (isPointwiseLeftKanExtensionOfPreserves (Ψ ⋙ GradedObject.eval p)
      (preservesFilteredColimits_value hΨ p))
    (Functor.pi' τ ⋙ Functor.pi fun _ : Fin n => summandColour k)
    (c := { pt := fun l => colimit (τ l ⋙ summandColour k)
            ι := { app := fun i l => colimit.ι (τ l ⋙ summandColour k) i
                   naturality := fun a b f => funext fun l =>
                     (colimit.w (τ l ⋙ summandColour k) f).trans (Category.comp_id _).symm } })
    fun l => colimit.isColimit (τ l ⋙ summandColour k)
  exact ⟨h.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    HasColimit.isoOfNatIso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (summandValueIso hΨ p))⟩

variable [CharZero k]

variable (k) in
/-- The shifted symmetric power `q^t Symᵐ` as a summand of a tensor power. -/
def symSummand (t : ℤ) (m : ℕ) : Karoubi (ShiftedDottedTL k) where
  X := ShiftedDottedTL.obj k t m
  p := dottedSymmetrizer k t m
  idem := isIdempotentElem_dottedSymmetrizer k t m

/-- A dotted cup beside the strands, between the two symmetrisers. -/
def symSummandStep {t s : ℤ} (m : ℕ) (h : t - s = 2) :
    symSummand k t m ⟶ symSummand k s (m + 2) where
  f := dottedSymmetrizer k t m ≫ ShiftedDottedTL.dottedCup m h ≫ dottedSymmetrizer k s (m + 2)
  comm := by
    have ht : dottedSymmetrizer k t m ≫ dottedSymmetrizer k t m = dottedSymmetrizer k t m :=
      isIdempotentElem_dottedSymmetrizer k t m
    have hs : dottedSymmetrizer k s (m + 2) ≫ dottedSymmetrizer k s (m + 2) =
        dottedSymmetrizer k s (m + 2) :=
      isIdempotentElem_dottedSymmetrizer k s (m + 2)
    simp only [symSummand, Category.assoc, hs]
    rw [reassoc_of% ht]

variable (k) in
/-- The system of the half `ω_m` of the Kirby colour, among summands of tensor powers. -/
def halfSystem (m : ℕ) : ℕ ⥤ Karoubi (ShiftedDottedTL k) :=
  Functor.ofSequence (X := fun i : ℕ => symSummand k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i))
    fun i => symSummandStep (m + 2 * i) (by push_cast; ring)

/-- Among colours the system is that of the half. -/
def halfSystemIso (m : ℕ) : halfSystem k m ⋙ (functorExtension₂ _ _).obj (Mat_.embedding _) ≅
    kirbySystem k m :=
  have h : ∀ i, (halfSystem k m ⋙ (functorExtension₂ _ _).obj (Mat_.embedding _)).map
      (homOfLE (Nat.le_succ i)) ≫ 𝟙 ((kirbySystem k m).obj (i + 1)) =
        𝟙 ((kirbySystem k m).obj i) ≫ (kirbySystem k m).map (homOfLE (Nat.le_succ i)) := fun i => by
    have h₁ : (halfSystem k m).map (homOfLE (Nat.le_succ i)) =
        symSummandStep (k := k) (t := -((m + 2 * i : ℕ) : ℤ)) (s := -((m + 2 * (i + 1) : ℕ) : ℤ))
          (m + 2 * i) (by push_cast; ring) := Functor.ofSequence_map_homOfLE_succ _ i
    have h₂ : (kirbySystem k m).map (homOfLE (Nat.le_succ i)) =
        symPowerStep (k := k) (t := -((m + 2 * i : ℕ) : ℤ)) (s := -((m + 2 * (i + 1) : ℕ) : ℤ))
          (m + 2 * i) (by push_cast; ring) := Functor.ofSequence_map_homOfLE_succ _ i
    rw [Functor.comp_map, h₁, h₂]
    exact (Category.comp_id _).trans ((Karoubi.hom_ext _ _ rfl).trans (Category.id_comp _).symm)
  let β : halfSystem k m ⋙ (functorExtension₂ _ _).obj (Mat_.embedding _) ⟶ kirbySystem k m :=
    NatTrans.ofSequence (fun i => 𝟙 ((kirbySystem k m).obj i)) h
  NatIso.ofComponents (fun i => Iso.refl ((kirbySystem k m).obj i)) fun f => β.naturality f

variable (k) in
/-- **The sequences of summands of a parity** `a`: one strand on the sublink `L₁`, the system of the
half of the Kirby colour of this parity elsewhere. -/
def sublinkSystem (L₁ : Finset (Fin n)) (a : Fin n → Fin 2) :
    Fin n → ℕ ⥤ Karoubi (ShiftedDottedTL k) :=
  L₁.piecewise
    (fun _ => (Functor.const ℕ).obj ((toKaroubi _).obj (ShiftedDottedTL.obj k 0 1)))
    fun l => halfSystem k (a l).val

/-- The labels of a parity are the colimits of its sequences of summands. -/
theorem nonempty_sublinkLabels_iso (L₁ : Finset (Fin n)) (a : Fin n → Fin 2) (l : Fin n) :
    Nonempty (sublinkLabels k L₁ a l ≅ colimit (sublinkSystem k L₁ a l ⋙ summandColour k)) := by
  by_cases hl : l ∈ L₁
  · rw [sublinkLabels, sublinkSystem, Finset.piecewise_eq_of_mem _ _ _ hl,
      Finset.piecewise_eq_of_mem _ _ _ hl]
    exact ⟨Ind.yoneda.mapIso (((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app
        (Mat_.embedding _)).app (ShiftedDottedTL.obj k 0 1)).symm ≪≫
      (isColimitConstCocone ℕ _).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
        (HasColimit.isoOfNatIso (Functor.constComp ℕ ((toKaroubi _).obj (ShiftedDottedTL.obj k 0 1))
          (summandColour k))).symm⟩
  · rw [sublinkLabels, sublinkSystem, Finset.piecewise_eq_of_notMem _ _ _ hl,
      Finset.piecewise_eq_of_notMem _ _ _ hl]
    exact ⟨(HasColimit.isoOfNatIso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (halfSystemIso _) Ind.yoneda)).symm⟩

include hΨ in
/-- **The value at one strand on `L₁` and halves of the Kirby colour elsewhere** is the colimit of
the homologies of the cables, symmetrised outside `L₁`. -/
theorem nonempty_sublinkLabelsValue_iso (L₁ : Finset (Fin n)) (a : Fin n → Fin 2) :
    Nonempty (Ψ.obj (sublinkLabels k L₁ a) p ≅
      colimit (Functor.pi' (sublinkSystem k L₁ a) ⋙ summandValue Φ p)) := by
  have e := fun l => (nonempty_sublinkLabels_iso (k := k) L₁ a l).some
  obtain ⟨E⟩ := nonempty_colimitValue_iso hΨ p (sublinkSystem k L₁ a)
  exact ⟨(Ψ ⋙ GradedObject.eval p).mapIso
    { hom := fun l => (e l).hom
      inv := fun l => (e l).inv
      hom_inv_id := funext fun l => (e l).hom_inv_id
      inv_hom_id := funext fun l => (e l).inv_hom_id } ≪≫ E⟩

include hΨ in
/-- **The value at one strand on `L₁` and the Kirby colour elsewhere** is the product, over the
parities of the components that are odd on `L₁`, of the colimits of the homologies of the cables. -/
theorem nonempty_sublinkValue_equiv_colimit (L₁ : Finset (Fin n)) : Nonempty
    (Ψ.obj (fun l => if l ∈ L₁ then (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 1)
      else kirbyColour k) p ≃ₗ[k] ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) →
        ↑(colimit (Functor.pi' (sublinkSystem k L₁ a.1) ⋙ summandValue Φ p)))) :=
  have ⟨E⟩ := FurtherNotions.KirbyColour.nonempty_sublinkValue_equiv hΨ p L₁
  ⟨E.trans (LinearEquiv.piCongrRight fun a =>
    (nonempty_sublinkLabelsValue_iso hΨ p L₁ a.1).some.toLinearEquiv)⟩

/-- **Kirby-coloured homology with a sublink in closed form**: a space is `Kh(L₁ ∪ L₂^ω)` exactly
when, for a cabling functor along some tube that frames the link, it is in each bidegree the product
over the parities of the components, odd on `L₁`, of the colimits of the homologies of the cables
with one strand on `L₁`, symmetrised elsewhere. -/
theorem isKirbyColouredKhR_iff_sublink {A : Lasagna.Theory.{0} k 2}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {L₁ : Finset (Fin n)}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} :
    IsKirbyColouredKhR A L H L₁ d ↔
      ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K)
        (Φ : MultilinearFunctor k n),
        K.toSphere.IsotopicB L.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) ∧
        IsCablingFunctor A T Φ d ∧ ∀ p, Nonempty (H p ≃ₗ[k]
          ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) →
            ↑(colimit (Functor.pi' (sublinkSystem k L₁ a.1) ⋙ summandValue Φ p)))) := by
  constructor
  · rintro ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, hH⟩
    exact ⟨K, T, Φ, hK, hf, hΦ, fun p =>
      ⟨(hH p).some.toLinearEquiv.trans (nonempty_sublinkValue_equiv_colimit hΨ p L₁).some⟩⟩
  · rintro ⟨K, T, Φ, hK, hf, hΦ, hH⟩
    obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
    exact ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, fun p =>
      ⟨((hH p).some.trans (nonempty_sublinkValue_equiv_colimit hΨ p L₁).some.symm).toModuleIso⟩⟩

end FoamCat.KirbyColour

end
