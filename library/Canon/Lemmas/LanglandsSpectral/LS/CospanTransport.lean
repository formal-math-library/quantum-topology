import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.InfinityCat.LocalCospanLoops
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Loops at the end of a cospan along which a left fibration is local

Let a left fibration be local along a cone over a cospan `l → o ← r`, let the leg from `l` be the
leg from `r` up to an isomorphism, and let the points over the apex that are transported to one
component over `r` be in one component.  Then the transport from `r` to `o` is full: every loop at
a transported point comes from the foot `r`, since the components over the apex are the double
cosets of the loops of `o` by those of the two feet.

## Main results

* `LanglandsSpectral.full_isTransport_cospan`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory InfinityCat.mapOver HomotopicalAlgebra
open HigherCat (hoMap hoVertex pathClass)
open SSet (leftFibrations hoObj edgeClass cospanVertex leftLeg rightLeg Subcomplex)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

section Groupoid

variable {A C D E : Type*} [Category A] [Category C] [Category D] [Category E]

/-- Over one foot up to isomorphism, the double cosets of the end have one element only if the
functor from that foot is full. -/
theorem full_of_doubleCosets (hC : ∀ {x y : C} (f : x ⟶ y), IsIso f) (hD : ∀ {x y : D} (f : x ⟶ y),
    IsIso f) (FA : A ⥤ D)
    (FB : C ⥤ D) (G : D ⥤ E) [(FB ⋙ G).Full] (Θ : C ⥤ A) [Θ.Full] (η : Θ ⋙ FA ≅ FB)
    (H : ∀ {a a' : A} {b b' : C} (m : FA.obj a ⟶ FB.obj b) (m' : FA.obj a' ⟶ FB.obj b'),
      (b ⟶ b') → ∃ (α : a ⟶ a') (β : b ⟶ b'), m ≫ FB.map β = FA.map α ≫ m') : FB.Full where
  map_surjective {y y'} l := by
    have := hD l
    obtain ⟨j⟩ := nonempty_hom_of_comp (F := FB) (G := G) (inv l)
    have := hC j
    obtain ⟨α, β, h⟩ := H (η.hom.app y ≫ l ≫ FB.map j) (η.hom.app y) (𝟙 y)
    have := hC β
    obtain ⟨γ, rfl⟩ := Θ.map_surjective α
    have hn : FA.map (Θ.map γ) ≫ η.hom.app y = η.hom.app y ≫ FB.map γ := η.hom.naturality γ
    have h' : l ≫ FB.map j ≫ FB.map β = FB.map γ :=
      (cancel_epi (η.hom.app y)).1 (by simpa [hn] using h)
    exact ⟨γ ≫ inv β ≫ inv j, by simp [← h']⟩

/-- A functor is full when it is so after an equivalence. -/
theorem full_of_iso_comp (F : A ⥤ C) [F.IsEquivalence] {G : C ⥤ D} {K : A ⥤ D} (i : F ⋙ G ≅ K)
    [K.Full] : G.Full :=
  Functor.Full.of_iso ((Functor.isoWhiskerLeft F.inv i.symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso G ≪≫ Functor.leftUnitor G)

end Groupoid

/-- The edge of the cospan from the left foot. -/
abbrev cospanEdgeLeft : SSet.Edge.{u} (cospanVertex WalkingCospan.left)
    (cospanVertex WalkingCospan.one) :=
  nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl :
    (AsSmall.up.obj WalkingCospan.left : AsSmall.{u, 0, 0} WalkingCospan) ⟶
      AsSmall.up.obj WalkingCospan.one)

/-- The edge of the cospan from the right foot. -/
abbrev cospanEdgeRight : SSet.Edge.{u} (cospanVertex WalkingCospan.right)
    (cospanVertex WalkingCospan.one) :=
  nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inr :
    (AsSmall.up.obj WalkingCospan.right : AsSmall.{u, 0, 0} WalkingCospan) ⟶
      AsSmall.up.obj WalkingCospan.one)

/-- An edge between vertices of a full subcomplex of a nerve lies in it. -/
theorem exists_edge_objectSubcomplex {I : Type} [SmallCategory I] {P : Set I}
    {S : (nerve (AsSmall.{u} I)).Subcomplex} (hS : S = objectSubcomplex P)
    {x y : (S : SSet.{u}) _⦋0⦌} (e : SSet.Edge x.1 y.1) :
    ∃ e' : SSet.Edge x y, e'.edge.1 = e.edge := by
  subst hS
  have hm : e.edge ∈ (objectSubcomplex P).obj (op ⦋1⦌) := by
    refine (mem_objectSubcomplex_iff _).2 fun i ↦ ?_
    have hx := (mem_objectSubcomplex_iff _).1 x.2 0
    have hy := (mem_objectSubcomplex_iff _).1 y.2 0
    rw [← e.src_eq] at hx
    rw [← e.tgt_eq] at hy
    match i with
    | 0 => exact hx
    | 1 => exact hy
  exact ⟨SSet.Edge.mk ⟨e.edge, hm⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B} {T : SSet.{u}} (d : T ⟶ B)
  (i : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ T) {t : T _⦋0⦌}

/-- **Every loop at the end comes from a foot.** -/
theorem full_isTransport_cospan (hW : leftFibrations W.hom)
    (hj : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T))
    (ar : SSet.Edge t (i.app _ (cospanVertex WalkingCospan.right)))
    (hinj : ∀ (x x' : (pullback W.hom (SSet.const (X := Δ[0]) (d.app _ t))) _⦋0⦌) y,
      Transports (edgeClass (ar.map d)) x y → Transports (edgeClass (ar.map d)) x' y →
        SSet.π₀.mk x = SSet.π₀.mk x')
    (θ : hoObj ((i ≫ d).app _ (cospanVertex WalkingCospan.right)) ⟶
      hoObj ((i ≫ d).app _ (cospanVertex WalkingCospan.left))) [IsIso θ]
    (hθ : θ ≫ edgeClass (cospanEdgeLeft.map (i ≫ d)) = edgeClass (cospanEdgeRight.map (i ≫ d)))
    {q : B _⦋0⦌} (ρ : hoObj ((i ≫ d).app _ (cospanVertex WalkingCospan.one)) ⟶ hoObj q)
    [hRρ : IsIso (edgeClass (cospanEdgeRight.map (i ≫ d)) ≫ ρ)]
    {Φ : FibreHo W ((i ≫ d).app _ (cospanVertex WalkingCospan.right)) ⥤
      FibreHo W ((i ≫ d).app _ (cospanVertex WalkingCospan.one))}
    (hΦ : IsTransport (edgeClass (cospanEdgeRight.map (i ≫ d))) Φ) : Φ.Full := by
  let D := i ≫ d
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hW b
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, arr⟩, vo, hvo, ao⟩ := SSet.exists_leg_vertices.{u}
  have hLO : Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ leftLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  have hRO : Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ rightLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  let rL := precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)) hLO W.hom
  let rR := precomp (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)) hRO W.hom
  let voL := (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)).app _ vo
  let voR := (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)).app _ vo
  have hl : (leftLeg.ι ≫ D).app _ vl = D.app _ (cospanVertex WalkingCospan.left) :=
    congrArg (D.app (op ⦋0⦌)) hvl
  have hr : (rightLeg.ι ≫ D).app _ vr = D.app _ (cospanVertex WalkingCospan.right) :=
    congrArg (D.app (op ⦋0⦌)) hvr
  have ho : ((leftLeg.{u} ⊓ rightLeg).ι ≫ D).app _ vo = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  have hoL : (leftLeg.ι ≫ D).app _ voL = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  have hoR : (rightLeg.ι ≫ D).app _ voR = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  obtain ⟨a, ha⟩ := exists_edge_objectSubcomplex rfl (x := vl) (y := voL)
    (cospanEdgeLeft.ofEq hvl.symm hvo.symm)
  obtain ⟨b, hb⟩ := exists_edge_objectSubcomplex rfl (x := vr) (y := voR)
    (cospanEdgeRight.ofEq hvr.symm hvo.symm)
  have hea : diagramEdge (leftLeg.ι ≫ D) a hl hoL = cospanEdgeLeft.map D :=
    SSet.Edge.ext (congrArg (D.app (op ⦋1⦌)) ha)
  have heb : diagramEdge (rightLeg.ι ≫ D) b hr hoR = cospanEdgeRight.map D :=
    SSet.Edge.ext (congrArg (D.app (op ⦋1⦌)) hb)
  obtain ⟨ΦL, hΦL⟩ := exists_isTransport hW (edgeClass (cospanEdgeLeft.map D))
  obtain ⟨Θ, hΘ⟩ := exists_isTransport hW θ
  obtain ⟨P, hP⟩ := exists_isTransport hW ρ
  obtain ⟨χ, hχ⟩ := exists_isTransport hW (edgeClass (cospanEdgeRight.map (i ≫ d)) ≫ ρ)
  have := @IsTransport.isEquivalence _ _ _ _ hW _ _ hRρ _ hχ
  have := hΘ.isEquivalence hW
  let EL := hoMap (evalTo W.hom hl)
  let ER := hoMap (evalTo W.hom hr)
  let EO := hoMap (evalTo W.hom ho)
  have : EL.IsEquivalence := isEquivalence_hoMap (isWeakEquivalence_evalTo hW hl al)
  have : ER.IsEquivalence := isEquivalence_hoMap (isWeakEquivalence_evalTo hW hr arr)
  have : EO.IsEquivalence := isEquivalence_hoMap (isWeakEquivalence_evalTo hW ho ao)
  -- the legs as transports
  obtain ⟨iL⟩ : Nonempty (EL ⋙ ΦL ≅ hoMap rL ⋙ EO) := by
    obtain ⟨j⟩ := (hea ▸ hΦL).nonempty_iso_diagram hW (leftLeg.ι ≫ D) a hl hoL
    rw [← hoMap_comp, precomp_evalTo W.hom _ hLO (rfl : _ = voL) hoL ho]
    exact ⟨j⟩
  obtain ⟨iR⟩ : Nonempty (ER ⋙ Φ ≅ hoMap rR ⋙ EO) := by
    obtain ⟨j⟩ := (heb ▸ hΦ).nonempty_iso_diagram hW (rightLeg.ι ≫ D) b hr hoR
    rw [← hoMap_comp, precomp_evalTo W.hom _ hRO (rfl : _ = voR) hoR ho]
    exact ⟨j⟩
  obtain ⟨iθ⟩ := hΘ.nonempty_iso_comp hW hΦL hΦ hθ
  obtain ⟨iρ⟩ := hΦ.nonempty_iso_comp hW hP hχ rfl
  have : (hoMap rR ⋙ (EO ⋙ P)).Full :=
    Functor.Full.of_iso ((Functor.isoWhiskerLeft ER iρ).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight iR P ≪≫ Functor.associator _ _ _)
  let η : (ER ⋙ Θ ⋙ EL.inv) ⋙ hoMap rL ≅ hoMap rR :=
    Functor.fullyFaithfulCancelRight EO (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (ER ⋙ Θ ⋙ EL.inv) iL.symm ≪≫
      Functor.isoWhiskerLeft ER (Functor.isoWhiskerLeft Θ
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight EL.asEquivalence.counitIso ΦL ≪≫
          Functor.leftUnitor ΦL) ≪≫ iθ) ≪≫ iR)
  -- the components of maps out of the cospan
  have sq := isPullback_precomp_union W.hom D SSet.leftLeg_sup_rightLeg hLO hRO
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)) hLO
  have hL := HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence] at hj
  have hev : precomp i (rfl : i ≫ d = D) W.hom ≫ precomp rightLeg.ι (rfl : rightLeg.ι ≫ D = _)
      W.hom ≫ evalTo W.hom hr =
        evalTo W.hom (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.right)) = _) :=
    (congrArg (_ ≫ ·) (precomp_evalTo W.hom rightLeg.ι rfl hvr rfl hr)).trans
      (precomp_evalTo W.hom i rfl rfl rfl rfl)
  have H : ∀ {a a' : ((SSet.truncation 2).obj (mapOver (leftLeg.ι ≫ D) W.hom)).HomotopyCategory}
      {b b' : ((SSet.truncation 2).obj (mapOver (rightLeg.ι ≫ D) W.hom)).HomotopyCategory}
      (m : (hoMap rL).obj a ⟶ (hoMap rR).obj b) (m' : (hoMap rL).obj a' ⟶ (hoMap rR).obj b'),
      (b ⟶ b') → ∃ (α : a ⟶ a') (β : b ⟶ b'),
        m ≫ (hoMap rR).map β = (hoMap rL).map α ≫ m' := by
    intro a a' b b' m m' c
    obtain ⟨a, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨a', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective a'
    obtain ⟨b, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨b', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective b'
    obtain ⟨v, hv₁, hv₂, rfl⟩ := HigherCat.exists_pathClass_eq (a := rL) (b := rR) m
    obtain ⟨v', hv₁', hv₂', rfl⟩ := HigherCat.exists_pathClass_eq (a := rL) (b := rR) m'
    refine (HigherCat.π₀_mk_eq_iff_pathClass hv₁ hv₂ hv₁' hv₂').1 ?_
    have lift : ∀ (v : (HigherCat.hoPullback rL rR) _⦋0⦌) (b : (mapOver (rightLeg.ι ≫ D) W.hom)
        _⦋0⦌), (HigherCat.hoPullback.snd rL rR).app _ v = b → ∃ ζ : (mapOver d W.hom) _⦋0⦌,
          SSet.π₀.mk ((precomp i (rfl : i ≫ d = D) W.hom ≫
            HigherCat.hoPullback.lift sq.w).app _ ζ) = SSet.π₀.mk v ∧
          Transports (edgeClass (ar.map d)) ((evalTo W.hom (rfl : d.app _ t = _)).app _ ζ)
            ((evalTo W.hom hr).app _ b) := by
      rintro v _ rfl
      obtain ⟨ζ, hζ⟩ := (hj.comp hL).bijective_mapπ₀.2 (SSet.π₀.mk v)
      obtain ⟨ζ, rfl⟩ := SSet.π₀.mk_surjective ζ
      have hb : SSet.π₀.mk ((evalTo W.hom hr).app _ ((HigherCat.hoPullback.snd rL rR).app _ v)) =
          SSet.π₀.mk ((evalTo W.hom (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.right)) =
            _)).app _ ζ) := by
        rw [← hev, ← HigherCat.hoPullback.lift_snd sq.w]
        exact (congrArg (SSet.mapπ₀ (HigherCat.hoPullback.snd rL rR ≫ evalTo W.hom hr)) hζ).symm
      exact ⟨ζ, hζ, (transports_evalTo d ar rfl rfl ζ).congr hW rfl hb.symm⟩
    obtain ⟨ζ, hζ, hT⟩ := lift v b hv₂
    obtain ⟨ζ', hζ', hT'⟩ := lift v' b' hv₂'
    have hbb : SSet.π₀.mk ((evalTo W.hom hr).app _ b) = SSet.π₀.mk ((evalTo W.hom hr).app _ b') :=
      congrArg (SSet.mapπ₀ (evalTo W.hom hr)) (π₀_mk_eq_iff_nonempty_hom.2 ⟨c⟩)
    have h := (isWeakEquivalence_evalTo hW (rfl : d.app _ t = _) ht).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ ζ).trans ((hinj _ _ _ (hT.congr hW rfl hbb) hT').trans
        (SSet.mapπ₀_mk _ ζ').symm))
    exact hζ.symm.trans ((congrArg (SSet.mapπ₀ _) h).trans hζ')
  have := full_of_doubleCosets isIso_hom isIso_hom (hoMap rL) (hoMap rR) (EO ⋙ P)
    (ER ⋙ Θ ⋙ EL.inv) η H
  exact full_of_iso_comp ER iR

end LanglandsSpectral

end
