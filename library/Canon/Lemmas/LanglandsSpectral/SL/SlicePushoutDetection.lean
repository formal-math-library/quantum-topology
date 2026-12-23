import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.InfinityCat.CorepresentedFibreProductClasses

/-!
# Trivial fibrations over a part of an affine

Let `K` be a left fibration over dg algebras with a strongly initial vertex over `R`, and `q` a
left fibration over `K` whose corepresenting vertex gives a map `R ⟶ T`, replaced by a cell
extension `F`.  If `q` is a trivial fibration over a part of `K` closed under targets of edges
that contains the point of another cell extension `C`, then cobase change of `C` along `F` is
bijective on homology.

## Main results

* `LanglandsSpectral.isHomologyBijective_pushHom`
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  CommDGAlgCat DerivedGeometry DerivedGeometry.CellExtension

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The map of an edge of a map of algebras that becomes invertible is bijective on homology. -/
theorem isHomologyBijective_of_isInvertibleEdge [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}
    {f : X.1 ⟶ Y.1}
    (h : InfinityCat.IsInvertibleEdge
      (morphismEdge (homOfMap (X := X) (Y := Y) f) : SSet.Edge (X := DGAlgebra k) _ _)) :
    IsHomologyBijective f := by
  have := isHomologyBijective_simplexMap (dgEdge (X := X) (Y := Y) f) (h.map (toAnimated k))
  rwa [show simplexMap ((dgEdge (X := X) (Y := Y) f).edge : (DGAlgebra k).obj (op ⦋1⦌))
      (Fin.zero_le (1 : Fin 2)) = f from
    (congrArg underlyingAlgMap
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans
      (underlyingAlgMap_homOfMap f)] at this

/-- The class of the edge of a map bijective on homology is invertible. -/
theorem isIso_edgeClass_morphismEdge [Algebra ℚ k] {X Y : (semifreeAlgebras k).Obj}
    {f : X.1 ⟶ Y.1} (hf : IsHomologyBijective f) :
    IsIso (edgeClass (X := (DGAlgebra k : SSet.{u + 1}))
      (morphismEdge (homOfMap (X := X) (Y := Y) f))) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hf.isInvertibleEdge_algebraEdge)

/-- Classes of the edges of maps compose. -/
theorem edgeClass_morphismEdge_comp {X Y Z : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (g : Y.1 ⟶ Z.1) :
    edgeClass (X := (DGAlgebra k : SSet.{u + 1})) (morphismEdge (homOfMap (X := X) (Y := Y) f)) ≫
        edgeClass (morphismEdge (homOfMap (X := Y) (Y := Z) g)) =
      edgeClass (morphismEdge (homOfMap (X := X) (Y := Z) (f ≫ g))) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfMap (X := X) (Y := Y) f)
    (homOfMap (X := Y) (Y := Z) g) (homOfMap (X := X) (Y := Z) (f ≫ g))).2 (homOfMap_comp f g).symm
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    (t.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)).toTruncated

/-- A left fibration trivial over an upward closed part is trivial over the slice under a point
of it. -/
theorem trivialFibrations_snd_forget {K E : SSet.{u}} [Quasicategory K] {q : E ⟶ K}
    {P : Set (K _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P)
    (hq : trivialFibrations (pullback.snd q (InfinityCat.fullSubcomplex K P).ι))
    {y : K _⦋0⦌} (hy : y ∈ P) :
    trivialFibrations
      (pullback.snd q (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K))) := by
  let π := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)
  obtain ⟨o, ho, hoy⟩ := DerivedGeometry.exists_slice_vertex y
  have hr : Subcomplex.range π ≤ InfinityCat.fullSubcomplex K P := by
    rintro d _ ⟨s, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    obtain ⟨e⟩ := ho.nonempty_edge ((altSlice (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)).map v.op s)
    exact hP _ _ (e.map π) (hoy.symm ▸ hy)
  let π' := Subcomplex.lift π hr
  have hπ : π' ≫ (InfinityCat.fullSubcomplex K P).ι = π := Subcomplex.lift_ι _ _
  have sq := (IsPullback.of_hasPullback q π)
  let l : pullback q π ⟶ pullback q (InfinityCat.fullSubcomplex K P).ι :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ π') (by
      rw [Category.assoc, hπ, pullback.condition])
  have sq' : IsPullback l (pullback.snd q π) (pullback.snd q
      (InfinityCat.fullSubcomplex K P).ι) π' := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q (InfinityCat.fullSubcomplex K P).ι)
    rw [pullback.lift_fst, hπ]
    exact IsPullback.of_hasPullback q π
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq' hq

/-- **A trivial leg makes the pushout arrow invertible.**  When the fibre product of two
corepresented left fibrations projects trivially to the second, the image of an edge from the
corepresenting vertex of the second leg of the slices to that of their fibre product is
invertible. -/
theorem isInvertibleEdge_of_trivialFibrations_snd {X S Y P A B : SSet.{u}} [Quasicategory S]
    {p : X ⟶ S} (hp : leftFibrations p) {x : X _⦋0⦌} (hx : IsStronglyInitial x) {d a b : S _⦋0⦌}
    {g : Y ⟶ X} {h : P ⟶ X}
    {ga : A ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ S)}
    {gb : B ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ S)}
    (hg : leftFibrations g) (hh : leftFibrations h) (hga : leftFibrations ga)
    (hgb : leftFibrations gb) {y : Y _⦋0⦌} {o : P _⦋0⦌} {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (hy : IsStronglyInitial y) (ho : IsStronglyInitial o) (ha₀ : IsStronglyInitial a₀)
    (hb₀ : IsStronglyInitial b₀) (εa : Edge d a) (εb : Edge d b)
    (hεa : ga.app _ a₀ = altSlice.edgeVertex d εa) (hεb : gb.app _ b₀ = altSlice.edgeVertex d εb)
    (ix : hoObj (p.app _ x) ⟶ hoObj d) [IsIso ix]
    (ia : hoObj (p.app _ (g.app _ y)) ⟶ hoObj a) [IsIso ia]
    (ib : hoObj (p.app _ (h.app _ o)) ⟶ hoObj b) [IsIso ib]
    (α : hoObj x ⟶ hoObj (g.app _ y)) (hα : imageClass p α ≫ ia = ix ≫ edgeClass εa)
    (β : hoObj x ⟶ hoObj (h.app _ o)) (hβ : imageClass p β ≫ ib = ix ≫ edgeClass εb)
    {w : (pullback ga gb) _⦋0⦌} (hw : IsStronglyInitial w)
    (htriv : trivialFibrations (pullback.snd g h)) {w' : B _⦋0⦌}
    (hw' : (pullback.snd ga gb).app _ w = w') (η : Edge b₀ w') :
    InfinityCat.IsInvertibleEdge (η.map (gb ≫ altSlice.forget _)) := by
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have := hh.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration h
  have : @IsIso _ _ (hoObj (p.app _ x)) (hoObj ((𝟙 S : S ⟶ S).app _ d)) ix :=
    (inferInstance : IsIso ix)
  have : @IsIso _ _ (hoObj (p.app _ (g.app _ y))) (hoObj ((𝟙 S : S ⟶ S).app _ a)) ia :=
    (inferInstance : IsIso ia)
  have : @IsIso _ _ (hoObj (p.app _ (h.app _ o))) (hoObj ((𝟙 S : S ⟶ S).app _ b)) ib :=
    (inferInstance : IsIso ib)
  obtain ⟨z, fa, fb, hz, -, hfb, -, hzb, -, -, jb, eb, hjb⟩ :=
    SSet.leftFibrations.exists_isStronglyInitial_pullback_of_classes (T := 𝟙 S)
      (InfinityCat.isEquivalence_of_isIso _) hp hx hg hh hga hgb hy ho ha₀ hb₀ εa εb hεa hεb
      ix ia ib α (hα.trans (congrArg (ix ≫ ·) (congrArg edgeClass (Edge.ext rfl))))
      β (hβ.trans (congrArg (ix ≫ ·) (congrArg edgeClass (Edge.ext rfl)))) hw
  have hend : IsStronglyInitial (fb.app _ w') :=
    (congrArg IsStronglyInitial (hzb.trans (congrArg (fb.app _) hw'))).mp
      ((isStronglyInitial_app_iff_of_trivialFibration htriv z).2 hz)
  have hstart : IsStronglyInitial (fb.app _ b₀) := by
    have hib : IsIso ib := inferInstance
    have : IsIso (imageClass (h ≫ p) jb ≫ eqToHom (congrArg hoObj eb)) := by rw [hjb]; exact hib
    have : IsIso (imageClass (h ≫ p) jb) :=
      IsIso.of_isIso_comp_right _ (eqToHom (congrArg hoObj eb))
    have hjb' := isIso_of_isIso_imageClass
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hh hp) jb
    obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq jb
    obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge j).2
      ((SSet.isInvertibleEdge_iff_isIso_homMk j).2 (by rw [hj]; exact hjb'))).nonempty_invStruct
    exact ho.of_invStruct I
  refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
    ((hstart.isInvertibleEdge hend (η.map fb)).map (h ≫ p))
  change (fb ≫ h ≫ p).app _ η.edge = _
  rw [hfb, Category.comp_id]
  rfl

variable [Algebra ℚ k] {R : (semifreeAlgebras k).Obj} {K E : SSet.{u + 1}}
  {v : K ⟶ (DGAlgebra k : SSet.{u + 1})} {q : E ⟶ K}

/-- **Trivial over a part, bijective after cobase change.**  If `q` is trivial over a part that
contains the point of `C`, cobase change of `C` along the algebra of `q` is bijective on
homology. -/
theorem isHomologyBijective_pushHom (hv : leftFibrations v) {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (hxR : v.app _ x = vertexOf R) (hq : leftFibrations q)
    {e : E _⦋0⦌} (he : IsStronglyInitial e) {T : (semifreeAlgebras k).Obj}
    (heT : v.app _ (q.app _ e) = vertexOf T) (α : Edge x (q.app _ e)) (F : CellExtension R.1)
    {r : (semifreeTotal F).1 ⟶ T.1} (hr : IsHomologyBijective r)
    (hα : (α.map v).edge = (morphismEdge (homOfMap (X := R) (Y := T) (F.incl ≫ r))).edge)
    (C : CellExtension R.1) {P : Set (K _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P)
    (htriv : trivialFibrations (pullback.snd q (InfinityCat.fullSubcomplex K P).ι))
    {y : K _⦋0⦌} (ε : Edge x y)
    (hε : (ε.map v).edge = (morphismEdge (homOfMap (X := R) (Y := semifreeTotal C) C.incl)).edge)
    (hy : y ∈ P) : IsHomologyBijective (C.pushHom F.incl) := by
  have hS : SSet.Quasicategory (DGAlgebra k : SSet.{u + 1}) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  let a : (DGAlgebra k : SSet.{u + 1}) _⦋0⦌ := vertexOf (semifreeTotal F)
  let b : (DGAlgebra k : SSet.{u + 1}) _⦋0⦌ := vertexOf (semifreeTotal C)
  let π := altSlice.forget (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ K)
  obtain ⟨o, ho, hoy⟩ := DerivedGeometry.exists_slice_vertex y
  have hπ : leftFibrations π := altSlice.leftFibrations_forget _
  -- the three identifications
  let ix : hoObj (v.app _ x) ⟶ hoObj (vertexOf R : (DGAlgebra k : SSet.{u + 1}) _⦋0⦌) :=
    eqToHom (congrArg hoObj hxR)
  let er : Edge (X := (DGAlgebra k : SSet.{u + 1})) a (vertexOf T) :=
    morphismEdge (homOfMap (X := semifreeTotal F) (Y := T) r)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : hoObj a ≅ hoObj (vertexOf T : (DGAlgebra k : SSet.{u + 1}) _⦋0⦌),
      ρ.hom = edgeClass er :=
    ⟨@asIso _ _ _ _ (edgeClass er) (isIso_edgeClass_morphismEdge hr), rfl⟩
  let ia : hoObj (v.app _ (q.app _ e)) ⟶ hoObj a := eqToHom (congrArg hoObj heT) ≫ ρ.inv
  have hyC : v.app _ y = b := by
    refine (congrArg (v.app _) ε.tgt_eq.symm).trans ((δ_naturality_apply v 0 ε.edge).trans ?_)
    refine (congrArg ((DGAlgebra k).δ 0) hε).trans ?_
    exact (morphismEdge (homOfMap (X := R) (Y := semifreeTotal C) C.incl)).tgt_eq
  let ib : hoObj (v.app _ (π.app _ o)) ⟶ hoObj b :=
    eqToHom (congrArg hoObj ((congrArg (v.app _) hoy).trans hyC))
  let εa : Edge (X := (DGAlgebra k : SSet.{u + 1})) (vertexOf R) a :=
    morphismEdge (homOfMap (X := R) (Y := semifreeTotal F) F.incl)
  let εb : Edge (X := (DGAlgebra k : SSet.{u + 1})) (vertexOf R) b :=
    morphismEdge (homOfMap (X := R) (Y := semifreeTotal C) C.incl)
  have hεar : edgeClass εa ≫ edgeClass er =
      edgeClass (X := (DGAlgebra k : SSet.{u + 1}))
        (morphismEdge (homOfMap (X := R) (Y := T) (F.incl ≫ r))) :=
    edgeClass_morphismEdge_comp (X := R) (Y := semifreeTotal F) (Z := T) F.incl r
  have hαT : edgeClass (α.map v) ≫ eqToHom (congrArg hoObj heT) =
      ix ≫ edgeClass εa ≫ ρ.hom :=
    (edgeClass_comp_eqToHom (α.map v)
      (morphismEdge (homOfMap (X := R) (Y := T) (F.incl ≫ r))) hα hxR heT).trans
      (congrArg (ix ≫ ·) (hεar.symm.trans (congrArg (edgeClass εa ≫ ·) hρ.symm)))
  have hα' : imageClass v (edgeClass α) ≫ ia = ix ≫ edgeClass εa :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ.inv) hαT)).trans
      ((Category.assoc _ _ _).trans (congrArg (ix ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (edgeClass εa ≫ ·) ρ.hom_inv_id).trans (Category.comp_id _)))))
  let ε' : Edge x (π.app _ o) := Edge.mk ε.edge ε.src_eq (ε.tgt_eq.trans hoy.symm)
  have hβ : imageClass v (edgeClass ε') ≫ ib = ix ≫ edgeClass εb :=
    edgeClass_comp_eqToHom (ε'.map v) εb hε hxR ((congrArg (v.app _) hoy).trans hyC)
  -- the pushout
  obtain ⟨w, hw, -, hwb⟩ := exists_isStronglyInitial_pullback_restrictSlice F C
  obtain ⟨η, hη⟩ := altSlice.exists_edge_identity (D := (DGAlgebra k : SSet.{u + 1}))
    (morphismEdge (homOfMap (X := semifreeTotal C) (Y := semifreePushout F C) (C.pushHom F.incl)))
  have hinv := isInvertibleEdge_of_trivialFibrations_snd hv hx hq hπ
    (leftFibrations_restrictSlice_incl F) (leftFibrations_restrictSlice_incl C) he ho
    (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _) εa εb
    (restrictSlice_identity _) (restrictSlice_identity _) ix ia ib (edgeClass α) hα'
    (edgeClass ε') hβ hw (trivialFibrations_snd_forget hP htriv hy) hwb η
  refine isHomologyBijective_of_isInvertibleEdge (X := semifreeTotal C) (Y := semifreePushout F C)
    (InfinityCat.isInvertibleEdge_of_edge_eq ?_ hinv)
  exact ((Edge.map_edge η _).trans (congrArg (fun φ => φ.app (op ⦋1⦌) η.edge)
    (restrictSlice_forget (homOfMap (X := R) (Y := semifreeTotal C) C.incl)))).trans hη

end LanglandsSpectral

end
