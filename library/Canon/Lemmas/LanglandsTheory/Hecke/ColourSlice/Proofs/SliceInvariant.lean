import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.FrameMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.OutputNodes
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceFrame

/-!
# The lattices of the points of a slice at a Hecke output

A point of the slice of the transport to the part at a Hecke output under a chain `v` is framed in
the first bundle of `v`.  Its lattices at the cuts are a family that agrees at the first and the
last cut with the lattices of `v`, and along which two cuts differ by powers of the ideal of the
labels where they do.  The family is natural and determines the point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.Frame.cutConditions`, `LanglandsTheory.Hecke.sliceConditions`: the
  conditions on the families of lattices.
* `LanglandsTheory.Hecke.cutFamily`: the family of a point of the slice.

## Main results

* `LanglandsTheory.Hecke.cutFamily_map`, `LanglandsTheory.Hecke.cutFamily_push`
* `LanglandsTheory.Hecke.existsUnique_sliceHom_of_cutFamily`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat
open LanglandsTheory.PointsDescend
open FactorisationOperation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

/-- The first or the last cut. -/
abbrev endpointInputs (σ : FactorisationOperation.{w}) (ε : Bool) : InputSet σ :=
  bif ε then endInputs σ else startInputs σ

/-- An equality of operations takes the nodes around all labels to those of the same name. -/
theorem identityMap_lift {ρ σ σ' : FactorisationOperation.{w}} {o : σ ⟶ σ'} (e : σ = ρ)
    (e' : σ' = ρ) (ho : o = eqToHom (e.trans e'.symm)) (h : (colour σ).isHecke = true)
    (h' : (colour σ').isHecke = true) :
    (topNode h').lift o = topNode h ∧
      ∀ U : InputSet σ', ∃ V : InputSet ρ, inputsAt e' V = U ∧
        (fullNode h' U ∅).lift o = fullNode h (inputsAt e V) ∅ := by
  subst e e' ho
  exact ⟨ChainNode.lift_id _, fun U => ⟨U, rfl, ChainNode.lift_id _⟩⟩

namespace LatticeConditions

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {T : AffineTorsor k H (discRing x)}
  {n : ℕ} {e : Fin n → Fin n → H} {J E : Type u} {D : LatticeConditions T e J E}
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

/-- Equal families have equal lattices. -/
theorem Family.pushLattice_of_push_eq (hc : FDComod.IsComatrix (k := k) e) {g : A →ₐ[k] B}
    {a : D.Family A} {a' : D.Family B} (h : a.push hc g = a') :
    ∃ hg : g.comp a.map = a'.map, ∀ j, pushLattice T hg (a.lattice j) = a'.lattice j := by
  subst h
  exact ⟨rfl, fun _ => rfl⟩

end LatticeConditions

namespace Frame

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I] {b : FrameBase X H I} {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {n : ℕ} {e : Fin n → Fin n → H}

section Family

variable {J E : Type u} (D : LatticeConditions b.affine e J E)

/-- The family of the lattices of a framed chain at chosen cuts. -/
def toFamily (f : Frame b A) (U : J → InputSet A.operation)
    (h : D.Satisfies f.map.hom fun j => f.cutLattice e (U j)) : D.Family A.algebra :=
  ⟨f.map.hom, fun j => f.cutLattice e (U j), h⟩

/-- Morphisms carry the families to each other. -/
theorem toFamily_push (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A) (F : A ⟶ B)
    (hl : Function.Surjective (labelMap F.operation)) (hB : (colour B.operation).isHecke = true)
    (f' : Frame b B) (hf : f.push F hl hB = f') (U : J → InputSet A.operation)
    (U' : J → InputSet B.operation)
    (hle : ∀ j, fullNode f.isHecke (U j) ∅ ≤ (fullNode hB (U' j) ∅).lift F.operation)
    (h : D.Satisfies f.map.hom fun j => f.cutLattice e (U j))
    (h' : D.Satisfies f'.map.hom fun j => f'.cutLattice e (U' j)) :
    (f.toFamily D U h).push hc F.map.hom = f'.toFamily D U' h' := by
  subst hf
  exact LatticeConditions.Family.eq_of rfl fun j =>
    heq_of_eq (f.pushLattice_cutLattice e hc F hl hB (U j) (U' j) (hle j))

/-- Equal families have equal lattices. -/
theorem pushLattice_of_toFamily_eq (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A)
    (f' : Frame b B) {g : A.algebra ⟶ B.algebra} {U : J → InputSet A.operation}
    {U' : J → InputSet B.operation} {h : D.Satisfies f.map.hom fun j => f.cutLattice e (U j)}
    {h' : D.Satisfies f'.map.hom fun j => f'.cutLattice e (U' j)}
    (he : (f.toFamily D U h).push hc g.hom = f'.toFamily D U' h') :
    ∃ hg : f.map ≫ g = f'.map, ∀ j,
      pushLattice b.affine (g := g.hom) (f := f.map.hom) (f' := f'.map.hom)
        (congrArg CommAlgCat.Hom.hom hg) (f.cutLattice e (U j)) = f'.cutLattice e (U' j) := by
  obtain ⟨hg, hl⟩ := LatticeConditions.Family.pushLattice_of_push_eq hc he
  exact ⟨CommAlgCat.hom_ext hg, hl⟩

end Family

variable {ρ : FactorisationOperation.{w}} (hρ : (colour ρ).isHecke = true) (σ : Label ρ → I)
  (L : Bool → Submodule (discRing (paramTuple b.tuple (AlgHom.id k b.disc.algebra)))
    (DiskRows n b.affine (AlgHom.id k b.disc.algebra)))
  (hL : ∀ ε, IsDiskLattice b.affine e (L ε))

/-- **The conditions on the lattices at the cuts of chains over an operation**: two cuts differ by
powers of the ideal of the labels where they do, and the first and the last are given. -/
def cutConditions : LatticeConditions b.affine e (ULift.{u} (InputSet ρ)) (ULift.{u} Bool) where
  fixed ε := L ε.down
  isDiskLattice_fixed ε := hL ε.down
  Cond := ULift.{u} ((InputSet ρ × InputSet ρ) ⊕ (Bool × Bool))
  lhs q := q.down.elim (fun p => Sum.inl ⟨p.2⟩)
    fun p => bif p.2 then Sum.inl ⟨endpointInputs ρ p.1⟩ else Sum.inr ⟨p.1⟩
  rhs q := q.down.elim (fun p => Sum.inl ⟨p.1⟩)
    fun p => bif p.2 then Sum.inr ⟨p.1⟩ else Sum.inl ⟨endpointInputs ρ p.1⟩
  ideal q := q.down.elim
    (fun p => b.puncturesIdeal (σ '' changedLabels (fullNode hρ p.1 ∅) (fullNode hρ p.2 ∅)))
    fun _ => ⊤

/-- A framed chain with the given first and last lattices satisfies them. -/
theorem satisfies_cutConditions (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A)
    (hA : A.operation = ρ) (hσ : ∀ j, f.label (labelsAt hA j) = σ j)
    (hend : ∀ ε, pushLattice b.affine (g := f.map.hom) (f := AlgHom.id k b.disc.algebra)
      (f' := f.map.hom) (AlgHom.comp_id _) (L ε) =
        f.cutLattice e (inputsAt hA (endpointInputs ρ ε))) :
    (cutConditions hρ σ L hL).Satisfies f.map.hom
      fun U => f.cutLattice e (inputsAt hA U.down) := by
  refine ⟨fun U => (f.isTorsorLattice_cutLattice e _).isDiskLattice, ?_⟩
  rintro ⟨⟨U, U'⟩ | ⟨ε, d⟩⟩
  · obtain ⟨N, hN⟩ := f.exists_pow_smul_cutLattice_le e hc
      (inputsAt hA U) (inputsAt hA U') subset_rfl
    refine ⟨N, ?_⟩
    rw [changedLabels_inputsAt hA hρ f.isHecke, ← Set.image_comp,
      show f.label ∘ labelsAt hA = σ from funext hσ] at hN
    exact hN
  · refine ⟨0, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    cases d
    · exact (hend ε).le
    · exact (hend ε).ge

end Frame

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {ρ : FactorisationOperation.{u + 1}} (hρ : (colour ρ).isHecke = true)
  (v : ChainFibre k H X (outputPart ρ))

/-- The frame of `v`. -/
abbrev outputFrame : Frame (outputBase hρ v) v.1 :=
  startFrame v.1 (isHecke_output hρ v)

variable {n : ℕ} (e : Fin n → Fin n → H)

/-- **The conditions on the lattices of the points of the slice**: the ends are those of `v`. -/
abbrev sliceConditions : LatticeConditions (outputBase hρ v).affine e (ULift.{u} (InputSet ρ))
    (ULift.{u} Bool) :=
  Frame.cutConditions (b := outputBase hρ v) hρ (fun j => ⟨labelsAt (ρ := outputPart ρ) v.2 j⟩)
    (fun ε => (outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε))
    fun _ => ((outputFrame hρ v).isTorsorLattice_cutLattice e _).isDiskLattice

variable {v} (hc : FDComod.IsComatrix (k := k) e) (y : (OutputSlice hC hC' v).obj)

include hc in
/-- At the first and the last cut the lattices of a point are those of `v`. -/
theorem pushLattice_sliceFrame_endpoint (ε : Bool) :
    pushLattice (outputBase hρ v).affine (AlgHom.comp_id (sliceFrame hρ y).map.hom)
        ((outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) =
      (sliceFrame hρ y).cutLattice e 
        (inputsAt (σ := y.1.1.operation) y.1.2 (endpointInputs ρ ε)) := by
  cases ε
  · exact (cutLattice_start hρ hc y).trans (congrArg ((sliceFrame hρ y).cutLattice e)
      (inputsAt_start (σ := y.1.1.operation) y.1.2).symm)
  · exact (cutLattice_end hρ hc y).trans (congrArg ((sliceFrame hρ y).cutLattice e)
      (inputsAt_end (σ := y.1.1.operation) y.1.2).symm)

include hc in
/-- The lattices of a point satisfy the conditions. -/
theorem satisfies_sliceFrame : (sliceConditions hρ v e).Satisfies (sliceFrame hρ y).map.hom
    fun U => (sliceFrame hρ y).cutLattice e (inputsAt (σ := y.1.1.operation) y.1.2 U.down) :=
  Frame.satisfies_cutConditions (b := outputBase hρ v) (e := e) hρ
    (fun j => ⟨labelsAt (ρ := outputPart ρ) v.2 j⟩)
    (fun ε => (outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε))
    (fun _ => ((outputFrame hρ v).isTorsorLattice_cutLattice e _).isDiskLattice) hc
    (sliceFrame hρ y) y.1.2 (sliceFrame_label hρ y)
    (pushLattice_sliceFrame_endpoint hρ e hc y)

/-- **The lattices of a point of the slice at the cuts.** -/
def cutFamily : (sliceConditions hρ v e).Family y.1.1.algebra :=
  (sliceFrame hρ y).toFamily (sliceConditions hρ v e)
    (fun U => inputsAt (σ := y.1.1.operation) y.1.2 U.down)
    (satisfies_sliceFrame hρ e hc y)

/-- Their parameters are those of the slice. -/
theorem cutFamily_map : (cutFamily hρ e hc y).map =
    (sliceParam (chainBase k H X) hC hC' (toOutputPart ρ) v y).hom :=
  congrArg CommAlgCat.Hom.hom (sliceFrame_map hρ y)

variable {y} {y' : (OutputSlice hC hC' v).obj}

/-- **The families are natural.** -/
theorem cutFamily_push (φ : y ⟶ y') :
    (cutFamily hρ e hc y).push hc (ChainPoint.Hom.map φ.1.1).hom = cutFamily hρ e hc y' := by
  have hle := fun U : ULift.{u} (InputSet ρ) => (sliceHom_facts hρ φ).2 U.down
  have hf := sliceFrame_push hρ φ
  rw [cutFamily, cutFamily]
  exact (sliceFrame hρ y).toFamily_push (sliceConditions hρ v e) hc φ.1.1
    (sliceHom_facts hρ φ).1.2 (isHecke_of_eq y'.1.2 hρ) (sliceFrame hρ y') hf
    (fun U => inputsAt (σ := y.1.1.operation) y.1.2 U.down) (fun U => inputsAt y'.1.2 U.down)
    hle _ _

variable (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)

include htop in
/-- **Two points of the slice with one family are uniquely isomorphic.** -/
theorem existsUnique_sliceHom_of_cutFamily (he : y.1.1.algebra = y'.1.1.algebra)
    (h : (cutFamily hρ e hc y).push hc (eqToHom he).hom = cutFamily hρ e hc y') :
    ∃! φ : y ⟶ y', ChainPoint.Hom.map φ.1.1 = eqToHom he := by
  let f := sliceFrame hρ y
  let f' := sliceFrame hρ y'
  obtain ⟨hmap, hlat⟩ := Frame.pushLattice_of_toFamily_eq _ hc f f' h
  have hy : y.1.1.operation = ρ := y.1.2
  have hy' : y'.1.1.operation = ρ := y'.1.2
  obtain ⟨hT, hN⟩ := identityMap_lift (o := eqToHom (hy.trans hy'.symm)) hy hy' rfl f.isHecke
    f'.isHecke
  obtain ⟨F, hFo, hFm, hF⟩ := f.exists_push_eq_of_cuts hc htop f'
    (eqToHom (hy.trans hy'.symm)) (eqToHom he) hmap (fun i => by
      obtain ⟨j, rfl⟩ := (bijective_labelsAt hy').2 i
      rw [(identityMap_facts (o := eqToHom (hy.trans hy'.symm)) hy hy' rfl).2.2.1 j]
      exact (sliceFrame_label hρ y j).trans (sliceFrame_label hρ y' j).symm)
    hT fun U' => ⟨inputsAt hy (hN U').choose, (hN U').choose_spec.2,
      (hlat ⟨(hN U').choose⟩).trans (congrArg (f'.cutLattice e) (hN U').choose_spec.1)⟩
  let φ₀ : y.1 ⟶ y'.1 := ⟨F, IsHomLift.of_fac' _ _ _ y.1.2 y'.1.2 (hFo.trans (by simp))⟩
  let y'' : (OutputSlice hC hC' v).obj := ⟨y'.1,
    y.2 ≫ (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map φ₀⟩
  have h₁ : sliceFrame hρ y'' = f' :=
    (sliceFrame_push hρ (CategoryOfElements.homMk y y'' φ₀ rfl)).symm.trans (hF _)
  have hfac : y.2 ≫ (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).map φ₀ =
      y'.2 := by
    refine Subtype.ext (Frame.chainHom_ext_of_push ((chainFibre_hom_operation y''.2).trans
      (chainFibre_hom_operation y'.2).symm) ?_ (slicePointHom_facts y'').2.1.2
      (slicePointHom_facts y').2.1.2 (isHecke_image hρ y') (outputFrame hρ v) ?_)
    · exact (cancel_mono (eqToHom (transportObj_snd (chainBase k H X) hC (toOutputPart ρ)
        y'.1).symm)).1
        ((sliceFrame_map hρ y'').symm.trans ((congrArg Frame.map h₁).trans (sliceFrame_map hρ y')))
    · exact (sliceFrame_push_sliceImageHom hρ y'').symm.trans
        ((congrArg (fun q : Frame (outputBase hρ v) y'.1.1 => q.push (sliceImageHom y')
          (sliceImageHom_facts y').2.1.2 (isHecke_image hρ y')) h₁).trans
            (sliceFrame_push_sliceImageHom hρ y'))
  refine ⟨CategoryOfElements.homMk y y' φ₀ hfac, hFm, fun ψ hψ =>
    CategoryOfElements.ext _ _ _ (Subtype.ext ?_)⟩
  exact Frame.chainHom_ext_of_push ((chainFibre_hom_operation ψ.1).trans
    (chainFibre_hom_operation φ₀).symm) (hψ.trans hFm.symm) (sliceHom_facts hρ ψ).1.2
    (sliceHom_facts hρ (CategoryOfElements.homMk y y' φ₀ hfac)).1.2 (isHecke_of_eq y'.1.2 hρ) f
    ((sliceFrame_push hρ ψ).trans (hF _).symm)

end LanglandsTheory.Hecke
