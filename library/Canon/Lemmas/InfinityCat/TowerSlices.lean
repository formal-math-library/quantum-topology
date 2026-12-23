import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Lemmas.InfinityCat.CoherentSliceHoms
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# The slices under the stages of a tower

Let `r ⟶ ⋯ ⟶ E 1 ⟶ E 0` be a tower under an object `r` of a simplicial category with Kan mapping
objects, and let the slices under the stages, as they restrict to the slice under `r`, land in the
full part of that slice on a set `P` of vertices. If every sphere of maps out of a stage over a
morphism of `P` fills at a later stage, the colimit of the slices maps to that part by a trivial
fibration.

## Main definitions and results

* `CoherentNerve.towerSlices`, `CoherentNerve.towerSlicesCocone`: the slices, and their maps.
* `CoherentNerve.rlp_monomorphisms_towerSlices`: the trivial fibration.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory InfinityCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- A colimit of a sequence of left fibrations is a left fibration. -/
theorem leftFibrations_of_isColimit {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    {Y : SSet.{u}} (q : c.pt ⟶ Y) (h : ∀ n, leftFibrations (c.ι.app n ≫ q)) :
    leftFibrations q := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {σ₀ b} sq => ?_⟩
  obtain ⟨m, σ, rfl⟩ := CobordismProgram.SphereGamma.exists_stage hc σ₀
  have sq' : CommSq σ _ (c.ι.app m ≫ q) b := ⟨(Category.assoc _ _ _).symm.trans sq.w⟩
  have := h m _ (SSet.leftHornInclusions.intro i hi)
  exact ⟨⟨{
    l := sq'.lift ≫ c.ι.app m
    fac_left := by rw [reassoc_of% sq'.fac_left]
    fac_right := by rw [Category.assoc, sq'.fac_right] }⟩⟩

end SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Restriction along an identity is the identity. -/
theorem restrictSlice_id (s : C) :
    restrictSlice (𝟙 s) = 𝟙 (underSlice s) := by
  have h : CoherentNerve.AdjoinBottom.restrict (𝟙 s) =
      EnrichedFunctor.id SSet.{v} (CoherentNerve.AdjoinBottom.Obj s) := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun x y => (Category.comp_id _).trans ?_
    ext d z
    refine Subtype.ext ?_
    match x, y with
    | some _, some _ => rfl
    | none, some _ => exact (congrArg (sComp · z.1) (constSimplex_id s d)).trans (sId_comp z.1)
    | none, none => exact (z.2 : _).symm
    | some _, none => exact z.2.elim
  ext n x
  refine altSlice.obj_ext ?_ rfl
  change markedLift x.1.1 _ ≫ mapOfEnriched (CoherentNerve.AdjoinBottom.restrict (𝟙 s)) ≫ _ = x.1.1
  rw [h, CoherentNerve.mapOfEnriched_id, Category.id_comp, markedLift_incl]

/-- The slices under the stages of a tower. -/
def towerSlices (E : ℕᵒᵖ ⥤ C) : ℕ ⥤ SSet.{max u v} where
  obj n := underSlice (E.obj (op n))
  map g := restrictSlice (E.map g.op)
  map_id n := (congrArg (fun t : E.obj (op n) ⟶ E.obj (op n) => restrictSlice t)
    (E.map_id (op n))).trans (restrictSlice_id _)
  map_comp g h := (congrArg (fun t => restrictSlice t)
    (E.map_comp h.op g.op)).trans (restrictSlice_comp _ _).symm

variable {r : C} {E : ℕᵒᵖ ⥤ C} (b : (Functor.const ℕᵒᵖ).obj r ⟶ E)
  {P : Set ((underSlice.{v, u} r) _⦋0⦌)}
  (hP : ∀ (n : ℕ) {y : C} (g : E.obj (op n) ⟶ y), sliceVertex (b.app (op n) ≫ g) ∈ P)

include hP in
/-- Restriction from a stage lands in `P`. -/
theorem range_restrictSlice_le (n : ℕ) :
    SSet.Subcomplex.range (restrictSlice (b.app (op n))) ≤ fullSubcomplex (underSlice r) P := by
  rintro d _ ⟨σ, rfl⟩ w
  rw [← NatTrans.naturality_apply]
  obtain ⟨y, g, hg⟩ := exists_sliceVertex_eq ((underSlice (E.obj (op n))).map w.op σ)
  rw [hg]
  exact (restrictSlice_sliceVertex (b.app (op n)) g).symm ▸ hP n g

/-- The slices under the stages map to the part `P` of the slice under `r`. -/
def towerSlicesCocone : Cocone (towerSlices.{v, u} E) where
  pt := (fullSubcomplex (underSlice r) P : SSet.{max u v})
  ι :=
    { app := fun n => SSet.Subcomplex.lift (restrictSlice (b.app (op n)))
        (range_restrictSlice_le b hP n)
      naturality := fun n m g => by
        have : Mono (fullSubcomplex (underSlice r) P).ι := inferInstanceAs (Mono (Subfunctor.ι _))
        rw [← cancel_mono (fullSubcomplex (underSlice r) P).ι]
        refine (restrictSlice_comp (b.app (op m)) (E.map g.op)).trans
          (congrArg (fun t => restrictSlice t) ?_)
        exact (b.naturality g.op).symm.trans (Category.id_comp _) }

variable (hfill : ∀ {y : C} (g : r ⟶ y), sliceVertex g ∈ P → ∀ (n d : ℕ)
    (a : (∂Δ[d] : SSet.{v}) ⟶ sHom (E.obj (op n)) y),
    a ≫ sPrecomp (b.app (op n)) y = SSet.const (homEquiv' r y g) →
      ∃ (m : ℕ) (h : n ≤ m) (w : Δ[d] ⟶ sHom (E.obj (op m)) y),
        ∂Δ[d].ι ≫ w = a ≫ sPrecomp (E.map (homOfLE h).op) y ∧
          w ≫ sPrecomp (b.app (op m)) y = SSet.const (homEquiv' r y g))

include hfill in
/-- Spheres over a vertex of `P` fill at a later stage, in the universe of slices. -/
theorem exists_fill_lifted {y : C} (g : r ⟶ y) (hg : sliceVertex g ∈ P) (n d : ℕ)
    (a : (∂Δ[d] : SSet.{max u v}) ⟶ liftedHom (E.obj (op n)) y)
    (ha : a ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp (b.app (op n)) y) =
      SSet.const (homPoint g)) :
    ∃ (m : ℕ) (h : n ≤ m) (w : Δ[d] ⟶ liftedHom (E.obj (op m)) y),
      ∂Δ[d].ι ≫ w = a ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp (E.map (homOfLE h).op) y) ∧
        w ≫ SSet.uliftFunctor.{u, v}.map (sPrecomp (b.app (op m)) y) = SSet.const (homPoint g) := by
  let e := SSet.Ulift.boundaryArrowIso.{u, v} d
  have hconst : ∀ Z : SSet.{v}, SSet.uliftFunctor.{u, v}.map
      (SSet.const (X := Z) (homEquiv' r y g)) = SSet.const (homPoint g) := fun Z => rfl
  obtain ⟨m, h, w, hw, hwg⟩ := hfill g hg n d (SSet.Ulift.fullyFaithful.preimage (e.hom.left ≫ a))
    (SSet.Ulift.fullyFaithful.map_injective (by
      rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc, ha, hconst]
      exact SSet.comp_const _ _))
  refine ⟨m, h, e.inv.right ≫ SSet.uliftFunctor.{u, v}.map w, ?_, ?_⟩
  · have w' : e.inv.left ≫ SSet.uliftFunctor.{u, v}.map ∂Δ[d].ι = ∂Δ[d].ι ≫ e.inv.right :=
      Arrow.w e.inv
    rw [← reassoc_of% w', ← Functor.map_comp, hw, Functor.map_comp,
      Functor.FullyFaithful.map_preimage]
    simp
  · rw [Category.assoc, ← Functor.map_comp, hwg, hconst]
    exact SSet.comp_const _ _

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)] [SSet.Quasicategory (SimplicialNerve C)]
  [∀ (n : ℕ) (y : C), Fibration (sPrecomp (b.app (op n)) y)]

include hfill in
/-- **The colimit of the slices under the stages is the part `P`**, up to a trivial fibration. -/
theorem rlp_monomorphisms_towerSlices {c : Cocone (towerSlices.{v, u} E)} (hc : IsColimit c) :
    (MorphismProperty.monomorphisms SSet.{max u v}).rlp (hc.desc (towerSlicesCocone b hP)) := by
  let D := fullSubcomplex (underSlice r) P
  let π : c.pt ⟶ (D : SSet.{max u v}) := hc.desc (towerSlicesCocone b hP)
  have hι : ∀ n, c.ι.app n ≫ π ≫ D.ι = restrictSlice (b.app (op n)) := fun n =>
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun t : (towerSlices E).obj n ⟶ (D : SSet.{max u v}) => t ≫ D.ι)
        (hc.fac (towerSlicesCocone b hP) n))
  have : Mono D.ι := inferInstanceAs (Mono (Subfunctor.ι _))
  have hπ : SSet.leftFibrations π := by
    have hK : SSet.leftFibrations (π ≫ D.ι) := SSet.leftFibrations_of_isColimit hc _ fun n =>
      (hι n).symm ▸ leftFibrations_restrictSlice _
    intro A B i hi
    refine ⟨fun {a b} sq => ?_⟩
    have : HasLiftingProperty i (π ≫ D.ι) := hK i hi
    have sq' : CommSq a i (π ≫ D.ι) (b ≫ D.ι) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨{ l := sq'.lift
              fac_left := sq'.fac_left
              fac_right := (cancel_mono D.ι).1 (by rw [Category.assoc, sq'.fac_right]) }⟩⟩
  refine hπ.rlp_monomorphisms_of_fibres fun t d u hu => ?_
  obtain ⟨y, g, hg⟩ := exists_sliceVertex_eq t.1
  have hgP : sliceVertex g ∈ P := by
    have h := t.2 (𝟙 _)
    rwa [op_id, (underSlice r).map_id_apply, hg] at h
  obtain ⟨n, a, rfl⟩ := CobordismProgram.SphereGamma.exists_stage hc u
  have ha : a ≫ restrictSlice (b.app (op n)) = SSet.const (sliceVertex g) := by
    have h := congrArg (· ≫ D.ι) hu
    simp only [Category.assoc, SSet.const_comp] at h
    rw [← hι, ← hg]
    exact h
  obtain ⟨a', ha', H⟩ := exists_extension_restrictSlice (b.app (op n)) g a ha
  obtain ⟨m, h, w, hw, hwg⟩ := exists_fill_lifted b hfill g hgP n d a' ha'
  obtain ⟨σ, hσ, hσg⟩ := H (E.map (homOfLE h).op) (b.app (op m))
    ((b.naturality (homOfLE h).op).symm.trans (Category.id_comp _)) ∂Δ[d].ι w hw hwg
  refine ⟨σ ≫ c.ι.app m, ?_, (cancel_mono D.ι).1 ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.ι.app m) hσ)).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (c.w (homOfLE h))))
  · refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg (σ ≫ ·) (hι m)).trans (hσg.trans ?_))
    exact (congrArg SSet.const hg.symm).trans (SSet.const_comp t D.ι).symm

end CoherentNerve

end
