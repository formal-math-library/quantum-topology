import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing

/-!
# Base changes to a chart of the covered part

The affine of a point of the covered part of `W` is its affine in `W`, and a path from it ends over
the covered part.  So the base change to it of the restriction of `f : V ⟶ W` over the covered part
is the base change of `f`, and a chart of one is a chart of the other.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `LanglandsSpectral.isIso_mapTerms_fullPartι`: fibre products by paths over a forward
  closed part.
* `LanglandsSpectral.exists_isStronglyInitial_chartBaseChange_coveredPart`: the chart.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

open InfinityCat

open LanglandsSpectral (fullPart fullPartι fullPartMap fullPartMap_ι fullPartLift fullPartLift_ι
  fullPartLift_ι_assoc)

/-- The affine of a point of a forward closed part is that of the point of the whole. -/
theorem isIso_postcomp_vertex {A C : SSet.{u}} (i : A ⟶ C) [Mono i] (hi : leftFibrations i)
    (x : A _⦋0⦌) {x' : (Δ[0] : SSet.{u}) ⟶ C} (hx : SSet.const x ≫ i = x') :
    IsIso (altSlice.postcomp i hx : altSlice (SSet.const x) ⟶ altSlice x') := by
  have : Mono (altSlice.postcomp i hx : altSlice (SSet.const x) ⟶ altSlice x') := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro s t h
    exact altSlice.obj_ext ((cancel_mono i).1 (congrArg (fun z => z.1.1) h))
      ((cancel_mono i).1 (congrArg (fun z => z.1.2) h))
  obtain ⟨s, hs⟩ :=
    SSet.exists_section_of_trivialFibrations (altSlice.trivialFibrations_postcomp_vertex hi x hx)
  exact ⟨s, (cancel_mono (altSlice.postcomp i hx)).1
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]), hs⟩

section PathFibreProduct

open InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {S S₀ U V : Over B} {R : Set (V.left _⦋0⦌)} {Q : Set (U.left _⦋0⦌)}
  (e : S ⟶ S₀) [IsIso e] (f : S ⟶ fullPart V R) (f₀ : S₀ ⟶ V) (g : U ⟶ V)
  (w : f ≫ fullPartι V R = e ≫ f₀) (hg : ∀ x ∈ Q, g.left.app _ x ∈ R)

/-- **Fibre products by paths over a forward closed part.**  A path that starts in the part ends
in it, so the fibre product by paths of the parts is that of the wholes. -/
theorem isIso_mapTerms_fullPartι (hR : ∀ x y, SSet.Edge x y → x ∈ R → y ∈ R)
    (hQ : ∀ x, g.left.app _ x ∈ R → x ∈ Q) :
    IsIso (mapTerms (f := f) (g := fullPartMap g hg) e (fullPartι U Q) (fullPartι V R) w
      (fullPartMap_ι g hg)) := by
  have hH : ∀ y, (homotopy f₀ g).app _ y ∈ R := fun ⟨z, v⟩ => by
    have h₀ : (homotopy f₀ g).app _ (z, SSet.stdSimplex.obj₀Equiv.symm 0) ∈ R := by
      have h : SSet.ι₀ ≫ homotopy f₀ g =
          (fst f₀ g ≫ inv e ≫ f ≫ fullPartι V R).left := by
        rw [ι₀_homotopy, w, IsIso.inv_hom_id_assoc]
        rfl
      have hz := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z
      refine (congrArg (· ∈ R) hz).mpr ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 ((fst f₀ g ≫ inv e ≫ f).left.app _ z).2
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact h₀
    · let ω : SSet.Edge (X := (pathFibreProduct f₀ g).left ⊗ (Δ[1] : SSet.{u}))
          (z, SSet.stdSimplex.obj₀Equiv.symm 0) (z, SSet.stdSimplex.obj₀Equiv.symm 1) :=
        .mk (((pathFibreProduct f₀ g).left.σ 0 z, SSet.stdSimplex.edge 1 0 1 (by simp)) :
            ((pathFibreProduct f₀ g).left ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋1⦌)
          (Prod.ext (SSet.Edge.id z).src_eq (SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl))
          (Prod.ext (SSet.Edge.id z).tgt_eq (SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl))
      exact hR _ _ (ω.map (homotopy f₀ g)) h₀
  have hsnd : ∀ z, (snd f₀ g).left.app _ z ∈ Q := fun z => hQ _ <| by
    have hz := ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_homotopy f₀ g) (op ⦋0⦌)) z
    exact (congrArg (· ∈ R) hz).mp (hH _)
  let G := SSet.Subcomplex.lift (homotopy f₀ g) (range_le_fullSubcomplex _ hH)
  have hG : G ≫ (fullPartι V R).left = homotopy f₀ g := SSet.Subcomplex.lift_ι _ _
  let j : pathFibreProduct f₀ g ⟶ pathFibreProduct f (fullPartMap g hg) :=
    pathFibreProduct.ofPath (fst f₀ g ≫ inv e) (fullPartLift (snd f₀ g) hsnd) G
      (by
        rw [← Over.w (fullPartι V R), reassoc_of% hG]
        exact homotopy_hom f₀ g)
      ((cancel_mono (fullPartι V R).left).1 (by
        rw [Category.assoc, hG, ι₀_homotopy]
        exact congrArg CommaMorphism.left
          (show fst f₀ g ≫ f₀ = ((fst f₀ g ≫ inv e) ≫ f) ≫ fullPartι V R by
            rw [Category.assoc, w, Category.assoc, IsIso.inv_hom_id_assoc])))
      ((cancel_mono (fullPartι V R).left).1 (by
        rw [Category.assoc, hG, ι₁_homotopy]
        exact congrArg CommaMorphism.left
          (((congrArg (fullPartLift (snd f₀ g) hsnd ≫ ·) (fullPartMap_ι g hg))).trans
            (fullPartLift_ι_assoc _ _ _)).symm))
  refine ⟨j, ?_, ?_⟩
  · refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
    · simp only [← Over.comp_left, Category.assoc, Category.id_comp, j]
      rw [pathFibreProduct.ofPath_fst, mapTerms_fst_assoc, IsIso.hom_inv_id, Category.comp_id]
    · refine (cancel_mono (fullPartι U Q).left).1 ?_
      simp only [← Over.comp_left, Category.assoc, Category.id_comp, j]
      rw [← Category.assoc (pathFibreProduct.ofPath ..), pathFibreProduct.ofPath_snd,
        fullPartLift_ι,
        mapTerms_snd]
    · refine (cancel_mono (fullPartι V R).left).1 ?_
      rw [Over.comp_left, comp_whiskerRight]
      simp only [Category.assoc, j]
      rw [reassoc_of% (pathFibreProduct.ofPath_homotopy ..), hG]
      exact (mapTerms_homotopy ..).trans (by simp)
  · refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
    · simp only [← Over.comp_left, Category.assoc, Category.id_comp, j]
      rw [mapTerms_fst, ← Category.assoc, pathFibreProduct.ofPath_fst, Category.assoc,
        IsIso.inv_hom_id,
        Category.comp_id]
    · simp only [← Over.comp_left, Category.assoc, Category.id_comp, j]
      rw [mapTerms_snd, ← Category.assoc, pathFibreProduct.ofPath_snd, fullPartLift_ι]
    · rw [Over.comp_left, comp_whiskerRight, Category.assoc, mapTerms_homotopy, ← Category.assoc,
        pathFibreProduct.ofPath_homotopy]
      exact hG.trans (by simp)

end PathFibreProduct

end LanglandsSpectral

namespace LanglandsSpectral

open InfinityCat DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] {V W : DerivedGeometry.Prestack k} (f : V ⟶ W)
  {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌)

/-- **The chart over the covered part.**  A chart of the base change of a map to the affine of a
covered point is one of the base change of its restriction over the covered part. -/
theorem exists_isStronglyInitial_chartBaseChange_coveredPart
    (x : DiscretePoint (coveredPart (D := W) (W := W) (𝟙 W.obj) u).proj)
    (q : DiscretePoint (chartBaseChange
      (x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left rfl) f).hom)
    (hq : IsStronglyInitial q.pt)
    (e : SSet.Edge
      (DiscretePoint.identity
        (x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left rfl)).pt
      ((pullback.fst
        (chartMap W (x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left rfl).pt)
        (Hom.points (pathReplacement.proj f))).app _ q.pt))
    (he : (DiscretePoint.hom
      (x := DiscretePoint.identity
        (x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left rfl))
      (y := q.map (pullback.fst
        (chartMap W (x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left rfl).pt)
        (Hom.points (pathReplacement.proj f))) rfl) e).hom.toRingHom.Smooth) :
    let fo : coveredPart f.hom u ⟶ coveredPart (D := W) (W := W) (𝟙 W.obj) u :=
      ObjectProperty.homMk (coveredPartMap f.hom (Category.comp_id _))
    ∃ q' : DiscretePoint (chartBaseChange x fo).hom, IsStronglyInitial q'.pt ∧
      ∃ e' : SSet.Edge (DiscretePoint.identity x).pt
          ((pullback.fst (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)
            (Hom.points (pathReplacement.proj fo))).app _ q'.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity x)
          (y := q'.map (pullback.fst (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)
            (Hom.points (pathReplacement.proj fo))) rfl) e').hom.toRingHom.Smooth := by
  intro fo
  let W' := coveredPart (D := W) (W := W) (𝟙 W.obj) u
  let ιW := coveredPartι (D := W) (W := W) (𝟙 W.obj) u
  let x₀ := x.map (p' := W.proj) ιW.left rfl
  have hι : leftFibrations ιW.left :=
    leftFibrations_fullSubcomplex_ι _ (coveredPoints_forward (D := W) (W := W) (𝟙 W.obj) u)
  have hx : (SSet.const x.pt : Δ[0] ⟶ W'.points) ≫ ιW.left = SSet.const x₀.pt := SSet.const_comp _ _
  let s : pointSlice x ⟶ pointSlice x₀ := Over.homMk (altSlice.postcomp ιW.left hx)
    ((reassoc_of% (altSlice.postcomp_forget ιW.left hx)) W.proj)
  have : IsIso ((Over.forget _).map s) := isIso_postcomp_vertex ιW.left hι x.pt hx
  have : IsIso s := isIso_of_reflects_iso s (Over.forget _)
  have : IsIso s.left := (Over.forget _).map_isIso s
  have w : pointSliceMap x ≫ ιW = s ≫ pointSliceMap x₀ :=
    Over.OverMorphism.ext (altSlice.postcomp_forget ιW.left hx).symm
  let m := InfinityCat.pathFibreProduct.mapTerms (f := pointSliceMap x) (g := fo.hom) s
    (coveredPartι f.hom u) ιW w (coveredPartMap_ι f.hom (Category.comp_id _))
  have hm : IsIso m :=
    isIso_mapTerms_fullPartι s (pointSliceMap x) (pointSliceMap x₀) f.hom w
      (fun _ hz => hz) (coveredPoints_forward (D := W) (W := W) (𝟙 W.obj) u) fun _ hz => hz
  have : IsIso m.left := (Over.forget _).map_isIso m
  let sq := (pathFibreProduct.isPullback_mapFirst (pointSliceMap x) fo.hom).flip
  let sq₀ := (pathFibreProduct.isPullback_mapFirst (pointSliceMap x₀) f.hom).flip
  let i := sq₀.isoPullback.symm ≪≫ (asIso m.left).symm ≪≫ sq.isoPullback
  let φ : (chartBaseChange x₀ f).left ⟶ (chartBaseChange x fo).left := i.hom
  have hm' : m.left ≫ (pathFibreProduct.fst (pointSliceMap x₀) f.hom).left =
      (pathFibreProduct.fst (pointSliceMap x) fo.hom).left ≫ s.left :=
    congrArg CommaMorphism.left (pathFibreProduct.mapTerms_fst _ _ _ _ _)
  have hφ : φ ≫ pullback.fst (chartMap W' x.pt) (Hom.points (pathReplacement.proj fo)) ≫ s.left =
      pullback.fst (chartMap W x₀.pt) (Hom.points (pathReplacement.proj f)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (sq₀.isoPullback.inv ≫ ·) ?_).trans
      sq₀.isoPullback_inv_fst)
    refine (Category.assoc _ _ _).trans ((congrArg (inv m.left ≫ ·)
      ((reassoc_of% sq.isoPullback_hom_fst) s.left)).trans ?_)
    exact (congrArg (inv m.left ≫ ·) hm'.symm).trans (IsIso.inv_hom_id_assoc m.left _)
  refine ⟨q.map φ ?_, ?_, ?_⟩
  · exact (congrArg (fun t => φ ≫ pullback.fst _ _ ≫ t) (Over.w s).symm).trans
      ((reassoc_of% hφ) (pointSlice x₀).hom)
  · have : IsIso φ := inferInstanceAs (IsIso i.hom)
    exact (isStronglyInitial_app_iff_of_isIso φ q.pt).2 hq
  have hid : s.left.app _ (DiscretePoint.identity x).pt = (DiscretePoint.identity x₀).pt := by
    refine altSlice.obj_ext (SSet.const_comp _ _) (SSet.const_comp _ _)
  have h₁ : (inv s.left).app _ (DiscretePoint.identity x₀).pt = (DiscretePoint.identity x).pt := by
    rw [← hid]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id s.left) (op ⦋0⦌)) _
  have h₂ : (inv s.left).app _ ((pullback.fst (chartMap W x₀.pt)
      (Hom.points (pathReplacement.proj f))).app _ q.pt) =
      (pullback.fst (chartMap W' x.pt) (Hom.points (pathReplacement.proj fo))).app _
        (φ.app _ q.pt) := by
    rw [← hφ]
    simp
  refine ⟨(e.map (inv s.left)).ofEq h₁ h₂, ?_⟩
  have key : ∀ {P P' : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} {p' : P' ⟶ animatedAlgebras k}
      (r : P ⟶ P') (hr : r ≫ p' = p) {a b : DiscretePoint p} {a' b' : DiscretePoint p'}
      (_ : a' = a.map r hr) (_ : b' = b.map r hr) (ω : SSet.Edge a.pt b.pt)
      (ω' : SSet.Edge a'.pt b'.pt), ω'.edge = r.app _ ω.edge →
      (DiscretePoint.hom ω).hom.toRingHom.Smooth → (DiscretePoint.hom ω').hom.toRingHom.Smooth := by
    intro P P' p p' r hr a b a' b' ha hb ω ω' hω h
    subst ha hb
    rw [show ω' = ω.map r from SSet.Edge.ext hω, DiscretePoint.hom_map]
    exact h
  have ext_pt : ∀ {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} {a b : DiscretePoint p},
      a.pt = b.pt → a.R = b.R → a = b := by
    rintro P p ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    rfl
  refine key (inv s.left) ((IsIso.inv_comp_eq _).2 (Over.w s).symm)
    (a := DiscretePoint.identity x₀)
    (b := q.map (pullback.fst (chartMap W x₀.pt) (Hom.points (pathReplacement.proj f))) rfl)
    ?_ ?_ e _ rfl he
  · exact ext_pt h₁.symm rfl
  · exact ext_pt h₂.symm rfl

end LanglandsSpectral

end
