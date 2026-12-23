import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Stable.ConeConverse
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Full subcategories closed under fibres and cofibres are stable

Let `X` be a stable ∞-category and `i : S ⟶ X` a full inclusion whose image contains every zero
object, the cofibre of every edge of the image and the fibre of every edge of the image.  Null
squares of `S` are pushout squares, or pullback squares, exactly when they are so in `X`, and `S`
is stable (Lurie, *Higher algebra*, Lemma 1.1.3.3).

## Main results

* `SSet.IsFullInclusion.isPushoutSquare_comp_iff`: null pushout squares are detected in `X`.
* `SSet.IsFullInclusion.isStableCategory`: the full subcategory is stable.
* `InfinityCat.isStableCategory_fullSubcomplex`: the case of the full subcategory spanned by a
  set of objects closed under isomorphisms, fibres and cofibres that contains a zero object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet InfinityCat

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- Zero objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isZeroVertex {v w : C _⦋0⦌} (hv : IsZeroVertex C v)
    (hw : IsZeroVertex C w) : Nonempty (hoObj v ≅ hoObj w) := by
  have hv' := isStronglyInitial_of_isHomInitial hv.1
  obtain ⟨e⟩ := hv'.nonempty_edge w
  obtain ⟨I⟩ := (hv'.isInvertibleEdge (isStronglyInitial_of_isHomInitial hw.1) e).nonempty_invStruct
  have : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := isIso_homMk_of_invStruct I
  exact ⟨@asIso _ _ _ _ _ this⟩

end InfinityCat

namespace SSet.IsFullInclusion

attribute [local instance] SSet.opFunctor_isEquivalence

variable {S X : SSet.{u}} {i : S ⟶ X}

/-- The opposite of a full inclusion is a full inclusion. -/
theorem op (hi : IsFullInclusion i) : IsFullInclusion (opFunctor.map i) where
  mono := by
    have := hi.mono
    infer_instance
  exists_lift {T} f hf := by
    let φ := opFunctorCompOpFunctorIso.{u}
    obtain ⟨g, hg⟩ := hi.exists_lift (opFunctor.map f ≫ φ.hom.app X) fun t => by
      obtain ⟨s, hs⟩ := hf (opObjEquiv t)
      exact ⟨opObjEquiv s, congrArg opObjEquiv hs⟩
    refine ⟨φ.inv.app T ≫ opFunctor.map g, ?_⟩
    rw [Category.assoc, ← Functor.map_comp, hg]
    ext d t
    rfl

/-- A square with all corners in the image of a full inclusion comes from the source. -/
theorem exists_square_lift (hi : IsFullInclusion i) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h : ∀ a b : Fin 2, z.app _ (unitSquareVertex a b) ∈ Set.range (i.app (Opposite.op ⦋0⦌))) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S, w ≫ i = z := by
  refine hi.exists_lift z fun t => ?_
  obtain ⟨s, t⟩ := t
  obtain ⟨a, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
  obtain ⟨b, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
  exact h a b

/-- A full inclusion reflects initial extensions. -/
theorem isInitialExtension_of_comp (hi : IsFullInclusion i) {B : SSet.{u}} {T : B.Subcomplex}
    {z : B ⟶ S} (h : IsInitialExtension T.ι (z ≫ i)) : IsInitialExtension T.ι z := by
  have := hi.mono
  refine isInitialExtension_iff_unionProd.2 fun n f hf => ?_
  obtain ⟨F, hF⟩ := isInitialExtension_iff_unionProd.1 h n (f ≫ i) (by rw [← hf]; rfl)
  have hU : ∀ b : (B ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (T.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).obj _ := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨G, hG⟩ := hi.exists_lift F fun b => ⟨f.app _ ⟨b, hU b⟩,
    (congrArg (fun φ => φ.app _ ⟨b, hU b⟩) hF).symm⟩
  exact ⟨G, by rw [← cancel_mono i, Category.assoc, hG, hF]⟩

variable [Quasicategory X] [Quasicategory S]

/-- A full inclusion reflects pushout squares. -/
theorem isPushoutSquare_of_comp (hi : IsFullInclusion i) {w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ i))
      ((unitSquareTriangle 1 0).map (w ≫ i))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  rw [isPushoutSquare_iff_isInitialExtension] at h ⊢
  exact hi.isInitialExtension_of_comp h

/-- When every zero object of `X` lies in the image, a vertex of the source is a zero object
exactly when its image is one. -/
theorem isZeroVertex_app_iff (hi : IsFullInclusion i) (h₀ : ∃ v, IsZeroVertex X v)
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌))) {s : S _⦋0⦌} :
    IsZeroVertex X (i.app _ s) ↔ IsZeroVertex S s := by
  refine ⟨hi.isZeroVertex_of_app, fun hs => ?_⟩
  obtain ⟨v, hv⟩ := h₀
  obtain ⟨t, rfl⟩ := hzero v hv
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex (hi.isZeroVertex_of_app hv) hs
  exact isZeroVertex_of_iso ((hoFunctor.map i).toFunctor.mapIso e) hv

/-- **Null pushout squares of a full subcategory closed under cofibres are the pushout squares of
the whole category.** -/
theorem isPushoutSquare_comp_iff (hi : IsFullInclusion i) (hX : IsStableCategory X)
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S)
    (hw : IsZeroVertex S (w.app _ (unitSquareVertex 0 1))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ i))
        ((unitSquareTriangle 1 0).map (w ≫ i)) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  refine ⟨hi.isPushoutSquare_of_comp, fun h => ?_⟩
  obtain ⟨z, htop, hz, hpo⟩ := exists_nullPushout hX ((unitSquareEdge 0 0 1 0).map (w ≫ i))
  have h00 : z.app _ (unitSquareVertex 0 0) = (w ≫ i).app _ (unitSquareVertex 0 0) :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (X.δ 1) htop).trans
      ((unitSquareEdge 0 0 1 0).map (w ≫ i)).src_eq)
  have h10 : z.app _ (unitSquareVertex 1 0) = (w ≫ i).app _ (unitSquareVertex 1 0) :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (X.δ 0) htop).trans
      ((unitSquareEdge 0 0 1 0).map (w ≫ i)).tgt_eq)
  have m00 : z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
    ⟨_, h00.symm⟩
  have m10 : z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
    ⟨_, h10.symm⟩
  obtain ⟨w₀, rfl⟩ := hi.exists_square_lift z fun a b => by
    fin_cases a <;> fin_cases b
    exacts [m00, hzero _ hz, m10, hcof z hz hpo m00 m10]
  have htop' : w₀.app _ (unitSquareEdge 0 0 1 0).edge = w.app _ (unitSquareEdge 0 0 1 0).edge :=
    hi.app_injective htop
  obtain ⟨b, ⟨I⟩⟩ := exists_invertible_span hw (hi.isZeroVertex_of_app hz) htop'
  obtain ⟨E, -, ⟨J⟩⟩ := IsInitialOver.exists_invertible_lift
    (isInitialExtension_squareSpan_of_isPushoutSquare w h)
    (isInitialExtension_squareSpan_of_isPushoutSquare w₀ (hi.isPushoutSquare_of_comp hpo))
    (b.ofEq (pre_app_homVertexEquiv _ _).symm (pre_app_homVertexEquiv _ _).symm) (I.ofEq rfl)
  have hv : ∀ u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S,
      ((CategoryTheory.ihom _).map i).app _ (homVertexEquiv _ S u) = homVertexEquiv _ X (u ≫ i) := fun u => by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  exact isPushoutSquare_of_invertible ((E.map ((CategoryTheory.ihom _).map i)).ofEq (hv w) (hv w₀))
    ⟨(J.map ((CategoryTheory.ihom _).map i)).ofEq rfl⟩ hpo

omit [Quasicategory X] [Quasicategory S] in
/-- If the image of a full inclusion contains the zero objects, so does that of its opposite. -/
theorem mem_range_op_of_isZeroVertex
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌))) {v : X.op _⦋0⦌}
    (hv : IsZeroVertex X.op v) : v ∈ Set.range ((opFunctor.map i).app (Opposite.op ⦋0⦌)) := by
  obtain ⟨v, rfl⟩ := opObjEquiv.symm.surjective v
  obtain ⟨s, hs⟩ := hzero v ((isZeroVertex_op_iff v).1 hv)
  exact ⟨opObjEquiv.symm s, congrArg opObjEquiv.symm hs⟩

omit [Quasicategory S] in
/-- If the image of a full inclusion is closed under fibres, that of its opposite is closed under
cofibres. -/
theorem mem_range_op_of_isPushoutSquare
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.op) (hz : IsZeroVertex X.op (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (m00 : z.app _ (unitSquareVertex 0 0) ∈ Set.range ((opFunctor.map i).app (Opposite.op ⦋0⦌)))
    (m10 : z.app _ (unitSquareVertex 1 0) ∈ Set.range ((opFunctor.map i).app (Opposite.op ⦋0⦌))) :
    z.app _ (unitSquareVertex 1 1) ∈ Set.range ((opFunctor.map i).app (Opposite.op ⦋0⦌)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨u, rfl⟩ : ∃ u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, opSquare u = z :=
    ⟨opSquare z ≫ opFunctorCompOpFunctorIso.hom.app X, by
      ext d ⟨s, t⟩
      refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
  rw [opSquare_app_vertex] at m00 m10 ⊢
  obtain ⟨s00, e00⟩ := m00
  obtain ⟨s10, e10⟩ := m10
  obtain ⟨s, hs⟩ := hfib u (isZeroVertex_opSquare.1 hz)
    ((isPullbackSquare_iff_opSquare u).2 hpo) ⟨opObjEquiv s10, congrArg opObjEquiv e10⟩
    ⟨opObjEquiv s00, congrArg opObjEquiv e00⟩
  exact ⟨opObjEquiv.symm s, congrArg opObjEquiv.symm hs⟩

/-- **A full subcategory of a stable ∞-category that contains the zero objects and is closed
under cofibres and fibres is stable.** -/
theorem isStableCategory (hi : IsFullInclusion i) (hX : IsStableCategory X)
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌))) :
    IsStableCategory S := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have h₀ := hX.exists_zero
  have hzero' := fun v => mem_range_op_of_isZeroVertex (i := i) hzero (v := v)
  have hcof' := mem_range_op_of_isPushoutSquare (i := i) hfib
  refine isStableCategory_of_squares ?_ (fun {x y} f => ?_) (fun {x'' x} g => ?_) fun w hw => ?_
  · obtain ⟨v, hv⟩ := h₀
    obtain ⟨s, rfl⟩ := hzero v hv
    exact ⟨s, hi.isZeroVertex_of_app hv⟩
  · obtain ⟨x'', y'', f'', g, g'', h, τ₁, τ₂, hy, hpb⟩ := hX.exists_fiber (f.map i)
    obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hv, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
    have hpb' : IsPullbackSquare ((unitSquareTriangle 0 1).map z)
        ((unitSquareTriangle 1 0).map z) :=
      (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
        (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2 hpb
    have hf : z.app _ (unitSquareEdge 1 0 1 1).edge = i.app _ f.edge := by
      change _ = (f.map i).edge
      rw [← τ₂.d₀, ← h₂]
      exact ((unitSquareTriangle 1 0).map z).d₀.symm
    have m10 : z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
      ⟨x, (((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg (X.δ 1) hf).trans
        (f.map i).src_eq)).symm⟩
    have m11 : z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
      ⟨y, (((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg (X.δ 0) hf).trans
        (f.map i).tgt_eq)).symm⟩
    obtain ⟨w, rfl⟩ := hi.exists_square_lift z fun a b => by
      fin_cases a <;> fin_cases b
      exacts [hfib z (hv.symm ▸ hy) hpb' m10 m11, hzero _ (hv.symm ▸ hy), m10, m11]
    refine ⟨w, hi.app_injective hf, hi.isZeroVertex_of_app (hv.symm ▸ hy), ?_⟩
    rw [isPullbackSquare_iff_opSquare] at hpb' ⊢
    refine hi.op.isPushoutSquare_of_comp ?_
    rwa [opSquare_comp]
  · obtain ⟨z, hg, hz, hpo⟩ := exists_nullPushout hX (g.map i)
    have m00 : z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
      ⟨x'', (((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (X.δ 1) hg).trans
        (g.map i).src_eq)).symm⟩
    have m10 : z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) :=
      ⟨x, (((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (X.δ 0) hg).trans
        (g.map i).tgt_eq)).symm⟩
    obtain ⟨w, rfl⟩ := hi.exists_square_lift z fun a b => by
      fin_cases a <;> fin_cases b
      exacts [m00, hzero _ hz, m10, hcof z hz hpo m00 m10]
    exact ⟨w, hi.app_injective hg, hi.isZeroVertex_of_app hz, hi.isPushoutSquare_of_comp hpo⟩
  · rw [← hi.isPushoutSquare_comp_iff hX hzero hcof w hw, isPullbackSquare_iff_opSquare,
      ← hi.op.isPushoutSquare_comp_iff (isStableCategory_op hX) hzero' hcof' (opSquare w)
        (isZeroVertex_opSquare.2 hw),
      opSquare_comp, ← isPullbackSquare_iff_opSquare]
    exact isPullbackSquare_iff_isPushoutSquare hX (w ≫ i)
      ((hi.isZeroVertex_app_iff h₀ hzero).2 hw)

end SSet.IsFullInclusion

namespace InfinityCat

variable {X : SSet.{u}}

/-- **A set of objects of a stable ∞-category that contains a zero object and is closed under
isomorphisms, cofibres and fibres spans a stable full subcategory.** -/
theorem isStableCategory_fullSubcomplex (hX : IsStableCategory X) {P : Set (X _⦋0⦌)}
    (h₀ : ∃ v ∈ P, IsZeroVertex X v)
    (hiso : ∀ {x y : X _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ P → y ∈ P)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P) :
    IsStableCategory (fullSubcomplex X P : SSet.{u}) := by
  have := hX.quasicategory
  have hmem : ∀ {v}, v ∈ Set.range ((fullSubcomplex X P).ι.app (Opposite.op ⦋0⦌)) ↔ v ∈ P := by
    refine fun {v} => ⟨?_, fun hv => ⟨⟨v, fun f => ?_⟩, rfl⟩⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have h := hx (𝟙 _)
      rwa [op_id, Functor.map_id_apply] at h
    · rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
  obtain ⟨v, hvP, hv⟩ := h₀
  exact (isFullInclusion_infinityCat_fullSubcomplex P).isStableCategory hX
    (fun w hw => hmem.2 (hiso (nonempty_iso_of_isZeroVertex hv hw).some hvP))
    (fun z hz h h0 h1 => hmem.2 (hcof z hz h (hmem.1 h0) (hmem.1 h1)))
    fun z hz h h0 h1 => hmem.2 (hfib z hz h (hmem.1 h0) (hmem.1 h1))

end InfinityCat

end
