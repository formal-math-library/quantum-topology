import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.CoveredChartBaseChange

/-!
# The self-intersection of a chart of the covered part

The affine of a point of the covered part of `W` is its affine in `W`, and the covered part is a
part of `W`, so the self-intersection of the chart in the covered part is that in `W`, and an affine
of one is an affine of the other.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_chartSquare_coveredPart`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k]

/-- An isomorphism over animated algebras keeps smoothness of the maps of edges. -/
private theorem smooth_hom_of_map {P P' : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    {p' : P' ⟶ animatedAlgebras k} (r : P ⟶ P') (hr : r ≫ p' = p) {a b : DiscretePoint p}
    {a' b' : DiscretePoint p'} (ha : a'.pt = r.app _ a.pt) (haR : a'.R = a.R)
    (hb : b'.pt = r.app _ b.pt) (hbR : b'.R = b.R) (ω : Edge a.pt b.pt) (ω' : Edge a'.pt b'.pt)
    (hω : ω'.edge = r.app _ ω.edge) (h : (DiscretePoint.hom ω).hom.toRingHom.Smooth) :
    (DiscretePoint.hom ω').hom.toRingHom.Smooth := by
  obtain ⟨pa, Ra, oa⟩ := a'
  obtain ⟨pb, Rb, ob⟩ := b'
  dsimp only at ha haR hb hbR
  subst ha haR hb hbR
  rw [show ω' = ω.map r from Edge.ext hω]
  exact (DiscretePoint.hom_map (x := a) (y := b) ω r hr).symm ▸ h

variable {W : DerivedGeometry.Prestack k} {ι : Type (u + 1)} {u : ι → W.points _⦋0⦌}

/-- **The chart square over the covered part.**  An affine of the self-intersection in `W` of the
chart of a covered point is one of its self-intersection in the covered part. -/
theorem exists_isStronglyInitial_chartSquare_coveredPart
    (x : DiscretePoint (coveredPart (D := W) (W := W) (𝟙 W.obj) u).proj)
    {x₀ : DiscretePoint W.proj}
    (hx₀ : x₀ = x.map (p' := W.proj) (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left
      (Over.w (coveredPartι (D := W) (W := W) (𝟙 W.obj) u)))
    (q : DiscretePoint
      (pullback.fst (chartMap W x₀.pt) (chartMap W x₀.pt) ≫ chartMap W x₀.pt ≫ W.proj))
    (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity x₀).pt
      ((pullback.fst (chartMap W x₀.pt) (chartMap W x₀.pt)).app _ q.pt))
    (he : (DiscretePoint.hom (x := DiscretePoint.identity x₀)
      (y := q.map (pullback.fst (chartMap W x₀.pt) (chartMap W x₀.pt)) rfl)
      e).hom.toRingHom.Smooth) :
    ∃ q' : DiscretePoint (pullback.fst
        (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)
        (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt) ≫
      chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt ≫
        (coveredPart (D := W) (W := W) (𝟙 W.obj) u).proj),
      IsStronglyInitial q'.pt ∧
      ∃ e' : Edge (DiscretePoint.identity x).pt
          ((pullback.fst (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)
            (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)).app _ q'.pt),
        (DiscretePoint.hom (x := DiscretePoint.identity x)
          (y := q'.map (pullback.fst (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)
            (chartMap (coveredPart (D := W) (W := W) (𝟙 W.obj) u) x.pt)) rfl)
          e').hom.toRingHom.Smooth := by
  subst hx₀
  let W' := coveredPart (D := W) (W := W) (𝟙 W.obj) u
  let ι₀ : W'.points ⟶ W.points := (coveredPartι (D := W) (W := W) (𝟙 W.obj) u).left
  let x₀ : DiscretePoint W.proj :=
    x.map ι₀ (Over.w (coveredPartι (D := W) (W := W) (𝟙 W.obj) u))
  let w : W.points _⦋0⦌ := x₀.pt
  have hι : leftFibrations ι₀ :=
    leftFibrations_fullSubcomplex_ι _ (coveredPoints_forward (D := W) (W := W) (𝟙 W.obj) u)
  have hx : (SSet.const x.pt : Δ[0] ⟶ W'.points) ≫ ι₀ = SSet.const w := SSet.const_comp _ _
  let s := altSlice.postcomp ι₀ hx
  have : IsIso s := isIso_postcomp_vertex ι₀ hι x.pt hx
  have : Mono ι₀ := inferInstanceAs (Mono (InfinityCat.fullSubcomplex W.points _).ι)
  let σ := chartMap W w
  let σ' := chartMap W' x.pt
  have hs : s ≫ σ = σ' ≫ ι₀ := altSlice.postcomp_forget ι₀ hx
  have hs' : inv s ≫ σ' ≫ ι₀ = σ := by rw [← hs, IsIso.inv_hom_id_assoc]
  let φ : pullback σ σ ⟶ pullback σ' σ' :=
    pullback.lift (pullback.fst σ σ ≫ inv s) (pullback.snd σ σ ≫ inv s) (by
      rw [← cancel_mono ι₀, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs']
      exact pullback.condition)
  have hφ : φ ≫ pullback.fst σ' σ' = pullback.fst σ σ ≫ inv s := pullback.lift_fst _ _ _
  have hφ' : φ ≫ pullback.snd σ' σ' = pullback.snd σ σ ≫ inv s := pullback.lift_snd _ _ _
  have : IsIso φ := by
    refine ⟨pullback.lift (pullback.fst σ' σ' ≫ s) (pullback.snd σ' σ' ≫ s) ?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hs]
      exact (reassoc_of% (pullback.condition (f := σ') (g := σ'))) ι₀
    · refine pullback.hom_ext ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((reassoc_of% hφ) s |>.trans ((congrArg (pullback.fst σ σ ≫ ·)
            (IsIso.inv_hom_id s)).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))))
      · exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((reassoc_of% hφ') s |>.trans ((congrArg (pullback.snd σ σ ≫ ·)
            (IsIso.inv_hom_id s)).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))))
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_fst, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hφ', ← Category.assoc, pullback.lift_snd, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hover : φ ≫ pullback.fst σ' σ' ≫ σ' ≫ W'.proj = pullback.fst σ σ ≫ σ ≫ W.proj := by
    rw [reassoc_of% hφ]
    exact congrArg (pullback.fst σ σ ≫ ·) ((congrArg (inv s ≫ σ' ≫ ·)
      (Over.w (coveredPartι (D := W) (W := W) (𝟙 W.obj) u)).symm).trans
        ((reassoc_of% hs') W.proj))
  refine ⟨q.map φ hover, (isStronglyInitial_app_iff_of_isIso φ q.pt).2 hq, ?_⟩
  have hid : s.app _ (DiscretePoint.identity x).pt =
      (DiscretePoint.identity x₀).pt :=
    altSlice.obj_ext (SSet.const_comp _ _) (SSet.const_comp _ _)
  have h₁ : (inv s).app _ (DiscretePoint.identity x₀).pt =
      (DiscretePoint.identity x).pt := by
    rw [← hid]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id s) (op ⦋0⦌)) _
  have h₂ : (inv s).app _ ((pullback.fst σ σ).app _ q.pt) =
      (pullback.fst σ' σ').app _ (φ.app _ q.pt) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) q.pt).symm
  have hr : inv s ≫ σ' ≫ W'.proj = σ ≫ W.proj :=
    (congrArg (inv s ≫ σ' ≫ ·)
      (Over.w (coveredPartι (D := W) (W := W) (𝟙 W.obj) u)).symm).trans ((reassoc_of% hs') W.proj)
  let e' : Edge (DiscretePoint.identity x).pt ((pullback.fst σ' σ').app _ (φ.app _ q.pt)) :=
    (e.map (inv s)).ofEq h₁ h₂
  exact ⟨e', smooth_hom_of_map (inv s) hr (a := DiscretePoint.identity x₀)
    (b := q.map (pullback.fst σ σ) rfl) (a' := DiscretePoint.identity x)
    (b' := (q.map φ hover).map (pullback.fst σ' σ') rfl) h₁.symm rfl h₂.symm rfl e e' rfl he⟩

end LanglandsSpectral

end
