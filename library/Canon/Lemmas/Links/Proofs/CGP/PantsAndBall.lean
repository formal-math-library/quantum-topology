import Canon.Bridge.Proofs.CGP.State.Pants.ImagePants
import Canon.Bridge.Proofs.CGP.State.UnitBallTranslation
import Canon.Lemmas.CGP.Pants.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence

/-!
# The three-dimensional pants and the unit ball: the two definitions agree

`CGP.DecoratedCobordism.IsPants` and `Canon.DecoratedCobordism.IsPants` describe the pants between
the spheres with three marked points, `CGP.DecoratedCobordism.IsUnitBall` and
`Canon.DecoratedCobordism.IsUnitBall` the ball with one arc, in two presentations of decorated
cobordisms. The spheres of the one presentation are the mirror images of those of the other, and
the one-dimensional modules at their third points are isomorphic and not equal. So a cobordism is
first reflected and recoloured, and then compared with the image of a cobordism of the other
presentation.

Reflecting and recolouring loses nothing when every arc of the graph has a free end and the coupons
join lines of one-dimensional modules, as in the pants.

## Main results

* `Published.Links.Pants.isDiffeomorphic_of_reflect_recolour`: such cobordisms are diffeomorphic if
  their recoloured reflections are.
* `Published.Links.Pants.isPants_iff`: the pants agree.
* `Published.Links.Pants.isUnitBall_iff`: the unit balls agree.
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff
open Canon (CouponLabel CouponColour EmbeddedRibbonGraph UnrolledWeightModule turnedLabel
  turnedPlace turnedPlace_spec turnedLabel_lineFusionLabel rectTurn_rectTurn)
open Canon.UnrolledWeightModule

namespace Published.Links.Pants

variable {r : ℕ} [r.AtLeastTwo]

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M}
  {T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) J N}
  {f : M → N}

/-- Turning around twice keeps the arcs. -/
theorem band_turnAround_turnAround (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) I M) (θ : Recolouring r) (i : Fin T.numEdges) :
    (T.turnAround.recolourAlong θ).turnAround.band (Sum.inr i) = T.band (Sum.inr i) := by
  funext t
  show Canon.negVector I (Canon.negVector I (T.edge i (1 - (1 - t)))) = T.edge i t
  rw [sub_sub_cancel]
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg _))

/-- Turning around twice keeps the squares. -/
theorem coupon_turnAround_turnAround (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) I M) (θ : Recolouring r) (c : Fin T.numCoupons) :
    (T.turnAround.recolourAlong θ).turnAround.coupon c = T.coupon c :=
  funext fun q ↦ congrArg (T.coupon c) (rectTurn_rectTurn q)

/-- Turning around twice keeps the places of the ends on a coupon. -/
theorem range_portPoint_turnAround (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) I M) (θ : Recolouring r) (c : Fin T.numCoupons) :
    range (T.label c).portPoint ⊆
      range ((T.turnAround.recolourAlong θ).turnAround.label c).portPoint := by
  rintro _ ⟨x, rfl⟩
  let L := turnedLabel (T.label c)
  let y := L.portEquiv θ.colour (θ.coupon L.box) (turnedPlace (T.label c) x)
  refine ⟨turnedPlace _ y, ?_⟩
  have h1 := (turnedPlace_spec (L.mapLabel θ.colour (θ.coupon L.box)) y).2.1
  have h2 : (L.mapLabel θ.colour (θ.coupon L.box)).portPoint y =
      L.portPoint (turnedPlace (T.label c) x) := CouponLabel.portPoint_portEquiv _ _ _ _
  rw [h2] at h1
  rw [← (turnedPlace_spec (T.label c) x).2.1, ← h1]
  exact (rectTurn_rectTurn _).symm

/-- Whether strands correspond under a map depends on their bands and parameters only. -/
theorem carriesStrand_congr {T₁ : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) I M}
    {T₁' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) J N}
    {e : T.Strand} {e' : T'.Strand} {e₁ : T₁.Strand} {e₁' : T₁'.Strand} {g : ℝ → ℝ} {s : Set ℝ}
    {F : ℝ × ℝ → TangentBundle J N} (hb : T₁.band e₁ = T.band e) (hd : T₁.domain e₁ = T.domain e)
    (hb' : T₁'.band e₁' = T'.band e') (hd' : T₁'.domain e₁' = T'.domain e')
    (h : EmbeddedRibbonGraph.CarriesStrand f T₁ T₁' e₁ e₁' g s F) :
    EmbeddedRibbonGraph.CarriesStrand f T T' e e' g s F := by
  unfold EmbeddedRibbonGraph.CarriesStrand EmbeddedRibbonGraph.velocity
    EmbeddedRibbonGraph.curve at h ⊢
  rwa [hb, hd, hb', hd'] at h

/-- Two graphs whose recoloured turned copies correspond under a map correspond themselves, when
the colours do and there are no closed strands. -/
theorem isCarriedBy_of_turnAround (θ : Recolouring r)
    (h : EmbeddedRibbonGraph.IsCarriedBy f (T.turnAround.recolourAlong θ)
      (T'.turnAround.recolourAlong θ)) (hL : T'.numLoops = 0)
    (hE : ∀ i j, (∀ b : Fin 2, f (T.edge i ((b : ℕ) : ℝ)).proj = (T'.edge j ((b : ℕ) : ℝ)).proj) →
      T'.edgeColour j = T.edgeColour i)
    (hC : ∀ c c', T'.label c' = T.label c) : EmbeddedRibbonGraph.IsCarriedBy f T T' := by
  obtain ⟨eL, eE, eC, -, -, -, hcp, -, hedge⟩ := h.turnAround
  have hno : ∀ i : Fin T.numLoops, False := fun i ↦ (finCongr hL (eL i)).elim0
  have hcarry : ∀ i, ∃ (g : Canon.IntervalReparam) (F : ℝ × ℝ → TangentBundle J N),
      EmbeddedRibbonGraph.CarriesStrand f T T' (Sum.inr i) (Sum.inr (eE i)) g.toFun {0, 1} F :=
    fun i ↦ by
      obtain ⟨g, F, hF⟩ := hedge i
      exact ⟨g, F, carriesStrand_congr (band_turnAround_turnAround T θ i) rfl
        (band_turnAround_turnAround T' θ (eE i)) rfl hF⟩
  refine ⟨eL, eE, eC, fun i ↦ (hno i).elim, fun i ↦ hE i (eE i) fun b ↦ ?_,
    fun c ↦ hC c (eC c), fun c ↦ ?_, fun i ↦ (hno i).elim, hcarry⟩
  · obtain ⟨g, F, h1, -⟩ := hcarry i
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    refine (h1 _ hb).trans (congrArg (fun t ↦ (T'.edge (eE i) t).proj) ?_)
    fin_cases b
    · simpa using g.map_zero
    · simpa using g.map_one
  · obtain ⟨ρ, hρ, hbij, hfix, heq⟩ := hcp c
    refine ⟨ρ, hρ, hbij, hfix.mono (union_subset_union_right _
      (range_portPoint_turnAround T θ c)), fun p hp ↦ ?_⟩
    exact (congrArg f (congrFun (coupon_turnAround_turnAround T θ c) p).symm).trans
      ((heq p hp).trans (congrFun (coupon_turnAround_turnAround T' θ (eC c)) (ρ p)))

end Graph

section Label

open Canon.UnrolledQuantumGroup in
/-- Isomorphic one-dimensional modules have the same index. -/
theorem lineModule_eq_of_iso {a b : ℤ} (e : lineModule r a ≅ lineModule r b) : a = b := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hH : ∀ (k : ℤ) (x : (lineModule r k).obj),
      (lineModule r k).obj.action H x = ((k : ℂ) * r) • x := fun k x ↦ by
    rw [lineModule_action, lineCharacter, lift_H]
  have h1 : linearMap e.inv (linearMap e.hom (1 : ℂ)) = (1 : ℂ) :=
    congrArg (fun f : lineModule r a ⟶ lineModule r a ↦ linearMap f (1 : ℂ)) e.hom_inv_id
  have h2 : ∀ x : (lineModule r a).obj,
      ((a : ℂ) * r) • linearMap e.hom x = ((b : ℂ) * r) • linearMap e.hom x := fun x ↦ by
    rw [← map_smul, ← hH, linearMap_comm, hH]
  have h3 : linearMap e.hom (1 : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at h1
    exact zero_ne_one (α := ℂ) h1
  exact_mod_cast mul_right_cancel₀ hr (smul_left_injective ℂ h3 (h2 (1 : ℂ)))

/-- The coupon between two lines of one-dimensional modules is not zero. -/
theorem box_lineFusionLabel_ne_zero (θ : Recolouring r) (s t : List ℤ) (h : s.sum = t.sum) :
    θ.coupon (lineFusionLabel r s t h).box ≠ 0 := by
  intro h0
  let e := (θ.endsIso (lineEnds r s)).symm ≪≫ (lineEndsIso r s ≪≫
    eqToIso (congrArg (lineModule r) h) ≪≫ (lineEndsIso r t).symm) ≪≫ θ.endsIso (lineEnds r t)
  let u := (lineEndsIso r s).symm ≪≫ θ.endsIso (lineEnds r s)
  have he : e.hom = 0 := h0
  have hid : 𝟙 (lineModule r s.sum) = 0 := by
    rw [← u.hom_inv_id, ← Category.id_comp u.inv, ← e.hom_inv_id, he, Limits.zero_comp,
      Limits.zero_comp, Limits.comp_zero]
  have h1 : linearMap (𝟙 (lineModule r s.sum)) (1 : ℂ) = (1 : ℂ) := rfl
  rw [hid] at h1
  exact zero_ne_one (α := ℂ) h1

/-- If the recoloured turned labels of two coupons agree and the second joins two lines of
one-dimensional modules, then the labels agree. -/
theorem label_eq_of_turnedLabel (θ : Recolouring r)
    {L L' : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hL' : ∃ s t h, L' = lineFusionLabel r s t h)
    (h : (turnedLabel L').mapLabel θ.colour (θ.coupon (turnedLabel L').box) =
      (turnedLabel L).mapLabel θ.colour (θ.coupon (turnedLabel L).box)) : L' = L := by
  obtain ⟨s', t', e', rfl⟩ := hL'
  rw [turnedLabel_lineFusionLabel] at h
  by_cases hL : ∃ s t : List ℤ, ∃ e : s.sum = t.sum, L = lineFusionLabel r s t e
  · obtain ⟨s, t, e, rfl⟩ := hL
    rw [turnedLabel_lineFusionLabel] at h
    have hinj : Function.Injective fun a : List ℤ ↦
        (lineEnds r a.reverse).map (Prod.map θ.colour id) := by
      have hj : Function.Injective fun j : ℤ ↦ (θ.colour (lineModule r j), true) := fun a b hab ↦
        lineModule_eq_of_iso (θ.iso _ ≪≫ eqToIso (Prod.ext_iff.1 hab).1 ≪≫ (θ.iso _).symm)
      intro a b hab
      simp only [lineEnds, List.map_map] at hab
      exact List.reverse_injective (List.map_injective_iff.2 hj hab)
    have ht : t' = t := hinj (congrArg CouponLabel.bottom h)
    have hs : s' = s := hinj (congrArg CouponLabel.top h)
    subst hs ht
    rfl
  · have h0 : (turnedLabel L).box = 0 := by
      rw [turnedLabel, dif_neg hL]
    have h1 : ((turnedLabel L).mapLabel (Coupon' := CouponColour (UnrolledWeightModule r)) θ.colour
        (θ.coupon (turnedLabel L).box)).box = 0 := by
      show (θ.endsIso _).inv ≫ (turnedLabel L).box ≫ (θ.endsIso _).hom = 0
      rw [h0, Limits.zero_comp, Limits.comp_zero]
    rw [← h] at h1
    exact (box_lineFusionLabel_ne_zero θ t'.reverse s'.reverse _ h1).elim

end Label

/-- Classes which correspond after a change of the two spaces correspond. -/
theorem map_eq_of_map_map {X X' Y Y' A : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [AddCommGroup A] {s : Set X} {s' : Set X'}
    {t : Set Y} {t' : Set Y'} {a : C(X', X)} {ha : MapsTo a s' s} {b : C(Y', Y)}
    {hb : MapsTo b t' t} {f : C(X', Y')} {hf : MapsTo f s' t'}
    {c : Canon.RelativeCohomologyOne X A s} {d : Canon.RelativeCohomologyOne Y A t}
    (h : Canon.RelativeCohomologyOne.map f hf (Canon.RelativeCohomologyOne.map b hb d) =
      Canon.RelativeCohomologyOne.map a ha c) (i : C(X, X')) (hi : MapsTo i s s')
    (hai : ∀ x, a (i x) = x) :
    Canon.RelativeCohomologyOne.map ((b.comp f).comp i) ((hb.comp hf).comp hi) d = c := by
  have h1 := congrArg (Canon.RelativeCohomologyOne.map i hi) h
  rw [Canon.RelativeCohomologyOne.map_map, Canon.RelativeCohomologyOne.map_map,
    Canon.RelativeCohomologyOne.map_map] at h1
  refine h1.trans ((Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext hai) _
    (mapsTo_id s) c).trans (Canon.RelativeCohomologyOne.map_id c))

section Cobordism

variable {S T : Canon.DecoratedSurface r} {W Q : Canon.DecoratedCobordism S T}

/-- An end of a strand at a marked point gives the colour of the strand. -/
theorem edgeColour_eq_of_endpoint (φ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
      Q.Carrier) (hin : ∀ x, φ (W.bordism.inFace x) = Q.bordism.inFace x)
    (hout : ∀ y, φ (W.bordism.outFace y) = Q.bordism.outFace y) {i : Fin W.graph.numEdges}
    {j : Fin Q.graph.numEdges} {b : Fin 2} {e} (he : Q.graph.endpoint (j, b) = Sum.inr e)
    (h : φ (W.graph.edge i ((b : ℕ) : ℝ)).proj = (Q.graph.edge j ((b : ℕ) : ℝ)).proj) :
    Q.graph.edgeColour j = W.graph.edgeColour i := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b ↦
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  obtain ⟨⟨i', b'⟩, hi⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Q.endEquiv e)))
  have hQ := Q.isMarkedEnd j b e he
  have hW := W.isMarkedEnd i' b' _ hi
  rw [Equiv.apply_symm_apply] at hW
  have key : φ (W.graph.edge i' ((b' : ℕ) : ℝ)).proj = (Q.graph.edge j ((b : ℕ) : ℝ)).proj →
      i' = i := fun h' ↦ congrArg Prod.fst (W.graph.injOn_edge (x₁ := (i', ((b' : ℕ) : ℝ))) (hb b')
        (x₂ := (i, ((b : ℕ) : ℝ))) (hb b) (φ.injective (h'.trans h.symm)))
  revert hQ hW
  rcases Q.endEquiv e with p | p <;> intro hQ hW
  · obtain rfl := key ((congrArg φ hW.1.2.1).trans ((hin _).trans hQ.1.2.1.symm))
    exact hQ.1.1.trans hW.1.1.symm
  · obtain rfl := key ((congrArg φ hW.1.2.1).trans ((hout _).trans hQ.1.2.1.symm))
    exact hQ.1.1.trans hW.1.1.symm

/-- A diffeomorphism of recoloured cobordisms in terms of the cobordisms. -/
theorem exists_diffeomorph_of_recolour (θ : Recolouring r)
    (h : (W.recolour θ).IsDiffeomorphic (Q.recolour θ)) :
    W.weight = Q.weight ∧
    ∃ φ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Q.Carrier,
      Canon.IsOrientationPreserving W.bordism.orientation Q.bordism.orientation φ ∧
      (∀ x, φ (W.bordism.inFace x) = Q.bordism.inFace x) ∧
      (∀ y, φ (W.bordism.outFace y) = Q.bordism.outFace y) ∧
      EmbeddedRibbonGraph.IsCarriedBy φ (W.graph.recolourAlong θ) (Q.graph.recolourAlong θ) ∧
      ∃ (f : C(W.Complement, Q.Complement))
        (h : MapsTo f (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' Q.basePoints)),
        (∀ p, (f p : Q.Carrier) = φ p) ∧ Canon.RelativeCohomologyOne.map f h Q.omega = W.omega :=
  h

/-- **Reflecting and recolouring loses nothing** for a graph of arcs with free ends and coupons
which join lines of one-dimensional modules. -/
theorem isDiffeomorphic_of_reflect_recolour (θ : Recolouring r) (hL : Q.graph.numLoops = 0)
    (hE : ∀ i, ∃ b e, Q.graph.endpoint (i, b) = Sum.inr e)
    (hC : ∀ c c', Q.graph.label c = Q.graph.label c')
    (hC' : ∀ c, ∃ s t h, Q.graph.label c = lineFusionLabel r s t h)
    (h : (W.reflect.recolour θ).IsDiffeomorphic (Q.reflect.recolour θ)) : W.IsDiffeomorphic Q := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, f, hf, hfv, hm⟩ := exists_diffeomorph_of_recolour θ h
  let φ' : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Q.Carrier := φ
  have hin' : ∀ x, φ' (W.bordism.inFace x) = Q.bordism.inFace x := hin
  have hout' : ∀ x, φ' (W.bordism.outFace x) = Q.bordism.outFace x := hout
  have hg' : EmbeddedRibbonGraph.IsCarriedBy φ' (W.graph.turnAround.recolourAlong θ)
        (Q.graph.turnAround.recolourAlong θ) := hg
  refine ⟨neg_injective hw, φ', Canon.isOrientationPreserving_neg_neg_iff.1 hφ, hin', hout',
    isCarriedBy_of_turnAround θ hg' hL (fun i j hij ↦ ?_) fun c c' ↦ ?_, ?_⟩
  · obtain ⟨b, e, he⟩ := hE j
    exact edgeColour_eq_of_endpoint φ' hin' hout' he (hij b)
  · obtain ⟨-, -, eC, -, -, hlab, -⟩ := hg'
    exact (hC c' (eC c)).trans (label_eq_of_turnedLabel θ (hC' _) (hlab c))
  · let i : C(W.Complement, W.reflect.Complement) :=
      ⟨fun p ↦ ⟨p.1, fun hp ↦ p.2 (W.graph.image_turnAround.subset hp)⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hm' : Canon.RelativeCohomologyOne.map f hf (Canon.RelativeCohomologyOne.map
        Q.reflectComplement Q.mapsTo_reflectComplement Q.omega) =
      Canon.RelativeCohomologyOne.map W.reflectComplement W.mapsTo_reflectComplement W.omega := hm
    have h1 := map_eq_of_map_map hm' i (fun _ h ↦ h) fun _ ↦ rfl
    exact ⟨_, _, fun p ↦ hfv (i p), h1⟩

end Cobordism

section Main

open Canon.DecoratedSurface (gradingSphere)
open Canon.DecoratedCobordism (isDiffeomorphic_relabelIn_symm)
open CGP (sigmaRecolouring sphereImage toOtherTranslation)

variable {k l j : ℤ}

/-- Cobordisms which agree after a change of the incoming surface agree. -/
theorem isDiffeomorphic_of_relabelIn {R S T : Canon.DecoratedSurface r}
    {M N : Canon.DecoratedCobordism S T} {L : Canon.DecoratedSurface.Relabelling R S}
    (h : (M.relabelIn L).IsDiffeomorphic (N.relabelIn L)) : M.IsDiffeomorphic N :=
  ((isDiffeomorphic_relabelIn_symm M L).trans (h.relabelIn L.symm)).trans
    (isDiffeomorphic_relabelIn_symm N L).symm

variable (r) in
/-- Reflection of decorated surfaces and cobordisms, followed by the change of colours which puts
the images of the modules `σ^k` in place of the one-dimensional modules. -/
abbrev mirror : Canon.CobordismTransport r :=
  Canon.CobordismTransport.reflectRecolour (sigmaRecolouring r)

/-- The mirror image of a cobordism from two grading spheres to one. -/
def pantsMirror (W : Canon.DecoratedCobordism
    ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r j)) :
    Canon.DecoratedCobordism (((mirror r).obj (gradingSphere r k)).disjointUnion
      ((mirror r).obj (gradingSphere r l))) ((mirror r).obj (gradingSphere r j)) :=
  ((mirror r).map W).relabelIn ((mirror r).pair (gradingSphere r k) (gradingSphere r l))

/-- The mirror image of a cobordism from the empty surface to the grading sphere of degree `0`. -/
def ballMirror (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
    (gradingSphere r 0)) : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      ((mirror r).obj (gradingSphere r 0)) :=
  ((mirror r).map W).relabelIn (mirror r).empty

variable [NeZero r]

/-- A cobordism from two spheres to one as a cobordism of the other presentation, between the
mirror images of the grading spheres. -/
def pantsImage (M : CGP.DecoratedCobordism ((CGP.sphere r k).sum (CGP.sphere r l))
    (CGP.sphere r j)) :
    Canon.DecoratedCobordism (((mirror r).obj (gradingSphere r k)).disjointUnion
      ((mirror r).obj (gradingSphere r l))) ((mirror r).obj (gradingSphere r j)) :=
  ((M.toOther.relabelIn ((CGP.sphere r k).toOtherSum (CGP.sphere r l)).symm).relabel
    (sphereImage r j)).relabelIn ((sphereImage r k).sum (sphereImage r l)).symm

/-- A cobordism from the empty surface to the sphere of degree `0` as a cobordism of the other
presentation, to the mirror image of the grading sphere. -/
def ballImage (M : CGP.DecoratedCobordism (CGP.DecoratedSurface.empty r) (CGP.sphere r 0)) :
    Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      ((mirror r).obj (gradingSphere r 0)) :=
  (CGP.Translation.state (toOtherTranslation r) M).relabel (sphereImage r 0)

/-- **The pants agree.** A cobordism `W` from two grading spheres to one is diffeomorphic to pants
in the sense of `Canon.DecoratedCobordism.IsPants` if and only if the mirror image of `W` is
diffeomorphic to the image of pants in the sense of `CGP.DecoratedCobordism.IsPants`. -/
theorem isPants_iff (k l j : ℤ) (W : Canon.DecoratedCobordism
      ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r j)) :
    (∃ Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r j), Q.IsPants k l ∧ W.IsDiffeomorphic Q) ↔
      ∃ (h : j = k + l) (M : CGP.DecoratedCobordism ((CGP.sphere r k).sum (CGP.sphere r l))
        (CGP.sphere r j)), M.IsPants k l j h ∧ (pantsMirror W).IsDiffeomorphic (pantsImage M) := by
  have key : ∀ (h : j = k + l) {M : CGP.DecoratedCobordism ((CGP.sphere r k).sum (CGP.sphere r l))
      (CGP.sphere r j)} {Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion
        (gradingSphere r l)) (gradingSphere r j)}, M.IsPants k l j h → Q.IsPants k l →
      (pantsMirror Q).IsDiffeomorphic (pantsImage M) := fun h M Q hM hQ ↦
    (isDiffeomorphic_relabelIn_symm _ _).trans
      ((CGP.isDiffeomorphic_toOther_sphereImage k l j h M hM Q hQ).symm.relabelIn _)
  constructor
  · rintro ⟨Q, hQ, hWQ⟩
    obtain ⟨M, hM⟩ := CGP.Pants.exists_isPants r k l j hQ.1
    exact ⟨hQ.1, M, hM, (((mirror r).map_isDiffeomorphic hWQ).relabelIn _).trans
      (key hQ.1 hM hQ)⟩
  · rintro ⟨h, M, hM, hMW⟩
    obtain ⟨Q, hQ⟩ := Canon.DecoratedCobordism.exists_isPants_degrees r k l j h
    have h1 : ((mirror r).map W).IsDiffeomorphic ((mirror r).map Q) :=
      isDiffeomorphic_of_relabelIn (hMW.trans (key h hM hQ).symm)
    obtain ⟨-, -, hloops, -, -, ⟨h0, hlabel⟩, hfree, -⟩ := id hQ
    refine ⟨Q, hQ, isDiffeomorphic_of_reflect_recolour (sigmaRecolouring r) hloops (fun i ↦ ?_)
      (fun c c' ↦ (hlabel c).trans (hlabel c').symm) (fun c ↦ ⟨_, _, h0, hlabel c⟩) h1⟩
    rcases hi : Q.graph.endpoint (i, 0) with c | e
    · exact ⟨_, hfree i 0 c hi⟩
    · exact ⟨0, e, hi⟩

/-- **The unit balls agree.** A cobordism `W` from the empty surface to the grading sphere of degree
`0` is diffeomorphic to a unit ball in the sense of `Canon.DecoratedCobordism.IsUnitBall` if and
only if the mirror image of `W` is diffeomorphic to the image of a unit ball in the sense of
`CGP.DecoratedCobordism.IsUnitBall`. -/
theorem isUnitBall_iff (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (gradingSphere r 0)) :
    (∃ Q : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0),
        Q.IsUnitBall ∧ W.IsDiffeomorphic Q) ↔
      ∃ M : CGP.DecoratedCobordism (CGP.DecoratedSurface.empty r) (CGP.sphere r 0),
        M.IsUnitBall ∧ (ballMirror W).IsDiffeomorphic (ballImage M) := by
  constructor
  · rintro ⟨Q, hQ, hWQ⟩
    obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
    have hM : (B.cobordism r 0).IsUnitBall := ⟨B.ι, B.isSpaceModel,
      ⟨1 / 8, by norm_num, fun v hv x ↦ (B.ι_outCollar v hv x).trans (by
        rw [CGP.spherePoint, zero_add])⟩, B.image_figure_graph, rfl⟩
    exact ⟨_, hM, (((mirror r).map_isDiffeomorphic hWQ).relabelIn _).trans
      (CGP.isDiffeomorphic_state_toOther_sphereImage _ hM Q hQ).symm⟩
  · rintro ⟨M, hM, hMW⟩
    obtain ⟨Q, hQ⟩ := Canon.DecoratedCobordism.exists_isUnitBall r
    have h1 : ((mirror r).map W).IsDiffeomorphic ((mirror r).map Q) :=
      isDiffeomorphic_of_relabelIn
        (hMW.trans (CGP.isDiffeomorphic_state_toOther_sphereImage M hM Q hQ))
    obtain ⟨-, -, hloops, hcoupons, -⟩ := id hQ
    have hno : ∀ c : Fin Q.graph.numCoupons, False := fun c ↦ (finCongr hcoupons c).elim0
    refine ⟨Q, hQ, isDiffeomorphic_of_reflect_recolour (sigmaRecolouring r) hloops (fun i ↦ ?_)
      (fun c ↦ (hno c).elim) (fun c ↦ (hno c).elim) h1⟩
    rcases hi : Q.graph.endpoint (i, 0) with c | e
    · exact (hno c.1).elim
    · exact ⟨0, e, hi⟩

end Main

end Published.Links.Pants

end
