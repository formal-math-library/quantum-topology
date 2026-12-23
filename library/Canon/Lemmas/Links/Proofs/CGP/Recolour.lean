import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.ReadingUnique
import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reads
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.SharedLemmasB.TwinsDecoratedCobordism
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TensorSquare
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PolePair

/-!
# Recoloured decorated cobordisms

Two operations give the ribbon graph of a decorated cobordism new colours.

* `DGGPR.DecoratedCobordism.recolour` takes any colouring of the graph that keeps the colours of the
  ribbons which end at marked points. The two surfaces do not change.
* `Canon.DecoratedCobordism.recolour` takes a map of colours with an isomorphism from every colour
  to its image. Coupons take the conjugate morphisms, and the marked points of the two surfaces
  change their colours too.

A map of colours gives a colouring of every graph. When it keeps the colours of the marked points,
so that the surfaces do not change, the second operation is the first one for this colouring. The
decorated cobordisms of the two operations are compared through `CGP.DecoratedCobordism`: forgetting
the cohomology class gives those of the first, and `CGP.DecoratedCobordism.toOther` gives those of
the second, all of them up to diffeomorphism.

## Main definitions

* `Published.Links.Recolour.IsRecoloured`: the colouring of a graph given by a map of colours.
* `Published.Links.Recolour.within`: `Canon.DecoratedCobordism.recolour` between the same surfaces.

## Main results

* `Published.Links.Recolour.existsUnique_isRecoloured`: there is exactly one such colouring.
* `Published.Links.Recolour.recolour_eq_iff`: a map of colours keeps a surface exactly when it keeps
  the colours of the marked points; `Published.Links.Recolour.exists_recolour_ne`: not all do.
* `Published.Links.Recolour.isDiffeomorphic_recolour`: the two operations agree.
-/

noncomputable section

open Canon.UnrolledWeightModule (Recolouring)
open CategoryTheory CGP.Bridge QuantumGroup.UnrolledSl2 RibbonGraphB RibbonGraphB.Diagram Set
open scoped Manifold ContDiff

attribute [local instance] CGP.Bridge.weightRibbon

namespace Published.Links.Recolour

variable {r : ℕ} [r.AtLeastTwo] (θ : Recolouring r)

section Colouring

variable {Γ : RibbonGraphB} (K : Γ.Colouring (WeightModuleB r))

/-- The colouring `χ` of a graph is the colouring `K` with new colours given by `θ`: every ribbon
has the image of its colour, and every coupon has its morphism conjugate by the isomorphisms from
its colours to the new ones. -/
structure IsRecoloured (χ : Γ.Colouring (WeightModuleB r)) : Prop where
  ribbon : ∀ ρ, toOtherObj (χ.ribbon ρ) = θ.colour (toOtherObj (K.ribbon ρ))
  coupon : ∀ c, ((transfer r).labelling χ).lab c = (((transfer r).labelling K).lab c).mapLabel
    θ.colour (θ.coupon (((transfer r).labelling K).lab c).box)

/-- A map of colours gives exactly one new colouring. -/
theorem existsUnique_isRecoloured : ∃! χ, IsRecoloured θ K χ := by
  have hobj : Function.Bijective (toOtherModule r).obj := (moduleEquiv r).bijective
  let col : Fin Γ.ribbons → WeightModuleB r := fun ρ =>
    ofOtherObj (θ.colour (toOtherObj (K.ribbon ρ)))
  have hcol : ∀ ρ, toOtherObj (col ρ) = θ.colour (toOtherObj (K.ribbon ρ)) := fun ρ =>
    toOtherObj_ofOtherObj _
  have key : ∀ c, ∃ f : Γ.baseColour col c false ⟶ Γ.baseColour col c true,
      (transfer r).boxLabel (Γ.baseEnds col c false) (Γ.baseEnds col c true)
        (Γ.baseColour_eq col c false) (Γ.baseColour_eq col c true) f =
          (((transfer r).labelling K).lab c).mapLabel θ.colour
            (θ.coupon (((transfer r).labelling K).lab c).box) := by
    intro c
    have hs : ∀ top, (Γ.baseEnds col c top).map (Prod.map (toOtherModule r).obj id) =
        ((Γ.baseEnds K.ribbon c top).map (Prod.map (toOtherModule r).obj id)).map
          (Prod.map θ.colour id) := fun top => by
      simp only [RibbonGraphB.baseEnds, List.map_map]
      exact List.map_congr_left fun b _ => Prod.ext (hcol b.1) rfl
    obtain ⟨f₀, hf₀⟩ := (transfer r).translateCoupon_surjective
      (cast (congrArg₂ (Canon.CouponColour (Canon.UnrolledWeightModule r)) (hs false).symm
        (hs true).symm) (θ.coupon (((transfer r).labelling K).lab c).box))
    refine ⟨eqToHom (Γ.baseColour_eq col c false) ≫
      (RibbonGraphB.endsTensorIso _).hom ≫ f₀ ≫ (RibbonGraphB.endsTensorIso _).inv ≫
        eqToHom (Γ.baseColour_eq col c true).symm, ?_⟩
    refine Canon.CouponLabel.ext (hs false) (hs true) ?_
    show HEq ((transfer r).translateCoupon ((RibbonGraphB.endsTensorIso _).inv ≫ _)) _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [hf₀]
    exact cast_heq _ _
  choose f hf using key
  refine ⟨⟨col, f⟩, ⟨hcol, hf⟩, fun χ h => ?_⟩
  obtain ⟨ribbon, coupon⟩ := χ
  obtain rfl : ribbon = col := funext fun ρ => hobj.1 ((h.ribbon ρ).trans (hcol ρ).symm)
  congr
  funext c
  have := (transfer r).arrow_eq_of_labelling_lab_eq hobj (⟨col, coupon⟩ : Γ.Colouring _)
    (⟨col, f⟩ : Γ.Colouring _) (c := c) (c' := c) ((h.coupon c).trans (hf c).symm)
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 this
  simpa using h'

end Colouring

section Within

variable {A B : Canon.DecoratedSurface r}

/-- The recoloured surface is the surface itself exactly when its marked points keep their
colours. -/
theorem recolour_eq_iff : A.recolour θ = A ↔ ∀ i, θ.colour (A.colour i) = A.colour i := by
  constructor
  · intro h i
    have key : ∀ B : Canon.DecoratedSurface r, B = A → ∀ hn : B.numPoints = A.numPoints,
        B.colour (Fin.cast hn.symm i) = A.colour i := by
      rintro _ rfl _
      rfl
    exact key _ h rfl
  · intro h
    have key : ∀ (c : Fin A.numPoints → Canon.UnrolledWeightModule r) (_ : A.colour = c) (hm : _),
        ({ A with colour := c, omega_meridian := hm } : Canon.DecoratedSurface r) = A := by
      rintro _ rfl _
      rfl
    exact key _ (funext fun i => (h i).symm) _

variable (W : Canon.DecoratedCobordism A B) (hA : A.recolour θ = A) (hB : B.recolour θ = B)

/-- The recoloured cobordism `Canon.DecoratedCobordism.recolour` as a cobordism between the old
surfaces, for a map of colours that keeps both of them. -/
@[reducible]
def within : Canon.DecoratedCobordism A B where
  toWeightedBordism := W.toWeightedBordism
  graph := W.graph.recolourAlong θ
  endEquiv := W.endEquiv
  isMarkedEnd i b e he := by
    have h := (W.recolour θ).isMarkedEnd i b e he
    revert h
    change Sum.elim _ _ (W.endEquiv e) → Sum.elim _ _ (W.endEquiv e)
    rcases W.endEquiv e with p | p <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨h1.trans ((recolour_eq_iff θ).1 hA p), h2⟩, h3⟩
    · exact ⟨⟨h1.trans ((recolour_eq_iff θ).1 hB p), h2⟩, h3⟩
  image_inter_boundary := W.image_inter_boundary
  omega := W.omega
  omega_inFace := W.omega_inFace
  omega_outFace := W.omega_outFace
  omega_meridian := (W.recolour θ).omega_meridian
  admissible := (W.recolour θ).admissible

/-- Between the old surfaces the recoloured cobordism is still `Canon.DecoratedCobordism.recolour`:
the two are equal along the equality of the surfaces. -/
theorem within_heq : HEq (within θ W hA hB) (W.recolour θ) := by
  have key : ∀ (c : Fin A.numPoints → Canon.UnrolledWeightModule r) (_ : A.colour = c) (hm : _)
      (d : Fin B.numPoints → Canon.UnrolledWeightModule r) (_ : B.colour = d) (hn : _)
      (X : Canon.DecoratedCobordism { A with colour := c, omega_meridian := hm }
        { B with colour := d, omega_meridian := hn }) (Y : Canon.DecoratedCobordism A B)
      (_ : Y.toWeightedBordism = X.toWeightedBordism) (_ : HEq Y.graph X.graph)
      (_ : HEq Y.endEquiv X.endEquiv) (_ : HEq Y.omega X.omega), HEq Y X := by
    rintro _ rfl _ _ rfl _ ⟨x1, x2, x3, _, _, x4, _, _, _, _⟩ ⟨y1, y2, y3, _, _, y4, _, _, _, _⟩ h1
      h2 h3 h4
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  exact key _ (funext fun i => ((recolour_eq_iff θ).1 hA i).symm) _ _
    (funext fun i => ((recolour_eq_iff θ).1 hB i).symm) _ (W.recolour θ) (within θ W hA hB) rfl
    HEq.rfl HEq.rfl HEq.rfl

variable {θ W} in
/-- Between the old surfaces recolouring respects diffeomorphisms. -/
theorem within_congr {W' : Canon.DecoratedCobordism A B} (h : W.IsDiffeomorphic W') :
    (within θ W hA hB).IsDiffeomorphic (within θ W' hA hB) :=
  h.recolour θ

end Within

section Example

open Canon Canon.UnrolledWeightModule Canon.UnrolledQuantumGroup

/-- A typical module is isomorphic to another module: the same space with another basis. -/
theorem exists_iso_ne (α : ℂ) : ∃ Y : Canon.UnrolledWeightModule r,
    Nonempty (highestWeightModule r α ≅ Y) ∧ Y ≠ highestWeightModule r α := by
  let i₀ : Fin r := ⟨0, NeZero.pos r⟩
  have hr : 0 + 1 < r := Nat.AtLeastTwo.prop
  let c : Fin r → ℂ := fun i => if i = i₀ then 2 else 1
  have hc : ∀ i, c i ≠ 0 := fun i => by dsimp only [c]; split_ifs <;> norm_num
  let φ : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℂ ℂ (c i) (hc i)
  have hφ : ∀ i, φ (Pi.single i 1) = c i • Pi.single i 1 := fun i => funext fun j => by
    obtain rfl | h := eq_or_ne j i <;> simp [φ, *]
  have hφ' : ∀ i, φ.symm (Pi.single i 1) = (c i)⁻¹ • Pi.single i 1 := fun i => by
    rw [LinearEquiv.symm_apply_eq, map_smul, hφ, smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  let τ : Carrier r →ₐ[ℂ] Module.End ℂ (Fin r → ℂ) := (highestWeightModule r α).obj.action
  let σ : Carrier r →ₐ[ℂ] Module.End ℂ (Fin r → ℂ) :=
    ((LinearEquiv.conjAlgEquiv ℂ φ).toAlgHom).comp τ
  have hσ : ∀ a i, σ a (Pi.single i 1) = (c i)⁻¹ • φ (τ a (Pi.single i 1)) := fun a i => by
    rw [← map_smul, ← map_smul, ← hφ']
    rfl
  have hdiag : ∀ (a : Carrier r) (w : Fin r → ℂ) (_ : ∀ v, τ a v = hwDiag r w v) (i : Fin r),
      σ a (Pi.single i 1) = w i • Pi.single i 1 := fun a w h i => by
    rw [hσ, h, hwDiag_single, map_smul, hφ, smul_comm, smul_smul (c i)⁻¹,
      inv_mul_cancel₀ (hc i), one_smul]
  refine ⟨⟨⟨FGModuleCat.of ℂ (Fin r → ℂ), σ⟩, isWeightModule_of_single _
    (hdiag _ _ highestWeightModule_H) (hdiag _ _ highestWeightModule_K)⟩,
    ⟨ObjectProperty.isoMk _ (FinDimModule.isoMk φ.toFGModuleCatIso fun a => LinearMap.ext fun v =>
      congrArg (fun w => φ (τ a w)) (φ.symm_apply_apply v).symm)⟩, fun h => ?_⟩
  have h1 : σ = τ :=
    eq_of_heq (FinDimModule.mk.inj (congrArg (fun Y : Canon.UnrolledWeightModule r => Y.obj) h)).2
  have hF : τ F (Pi.single i₀ 1) = Pi.single ⟨1, hr⟩ 1 :=
    (highestWeightModule_F (α := α) (Pi.single i₀ 1)).trans (hwF_single_of_lt 0 hr)
  have h2 := hσ F i₀
  rw [h1, hF, hφ, show c i₀ = 2 from if_pos rfl,
    show c ⟨1, hr⟩ = 1 from if_neg fun e => absurd (congrArg Fin.val e) one_ne_zero] at h2
  have h3 := congrFun h2 ⟨1, hr⟩
  norm_num at h3

open Classical in
/-- A map of colours need not keep a surface: a sphere whose marked points have typical colours
changes when these are replaced by isomorphic ones. -/
theorem exists_recolour_ne (r : ℕ) [r.AtLeastTwo] :
    ∃ (θ : Recolouring r) (A : Canon.DecoratedSurface r), A.recolour θ ≠ A := by
  obtain ⟨Y, ⟨e⟩, hY⟩ := exists_iso_ne (r := r) 0
  let f : ∀ X : Canon.UnrolledWeightModule r, Σ Z, X ≅ Z := fun X =>
    if h : X = highestWeightModule r 0 then ⟨Y, eqToIso h ≪≫ e⟩ else ⟨X, Iso.refl X⟩
  have h0 : f (highestWeightModule r 0) = ⟨Y, _⟩ := dif_pos rfl
  exact ⟨⟨fun X => (f X).1, fun X => (f X).2⟩, DecoratedSurface.polePair r 0, fun h =>
    hY ((congrArg Sigma.fst h0).symm.trans ((recolour_eq_iff _).1 h (0 : Fin 2)))⟩

end Example

section Cobordism

variable [NeZero r] {S S' : CGP.DecoratedSurface r} (M : CGP.DecoratedCobordism S S')
  {χ : M.graph.diagram.graph.Colouring (WeightModuleB r)}
  (hχ : IsRecoloured θ M.graph.diagram.colouring χ)

include hχ in
/-- A map of colours that keeps both surfaces keeps the colours of the ribbons with free ends. -/
theorem ribbon_eq_of_isFree (hS : S.toOther.recolour θ = S.toOther)
    (hS' : S'.toOther.recolour θ = S'.toOther) (b : Fin M.graph.diagram.graph.ribbons × Bool)
    (hb : M.graph.diagram.graph.IsFree b) :
    χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1 := by
  refine (moduleEquiv r).injective ((hχ.ribbon b.1).trans ?_)
  obtain ⟨top, a, ha, hc, -⟩ := M.graph.diagram.free_end b hb
  rw [hc]
  cases top
  · obtain ⟨p, hp, -, h, -⟩ := M.graph.bottom_end a ha
    obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact h ▸ (recolour_eq_iff θ).1 hS i
  · obtain ⟨p, hp, -, h, -⟩ := M.graph.top_end a ha
    obtain ⟨i, rfl⟩ := S'.exists_mark_eq hp
    exact h ▸ (recolour_eq_iff θ).1 hS' i

variable (h : ∀ b, M.graph.diagram.graph.IsFree b →
  χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1)

/-- A decorated cobordism with the new colours of its graph, for a map of colours that keeps those
of the ribbons with free ends. The class is the old one. -/
@[reducible]
def recoloured : CGP.DecoratedCobordism S S' :=
  { M with
    graph :=
      { M.graph with
        diagram :=
          { M.graph.diagram with
            colouring := χ
            free_end := fun b hb => by
              obtain ⟨top, a, ha, hc, h'⟩ := M.graph.diagram.free_end b hb
              exact ⟨top, a, ha, (h b hb).trans hc, h'⟩ } }
    compatible := fun ρ => by
      obtain ⟨hn, p, u, v, y, γ, h1, h2, h3, h4⟩ := M.compatible ρ
      refine ⟨hn, p, u, v, y, γ, h1, h2, h3, ?_⟩
      rw [← weightDegree_toOtherObj] at h4 ⊢
      rw [hχ.ribbon]
      exact Canon.UnrolledWeightModule.weightDegree_of_iso (θ.iso _) h4
    admissible := fun x hx => by
      obtain h1 | ⟨hn, ρ, s, hs, hc, hp⟩ := M.admissible x hx
      · exact Or.inl h1
      · refine Or.inr ⟨hn, ρ, s, hs, hc, ?_⟩
        rw [← projective_toOtherObj_iff] at hp ⊢
        rw [hχ.ribbon]
        exact Projective.of_iso (θ.iso _) hp }

/-- The points of the figure of the recoloured graph are those of the figure with new colours. -/
theorem mem_figure_recoloured {x : M.toBordismB.carrier}
    {v : TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r}
    (hz : ⟨x, v⟩ ∈ M.graph.figure.1) :
    (⟨x, v.1, v.2.1, ofOtherObj (θ.colour (toOtherObj v.2.2))⟩ : Σ x : M.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (recoloured θ M hχ h).graph.figure.1 := by
  rw [CGP.CobordismGraph.figure_fst, mem_iUnion] at hz ⊢
  obtain ⟨hn, _, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, e⟩ := hz
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e
  refine ⟨hn, _, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, ?_⟩
  rw [← hχ.ribbon, ofOtherObj_toOtherObj]

/-- The recoloured translation of a decorated cobordism reads the recoloured cobordism. -/
theorem isReading_within (hS : S.toOther.recolour θ = S.toOther)
    (hS' : S'.toOther.recolour θ = S'.toOther) :
    (recoloured θ M hχ h).IsReading (within θ M.toOther hS hS')
      M.toBordismB.toOtherDiffeomorph where
  weight := rfl
  preserves := M.isPlainReading_toOther.preserves
  inFace := M.isPlainReading_toOther.inFace
  outFace := M.isPlainReading_toOther.outFace
  image := M.isPlainReading_toOther.image
  coupons hc := M.isPlainReading_toOther.coupons <| by
    rw [CGP.CobordismGraph.figure_snd] at hc ⊢
    simp only [iUnion_eq_empty, range_eq_empty_iff] at hc ⊢
    exact hc
  band i t ht := by
    obtain ⟨⟨x, v⟩, hz, w, h1, h2, h3⟩ := M.isPlainReading_toOther.band i t ht
    exact ⟨_, mem_figure_recoloured θ M hχ h hz, w, h1, h2, h3⟩
  omega := M.isPlainReading_toOther.omega
  strand e t ht := by
    obtain ⟨i, b, k, h1, h2, h3⟩ | ⟨⟨x, v⟩, hz, w, a, ha, h1, h2, h3⟩ :=
      M.isFollowedBy_toOther.strand e t ht
    · refine Or.inl ⟨i, b, k, h1, h2, ?_⟩
      show Equiv.sumCongr _ _ (M.graph.toOther.endpoint (i, b)) = _
      rw [h3]
      rfl
    · refine Or.inr ⟨_, mem_figure_recoloured θ M hχ h hz, w, a, ha, h1, ?_, h3⟩
      rw [toOtherObj_ofOtherObj, ← h2]
      rcases e with i | i <;> rfl
  strand_surj z hz := by
    rw [CGP.CobordismGraph.figure_fst, mem_iUnion] at hz
    obtain ⟨hn, _, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := hz
    obtain ⟨e, -, t, ht, hc⟩ := M.graph.isOtherGraph_toOther.exists_strand hn ρ s hs hcube
    exact ⟨e, t, ht, hc⟩
  coupon c := by
    obtain ⟨eC, hlab, hco⟩ := M.graph.isOtherGraph_toOther.exists_coupon
    obtain ⟨g, hg, h01, hpos, hq⟩ := hco c
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
    have hn : M.graph.nhd.Nonempty := ⟨_, M.graph.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨eC c, mem_image_of_mem _ h0⟩),
        M.graph.diagram.plaque_mem_openCube _ _ h0⟩⟩
    have hsq : Icc (0 : ℝ × ℝ) 1 = unitSquare := Icc_prod_eq 0 1
    refine ⟨(M.graph.chart hn ∘ unitSquare.domRestrict (M.graph.diagram.plaque (eC c)),
        Arrow.mk (χ.coupon (eC c))),
      by rw [CGP.CobordismGraph.figure_snd]; exact mem_iUnion.2 ⟨hn, eC c, rfl⟩,
      ⟨shear g, ⟨contDiff_shear hg, hsq ▸ bijOn_shear hg h01 hpos, fun _ _ => rfl, ?_, ?_⟩,
        fun q hq' _ => hq hn q (hsq ▸ hq')⟩,
      _, _, M.graph.diagram.graph.baseColour_eq χ.ribbon _ _,
      M.graph.diagram.graph.baseColour_eq χ.ribbon _ _, ?_⟩
    · rintro ⟨u, v⟩ - (rfl | rfl)
      · exact Prod.ext (h01 v).1 rfl
      · exact Prod.ext (h01 v).2 rfl
    · intro q hq'
      rw [fderiv_shear_apply hg]
      exact hpos q (hsq ▸ hq')
    · exact (congrArg (fun a : Canon.CouponLabel (Canon.UnrolledWeightModule r)
        (Canon.CouponColour (Canon.UnrolledWeightModule r)) => a.mapLabel θ.colour
          (θ.coupon a.box)) (hlab c)).trans (hχ.coupon (eC c)).symm
  coupon_surj w hw := by
    rw [CGP.CobordismGraph.figure_snd, mem_iUnion] at hw
    obtain ⟨hn, c, rfl⟩ := hw
    refine M.isFollowedBy_toOther.coupon_surj (_, Arrow.mk (M.graph.diagram.colouring.coupon c)) ?_
    rw [CGP.CobordismGraph.figure_snd, mem_iUnion]
    exact ⟨hn, c, rfl⟩

end Cobordism

open SharedLemmasB.DecoratedCobordisms in
/-- **The two recolourings of decorated cobordisms agree.** Let `θ` be a map of colours that keeps
the decorated surfaces `S` and `S'`, and let `W` be the translation of a decorated cobordism `M`
between them, up to diffeomorphism. Then `θ` gives a colouring `χ` of the graph of `M` that keeps
the colours at the marked points, and the recoloured cobordism `DGGPR.DecoratedCobordism.recolour`
of `M` with the colouring `χ` translates, up to diffeomorphism, to the recoloured cobordism
`Canon.DecoratedCobordism.recolour` of `W` with the map `θ`. -/
theorem isDiffeomorphic_recolour [NeZero r] {S S' : CGP.DecoratedSurface r}
    {M : CGP.DecoratedCobordism S S'} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
    (hW : M.toOther.IsDiffeomorphic W) (hS : S.toOther.recolour θ = S.toOther)
    (hS' : S'.toOther.recolour θ = S'.toOther) :
    ∃ (χ : M.graph.diagram.graph.Colouring (WeightModuleB r))
      (h : ∀ b, M.graph.diagram.graph.IsFree b →
        χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1) (N : CGP.DecoratedCobordism S S'),
      IsRecoloured θ M.graph.diagram.colouring χ ∧
        cobordism N = (cobordism M).recolour χ h ∧
        N.toOther.IsDiffeomorphic (within θ W hS hS') := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_isRecoloured θ M.graph.diagram.colouring
  have h := ribbon_eq_of_isFree θ M hχ hS hS'
  exact ⟨χ, h, recoloured θ M hχ h, hχ, rfl,
    ((recoloured θ M hχ h).isReading_toOther.isDiffeomorphic
      (isReading_within θ M hχ h hS hS')).trans (within_congr hS hS' hW)⟩

/-- Every cobordism `Canon.DecoratedCobordism` between translated surfaces is, up to diffeomorphism,
the translation of a decorated cobordism, so that `isDiffeomorphic_recolour` applies to it. -/
theorem exists_isDiffeomorphic_toOther [NeZero r] {S S' : CGP.DecoratedSurface r}
    (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ M : CGP.DecoratedCobordism S S', M.toOther.IsDiffeomorphic W := by
  obtain ⟨W', M, J, h, hJ⟩ := CGP.exists_isReading W
  exact ⟨M, (M.isReading_toOther.isDiffeomorphic hJ).trans h.symm⟩

end Published.Links.Recolour
