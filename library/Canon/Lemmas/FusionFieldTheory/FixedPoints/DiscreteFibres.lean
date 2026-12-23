/-
Lifting homotopy fixed points along an equivariant fibration with discrete fibres.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# Homotopy fixed points along a map with discrete fibres

Let a simplicial group `G` whose vertices are joined to the unit act on Kan complexes, and let
`f : Y ⟶ R` be an equivariant Kan fibration that lifts against the boundaries of dimension at
least two, so that its fibres are homotopically discrete. A homotopy fixed point of `R` pulls
`Y` back to the universal space of `G`; the component of a chosen point of the pullback is
stable under `G` and fills all boundaries, so it carries an equivariant map from the universal
space.

* `FusionFieldTheory.fixedPointPullback`: the pullback of `Y` along a homotopy fixed point.
* `FusionFieldTheory.exists_fixedPoint_lift`: a fixed point of `R` over `f y` lifts to one of `Y`
  in the component of `y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

/-- The map of simplicial sets underlying a homotopy fixed point. -/
def fixedPointMap (r : (homotopyFixedPoints G R) _⦋0⦌) : universalSpace G ⟶ R where
  app c := ↾fun e => r.1.app c (c.unop.const ⦋0⦌ 0).op e
  naturality c d θ := by
    ext e
    refine Eq.trans ?_ (ihom_app_map r.1 (c.unop.const ⦋0⦌ 0).op θ e)
    exact congrArg (fun b => r.1.app d b ((universalSpace G).map θ e))
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- The pullback of `f` along the map underlying a homotopy fixed point of its target. -/
def fixedPointPullback (f : Y ⟶ R) (r : (homotopyFixedPoints G R) _⦋0⦌) :
    (universalSpace G ⊗ Y).Subcomplex where
  obj c := {x | (fixedPointMap r).app c x.1 = f.app c x.2}
  map {c d} θ x hx := by
    change (fixedPointMap r).app d ((universalSpace G).map θ x.1) = f.app d (Y.map θ x.2)
    rw [NatTrans.naturality_apply (fixedPointMap r) θ x.1, NatTrans.naturality_apply f θ x.2, hx]

/-- The pullback along a homotopy fixed point is stable under the diagonal action. -/
theorem smulApp_mem_fixedPointPullback (f : Y ⟶ R) [IsModHom G f]
    (r : (homotopyFixedPoints G R) _⦋0⦌) {c : SimplexCategoryᵒᵖ} (g : G.obj c)
    {x : (universalSpace G ⊗ Y).obj c} (hx : x ∈ (fixedPointPullback f r).obj c) :
    (smulApp G (universalSpace G) g x.1, smulApp G Y g x.2) ∈ (fixedPointPullback f r).obj c := by
  change (fixedPointMap r).app c _ = f.app c _
  rw [(isModHom_iff_smulApp G Y R f).1 inferInstance c g x.2, ← hx]
  exact r.2 c (c.unop.const ⦋0⦌ 0).op g x.1

/-- The diagonal action on the pullback along a homotopy fixed point. -/
@[reducible] def fixedPointPullbackModObj (f : Y ⟶ R) [IsModHom G f]
    (r : (homotopyFixedPoints G R) _⦋0⦌) : ModObj G (fixedPointPullback f r : SSet.{u}) where
  smul :=
    { app := fun c => ↾fun x => ⟨(smulApp G (universalSpace G) x.1 x.2.1.1,
        smulApp G Y x.1 x.2.1.2), smulApp_mem_fixedPointPullback f r x.1 x.2.2⟩
      naturality := fun c d θ => by
        ext x
        exact Subtype.ext (Prod.ext (map_smulApp G _ θ x.1 x.2.1.1).symm
          (map_smulApp G Y θ x.1 x.2.1.2).symm) }
  one_smul := by
    ext c x
    exact Subtype.ext (Prod.ext (oneApp_smulApp G _ x.2.1.1) (oneApp_smulApp G Y x.2.1.2))
  mul_smul := by
    ext c x
    exact Subtype.ext (Prod.ext (mulApp_smulApp G _ x.1.1 x.1.2 x.2.1.1)
      (mulApp_smulApp G Y x.1.1 x.1.2 x.2.1.2))

omit [ModObj G Y] in
/-- An extension problem into the pullback is solved by one into the universal space and a lift
against `f`. -/
theorem exists_extension_fixedPointPullback (f : Y ⟶ R) (r : (homotopyFixedPoints G R) _⦋0⦌)
    {A B : SSet.{u}} (i : A ⟶ B) [HasLiftingProperty i f]
    (F : A ⟶ (fixedPointPullback f r : SSet.{u}))
    (σ : B ⟶ universalSpace G) (hσ : i ≫ σ = F ≫ (fixedPointPullback f r).ι ≫ fst _ _) :
    ∃ g : B ⟶ (fixedPointPullback f r : SSet.{u}), i ≫ g = F := by
  have hw : (F ≫ (fixedPointPullback f r).ι ≫ snd _ _) ≫ f = i ≫ σ ≫ fixedPointMap r := by
    ext c x
    exact ((F.app c x).2).symm.trans
      (congrArg (fun ψ => (fixedPointMap r).app c (ψ.app c x)) hσ).symm
  have sq : CommSq (F ≫ (fixedPointPullback f r).ι ≫ snd _ _) i f (σ ≫ fixedPointMap r) := ⟨hw⟩
  refine ⟨SSet.Subcomplex.lift (lift σ sq.lift) ?_, ?_⟩
  · rintro c _ ⟨x, rfl⟩
    exact (congrArg (fun ψ => ψ.app c x) sq.fac_right).symm
  · ext c x
    exact Subtype.ext (Prod.ext (congrArg (fun ψ => ψ.app c x) hσ)
      (congrArg (fun ψ => ψ.app c x) sq.fac_left))

/-- The universal space of a simplicial group extends maps along every monomorphism. -/
theorem exists_extension_universalSpace (G : SSet.{u}) [GrpObj G] {A B : SSet.{u}} (i : A ⟶ B)
    [Mono i] (F : A ⟶ universalSpace G) : ∃ σ : B ⟶ universalSpace G, i ≫ σ = F := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit (universalSpace G)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨g, hg⟩ := exists_universalSpace_boundary_filler G m a
    exact CommSq.HasLift.mk' { l := g, fac_left := hg, fac_right := toUnit_unique _ _ }
  have := h i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq F i (toUnit (universalSpace G)) (toUnit B) := ⟨toUnit_unique _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

omit [ModObj G Y] in
/-- The pullback along a homotopy fixed point of a Kan fibration is a Kan complex. -/
theorem kanComplex_fixedPointPullback (f : Y ⟶ R) [Fibration f]
    (r : (homotopyFixedPoints G R) _⦋0⦌) :
    SSet.KanComplex (fixedPointPullback f r : SSet.{u}) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro F b sq
  obtain ⟨σ, hσ⟩ := exists_extension_universalSpace G Λ[n + 1, i].ι
    (F ≫ (fixedPointPullback f r).ι ≫ fst _ _)
  obtain ⟨g, hg⟩ := exists_extension_fixedPointPullback f r Λ[n + 1, i].ι F σ hσ
  exact ⟨⟨{ l := g, fac_left := hg
            fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩

/-- **Lifting fixed points along discrete fibres**: a homotopy fixed point of `R` with underlying
point `f y` lifts, along an equivariant Kan fibration `f` that lifts against the boundaries of
dimension at least two, to a homotopy fixed point of `Y` with underlying point in the component
of `y`. -/
theorem exists_fixedPoint_lift (f : Y ⟶ R) [IsModHom G f] [Fibration f]
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hf : ∀ n, 2 ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f)
    (y : Y _⦋0⦌) (r : (homotopyFixedPoints G R) _⦋0⦌)
    (hr : (homotopyFixedPoints.forget G R).app (op ⦋0⦌) r = f.app _ y) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h) = SSet.π₀.mk y := by
  let W := fixedPointPullback f r
  let _ := fixedPointPullbackModObj f r
  have : SSet.KanComplex (W : SSet.{u}) := kanComplex_fixedPointPullback f r
  let w : (W : SSet.{u}) _⦋0⦌ := ⟨(universalSpaceUnit G, y), by
    refine Eq.trans ?_ hr
    refine Eq.trans ?_ (homotopyFixedPoints.forget_app_apply G R _ r).symm
    exact congrArg (fun b => r.1.app (op ⦋0⦌) b (universalSpaceUnit G))
      (congrArg Quiver.Hom.op (Subsingleton.elim _ _))⟩
  let S : Set (SSet.π₀ (W : SSet.{u})) := {SSet.π₀.mk w}
  let C := componentsSubcomplex (W : SSet.{u}) S
  let _ := componentsModObj hG S
  have : SSet.KanComplex (C : SSet.{u}) := kanComplex_componentsSubcomplex S
  have hC : ∀ c : (C : SSet.{u}) _⦋0⦌, SSet.π₀.mk c.1 = SSet.π₀.mk w := fun c =>
    Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 c.2)
  let w₀ : (C : SSet.{u}) _⦋0⦌ := ⟨w, mem_componentsSubcomplex_zero.2 rfl⟩
  have hfill : ∀ (n : ℕ) (F : (∂Δ[n] : SSet.{u}) ⟶ (C : SSet.{u})),
      ∃ g : Δ[n] ⟶ (C : SSet.{u}), ∂Δ[n].ι ≫ g = F := by
    intro n F
    obtain _ | _ | n := n
    · refine ⟨SSet.yonedaEquiv.symm w₀, ?_⟩
      ext
    · -- two vertices of one component of a Kan complex are joined by an edge there
      obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (W : SSet.{u})
        (x := (SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ F)).1)
        (y := (SSet.yonedaEquiv (SSet.boundary.ι 0 ≫ F)).1) ((hC _).trans (hC _).symm)
      have he : e.edge ∈ C.obj (op ⦋1⦌) := by
        refine mem_componentsSubcomplex_of_vertex (L := ⦋1⦌) 0 ?_
        have h₀ : vertex (n := ⦋1⦌) e.edge 0 =
            (SSet.yonedaEquiv (SSet.boundary.ι 1 ≫ F)).1 := by
          rw [vertex, ← SimplexCategory.δ_one_eq_const]
          exact e.src_eq
        rw [h₀]
        exact hC _
      refine ⟨SSet.yonedaEquiv.symm ⟨e.edge, he⟩, SSet.boundary.hom_ext fun k => ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · exact Subtype.ext e.tgt_eq
      · exact Subtype.ext e.src_eq
    · obtain ⟨σ, hσ⟩ := exists_universalSpace_boundary_filler G (n + 2)
        ((F ≫ C.ι) ≫ W.ι ≫ fst _ _)
      have := hf (n + 2) (by omega)
      obtain ⟨g, hg⟩ := exists_extension_fixedPointPullback f r (∂Δ[n + 2]).ι (F ≫ C.ι) σ hσ
      let v : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
        (SSet.boundary.ι (0 : Fin (n + 3))).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
      have hv : SSet.π₀.mk (g.app _ v.1) = SSet.π₀.mk w := by
        rw [show g.app _ v.1 = (F.app _ v).1 from congrArg (fun ψ => ψ.app _ v) hg]
        exact hC _
      have hw : ∀ x : (Δ[n + 2] : SSet.{u}) _⦋0⦌, SSet.π₀.mk (g.app _ x) ∈ S := fun x => by
        rw [← SSet.mapπ₀_mk, Subsingleton.elim (SSet.π₀.mk x) (SSet.π₀.mk v.1),
          SSet.mapπ₀_mk]
        exact hv
      obtain ⟨t, ht⟩ := (isComponentwiseMono_componentsSubcomplex S).exists_lift g
        fun x => ⟨⟨g.app _ x, mem_componentsSubcomplex_zero.2 (hw x)⟩, rfl⟩
      refine ⟨t, (cancel_mono C.ι).1 ?_⟩
      rw [Category.assoc, ht, hg]
  obtain ⟨a⟩ := nonempty_equivariantHom_of_free
    (fun _ p => smulApp_universalSpace_injective G p) hfill
  let φ : (C : SSet.{u}) ⟶ Y := C.ι ≫ W.ι ≫ snd _ _
  have hφ : IsModHom G φ := (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl
  let x : (equivariantHom G (C : SSet.{u}) Y).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ φ _).2 hφ⟩
  refine ⟨(homotopyFixedPoints.map x).app (op ⦋0⦌) a, ?_⟩
  refine (congrArg SSet.π₀.mk (homotopyFixedPoints.forget_map_app x (op ⦋0⦌) a)).trans ?_
  let a₀ : (C : SSet.{u}) _⦋0⦌ := (homotopyFixedPoints.forget G (C : SSet.{u})).app (op ⦋0⦌) a
  change SSet.π₀.mk ((W.ι ≫ snd _ _).app (op ⦋0⦌) a₀.1) = _
  rw [← SSet.mapπ₀_mk, hC a₀, SSet.mapπ₀_mk]
  rfl

end FusionFieldTheory
