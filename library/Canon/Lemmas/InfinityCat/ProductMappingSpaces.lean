import Canon.InfinityCat.PowerFunctor
import Canon.Lemmas.InfinityCat.ConstantDiagramColimit
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts

/-!
# Products and mapping spaces

A cone over a discrete diagram of an infinity-category `B` is a product, that is a colimit cocone
of the opposite, exactly when for every object `b` the maps from `b` to its vertex are the tuples
of maps from `b` to the values of the diagram.  In particular the power functors of an object are
the functors on finite sets for which the maps from any `b` to the value at `I` are the families,
indexed by `I`, of maps from `b` to the object.

See more: Lurie, *Higher topos theory*, Section 4.2.4.

## Main results

* `InfinityCat.isColimitCocone_op_iff_isHomotopyEquivalence`: products.
* `InfinityCat.isPowerFunctor_iff_isHomotopyEquivalence`: power functors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

noncomputable section

namespace InfinityCat

open DiscreteDiagram (sset)

variable {B M : SSet.{u}} {a b y : B _⦋0⦌}

/-- Composition of families with an edge, read in the opposite. -/
theorem constCls_oppositeEdge_comp_iff [Quasicategory B] [Quasicategory B.op]
    (e : SSet.Edge a y)
    {v : M ⟶ SSet.mapSpace B.op (opObjEquiv.symm a) (opObjEquiv.symm b)}
    {v' : M ⟶ SSet.mapSpace B.op (opObjEquiv.symm y) (opObjEquiv.symm b)}
    {w : M.op ⟶ SSet.mapSpace B b a} {w' : M.op ⟶ SSet.mapSpace B b y}
    (hw : flipCylinder (MapSpace.family w) =
      (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v)
    (hw' : flipCylinder (MapSpace.family w') =
      (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v') :
    constCls M (oppositeEdge e) ≫ MapSpace.cls v = MapSpace.cls v' ↔
      MapSpace.cls w ≫ constCls M.op e = MapSpace.cls w' := by
  refine Iff.trans ?_ (cls_comp_cls_flipCylinder (MapSpace.family w) (constEdge M.op e)
    (MapSpace.family w') (MapSpace.ι₀_family _) (MapSpace.ι₁_family _) (ι₀_constEdge _)
    (ι₁_constEdge _) (MapSpace.ι₀_family _) (MapSpace.ι₁_family _))
  have hid : opFunctorCompOpFunctorIso.inv.app M ≫ opFunctorCompOpFunctorIso.hom.app M = 𝟙 M :=
    Iso.inv_hom_id_app _ _
  have hinv : ∀ g : M ⊗ Δ[1] ⟶ B.op, (opFunctorCompOpFunctorIso.inv.app M ▷ Δ[1]) ≫
      (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ g = g := fun g => by
    have h := comp_whiskerRight_assoc (opFunctorCompOpFunctorIso.inv.app M)
      (opFunctorCompOpFunctorIso.hom.app M) Δ[1] g
    exact h.symm.trans ((congrArg (fun f : M ⟶ M => f ▷ Δ[1] ≫ g) hid).trans
      (by rw [id_whiskerRight, Category.id_comp]))
  have he : (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ constEdge M (oppositeEdge e) =
      flipCylinder (constEdge M.op e) :=
    (whiskerRight_snd_assoc _ _ _).trans (flipCylinder_snd (M := M.op) e.edge).symm
  constructor
  · intro h
    exact MapEdge.cls_comp_cls_restrict h (opFunctorCompOpFunctorIso.hom.app M) he hw.symm hw'.symm
      _ _ _ _ _ _
  · intro h
    exact MapEdge.cls_comp_cls_restrict h (opFunctorCompOpFunctorIso.inv.app M)
      (by rw [← he]; exact hinv _) (by rw [hw]; exact hinv _) (by rw [hw']; exact hinv _)
      _ _ _ _ _ _

/-- A family of arrows of the opposite out of an object is a family of arrows into it. -/
theorem exists_flipCylinder_eq
    (v : M ⟶ SSet.mapSpace B.op (opObjEquiv.symm y) (opObjEquiv.symm b)) :
    ∃ w : M.op ⟶ SSet.mapSpace B b y, flipCylinder (MapSpace.family w) =
      (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v := by
  have h := flipCylinder_unflipCylinder (M := M.op)
    ((opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v)
  obtain ⟨w, hw⟩ := MapSpace.exists_family_eq (unflipCylinder (M := M.op)
    ((opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v))
    (ι₀_unflipCylinder (by rw [ι₁_comp_assoc, MapSpace.ι₁_family, comp_const]))
    (ι₁_unflipCylinder (by rw [ι₀_comp_assoc, MapSpace.ι₀_family, comp_const]))
  exact ⟨w, (congrArg flipCylinder hw).trans h⟩

/-- A family of arrows into an object is a family of arrows of the opposite out of it. -/
theorem exists_eq_flipCylinder (w : M.op ⟶ SSet.mapSpace B b y) :
    ∃ v : M ⟶ SSet.mapSpace B.op (opObjEquiv.symm y) (opObjEquiv.symm b),
      flipCylinder (MapSpace.family w) =
        (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ MapSpace.family v := by
  obtain ⟨v, hv⟩ := MapSpace.exists_family_eq
    ((opFunctorCompOpFunctorIso.inv.app M ▷ Δ[1]) ≫ flipCylinder (MapSpace.family w))
    ((ι₀_comp_assoc _ _).trans ((congrArg _ (ι₀_flipCylinder (MapSpace.ι₁_family w))).trans
      (comp_const _ _)))
    ((ι₁_comp_assoc _ _).trans ((congrArg _ (ι₁_flipCylinder (MapSpace.ι₀_family w))).trans
      (comp_const _ _)))
  refine ⟨v, ?_⟩
  rw [hv, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
  exact (by rw [id_whiskerRight, Category.id_comp])

/-- A cylinder between two maps is a homotopy. -/
private theorem nonempty_homotopy_mk {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : Nonempty (SSet.Homotopy f g) :=
  ⟨{ h := h, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩

/-- Maps into a product are homotopic if their components are. -/
theorem nonempty_homotopy_of_pi {I : Type u} {X : I → SSet.{u}} {f g : M ⟶ ∏ᶜ X}
    (h : ∀ s, Nonempty (SSet.Homotopy (f ≫ Pi.π X s) (g ≫ Pi.π X s))) :
    Nonempty (SSet.Homotopy f g) :=
  nonempty_homotopy_mk (Pi.lift fun s => (h s).some.h)
    (Pi.hom_ext _ _ fun s => by rw [Category.assoc, Pi.lift_π, SSet.Homotopy.h₀])
    (Pi.hom_ext _ _ fun s => by rw [Category.assoc, Pi.lift_π, SSet.Homotopy.h₁])

variable [Quasicategory B]

/-- A cone over a discrete diagram is a product if families of arrows into its vertex are, by
composition with the legs, the tuples of families into the values. -/
theorem isColimitCocone_op_of_existsUnique_family {I : Type u} {k : sset I ⊗ Δ[1] ⟶ B.op}
    (hk : ι₁ ≫ k = SSet.const (opObjEquiv.symm a)) {x : I → B _⦋0⦌} (e : ∀ s, SSet.Edge a (x s))
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = opObjEquiv.symm (x s))
    (he : ∀ s : (sset I) _⦋0⦌,
      (MapEdge.component k rfl rfl s).edge = (oppositeEdge (e s)).edge)
    (h : ∀ (M : SSet.{u}) (b : B _⦋0⦌) (v : ∀ s, M ⟶ SSet.mapSpace B b (x s)),
      ∃ v₀ : M ⟶ SSet.mapSpace B b a,
        (∀ s, MapSpace.cls v₀ ≫ constCls M (e s) = MapSpace.cls (v s)) ∧
        ∀ w : M ⟶ SSet.mapSpace B b a,
          (∀ s, MapSpace.cls w ≫ constCls M (e s) = MapSpace.cls (v s)) →
            MapSpace.cls w = MapSpace.cls v₀) :
    IsColimitCocone k (opObjEquiv.symm a) := by
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  refine DiscreteDiagram.isColimitCocone_of_existsUnique_family hk (fun s => oppositeEdge (e s))
    hx he fun M z v => ?_
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective z
  choose w hw using fun s => exists_flipCylinder_eq (v s)
  obtain ⟨w₀, h₀, hu⟩ := h M.op b w
  obtain ⟨v₀, hv₀⟩ := exists_eq_flipCylinder w₀
  refine ⟨v₀, fun s => (constCls_oppositeEdge_comp_iff (e s) hv₀ (hw s)).2 (h₀ s),
    fun v' hv' => ?_⟩
  obtain ⟨w', hw'⟩ := exists_flipCylinder_eq v'
  have h1 := hu w' fun s => (constCls_oppositeEdge_comp_iff (e s) hw' (hw s)).1 (hv' s)
  have h2 := (constCls_oppositeEdge_comp_iff (SSet.Edge.id a) hw' hv₀).2
    (by rw [constCls_id, Category.comp_id]; exact h1)
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ MapSpace.cls v') ?_).trans h2)
  exact (constCls_id M (opObjEquiv.symm a)).symm.trans
    (congrArg (constCls M) (SSet.Edge.ext (by simp [oppositeEdge])))

/-- **Products and mapping spaces.**  A cone over a discrete diagram is a product exactly when, for
every object `b`, composition with its legs is a homotopy equivalence of the space of maps from `b`
to its vertex with the product of the spaces of maps from `b` to the values. -/
theorem isColimitCocone_op_iff_isHomotopyEquivalence {I : Type u} {k : sset I ⊗ Δ[1] ⟶ B.op}
    (hk : ι₁ ≫ k = SSet.const (opObjEquiv.symm a)) {x : I → B _⦋0⦌} (e : ∀ s, SSet.Edge a (x s))
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = opObjEquiv.symm (x s))
    (he : ∀ s : (sset I) _⦋0⦌,
      (MapEdge.component k rfl rfl s).edge = (oppositeEdge (e s)).edge) :
    IsColimitCocone k (opObjEquiv.symm a) ↔
      ∀ b, ∃ θ : SSet.mapSpace B b a ⟶ ∏ᶜ fun s => SSet.mapSpace B b (x s),
        InfinityFoundations.IsHomotopyEquivalence θ ∧
        ∀ s, MapSpace.cls (θ ≫ Pi.π _ s) = MapSpace.cls (𝟙 _) ≫ constCls _ (e s) := by
  constructor
  · intro h b
    choose g hg using fun s => MapSpace.exists_postcomp b (e s)
    obtain ⟨ψ, hψ, -⟩ := exists_unique_family_of_op e h hx he (∏ᶜ fun s => SSet.mapSpace B b (x s))
      (Pi.π _)
    have hψg : ∀ s, MapSpace.cls (ψ ≫ g s) = MapSpace.cls (Pi.π _ s) := fun s =>
      (hg s ψ).trans (hψ s)
    refine ⟨Pi.lift g, ⟨ψ, (MapSpace.nonempty_homotopy_iff _ _).2 ?_,
      nonempty_homotopy_of_pi fun s => (MapSpace.nonempty_homotopy_iff _ _).2 ?_⟩, fun s => ?_⟩
    · obtain ⟨v, -, hv⟩ := exists_unique_family_of_op e h hx he _ g
      refine (hv _ fun s => ?_).trans (hv _ fun s => ?_).symm
      · rw [← hg, Category.assoc]
        refine (MapSpace.comp_cls_eq (hψg s) (Pi.lift g)).trans ?_
        rw [Pi.lift_π]
      · rw [← hg, Category.id_comp]
    · rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact hψg s
    · rw [Pi.lift_π, ← hg, Category.id_comp]
  · intro h
    refine isColimitCocone_op_of_existsUnique_family hk e hx he fun M b v => ?_
    obtain ⟨θ, ⟨ψ, ⟨H⟩, ⟨K⟩⟩, hθ⟩ := h b
    have hc : ∀ (w : M ⟶ SSet.mapSpace B b a) s,
        MapSpace.cls (w ≫ θ ≫ Pi.π _ s) = MapSpace.cls w ≫ constCls M (e s) := fun w s => by
      rw [MapSpace.cls_comp_of_eq_comp_constCls (hθ s) w, Category.comp_id]
    have hψ : ∀ s, MapSpace.cls (ψ ≫ θ ≫ Pi.π _ s) = MapSpace.cls (Pi.π _ s) := fun s =>
      (MapSpace.nonempty_homotopy_iff _ _).1 (nonempty_homotopy_mk (K.h ≫ Pi.π _ s)
        (by rw [SSet.Homotopy.h₀_assoc, Category.assoc])
        (by rw [SSet.Homotopy.h₁_assoc, Category.id_comp]))
    refine ⟨Pi.lift v ≫ ψ, fun s => ?_, fun w hw => ?_⟩
    · rw [← hc, Category.assoc]
      refine (MapSpace.comp_cls_eq (hψ s) (Pi.lift v)).trans ?_
      rw [Pi.lift_π]
    · obtain ⟨L⟩ := nonempty_homotopy_of_pi (f := w ≫ θ) (g := Pi.lift v) fun s =>
        (MapSpace.nonempty_homotopy_iff _ _).2 (by
          rw [Category.assoc, hc, hw, Pi.lift_π])
      have h1 : MapSpace.cls (w ≫ θ ≫ ψ) = MapSpace.cls w := by
        have h := MapSpace.comp_cls_eq ((MapSpace.nonempty_homotopy_iff _ _).1 ⟨H⟩) w
        rwa [Category.comp_id] at h
      refine h1.symm.trans ((MapSpace.nonempty_homotopy_iff _ _).1 (nonempty_homotopy_mk (L.h ≫ ψ)
        (by rw [SSet.Homotopy.h₀_assoc, Category.assoc]) (by rw [SSet.Homotopy.h₁_assoc])))

/-- The image of a cofan under a functor on the opposite category is a product exactly when the
spaces of maps into its vertex are, by composition with its legs, the products of the spaces of maps
into the values. -/
theorem isColimitCocone_cofan_iff {J : Type u} [Category.{u} J] {T : Type u} {A : T → J}
    (c : Cofan A) {G : nerve Jᵒᵖ ⟶ B} :
    IsColimitCocone (nerveCocone c ≫ nerveReverse J ≫ opFunctor.map G)
        (opObjEquiv.symm (G.app _ (nerveEquiv.symm (op c.pt)))) ↔
      ∀ b, ∃ θ : SSet.mapSpace B b (G.app _ (nerveEquiv.symm (op c.pt))) ⟶
          ∏ᶜ fun i => SSet.mapSpace B b (G.app _ (nerveEquiv.symm (op (A i)))),
        InfinityFoundations.IsHomotopyEquivalence θ ∧
        ∀ i, MapSpace.cls (θ ≫ Pi.π _ i) = MapSpace.cls (𝟙 _) ≫ constCls _ (cofanLeg c G i) := by
  have h₁ : ι₁ ≫ nerveCocone c ≫ nerveReverse J ≫ opFunctor.map G =
      SSet.const (opObjEquiv.symm (G.app _ (nerveEquiv.symm (op c.pt)))) :=
    (ι₁_nerveCocone_assoc _ _).trans ((const_comp _ _).trans (congrArg SSet.const
      (congrArg (fun v => opObjEquiv.symm (G.app (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl))))
  refine (isColimitCocone_whiskerRight_iff (DiscreteDiagram.discreteNerveIso T) _ _ h₁).symm.trans
    (isColimitCocone_op_iff_isHomotopyEquivalence (by rw [ι₁_comp_assoc, h₁, comp_const])
      (cofanLeg c G) (fun i => congrArg (fun z => opObjEquiv.symm (G.app (op ⦋0⦌) z))
        (ComposableArrows.ext₀ rfl)) fun i => ?_)
  refine congrArg (fun z => opObjEquiv.symm (G.app (op ⦋1⦌) z)) ?_
  refine (congrArg (fun w => opObjEquiv ((nerveReverse J).app (op ⦋1⦌) w))
    (Eq.trans ?_ (component_nerveHomotopy c.ι (Discrete.mk i)))).trans ?_
  · refine congrArg ((nerveCocone c).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    exact Functor.hext (fun _ => rfl) fun _ _ _ => Subsingleton.helim rfl _ _
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Powers and mapping spaces.**  A functor `F` on finite sets is a power functor of `c` exactly
when its value at the point is equivalent to `c` and, for every object `b` and every finite set, the
points of the set give a homotopy equivalence of the space of maps from `b` to the value of `F`
with the product of copies, one for each point, of the space of maps from `b` to the value at the
point. -/
theorem isPowerFunctor_iff_isHomotopyEquivalence {c : B _⦋0⦌}
    {F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ B} :
    IsPowerFunctor c F ↔
      (∃ e : SSet.Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 1)))) c,
        IsInvertibleEdge e) ∧
      ∀ (n : ℕ) (b : B _⦋0⦌),
        ∃ θ : SSet.mapSpace B b (F.app _ (nerveEquiv.symm (op (FintypeCat.Skeleton.mk n)))) ⟶
            ∏ᶜ fun _ : ULift.{u} (Fin n) =>
              SSet.mapSpace B b (F.app _ (nerveEquiv.symm (op (FintypeCat.Skeleton.mk 1)))),
          InfinityFoundations.IsHomotopyEquivalence θ ∧ ∀ i, MapSpace.cls (θ ≫ Pi.π _ i) =
            MapSpace.cls (𝟙 _) ≫ constCls _ ((nerve.edgeMk (point n i).op).map F) :=
  and_congr_right' (forall_congr' fun n => isColimitCocone_cofan_iff (pointsCofan n))

end InfinityCat
