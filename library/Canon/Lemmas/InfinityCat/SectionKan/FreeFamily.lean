import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.SectionKan.LastVertexStage
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The free family

Let `r : M ⟶ A` be left tensored and `α` a section of `A` that sends inert edges to coCartesian
ones.  A family of sections over `α` on the maps that keep the last vertex extends, by transport
along the counit of the coreflection, to the stage of these maps: at time `1` it is the family of
free modules, as soon as the given family sends inert edges to coCartesian ones (Lurie, *Higher
algebra*, Proposition 4.2.4.2 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.SectionKan.exists_free_family`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

open LastVertexStage

/-- The value of a two-variable map on the pair of an edge and a constant. -/
theorem yonedaEquiv_lift_symm_const {X Y Z : SSet.{u}} (L : X ⊗ Y ⟶ Z) (e : X _⦋1⦌)
    (y : Y _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e) (SSet.const y) ≫ L) =
      L.app _ (e, Y.σ 0 y) := by
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (L.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply e)
    (SSet.yonedaEquiv_const_one y))

/-- The source of a component of a homotopy with the interval first. -/
theorem δ_one_component_swap {K X : SSet.{u}} (H : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    X.δ 1 (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ H)) =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ H).app _ k := by
  have h := δ_one_component ((β_ K Δ[1]).hom ≫ H) k
  rw [← Category.assoc, ← Category.assoc (ι₀ : K ⟶ _)] at h
  exact (congrArg (fun φ => X.δ 1 (SSet.yonedaEquiv (φ ≫ H))) (by ext d t <;> rfl)).trans
    (h.trans (congrArg (fun φ => (φ ≫ H).app _ k) (by ext d t <;> rfl)))

/-- The homotopy of a transformation that is the identity up to equality is constant. -/
theorem nerveHomotopy_of_app_eq {J E : Type u} [Category.{0} J] [Category.{0} E] {F F' : J ⥤ E}
    (h : F = F') (θ : F ⟶ F') (hθ : ∀ j, θ.app j = eqToHom (congrArg (·.obj j) h)) :
    nerveHomotopy θ = fst _ _ ≫ nerveMap F := by
  subst h
  obtain rfl : θ = 𝟙 F := NatTrans.ext (funext hθ)
  exact nerveHomotopy_id F

/-- The counit lies over inert maps. -/
theorem isInert_counit_app (a : Cyl.{u}) : DeltaN.IsInert (counit.app a).1.unop := by
  obtain ⟨X, i, h⟩ := a
  fin_cases i
  · intro _ k
    change (k : ℕ) = 0 + k
    simp
  · exact isInert_skipMarked X.unop

/-- The coreflection of a map at time `1` adjoins a last vertex. -/
theorem coreflection_map_top {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) :
    (incl.map (coreflection.map ((Stage.top _ _).map f))).1.unop =
      DeltaN.addMarked.map f.unop := by
  refine addMarked_hom_ext ((coreflection.map ((Stage.top _ _).map f)).hom.2.2 rfl)
    (SimplexCategory.addTop_map_apply_last _) ?_
  exact (congrArg (fun e => e.1.unop) (counit.naturality ((Stage.top _ _).map f))).trans
    (DeltaN.skipMarked.naturality f.unop)

/-- The coreflection of the counit is an identity. -/
theorem coreflection_map_counit (a : Cyl.{u}) :
    coreflection.map (counit.app a) = eqToHom (coreflection_incl_obj (coreflectionObj a)) :=
  coreflection_hom_ext ((counit.naturality (counit.app a)).trans
    (congrArg (· ≫ counit.app a) ((counit_app_incl _).trans (eqToHom_map incl _).symm)))

/-- An identity up to equality is inert. -/
theorem isInert_base_eqToHom {s t : Bot.{u}} (h : s = t) :
    DeltaN.IsInert (base.map (eqToHom h)).unop := by
  subst h
  intro _ k
  change (k : ℕ) = 0 + k
  simp

/-- The homotopy of the counit is constant on the part at time `0`. -/
theorem incl_counit_homotopy :
    nerveMap incl.{u} ▷ Δ[1] ≫ nerveHomotopy counit.{u} = fst _ _ ≫ nerveMap incl := by
  refine (whiskerRight_nerveMap_comp_nerveHomotopy incl counit).trans ?_
  refine (nerveHomotopy_of_app_eq (F := incl ⋙ coreflection ⋙ incl) (F' := incl ⋙ 𝟭 _)
    (congrArg (· ⋙ incl) incl_coreflection) _ fun t => ?_).trans ?_
  · exact counit_app_incl t
  · exact congrArg (fst _ _ ≫ nerveMap ·) (congrArg (· ⋙ incl) incl_coreflection)

variable {A M C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **The free family.** -/
theorem exists_free_family (hr : IsLeftTensored p r) (α : NDelta.{u} 1 ⟶ A)
    (hαi : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge p (α.app _ e))
    (G : nerve Bot.{u} ⊗ C ⟶ M) (hG : G ≫ r = fst _ _ ≫ nerveMap base ≫ α)
    (hGc : ∀ (e : (nerve Bot.{u}) _⦋1⦌) (x : C _⦋0⦌),
      IsCoCartesianEdge p ((nerveMap base.{u} ≫ α).app _ e) →
        IsCoCartesianEdge (r ≫ p) (G.app _ (e, C.σ 0 x))) :
    ∃ L : nerve Cyl.{u} ⊗ C ⟶ M,
      L ≫ r = fst _ _ ≫ nerveMap (Stage.proj _ _) ≫ α ∧ nerveMap incl ▷ C ≫ L = G ∧
      (∀ (a : Cyl.{u}) (x : C _⦋0⦌),
        IsCoCartesianEdge r (L.app _ ((nerve.edgeMk (counit.app a)).edge, C.σ 0 x)) ∧
          IsCoCartesianEdge (r ≫ p)
            (L.app _ ((nerve.edgeMk (counit.app a)).edge, C.σ 0 x))) ∧
      ∀ e, NDelta.IsLastVertexEdge e → ∀ x : C _⦋0⦌,
        IsCoCartesianEdge (r ≫ p) (L.app _ ((nerveMap (Stage.top _ _)).app _ e, C.σ 0 x)) := by
  have := hr.innerFibration
  have := hr.quasicategory_base
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  let π : nerve Cyl.{u} ⟶ A := nerveMap (Stage.proj _ _) ≫ α
  let a : nerve Cyl.{u} ⊗ C ⟶ M := nerveMap coreflection ▷ C ≫ G
  let η : Δ[1] ⊗ nerve Cyl.{u} ⟶ A := (β_ _ _).hom ≫ nerveHomotopy counit.{u} ≫ π
  let H : Δ[1] ⊗ (nerve Cyl.{u} ⊗ C) ⟶ A := Δ[1] ◁ fst _ _ ≫ η
  let i : nerve Bot.{u} ⊗ C ⟶ nerve Cyl.{u} ⊗ C := nerveMap incl ▷ C
  have hincl : nerveMap incl.{u} ≫ nerveMap coreflection = 𝟙 _ := by
    change nerveMap (incl ⋙ coreflection) = _
    rw [incl_coreflection]
    rfl
  have : Mono i := mono_of_mono_fac (h := 𝟙 (nerve Bot.{u} ⊗ C))
    (show nerveMap incl ▷ C ≫ nerveMap coreflection ▷ C = _ by
      rw [← comp_whiskerRight, hincl, id_whiskerRight])
  have hia : i ≫ a = G := by
    rw [← comp_whiskerRight_assoc, hincl, id_whiskerRight, Category.id_comp]
  have hη₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ η =
      nerveMap coreflection ≫ nerveMap base ≫ α := by
    rw [← Category.assoc, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (nerve Cyl.{u})) ≫ (β_ _ _).hom = ι₀ by ext d x <;> rfl,
      ι₀_nerveHomotopy_assoc]
    rfl
  have hH₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = a ≫ r := by
    rw [Category.assoc, hG, whiskerRight_fst_assoc, ← hη₀, lift_whiskerLeft_assoc, Category.id_comp,
      comp_lift_assoc, comp_const, Category.comp_id]
  have hg : (snd _ _ ≫ G) ≫ r = Δ[1] ◁ i ≫ H := by
    rw [Category.assoc, hG, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_fst,
      MonoidalCategory.whiskerLeft_comp_assoc]
    refine Eq.trans ?_ (congrArg (Δ[1] ◁ fst _ _ ≫ ·) ?_)
      (b := Δ[1] ◁ fst _ _ ≫ snd _ _ ≫ nerveMap base ≫ α)
    · rw [whiskerLeft_snd_assoc]
    · rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% incl_counit_homotopy,
        braiding_hom_fst_assoc]
      rfl
  -- the components
  have hη : ∀ (b : Cyl.{u}),
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm b)) ≫ η) =
        π.app _ ((nerve.edgeMk (counit.app b)).edge) := fun b => by
    rw [nerve.edgeMk_edge, ← component_nerveHomotopy counit b, ← SSet.yonedaEquiv_comp,
      Category.assoc]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ nerveHomotopy counit.{u} ≫ π) (by ext d x <;> rfl)
  have hηc : ∀ b : Cyl.{u}, IsCoCartesianEdge p
      (π.app _ ((nerve.edgeMk (counit.app b)).edge)) := fun b =>
    hαi _ (isInert_counit_app b)
  have hHk : ∀ (b : Cyl.{u}) (x : C _⦋0⦌),
      SSet.yonedaEquiv (lift (𝟙 Δ[1])
        (SSet.const ((nerveEquiv.symm b, x) : (nerve Cyl.{u} ⊗ C : SSet.{u}) _⦋0⦌)) ≫ H) =
        π.app _ ((nerve.edgeMk (counit.app b)).edge) := fun b x => by
    rw [← hη b, lift_whiskerLeft_assoc]
    exact congrArg (fun φ => SSet.yonedaEquiv (lift (𝟙 _) φ ≫ η)) (const_comp _ _)
  obtain ⟨l, hlr, hli, hl₀, hlc⟩ := exists_coCartesian_lift_homotopy_of_mono i a H (snd _ _ ≫ G)
    hH₀ hg (by rw [lift_snd_assoc, Category.id_comp, hia])
    (fun k => by
      rw [lift_snd_assoc, const_comp, SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_of_invStruct r
        ⟨(Edge.InvStruct.invStructId (G.app _ k)).ofEq rfl⟩)
    (fun k _ => by
      obtain ⟨b₀, x⟩ := k
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b₀
      obtain ⟨f, hf₁, hf₂, hf₃, -⟩ := hr.exists_isCoCartesianEdge_lift
        (a.app _ (nerveEquiv.symm b, x)) (π.app _ ((nerve.edgeMk (counit.app b)).edge)) (by
          rw [← hHk b x]
          refine (δ_one_component_swap H _).trans ?_
          exact congrArg (fun φ : nerve Cyl.{u} ⊗ C ⟶ A => φ.app _
            ((nerveEquiv.symm b, x) : (nerve Cyl.{u} ⊗ C : SSet.{u}) _⦋0⦌)) hH₀)
        (hηc b)
      exact ⟨f, hf₁, hf₃, hf₂.trans (hHk b x).symm⟩)
  let L : nerve Cyl.{u} ⊗ C ⟶ M := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l
  have hη₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ η = π := by
    rw [← Category.assoc, show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (nerve Cyl.{u})) ≫ (β_ _ _).hom = ι₁ by ext d x <;> rfl, ι₁_nerveHomotopy_assoc]
    rfl
  have hLr : L ≫ r = fst _ _ ≫ π := by
    rw [Category.assoc, hlr, ← hη₁, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
      comp_const, Category.comp_id]
  have hLi : i ≫ L = G := by
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) i =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Δ[1] ◁ i by simp,
      Category.assoc, hli, lift_snd_assoc, Category.id_comp]
  -- the two kinds of components
  have hcomp : ∀ (b : Cyl.{u}) (x : C _⦋0⦌), IsCoCartesianEdge (r ≫ p) (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const ((nerveEquiv.symm b, x) :
        (nerve Cyl.{u} ⊗ C : SSet.{u}) _⦋0⦌)) ≫ l)) := fun b x => by
    refine (hr.isCoCartesianEdge_iff _).2 ⟨hlc _, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hlr, hHk b x]
    exact hηc b
  -- squares of transports
  have hsq : ∀ (e : (nerve Cyl.{u}) _⦋1⦌) (x : C _⦋0⦌),
      IsCoCartesianEdge (r ≫ p) (a.app _ (e, C.σ 0 x)) →
        IsCoCartesianEdge (r ≫ p) (L.app _ (e, C.σ 0 x)) := fun e x he => by
    let k : Δ[1] ⟶ nerve Cyl.{u} ⊗ C := lift (SSet.yonedaEquiv.symm e) (SSet.const x)
    have hend : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
        Δ[1] ◁ k ≫ l = k ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ l := fun i => by
      rw [lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp, Category.comp_id]
    have h := isCoCartesianEdge_of_square (r := r ≫ p) hr.isCoCartesianFibration.1 (Δ[1] ◁ k ≫ l)
      (by rw [hend 0, hl₀, yonedaEquiv_lift_symm_const]; exact he)
      (fun i => by
        rw [lift_whiskerLeft_assoc, const_comp]
        generalize k.app _ (stdSimplex.obj₀Equiv.symm i) = k₀
        obtain ⟨b₀, y⟩ := k₀
        obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b₀
        exact hcomp b y)
    rw [hend 1, yonedaEquiv_lift_symm_const] at h
    exact h
  refine ⟨L, hLr, hLi, fun b x => ?_, fun e he x => ?_⟩
  · have h : IsCoCartesianEdge (r ≫ p) (L.app _ ((nerve.edgeMk (counit.app b)).edge, C.σ 0 x)) := by
      refine hsq _ x (hGc _ x (hαi _ ?_))
      change DeltaN.IsInert (base.map (coreflection.map (counit.app b))).unop
      rw [coreflection_map_counit]
      exact isInert_base_eqToHom _
    exact ⟨((hr.isCoCartesianEdge_iff _).1 h).1, h⟩
  · refine hsq _ x (hGc _ x (hαi _ ?_))
    obtain ⟨h₁, h₂⟩ := he
    change DeltaN.IsInert (incl.map (coreflection.map ((Stage.top _ _).map
      (ComposableArrows.hom e)))).1.unop
    rw [coreflection_map_top]
    exact isInert_addMarked _ h₁ h₂

end InfinityCat.SectionKan
