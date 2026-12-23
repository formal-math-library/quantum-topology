import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.Descent.RightPasting
import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Terminal arrows at the values of the sections

Let `p` be a coCartesian fibration over the augmented simplex category whose squares of bottom
cofaces are right adjointable and `d` a coCartesian section over the simplex category.  The
coCartesian sections over the augmented category are a model of the fibre over `[-1]`, and those
over the orders with a marked greatest element of the fibre over `[0]`.  So the arrows from their
values into those of `d` have final vertices, and final ones are pushed along the last cofaces to
final ones (Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_isStronglyFinal_augmentedEval`: final arrows exist.
* `InfinityCat.isStronglyFinal_lastShiftEval_of_push`: pushed final arrows are final.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open LastCoface (add forget homotopy)

section Edge

variable {A K X S : SSet.{u}} {k k' : K _⦋0⦌}

/-- The cylinder of a family along an edge of its parameters. -/
noncomputable abbrev evalEdgeCylinder (ev : A ⊗ K ⟶ X) (ε : Edge k k') : Δ[1] ⊗ A ⟶ X :=
  lift (snd _ _) (fst _ _ ≫ SSet.yonedaEquiv.symm ε.edge) ≫ ev

theorem endIncl_zero_evalEdgeCylinder (ev : A ⊗ K ⟶ X) (ε : Edge k k') :
    endIncl 0 A ≫ evalEdgeCylinder ev ε = lift (𝟙 A) (SSet.const k) ≫ ev := by
  rw [← Category.assoc]
  refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  simp only [Category.assoc, lift_snd, lift_fst_assoc, const_comp]
  exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans ε.src_eq)

theorem endIncl_one_evalEdgeCylinder (ev : A ⊗ K ⟶ X) (ε : Edge k k') :
    endIncl 1 A ≫ evalEdgeCylinder ev ε = lift (𝟙 A) (SSet.const k') ≫ ev := by
  rw [← Category.assoc]
  refine congrArg (· ≫ ev) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  simp only [Category.assoc, lift_snd, lift_fst_assoc, const_comp]
  exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans ε.tgt_eq)

theorem evalEdgeCylinder_comp {p : X ⟶ S} {γ : K ⟶ S} {ev : A ⊗ K ⟶ X} (hev : ev ≫ p = snd _ _ ≫ γ)
    (ε : Edge k k') {s : S _⦋1⦌} (hs : γ.app _ ε.edge = s) :
    evalEdgeCylinder ev ε ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm s := by
  rw [Category.assoc, hev, lift_snd_assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, hs]

theorem cylinderEdge_evalEdgeCylinder (ev : A ⊗ K ⟶ X) (ε : Edge k k') (a : A _⦋0⦌) :
    cylinderEdge (evalEdgeCylinder ev ε) a = ev.app _ (A.σ 0 a, ε.edge) := by
  rw [cylinderEdge, comp_lift_assoc, lift_snd, lift_fst_assoc, Category.id_comp,
    SSet.yonedaEquiv_comp]
  refine congrArg (fun z => ev.app _ z) (Prod.ext ?_ ?_)
  · exact const_app_edge a (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  · exact Equiv.apply_symm_apply SSet.yonedaEquiv ε.edge

end Edge

variable {X : SSet.{u}} {p : X ⟶ nerve AugDelta.{u}}

theorem augmentedEval_eq_endIncl (n : ℕ) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))) ≫
        augmentedEval p =
      endIncl 1 _ ≫ evalEdgeCylinder (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]))
        (nerve.edgeMk (AugDelta.fromPoint n)) := by
  refine Eq.trans ?_ (endIncl_one_evalEdgeCylinder _ _).symm
  rw [augmentedEval, ← Category.assoc, lift_whiskerLeft]
  exact congrArg (fun z => lift (𝟙 _) z ≫ _)
    ((const_comp _ _).trans (congrArg SSet.const (nerveMap_app_mk₀ ..)))

theorem lastShiftEval_eq_endIncl (n : ℕ) :
    lift (𝟙 _) (SSet.const (add.app _
        (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory)))) ≫ lastShiftEval p =
      endIncl 1 _ ≫ evalEdgeCylinder (lastShiftEval p) (nerve.edgeMk (LastCoface.toAdd n)) := by
  refine Eq.trans ?_ (endIncl_one_evalEdgeCylinder _ _).symm
  exact congrArg (fun z => lift (𝟙 _) (SSet.const z) ≫ _) (LastCoface.add_app_mk n)

variable [InnerFibration p] (hp : IsCoCartesianFibration p)
  (h : ∀ ⦃m n : AugDelta.{u}⦄ (α : m ⟶ n),
    IsRightAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
      (AugDelta.bottomCoface n))
include hp h

/-- **Final arrows exist** at every value of a section over the simplex category. -/
theorem exists_isStronglyFinal_augmentedEval {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X}
    (hd : d ≫ p = AugDelta.inclusion) (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌) :
    ∃ w : (vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
      (SSet.const (d.app _ i) : Δ[0] ⟶ X)) _⦋0⦌, IsStronglyFinal w := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective i
  induction n with | _ n
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  obtain ⟨t, R, ⟨adj⟩⟩ := AugDelta.exists_rightAdjoint_fromPoint h hp n
  have key : ∀ (G : (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) ⟶ X)
      {c : X _⦋0⦌},
      G = endIncl 1 _ ≫ evalEdgeCylinder (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]))
        (nerve.edgeMk (AugDelta.fromPoint n)) → p.app _ c = nerveEquiv.symm (AugDelta.ofLen n) →
      ∃ w : (vertArrows p G (SSet.const c : Δ[0] ⟶ X)) _⦋0⦌, IsStronglyFinal w := by
    rintro G c rfl hc
    exact vertArrows.exists_isStronglyFinal (B := (augmentedSections p).obj) hp t adj
      (evalEdgeCylinder_comp sectionsEval_fst_comp _ rfl)
      (fun b => (congrArg (IsCoCartesianEdge p) (cylinderEdge_evalEdgeCylinder _ _ b)).mpr
        (isCoCartesianEdge_sectionsEval b _))
      (evalPoint_ι.trans (endIncl_zero_evalEdgeCylinder _ _).symm) (isEquivalence_evalPoint p hp) hc
  exact key _ (augmentedEval_eq_endIncl n)
    ((congrArg (fun φ => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))) hd).trans
      (nerveMap_app_mk₀ ..))

/-- Pushed final arrows are final: the families as ends of cylinders. -/
theorem isStronglyFinal_push_aux {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X}
    (hd : d ≫ p = AugDelta.inclusion) (hdc : ∀ f, IsCoCartesianEdge p (d.app _ f)) (n : ℕ)
    (G : (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) ⟶ X)
    (hG : endIncl 1 _ ≫ evalEdgeCylinder (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]))
      (nerve.edgeMk (AugDelta.fromPoint n)) = G)
    (G' : (lastShiftSections p : SSet.{u}) ⟶ X)
    (hG' : endIncl 1 _ ≫ evalEdgeCylinder (lastShiftEval p)
      (nerve.edgeMk (LastCoface.toAdd n)) = G')
    (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p G (SSet.const (d.app _
      (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))) : Δ[0] ⟶ X))
    (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X)
    (hw : IsStronglyFinal (w.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hL₀ : endIncl 0 _ ≫ L = vertArrows.arrow w)
    (hLs : (Δ[1] : SSet.{u}) ◁ endIncl 0 _ ≫ L = pushSource (augmentedEval p) homotopy
      (w ≫ vertArrows.π₀ _ _ _)
      (SSet.const (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))))
    (hLt : (Δ[1] : SSet.{u}) ◁ endIncl 1 _ ≫ L = pushTarget d homotopy
      (SSet.const (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory))))
    (w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p G' (SSet.const ((forget ≫ d).app _ (add.app _
      (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌ : AsSmall.{u} SimplexCategory)))) : Δ[0] ⟶ X))
    (hw'₀ : w' ≫ vertArrows.π₀ _ _ _ = (w ≫ vertArrows.π₀ _ _ _) ≫ toLastShiftSections p)
    (hw'a : vertArrows.arrow w' = endIncl 1 _ ≫ L) :
    IsStronglyFinal (w'.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  subst hG hG'
  let i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj ⦋n⦌)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (lastShiftSections p : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  let E := sectionsEval p (fst (nerve AugDelta.{u}) Δ[0])
  let a₀ : (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) _⦋0⦌ :=
    (w ≫ vertArrows.π₀ _ _ _).app _ pt
  -- the values of the section of the given object
  let g₀ : nerve AugDelta.{u} ⟶ X := lift (SSet.const a₀) (𝟙 _) ≫ E
  obtain ⟨hg₀, hg₀c⟩ := lift_const_sectionsEval (p := p) (F := 𝟙 (nerve AugDelta.{u}))
    (g := fst _ _) (Category.comp_id _).symm a₀
  have hg₀e : ∀ f : (nerve AugDelta.{u}) _⦋1⦌, g₀.app _ f = E.app _
      ((coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}).σ 0 a₀, f) := fun f =>
    congrArg (fun z => E.app _ (z, f)) (const_app_one (A := nerve AugDelta.{u}) a₀ f)
  let ed : ∀ {x y : AugDelta.{u}} (f : x ⟶ y), Edge (g₀.app _ (nerveEquiv.symm x))
      (g₀.app _ (nerveEquiv.symm y)) := fun f => (nerve.edgeMk f).map g₀
  have hcomp : ∀ {x y z : AugDelta.{u}} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z), f ≫ g = k →
      HomotopyCategory.homMk (ed f).toTruncated ≫ HomotopyCategory.homMk (ed g).toTruncated =
        HomotopyCategory.homMk (ed k).toTruncated := fun f g k hk => by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f g k).2 hk
    exact HomotopyCategory.homMk_comp_homMk (s.map g₀).toTruncated
  let e := evalEdgeCylinder E (nerve.edgeMk (AugDelta.fromPoint.{u} n))
  let e' := evalEdgeCylinder (lastShiftEval p) (nerve.edgeMk (LastCoface.toAdd.{u} n))
  let η := w.app _ pt
  let η' := w'.app _ pt
  have ha₀' : (vertArrows.π₀ _ _ _).app _ η' = (toLastShiftSections p).app _ a₀ :=
    congrArg (fun φ => φ.app _ pt) hw'₀
  let φ := ed (AugDelta.fromPoint n)
  let φ' := ed (AugDelta.toLast n)
  let χa := ed (AugDelta.fromPoint 0)
  let χb := ed (AugDelta.ofHom.{u} (SimplexCategory.δ (Fin.last (n + 1))))
  have hφ : φ.edge = cylinderEdge e a₀ :=
    (hg₀e _).trans (cylinderEdge_evalEdgeCylinder E _ a₀).symm
  have hφ' : φ'.edge = cylinderEdge e' ((toLastShiftSections p).app _ a₀) := by
    refine Eq.trans ?_ (cylinderEdge_evalEdgeCylinder _ _ _).symm
    refine (hg₀e _).trans (Eq.trans ?_ (congrArg (fun z => (lastShiftEval p).app _ (z, _))
      (SSet.σ_naturality_apply (toLastShiftSections p) 0 a₀)))
    refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌)
      ((coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}).σ 0 a₀,
        (nerve.edgeMk (LastCoface.toAdd.{u} n)).edge)) toLastShiftSections_eval).symm
    exact congrArg (fun z => E.app _ (_, z)) (LastCoface.inclusion_toAdd n).symm
  let k := (vertArrows.arrowEdgeTo η).ofEq
    (((δ_zero_cylinderEdge e a₀).symm.trans (congrArg (X.δ 0) hφ.symm)).trans φ.tgt_eq) rfl
  let k' := (vertArrows.arrowEdgeTo η').ofEq
    ((congrArg ((endIncl 1 _ ≫ e').app _) ha₀').trans
      (((δ_zero_cylinderEdge e' _).symm.trans (congrArg (X.δ 0) hφ'.symm)).trans φ'.tgt_eq)) rfl
  let χc : Edge (d.app _ i) ((forget ≫ d).app _ (add.app _ i)) :=
    Edge.mk (cylinderEdge (homotopy ≫ d) i)
      (by rw [δ_one_cylinderEdge, reassoc_of% LastCoface.endIncl_zero_homotopy])
      (by
        rw [δ_zero_cylinderEdge, reassoc_of% LastCoface.endIncl_one_homotopy]
        rfl)
  have hcy : χb.edge = cylinderEdge (pushSource (augmentedEval p) homotopy
      (w ≫ vertArrows.π₀ _ _ _) (SSet.const i)) pt := by
    refine (hg₀e _).trans ?_
    rw [pushSource, cylinderEdge_comp]
    have hp₁ : cylinderEdge (lift (snd _ _ ≫ w ≫ vertArrows.π₀ _ _ _)
        ((Δ[1] : SSet.{u}) ◁ SSet.const i ≫ homotopy)) pt =
        ((coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}).σ 0 a₀,
          cylinderEdge ((Δ[1] : SSet.{u}) ◁ SSet.const i ≫ homotopy) pt) :=
      Prod.ext (cylinderEdge_snd (w ≫ vertArrows.π₀ _ _ _) pt) rfl
    refine Eq.trans ?_ (congrArg (fun z => (augmentedEval p).app _ z) hp₁).symm
    refine congrArg (fun z => E.app _ (_, z)) ?_
    refine (inclusion_cylinderEdge_homotopy n).symm.trans (congrArg (AugDelta.inclusion.app _) ?_)
    exact congrArg SSet.yonedaEquiv (by
      rw [← Category.assoc, lift_whiskerLeft, const_comp]
      exact congrArg (fun z => lift (𝟙 _) (SSet.const z) ≫ _) (const_app_vertex i pt).symm)
  have hcy' : χc.edge = cylinderEdge (pushTarget d homotopy (SSet.const i)) pt := by
    change cylinderEdge (homotopy ≫ d) i = _
    rw [pushTarget, cylinderEdge, cylinderEdge, lift_whiskerLeft_assoc, const_comp]
    exact congrArg (fun z => SSet.yonedaEquiv (lift (𝟙 _) (SSet.const z) ≫ _))
      (const_app_vertex i pt).symm
  -- the pushed square, at the point
  let K : Δ[1] ⊗ Δ[1] ⟶ X := (Δ[1] : SSet.{u}) ◁ lift (𝟙 _) (SSet.const pt) ≫ L
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun ε => stdSimplex.obj₀Equiv.symm ε
  let q : Edge (v 0) (v 1) := (edgeOfHom (𝟙 (Δ[1] : SSet.{u}))).ofEq rfl rfl
  have happ : ∀ {Y : SSet.{u}} (ψ : (Δ[1] : SSet.{u}) ⟶ Y),
      ψ.app _ q.edge = SSet.yonedaEquiv ψ := fun ψ => by
    rw [show q.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from rfl, ← SSet.yonedaEquiv_comp,
      Category.id_comp]
  have hfst : ∀ ε, ((pairEdge q (Edge.id (v ε))).map K).edge =
      cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl ε (Δ[0] : SSet.{u}) ≫ L) pt := fun ε => by
    rw [cylinderEdge, show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const pt) ≫
        (Δ[1] : SSet.{u}) ◁ endIncl ε (Δ[0] : SSet.{u}) ≫ L =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (v ε)) ≫ K by
      simp only [K, ← Category.assoc]
      refine congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [v])
        (stdSimplex.isTerminalObj₀.hom_ext _ _), ← happ]
    exact congrArg (fun z => K.app _ (q.edge, z))
      ((SSet.const_app_one_eq_σ (v ε) q.edge).trans (Edge.id_edge _).symm).symm
  have hsnd : ∀ ε, ((pairEdge (Edge.id (v ε)) q).map K).edge =
      cylinderEdge (endIncl ε _ ≫ L) pt := fun ε => by
    rw [cylinderEdge, show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const pt) ≫ endIncl ε _ ≫ L =
        lift (SSet.const (v ε)) (𝟙 (Δ[1] : SSet.{u})) ≫ K by
      simp only [K, ← Category.assoc]
      refine congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp [v]) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _), ← happ]
    exact congrArg (fun z => K.app _ (z, q.edge))
      ((SSet.const_app_one_eq_σ (v ε) q.edge).trans (Edge.id_edge _).symm).symm
  have harr : ∀ {A₀ : SSet.{u}} {G : A₀ ⟶ X} {c : X _⦋0⦌}
      (m : (Δ[0] : SSet.{u}) ⟶ vertArrows p G (SSet.const c : Δ[0] ⟶ X)),
      (vertArrows.arrowEdgeTo (m.app _ pt)).edge = cylinderEdge (vertArrows.arrow m) pt :=
    fun m => congrArg (fun z => cylinderEdge (vertArrows.arrow z) pt)
      (SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (congrArg (m.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))))
  have hsq : HomotopyCategory.homMk χb.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated =
      HomotopyCategory.homMk k.toTruncated ≫ HomotopyCategory.homMk χc.toTruncated :=
    HoCat.square_congr (homMk_square K q q)
      ((hfst 0).trans ((congrArg (cylinderEdge · pt) hLs).trans hcy.symm))
      ((hsnd 1).trans ((congrArg (cylinderEdge · pt) hw'a.symm).trans (harr w').symm))
      ((hsnd 0).trans ((congrArg (cylinderEdge · pt) hL₀).trans (harr w).symm))
      ((hfst 1).trans ((congrArg (cylinderEdge · pt) hLt).trans hcy'.symm))
  obtain ⟨t, R, ⟨adj⟩⟩ := AugDelta.exists_rightAdjoint_fromPoint h hp n
  obtain ⟨t', R', ⟨adj'⟩⟩ := AugDelta.exists_rightAdjoint_toLast h hp n
  refine vertArrows.isStronglyFinal_of_preservesCartesianAlong (η := η)
    (B := (augmentedSections p).obj) (B' := (lastShiftSections p : SSet.{u})) hp
    (AugDelta.preservesCartesianAlong_fromPoint h hp n) t adj t' adj'
    (evalEdgeCylinder_comp sectionsEval_fst_comp _ rfl)
    (fun b => (congrArg (IsCoCartesianEdge p) (cylinderEdge_evalEdgeCylinder _ _ b)).mpr
      (isCoCartesianEdge_sectionsEval b _))
    (evalPoint_ι.trans (endIncl_zero_evalEdgeCylinder _ _).symm) (isEquivalence_evalPoint p hp)
    (evalEdgeCylinder_comp lastShiftEval_comp _ (LastCoface.inclusion_toAdd n))
    (fun b => (congrArg (IsCoCartesianEdge p) (cylinderEdge_evalEdgeCylinder _ _ b)).mpr
      (isCoCartesianEdge_sectionsEval b _))
    (e₀' := evalBase p) (evalBase_ι.trans (endIncl_zero_evalEdgeCylinder _ _).symm)
    (isEquivalence_evalBase hp)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) i) hd).trans (nerveMap_app_mk₀ ..))
    hw η' φ k φ' k' hφ rfl (hφ'.trans (congrArg (cylinderEdge e') ha₀').symm) rfl χa χc
    (hg₀c _) (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk (AugDelta.fromPoint.{u} 0)).edge) hg₀)
      ?_ ?_ ?_
  · change IsCoCartesianEdge p (cylinderEdge (homotopy ≫ d) i)
    rw [cylinderEdge_comp]
    exact hdc _
  · change p.app _ (cylinderEdge (homotopy ≫ d) i) = _
    rw [← cylinderEdge_comp, Category.assoc, hd, cylinderEdge_comp]
    exact inclusion_cylinderEdge_homotopy n
  · rw [Category.assoc, ← hsq, ← Category.assoc, ← Category.assoc,
      hcomp (AugDelta.fromPoint 0) (AugDelta.toLast n) (AugDelta.fromPoint (n + 1))
        (AugDelta.point_hom_ext _ _),
      hcomp (AugDelta.fromPoint n) _ (AugDelta.fromPoint (n + 1)) (AugDelta.point_hom_ext _ _)]


/-- **Pushed final arrows are final.** -/
theorem isStronglyFinal_lastShiftEval_of_push {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X}
    (hd : d ≫ p = AugDelta.inclusion) (hdc : ∀ f, IsCoCartesianEdge p (d.app _ f))
    (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
    (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)
      (SSet.const (d.app _ i) : Δ[0] ⟶ X)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X)
    (hw : IsStronglyFinal (w.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hL : IsPushSquare p AugDelta.inclusion (augmentedEval p) d homotopy
      (w ≫ vertArrows.π₀ _ _ _) (SSet.const i) (vertArrows.arrow w) L)
    (w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
      (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p)
      (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X))
    (hw'₀ : w' ≫ vertArrows.π₀ _ _ _ = (w ≫ vertArrows.π₀ _ _ _) ≫ toLastShiftSections p)
    (hw'a : vertArrows.arrow w' = endIncl 1 _ ≫ L) :
    IsStronglyFinal (w'.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective i
  induction n with | _ n
  obtain ⟨hL₀, hLs, hLt, -⟩ := hL
  exact isStronglyFinal_push_aux hp h hd hdc n _ (augmentedEval_eq_endIncl n).symm _
    (lastShiftEval_eq_endIncl n).symm w L hw hL₀ hLs hLt w' hw'₀ hw'a

end InfinityCat
