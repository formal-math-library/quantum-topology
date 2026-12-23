import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.SectionsTruncation
import Canon.Lemmas.InfinityCat.Stable.RelativeArrows
import Canon.Lemmas.InfinityCat.Stable.SuspensionUnique

/-!
# t-structures on coCartesian sections

Let `p` be a coCartesian fibration with t-structures on its stable fibres, and `u : K ⟶ S` a
diagram along whose edges the transports are exact and respect both parts.  If the coCartesian
sections over `u` are stable with exact values, the sections with connective values and those
with coconnective values form a t-structure on them.

## Main results

* `InfinityCat.isTStructure_fullSections`: the t-structure on coCartesian sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- Maps that preserve pushouts and zero objects preserve suspensions. -/
theorem isSuspension_map {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
    (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
    (hF₀ : ∀ v, IsZeroVertex C v → IsZeroVertex D (F.app _ v)) {x y : C _⦋0⦌}
    (h : IsSuspension C x y) : IsSuspension D (F.app _ x) (F.app _ y) := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  refine isSuspension_of_square (homOfVertex G ≫ F) (hF₀ _ h₀₁) (hF₀ _ h₁₀) ?_
  rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
  have := hF _ _ hpo
  rwa [Category.assoc] at this

section

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- Two edges into a final vertex have one class in the homotopy category. -/
theorem homMk_eq_of_isStronglyFinal [Quasicategory C] {x o : C _⦋0⦌} (ho : IsStronglyFinal o)
    (f g : Edge x o) : HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk g.toTruncated := by
  obtain ⟨τ⟩ := ho.nonempty_compStruct f (Edge.id o) g
  have h := HomotopyCategory.homMk_comp_homMk τ.toTruncated
  rw [Edge.toTruncated_id] at h
  erw [HomotopyCategory.homMk_id, Category.comp_id] at h
  exact h

/-- An arrow from a vertex of `P`, as a vertex over its end. -/
noncomputable def edgeOverObject (E : Δ[1] ⟶ C)
    (hE : E.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P) {y : C _⦋0⦌}
    (hy : E.app _ (stdSimplex.obj₀Equiv.symm 1) = y) :
    (overObjects (fullSubcomplex C P).ι y) _⦋0⦌ :=
  SSet.yonedaEquiv (overObjects.mk
    (SSet.const (⟨_, (vertex_mem_fullSubcomplex_iff _).2 hE⟩ :
      (fullSubcomplex C P : SSet.{u}) _⦋0⦌))
    (snd _ _ ≫ E)
    (by
      rw [ι₀_snd_assoc, const_comp]
      refine Eq.trans ?_ (const_comp _ _).symm
      rfl)
    (by rw [ι₁_snd_assoc, const_comp, hy]))

/-- The arrow of an arrow from `P` as a vertex over its end. -/
theorem homotopy_edgeOverObject (E : Δ[1] ⟶ C)
    (hE : E.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P) {y : C _⦋0⦌}
    (hy : E.app _ (stdSimplex.obj₀Equiv.symm 1) = y) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm (edgeOverObject E hE hy)) = E := by
  rw [edgeOverObject, Equiv.symm_apply_apply, overObjects.homotopy_mk, lift_snd_assoc,
    Category.id_comp]

/-- The start of an arrow from `P` as a vertex over its end. -/
theorem base_edgeOverObject (E : Δ[1] ⟶ C)
    (hE : E.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P) {y : C _⦋0⦌}
    (hy : E.app _ (stdSimplex.obj₀Equiv.symm 1) = y) :
    ((overObjects.base (fullSubcomplex C P).ι y).app _ (edgeOverObject E hE hy)).1 =
      E.app _ (stdSimplex.obj₀Equiv.symm 0) := by
  rw [edgeOverObject, ← SSet.yonedaEquiv_comp, overObjects.mk_base]
  exact (congrArg (fun ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map ψ.op _)
    (Subsingleton.elim _ (𝟙 _))).trans (C.map_id_apply _ _)

/-- Zero objects are connective. -/
theorem IsTStructure.zero_mem (h : IsTStructure C P Q) {o : C _⦋0⦌} (ho : IsZeroVertex C o) :
    o ∈ P := by
  have := h.isStableCategory.quasicategory
  obtain ⟨F, hF, hx, hP, q, hq, hs⟩ := h.exists_triangle o
  have hs' : IsSuspension C (squareCorner C F 0 0) (squareCorner C F 1 1) :=
    isSuspension_of_square (homOfVertex F) hF.1 ((congrArg (IsZeroVertex C) hx).mpr ho) hF.2
  have hw := h.connective_suspension hs' hP
  have hsub : Subsingleton (hoObj (squareCorner C F 1 1) ⟶ hoObj (squareCorner C F 1 1)) :=
    h.hom_subsingleton hw hq hs
  obtain ⟨a⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge (squareCorner C F 1 1)
  obtain ⟨b⟩ := ((isStronglyFinal_iff_isHomTerminal o).2 ho.2).nonempty_edge (squareCorner C F 1 1)
  refine h.connective_of_iso ⟨?_⟩ hw
  refine ⟨HomotopyCategory.homMk b.toTruncated, HomotopyCategory.homMk a.toTruncated,
    hsub.elim _ _, ?_⟩
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
  refine hc.symm.trans ?_
  rw [homMk_eq_of_isStronglyFinal ((isStronglyFinal_iff_isHomTerminal o).2 ho.2) c
    (Edge.id o), Edge.toTruncated_id]
  exact HomotopyCategory.homMk_id _

/-- An arrow from a zero object to a loop of a coconnective object is a coreflection. -/
theorem IsTStructure.isStronglyFinal_of_base_zero (h : IsTStructure C P Q) {y : C _⦋0⦌}
    (hy : ∃ q ∈ Q, IsSuspension C y q) (t : (overObjects (fullSubcomplex C P).ι y) _⦋0⦌)
    (ht : IsZeroVertex C ((overObjects.base (fullSubcomplex C P).ι y).app _ t).1) : IsStronglyFinal t := by
  have := h.isStableCategory.quasicategory
  intro n σ hσ
  let g := σ ≫ overObjects.base _ y
  obtain ⟨G, hG⟩ := (isStronglyFinal_iff_isHomTerminal _).2 ht.2 n
    (g ≫ (fullSubcomplex C P).ι) (congrArg (fun z => ((overObjects.base (fullSubcomplex C P).ι y).app _ z).1) hσ)
  have hGP : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, G.app _ b ∈ P := fun b => by
    have hb : b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by simp [boundary_obj_eq_univ]
    exact (congrArg (· ∈ P) (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C =>
      φ.app (op ⦋0⦌) ⟨b, hb⟩) hG)).mpr ((vertex_mem_fullSubcomplex_iff _).1 (g.app _ ⟨b, hb⟩).2)
  have := trivialFibrations_base_of_arrowsFill (P := P) (y := y)
    (fun v hv m => h.arrowsFill hv hy m) ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq σ ∂Δ[n + 1].ι (overObjects.base _ y)
      (Subcomplex.lift G (range_le_fullSubcomplex _ hGP)) := ⟨by
    rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, hG]
    exact (Category.assoc _ _ _).symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

end

variable {X S K : SSet.{u}} {p : X ⟶ S} {u : K ⟶ S} {C : Set (((ihom K).obj X) _⦋0⦌)}

variable (p u C) in
/-- The sections whose values at all vertices lie in `P`. -/
abbrev valueMembers [Quasicategory S] (P : Set (X _⦋0⦌)) :
    Set ((fullSections p u C : SSet.{u}) _⦋0⦌) :=
  {v | ∀ k, (fullSectionsValue p u C k).app _ v ∈ fibreMembers p P (u.app _ k)}

variable [Quasicategory X] [Quasicategory S] {P Q : Set (X _⦋0⦌)}

/-- Edges from connective sections to loops of coconnective ones have one class. -/
theorem homMk_eq_fullSections (hp : IsCoCartesianFibration p)
    (ht : ∀ k, IsTStructure (fibre p (u.app _ k) : SSet.{u}) (fibreMembers p P (u.app _ k))
      (fibreMembers p Q (u.app _ k)))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hst : IsStableCategory (fullSections p u C : SSet.{u}))
    (hV₀ : ∀ k v, IsZeroVertex (fullSections p u C : SSet.{u}) v →
      IsZeroVertex (fibre p (u.app _ k) : SSet.{u}) ((fullSectionsValue p u C k).app _ v))
    {x y : (fullSections p u C : SSet.{u}) _⦋0⦌} (hx : x ∈ valueMembers p u C P)
    (hy : ∀ k, ∃ q ∈ fibreMembers p Q (u.app _ k),
      IsSuspension (fibre p (u.app _ k) : SSet.{u}) ((fullSectionsValue p u C k).app _ y) q)
    (a b : Edge x y) :
    HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated := by
  have := hp.1
  have := hst.quasicategory
  let F : SSet.{u} := fullSections p u C
  let inc : F ⟶ (sections p u : SSet.{u}) := Subcomplex.homOfLE inf_le_left
  obtain ⟨o, ho⟩ := hst.exists_zero
  obtain ⟨ε⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge y
  have hmem : ∀ {z w : F _⦋0⦌} (c : Edge z w), (∀ k, (fullSectionsValue p u C k).app _ z ∈
      fibreMembers p P (u.app _ k)) →
      (SSet.yonedaEquiv.symm c.edge ≫ inc).app _ (stdSimplex.obj₀Equiv.symm 0) ∈
        sectionMembers p P u := fun {z w} c hz k => by
    rw [NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_app_zero]
    refine (congrArg (· ∈ P) ?_).mpr (hz k)
    exact (fullSectionsValue_app_val k z).symm
  have hend : ∀ {z : F _⦋0⦌} (c : Edge z y),
      (SSet.yonedaEquiv.symm c.edge ≫ inc).app _ (stdSimplex.obj₀Equiv.symm 1) = inc.app _ y :=
    fun c => by rw [NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_app_one]
  have ho' : ∀ k, (fullSectionsValue p u C k).app _ o ∈ fibreMembers p P (u.app _ k) :=
    fun k => (ht _).zero_mem (hV₀ k o ho)
  let e₀ := edgeOverObject (P := sectionMembers p P u) _ (hmem ε ho') (hend ε)
  have he₀ : IsStronglyFinal e₀ := hp.isStronglyFinal_sections_coreflection hP e₀ fun k => by
    let E : Δ[1] ⟶ (fibre p (u.app _ k) : SSet.{u}) :=
      SSet.yonedaEquiv.symm ε.edge ≫ fullSectionsValue p u C k
    have hE₀ : E.app _ (stdSimplex.obj₀Equiv.symm 0) = (fullSectionsValue p u C k).app _ o := by
      rw [NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_app_zero]
    have hE₁ : E.app _ (stdSimplex.obj₀Equiv.symm 1) = (fullSectionsValue p u C k).app _ y := by
      rw [NatTrans.comp_app_apply, Edge.yonedaEquiv_symm_app_one]
    let t := edgeOverObject (P := fibreMembers p P (u.app _ k)) E (hE₀.symm ▸ ho' k) hE₁
    refine ⟨_, _, t, (ht _).isStronglyFinal_of_base_zero (hy k) t ?_, ?_⟩
    · refine (congrArg (IsZeroVertex _) ?_).mpr (hV₀ k o ho)
      refine Eq.trans ?_ hE₀
      exact base_edgeOverObject _ _ _
    · rw [← Category.assoc _ _ (fibre p (u.app _ k)).ι, homotopy_edgeOverObject,
        fullSectionsValue_comp_ι, sectionArrow, ← MonoidalClosed.uncurry_natural_left]
      refine congrArg (fun φ => lift (SSet.const k) (𝟙 Δ[1]) ≫ MonoidalClosed.uncurry φ) ?_
      rw [← Category.assoc, homotopy_edgeOverObject, Category.assoc, Subcomplex.homOfLE_ι]
  -- every edge from a connective section factors through the zero one
  have key : ∀ c : Edge x y, ∃ f : Edge x o,
      HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
        HomotopyCategory.homMk c.toTruncated := fun c => by
    let tc := edgeOverObject (P := sectionMembers p P u) _ (hmem c hx) (hend c)
    obtain ⟨d⟩ := he₀.nonempty_edge tc
    let R : Δ[1] ⊗ Δ[1] ⟶ (sections p u : SSet.{u}) :=
      overObjects.homotopy (SSet.yonedaEquiv.symm d.edge)
    have hcol : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ R =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ overObjects.homotopy
          (SSet.yonedaEquiv.symm ((SSet.yonedaEquiv.symm d.edge).app _
            (stdSimplex.obj₀Equiv.symm i))) := fun i => by
      rw [yonedaEquiv_symm_eq_const ((SSet.yonedaEquiv.symm d.edge).app _ _), ← const_comp,
        overObjects.homotopy_comp, lift_whiskerRight_assoc, const_comp]
      congr 2
    have hc₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R =
        SSet.yonedaEquiv.symm c.edge ≫ inc := by
      rw [hcol, Edge.yonedaEquiv_symm_app_zero, homotopy_edgeOverObject]
    have hc₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ R =
        SSet.yonedaEquiv.symm ε.edge ≫ inc := by
      rw [hcol, Edge.yonedaEquiv_symm_app_one, homotopy_edgeOverObject]
    have hv : ∀ i j : Fin 2, R.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ R).app _
          (stdSimplex.obj₀Equiv.symm j) := fun i j =>
      congrArg (R.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
    have hle : Subcomplex.range (R ≫ (sections p u).ι) ≤ fullSections p u C := by
      refine le_inf ?_ (range_le_fullSubcomplex _ fun w => ?_)
      · rintro n _ ⟨w, rfl⟩
        exact (R.app n w).2
      · obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective w.1
        obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective w.2
        obtain rfl : w = (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :=
          Prod.ext hi.symm hj.symm
        change (R.app _ _).1 ∈ C
        rw [hv]
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) i
        · rw [hc₀]
          exact (vertex_mem_fullSubcomplex_iff _).1
            ((SSet.yonedaEquiv.symm c.edge).app _ (stdSimplex.obj₀Equiv.symm j)).2.2
        · rw [hc₁]
          exact (vertex_mem_fullSubcomplex_iff _).1
            ((SSet.yonedaEquiv.symm ε.edge).app _ (stdSimplex.obj₀Equiv.symm j)).2.2
    let R' : Δ[1] ⊗ Δ[1] ⟶ F := Subcomplex.lift _ hle
    have : Mono inc := mono_of_mono_fac (Subcomplex.homOfLE_ι _)
    have hR' : R' ≫ inc = R := by
      rw [← cancel_mono (sections p u).ι, Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    have hl : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R' =
        SSet.yonedaEquiv.symm c.edge := by
      rw [← cancel_mono inc, Category.assoc, hR', hc₀]
    have hr : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ R' =
        SSet.yonedaEquiv.symm ε.edge := by
      rw [← cancel_mono inc, Category.assoc, hR', hc₁]
    have hb : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R' = SSet.const y := by
      rw [← cancel_mono inc, Category.assoc, hR', const_comp]
      exact overObjects.ι₁_homotopy _
    have hR : ∀ (i j : Fin 2) (E : Δ[1] ⟶ F),
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ R' = E →
          R'.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
            E.app _ (stdSimplex.obj₀Equiv.symm j) := fun i j E hE => by
      rw [← hE]
      exact congrArg (R'.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
    let top : Edge x o := Edge.mk
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R'))
      (by
        rw [δ_yonedaEquiv_eq_app]
        refine Eq.trans ?_ ((hR 0 0 _ hl).trans (Edge.yonedaEquiv_symm_app_zero _))
        exact congrArg (R'.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))
      (by
        rw [δ_yonedaEquiv_eq_app]
        refine Eq.trans ?_ ((hR 1 0 _ hr).trans (Edge.yonedaEquiv_symm_app_zero _))
        exact congrArg (R'.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))
    let D : Edge x y := Edge.mk (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ R'))
      (by
        rw [δ_yonedaEquiv_eq_app]
        exact (hR 0 0 _ hl).trans (Edge.yonedaEquiv_symm_app_zero _))
      (by
        rw [δ_yonedaEquiv_eq_app]
        exact (hR 1 1 _ hr).trans (Edge.yonedaEquiv_symm_app_one _))
    obtain ⟨h₁, h₂⟩ := SSet.homMk_square R' top ε c (Edge.id y) D rfl
      (by rw [hr, Equiv.apply_symm_apply]) (by rw [hl, Equiv.apply_symm_apply])
      (by
        rw [hb, Edge.id_edge]
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => F.map r.op y) (Subsingleton.elim _ _)) rfl
    refine ⟨top, h₁.trans (h₂.symm.trans ?_)⟩
    rw [Edge.toTruncated_id]
    erw [HomotopyCategory.homMk_id, Category.comp_id]
  obtain ⟨f, hf⟩ := key a
  obtain ⟨g, hg⟩ := key b
  rw [← hf, ← hg, homMk_eq_of_isStronglyFinal ((isStronglyFinal_iff_isHomTerminal o).2 ho.2) f g]

/-- **The t-structure on coCartesian sections.** -/
theorem isTStructure_fullSections (hp : IsCoCartesianFibration p)
    (ht : ∀ k, IsTStructure (fibre p (u.app _ k) : SSet.{u}) (fibreMembers p P (u.app _ k))
      (fibreMembers p Q (u.app _ k)))
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (hQ : ∀ (e : X _⦋1⦌) (a : K _⦋1⦌), IsCoCartesianEdge p e → p.app _ e = u.app _ a →
      X.δ 1 e ∈ Q → X.δ 0 e ∈ Q)
    (hF : ∀ {k l : K _⦋0⦌} (a : Edge k l), ∃ F, IsAssociatedFunctor p (a.map u) F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧ ∀ v,
      IsZeroVertex (fibre p (u.app _ k) : SSet.{u}) v →
        IsZeroVertex (fibre p (u.app _ l) : SSet.{u}) (F.app _ v))
    (hC : ∀ v ∈ (sections p u).obj (op ⦋0⦌), (v ∈ C ↔
      ∀ e, IsCoCartesianEdge p (((homVertexEquiv K X).symm v).app _ e)))
    (hst : IsStableCategory (fullSections p u C : SSet.{u}))
    (hV : ∀ k, PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (fullSectionsValue p u C k))
    (hV₀ : ∀ k v, IsZeroVertex (fullSections p u C : SSet.{u}) v →
      IsZeroVertex (fibre p (u.app _ k) : SSet.{u}) ((fullSectionsValue p u C k).app _ v)) :
    IsTStructure (fullSections p u C : SSet.{u}) (valueMembers p u C P) (valueMembers p u C Q) := by
  have := hp.1
  have := hst.quasicategory
  have := fun k => (ht k).isStableCategory.quasicategory
  have hiso : ∀ {x y : (fullSections p u C : SSet.{u}) _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) →
      ∀ k, Nonempty (hoObj ((fullSectionsValue p u C k).app _ x) ≅
        hoObj ((fullSectionsValue p u C k).app _ y)) := fun {x y} ⟨i⟩ k => by
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
    have : IsIso (HomotopyCategory.homMk (e.map (fullSectionsValue p u C k)).toTruncated) :=
      isIso_homMk_of_invStruct (I.map _)
    exact ⟨@asIso _ _ _ _ _ this⟩
  refine ⟨hst, fun i hx k => (ht _).connective_of_iso (hiso i k) (hx k),
    fun i hx k => (ht _).coconnective_of_iso (hiso i k) (hx k),
    fun hs hx k => (ht _).connective_suspension (isSuspension_map (hV k) (hV₀ k) hs) (hx k),
    fun hs hy k => (ht _).coconnective_loop (isSuspension_map (hV k) (hV₀ k) hs) (hy k),
    fun {x y y'} hx hy hs => ⟨fun f g => ?_⟩, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
    exact homMk_eq_fullSections hp ht hP hst hV₀ hx
      (fun k => ⟨_, hy k, isSuspension_map (hV k) (hV₀ k) hs⟩) a b
  obtain ⟨ε, hε₁, hε⟩ := exists_truncation_section hp ht hP hQ hF hC x
  let g : Edge (ε.app _ (stdSimplex.obj₀Equiv.symm 0)) x := Edge.mk (SSet.yonedaEquiv ε)
    (δ_yonedaEquiv_eq_app ε 1) ((δ_yonedaEquiv_eq_app ε 0).trans hε₁)
  obtain ⟨z, hg, h₀₁, hpo⟩ := exists_nullPushout hst g
  have htop : squareTop z 0 = ε := by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ hg)
    rw [squareTop, SSet.yonedaEquiv_comp]
    exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have h₁₀ : z.app _ (unitSquareVertex 1 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg ((fullSections p u C : SSet.{u}).δ 0) hg).trans g.tgt_eq)
  have h₀₀ : z.app _ (unitSquareVertex 0 0) = ε.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
      ((congrArg ((fullSections p u C : SSet.{u}).δ 1) hg).trans g.src_eq)
  refine ⟨diagramVertex z, ⟨?_, ?_⟩, ?_, fun k => ?_, ?_⟩
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
    exact h₀₁
  · rw [homOfVertex_diagramVertex_eq]
    exact hpo
  · rw [squareCorner, homOfVertex_diagramVertex_eq, h₁₀]
  · obtain ⟨w, hw, -, -, hwP, -⟩ := hε k
    rw [squareCorner, homOfVertex_diagramVertex_eq, h₀₀]
    refine (congrArg (· ∈ fibreMembers p P (u.app _ k)) ?_).mpr hwP
    refine (congrArg (fun φ : Δ[1] ⟶ (fibre p (u.app _ k) : SSet.{u}) =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hw).symm.trans ?_
    exact congrArg (w.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))
  rw [squareCorner, homOfVertex_diagramVertex_eq]
  obtain ⟨y, hy⟩ := exists_isSuspension hst (z.app _ (unitSquareVertex 1 1))
  refine ⟨y, fun k => ?_, hy⟩
  obtain ⟨w, hw, hw₀₁, hwpo, -, q, hq, hwq⟩ := hε k
  have hpok : IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ fullSectionsValue p u C k))
      ((unitSquareTriangle 1 0).map (z ≫ fullSectionsValue p u C k)) := by
    rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
    have := hV k _ _ hpo
    rwa [Category.assoc] at this
  obtain ⟨i⟩ := nonempty_iso_corner_of_squareTop_eq (z := w)
    (z' := z ≫ fullSectionsValue p u C k)
    (hw.trans (by rw [← htop]; exact Category.assoc _ _ _)) hw₀₁ (hV₀ k _ h₀₁) hwpo hpok
  obtain ⟨q', hq', hs'⟩ := exists_isSuspension_of_iso (ht _).coconnective_of_iso i hwq hq
  exact (ht _).coconnective_of_iso (nonempty_iso_of_isSuspension hs'
    (isSuspension_map (hV k) (hV₀ k) hy)) hq'

end InfinityCat
