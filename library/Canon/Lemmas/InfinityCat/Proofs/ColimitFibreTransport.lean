import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.KanExtension.ColimitRetract
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransportNerve
import Canon.Lemmas.InfinityCat.Proofs.ColimitConeCocone

/-!
# Colimit cones relative to a fibration, moved to the fibre over the apex

A colimit cone over a coCartesian fibration over a nerve moves along coCartesian edges to the
fibre over its apex.  Restricted along a cofinal map for whose diagrams the fibre has colimits it
becomes a colimit cocone there, whose vertex may be any object with an invertible edge from the
apex.

## Main results

* `InfinityCat.NerveCone.exists_colimitCocone_of_isColimitOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K J D : Type u} [Category.{0} K] [Category.{0} J] [Category.{0} D]

/-- The cylinder starts at the diagram. -/
theorem ι₀_cylinder : ι₀ ≫ cylinder K = nerveMap (Join.inclLeft K (Fin 1)) := by
  ext ⟨⟨d⟩⟩ σ
  exact congrArg (fun Φ : K × Fin 1 ⥤ Join K (Fin 1) ↦
    (σ.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : nerve K ⟶ Δ[0]).app _ σ))).toFunctor ⋙ Φ :
        ComposableArrows _ d)) (zeroSect_topIncl_foldFirst (K := K) (r := 0))

variable {C : SSet.{u}} {q : C ⟶ nerve D}

/-- The ends of a component. -/
theorem δ_component {Z : SSet.{u}} (H : Δ[1] ⊗ Z ⟶ C) (z : Z _⦋0⦌) (ε : Fin 2) :
    C.δ ε.rev (component H z) = (atEnd ε H).app _ z := by
  refine (NatTrans.naturality_apply (lift (𝟙 Δ[1]) (SSet.const z) ≫ H) _ _).symm.trans
    (congrArg (H.app _) (Prod.ext ?_ ?_))
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ ?_)))
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    fin_cases ε <;> rfl
  · change Z.map _ z = z
    exact (congrArg (fun θ ↦ Z.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (Z.map_id_apply _ z)

/-- **A colimit cone over a coCartesian fibration moves to the fibre over its apex**: a
coCartesian homotopy takes it to a cone of the fibre whose cocone is a colimit cocone, and is
invertible at the apex. -/
theorem exists_fibreCone_of_isColimitOver (hp : IsCoCartesianFibration q)
    (γ : Join K (Fin 1) ⥤ D) {s : (nerve D) _⦋0⦌} (hγ : nerveEquiv.symm (γ.obj (.right 0)) = s)
    (hcolim : HasColimitsOfShape (nerve J) (fibre q s : SSet.{u}))
    (w : J ⥤ K) (hw : SSet.IsCofinal (nerveMap w))
    (Fc : nerve (Join K (Fin 1)) ⟶ C) (hFq : Fc ≫ q = nerveMap γ) (hcol : IsColimitOver q Fc)
    (x : (fibre q s : SSet.{u}) _⦋0⦌) (hx : x.1 = Fc.app _ (rightVertex K 0 0)) :
    ∃ (H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ C)
      (F : nerve (Join K (Fin 1)) ⟶ (fibre q s : SSet.{u}))
      (e : Edge x (F.app _ (rightVertex K 0 0))) (_ : e.InvStruct),
      H ≫ q = toApex γ ∧ atEnd 0 H = Fc ∧ (∀ k, IsCoCartesianEdge q (component H k)) ∧
        F ≫ (fibre q s).ι = atEnd 1 H ∧ e.edge.1 = component H (rightVertex K 0 0) ∧
          IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) := by
  have := hp.1
  let U : SSet.{u} := fibre q s
  obtain ⟨H, hHq, hH₀, hH⟩ := hp.exists_transport_homotopy Fc (toApex γ)
    ((atEnd_zero_leftHomotopy _).trans hFq.symm)
  have hH₁q : atEnd 1 H ≫ q = SSet.const s := by
    rw [Category.assoc, hHq]
    exact (atEnd_one_toApex γ).trans (congrArg SSet.const hγ)
  let F₁ : nerve (Join K (Fin 1)) ⟶ U := Subcomplex.lift (atEnd 1 H) (range_le_fibre q _ _ hH₁q)
  have hF₁ι : F₁ ≫ (fibre q s).ι = atEnd 1 H := Subcomplex.lift_ι _ _
  have hH₁ : IsColimitOver q (atEnd 1 H) :=
    IsColimitOver.atEnd_one_of_nerve ((congrArg (IsColimitOver q) hH₀).mpr hcol) hH
  have hF₁ : IsColimitOver (Limits.terminal.from U) F₁ :=
    IsColimitOver.of_fibre (F := F₁) q _ ((congrArg (IsColimitOver q) hF₁ι).mpr hH₁)
  have he : component H (rightVertex K 0 0) ∈ (fibre q s).obj (op ⦋1⦌) := by
    refine (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, ?_⟩
    refine Eq.symm ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    rw [Category.assoc, hHq, lift_apex_toApex, hγ]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (nerve D).map θ.op s) (Subsingleton.elim _ _)
  let e : Edge x (F₁.app _ (rightVertex K 0 0)) := Edge.mk (⟨_, he⟩ : U _⦋1⦌)
    (Subtype.ext ((δ_component H _ 0).trans
      ((congrArg (fun ψ ↦ ψ.app _ (rightVertex K 0 0)) hH₀).trans hx.symm)))
    (Subtype.ext (δ_component H _ 1))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e (hH (rightVertex K 0 0))
  exact ⟨H, F₁, e, I, hHq, hH₀, hH, hF₁ι, rfl,
    hF₁.isColimitCocone_cylinder ((KanExtensions.exists_isColimitCocone_iff hw _).2 (hcolim _))⟩

/-- **A colimit cone over a coCartesian fibration gives colimit cocones in the fibre over its
apex**, along any cofinal map, with vertex any object that the apex maps to invertibly. -/
theorem exists_colimitCocone_of_isColimitOver (hp : IsCoCartesianFibration q)
    (γ : Join K (Fin 1) ⥤ D) {s : (nerve D) _⦋0⦌} (hγ : nerveEquiv.symm (γ.obj (.right 0)) = s)
    (hcolim : HasColimitsOfShape (nerve J) (fibre q s : SSet.{u}))
    (w : J ⥤ K) (hw : SSet.IsCofinal (nerveMap w))
    (Fc : nerve (Join K (Fin 1)) ⟶ C) (hFq : Fc ≫ q = nerveMap γ) (hcol : IsColimitOver q Fc)
    (x y : (fibre q s : SSet.{u}) _⦋0⦌) (hx : x.1 = Fc.app _ (rightVertex K 0 0))
    (v : Edge x y) (hv : IsInvertibleEdge v) :
    ∃ (H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ C)
      (c : nerve J ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})),
      H ≫ q = toApex γ ∧ atEnd 0 H = Fc ∧ (∀ k, IsCoCartesianEdge q (component H k)) ∧
        IsColimitCocone c y ∧ ι₀ ≫ c ≫ (fibre q s).ι =
          nerveMap w ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ atEnd 1 H := by
  have := hp.1
  obtain ⟨H, F, e, I, hHq, hH₀, hH, hF, -, hc⟩ :=
    exists_fibreCone_of_isColimitOver hp γ hγ hcolim w hw Fc hFq hcol x hx
  have hh : IsColimitCocone (nerveMap w ▷ Δ[1] ≫ cylinder K ≫ F) (F.app _ (rightVertex K 0 0)) :=
    (KanExtensions.isColimitCocone_precomp_iff hw hc.choose).2 hc
  obtain ⟨c₁, hc₁₀, hc₁⟩ := hh.exists_of_invertible_edge I.inv
    ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  obtain ⟨c, hc₀, hcy⟩ := hc₁.exists_of_invertible_edge v hv
  refine ⟨H, c, hHq, hH₀, hH, hcy, ?_⟩
  rw [← Category.assoc, hc₀, hc₁₀, ← hF, ι₀_comp_assoc, ← Category.assoc ι₀ (cylinder K),
    ι₀_cylinder]
  simp only [Category.assoc]

end InfinityCat.NerveCone
