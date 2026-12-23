import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.TerminalArrowHorn

/-!
# Relative nerves of diagrams with right adjoints are Cartesian

The projection of the relative nerve of a diagram of quasicategories is coCartesian.  An edge
over `f : X ⟶ Y` from `x` to `y` whose pushed value is a terminal arrow `F f x ⟶ y` is Cartesian,
so the projection is also Cartesian when the functors of the diagram have terminal arrows to all
objects, in particular when they have right adjoints (Lurie, *Higher topos theory*, Corollary
5.2.2.5): the opposite of the projection is then a coCartesian fibration.

## Main results

* `InfinityCat.Monadicity.exists_lift_horn_last`: terminal edges fill horns of last index.
* `InfinityCat.Monadicity.exists_cartesian_edge`: Cartesian lifts.
* `InfinityCat.Monadicity.isCoCartesianFibration_op_proj`: the opposite fibration.
* `InfinityCat.Monadicity.isCoCartesianFibration_op_proj_of_adjunction`: the case of adjoints.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {n m : SimplexCategory}

/-- Morphisms to the last object compose along maps of standard simplices. -/
theorem toLast_comp (b : stdSimplex.obj n ⟶ nerve I)
    (γ : stdSimplex.obj m ⟶ stdSimplex.obj n) {k : SimplexCategory}
    (a : (stdSimplex.{u}.obj m).obj (op k)) :
    (toLast (γ ≫ b) a ≫ toLast b (γ.app (op m) (topSimplex m)) :
        lastObj (γ ≫ b) a ⟶ lastObj b (topSimplex n)) =
      toLast b (γ.app (op k) a) := by
  have key : ∀ (x : (stdSimplex.{u}.obj m).obj (op k)) (e : a = x),
      toLast b (γ.app (op k) a) =
        eqToHom (congrArg (lastObj (γ ≫ b)) e) ≫ toLast b (γ.app (op k) x) := by
    rintro x rfl
    exact (Category.id_comp _).symm
  rw [key _ (eq_map_topSimplex a).symm,
    ← lastTransition_toLast_app b γ (stdSimplex.objEquiv a) (topSimplex m)]
  exact Category.assoc _ _ _

/-- Pushing to the last value of a chain through the last value of a chain that maps to it. -/
theorem pushLast_comp_chain (b : stdSimplex.obj n ⟶ nerve I)
    (γ : stdSimplex.obj m ⟶ stdSimplex.obj n) {A : SSet.{u}} (g : A ⟶ stdSimplex.obj m)
    (σ : A ⟶ relativeNerve F) (h : σ ≫ Export.relativeNerve.proj F = g ≫ γ ≫ b)
    (h' : σ ≫ Export.relativeNerve.proj F = (g ≫ γ) ≫ b) :
    pushLast b (g ≫ γ) σ h' =
      pushLast (γ ≫ b) g σ h ≫ F.map (toLast b (γ.app (op m) (topSimplex m))) := by
  ext ⟨k⟩ a
  refine (pushLast_app b _ σ h' k a).trans ?_
  refine Eq.trans ?_ (congrArg ((F.map (toLast b (γ.app (op m) (topSimplex m)))).app (op k))
    (pushLast_app (γ ≫ b) g σ h k a)).symm
  refine Eq.trans ?_ (map_map_apply F _ _ _).symm
  exact congrArg (fun f : lastObj ((g ≫ γ) ≫ b) a ⟶ lastObj b (topSimplex n) =>
    (F.map f).app (op k) ((Family.ofHom σ h').val k a)) (toLast_comp b γ (g.app (op k) a)).symm

/-- Moving a terminal arrow along equalities of objects. -/
theorem isTerminalArrow_eqToHom {X X' Y Y' : I} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {x : (F.obj X) _⦋0⦌} {α : (F.obj Y) _⦋1⦌} (h : IsTerminalArrow (F.map f) x α) :
    IsTerminalArrow (F.map (eqToHom hX.symm ≫ f ≫ eqToHom hY))
      ((F.map (eqToHom hX)).app _ x) ((F.map (eqToHom hY)).app _ α) := by
  subst hX hY
  simpa using h

/-- The pushed value of an edge may be computed over any map to the nerve with its image. -/
theorem isTerminalArrow_pushLast {X Y : I} (f : X ⟶ Y) (x : (F.obj X) _⦋0⦌)
    (e : (relativeNerve F) _⦋1⦌) (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    (ht : IsTerminalArrow (F.map f) x (pushedEdge f e he)) (b : (Δ[1] : SSet.{u}) ⟶ nerve I)
    (hb : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F = 𝟙 Δ[1] ≫ b)
    (hX : X = lastObj b (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))) :
    IsTerminalArrow (F.map (toLast b (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))))
      ((F.map (eqToHom hX)).app _ x)
      (SSet.yonedaEquiv (pushLast b (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e) hb)) := by
  obtain rfl : b = SSet.yonedaEquiv.symm (homEdge f) := by
    rw [← Category.id_comp b, ← hb, SSet.yonedaEquiv_symm_comp, he]
  have h₁ : toLast (SSet.yonedaEquiv.symm (homEdge f))
      (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) = f := toLast_homEdge f _
  have h₂ : (F.map (eqToHom hX)).app _ x = x := by
    change (F.map (𝟙 X)).app _ x = x
    rw [F.map_id]
    rfl
  rw [h₂]
  exact (congrArg (fun g : X ⟶ Y => IsTerminalArrow (F.map g) x
    (pushedEdge f e he)) h₁).mpr ht

/-- The value at a vertex of a map pushed to the last value. -/
theorem pushLast_app_vertex (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}}
    (g : A ⟶ stdSimplex.obj n) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b) (v : A _⦋0⦌) {X : I} (x : (F.obj X) _⦋0⦌)
    (hx : σ.app _ v = (valueIncl F X).app _ x) :
    ∃ hX : X = lastObj b (g.app _ v),
      (pushLast b g σ h).app _ v =
        (F.map (eqToHom hX ≫ toLast b (g.app _ v))).app _ x := by
  let v' : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm v
  have hb : b.app _ (g.app _ v) = objVertex X := by
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) v).symm.trans
      (congrArg ((Export.relativeNerve.proj F).app _) hx)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_proj X) _) x
  refine ⟨lastObj_vertex b hb, ?_⟩
  have hσ : v' ≫ σ = SSet.yonedaEquiv.symm x ≫ valueIncl F X := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hx]
  have hg : v' ≫ g = SSet.const (g.app _ v) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  have h₁ : (v' ≫ σ) ≫ Export.relativeNerve.proj F = (v' ≫ g) ≫ b := by
    rw [Category.assoc, h, Category.assoc]
  have h₂ : (SSet.yonedaEquiv.symm x ≫ valueIncl F X) ≫ Export.relativeNerve.proj F =
      SSet.const (g.app _ v) ≫ b := by rw [← hσ, h₁, hg]
  have e : v' ≫ pushLast b g σ h =
      SSet.yonedaEquiv.symm x ≫ F.map (eqToHom (lastObj_vertex b hb) ≫ toLast b (g.app _ v)) :=
    (comp_pushLast b v' g σ h h₁).symm.trans ((pushLast_congr b hg hσ h₁ h₂).trans
      (pushLast_valueIncl b (g.app _ v) X hb _ h₂))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at e
  exact SSet.yonedaEquiv.symm.injective e

variable (hF : ∀ i, Quasicategory (F.obj i))
include hF

/-- An edge whose pushed value is a terminal arrow lifts horns of last index. -/
theorem exists_lift_horn_last {X Y : I} (f : X ⟶ Y) (x : (F.obj X) _⦋0⦌)
    (e : (relativeNerve F) _⦋1⦌) (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    (hx : (relativeNerve F).δ 1 e = (valueIncl F X).app _ x)
    (ht : IsTerminalArrow (F.map f) x (pushedEdge f e he)) (l : ℕ)
    (σ : (Λ[l + 2, Fin.last (l + 2)] : SSet.{u}) ⟶ relativeNerve F) (τ : Δ[l + 2] ⟶ nerve I)
    (w : σ ≫ Export.relativeNerve.proj F =
      (Λ[l + 2, Fin.last (l + 2)] : (Δ[l + 2] : SSet.{u}).Subcomplex).ι ≫ τ)
    (hlast : ∀ a : (Λ[l + 2, Fin.last (l + 2)] : SSet.{u}) _⦋1⦌,
      (a.1 0).val = l + 1 → (a.1 1).val = l + 2 → σ.app _ a = e) :
    ∃ L : Δ[l + 2] ⟶ relativeNerve F,
      (Λ[l + 2, Fin.last (l + 2)] : (Δ[l + 2] : SSet.{u}).Subcomplex).ι ≫ L = σ ∧
        L ≫ Export.relativeNerve.proj F = τ := by
  let δl : (Δ[l + 1] : SSet.{u}) ⟶ Δ[l + 2] := stdSimplex.δ (Fin.last (l + 2))
  let Λι := (Λ[l + 2, Fin.last (l + 2)] : (Δ[l + 2] : SSet.{u}).Subcomplex).ι
  let σ' := faceBoundary l ≫ σ
  have hσ' : σ' ≫ Export.relativeNerve.proj F = ∂Δ[l + 1].ι ≫ δl ≫ τ := by
    rw [Category.assoc, w, faceBoundary, Subcomplex.lift_ι_assoc, Category.assoc]
  let s₀ := pushLast (δl ≫ τ) ∂Δ[l + 1].ι σ' hσ'
  let t₀ := pushLast τ Λι σ w
  let F' := F.map (toLast τ (δl.app _ (topSimplex ⦋l + 1⦌)))
  have hst : faceBoundary l ≫ t₀ = s₀ ≫ F' :=
    (comp_pushLast τ (faceBoundary l) Λι σ w
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans (Category.assoc _ _ _).symm))).symm
      |>.trans ((pushLast_congr τ (Subcomplex.lift_ι _ _) rfl _
        (hσ'.trans (Category.assoc _ _ _).symm)).trans (pushLast_comp_chain τ δl _ σ' hσ' _))
  have := hF (lastObj τ (topSimplex ⦋l + 2⦌))
  obtain ⟨s, t, hs, ht', hts⟩ := IsTerminalArrow.exists_horn_last_extension (F := F') s₀ t₀ hst
    fun a ha₀ ha₁ => by
      let γ : (Δ[1] : SSet.{u}) ⟶ Δ[l + 2] := SSet.yonedaEquiv.symm a ≫ Λι
      let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
      let u₀ : (Δ[l + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (l + 1))
      have hγv : γ.app _ v₀ = δl.app _ u₀ := SSet.stdSimplex.ext _ _ fun i => Fin.ext (by
        fin_cases i
        exact ha₀.trans (congrArg Fin.val (asOrderHom_δ_last_app (op ⦋0⦌) u₀ 0)).symm)
      have hγ : γ.app _ (topSimplex ⦋1⦌) = a.1 := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        rfl
      have hb : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F = 𝟙 Δ[1] ≫ γ ≫ τ := by
        rw [← hlast a ha₀ ha₁, ← SSet.yonedaEquiv_symm_comp, Category.assoc, w]
        rfl
      -- the value at the vertex before the last
      obtain ⟨hX, hs₀⟩ := pushLast_app_vertex (δl ≫ τ) ∂Δ[l + 1].ι σ' hσ'
        (boundaryVertex l (Fin.last (l + 1))) x (by
          rw [← hx, ← hlast a ha₀ ha₁, ← δ_naturality_apply]
          refine congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun i => Fin.ext ?_))
          fin_cases i
          exact (congrArg Fin.val (asOrderHom_δ_last_app (op ⦋0⦌) u₀ 0)).trans ha₀.symm)
      -- the value at the last edge
      have ht₀ : t₀.app _ a = (F.map (toLast τ (γ.app _ (topSimplex ⦋1⦌)))).app _
          (SSet.yonedaEquiv (pushLast (γ ≫ τ) (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e) hb)) := by
        have h₁ : (SSet.yonedaEquiv.symm a ≫ σ) ≫ Export.relativeNerve.proj F =
            (SSet.yonedaEquiv.symm a ≫ Λι) ≫ τ := by rw [Category.assoc, w, Category.assoc]
        have h₂ : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F = (𝟙 Δ[1] ≫ γ) ≫ τ :=
          hb.trans (Category.assoc _ _ _).symm
        have h := (comp_pushLast τ (SSet.yonedaEquiv.symm a) Λι σ w h₁).symm.trans
          ((pushLast_congr τ (Category.id_comp γ).symm
            ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (hlast a ha₀ ha₁))) h₁ h₂).trans
              (pushLast_comp_chain τ γ (𝟙 _) _ hb h₂))
        refine (congrArg (t₀.app _) (SSet.yonedaEquiv.apply_symm_apply a).symm).trans ?_
        rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_comp]
        rfl
      have hX' : X = lastObj (γ ≫ τ) v₀ := hX.trans (congrArg (lastObj τ) hγv.symm)
      have key := isTerminalArrow_pushLast f x e he ht (γ ≫ τ) hb hX'
      have hlastObj : lastObj (γ ≫ τ) (topSimplex ⦋1⦌) = lastObj τ (topSimplex ⦋l + 2⦌) := by
        refine (congrArg (lastObj τ) (hγ.trans (eq_map_topSimplex a.1).symm)).trans
          ((lastObj_map τ _ _).trans (congrArg (chainAt τ (topSimplex ⦋l + 2⦌)).obj
            (Fin.ext ?_)))
        exact ha₁
      have hu₀ : lastObj (δl ≫ τ) u₀ = lastObj (δl ≫ τ) (topSimplex ⦋l + 1⦌) :=
        (congrArg (lastObj (δl ≫ τ)) (eq_map_topSimplex u₀).symm).trans ((lastObj_map _ _ _).trans
          (congrArg (chainAt (δl ≫ τ) (topSimplex ⦋l + 1⦌)).obj
            (Fin.ext (a := (stdSimplex.objEquiv u₀).toOrderHom 0) (b := Fin.last (l + 1)) rfl)))
      have hu : toLast (δl ≫ τ) u₀ = eqToHom hu₀ := toLast_eq_eqToHom (δl ≫ τ) u₀ rfl _
      have hv : toLast τ (γ.app _ (topSimplex ⦋1⦌)) = eqToHom hlastObj :=
        toLast_eq_eqToHom τ (γ.app _ (topSimplex ⦋1⦌)) (Fin.ext ((congrArg (fun z =>
          (stdSimplex.asOrderHom z 1).val) hγ).trans ha₁)) _
      have hvert : ∀ {z z' : (Δ[l + 2] : SSet.{u}) _⦋0⦌} (h : z = z'),
          toLast τ z = eqToHom (congrArg (lastObj τ) h) ≫ toLast τ z' := by
        rintro z _ rfl
        exact (Category.id_comp _).symm
      have hp : lastObj (γ ≫ τ) v₀ = lastObj (δl ≫ τ) (topSimplex ⦋l + 1⦌) :=
        (congrArg (lastObj τ) hγv).trans hu₀
      have cancel : ∀ {A B B' D : I} (g : B ⟶ D) (u : B' ⟶ B) (r : B' = B) (q : A = B')
          (_ : u = eqToHom r), g = eqToHom (q.trans r).symm ≫ eqToHom q ≫ u ≫ g := by
        rintro A B B' D g u rfl rfl rfl
        simp
      have hf : toLast τ (δl.app _ (topSimplex ⦋l + 1⦌)) =
          eqToHom hp.symm ≫ toLast (γ ≫ τ) v₀ ≫ eqToHom hlastObj :=
        (cancel _ _ hu₀ (congrArg (lastObj τ) hγv) hu).trans (congrArg (eqToHom hp.symm ≫ ·)
          (((congrArg (eqToHom _ ≫ ·) (toLast_comp τ δl u₀)).trans (hvert hγv).symm).trans
            ((toLast_comp τ γ v₀).symm.trans (congrArg (_ ≫ ·) hv))))
      have key' := isTerminalArrow_eqToHom hp hlastObj key
      change IsTerminalArrow (F.map _) _ _
      rw [hf]
      refine Eq.mpr (congrArg₂ (IsTerminalArrow _) ?_ ?_) key'
      · refine hs₀.trans ?_
        refine Eq.trans ?_ (map_map_apply F _ _ _).symm
        refine congrArg (fun g : X ⟶ _ => (F.map g).app _ x) ?_
        exact (congrArg (_ ≫ ·) hu).trans ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)
      · rw [ht₀, hv]
        rfl
  obtain ⟨L', hL', hL'B, hL's⟩ := exists_extension_of_last (δl ≫ τ) last_mem_of_notMem_boundary
    σ' hσ' s hs
  -- the missing face and the horn
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := IsTerminalArrow.exists_boundary_glue σ L' hL'B.symm
  have hσ₁proj : σ₁ ≫ Export.relativeNerve.proj F = ∂Δ[l + 2].ι ≫ τ := by
    refine boundary.hom_ext fun j => ?_
    rw [boundary.ι_ι_assoc]
    by_cases hj : j = Fin.last (l + 2)
    · subst hj
      rw [reassoc_of% hσ₁', hL', Category.id_comp]
    · rw [show boundary.ι j = horn.ι _ j hj ≫ Subcomplex.homOfLE horn_last_le_boundary from
          (cancel_mono ∂Δ[l + 2].ι).1 (by
            rw [boundary.ι_ι, Category.assoc]
            exact (horn.ι_ι _ j hj).symm),
        Category.assoc, reassoc_of% hσ₁, w, horn.ι_ι_assoc]
  have hpush : ∂Δ[l + 2].ι ≫ t = pushLast τ ∂Δ[l + 2].ι σ₁ hσ₁proj := by
    refine boundary.hom_ext fun j => ?_
    by_cases hj : j = Fin.last (l + 2)
    · subst hj
      have h₁ : (boundary.ι (Fin.last (l + 2)) ≫ σ₁) ≫ Export.relativeNerve.proj F =
          (boundary.ι (Fin.last (l + 2)) ≫ ∂Δ[l + 2].ι) ≫ τ := by
        rw [Category.assoc, hσ₁proj, Category.assoc]
      rw [boundary.ι_ι_assoc]
      refine Eq.trans ?_ (comp_pushLast τ _ _ σ₁ hσ₁proj h₁)
      refine Eq.trans ?_ (pushLast_congr τ
        ((Category.id_comp δl).trans (boundary.ι_ι (Fin.last (l + 2))).symm) hσ₁'.symm
        (hL'.trans (Category.assoc _ _ _).symm) h₁)
      rw [pushLast_comp_chain τ δl (𝟙 _) L' hL', hL's]
      exact hts
    · have hj' : boundary.ι.{u} j =
          horn.ι _ j hj ≫ Subcomplex.homOfLE horn_last_le_boundary :=
        (cancel_mono ∂Δ[l + 2].ι).1 (by
          rw [boundary.ι_ι, Category.assoc]
          exact (horn.ι_ι _ j hj).symm)
      rw [hj', Category.assoc, Category.assoc]
      refine congrArg (horn.ι _ j hj ≫ ·) ?_
      have h₁ : (Subcomplex.homOfLE horn_last_le_boundary ≫ σ₁) ≫ Export.relativeNerve.proj F =
          (Subcomplex.homOfLE horn_last_le_boundary ≫ ∂Δ[l + 2].ι) ≫ τ := by
        rw [Category.assoc, hσ₁proj, Category.assoc]
      refine (ht'.trans ?_).trans (comp_pushLast τ _ _ σ₁ hσ₁proj h₁)
      exact pushLast_congr τ rfl hσ₁.symm w h₁
  obtain ⟨L, hL, hLB, -⟩ :=
    exists_extension_of_last τ last_mem_of_notMem_boundary σ₁ hσ₁proj t hpush
  refine ⟨L, ?_, hL.trans (Category.id_comp _)⟩
  rw [← hσ₁, ← hLB]
  rfl

/-- An edge whose pushed value is a terminal arrow is Cartesian. -/
theorem isCartesianEdge_proj {X Y : I} (f : X ⟶ Y) (x : (F.obj X) _⦋0⦌)
    (e : (relativeNerve F) _⦋1⦌) (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    (hx : (relativeNerve F).δ 1 e = (valueIncl F X).app _ x)
    (ht : IsTerminalArrow (F.map f) x (pushedEdge f e he)) :
    SSet.IsCartesianEdge (Export.relativeNerve.proj F) e := by
  intro l σ τ hd sq
  obtain ⟨L, hL, hLp⟩ := exists_lift_horn_last hF f x e he hx ht l σ τ sq.w
    fun a ha₀ ha₁ => (congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => Fin.ext (by
      fin_cases j
      · exact ha₀
      · exact ha₁)))).trans hd
  exact ⟨⟨⟨L, hL, hLp⟩⟩⟩

omit hF in
/-- An edge over a morphism with a given pushed value. -/
theorem exists_edge_pushedEdge {X Y : I} (f : X ⟶ Y) (x : (F.obj X) _⦋0⦌) (y : (F.obj Y) _⦋0⦌)
    (α : (F.obj Y) _⦋1⦌) (h₁ : (F.obj Y).δ 1 α = (F.map f).app _ x)
    (h₀ : (F.obj Y).δ 0 α = y) :
    ∃ (e : (relativeNerve F) _⦋1⦌)
      (he : (Export.relativeNerve.proj F).app _ e = homEdge f),
      (relativeNerve F).δ 1 e = (valueIncl F X).app _ x ∧
        (relativeNerve F).δ 0 e = (valueIncl F Y).app _ y ∧ pushedEdge f e he = α := by
  let b : (Δ[1] : SSet.{u}) ⟶ nerve I := SSet.yonedaEquiv.symm (homEdge f)
  let a : (Δ[1] : SSet.{u}) ⟶ F.obj Y := SSet.yonedaEquiv.symm α
  obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ (X := relativeNerve F)
    ![SSet.yonedaEquiv.symm y ≫ valueIncl F Y, SSet.yonedaEquiv.symm x ≫ valueIncl F X]
  have hδ : ∀ j : Fin 2, (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (![1, 0] j)) := fun j => by
    refine SSet.yonedaEquiv.injective ?_
    fin_cases j <;> exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have hσb : σ ≫ Export.relativeNerve.proj F = ∂Δ[1].ι ≫ b := by
    refine boundary.hom_ext fun j => ?_
    rw [reassoc_of% hσ, boundary.ι_ι_assoc, hδ, const_comp]
    fin_cases j
    all_goals
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, valueIncl_proj, comp_const]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hα : ∂Δ[1].ι ≫ a = pushLast b ∂Δ[1].ι σ hσb := by
    refine boundary.hom_ext fun j => ?_
    have h₁' : (boundary.ι j ≫ σ) ≫ Export.relativeNerve.proj F =
        (boundary.ι j ≫ ∂Δ[1].ι) ≫ b := by rw [Category.assoc, hσb, Category.assoc]
    refine Eq.trans ?_ (comp_pushLast b _ _ σ hσb h₁')
    have hv : (![SSet.yonedaEquiv.symm y ≫ valueIncl F Y,
        SSet.yonedaEquiv.symm x ≫ valueIncl F X] j) ≫ Export.relativeNerve.proj F =
          SSet.const (stdSimplex.obj₀Equiv.symm (![1, 0] j)) ≫ b := by
      rw [← hσ, h₁', boundary.ι_ι, hδ]
    refine Eq.trans ?_ (pushLast_congr b ((boundary.ι_ι j).trans (hδ j)).symm (hσ j).symm hv h₁')
    rw [boundary.ι_ι_assoc]
    fin_cases j
    · refine Eq.trans ?_ (pushEdge_one f (SSet.yonedaEquiv.symm y) hv).symm
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_δ_comp 0 a).trans ?_)
      exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply α)).trans
        (h₀.trans (SSet.yonedaEquiv.apply_symm_apply y).symm)
    · refine Eq.trans ?_ (pushEdge_zero f (SSet.yonedaEquiv.symm x) hv).symm
      refine SSet.yonedaEquiv.injective ((yonedaEquiv_δ_comp 1 a).trans ?_)
      refine ((congrArg _ (SSet.yonedaEquiv.apply_symm_apply α)).trans h₁).trans ?_
      exact ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x))).symm
  obtain ⟨L, hL, hLB, hLa⟩ := exists_extension_of_last b last_mem_of_notMem_boundary σ hσb a hα
  have he : (Export.relativeNerve.proj F).app _ (SSet.yonedaEquiv L) = homEdge f := by
    rw [← SSet.yonedaEquiv_comp, hL, Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv L, he, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, hLB, hσ]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ x))
  · rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, hLB, hσ]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ y))
  · refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv.apply_symm_apply α)
    exact (pushLast_congr b rfl (SSet.yonedaEquiv.symm_apply_apply L) _ hL).trans hLa

/-- Cartesian lifts, when the functors of the diagram have terminal arrows. -/
theorem exists_cartesian_edge (hex : ∀ {i j : I} (f : i ⟶ j), HasTerminalArrows (F.map f))
    {X Y : I} (f : X ⟶ Y) (y : (F.obj Y) _⦋0⦌) :
    ∃ e : (relativeNerve F) _⦋1⦌, (relativeNerve F).δ 0 e = (valueIncl F Y).app _ y ∧
      (Export.relativeNerve.proj F).app _ e = homEdge f ∧
        SSet.IsCartesianEdge (Export.relativeNerve.proj F) e := by
  obtain ⟨x, α, h₁, h₀, ht⟩ := hex f y
  obtain ⟨e, he, hx, hy, hα⟩ := exists_edge_pushedEdge f x y α h₁ h₀
  exact ⟨e, hy, he, isCartesianEdge_proj hF f x e he hx (hα.symm ▸ ht)⟩

/-- **The opposite of the projection is a coCartesian fibration** when the functors of the
diagram have terminal arrows. -/
theorem isCoCartesianFibration_op_proj
    (hex : ∀ {i j : I} (f : i ⟶ j), HasTerminalArrows (F.map f)) :
    IsCoCartesianFibration (opFunctor.map (Export.relativeNerve.proj F)) := by
  have := innerFibration_proj F hF
  refine ⟨JoyalHorn.innerFibration_op, fun z g hg => ?_⟩
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  have hz : (Export.relativeNerve.proj F).app _ z = (nerve I).δ 0 g := by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  let c : ComposableArrows I 1 := g
  have hz' : SSet.yonedaEquiv.symm z ≫ Export.relativeNerve.proj F =
      SSet.const (objVertex (c.obj 1)) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hz]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (SSet.yonedaEquiv.symm z) hz'
  obtain ⟨e, hy, he, hco⟩ := exists_cartesian_edge hF hex c.hom (SSet.yonedaEquiv v)
  refine ⟨opObjEquiv.symm e, ?_, ?_, isCoCartesianEdge_op_of_isCartesianEdge hco⟩
  · rw [op_δ]
    refine congrArg opObjEquiv.symm ?_
    refine hy.trans ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    exact (congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ _)
  · refine congrArg opObjEquiv.symm (he.trans ?_)
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp c.hom).trans rfl |>.symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id c.hom).symm))

/-- **Relative nerves of diagrams of left adjoints are Cartesian.** -/
theorem isCoCartesianFibration_op_proj_of_adjunction
    (hadj : ∀ {i j : I} (f : i ⟶ j),
      ∃ g : (⟨F.obj j, hF j⟩ : SSet.QCat.{u}) ⟶ ⟨F.obj i, hF i⟩,
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (F.map f) :
          (⟨F.obj i, hF i⟩ : SSet.QCat.{u}) ⟶ ⟨F.obj j, hF j⟩) g)) :
    IsCoCartesianFibration (opFunctor.map (Export.relativeNerve.proj F)) :=
  isCoCartesianFibration_op_proj hF fun {i j} f => by
    obtain ⟨g, ⟨a⟩⟩ := hadj f
    exact hasTerminalArrows_of_isStronglyFinal a.exists_isStronglyFinal_overObjects

end

end InfinityCat.Monadicity
