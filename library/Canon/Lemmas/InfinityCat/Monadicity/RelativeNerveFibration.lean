/-
Lifting properties of the projection and of the maps of relative nerves.
-/
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Fibrations between relative nerves

Every simplex of `Δ[n]` outside an inner horn, or outside the horn of index `0`, or outside the
boundary contains the last vertex, so the lifting properties of relative nerves against these
inclusions are those of the values of the diagrams: a componentwise inner fibration, or trivial
fibration, gives one, and vertices that are strongly final in their values are final over the
nerve of the index category.

## Main results

* `InfinityCat.Monadicity.innerFibration_nerveMapNat`
* `InfinityCat.Monadicity.innerFibration_proj`
* `InfinityCat.Monadicity.isCoCartesianEdge_nerveMapNat`
* `InfinityCat.Monadicity.isFinalOver_proj`
* `InfinityCat.Monadicity.isCoCartesianEdge_proj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {n : ℕ}

/-- A simplex outside a horn of index other than the last contains the last vertex. -/
theorem last_mem_of_notMem_horn {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (k : SimplexCategory)
    (a : (stdSimplex.{u}.obj ⦋n⦌).obj (op k)) (ha : a ∉ (horn n i).obj (op k)) :
    (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n := by
  rw [mem_horn_iff, not_not] at ha
  rcases (ha ▸ Set.mem_univ (Fin.last n) :
      Fin.last n ∈ Set.range (stdSimplex.asOrderHom a) ∪ {i}) with ⟨x, hx⟩ | h
  · exact le_antisymm (Fin.le_last _)
      (hx ▸ (stdSimplex.asOrderHom a).monotone (Fin.le_last x))
  · exact absurd h.symm hi

/-- A simplex outside the boundary contains the last vertex. -/
theorem last_mem_of_notMem_boundary (k : SimplexCategory)
    (a : (stdSimplex.{u}.obj ⦋n⦌).obj (op k)) (ha : a ∉ (boundary n).obj (op k)) :
    (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n := by
  have h : Function.Surjective (stdSimplex.asOrderHom a) := by
    by_contra h
    exact ha h
  obtain ⟨x, hx⟩ := h (Fin.last n)
  exact le_antisymm (Fin.le_last _) (hx ▸ (stdSimplex.asOrderHom a).monotone (Fin.le_last x))

/-- The morphism to the last object is trivial at simplices through the last vertex. -/
theorem toLast_eq_eqToHom (b : stdSimplex.obj ⦋n⦌ ⟶ nerve I) {k : SimplexCategory}
    (a : (stdSimplex.{u}.obj ⦋n⦌).obj (op k))
    (ha : (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n)
    (e : lastObj b a = lastObj b (topSimplex ⦋n⦌)) : toLast b a = eqToHom e := by
  have key : ∀ (i : Fin (n + 1)) (h : i ≤ Fin.last n) (hi : i = Fin.last n),
      (chainAt b (topSimplex ⦋n⦌)).map (homOfLE h) =
        eqToHom (congrArg (chainAt b (topSimplex ⦋n⦌)).obj hi) := by
    rintro i h rfl
    rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _]
    exact (chainAt b (topSimplex ⦋n⦌)).map_id _
  unfold toLast lastTransition
  rw [key _ _ ha]
  simp only [eqToHom_trans]

/-- A lifting problem for a map of relative nerves against an inclusion into `Δ[n]` that misses
only simplices through the last vertex has a solution when the components lift. -/
theorem exists_lift_of_components (α : F ⟶ G) {A : (stdSimplex.obj ⦋n⦌).Subcomplex}
    (hA : ∀ (k : SimplexCategory) (a : (stdSimplex.{u}.obj ⦋n⦌).obj (op k)), a ∉ A.obj (op k) →
      (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n)
    (σ : (A : SSet.{u}) ⟶ relativeNerve F) (τ : Δ[n] ⟶ relativeNerve G)
    (w : σ ≫ nerveMapNat α = A.ι ≫ τ)
    (hlift : ∀ (s : (A : SSet.{u}) ⟶ F.obj (lastObj (τ ≫ Export.relativeNerve.proj G)
        (topSimplex ⦋n⦌))) (t : Δ[n] ⟶ G.obj (lastObj (τ ≫ Export.relativeNerve.proj G)
        (topSimplex ⦋n⦌))) (hσ : σ ≫ Export.relativeNerve.proj F =
          A.ι ≫ τ ≫ Export.relativeNerve.proj G),
      s = pushLast (τ ≫ Export.relativeNerve.proj G) A.ι σ hσ →
      t = pushLast (τ ≫ Export.relativeNerve.proj G) (𝟙 _) τ (Category.id_comp _).symm →
      s ≫ α.app _ = A.ι ≫ t → ∃ l, A.ι ≫ l = s ∧ l ≫ α.app _ = t) :
    ∃ L : Δ[n] ⟶ relativeNerve F, A.ι ≫ L = σ ∧ L ≫ nerveMapNat α = τ := by
  have hσ : σ ≫ Export.relativeNerve.proj F = A.ι ≫ τ ≫ Export.relativeNerve.proj G := by
    rw [← nerveMapNat_proj α, ← Category.assoc, w, Category.assoc]
  have hσ' : (σ ≫ nerveMapNat α) ≫ Export.relativeNerve.proj G =
      A.ι ≫ τ ≫ Export.relativeNerve.proj G := by rw [w, Category.assoc]
  obtain ⟨l, hl₁, hl₂⟩ := hlift _ _ hσ rfl rfl (by
    rw [← pushLast_nerveMapNat α _ _ _ hσ hσ']
    refine Eq.trans ?_ (comp_pushLast (τ ≫ Export.relativeNerve.proj G) A.ι (𝟙 _) τ
      (Category.id_comp _).symm ((Category.assoc _ _ _).trans
        (congrArg (· ≫ τ ≫ Export.relativeNerve.proj G) (Category.comp_id A.ι).symm)))
    simp only [w, Category.comp_id])
  exact exists_lift_of_last _ α hA σ τ (Category.id_comp _).symm hσ w l hl₁ hl₂

/-- The map of relative nerves of a transformation whose components are inner fibrations is an
inner fibration. -/
theorem innerFibration_nerveMapNat (α : F ⟶ G) (hα : ∀ i, InnerFibration (α.app i)) :
    InnerFibration (nerveMapNat α) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  constructor
  intro σ τ sq
  obtain ⟨L, hL₁, hL₂⟩ := exists_lift_of_components α (last_mem_of_notMem_horn hn.ne) σ τ sq.w
    fun s t _ _ _ hst => by
      have := (hα (lastObj (τ ≫ Export.relativeNerve.proj G) (topSimplex _))).mem _
        (horn_ι_mem_innerHornInclusions h₀ hn)
      have sq' : CommSq s Λ[_, i].ι (α.app _) t := ⟨hst⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  exact ⟨⟨⟨L, hL₁, hL₂⟩⟩⟩

/-- The value pushed to the last object at a vertex or simplex through the last vertex is the
last component moved along an equality. -/
theorem pushLast_app_eq_lastValue {A : (stdSimplex.obj ⦋n⦌).Subcomplex}
    (b : stdSimplex.obj ⦋n⦌ ⟶ nerve I) (σ : (A : SSet.{u}) ⟶ relativeNerve F)
    (hσ : σ ≫ Export.relativeNerve.proj F = A.ι ≫ b) {k : SimplexCategory} (a : A.obj (op k))
    {z : RelativeNerveSimplex F k} (hz : simplexAt σ a = z) :
    ∃ (f : z.chain.obj (Fin.last k.len) ⟶ lastObj b (topSimplex ⦋n⦌)),
      ((stdSimplex.objEquiv a.1).toOrderHom (Fin.last k.len) = Fin.last n →
        ∃ e, f = eqToHom e) ∧
      (pushLast b A.ι σ hσ).app (op k) a = (F.map f).app (op k) (lastValue z rfl) := by
  subst hz
  refine ⟨eqToHom (congrArg (fun c : ComposableArrows I _ => c.obj (Fin.last _))
    (simplexAt_chain σ hσ a)) ≫ toLast b a.1, fun ha => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (congrArg (fun c : ComposableArrows I _ => c.obj (Fin.last _))
        (simplexAt_chain σ hσ a)).trans ((congrArg (lastObj b) (eq_map_topSimplex a.1).symm).trans
          ((lastObj_map b (stdSimplex.objEquiv a.1) (topSimplex ⦋n⦌)).trans
            (congrArg (chainAt b (topSimplex ⦋n⦌)).obj ha)))
    · exact (congrArg (eqToHom _ ≫ ·) (toLast_eq_eqToHom b a.1 ha
        ((congrArg (lastObj b) (eq_map_topSimplex a.1).symm).trans
          ((lastObj_map b (stdSimplex.objEquiv a.1) (topSimplex ⦋n⦌)).trans
            (congrArg (chainAt b (topSimplex ⦋n⦌)).obj ha))))).trans (eqToHom_trans _ _)
  · refine (pushLast_app b A.ι σ hσ k a).trans ?_
    refine Eq.trans ?_ (map_map_apply F _ _ _)
    refine congrArg ((F.map (toLast b a.1)).app (op k)) ?_
    exact (map_eqToHom_lastValue (simplexAt σ a) rfl _).symm

variable (F) in
/-- The projection of the relative nerve of a diagram of quasicategories is an inner
fibration. -/
theorem innerFibration_proj (hF : ∀ i, Quasicategory (F.obj i)) :
    InnerFibration (Export.relativeNerve.proj F) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  constructor
  intro σ τ sq
  obtain ⟨l, hl⟩ := @Quasicategory.hornFilling _ (hF (lastObj τ (topSimplex _))) _ i h₀ hn
    (pushLast τ _ σ sq.w)
  obtain ⟨L, hL, hLA, -⟩ :=
    exists_extension_of_last τ (last_mem_of_notMem_horn hn.ne) σ sq.w l hl.symm
  exact ⟨⟨⟨L, hLA, hL.trans (Category.id_comp _)⟩⟩⟩

/-- An edge whose component is invertible is coCartesian for the projection of the relative
nerve of a diagram of quasicategories. -/
theorem isCoCartesianEdge_proj (hF : ∀ i, Quasicategory (F.obj i)) (e : (relativeNerve F) _⦋1⦌)
    (he : Nonempty (Edge.mk' (lastValue (show RelativeNerveSimplex F ⦋1⦌ from e) rfl)).InvStruct) :
    IsCoCartesianEdge (Export.relativeNerve.proj F) e := by
  intro m σ τ w hσe
  obtain ⟨f, -, hf⟩ := pushLast_app_eq_lastValue τ σ w (hornInitialEdge m) hσe
  have := hF (lastObj τ (topSimplex ⦋m + 2⦌))
  have hinv : Nonempty (Edge.mk' ((pushLast τ _ σ w).app _ (hornInitialEdge m))).InvStruct :=
    SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' _).map (F.map f)) hf.symm
      ⟨he.some.map (F.map f)⟩
  have : InnerFibration
      (CartesianMonoidalCategory.toUnit (F.obj (lastObj τ (topSimplex ⦋m + 2⦌)))) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).1 this
  have : Quasicategory (MonoidalCategoryStruct.tensorUnit SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
      ⟨innerFibrations.id_mem _⟩
  obtain ⟨l, hl, -⟩ := SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge
    (F := CartesianMonoidalCategory.toUnit (F.obj (lastObj τ (topSimplex ⦋m + 2⦌))))
    (pushLast τ _ σ w) (CartesianMonoidalCategory.toUnit _)
    (Subsingleton.elim _ _) (hornInitialEdge m) rfl rfl hinv
  obtain ⟨L, hL, hLA, -⟩ :=
    exists_extension_of_last τ (last_mem_of_notMem_horn (by simp [Fin.ext_iff])) σ w l hl
  exact ⟨L, hLA, hL.trans (Category.id_comp _)⟩

/-- An edge whose component is invertible is coCartesian for the map of relative nerves of a
transformation whose components are inner fibrations of quasicategories. -/
theorem isCoCartesianEdge_nerveMapNat (α : F ⟶ G) (hα : ∀ i, InnerFibration (α.app i))
    (hG : ∀ i, Quasicategory (G.obj i)) (e : (relativeNerve F) _⦋1⦌)
    (he : Nonempty (Edge.mk' (lastValue (show RelativeNerveSimplex F ⦋1⦌ from e) rfl)).InvStruct) :
    IsCoCartesianEdge (nerveMapNat α) e := by
  intro m σ τ w hσe
  refine exists_lift_of_components α (last_mem_of_notMem_horn (by simp [Fin.ext_iff])) σ τ w
    fun s t hσ hs _ hst => ?_
  subst hs
  obtain ⟨f, -, hf⟩ := pushLast_app_eq_lastValue _ σ hσ (hornInitialEdge m) hσe
  have := hα (lastObj (τ ≫ Export.relativeNerve.proj G) (topSimplex ⦋m + 2⦌))
  have := hG (lastObj (τ ≫ Export.relativeNerve.proj G) (topSimplex ⦋m + 2⦌))
  exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge _ t hst (hornInitialEdge m)
    rfl rfl (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' _).map (F.map f))
      hf.symm ⟨he.some.map (F.map f)⟩)

/-- A vertex whose component is strongly final is final over the nerve of the index category. -/
theorem isFinalOver_proj (z : (relativeNerve F) _⦋0⦌)
    (hz : IsStronglyFinal (lastValue (show RelativeNerveSimplex F ⦋0⦌ from z) rfl)) :
    IsFinalOver (Export.relativeNerve.proj F) z := by
  intro m σ τ w hσz
  obtain ⟨f, hid, hf⟩ :=
    pushLast_app_eq_lastValue τ σ w (boundaryVertex m (Fin.last (m + 1))) hσz
  obtain ⟨e, rfl⟩ := hid rfl
  have key : ∀ {i j : I} (h : i = j) (x : (F.obj i) _⦋0⦌), IsStronglyFinal x →
      IsStronglyFinal ((F.map (eqToHom h)).app _ x) := by
    rintro i j rfl x hx
    rw [eqToHom_refl, F.map_id]
    exact hx
  obtain ⟨l, hl⟩ := key e _ hz m _ hf
  obtain ⟨L, hL, hLA, -⟩ := exists_extension_of_last τ last_mem_of_notMem_boundary σ w l hl
  exact ⟨L, hLA, hL.trans (Category.id_comp _)⟩

end

end InfinityCat.Monadicity
