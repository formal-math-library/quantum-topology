import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Descent.IntervalFamilies
import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Sections of families on intervals with given values at the points

When the parameters' vertices all lie in the subcomplex where the families are prescribed, the
families over the vertices of `K` exist, so a section does.  With no parameters this is the
functor `U : Kᵒᵖ ⟶ A` made up by initial vertices in the fibres of a left fibration `E ⟶ A ⊗ K`,
with its map from the intervals to `E`.

## Main results

* `InfinityCat.exists_lift_of_start`: lifting of cylinders into left fibrations.
* `InfinityCat.intervalFamilies.exists_section_of_vertices`.
* `InfinityCat.exists_representingPair`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.Intervals

namespace InfinityCat

variable {A B E K W Z : SSet.{u}}

/-- The map out of a product with the empty simplicial subset. -/
def fromProdBot (X : SSet.{u}) (Z W : SSet.{u}) :
    X ⊗ ((⊥ : Z.Subcomplex) : SSet.{u}) ⟶ W where
  app _ := ↾fun x => x.2.2.elim
  naturality _ _ _ := TypeCat.homEquiv.injective (funext fun x => x.2.2.elim)

/-- A cylinder lifts into a left fibration from its end `0`, relative to a simplicial subset. -/
theorem exists_lift_of_start {q : E ⟶ B} (hq : leftFibrations q) (S : W.Subcomplex)
    (b : Δ[1] ⊗ W ⟶ B) (f : W ⟶ E) (g : Δ[1] ⊗ (S : SSet.{u}) ⟶ E)
    (hf : f ≫ q = endIncl 0 W ≫ b) (hg : g ≫ q = (Δ[1] : SSet.{u}) ◁ S.ι ≫ b)
    (hgf : endIncl 0 _ ≫ g = S.ι ≫ f) :
    ∃ l : Δ[1] ⊗ W ⟶ E,
      l ≫ q = b ∧ endIncl 0 W ≫ l = f ∧ (Δ[1] : SSet.{u}) ◁ S.ι ≫ l = g := by
  let L : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  have hLfst : ∀ T : SSet.{u}, L.ι ▷ T = snd (L : SSet.{u}) T ≫ endIncl 0 T := fun T => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const]
    exact (congrArg (fst (L : SSet.{u}) T ≫ ·) horn_one_zero_ι).trans (comp_const _ _)
  let m : (L.unionProd S : SSet.{u}) ⟶ E :=
    (Subcomplex.unionProd.isPushout L S).desc g (snd _ _ ≫ f) (by
      rw [hLfst, Category.assoc, hgf, whiskerLeft_snd_assoc])
  have hm₁ : Subcomplex.unionProd.ι₁ L S ≫ m = g :=
    (Subcomplex.unionProd.isPushout L S).inl_desc _ _ _
  have hm₂ : Subcomplex.unionProd.ι₂ L S ≫ m = snd _ _ ≫ f :=
    (Subcomplex.unionProd.isPushout L S).inr_desc _ _ _
  have hm : m ≫ q = (L.unionProd S).ι ≫ b := by
    refine (Subcomplex.unionProd.isPushout L S).hom_ext ?_ ?_
    · rw [reassoc_of% hm₁, hg, ← Category.assoc (Subcomplex.unionProd.ι₁ L S),
        Subcomplex.unionProd.ι₁_ι]
    · rw [reassoc_of% hm₂, hf, ← Category.assoc (Subcomplex.unionProd.ι₂ L S),
        Subcomplex.unionProd.ι₂_ι, hLfst, Category.assoc]
  have hlift : HasLiftingProperty (L.unionProd S).ι q :=
    leftAnodyne_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj L S)
      (leftHornInclusions_le_leftAnodyne _ ⟨(0 : Fin 1).castSucc, Fin.castSucc_lt_last _⟩) q hq
  have sq : CommSq m (L.unionProd S).ι q b := ⟨hm⟩
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · have e : Subcomplex.unionProd.ι₂ L S ≫ (L.unionProd S).ι ≫ sq.lift = snd _ _ ≫ f := by
      rw [sq.fac_left, hm₂]
    rw [← Category.assoc, Subcomplex.unionProd.ι₂_ι, hLfst, Category.assoc] at e
    simpa only [lift_snd_assoc, Category.id_comp] using
      congrArg (lift (SSet.const hornZeroVertex : W ⟶ (L : SSet.{u})) (𝟙 W) ≫ ·) e
  · rw [← Subcomplex.unionProd.ι₁_ι L S, Category.assoc, sq.fac_left, hm₁]

/-- The interval of length zero at a vertex. -/
def pointInterval (i : K _⦋0⦌) : (edgewiseSubdivision.obj K) _⦋0⦌ :=
  K.map (SimplexCategory.const (SimplexCategory.edgewise.obj ⦋0⦌) ⦋0⦌ 0).op i

/-- The interval of length zero at a vertex is the image of the interval of `Δ[0]`. -/
theorem edgewise_map_symm_app (i : K _⦋0⦌)
    (w : (edgewiseSubdivision.obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    (edgewiseSubdivision.map (SSet.yonedaEquiv.symm i)).app _ w = pointInterval i := by
  let f : SimplexCategory.edgewise.obj ⦋0⦌ ⟶ ⦋0⦌ :=
    SimplexCategory.const _ ⦋0⦌ 0
  refine Eq.trans (congrArg ((edgewiseSubdivision.map (SSet.yonedaEquiv.symm i)).app _) ?_)
    (yonedaEquiv_symm_app_objEquiv_symm i f)
  refine SSet.stdSimplex.objEquiv.injective ?_
  exact Subsingleton.elim _ _

namespace intervalFamilies

variable {q : E ⟶ A ⊗ K} {Z₀ : Z.Subcomplex}
  {U₀ : (reindexing SimplexCategory.rev).obj K ⊗ (Z₀ : SSet.{u}) ⟶ A}
  {F₀ : edgewiseSubdivision.obj K ⊗ (Z₀ : SSet.{u}) ⟶ E}

theorem notMem_boundary_zero {d : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj d) :
    x ∉ (∂Δ[0] : Subcomplex.{u} _).obj d := fun hx => hx fun _ =>
  ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩

theorem notMem_subdividedBoundary_zero {d : SimplexCategoryᵒᵖ}
    (x : (edgewiseSubdivision.obj (Δ[0] : SSet.{u})).obj d) :
    x ∉ (subdividedBoundary.{u} 0).obj d := by
  rintro ⟨j, hj⟩
  exact (hj 0).1 (Subsingleton.elim (α := Fin 1) _ _)

/-- When the vertices of the parameters are prescribed, a family exists over each vertex. -/
theorem exists_vertexFamily (hq : leftFibrations q) (hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K))
    (hmem : ∀ z : Z _⦋0⦌, z ∈ Z₀.obj (op ⦋0⦌)) (i : K _⦋0⦌)
    (hinit : ∀ (m : ℕ) (z : Z _⦋m⦌), z ∉ Z₀.obj (op ⦋m⦌) →
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (F₀.app _
        (pointInterval i, ⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z, hmem _⟩))) :
    ∃ x : (intervalFamilies q Z₀ U₀ F₀) _⦋0⦌, (proj q Z₀ U₀ F₀).app _ x = i := by
  let σ : Δ[0] ⟶ K := SSet.yonedaEquiv.symm i
  let bd : (Δ[0] : SSet.{u}).Subcomplex := ∂Δ[0]
  let cU : (bd.unionProd Z₀ : SSet.{u}) ⟶ Δ[0] ⊗ (Z₀ : SSet.{u}) :=
    lift (Subcomplex.ι _ ≫ fst _ _) (Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _) (by
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right (notMem_boundary_zero _)))
  let cF : ((subdividedBoundary.{u} 0).unionProd Z₀ : SSet.{u}) ⟶
      edgewiseSubdivision.obj (Δ[0] : SSet.{u}) ⊗ (Z₀ : SSet.{u}) :=
    lift (Subcomplex.ι _ ≫ fst _ _) (Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _) (by
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_right
        (notMem_subdividedBoundary_zero _)))
  let uU : (bd.unionProd Z₀ : SSet.{u}) ⟶ A :=
    cU ≫ (reversal.{u} 0).inv ▷ _ ≫ (reindexing SimplexCategory.rev).map σ ▷ _ ≫ U₀
  let fU : ((subdividedBoundary.{u} 0).unionProd Z₀ : SSet.{u}) ⟶ E :=
    cF ≫ edgewiseSubdivision.map σ ▷ _ ≫ F₀
  have hcF : cF ≫ (lowMap 0 ≫ (reversal.{u} 0).inv) ▷ _ =
      lowGiven Z₀ 0 ≫ cU ≫ (reversal.{u} 0).inv ▷ _ := by
    exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
  have hF₁ : F₀ ≫ q ≫ fst A K = leftEnds K ▷ _ ≫ U₀ := by
    rw [reassoc_of% hF₀, intervalEnds, lift_fst]
  have h₁ : fU ≫ q ≫ fst A K = lowGiven Z₀ 0 ≫ uU := by
    simp only [fU, uU, Category.assoc, hF₁]
    rw [← comp_whiskerRight_assoc, edgewise_map_leftEnds, ← lowMap_opIso_inv,
      comp_whiskerRight_assoc, reassoc_of% hcF]
  have h₂ : fU ≫ q ≫ snd A K = Subcomplex.ι _ ≫ fst _ Z ≫ edgewiseSubdivision.toSelf _ ≫ σ := by
    simp only [fU, Category.assoc]
    rw [reassoc_of% hF₀, intervalEnds, lift_snd, whiskerRight_fst_assoc, Category.comp_id,
      edgewise_map_toSelf]
    rfl
  obtain ⟨u, f, hu, hf, hfq⟩ := exists_family_extension Z₀ hq σ (Or.inr hmem) uU fU h₁ h₂
    fun n z hz h => by
      refine Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)) ?_) (hinit n z hz)
      refine (congrArg (fun w => F₀.app (op ⦋0⦌)
        (w, ⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z, hmem _⟩)) ?_).symm.trans rfl
      exact edgewise_map_symm_app i _
  let toU : (Δ[0] : SSet.{u}) ⊗ (Z₀ : SSet.{u}) ⟶ (bd.unionProd Z₀ : SSet.{u}) :=
    Subcomplex.unionProd.ι₁ bd Z₀
  let x : IntervalFamily q Z₀ U₀ F₀ ⦋0⦌ :=
    { base := σ
      low := (reversal.{u} 0).hom ▷ Z ≫ u
      interval := f
      interval_comp := by
        rw [hfq, intervalEnds, ← lowMap_opIso_inv, ← comp_whiskerRight_assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      low_restrict := by
        have e : _ ◁ Z₀.ι ≫ u = (reversal.{u} 0).inv ▷ _ ≫
            (reindexing SimplexCategory.rev).map σ ▷ _ ≫ U₀ := by
          rw [← Subcomplex.unionProd.ι₁_ι bd Z₀, Category.assoc, hu]
          rfl
        rw [whisker_exchange_assoc, e, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
          id_whiskerRight, Category.id_comp]
      interval_restrict := by
        rw [← Subcomplex.unionProd.ι₁_ι (subdividedBoundary.{u} 0) Z₀, Category.assoc, hf]
        rfl }
  exact ⟨x, SSet.yonedaEquiv.apply_symm_apply i⟩

/-- When the vertices of the parameters are prescribed, with values that are initial at the first
vertices of the other simplices, the families have a section. -/
theorem exists_section_of_vertices (hq : leftFibrations q)
    (hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K)) (hmem : ∀ z : Z _⦋0⦌, z ∈ Z₀.obj (op ⦋0⦌))
    (hinit : ∀ (i : K _⦋0⦌) (m : ℕ) (z : Z _⦋m⦌), z ∉ Z₀.obj (op ⦋m⦌) →
      IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (F₀.app _
        (pointInterval i, ⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z, hmem _⟩))) :
    ∃ s : K ⟶ intervalFamilies q Z₀ U₀ F₀, s ≫ proj q Z₀ U₀ F₀ = 𝟙 K := by
  choose V hV using fun i => exists_vertexFamily hq hF₀ hmem i (hinit i)
  obtain ⟨s, hs, -⟩ := exists_section hq hF₀ V hV fun i m z hz w => by
    let z' : (Z₀ : SSet.{u}) _⦋0⦌ := ⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z, hmem _⟩
    let wz : (edgewiseSubdivision.obj (Δ[0] : SSet.{u}) ⊗ (Z₀ : SSet.{u})) _⦋0⦌ := (w, z')
    have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (IntervalFamily.interval_restrict (V i)) (op ⦋0⦌)) wz
    refine Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)) ?_) (hinit i m z hz)
    refine Eq.trans ?_ e.symm
    refine congrArg (fun v => F₀.app (op ⦋0⦌) (v, z')) ?_
    rw [show IntervalFamily.base (V i) = SSet.yonedaEquiv.symm i by rw [base_eq, hV]]
    exact (edgewise_map_symm_app i w).symm
  exact ⟨s, hs⟩

end intervalFamilies

open intervalFamilies in
/-- Initial vertices in the fibres make up a functor `U : Kᵒᵖ ⟶ A`, with a map from the intervals
of `K` to `E` over it at the left ends and the right ends, through the given vertices. -/
theorem exists_representingPair {q : E ⟶ A ⊗ K} (hq : leftFibrations q) (η : K _⦋0⦌ → E _⦋0⦌)
    (hη : ∀ i, (q ≫ snd A K).app _ (η i) = i)
    (hinit : ∀ i, IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K) (η i)) :
    ∃ (U : (reindexing SimplexCategory.rev).obj K ⟶ A) (f : edgewiseSubdivision.obj K ⟶ E),
      f ≫ q = lift (leftEnds K ≫ U) (edgewiseSubdivision.toSelf K) ∧
        ∀ i, f.app _ (pointInterval i) = η i := by
  let Z₀ : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let U₀ := fromProdBot ((reindexing SimplexCategory.rev).obj K) Δ[0] A
  let F₀ := fromProdBot (edgewiseSubdivision.obj K) Δ[0] E
  have hF₀ : F₀ ≫ q = intervalEnds U₀ (𝟙 K) :=
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
  let V : K _⦋0⦌ → (intervalFamilies q Z₀ U₀ F₀) _⦋0⦌ := fun i =>
    { base := SSet.yonedaEquiv.symm i
      low := SSet.const ((q ≫ fst A K).app _ (η i))
      interval := SSet.const (η i)
      interval_comp := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [intervalEnds, lift_fst, comp_const, Category.assoc, const_comp]
        · rw [intervalEnds, lift_snd, Category.assoc, const_comp, hη,
            show SSet.yonedaEquiv.symm i = SSet.const i from SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, yonedaEquiv_const]), comp_const, comp_const]
      low_restrict := NatTrans.ext (funext fun d =>
        ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
      interval_restrict := NatTrans.ext (funext fun d =>
        ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim) }
  obtain ⟨s, hs, hsV⟩ := exists_section hq hF₀ V (fun i => SSet.yonedaEquiv.apply_symm_apply i)
    fun i m z hz w => by
      refine Eq.mp (congrArg (IsFibrewiseInitialOver (q ≫ snd A K) (𝟙 K)) ?_) (hinit i)
      exact (const_app_vertex _ _).symm
  let toPt : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[0] := fun X =>
    lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
  refine ⟨toPt _ ≫ lowPart s, toPt _ ≫ intervalPart s, ?_, fun i => ?_⟩
  · rw [Category.assoc, intervalPart_comp, hs, intervalEnds]
    simp only [toPt, comp_lift, lift_fst_assoc, Category.id_comp, Category.comp_id]
    refine congrArg₂ lift ?_ rfl
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp, ← Category.assoc, comp_lift,
      Category.comp_id]
    exact congrArg (fun t => lift (leftEnds K) t ≫ lowPart s)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · let w : (edgewiseSubdivision.obj (Δ[0] : SSet.{u})) _⦋0⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
    let wp : (edgewiseSubdivision.obj (Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌ :=
      (w, SSet.stdSimplex.obj₀Equiv.symm 0)
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (map_intervalPart s i) (op ⦋0⦌)) wp
    rw [hsV] at e
    refine Eq.trans ?_ (e.trans (const_app_vertex _ _))
    refine congrArg ((intervalPart s).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
    · exact (edgewise_map_symm_app i w).symm
    · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

end InfinityCat
