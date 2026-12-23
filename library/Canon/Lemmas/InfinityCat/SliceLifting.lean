import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Maps into the alternative slice and their liftings

A map `Z ⟶ C^{p/}` is the same as a pair of a cylinder `(K ⊗ Z) ⊗ Δ[1] ⟶ C` and an apex map
`Z ⟶ C` with the prescribed ends, for an arbitrary simplicial set `Z`.  So a trivial fibration
`F : C ⟶ D` induces a trivial fibration of slices.

## Main definitions and results

* `InfinityCat.altSlice.lift`, `InfinityCat.altSlice.exists_lift_eq`: maps into the slice.
* `InfinityCat.glueEnds`: a map out of a cylinder on a subcomplex together with both ends of
  the whole cylinder.
* `InfinityCat.altSlice.trivialFibrations_postcomp`: composition with a trivial fibration is a
  trivial fibration of slices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C D : SSet.{u}}

namespace altSlice

variable {p : K ⟶ C} {Z Z' : SSet.{u}}

/-- The map to the slice given by a cylinder and an apex map. -/
noncomputable def lift (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C) (h₀ : ι₀ ≫ G = fst K Z ≫ p)
    (h₁ : ι₁ ≫ G = snd K Z ≫ v) : Z ⟶ altSlice p where
  app n := ↾fun z ↦ ⟨⟨((K ◁ (yonedaEquiv (n := n.unop)).symm z) ▷ Δ[1]) ≫ G,
    (yonedaEquiv (n := n.unop)).symm z ≫ v⟩, by
      constructor
      · rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc]
      · rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ altSlice.obj_ext ?_ ?_
    · change ((K ◁ (yonedaEquiv (n := m.unop)).symm (Z.map φ z)) ▷ Δ[1]) ≫ G =
        ((K ◁ stdSimplex.map φ.unop) ▷ Δ[1]) ≫ ((K ◁ (yonedaEquiv (n := n.unop)).symm z) ▷ Δ[1]) ≫ G
      rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
        yonedaEquiv_symm_naturality_left]
      rfl
    · change (yonedaEquiv (n := m.unop)).symm (Z.map φ z) ≫ v =
        stdSimplex.map φ.unop ≫ (yonedaEquiv (n := n.unop)).symm z ≫ v
      rw [← Category.assoc, yonedaEquiv_symm_naturality_left]
      rfl

/-- Restriction of a map to the slice restricts its cylinder and its apex map. -/
theorem comp_lift (i : Z' ⟶ Z) (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    i ≫ lift G v h₀ h₁ = lift (((K ◁ i) ▷ Δ[1]) ≫ G) (i ≫ v)
      (by rw [ι₀_comp_assoc, h₀, whiskerLeft_fst_assoc])
      (by rw [ι₁_comp_assoc, h₁, whiskerLeft_snd_assoc]) := by
  ext n z
  apply altSlice.obj_ext
  · change ((K ◁ (yonedaEquiv (n := n.unop)).symm (i.app n z)) ▷ Δ[1]) ≫ G =
      ((K ◁ (yonedaEquiv (n := n.unop)).symm z) ▷ Δ[1]) ≫ ((K ◁ i) ▷ Δ[1]) ≫ G
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, yonedaEquiv_symm_comp]
  · change (yonedaEquiv (n := n.unop)).symm (i.app n z) ≫ v =
      (yonedaEquiv (n := n.unop)).symm z ≫ i ≫ v
    rw [← yonedaEquiv_symm_comp, Category.assoc]

/-- Composing a map to the slice with the map induced by `F` composes both its components
with `F`. -/
theorem lift_postcomp (F : C ⟶ D) {p' : K ⟶ D} (hp : p ≫ F = p') (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C)
    (v : Z ⟶ C) (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    lift G v h₀ h₁ ≫ postcomp F hp = lift (G ≫ F) (v ≫ F)
      (by rw [← Category.assoc, h₀, Category.assoc, hp])
      (by rw [← Category.assoc, h₁, Category.assoc]) := by
  ext n z
  exact altSlice.obj_ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Every map to the slice is given by a cylinder and an apex map. -/
theorem exists_lift_eq (f : Z ⟶ altSlice p) :
    ∃ (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C) (h₀ : ι₀ ≫ G = fst K Z ≫ p)
      (h₁ : ι₁ ≫ G = snd K Z ≫ v), lift G v h₀ h₁ = f := by
  obtain ⟨g, rfl⟩ : ∃ g : Z ⟶ coconeSpace p, g ≫ coconeSpaceToAltSlice p = f :=
    ⟨f ≫ inv (coconeSpaceToAltSlice p), by simp⟩
  refine ⟨coconeSpaceCylinder g, g ≫ Limits.pullback.snd _ _, ι₀_coconeSpaceCylinder g,
    ι₁_coconeSpaceCylinder g, ?_⟩
  ext n z
  apply altSlice.obj_ext
  · refine Eq.trans ?_ (coconeSpaceToAltSlice_app_fst (g.app n z)).symm
    rw [← yonedaEquiv_symm_comp, coconeSpaceCylinder_comp]
    rfl
  · refine Eq.trans ?_ (coconeSpaceToAltSlice_app_snd (g.app n z)).symm
    rw [← yonedaEquiv_symm_comp, Category.assoc]
    rfl

/-- Two pairs giving the same map to the slice are equal. -/
theorem eq_of_lift_eq {G G' : (K ⊗ Z) ⊗ Δ[1] ⟶ C} {v v' : Z ⟶ C}
    {h₀ : ι₀ ≫ G = fst K Z ≫ p} {h₁ : ι₁ ≫ G = snd K Z ≫ v}
    {h₀' : ι₀ ≫ G' = fst K Z ≫ p} {h₁' : ι₁ ≫ G' = snd K Z ≫ v'}
    (h : lift G v h₀ h₁ = lift G' v' h₀' h₁') : G = G' ∧ v = v' := by
  have hz : ∀ (n : SimplexCategoryᵒᵖ) (z : Z.obj n),
      ((yonedaEquiv (n := n.unop)).symm z).app n (stdSimplex.objEquiv.symm (𝟙 n.unop)) = z :=
    fun n z ↦ by
      rw [yonedaEquiv_symm_app_objEquiv_symm]
      exact congrFun (congrArg (fun φ : Z.obj n ⟶ Z.obj n ↦ (φ : _ → _)) (Z.map_id n)) z
  constructor
  · ext n ⟨⟨k, z⟩, t⟩
    have h' := congrArg (fun φ : Z ⟶ altSlice p ↦
      (φ.app n z).1.1.app n ((k, stdSimplex.objEquiv.symm (𝟙 n.unop)), t)) h
    change G.app n ((k, ((yonedaEquiv (n := n.unop)).symm z).app n
        (stdSimplex.objEquiv.symm (𝟙 n.unop))), t) =
      G'.app n ((k, ((yonedaEquiv (n := n.unop)).symm z).app n
        (stdSimplex.objEquiv.symm (𝟙 n.unop))), t) at h'
    rw [hz] at h'
    exact h'
  · ext n z
    have h' := congrArg (fun φ : Z ⟶ altSlice p ↦
      (φ.app n z).1.2.app n (stdSimplex.objEquiv.symm (𝟙 n.unop))) h
    change v.app n (((yonedaEquiv (n := n.unop)).symm z).app n _) =
      v'.app n (((yonedaEquiv (n := n.unop)).symm z).app n _) at h'
    rw [hz] at h'
    exact h'

end altSlice

section Glue

variable {B W : SSet.{u}} (S : B.Subcomplex) (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ W) (g₀ g₁ : B ⟶ W)

/-- The simplex of `Δ[1]` in dimension `d` all of whose vertices are `i`. -/
def endSimplex (d : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj d :=
  (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm i)

/-- Simplicial operators keep the constant simplices of `Δ[1]`. -/
theorem map_endSimplex {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (i : Fin 2) :
    (Δ[1] : SSet.{u}).map φ (endSimplex d i) = endSimplex d' i := by
  unfold endSimplex
  rw [← Functor.map_comp_apply]
  rfl

/-- The two constant simplices of `Δ[1]` differ. -/
theorem endSimplex_zero_ne_one (d : SimplexCategoryᵒᵖ) :
    endSimplex.{u} d 0 ≠ endSimplex d 1 := fun h ↦
  absurd (congrArg (fun t : (Δ[1] : SSet.{u}).obj d ↦ (stdSimplex.objEquiv t).toOrderHom 0) h)
    (show (0 : Fin 2) ≠ 1 by decide)

/-- A simplex of the boundary of `Δ[1]` is constant. -/
theorem exists_eq_endSimplex_of_mem_boundary {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d) : ∃ i, t = endSimplex d i := by
  obtain ⟨⟨m⟩⟩ := d
  by_contra hne
  push Not at hne
  refine ht fun i ↦ ?_
  by_contra hi
  push Not at hi
  refine hne (1 - i) (stdSimplex.ext _ _ fun j ↦ ?_)
  change t j = 1 - i
  have key : ∀ a i : Fin 2, a ≠ i → a = 1 - i := by decide
  exact key _ _ (hi j)

open Classical in
/-- The value on a simplex of `B ⊗ Δ[1]` lying in the union of `S ⊗ Δ[1]` and the two ends. -/
noncomputable def glueEndsApp (d : SimplexCategoryᵒᵖ)
    (y : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) : W.obj d :=
  if h₀ : y.1.2 = endSimplex d 0 then g₀.app d y.1.1
  else if h₁ : y.1.2 = endSimplex d 1 then g₁.app d y.1.1
  else G.app d (⟨y.1.1, ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_left fun h ↦ by
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
    fin_cases i
    · exact h₀ hi
    · exact h₁ hi⟩, y.1.2)

/-- A map on the union of `S ⊗ Δ[1]` and the two ends of `B ⊗ Δ[1]` with prescribed parts. -/
theorem exists_glueEnds (h₀ : ι₀ ≫ G = S.ι ≫ g₀) (h₁ : ι₁ ≫ G = S.ι ≫ g₁) :
    ∃ f : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ W,
      (∀ d y, y.1.2 = endSimplex d 0 → f.app d y = g₀.app d y.1.1) ∧
      (∀ d y, y.1.2 = endSimplex d 1 → f.app d y = g₁.app d y.1.1) ∧
      ∀ d y (hy : y.1.1 ∈ S.obj d), f.app d y = G.app d (⟨y.1.1, hy⟩, y.1.2) := by
  have hG₀ : ∀ d (b : (S : SSet.{u}).obj d), G.app d (b, endSimplex d 0) = g₀.app d b.1 :=
    fun d b ↦ congrArg (fun φ : (S : SSet.{u}) ⟶ W ↦ φ.app d b) h₀
  have hG₁ : ∀ d (b : (S : SSet.{u}).obj d), G.app d (b, endSimplex d 1) = g₁.app d b.1 :=
    fun d b ↦ congrArg (fun φ : (S : SSet.{u}) ⟶ W ↦ φ.app d b) h₁
  have hv₀ : ∀ d y, y.1.2 = endSimplex d 0 → glueEndsApp S G g₀ g₁ d y = g₀.app d y.1.1 :=
    fun d y h ↦ dif_pos h
  have hv₁ : ∀ d y, y.1.2 = endSimplex d 1 → glueEndsApp S G g₀ g₁ d y = g₁.app d y.1.1 :=
    fun d y h ↦ (dif_neg fun h' ↦ endSimplex_zero_ne_one d (h'.symm.trans h)).trans (dif_pos h)
  have hv : ∀ d y (hy : y.1.1 ∈ S.obj d),
      glueEndsApp S G g₀ g₁ d y = G.app d (⟨y.1.1, hy⟩, y.1.2) := by
    intro d y hy
    by_cases e₀ : y.1.2 = endSimplex d 0
    · rw [hv₀ d y e₀, e₀]
      exact (hG₀ d ⟨y.1.1, hy⟩).symm
    · by_cases e₁ : y.1.2 = endSimplex d 1
      · rw [hv₁ d y e₁, e₁]
        exact (hG₁ d ⟨y.1.1, hy⟩).symm
      · exact (dif_neg e₀).trans (dif_neg e₁)
  refine ⟨{ app := fun d ↦ ↾(glueEndsApp S G g₀ g₁ d)
            naturality := fun d d' φ ↦ ?_ }, hv₀, hv₁, hv⟩
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  change glueEndsApp S G g₀ g₁ d' _ = W.map φ (glueEndsApp S G g₀ g₁ d y)
  by_cases e₀ : y.1.2 = endSimplex d 0
  · rw [hv₀ d y e₀, hv₀ d' _ ((congrArg _ e₀).trans (map_endSimplex φ 0))]
    exact NatTrans.naturality_apply g₀ φ y.1.1
  · by_cases e₁ : y.1.2 = endSimplex d 1
    · rw [hv₁ d y e₁, hv₁ d' _ ((congrArg _ e₁).trans (map_endSimplex φ 1))]
      exact NatTrans.naturality_apply g₁ φ y.1.1
    · have hy : y.1.1 ∈ S.obj d :=
        ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_left fun h ↦ by
          obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
          fin_cases i
          · exact e₀ hi
          · exact e₁ hi
      rw [hv d y hy]
      refine (hv d' ((S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).map φ y)
        (S.map φ hy)).trans ?_
      exact NatTrans.naturality_apply G φ
        ((⟨y.1.1, hy⟩, y.1.2) : ((S : SSet.{u}) ⊗ Δ[1]).obj d)

end Glue

namespace altSlice

/-- Composition with a trivial fibration is a trivial fibration of slices. -/
theorem trivialFibrations_postcomp {F : C ⟶ D} (hF : trivialFibrations F) {p : K ⟶ C}
    {p' : K ⟶ D} (hp : p ≫ F = p') : trivialFibrations (postcomp F hp) := by
  intro Z' Z i hi
  have hi' : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := exists_lift_eq a
  obtain ⟨H, w, k₀, k₁, rfl⟩ := exists_lift_eq b
  have hsq := sq.w
  rw [lift_postcomp, comp_lift] at hsq
  obtain ⟨hGH, hvw⟩ := eq_of_lift_eq hsq
  have := hF i hi'
  have sqv : CommSq v i F w := ⟨hvw⟩
  let S : (K ⊗ Z).Subcomplex := Subcomplex.range (K ◁ i)
  have hmono : Mono (K ◁ i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨k, z⟩ ⟨k', z'⟩ h
    have hk : k = k' := congrArg Prod.fst h
    have hz : i.app d z = i.app d z' := congrArg Prod.snd h
    exact Prod.ext hk ((mono_iff_injective (i.app d)).1 inferInstance hz)
  let e : K ⊗ Z' ≅ (S : SSet.{u}) := asIso (Subcomplex.toRange (K ◁ i))
  have he : e.hom ≫ S.ι = K ◁ i := Subcomplex.toRange_ι _
  have hge : e.inv ≫ (K ◁ i) = S.ι := by rw [← he, e.inv_hom_id_assoc]
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S ((e.inv ▷ Δ[1]) ≫ G) (fst K Z ≫ p)
    (snd K Z ≫ sqv.lift) (by
      rw [ι₀_comp_assoc, h₀, ← hge, Category.assoc, whiskerLeft_fst_assoc])
    (by
      rw [ι₁_comp_assoc, h₁, ← hge, Category.assoc, whiskerLeft_snd_assoc, sqv.fac_left])
  have hU := hF (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sqG : CommSq f (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι F H := ⟨by
    ext d y
    change F.app d (f.app d y) = H.app d y.1
    rcases (Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2 with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      have hy : y.1 = (y.1.1, endSimplex d j) := Prod.ext rfl hj
      fin_cases j
      · rw [hf₀ d y hj, hy]
        exact ((congrArg (fun φ : K ⊗ Z ⟶ D ↦ φ.app d y.1.1) k₀).trans
          (congrArg (fun φ : K ⊗ Z ⟶ D ↦ φ.app d y.1.1)
            (show fst K Z ≫ p' = (fst K Z ≫ p) ≫ F by rw [Category.assoc, hp]))).symm
      · rw [hf₁ d y hj, hy]
        exact ((congrArg (fun φ : K ⊗ Z ⟶ D ↦ φ.app d y.1.1) k₁).trans
          (congrArg (fun φ : K ⊗ Z ⟶ D ↦ φ.app d y.1.1)
            (show snd K Z ≫ w = (snd K Z ≫ sqv.lift) ≫ F by
              rw [Category.assoc, sqv.fac_right]))).symm
    · rw [hfG d y h]
      obtain ⟨z, hz⟩ := h
      have e' : e.inv.app d ⟨y.1.1, ⟨z, hz⟩⟩ = z := by
        have he' : e.hom.app d z = ⟨y.1.1, ⟨z, hz⟩⟩ := Subtype.ext hz
        rw [← he']
        exact congrArg (fun φ : K ⊗ Z' ⟶ K ⊗ Z' ↦ φ.app d z) e.hom_inv_id
      refine (congrArg (fun x : (K ⊗ Z').obj d ↦ F.app d (G.app d (x, y.1.2))) e').trans ?_
      refine (congrArg (fun φ : (K ⊗ Z') ⊗ Δ[1] ⟶ D ↦ φ.app d (z, y.1.2)) hGH).trans ?_
      exact congrArg (fun x ↦ H.app d (x, y.1.2)) hz⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : (K ⊗ Z).obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := by
    intro d x j
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
    refine (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ ?_
    simp [boundary_obj_eq_univ]
  refine CommSq.HasLift.mk' ⟨lift sqG.lift sqv.lift ?_ ?_, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun φ ↦ φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sqG.fac_left).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ ↦ φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sqG.fac_left).trans
      (hf₁ d _ rfl)
  · rw [comp_lift]
    congr 1
    · ext d ⟨x, t⟩
      have hx : (K ◁ i).app d x ∈ S.obj d := ⟨x, rfl⟩
      refine (congrArg (fun φ ↦ φ.app d ⟨((K ◁ i).app d x, t),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)⟩) sqG.fac_left).trans
          ((hfG d _ hx).trans ?_)
      have he' : e.hom.app d x = ⟨(K ◁ i).app d x, hx⟩ := Subtype.ext rfl
      have e' : e.inv.app d ⟨(K ◁ i).app d x, hx⟩ = x := by
        rw [← he']
        exact congrArg (fun φ : K ⊗ Z' ⟶ K ⊗ Z' ↦ φ.app d x) e.hom_inv_id
      exact congrArg (fun y ↦ G.app d (y, t)) e'
    · exact sqv.fac_left
  · rw [lift_postcomp]
    congr 1
    · exact sqG.fac_right
    · exact sqv.fac_right

end altSlice

end InfinityCat
