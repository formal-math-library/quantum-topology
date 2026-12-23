import Canon.Lemmas.InfinityCat.CoherentBottom
import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing

/-!
# Coproducts in coherent nerves

Let `m'` be an object of a simplicial category with maps from the `m i` that identify every
simplex of maps out of `m'` with the family of its composites.  The slice of the coherent nerve
under the vertex of `m'` is isomorphic to the slice under the discrete diagram of the vertices of
the `m i`, so that diagram has a strongly initial cocone.

## Main results

* `CoherentNerve.exists_isStronglyInitial_coproduct`: the theorem.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.altSlice Limits

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace BottomTransfer

variable {ι : Type w} {m : ι → C} {m' : C} (T : BottomTransfer m m')

/-- A transfer takes equal families to equal simplices. -/
theorem sigma_map_eq {y y' : C} (hy : y = y') {d : SimplexCategoryᵒᵖ}
    (s : ∀ i, (sHom (m i) y).obj d) (s' : ∀ i, (sHom (m i) y').obj d)
    (h : ∀ i, (⟨m i, y, s i⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m i, y', s' i⟩) :
    (⟨m', y, T.map s⟩ : Σ A B : C, (sHom A B).obj d) = ⟨m', y', T.map s'⟩ := by
  subst hy
  obtain rfl : s = s' := funext fun i => by
    simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h i
  rfl

/-- A map with a new bottom only depends on the maps. -/
theorem nerveMap_eq_of_eq {L : SSet.{max u v}} {i₀ : ι} {h h' : ι → (L ⟶ SimplicialNerve C)}
    {τ τ' : L ⟶ Δ[1]} (H : IsConstantAtZero m i₀ h τ) (H' : IsConstantAtZero m i₀ h' τ')
    (hh : ∀ i, h i = h' i) (ht : τ = τ') : T.nerveMap H = T.nerveMap H' := by
  obtain rfl : h = h' := funext hh
  subst ht
  rfl

end BottomTransfer

namespace Coproduct

variable {J : Type (max u v)} {m : J → C} {m' : C} (inc : ∀ j, m j ⟶ m')

/-- Composition with one of the maps into `m'`. -/
noncomputable def restrict (j : J) : BottomTransfer (fun _ : PUnit.{max u v + 1} => m') (m j) where
  map {y d} s := sComp (constSimplex (inc j) d) (s PUnit.unit)
  map_map {y d d'} θ s := by rw [sComp_map, map_constSimplex]
  map_sComp {y z d} s t := (sComp_assoc _ _ t).symm

variable (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
  Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)

/-- The map out of `m'` with given composites. -/
noncomputable def pairing : BottomTransfer m m' where
  map {y d} s := Function.surjInv (hinc y d).2 s
  map_map {y d d'} θ s := (hinc y d').1 (by
    refine (Function.surjInv_eq (hinc y d').2 _).trans (funext fun j => ?_)
    refine Eq.trans ?_ ((sComp_map θ _ _).trans
      (congrArg (sComp · _) (map_constSimplex (inc j) θ)))
    congr 1
    exact (congrFun (Function.surjInv_eq (hinc y d).2 s) j).symm)
  map_sComp {y z d} s t := (hinc z d).1 (by
    refine (Function.surjInv_eq (hinc z d).2 _).trans (funext fun j => ?_)
    refine Eq.trans ?_ (sComp_assoc _ _ _)
    congr 1
    exact (congrFun (Function.surjInv_eq (hinc y d).2 s) j).symm)

theorem restrict_pairing {y : C} {d : SimplexCategoryᵒᵖ} (s : ∀ j, (sHom (m j) y).obj d)
    (j : J) : ((restrict inc j).map fun _ => (pairing inc hinc).map s) = s j :=
  congrFun (Function.surjInv_eq (hinc y d).2 s) j

theorem pairing_restrict {y : C} {d : SimplexCategoryᵒᵖ} (x : (sHom m' y).obj d) :
    ((pairing inc hinc).map fun j => (restrict inc j).map fun _ => x) = x :=
  (hinc y d).1 (Function.surjInv_eq (hinc y d).2 _)

variable {Z : SSet.{max u v}}

/-- A simplex of a cylinder over the vertex `0` is in the bottom end. -/
theorem eq_bottom {A : SSet.{max u v}} {d : SimplexCategoryᵒᵖ}
    (x : (A ⊗ Δ[1] : SSet.{max u v}).obj d) (hx : ∀ a, thr.{v, max u v} (snd A Δ[1]) x a = 0) :
    x = ι₀.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => hx ⟨i⟩))))

/-- A simplex of a cylinder over the vertex `1` is in the top end. -/
theorem eq_top {A : SSet.{max u v}} {d : SimplexCategoryᵒᵖ}
    (x : (A ⊗ Δ[1] : SSet.{max u v}).obj d) (hx : ∀ a, thr.{v, max u v} (snd A Δ[1]) x a = 1) :
    x = ι₁.app d x.1 :=
  Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => hx ⟨i⟩))))

variable {n : C} {G : ((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C}
  {v' : Z ⟶ SimplicialNerve C}

/-- The cylinder of a map to the slice under a vertex is constant over `0`. -/
theorem app_zero (h₀ : ι₀ ≫ G = fst _ Z ≫ SSet.const (vertexOf n)) {d : SimplexCategoryᵒᵖ}
    (x : (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{v, max u v} (snd _ _) x a = 0) :
    G.app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf n) := by
  rw [eq_bottom x hx]
  exact congrArg (fun φ => φ.app d x.1) h₀

/-- The cylinder of a map to a slice is the vertex over `1`. -/
theorem app_one (h₁ : ι₁ ≫ G = snd _ Z ≫ v') {d : SimplexCategoryᵒᵖ}
    (x : (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1]).obj d)
    (hx : ∀ a, thr.{v, max u v} (snd _ _) x a = 1) : G.app d x = v'.app d x.1.2 := by
  conv_lhs => rw [eq_top x hx]
  exact congrArg (fun φ => φ.app d x.1) h₁

/-- The cylinder under `m'` can take a new bottom. -/
theorem isConstantAtZero_one
    (h₀ : ι₀ ≫ G = fst _ Z ≫ SSet.const (vertexOf n)) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => n) PUnit.unit (fun _ => G) (snd _ _) :=
  ⟨fun _ _ x hx => app_zero h₀ x hx, fun _ _ _ _ => rfl⟩

variable {Gs : J → (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C)} (j₀ : J)

/-- A family of cylinders with one vertex can be paired. -/
theorem isConstantAtZero_family
    (h₀ : ∀ j, ι₀ ≫ Gs j = fst _ Z ≫ SSet.const (vertexOf (m j)))
    (h₁ : ∀ j, ι₁ ≫ Gs j = snd _ Z ≫ v') :
    BottomTransfer.IsConstantAtZero m j₀ Gs (snd _ _) :=
  ⟨fun j _ x hx => app_zero (h₀ j) x hx,
    fun j _ x hx => (app_one (h₁ j) x hx).trans (app_one (h₁ j₀) x hx).symm⟩

/-- The end over `0` of a map with a new bottom is constant. -/
theorem ι₀_nerveMap {κ : Type w} {k : κ → C} {k' : C} (T : BottomTransfer k k') {i₀ : κ}
    {h : κ → (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C)}
    (H : BottomTransfer.IsConstantAtZero k i₀ h (snd _ _)) :
    ι₀ ≫ T.nerveMap H = fst _ Z ≫ SSet.const (vertexOf k') := by
  ext d x
  exact T.nerveMap_app_of_zero H (ι₀.app d x) fun _ => rfl

/-- The end over `1` of a map with a new bottom is unchanged. -/
theorem ι₁_nerveMap {κ : Type w} {k : κ → C} {k' : C} (T : BottomTransfer k k') {i₀ : κ}
    {h : κ → (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C)}
    (H : BottomTransfer.IsConstantAtZero k i₀ h (snd _ _))
    (h₁ : ι₁ ≫ h i₀ = snd _ Z ≫ v') : ι₁ ≫ T.nerveMap H = snd _ Z ≫ v' := by
  ext d x
  exact (T.nerveMap_app_of_one H (ι₁.app d x) fun _ => rfl).trans
    (congrArg (fun φ => φ.app d x) h₁)

/-- Pairing undoes restriction. -/
theorem nerveMap_pairing_restrict (h₀ : ι₀ ≫ G = fst _ Z ≫ SSet.const (vertexOf m'))
    (H : BottomTransfer.IsConstantAtZero m j₀
      (fun j => (restrict inc j).nerveMap (isConstantAtZero_one h₀)) (snd _ _)) :
    (pairing inc hinc).nerveMap H = G := by
  refine (pairing inc hinc).nerveMap_eq H G (fun d x hx => app_zero h₀ x hx) (fun d x hx => ?_) ?_
  · exact (restrict inc j₀).nerveMap_app_of_one _ x hx
  · intro d x a b ha hb d' w
    let s := ((isConstantAtZero_one h₀).isBottomed x).leg ha hb w PUnit.unit
    have hy : (((restrict inc j₀).nerveMap (isConstantAtZero_one h₀)).app d x).obj ⟨b⟩ =
        (G.app d x).obj ⟨b⟩ :=
      congrArg (fun s : Σ A B : C, (sHom A B).obj d' => s.2.1)
        (((restrict inc j₀).functor_sigma ((isConstantAtZero_one h₀).isBottomed x) a b
          (ha ▸ Fin.zero_le _) w).trans ((restrict inc j₀).sigma_bottomApp_zero_one ha hb _ _ _))
    refine ((pairing inc hinc).sigma_map_eq hy _ (fun j => (restrict inc j).map fun _ => s)
      fun j => BottomTransfer.leg_eq_map H j (restrict inc j) (isConstantAtZero_one h₀) rfl x ha hb
        w).trans ?_
    rw [pairing_restrict]
    exact mk_sCast _ _ _

/-- Restriction undoes pairing. -/
theorem nerveMap_restrict_pairing
    (h₀ : ∀ j, ι₀ ≫ Gs j = fst _ Z ≫ SSet.const (vertexOf (m j)))
    (h₁ : ∀ j, ι₁ ≫ Gs j = snd _ Z ≫ v') (j : J)
    (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => m') PUnit.unit
      (fun _ => (pairing inc hinc).nerveMap (isConstantAtZero_family j₀ h₀ h₁)) (snd _ _)) :
    (restrict inc j).nerveMap H = Gs j := by
  refine (restrict inc j).nerveMap_eq H _ (fun d x hx => app_zero (h₀ j) x hx) (fun d x hx => ?_) ?_
  · exact ((pairing inc hinc).nerveMap_app_of_one _ x hx).trans
      ((app_one (h₁ j₀) x hx).trans (app_one (h₁ j) x hx).symm)
  · intro d x a b ha hb d' w
    let s := ((isConstantAtZero_family j₀ h₀ h₁).isBottomed x).leg ha hb w
    have hy : (((pairing inc hinc).nerveMap (isConstantAtZero_family j₀ h₀ h₁)).app d x).obj ⟨b⟩ =
        ((Gs j₀).app d x).obj ⟨b⟩ :=
      congrArg (fun s : Σ A B : C, (sHom A B).obj d' => s.2.1)
        (((pairing inc hinc).functor_sigma ((isConstantAtZero_family j₀ h₀ h₁).isBottomed x) a b
          (ha ▸ Fin.zero_le _) w).trans ((pairing inc hinc).sigma_bottomApp_zero_one ha hb _ _ _))
    refine ((restrict inc j).sigma_map_eq hy _ (fun _ => (pairing inc hinc).map s)
      fun _ => BottomTransfer.leg_eq_map H PUnit.unit (pairing inc hinc)
        (isConstantAtZero_family j₀ h₀ h₁) rfl x ha hb w).trans ?_
    rw [restrict_pairing]
    exact mk_sCast _ _ _

end Coproduct

open Coproduct in
/-- An object with one map to every object, in every dimension, is the vertex of a colimit of the
empty diagram. -/
theorem exists_isStronglyInitial_forget_of_isEmpty [Quasicategory (SimplicialNerve C)]
    {J : Type (max u v)} [IsEmpty J] {m' : C}
    (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Unique ((sHom m' y).obj d))
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      (altSlice.forget p).app _ c = vertexOf m' := by
  have hJ := coproductIsCoproduct fun _ : J => (Δ[0] : SSet.{max u v})
  obtain ⟨g, hg, -⟩ := altSlice.exists_glue hJ p (𝟙 (SimplicialNerve C))
    (fun j => isEmptyElim j.as) (fun j => isEmptyElim j.as) fun i => isEmptyElim i.as
  have : IsIso (altSlice.forget p) := ⟨g,
    altSlice.glue_ext hJ p _ _ (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp])
      (fun j => isEmptyElim j.as),
    hg⟩
  have hf : (altSlice.forget p).app _ (g.app _ (vertexOf m')) = vertexOf m' :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (vertexOf m')) hg
  exact ⟨g.app _ (vertexOf m'), (isStronglyInitial_app_iff_of_trivialFibration
    (φ := altSlice.forget p) (fun _ _ _ _ => inferInstance) _).1
      (hf.symm ▸ isStronglyInitial_of_initial m' hi _ rfl), hf⟩

open Coproduct in
/-- The slice under the vertex of a strict coproduct is the slice under the family, compatibly
with the projections; a cylinder goes to the family of its composites with the maps `inc j`. -/
theorem exists_isIso_coproduct {J : Type (max u v)} (j₀ : J) {m : J → C} {m' : C}
    (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C)
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j))) :
    ∃ φ : altSlice (SSet.const (vertexOf m') : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶
      altSlice p, IsIso φ ∧ φ ≫ altSlice.forget p = altSlice.forget _ ∧
        ∀ (j : J) {Z : SSet.{max u v}} (H : ((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C)
          (v : Z ⟶ SimplicialNerve C) (h₀ : ι₀ ≫ H = fst _ Z ≫ SSet.const (vertexOf m'))
          (h₁ : ι₁ ≫ H = snd _ Z ≫ v),
          (altSlice.lift H v h₀ h₁ ≫ φ) ≫
              restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) (hp j) =
            altSlice.lift ((restrict inc j).nerveMap (isConstantAtZero_one h₀)) v (ι₀_nerveMap _ _)
              (ι₁_nerveMap _ _ h₁) := by
  let E : J → SSet.{max u v} := fun _ => Δ[0]
  have hJ := coproductIsCoproduct E
  let one : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (vertexOf m')
  -- from the vertex to the family
  obtain ⟨G, v₁, g₀, g₁, hG⟩ := exists_lift_eq (𝟙 (altSlice one))
  let a : ∀ j : Discrete J,
      altSlice one ⟶ altSlice ((Cofan.mk (∐ E) (Sigma.ι E)).ι.app j ≫ p) := fun j =>
    altSlice.lift ((restrict inc j.as).nerveMap (isConstantAtZero_one g₀)) v₁
      ((ι₀_nerveMap _ _).trans (congrArg (_ ≫ ·) (hp j.as).symm)) (ι₁_nerveMap _ _ g₁)
  obtain ⟨φ, hφv, hφ⟩ := altSlice.exists_glue hJ p v₁ a (fun j => lift_forget' _ _ _ _) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨(rfl : i = j)⟩⟩
    exact (congrArg _ (restrictTo_eq_id ((Discrete.functor E).map_id _) _)).trans
      (Category.comp_id _))
  -- from the family to the vertex
  choose Gs vs s₀ s₁ hGs using fun j : Discrete J =>
    exists_lift_eq (restrictTo ((Cofan.mk (∐ E) (Sigma.ι E)).ι.app j) (rfl : _ ≫ p = _))
  have hvs : ∀ j, vs j = altSlice.forget p := fun j => by
    have := congrArg (· ≫ altSlice.forget _) (hGs j)
    simpa only [lift_forget', restrictTo_forget] using this
  have t₀ : ∀ j : J, ι₀ ≫ Gs ⟨j⟩ = fst _ _ ≫ SSet.const (vertexOf (m j)) := fun j =>
    (s₀ ⟨j⟩).trans (congrArg (_ ≫ ·) (hp j))
  have t₁ : ∀ j : J, ι₁ ≫ Gs ⟨j⟩ = snd _ _ ≫ altSlice.forget p := fun j => by rw [s₁, hvs]
  have HF : BottomTransfer.IsConstantAtZero m j₀ (fun j => Gs (Discrete.mk j))
      (snd ((Δ[0] : SSet.{max u v}) ⊗ altSlice p) Δ[1]) :=
    isConstantAtZero_family (Gs := fun j => Gs (Discrete.mk j)) (v' := altSlice.forget p) j₀ t₀ t₁
  have f₀ : ι₀ ≫ (pairing inc hinc).nerveMap HF =
      fst _ (altSlice p) ≫ SSet.const (vertexOf m') := ι₀_nerveMap _ HF
  have f₁ : ι₁ ≫ (pairing inc hinc).nerveMap HF = snd _ (altSlice p) ≫ altSlice.forget p :=
    ι₁_nerveMap (pairing inc hinc) HF (t₁ j₀)
  obtain ⟨F, hF⟩ : ∃ F, F = (pairing inc hinc).nerveMap HF := ⟨_, rfl⟩
  replace f₀ : ι₀ ≫ F = fst _ (altSlice p) ≫ SSet.const (vertexOf m') := hF ▸ f₀
  replace f₁ : ι₁ ≫ F = snd _ (altSlice p) ≫ altSlice.forget p := hF ▸ f₁
  let ψ : altSlice p ⟶ altSlice one := altSlice.lift F (altSlice.forget p) f₀ f₁
  have hφj : ∀ j : J, ((Δ[0] : SSet.{max u v}) ◁ φ) ▷ Δ[1] ≫ Gs ⟨j⟩ =
      (restrict inc j).nerveMap (isConstantAtZero_one g₀) := fun j => by
    have := (congrArg (φ ≫ ·) (hGs ⟨j⟩)).trans (hφ ⟨j⟩)
    rw [altSlice.comp_lift] at this
    exact (eq_of_lift_eq this).1
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    rw [altSlice.comp_lift, ← hG]
    congr 1
    rw [hF]
    refine (BottomTransfer.comp_nerveMap _ _ _).trans ?_
    have H : BottomTransfer.IsConstantAtZero m j₀
        (fun j => (restrict inc j).nerveMap (isConstantAtZero_one g₀)) (snd _ _) :=
      isConstantAtZero_family j₀ (fun j => ι₀_nerveMap _ _) fun j => ι₁_nerveMap _ _ g₁
    exact ((pairing inc hinc).nerveMap_eq_of_eq _ H hφj rfl).trans
      (nerveMap_pairing_restrict inc hinc j₀ g₀ H)
  have hψF : ((Δ[0] : SSet.{max u v}) ◁ ψ) ▷ Δ[1] ≫ G = F := by
    have := (congrArg (ψ ≫ ·) hG).trans (Category.comp_id ψ)
    rw [altSlice.comp_lift] at this
    exact (eq_of_lift_eq this).1
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    refine altSlice.glue_ext hJ p _ _ ?_ fun ⟨j⟩ => ?_
    · rw [Category.assoc, hφv, Category.id_comp]
      have := congrArg (ψ ≫ · ≫ altSlice.forget one) hG
      simp only [lift_forget', Category.id_comp] at this
      rw [this]
      exact lift_forget' _ _ _ _
    · rw [Category.assoc, hφ, Category.id_comp, ← hGs ⟨j⟩, altSlice.comp_lift]
      congr 1
      · refine (BottomTransfer.comp_nerveMap _ _ _).trans ?_
        have H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{max u v + 1} => m') PUnit.unit
            (fun _ => (pairing inc hinc).nerveMap HF) (snd _ _) :=
          isConstantAtZero_one (ι₀_nerveMap (pairing inc hinc) HF)
        exact ((restrict inc j).nerveMap_eq_of_eq _ H (fun _ => hψF.trans hF) rfl).trans
          (nerveMap_restrict_pairing (Gs := fun j => Gs (Discrete.mk j))
            (v' := altSlice.forget p) inc hinc j₀ t₀ t₁ j H)
      · rw [hvs ⟨j⟩]
        have := congrArg (ψ ≫ · ≫ altSlice.forget one) hG
        simp only [lift_forget', Category.id_comp] at this
        rw [this]
        exact lift_forget' _ _ _ _
  have hv₁ : v₁ = altSlice.forget one := by
    have := congrArg (· ≫ altSlice.forget one) hG
    simpa only [lift_forget', Category.id_comp] using this
  refine ⟨φ, ⟨ψ, hφψ, hψφ⟩, hφv.trans hv₁, fun j Z H v h₀ h₁ => ?_⟩
  have e := (congrArg (altSlice.lift H v h₀ h₁ ≫ ·) hG).trans (Category.comp_id _)
  rw [altSlice.comp_lift] at e
  obtain ⟨eG, ev⟩ := eq_of_lift_eq e
  refine ((congrArg ((altSlice.lift H v h₀ h₁ ≫ φ) ≫ ·) (restrictTo_comp_eq
    (p := p) (Sigma.ι E j) (𝟙 _) (Category.id_comp _) rfl
      ((Category.id_comp _).trans (hp j))).symm).trans ?_)
  rw [Category.assoc, ← Category.assoc φ]
  refine (congrArg (fun x => altSlice.lift H v h₀ h₁ ≫ x ≫ _) (hφ ⟨j⟩)).trans ?_
  rw [← Category.assoc, altSlice.comp_lift, altSlice.lift_restrictTo]
  congr 1
  rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight, Category.id_comp,
    BottomTransfer.comp_nerveMap]
  exact (restrict inc j).nerveMap_eq_of_eq _ _ (fun _ => eG) rfl

/-- **Coproducts in coherent nerves.**  If composition with the maps `inc j` identifies the maps
out of `m'` with families of maps out of the `m j`, strictly, then the discrete diagram of the
vertices of the `m j` has a strongly initial cocone with vertex that of `m'`. -/
theorem exists_isStronglyInitial_forget_coproduct [Quasicategory (SimplicialNerve C)]
    {J : Type (max u v)} {m : J → C} {m' : C} (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C)
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j))) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      (altSlice.forget p).app _ c = vertexOf m' := by
  rcases isEmpty_or_nonempty J with hem | ⟨⟨j₀⟩⟩
  · exact exists_isStronglyInitial_forget_of_isEmpty (fun y d =>
      { default := Function.surjInv (hinc y d).2 isEmptyElim
        uniq := fun x => (hinc y d).1 (funext isEmptyElim) }) p
  obtain ⟨φ, _, hφ, -⟩ := exists_isIso_coproduct j₀ inc hinc p hp
  refine ⟨φ.app _ _, (isStronglyInitial_app_iff_of_trivialFibration (φ := φ)
    (fun _ _ _ _ => inferInstance) _).2 (HomInitial.isStronglyInitial_identity (vertexOf m')), ?_⟩
  rw [← NatTrans.comp_app_apply, hφ]
  exact SSet.yonedaEquiv_const _

/-- A strict coproduct has a strongly initial cocone under its family. -/
theorem exists_isStronglyInitial_coproduct [Quasicategory (SimplicialNerve C)]
    {J : Type (max u v)} {m : J → C} {m' : C} (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C)
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j))) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c :=
  let ⟨c, hc, _⟩ := exists_isStronglyInitial_forget_coproduct inc hinc p hp
  ⟨c, hc⟩

end CoherentNerve
