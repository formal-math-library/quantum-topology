import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Horns of last index with a terminal arrow as last edge

Let `F : C ⟶ D` be a functor of quasicategories and `α : F c ⟶ d` a terminal arrow.  A horn of
last index in `D` whose last edge is `α`, together with a lift to `C` of the boundary of its
missing face, extends to a simplex whose missing face lifts to `C`: that is, `α` is Cartesian for
the fibration of the functor `F` over `Δ[1]` (compare Lurie, *Higher topos theory*, Proposition
5.2.2.5).  The lift of the face is found from the terminal arrow after collapsing the cylinder on
it onto the simplex, and the simplex from a cylinder whose last edge is degenerate.

## Main results

* `InfinityCat.IsTerminalArrow.exists_horn_last_extension`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The monotone map from `[1] × [n + 2]` to `[n + 2]` that is the projection except at
`(1, n + 1)`, which goes to `n + 2`. -/
def lastEdgeCollapse (n : ℕ) : Fin 2 × Fin (n + 3) →o Fin (n + 3) where
  toFun x := if x.1 = 1 ∧ x.2.val = n + 1 then Fin.last _ else x.2
  monotone' x y h := by
    have h₁ : x.1.val ≤ y.1.val := h.1
    have h₂ : x.2.val ≤ y.2.val := h.2
    dsimp only
    split_ifs with hx hy hy <;>
      simp only [Fin.le_def, Fin.val_last, Fin.ext_iff, Fin.val_one, not_and] at * <;> omega

/-- At the end `0` the collapse is the projection. -/
theorem lastEdgeCollapse_zero (n : ℕ) (v : Fin (n + 3)) : lastEdgeCollapse n (0, v) = v := by
  change (if (0 : Fin 2) = 1 ∧ v.val = n + 1 then Fin.last (n + 2) else v) = v
  exact if_neg fun h => Fin.zero_ne_one h.1

/-- A value of the collapse other than the last vertex is the value of the projection, and at the
end `1` it is not the vertex before the last. -/
theorem lastEdgeCollapse_eq {n : ℕ} {x : Fin 2 × Fin (n + 3)} {v : Fin (n + 3)}
    (hv : v ≠ Fin.last _) (h : lastEdgeCollapse n x = v) :
    x.2 = v ∧ ¬(x.1 = 1 ∧ v.val = n + 1) := by
  change (if _ then _ else _) = _ at h
  split_ifs at h with hx
  · exact absurd h.symm hv
  · exact ⟨h, fun h' => hx ⟨h'.1, h.symm ▸ h'.2⟩⟩

variable {n : ℕ}

/-- The horn lies in the boundary. -/
theorem horn_last_le_boundary :
    (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 2] := fun _ _ hx hs =>
  (mem_horn_iff _ _).1 hx (Set.eq_univ_of_forall fun i => Or.inl (hs i))

/-- The collapse as a map of simplicial sets. -/
noncomputable abbrev collapseMap (n : ℕ) : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] :=
  mapOfPair (lastEdgeCollapse n)

/-- The last face sends a vertex to the vertex of the same number. -/
theorem asOrderHom_δ_last_app (k : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj k)
    (i : Fin (k.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (Fin.last (n + 2))).app k x) i =
      (stdSimplex.asOrderHom x i).castSucc :=
  Fin.succAbove_last_apply _

/-- The end `0` of the cylinder collapses to itself. -/
theorem endIncl_zero_collapseMap : endIncl 0 Δ[n + 2] ≫ collapseMap.{u} n = 𝟙 _ := by
  ext k x
  exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => lastEdgeCollapse_zero n _)))

/-- The collapse keeps the cylinder on the horn in the horn. -/
theorem range_collapseMap_horn :
    Subfunctor.range ((Δ[1] : SSet.{u}) ◁ (Λ[n + 2, Fin.last (n + 2)] :
      (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ collapseMap n) ≤ Λ[n + 2, Fin.last (n + 2)] := by
  rintro k _ ⟨x, rfl⟩
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 ((mem_horn_iff _ _).1 x.2.2)
  refine (mem_horn_iff _ _).2 ((Set.ne_univ_iff_exists_notMem _).2 ⟨v, ?_⟩)
  rintro (⟨i, hi⟩ | hi)
  · exact hv (Or.inl ⟨i, (lastEdgeCollapse_eq (fun e => hv (Or.inr e)) hi).1⟩)
  · exact hv (Or.inr hi)

/-- The collapse of the cylinder on the horn, into the horn. -/
noncomputable def collapseHorn (n : ℕ) :
    Δ[1] ⊗ (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  Subcomplex.lift _ range_collapseMap_horn

/-- The collapse sends the end `1` into the horn: it misses the vertex before the last. -/
theorem range_collapseMap_end :
    Subfunctor.range (endIncl 1 Δ[n + 2] ≫ collapseMap.{u} n) ≤ Λ[n + 2, Fin.last (n + 2)] := by
  rintro k _ ⟨x, rfl⟩
  refine (mem_horn_iff _ _).2 ((Set.ne_univ_iff_exists_notMem _).2 ⟨⟨n + 1, by omega⟩, ?_⟩)
  rintro (⟨i, hi⟩ | hi)
  · exact (lastEdgeCollapse_eq (fun e => by simp [Fin.ext_iff] at e) hi).2 ⟨rfl, rfl⟩
  · exact absurd (congrArg Fin.val hi) (by simp)

/-- The collapse of the end `1`, into the horn. -/
noncomputable def collapseEnd (n : ℕ) :
    (Δ[n + 2] : SSet.{u}) ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  Subcomplex.lift _ range_collapseMap_end

/-- The boundary of the last face lies in the horn. -/
theorem range_boundary_δ_last :
    Subfunctor.range (∂Δ[n + 1].ι ≫ stdSimplex.δ.{u} (Fin.last (n + 2))) ≤
      Λ[n + 2, Fin.last (n + 2)] := by
  rintro k _ ⟨x, rfl⟩
  have hx : ¬Function.Surjective (stdSimplex.asOrderHom x.1) := x.2
  simp only [Function.Surjective, not_forall, not_exists] at hx
  obtain ⟨v, hv⟩ := hx
  refine (mem_horn_iff _ _).2 ((Set.ne_univ_iff_exists_notMem _).2 ⟨v.castSucc, ?_⟩)
  rintro (⟨i, hi⟩ | hi)
  · exact hv i (Fin.castSucc_injective _ ((asOrderHom_δ_last_app k x.1 i).symm.trans hi))
  · exact (Fin.castSucc_lt_last v).ne hi

/-- The boundary of the last face, as a map into the horn. -/
noncomputable def faceBoundary (n : ℕ) :
    (∂Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, Fin.last (n + 2)] :=
  Subcomplex.lift _ range_boundary_δ_last

/-- The collapse sends the end `0` of the cylinder on the horn to the horn itself. -/
theorem endIncl_zero_collapseHorn :
    endIncl 0 (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ≫ collapseHorn n = 𝟙 _ := by
  rw [← cancel_mono (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι,
    Category.assoc, collapseHorn, Subcomplex.lift_ι, ← endIncl_naturality_assoc,
    endIncl_zero_collapseMap, Category.comp_id, Category.id_comp]

/-- The collapse agrees with that of the end `1`. -/
theorem endIncl_one_collapseHorn :
    endIncl 1 (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ≫ collapseHorn n =
      (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ collapseEnd n := by
  rw [← cancel_mono (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι,
    Category.assoc, Category.assoc, collapseHorn, collapseEnd, Subcomplex.lift_ι,
    Subcomplex.lift_ι, ← endIncl_naturality_assoc]

namespace IsTerminalArrow

/-- The lift of the missing face, with a cylinder from it to the collapsed end. -/
theorem exists_face_cylinder [Quasicategory D] {F : C ⟶ D}
    (s₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (t₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ D)
    (h : faceBoundary n ≫ t₀ = s₀ ≫ F)
    (hlast : ∀ e : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋1⦌,
      (e.1 0).val = n + 1 → (e.1 1).val = n + 2 →
      IsTerminalArrow F (s₀.app _ (boundaryVertex n (Fin.last (n + 1)))) (t₀.app _ e)) :
    ∃ (s : Δ[n + 1] ⟶ C) (l : Δ[1] ⊗ Δ[n + 1] ⟶ D), ∂Δ[n + 1].ι ≫ s = s₀ ∧
      (Δ[1] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ l =
        (Δ[1] : SSet.{u}) ◁ faceBoundary n ≫ collapseHorn n ≫ t₀ ∧
      endIncl 0 _ ≫ l = s ≫ F ∧
      endIncl 1 _ ≫ l = stdSimplex.δ (Fin.last (n + 2)) ≫ collapseEnd n ≫ t₀ := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨s, l, hs, hl, hl₀, hl₁⟩ := exists_terminal_arrow_boundary (F := fst C Δ[0] ≫ F)
    (fun c e => LocalizationExistence.isInvertibleEdge_app F (isInvertibleEdge_map_const c))
    (stdSimplex.δ (Fin.last (n + 2)) ≫ collapseEnd n ≫ t₀) (SSet.const pt) s₀
    ((Δ[1] : SSet.{u}) ◁ faceBoundary n ≫ collapseHorn n ≫ t₀)
    (by
      rw [lift_fst_assoc, ← h]
      change endIncl 0 _ ≫ _ = _
      rw [← endIncl_naturality_assoc, reassoc_of% endIncl_zero_collapseHorn])
    (by
      change endIncl 1 _ ≫ _ = _
      rw [← endIncl_naturality_assoc, reassoc_of% endIncl_one_collapseHorn]
      rfl)
    (by
      rw [show memberAt (fst C Δ[0] ≫ F) _ = F from
        (lift_fst_assoc _ _ _).trans (Category.id_comp F)]
      refine hlast ((collapseHorn n).app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
        (faceBoundary n).app _ ((∂Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (boundaryVertex n (Fin.last (n + 1)))))) ?_ ?_
      · change (lastEdgeCollapse n (0, stdSimplex.asOrderHom
          ((stdSimplex.δ (Fin.last (n + 2))).app _ _) 0)).val = _
        rw [lastEdgeCollapse_zero]
        exact congrArg Fin.val (asOrderHom_δ_last_app _ _ _)
      · exact congrArg Fin.val (if_pos ⟨rfl, congrArg Fin.val (asOrderHom_δ_last_app _ _ _)⟩))
  exact ⟨s, l, hs, hl, hl₀.trans (lift_fst_assoc _ _ _), hl₁⟩

/-- A cylinder on the horn and a cylinder on the last face glue on the boundary. -/
theorem exists_boundary_glue {W : SSet.{u}}
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ W) (g : Δ[n + 1] ⟶ W)
    (h : faceBoundary n ≫ f = ∂Δ[n + 1].ι ≫ g) :
    ∃ φ : (∂Δ[n + 2] : SSet.{u}) ⟶ W,
      Subcomplex.homOfLE horn_last_le_boundary ≫ φ = f ∧
        boundary.ι (Fin.last (n + 2)) ≫ φ = g := by
  let δl : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2] := stdSimplex.δ (Fin.last (n + 2))
  let B : (Δ[n + 2] : SSet.{u}).Subcomplex := Subfunctor.range δl
  have hface : stdSimplex.face.{u} {Fin.last (n + 2)}ᶜ = B :=
    (stdSimplex.face_singleton_compl _).trans (Subcomplex.range_eq_ofSimplex δl).symm
  have hT : (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex) ≤ Λ[n + 2, Fin.last (n + 2)] ⊔ B := by
    rw [boundary_eq_iSup]
    refine iSup_le fun j => ?_
    by_cases hj : j = Fin.last (n + 2)
    · subst hj
      exact le_sup_of_le_right hface.le
    · refine le_sup_of_le_left ?_
      rw [horn_eq_iSup _ (Fin.last (n + 2))]
      exact le_iSup (fun j : ({Fin.last (n + 2)}ᶜ : Set _) => stdSimplex.face {j.1}ᶜ) ⟨j, hj⟩
  have : Mono δl := inferInstanceAs (Mono (stdSimplex.δ _))
  have hg : ∀ (k : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj k),
      (inv (Subcomplex.toRange δl) ≫ g).app k ⟨δl.app k x, ⟨x, rfl⟩⟩ = g.app k x := fun k x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange δl) g) k) x
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_glue (W := W) (Λ[n + 2, Fin.last (n + 2)]) B ∂Δ[n + 2] hT
    f (inv (Subcomplex.toRange δl) ≫ g) (fun k x hA hB => by
      obtain ⟨x', rfl⟩ := hB
      have hx' : x' ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj k := by
        intro hsurj
        refine (mem_horn_iff _ _).1 hA (Set.eq_univ_of_forall fun v => ?_)
        induction v using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast v =>
          obtain ⟨i, hi⟩ := hsurj v
          exact Or.inl ⟨i, (asOrderHom_δ_last_app k x' i).trans (congrArg Fin.castSucc hi)⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h k) ⟨x', hx'⟩).trans (hg k x').symm)
  refine ⟨φ, ?_, ?_⟩
  · ext k x
    exact hφ₁ k x.1 _ x.2
  · ext k x
    refine Eq.trans ?_ ((hφ₂ k (δl.app k x) ?_ ⟨x, rfl⟩).trans (hg k x))
    · refine congrArg (φ.app k) (Subtype.ext ?_)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (boundary.ι_ι.{u} (n := n + 1) (Fin.last (n + 2))) k) x
    · exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (boundary.ι_ι.{u} (n := n + 1) (Fin.last (n + 2))) k) x) ▸
          ((boundary.ι (Fin.last (n + 2))).app k x).2

/-- The collapsed cylinder on the horn has an invertible edge over the last vertex. -/
theorem isInvertibleEdge_collapseHorn {X : SSet.{u}} [Quasicategory X]
    (t₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X)
    (v : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌) (hv : (v.1 0).val = n + 2) :
    X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ collapseHorn n ≫ t₀)) := by
  refine Eq.mpr (congrArg X.IsInvertibleEdge ?_)
    (LocalizationExistence.isInvertibleEdge_app t₀ (isInvertibleEdge_map_const v))
  refine congrArg (t₀.app _) (Subtype.ext ?_)
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => ?_)))
  exact if_neg fun h => absurd (h.2.symm.trans hv) (by simp)

/-- **A horn whose last edge is a terminal arrow extends, with a lift of its missing face.** -/
theorem exists_horn_last_extension [Quasicategory D] {F : C ⟶ D}
    (s₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (t₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ D)
    (h : faceBoundary n ≫ t₀ = s₀ ≫ F)
    (hlast : ∀ e : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋1⦌,
      (e.1 0).val = n + 1 → (e.1 1).val = n + 2 →
      IsTerminalArrow F (s₀.app _ (boundaryVertex n (Fin.last (n + 1)))) (t₀.app _ e)) :
    ∃ (s : Δ[n + 1] ⟶ C) (t : Δ[n + 2] ⟶ D), ∂Δ[n + 1].ι ≫ s = s₀ ∧
      (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ t = t₀ ∧
        stdSimplex.δ (Fin.last (n + 2)) ≫ t = s ≫ F := by
  obtain ⟨s, l, hs, hl, hl₀, hl₁⟩ := exists_face_cylinder s₀ t₀ h hlast
  obtain ⟨G, hGΛ, hGB⟩ := exists_boundary_glue (curry (collapseHorn n ≫ t₀)) (curry l) (by
    rw [← curry_natural_left, ← curry_natural_left, hl])
  let g : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ D := uncurry G
  have hgΛ : (Δ[1] : SSet.{u}) ◁ Subcomplex.homOfLE horn_last_le_boundary ≫ g =
      collapseHorn n ≫ t₀ := by
    rw [← uncurry_natural_left, hGΛ, uncurry_curry]
  have hgB : (Δ[1] : SSet.{u}) ◁ boundary.ι (Fin.last (n + 2)) ≫ g = l := by
    rw [← uncurry_natural_left, hGB, uncurry_curry]
  have hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (∂Δ[n + 2] : SSet.{u})) ≫ g =
      ∂Δ[n + 2].ι ≫ collapseEnd n ≫ t₀ := by
    refine boundary.hom_ext fun j => ?_
    change boundary.ι j ≫ endIncl 1 _ ≫ g = _
    rw [endIncl_naturality_assoc, boundary.ι_ι_assoc]
    by_cases hj : j = Fin.last (n + 2)
    · subst hj
      rw [hgB, hl₁]
    · rw [← horn.ι_ι_assoc _ j hj,
        show boundary.ι j = horn.ι _ j hj ≫ Subcomplex.homOfLE horn_last_le_boundary from
          (cancel_mono ∂Δ[n + 2].ι).1 (by
            rw [boundary.ι_ι, Category.assoc]
            exact (horn.ι_ι _ j hj).symm),
        MonoidalCategory.whiskerLeft_comp, Category.assoc, hgΛ, ← endIncl_naturality_assoc,
        reassoc_of% endIncl_one_collapseHorn]
  obtain ⟨l', hl', -⟩ := exists_extension_one_of_invertible ∂Δ[n + 2]
    (fun v => by simp [boundary_obj_eq_univ]) g (collapseEnd n ≫ t₀) hgw fun m b _ hbA => by
      let v₀ := (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b
      have hv : stdSimplex.asOrderHom v₀ 0 = Fin.last (n + 2) := by
        have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra hs
          exact hbA hs
        obtain ⟨i, hi⟩ := hsurj (Fin.last _)
        exact le_antisymm (Fin.le_last _)
          (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.le_last i))
      have hvΛ : v₀ ∈ (Λ[n + 2, Fin.last (n + 2)] :
          (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by simp [horn_obj_zero]
      refine Eq.mpr (congrArg D.IsInvertibleEdge ?_)
        (isInvertibleEdge_collapseHorn t₀ ⟨v₀, hvΛ⟩ (congrArg Fin.val hv))
      rw [← hgΛ, lift_whiskerLeft_assoc]
      refine congrArg (fun φ => SSet.yonedaEquiv (lift (𝟙 Δ[1]) φ ≫ g)) ?_
      ext k x
      rfl
  refine ⟨s, endIncl 0 _ ≫ l', hs, ?_, ?_⟩
  · rw [endIncl_naturality_assoc,
      ← Subcomplex.homOfLE_ι horn_last_le_boundary,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hl', hgΛ,
      reassoc_of% endIncl_zero_collapseHorn]
  · rw [endIncl_naturality_assoc, ← boundary.ι_ι (Fin.last (n + 2)),
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hl', hgB, hl₀]

end IsTerminalArrow

end InfinityCat
