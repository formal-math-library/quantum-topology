import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.HigherCat.AlgGamma
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Mapping cylinders over the simplices of a base

For a map `r : W ⟶ B` and `y : K ⟶ B` the family `W_y` is the pullback of `W` to `K`; its
cylinder glues `W_y ⊗ Δ[1]` at the end `0` to `K`. The cylinder has the end `1` and, for each
simplicial subset `D` of `K`, the part over `D`. A map on `W ⊗ Δ[1]` that is `v ∘ r` at the end
`0` gives compatible maps out of all cylinders.

## Main definitions and results

* `InfinityCat.MappingFamily.family`, `InfinityCat.MappingFamily.cylinder`.
* `InfinityCat.MappingFamily.top`, `InfinityCat.MappingFamily.part`, with their membership
  criteria.
* `InfinityCat.MappingFamily.cylinderMap`, `InfinityCat.MappingFamily.desc`.
* `InfinityCat.MappingFamily.skeleton_stdSimplex`: the skeleton of a simplex below its dimension
  is the boundary.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MappingFamily

variable {W B K K' S : SSet.{u}}

/-- The pullback of `W` along a map to the base. -/
abbrev family (r : W ⟶ B) (y : K ⟶ B) : (W ⊗ K).Subcomplex :=
  eqLocus (fst W K ≫ r) (snd W K ≫ y)

/-- The projection of the pullback to its base. -/
abbrev toBase (r : W ⟶ B) (y : K ⟶ B) : (family r y : SSet.{u}) ⟶ K :=
  (family r y).ι ≫ snd W K

/-- The projection of the pullback to the family. -/
abbrev toFamily (r : W ⟶ B) (y : K ⟶ B) : (family r y : SSet.{u}) ⟶ W :=
  (family r y).ι ≫ fst W K

/-- The mapping cylinder of the projection to the base. -/
noncomputable def cylinder (r : W ⟶ B) (y : K ⟶ B) : SSet.{u} :=
  pushout (ι₀ : (family r y : SSet.{u}) ⟶ (family r y : SSet.{u}) ⊗ Δ[1]) (toBase r y)

variable (r : W ⟶ B) (y : K ⟶ B)

/-- The cylinder part. -/
noncomputable def inl : (family r y : SSet.{u}) ⊗ Δ[1] ⟶ cylinder r y := pushout.inl _ _

/-- The base part. -/
noncomputable def inr : K ⟶ cylinder r y := pushout.inr _ _

/-- The two parts agree at the end `0`. -/
theorem ι₀_inl : ι₀ ≫ inl r y = toBase r y ≫ inr r y := pushout.condition

theorem isPushout_app (Δ : SimplexCategoryᵒᵖ) :
    IsPushout ((ι₀ : (family r y : SSet.{u}) ⟶ _).app Δ) ((toBase r y).app Δ)
      ((inl r y).app Δ) ((inr r y).app Δ) :=
  (IsPushout.of_hasPushout (ι₀ : (family r y : SSet.{u}) ⟶ _) (toBase r y)).map
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj Δ)

/-- The end `0` is a copy of the family. -/
theorem ι₀_app (Δ : SimplexCategoryᵒᵖ) (w : (family r y : SSet.{u}).obj Δ) :
    (ι₀ : (family r y : SSet.{u}) ⟶ _).app Δ w = (w, endSimplex Δ 0) := rfl

/-- The end `1` is a copy of the family. -/
theorem ι₁_app (Δ : SimplexCategoryᵒᵖ) (w : (family r y : SSet.{u}).obj Δ) :
    (ι₁ : (family r y : SSet.{u}) ⟶ _).app Δ w = (w, endSimplex Δ 1) := rfl

variable {r y}

theorem ι₀_injective (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((ι₀ : (family r y : SSet.{u}) ⟶ _).app Δ) :=
  fun _ _ h => congrArg Prod.fst h

/-- Every simplex of the cylinder comes from one of the two parts. -/
theorem eq_inl_or_eq_inr {Δ : SimplexCategoryᵒᵖ} (c : (cylinder r y).obj Δ) :
    (∃ x, (inl r y).app Δ x = c) ∨ ∃ k, (inr r y).app Δ k = c :=
  Types.eq_or_eq_of_isPushout (isPushout_app r y Δ) c

theorem inr_injective (Δ : SimplexCategoryᵒᵖ) : Function.Injective ((inr r y).app Δ) :=
  Types.pushoutCocone_inr_injective_of_isColimit (isPushout_app r y Δ).isColimit
    (ι₀_injective Δ)

/-- A simplex of the cylinder part meets the base part only at the end `0`. -/
theorem inl_eq_inr_iff {Δ : SimplexCategoryᵒᵖ} (x : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ)
    (k : K.obj Δ) :
    (inl r y).app Δ x = (inr r y).app Δ k ↔
      x.2 = endSimplex Δ 0 ∧ (toBase r y).app Δ x.1 = k := by
  refine (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (isPushout_app r y Δ).isColimit
    (ι₀_injective Δ) x k).trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨x.1, (ι₀_app r y Δ x.1).trans (Prod.ext rfl h.symm), rfl⟩

/-- Away from the end `0` the cylinder part is embedded. -/
theorem eq_of_inl_eq {Δ : SimplexCategoryᵒᵖ} {x x' : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ}
    (h : (inl r y).app Δ x = (inl r y).app Δ x') (hx : x.2 ≠ endSimplex Δ 0) : x = x' := by
  classical
  let κ : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ →
      Option (((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ) :=
    fun z => if z.2 = endSimplex Δ 0 then none else some z
  have hw : (ι₀ : (family r y : SSet.{u}) ⟶ _).app Δ ≫ ↾κ =
      (toBase r y).app Δ ≫ ↾(fun _ => none) := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    exact if_pos rfl
  let k := (isPushout_app r y Δ).desc (↾κ) (↾(fun _ => none)) hw
  have hk : ∀ z, k ((inl r y).app Δ z) = κ z := fun z =>
    ConcreteCategory.congr_hom ((isPushout_app r y Δ).inl_desc _ _ hw) z
  have hκ : κ x = κ x' := by rw [← hk, ← hk, h]
  simp only [κ, if_neg hx] at hκ
  split_ifs at hκ
  exact Option.some.inj hκ

variable (r y)

/-- The end `1` of the cylinder. -/
noncomputable def top : (cylinder r y).Subcomplex := Subcomplex.range (ι₁ ≫ inl r y)

/-- The part of the cylinder over a simplicial subset of the base. -/
noncomputable def part (D : K.Subcomplex) : (cylinder r y).Subcomplex :=
  (D.preimage (fst _ Δ[1] ≫ toBase r y)).image (inl r y) ⊔ D.image (inr r y)

variable {r y}

theorem inl_mem_top {Δ : SimplexCategoryᵒᵖ} (x : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ) :
    (inl r y).app Δ x ∈ (top r y).obj Δ ↔ x.2 = endSimplex Δ 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := eq_of_inl_eq (x := (ι₁ : (family r y : SSet.{u}) ⟶ _).app Δ w) hw
      (endSimplex_zero_ne_one Δ).symm
    rw [← h]
    rfl
  · intro h
    exact ⟨x.1, congrArg ((inl r y).app Δ) ((ι₁_app r y Δ x.1).trans (Prod.ext rfl h.symm))⟩

theorem inr_notMem_top {Δ : SimplexCategoryᵒᵖ} (k : K.obj Δ) :
    (inr r y).app Δ k ∉ (top r y).obj Δ := by
  rintro ⟨w, hw⟩
  exact endSimplex_zero_ne_one Δ ((inl_eq_inr_iff _ k).1 hw).1.symm

theorem inr_mem_part {D : K.Subcomplex} {Δ : SimplexCategoryᵒᵖ} (k : K.obj Δ) :
    (inr r y).app Δ k ∈ (part r y D).obj Δ ↔ k ∈ D.obj Δ := by
  constructor
  · rintro (⟨x, hx, hxk⟩ | ⟨k', hk', hkk⟩)
    · obtain ⟨-, rfl⟩ := (inl_eq_inr_iff x k).1 hxk
      exact hx
    · rwa [← inr_injective Δ hkk]
  · exact fun h => Or.inr ⟨k, h, rfl⟩

theorem inl_mem_part {D : K.Subcomplex} {Δ : SimplexCategoryᵒᵖ}
    (x : ((family r y : SSet.{u}) ⊗ Δ[1]).obj Δ) :
    (inl r y).app Δ x ∈ (part r y D).obj Δ ↔ (toBase r y).app Δ x.1 ∈ D.obj Δ := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  by_cases hx : x.2 = endSimplex Δ 0
  · exact (inr_mem_part _).1 ((inl_eq_inr_iff x _).2 ⟨hx, rfl⟩ ▸ h)
  · rcases h with ⟨x', hx', hxx⟩ | ⟨k, hk, hxk⟩
    · rwa [eq_of_inl_eq hxx.symm hx]
    · exact absurd ((inl_eq_inr_iff x k).1 hxk.symm).1 hx

variable (r y)

theorem top_sup_part_top : top r y ⊔ part r y ⊤ = ⊤ := by
  refine top_le_iff.1 fun Δ c _ => ?_
  rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inr ((inl_mem_part x).2 (Set.mem_univ _))
  · exact Or.inr ((inr_mem_part k).2 (Set.mem_univ _))

theorem part_mono : Monotone (part r y) := fun D D' h => by
  exact sup_le_sup (Subcomplex.image_monotone (inl r y) fun _ _ hx => h _ hx)
    (Subcomplex.image_monotone (inr r y) h)

theorem part_bot : part r y (⊥ : K.Subcomplex) = ⊥ := by
  refine le_bot_iff.1 fun Δ c hc => ?_
  rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · exact (inl_mem_part x).1 hc
  · exact (inr_mem_part k).1 hc

theorem part_iSup {ι : Sort*} (D : ι → K.Subcomplex) :
    part r y (⨆ i, D i) = ⨆ i, part r y (D i) := by
  refine le_antisymm (fun Δ c hc => ?_) (iSup_le fun i => part_mono r y (le_iSup D i))
  rw [Subfunctor.iSup_obj]
  rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj D Δ) ▸ (inl_mem_part x).1 hc)
    exact Set.mem_iUnion.2 ⟨i, (inl_mem_part x).2 hi⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj D Δ) ▸ (inr_mem_part k).1 hc)
    exact Set.mem_iUnion.2 ⟨i, (inr_mem_part k).2 hi⟩

theorem part_sup (D D' : K.Subcomplex) : part r y (D ⊔ D') = part r y D ⊔ part r y D' := by
  refine le_antisymm (fun Δ c hc => ?_)
    (sup_le (part_mono r y le_sup_left) (part_mono r y le_sup_right))
  rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · exact ((inl_mem_part x).1 hc).imp (inl_mem_part x).2 (inl_mem_part x).2
  · exact ((inr_mem_part k).1 hc).imp (inr_mem_part k).2 (inr_mem_part k).2

section Map

variable (g : K' ⟶ K)

/-- The pullback of a pullback of the family maps to it. -/
noncomputable def familyMap : (family r (g ≫ y) : SSet.{u}) ⟶ (family r y : SSet.{u}) :=
  Subcomplex.lift ((family r (g ≫ y)).ι ≫ W ◁ g) (by
    rintro Δ _ ⟨w, rfl⟩
    exact w.2)

/-- The map of cylinders over a map of bases. -/
noncomputable def cylinderMap : cylinder r (g ≫ y) ⟶ cylinder r y :=
  pushout.map _ _ _ _ (familyMap r y g ▷ Δ[1]) g (familyMap r y g) (ι₀_comp _) rfl

@[reassoc]
theorem inl_cylinderMap :
    inl r (g ≫ y) ≫ cylinderMap r y g = familyMap r y g ▷ Δ[1] ≫ inl r y :=
  pushout.inl_desc _ _ _

@[reassoc]
theorem inr_cylinderMap : inr r (g ≫ y) ≫ cylinderMap r y g = g ≫ inr r y :=
  pushout.inr_desc _ _ _

theorem cylinderMap_app_inl {Δ : SimplexCategoryᵒᵖ}
    (x : ((family r (g ≫ y) : SSet.{u}) ⊗ Δ[1]).obj Δ) :
    (cylinderMap r y g).app Δ ((inl r (g ≫ y)).app Δ x) =
      (inl r y).app Δ ((familyMap r y g).app Δ x.1, x.2) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inl_cylinderMap r y g) Δ) x

theorem cylinderMap_app_inr {Δ : SimplexCategoryᵒᵖ} (k : K'.obj Δ) :
    (cylinderMap r y g).app Δ ((inr r (g ≫ y)).app Δ k) = (inr r y).app Δ (g.app Δ k) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (inr_cylinderMap r y g) Δ) k

/-- The map of cylinders keeps the end `1`. -/
theorem top_le_preimage : top r (g ≫ y) ≤ (top r y).preimage (cylinderMap r y g) := by
  rintro Δ _ ⟨w, rfl⟩
  refine (congrArg (fun c => c ∈ (top r y).obj Δ) (cylinderMap_app_inl r y g _)).mpr ?_
  exact (inl_mem_top _).2 rfl

/-- The part over a simplicial subset pulls back to the part over its preimage. -/
theorem part_preimage (D : K.Subcomplex) :
    (part r y D).preimage (cylinderMap r y g) = part r (g ≫ y) (D.preimage g) := by
  ext Δ c
  rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · refine Iff.trans ?_ (inl_mem_part (D := D.preimage g) x).symm
    exact ((congrArg (fun c => c ∈ (part r y D).obj Δ) (cylinderMap_app_inl r y g x)).to_iff).trans
      (inl_mem_part _)
  · refine Iff.trans ?_ (inr_mem_part (D := D.preimage g) k).symm
    exact ((congrArg (fun c => c ∈ (part r y D).obj Δ) (cylinderMap_app_inr r y g k)).to_iff).trans
      (inr_mem_part _)

/-- Outside the end `1` the image of the map of cylinders is the part over the image of `g`. -/
theorem top_sup_image :
    top r y ⊔ (⊤ : (cylinder r (g ≫ y)).Subcomplex).image (cylinderMap r y g) =
      top r y ⊔ part r y (Subcomplex.range g) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rintro Δ _ ⟨c, -, rfl⟩
    rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · rw [cylinderMap_app_inl]
      exact Or.inr ((inl_mem_part _).2 ⟨_, rfl⟩)
    · rw [cylinderMap_app_inr]
      exact Or.inr ((inr_mem_part _).2 ⟨_, rfl⟩)
  · refine le_trans (fun Δ c hc => ?_) le_sup_right
    rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨k', hk'⟩ := (inl_mem_part x).1 hc
      have hw : (x.1.1.1, k') ∈ (family r (g ≫ y)).obj Δ :=
        x.1.2.trans (congrArg (y.app Δ) hk'.symm)
      exact ⟨(inl r (g ≫ y)).app Δ (⟨(x.1.1.1, k'), hw⟩, x.2), trivial,
        (cylinderMap_app_inl r y g _).trans (congrArg ((inl r y).app Δ)
          (Prod.ext (Subtype.ext (Prod.ext rfl hk')) rfl))⟩
    · obtain ⟨k', hk'⟩ := (inr_mem_part k).1 hc
      exact ⟨(inr r (g ≫ y)).app Δ k', trivial,
        (cylinderMap_app_inr r y g k').trans (congrArg ((inr r y).app Δ) hk')⟩

end Map

section Desc

variable (h : W ⊗ Δ[1] ⟶ S) (v : B ⟶ S) (hv : ι₀ ≫ h = r ≫ v)

include hv in
theorem desc_condition : (ι₀ : (family r y : SSet.{u}) ⟶ _) ≫ toFamily r y ▷ Δ[1] ≫ h =
    toBase r y ≫ y ≫ v := by
  rw [ι₀_comp_assoc, hv]
  ext Δ w
  exact congrArg (v.app Δ) w.2

/-- The map out of the cylinder given by a map on `W ⊗ Δ[1]` and one on the base. -/
noncomputable def desc : cylinder r y ⟶ S :=
  pushout.desc (toFamily r y ▷ Δ[1] ≫ h) (y ≫ v) (desc_condition r y h v hv)

@[reassoc]
theorem inl_desc : inl r y ≫ desc r y h v hv = toFamily r y ▷ Δ[1] ≫ h := pushout.inl_desc _ _ _

@[reassoc]
theorem inr_desc : inr r y ≫ desc r y h v hv = y ≫ v := pushout.inr_desc _ _ _

/-- The maps out of the cylinders are compatible with the maps of cylinders. -/
theorem cylinderMap_desc (g : K' ⟶ K) :
    cylinderMap r y g ≫ desc r y h v hv = desc r (g ≫ y) h v hv := by
  apply pushout.hom_ext
  · change inl r (g ≫ y) ≫ _ = inl r (g ≫ y) ≫ _
    rw [inl_cylinderMap_assoc, inl_desc, inl_desc]
    rfl
  · change inr r (g ≫ y) ≫ _ = inr r (g ≫ y) ≫ _
    rw [inr_cylinderMap_assoc, inr_desc, inr_desc, Category.assoc]

end Desc

/-- The skeleton of a simplex below its dimension is its boundary. -/
theorem skeleton_stdSimplex (n : ℕ) :
    (Δ[n] : SSet.{u}).skeleton n = ∂Δ[n] := by
  rw [stdSimplex.eq_boundary_iff]
  refine ⟨?_, fun htop => ?_⟩
  · rcases n with _ | n
    · intro Δ x hx
      exact absurd (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hx
    · rw [boundary_eq_iSup]
      refine iSup_le fun i => ?_
      rw [stdSimplex.face_singleton_compl]
      exact ofSimplex_le_skeleton _ _ (Nat.lt_succ_self n)
  · have h : (stdSimplex.objEquiv.symm (𝟙 _) : (Δ[n] : SSet.{u}) _⦋n⦌) ∈
        (Δ[n] : SSet.{u}).nonDegenerate n := stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono _
          |>.2 inferInstance
    have hlt := (mem_skeleton_obj_iff_of_nonDegenerate (X := (Δ[n] : SSet.{u})) ⟨_, h⟩ n).1
      (htop ▸ Set.mem_univ _)
    exact Nat.lt_irrefl n hlt

end InfinityCat.MappingFamily
