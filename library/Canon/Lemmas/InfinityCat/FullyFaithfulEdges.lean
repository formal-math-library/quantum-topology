import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Fully faithful functors on homotopy categories

A fully faithful functor is full on homotopy categories, and the inclusion of a full subcategory
of a quasicategory is full and faithful there.

## Main results

* `InfinityCat.exists_homMk_map_eq_of_isFullyFaithful`;
* `InfinityCat.full_mapHomotopyCategory_ι`, `InfinityCat.faithful_mapHomotopyCategory_ι`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet SSet.InitialVertex

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The cylinder of a map into a mapping space has constant ends. -/
theorem uncurry_homSpaceFst_ends {x y : C _⦋0⦌} {T : SSet.{u}} (m : T ⟶ C.homSpace x y) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ uncurry (m ≫ homSpaceFst C x y) =
        SSet.const x ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 T) ≫ uncurry (m ≫ homSpaceFst C x y) =
        SSet.const y := by
  have key : ∀ z : Δ[1] _⦋0⦌,
      lift (SSet.const z) (𝟙 T) ≫ uncurry (m ≫ homSpaceFst C x y) =
        (m ≫ homSpaceFst C x y) ≫ lift (SSet.const z) (𝟙 _) ≫ (ihom.ev Δ[1]).app C := fun z => by
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  have h := homSpaceFst_condition C x y
  have h₀ := congrArg (fun t => m ≫ t ≫ fst _ _) h
  have h₁ := congrArg (fun t => m ≫ t ≫ snd _ _) h
  simp only [Category.assoc, lift_fst, lift_snd] at h₀ h₁
  rw [key, key]
  simp only [Category.assoc]
  exact ⟨h₀.trans (by ext d z; rfl), h₁.trans (by ext d z; rfl)⟩

/-- A fully faithful functor is full on homotopy categories: every edge between two values has
the class of the image of an edge. -/
theorem exists_homMk_map_eq_of_isFullyFaithful [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SSet.Quasicategory.IsFullyFaithful f) {x y : C _⦋0⦌}
    (e : Edge (f.app _ x) (f.app _ y)) :
    ∃ e' : Edge x y, Truncated.HomotopyCategory.homMk (e'.map f).toTruncated =
      Truncated.HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨g, -, ⟨H⟩⟩ := hf x y
  let v₀ : Δ[0] ⟶ D.homSpace (f.app _ x) (f.app _ y) :=
    homSpaceLift (fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm e.edge)
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_zero])
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_one])
  let w : Δ[0] ⟶ C.homSpace x y := v₀ ≫ g
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) t
  let P : (Δ[1] : SSet.{u}) ⟶ D.homSpace (f.app _ x) (f.app _ y) :=
    lift (t ≫ v₀) (𝟙 _) ≫ H.h
  let Q : Δ[1] ⊗ Δ[1] ⟶ D := uncurry (P ≫ homSpaceFst D _ _)
  have hK : ∀ z : Δ[1] _⦋0⦌, (SSet.const z : Δ[0] ⟶ Δ[1]) ≫ t = 𝟙 Δ[0] :=
    fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _
  have hQ : ∀ (z : Δ[1] _⦋0⦌) (r : Δ[0] ⟶ D.homSpace (f.app _ x) (f.app _ y)),
      (SSet.const z : Δ[0] ⟶ Δ[1]) ≫ P = r →
      lift (𝟙 _) (SSet.const z) ≫ Q = j ≫ uncurry (r ≫ homSpaceFst D _ _) := by
    intro z r hr
    subst hr
    rw [Category.assoc, uncurry_natural_left, lift_whiskerLeft_assoc, SSet.comp_const]
  have hP : ∀ z : Δ[1] _⦋0⦌,
      (SSet.const z : Δ[0] ⟶ Δ[1]) ≫ P = v₀ ≫ lift (𝟙 _) (SSet.const z) ≫ H.h := fun z => by
    rw [comp_lift_assoc, comp_lift_assoc, reassoc_of% (hK z)]
    simp only [Category.comp_id, SSet.comp_const]
  have hP₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ P =
      w ≫ SSet.Quasicategory.mapHomSpace f x y :=
    (hP _).trans ((congrArg (v₀ ≫ ·) H.h₀).trans (Category.assoc _ _ _).symm)
  have hP₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ P = v₀ :=
    (hP _).trans ((congrArg (v₀ ≫ ·) H.h₁).trans (Category.comp_id _))
  let K : (Δ[1] : SSet.{u}) ⟶ C := j ≫ uncurry (w ≫ homSpaceFst C x y)
  have hends : ∀ (i : Fin 2),
      K.app _ (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          uncurry (w ≫ homSpaceFst C x y)) := fun i => by
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
      (show (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ K = _ by
        rw [comp_lift_assoc, Category.comp_id, hK]))
    rw [SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  let e' : Edge x y := Edge.mk (SSet.yonedaEquiv K)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp, hends,
        (uncurry_homSpaceFst_ends w).1, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply,
        ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp, hends,
        (uncurry_homSpaceFst_ends w).2, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply,
        ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply])
  refine ⟨e', CobordismGeneral.Localisation.homMk_eq_of_square Q _ _ ?_ ?_ ?_ ?_⟩
  · rw [hQ _ _ hP₀, Category.assoc, show SSet.Quasicategory.mapHomSpace f x y ≫
      homSpaceFst D (f.app _ x) (f.app _ y) = homSpaceFst C x y ≫ (ihom Δ[1]).map f from
      pullback.lift_fst _ _ _, ← Category.assoc w, uncurry_natural_right]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)
  · rw [hQ _ _ hP₁, show v₀ ≫ homSpaceFst D _ _ = curry _ from pullback.lift_fst _ _ _,
      uncurry_curry, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · exact (uncurry_homSpaceFst_ends P).1
  · exact (uncurry_homSpaceFst_ends P).2

/-- An edge lies in a full subcategory as soon as its ends do. -/
theorem edge_mem_fullSubcomplex_of_mem {P : Set (C _⦋0⦌)} {x y : C _⦋0⦌} (e : Edge x y) (hx : x ∈ P)
    (hy : y ∈ P) : e.edge ∈ (fullSubcomplex C P).obj (op ⦋1⦌) := by
  intro v
  obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  match i with
  | 0 =>
    rw [← SimplexCategory.δ_one_eq_const]
    exact Set.mem_of_eq_of_mem e.src_eq hx
  | 1 =>
    rw [← SimplexCategory.δ_zero_eq_const]
    exact Set.mem_of_eq_of_mem e.tgt_eq hy

/-- An edge between two objects of a full subcategory lies in it. -/
theorem exists_map_ι_eq {P : Set (C _⦋0⦌)}
    {x y : (fullSubcomplex C P : SSet.{u}) _⦋0⦌} (e : Edge (X := C) x.1 y.1) :
    ∃ e' : Edge x y, e'.map (fullSubcomplex C P).ι = e :=
  ⟨Edge.mk ⟨e.edge, edge_mem_fullSubcomplex_of_mem e ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    ((vertex_mem_fullSubcomplex_iff _).1 y.2)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    Edge.ext rfl⟩

/-- The inclusion of a full subcategory is faithful on homotopy categories. -/
theorem homMk_eq_of_map_ι_eq [C.Quasicategory] {P : Set (C _⦋0⦌)}
    {x y : (fullSubcomplex C P : SSet.{u}) _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopyCategory.homMk (e.map (fullSubcomplex C P).ι).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map (fullSubcomplex C P).ι).toTruncated) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fullSubcomplex C P).ι) (Edge.id y.1)
    (e'.map (fullSubcomplex C P).ι)).2 (by
      rw [h]
      exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj C) y.1)).trans (Category.comp_id _))
  have hs : s.simplex ∈ (fullSubcomplex C P).obj (op ⦋2⦌) := by
    intro v
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ i :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    obtain ⟨k, w, hw⟩ : ∃ (k : Fin 3) (w : ⦋0⦌ ⟶ ⦋1⦌),
        SimplexCategory.const ⦋0⦌ ⦋2⦌ i = w ≫ SimplexCategory.δ k ∧ (k = 2 ∨ k = 1) := by
      fin_cases i
      · exact ⟨2, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, by decide⟩
      · exact ⟨2, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, by decide⟩
      · exact ⟨1, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, by decide⟩
    rw [hw.1, op_comp, Functor.map_comp_apply]
    rcases hw.2 with rfl | rfl
    · rw [show C.map (SimplexCategory.δ 2).op s.simplex = e.edge.1 from s.d₂]
      exact e.edge.2 w
    · rw [show C.map (SimplexCategory.δ 1).op s.simplex = e'.edge.1 from s.d₁]
      exact e'.edge.2 w
  have t : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk ⟨s.simplex, hs⟩
    (Subtype.ext s.d₂) (Subtype.ext s.d₀) (Subtype.ext s.d₁)
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj (fullSubcomplex C P : SSet.{u})) y).symm).trans
      (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated))

/-- The inclusion of a full subcategory is full on homotopy categories. -/
theorem full_mapHomotopyCategory_ι [C.Quasicategory] (P : Set (C _⦋0⦌)) :
    (Truncated.mapHomotopyCategory ((truncation 2).map (fullSubcomplex C P).ι)).Full where
  map_surjective := fun {a b} m => by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨d', rfl⟩ := exists_map_ι_eq (x := a) (y := b) d
    exact ⟨Truncated.HomotopyCategory.homMk d'.toTruncated, rfl⟩

/-- The inclusion of a full subcategory is faithful on homotopy categories. -/
theorem faithful_mapHomotopyCategory_ι [C.Quasicategory] (P : Set (C _⦋0⦌)) :
    (Truncated.mapHomotopyCategory ((truncation 2).map (fullSubcomplex C P).ι)).Faithful where
  map_injective := fun {a b m m'} h => by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨d', rfl⟩ := TwoCells.exists_homMk_eq m'
    exact homMk_eq_of_map_ι_eq h

end InfinityCat
