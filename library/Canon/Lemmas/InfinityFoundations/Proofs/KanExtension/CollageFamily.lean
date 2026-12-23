import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Maps out of the collage from transformations

For `f : C ⟶ D` a family of maps `Ψ : D ⟶ E` with transformations from maps on `C` to the
restrictions `f ≫ Ψ` comes, up to homotopy of the transformations, from a family of maps out of the
collage of `f`.

## Main definition and result

* `InfinityCat.KanExtensions.unitFamily f Y`: the tautological transformation in the collage.
* `InfinityCat.KanExtensions.exists_collageFamily`: the family of maps out of the collage.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.mapCollage (inclSource inclBase proj toBase timeMap)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} (f : C ⟶ D) (Y : SSet.{u})

/-- The arrows from the objects of `C` to their images in `D` in the collage of `f`, in a constant
family. -/
def unitFamily : (C ⊗ Y) ⊗ Δ[1] ⟶ mapCollage f ⊗ Y :=
  lift ((fst C Y ≫ inclSource f) ▷ Δ[1] ≫ toBase f) (fst _ _ ≫ snd _ _)

theorem ι₀_unitFamily : ι₀ ≫ unitFamily f Y = inclSource f ▷ Y := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [unitFamily, Category.assoc, CartesianMonoidalCategory.lift_fst, ι₀_comp_assoc,
      SSet.mapCollage.ι₀_toBase, Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst]
  · simp [unitFamily]

theorem ι₁_unitFamily : ι₁ ≫ unitFamily f Y = f ▷ Y ≫ inclBase f ▷ Y := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [unitFamily, Category.assoc, CartesianMonoidalCategory.lift_fst, ι₁_comp_assoc,
      SSet.mapCollage.ι₁_toBase]
    simp
  · simp [unitFamily]

theorem unitFamily_proj : unitFamily f Y ≫ proj f ▷ Y = fst _ _ ≫ f ▷ Y := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [unitFamily, SSet.mapCollage.toBase_proj]
  · simp [unitFamily]

variable {f Y} in
/-- A transformation of families of maps out of the collage that is constant on `C` carries the
transformation given by the one to that given by the other. -/
theorem cls_unitFamily_comp [Quasicategory E] {G K : mapCollage f ⊗ Y ⟶ E}
    {a : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E} (a₀ : ι₀ ≫ a = G) (a₁ : ι₁ ≫ a = K) {Φ : C ⊗ Y ⟶ E}
    (ha : inclSource f ▷ Y ▷ Δ[1] ≫ a = fst _ _ ≫ Φ) {b : (D ⊗ Y) ⊗ Δ[1] ⟶ E}
    (hb : inclBase f ▷ Y ▷ Δ[1] ≫ a = b) {Ψ Ψ' : D ⊗ Y ⟶ E} {g₀ g₁ b₀ b₁ k₀ k₁} :
    MapEdge.cls (f := Φ) (g := f ▷ Y ≫ Ψ) (unitFamily f Y ≫ G) g₀ g₁ ≫
        MapEdge.cls (f ▷ Y ▷ Δ[1] ≫ b) b₀ b₁ =
      MapEdge.cls (g := f ▷ Y ≫ Ψ') (unitFamily f Y ≫ K) k₀ k₁ := by
  have sq := MapEdge.cls_square (unitFamily f Y ▷ Δ[1] ≫ a) (g' := Φ) (unitFamily f Y ≫ G)
    (f ▷ Y ▷ Δ[1] ≫ b) (fst _ _ ≫ Φ) (unitFamily f Y ≫ K) g₀ g₁ b₀ b₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) k₀ k₁ (by rw [ι₀_comp_assoc, a₀])
    (by rw [← comp_whiskerRight_assoc, ι₁_unitFamily, comp_whiskerRight_assoc, hb])
    (by rw [← comp_whiskerRight_assoc, ι₀_unitFamily, ha]) (by rw [ι₁_comp_assoc, a₁])
  rwa [MapEdge.cls_fst, Category.id_comp] at sq

/-- The simplices of the family of collages whose vertices have one time. -/
def oneTime : (mapCollage f ⊗ Y).Subcomplex where
  obj m := {z | (∀ i, stdSimplex.asOrderHom z.1.time i = 0) ∨
    ∀ i, stdSimplex.asOrderHom z.1.time i = 1}
  map := by
    rintro m k φ z (hz | hz)
    exacts [Or.inl fun i => hz _, Or.inr fun i => hz _]

variable {f Y}

open Classical in
/-- A transformation to the restriction of a family of maps, as a homotopy on the simplices at one
time that is constant at the time `1`. -/
def oneTimeHomotopy (Ψ : D ⊗ Y ⟶ E) (h : (C ⊗ Y) ⊗ Δ[1] ⟶ E) :
    (oneTime f Y : SSet.{u}) ⊗ Δ[1] ⟶ E where
  app m := ↾fun z => if hz : ∀ i, stdSimplex.asOrderHom z.1.1.1.time i = 0 then
      h.app m ((z.1.1.1.source (𝟙 m) (SSet.mapCollage.time_id f hz), z.1.1.2), z.2)
    else Ψ.app m (z.1.1.1.base, z.1.1.2)
  naturality m k φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    by_cases hz : ∀ i, stdSimplex.asOrderHom z.1.1.1.time i = 0
    · have hz' : ∀ i, stdSimplex.asOrderHom
        (((oneTime f Y : SSet.{u}) ⊗ Δ[1]).map φ z).1.1.1.time i = 0 := fun i => hz _
      refine (dif_pos hz').trans (Eq.trans ?_ (congrArg (E.map φ) (dif_pos hz)).symm)
      refine Eq.trans (congrArg (h.app k) ?_) (NatTrans.naturality_apply h φ _)
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      refine (z.1.1.1.source_congr ?_ _ _).trans (z.1.1.1.map_source (𝟙 m) φ _ ?_).symm
      · rw [Category.comp_id, Category.id_comp]
      · rw [Category.id_comp]
        exact hz'
    · have hz₁ := z.1.2.resolve_left hz
      have hz' : ¬ ∀ i, stdSimplex.asOrderHom
          (((oneTime f Y : SSet.{u}) ⊗ Δ[1]).map φ z).1.1.1.time i = 0 := fun h' =>
        absurd ((hz₁ _).symm.trans (h' 0)) (by decide)
      refine (dif_neg hz').trans (Eq.trans ?_ (congrArg (E.map φ) (dif_neg hz)).symm)
      exact NatTrans.naturality_apply Ψ φ ((z.1.1.1.base, z.1.1.2) : (D ⊗ Y : SSet.{u}).obj m)

variable (f Y) in
/-- The values on `C`, among the simplices at one time. -/
def sourceOneTime : C ⊗ Y ⟶ (oneTime f Y : SSet.{u}) :=
  Subcomplex.lift (inclSource f ▷ Y) (by
    rintro m - ⟨x, rfl⟩
    exact Or.inl fun _ => rfl)

variable (f Y) in
/-- The values on `D`, among the simplices at one time. -/
def baseOneTime : D ⊗ Y ⟶ (oneTime f Y : SSet.{u}) :=
  Subcomplex.lift (inclBase f ▷ Y) (by
    rintro m - ⟨x, rfl⟩
    exact Or.inr fun _ => rfl)

/-- At the time `0` the homotopy is the given transformation. -/
theorem sourceOneTime_oneTimeHomotopy (Ψ : D ⊗ Y ⟶ E) (h : (C ⊗ Y) ⊗ Δ[1] ⟶ E) :
    sourceOneTime f Y ▷ Δ[1] ≫ oneTimeHomotopy Ψ h = h := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine (dif_pos fun _ => rfl).trans (congrArg (h.app m) (Prod.ext (Prod.ext ?_ rfl) rfl))
  exact C.map_id_apply m z.1.1

/-- At the time `1` the homotopy is constant. -/
theorem baseOneTime_oneTimeHomotopy (Ψ : D ⊗ Y ⟶ E) (h : (C ⊗ Y) ⊗ Δ[1] ⟶ E) :
    baseOneTime f Y ▷ Δ[1] ≫ oneTimeHomotopy Ψ h = fst _ _ ≫ Ψ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact dif_neg fun h' => (show (1 : Fin 2) ≠ 0 by decide) (h' 0)

theorem component_baseOneTime (Ψ : D ⊗ Y ⟶ E) (h : (C ⊗ Y) ⊗ Δ[1] ⟶ E) (v : (D ⊗ Y) _⦋0⦌) :
    lift (const ((baseOneTime f Y).app _ v)) (𝟙 Δ[1]) ≫ oneTimeHomotopy Ψ h =
      const (Ψ.app _ v) := by
  have e : lift (const v) (𝟙 Δ[1]) ≫ baseOneTime f Y ▷ Δ[1] =
      lift (const ((baseOneTime f Y).app _ v)) (𝟙 Δ[1]) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, const_comp]
  rw [← e, Category.assoc, baseOneTime_oneTimeHomotopy, CartesianMonoidalCategory.lift_fst_assoc,
    const_comp]

/-- The homotopy ends at the values of the family on `D`. -/
theorem ι₁_oneTimeHomotopy {Ψ : D ⊗ Y ⟶ E} {h : (C ⊗ Y) ⊗ Δ[1] ⟶ E}
    (h₁ : ι₁ ≫ h = f ▷ Y ≫ Ψ) :
    ι₁ ≫ oneTimeHomotopy Ψ h = (oneTime f Y).ι ≫ proj f ▷ Y ≫ Ψ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  by_cases hz : ∀ i, stdSimplex.asOrderHom z.1.1.time i = 0
  · have e := congrArg (fun φ => φ.app m ((z.1.1.source (𝟙 m) (SSet.mapCollage.time_id f hz),
      z.1.2) : (C ⊗ Y : SSet.{u}).obj m)) h₁
    refine (dif_pos hz).trans (e.trans ?_)
    refine congrArg (Ψ.app m) (Prod.ext ?_ rfl)
    exact (z.1.1.f_source _ _).trans (D.map_id_apply _ _)
  · exact dif_neg hz

theorem mem_oneTime (x : (mapCollage f ⊗ Y) _⦋0⦌) : x ∈ (oneTime f Y).obj (op ⦋0⦌) := by
  obtain h | h : stdSimplex.asOrderHom x.1.time 0 = 0 ∨ stdSimplex.asOrderHom x.1.time 0 = 1 :=
    (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) _
  · exact Or.inl fun i => (congrArg _ (Subsingleton.elim (α := Fin 1) i 0)).trans h
  · exact Or.inr fun i => (congrArg _ (Subsingleton.elim (α := Fin 1) i 0)).trans h

/-- **Families of maps out of the collage.** A family `Ψ` of maps on `D` with transformations from
maps on `C` to the restrictions comes from a family of maps out of the collage of `f`. -/
theorem exists_collageFamily [Quasicategory E] {Φ : C ⊗ Y ⟶ E} {Ψ : D ⊗ Y ⟶ E}
    {h : (C ⊗ Y) ⊗ Δ[1] ⟶ E} (h₀ : ι₀ ≫ h = Φ) (h₁ : ι₁ ≫ h = f ▷ Y ≫ Ψ) :
    ∃ (K : mapCollage f ⊗ Y ⟶ E) (k₀ : inclSource f ▷ Y ≫ K = Φ) (k₁ : inclBase f ▷ Y ≫ K = Ψ),
      MapEdge.cls (unitFamily f Y ≫ K) (by rw [← Category.assoc, ι₀_unitFamily, k₀])
          (by rw [← Category.assoc, ι₁_unitFamily, Category.assoc, k₁]) =
        MapEdge.cls h h₀ h₁ := by
  subst h₀
  obtain ⟨H, hH, H₁⟩ := exists_cylinder_extension (oneTime f Y) mem_oneTime
    (oneTimeHomotopy Ψ h) (proj f ▷ Y ≫ Ψ) (ι₁_oneTimeHomotopy h₁) fun n b _ hb => by
      let w := (mapCollage f ⊗ Y).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b
      have hlast : stdSimplex.asOrderHom b.1.time (Fin.last (n + 1)) = 1 := by
        by_contra hne
        have h0 : stdSimplex.asOrderHom b.1.time (Fin.last (n + 1)) = 0 :=
          ((show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) _).resolve_right hne
        exact hb (Or.inl fun i => le_antisymm
          (((stdSimplex.asOrderHom b.1.time).monotone (Fin.le_last i)).trans h0.le) (Fin.zero_le _))
      have hw : (⟨w, mem_oneTime w⟩ : (oneTime f Y : SSet.{u}) _⦋0⦌) =
          (baseOneTime f Y).app _ ((w.1.base, w.2) : (D ⊗ Y : SSet.{u}) _⦋0⦌) :=
        Subtype.ext (Prod.ext (exists_eq_inclBase f w.1 fun h' =>
          (show (0 : Fin 2) ≠ 1 by decide) (h'.symm.trans hlast)).symm rfl)
      refine ⟨(Edge.InvStruct.invStructId (Ψ.app _ ((w.1.base, w.2) : (D ⊗ Y) _⦋0⦌))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.mk'_edge]
      refine (yonedaEquiv_const_one _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      refine (component_baseOneTime (f := f) Ψ h _).symm.trans ?_
      exact congrArg (fun v => lift (const v) (𝟙 Δ[1]) ≫ oneTimeHomotopy Ψ h) hw.symm
  have hsrc : (inclSource f ▷ Y) ▷ Δ[1] ≫ H = h := by
    rw [← sourceOneTime_oneTimeHomotopy Ψ h, ← hH, ← comp_whiskerRight_assoc]
    rfl
  have hbase : (inclBase f ▷ Y) ▷ Δ[1] ≫ H = fst _ _ ≫ Ψ := by
    rw [← baseOneTime_oneTimeHomotopy Ψ h, ← hH, ← comp_whiskerRight_assoc]
    rfl
  refine ⟨ι₀ ≫ H, by rw [← ι₀_comp_assoc, hsrc], by rw [← ι₀_comp_assoc, hbase, ι₀_fst_assoc], ?_⟩
  have sq := MapEdge.cls_square (unitFamily f Y ▷ Δ[1] ≫ H) (f := ι₀ ≫ h) (g := f ▷ Y ≫ Ψ)
    (g' := f ▷ Y ≫ Ψ) (k := f ▷ Y ≫ Ψ) (unitFamily f Y ≫ ι₀ ≫ H) (fst _ _ ≫ f ▷ Y ≫ Ψ) h
    (fst _ _ ≫ f ▷ Y ≫ Ψ) (by rw [← Category.assoc, ι₀_unitFamily, ← ι₀_comp_assoc, hsrc])
    (by rw [← Category.assoc, ι₁_unitFamily, Category.assoc, ← ι₀_comp_assoc, hbase, ι₀_fst_assoc])
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) rfl h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (ι₀_comp_assoc _ _) (by
      rw [← comp_whiskerRight_assoc, ι₁_unitFamily, comp_whiskerRight_assoc, hbase,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]) (by
      rw [← comp_whiskerRight_assoc, ι₀_unitFamily, hsrc]) (by
      rw [ι₁_comp_assoc, H₁, ← Category.assoc, unitFamily_proj, Category.assoc])
  rw [MapEdge.cls_fst, Category.comp_id, Category.comp_id] at sq
  exact sq

end InfinityCat.KanExtensions
