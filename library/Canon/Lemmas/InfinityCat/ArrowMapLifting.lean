import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Stable.ArrowMaps

/-!
# Maps out of an arrow that lifts horns

Let `p` be an inner fibration from a quasicategory to the nerve of a category and let horns
`Λ[2, 0]` and `Λ[3, 0]` with first edge an arrow `A` lift over `p`.  Then a map of arrows out of
`A` in the homotopy category of arrows is the same as a map between the starts and a compatible
map between the images of the ends.

## Main definitions

* `InfinityCat.LiftsArrowMaps p A`: maps out of `A` are determined in this way.

## Main results

* `InfinityCat.liftsArrowMaps_of_liftsInitialHorn`: horn lifting gives this property.
* `InfinityCat.LiftsArrowMaps.of_iso`: it is invariant under isomorphisms of arrows.
-/

universe u w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

/-- Maps of arrows out of `A` are determined, and given, by their value at the start and the image
under `p` of their value at the end. -/
def LiftsArrowMaps {C S : SSet.{u}} [Quasicategory C] (p : C ⟶ S)
    (A : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)) : Prop :=
  (∀ A' (a : (hoFunctor.map (arrowEnd C 0)).toFunctor.obj A ⟶
        (hoFunctor.map (arrowEnd C 0)).toFunctor.obj A')
      (b : (hoFunctor.map p).toFunctor.obj ((hoFunctor.map (arrowEnd C 1)).toFunctor.obj A) ⟶
        (hoFunctor.map p).toFunctor.obj ((hoFunctor.map (arrowEnd C 1)).toFunctor.obj A')),
      (hoFunctor.map p).toFunctor.map ((arrowHom C).app A) ≫ b =
          (hoFunctor.map p).toFunctor.map a ≫
            (hoFunctor.map p).toFunctor.map ((arrowHom C).app A') →
        ∃ m : A ⟶ A', (hoFunctor.map (arrowEnd C 0)).toFunctor.map m = a ∧
          (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m) = b) ∧
    ∀ A' (m m' : A ⟶ A'),
      (hoFunctor.map (arrowEnd C 0)).toFunctor.map m =
          (hoFunctor.map (arrowEnd C 0)).toFunctor.map m' →
        (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m) =
            (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m') →
          m = m'

/-- The property is invariant under isomorphisms of arrows. -/
theorem LiftsArrowMaps.of_iso {C S : SSet.{u}} [Quasicategory C] {p : C ⟶ S}
    {A B : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)} (h : LiftsArrowMaps p A) (i : A ≅ B) :
    LiftsArrowMaps p B := by
  refine ⟨fun A' a b hab => ?_, fun A' m m' h₀ h₁ => ?_⟩
  · obtain ⟨m, hm₀, hm₁⟩ := h.1 A' ((hoFunctor.map (arrowEnd C 0)).toFunctor.map i.hom ≫ a)
      ((hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map i.hom) ≫ b)
      (by
        rw [← Category.assoc, ← Functor.map_comp, ← (arrowHom C).naturality i.hom,
          Functor.map_comp, Category.assoc, hab, ← Category.assoc, ← Functor.map_comp])
    refine ⟨i.inv ≫ m, ?_, ?_⟩
    · rw [Functor.map_comp, hm₀, ← Category.assoc, ← Functor.map_comp, i.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    · rw [Functor.map_comp, Functor.map_comp, hm₁, ← Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [← cancel_epi i.hom]
    refine h.2 A' _ _ ?_ ?_
    · rw [Functor.map_comp, Functor.map_comp, h₀]
    · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, h₁]

variable {D : Type (max w v)} [Category.{v} D] {C : SSet.{max w v}} [Quasicategory C]

/-- Two edges of a nerve with one class are equal. -/
theorem edge_eq_of_homMk_eq {x y : (nerve D : SSet.{max w v}) _⦋0⦌} (e e' : Edge x y)
    (h : homMk (V := (truncation 2).obj (nerve D : SSet.{max w v})) e.toTruncated =
      homMk (V := (truncation 2).obj (nerve D : SSet.{max w v})) e'.toTruncated) : e = e' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id
      (V := (truncation 2).obj (nerve D : SSet.{max w v})) y)).trans ((Category.comp_id _).trans h))
  refine nerve.homEquiv.injective ?_
  exact (Category.comp_id _).symm.trans ((congrArg (nerve.homEquiv e ≫ ·)
    (nerve.homEquiv_id y).symm).trans (nerve.homEquiv_comp s))

/-- The component of the evaluation at an arrow is the edge of the arrow. -/
theorem component_evalHomotopy {X : SSet.{u}} (A : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ evalHomotopy X (𝟙 _)) = ihomEdge A := by
  rw [evalHomotopy, ihomEdge, comp_lift_assoc, ← Category.assoc (lift _ _), lift_snd, lift_fst,
    Category.comp_id]

variable {p : C ⟶ (nerve D : SSet.{max w v})}

/-- Maps between the ends extend maps between the starts over `p`. -/
theorem exists_map_of_liftsInitialHorn {A A' : ((ihom (Δ[1] : SSet.{max w v})).obj C) _⦋0⦌}
    (hA : LiftsInitialHorn p 0 (ihomEdge A))
    (a : (hoFunctor.map (arrowEnd C 0)).toFunctor.obj (hoObj A) ⟶
      (hoFunctor.map (arrowEnd C 0)).toFunctor.obj (hoObj A'))
    (b : (hoFunctor.map p).toFunctor.obj
        ((hoFunctor.map (arrowEnd C 1)).toFunctor.obj (hoObj A)) ⟶
      (hoFunctor.map p).toFunctor.obj ((hoFunctor.map (arrowEnd C 1)).toFunctor.obj (hoObj A')))
    (h : (hoFunctor.map p).toFunctor.map ((arrowHom C).app (hoObj A)) ≫ b =
      (hoFunctor.map p).toFunctor.map a ≫
        (hoFunctor.map p).toFunctor.map ((arrowHom C).app (hoObj A'))) :
    ∃ m : hoObj A ⟶ hoObj A', (hoFunctor.map (arrowEnd C 0)).toFunctor.map m = a ∧
      (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m) = b := by
  let f : Edge ((arrowEnd C 0).app _ A) ((arrowEnd C 1).app _ A) :=
    MapEdge.component (evalHomotopy C (𝟙 _)) (ι₀_evalHomotopy (C := C) (𝟙 _))
      (ι₁_evalHomotopy (C := C) (𝟙 _)) A
  have hf : f.edge = ihomEdge A := component_evalHomotopy A
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (a ≫ (arrowHom C).app (hoObj A'))
  obtain ⟨β, rfl⟩ := TwoCells.exists_homMk_eq b
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (f.map p) β (c.map p)).2 (by
    refine h.trans ?_
    rw [← Functor.map_comp]
    exact congrArg (hoFunctor.map p).toFunctor.map hc.symm)
  obtain ⟨σ₀, h01, h02⟩ := exists_horn_two_zero f.edge c.edge (c.src_eq.trans f.src_eq.symm)
  obtain ⟨σ, hσ, hσp⟩ := hA σ₀ (SSet.yonedaEquiv.symm t.simplex) (by
      apply horn₂₀.isPushout.hom_ext
      · rw [← Category.assoc, h01, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
        change _ = SSet.stdSimplex.map _ ≫ _
        rw [yonedaEquiv_symm_naturality_left]
        exact congr_arg _ t.d₂.symm
      · rw [← Category.assoc, h02, horn.ι_ι_assoc, yonedaEquiv_symm_comp]
        change _ = SSet.stdSimplex.map _ ≫ _
        rw [yonedaEquiv_symm_naturality_left]
        exact congr_arg _ t.d₁.symm) (by
      rw [← horn_face_zero_two, ← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← hf]
      exact SSet.yonedaEquiv.symm_apply_eq.mp h01.symm ▸ rfl)
  have hδ : ∀ i, C.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) :=
    fun i => (yonedaEquiv_δ_comp i σ).symm
  have h₂ : C.δ 2 (SSet.yonedaEquiv σ) = f.edge := by
    rw [hδ, ← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hσ]
    exact (congrArg SSet.yonedaEquiv h01).trans (Equiv.apply_symm_apply _ _)
  have h₁ : C.δ 1 (SSet.yonedaEquiv σ) = c.edge := by
    rw [hδ, ← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hσ]
    exact (congrArg SSet.yonedaEquiv h02).trans (Equiv.apply_symm_apply _ _)
  let e : Edge ((arrowEnd C 1).app _ A) ((arrowEnd C 1).app _ A') :=
    Edge.mk (C.δ 0 (SSet.yonedaEquiv σ))
      ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) _).symm.trans
        ((congrArg (C.δ 0) h₂).trans f.tgt_eq))
      ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).symm.trans
        ((congrArg (C.δ 0) h₁).trans c.tgt_eq))
  have hfe : (arrowHom C).app (hoObj A) ≫ homMk e.toTruncated = a ≫ (arrowHom C).app (hoObj A') :=
    ((TwoCells.nonempty_compStruct_iff f e c).1
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) h₂ rfl h₁⟩).trans hc
  obtain ⟨m, hm₀, hm₁⟩ := exists_map_arrows_of_comm a (homMk e.toTruncated) hfe
  refine ⟨m, hm₀, ?_⟩
  rw [hm₁]
  change homMk (e.map p).toTruncated = homMk β.toTruncated
  refine congrArg (fun d : Edge _ _ => homMk d.toTruncated) (Edge.ext ?_)
  change p.app _ (C.δ 0 (SSet.yonedaEquiv σ)) = β.edge
  rw [δ_naturality_apply p 0, ← SSet.yonedaEquiv_comp, hσp, Equiv.apply_symm_apply]
  exact t.d₀

/-- Maps of arrows with one value at the start and one image of the value at the end are
homotopic. -/
theorem eq_of_liftsInitialHorn [InnerFibration p]
    {A A' : ((ihom (Δ[1] : SSet.{max w v})).obj C) _⦋0⦌}
    (hA : ∀ n ≤ 1, LiftsInitialHorn p n (ihomEdge A)) (m m' : hoObj A ⟶ hoObj A')
    (h₀ : (hoFunctor.map (arrowEnd C 0)).toFunctor.map m =
      (hoFunctor.map (arrowEnd C 0)).toFunctor.map m')
    (h₁ : (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m) =
      (hoFunctor.map p).toFunctor.map ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m')) :
    m = m' := by
  let F := (ihom (Δ[1] : SSet.{max w v})).obj C
  obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨η', rfl⟩ := TwoCells.exists_homMk_eq m'
  have hend : η.map (arrowEnd C 1 ≫ p) = η'.map (arrowEnd C 1 ≫ p) := edge_eq_of_homMk_eq _ _ h₁
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (η.map (arrowEnd C 0)) (Edge.id _)
    (η'.map (arrowEnd C 0))).2 ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id
      (V := (truncation 2).obj C) _)).trans ((Category.comp_id _).trans h₀))
  have hstart : η.map (arrowEnd C 0 ≫ p) = η'.map (arrowEnd C 0 ≫ p) := by
    refine edge_eq_of_homMk_eq _ _ ?_
    exact congrArg (hoFunctor.map p).toFunctor.map h₀
  -- the images of the two maps of arrows in the arrows of the nerve agree
  let P : F ⟶ (ihom (Δ[1] : SSet.{max w v})).obj (nerve D : SSet.{max w v}) :=
    (ihom (Δ[1] : SSet.{max w v})).map p
  have hP : (η.map P).edge = (η'.map P).edge := by
    have hpt : ∀ (k : (Δ[1] : SSet.{max w v}) ⟶ (ihom (Δ[1] : SSet.{max w v})).obj
        (nerve D : SSet.{max w v})) (i : Fin 2),
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry k =
          lift (𝟙 _) (SSet.const (k.app _ (stdSimplex.obj₀Equiv.symm i))) ≫
            (ihom.ev Δ[1]).app _ := fun k i => by
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.const_comp]
    have hsrc : ∀ ζ : Edge A A', (SSet.yonedaEquiv.symm (ζ.map P).edge).app _
        (stdSimplex.obj₀Equiv.symm 0) = P.app _ A := fun ζ =>
      (yonedaEquiv_symm_app_zero _).trans (ζ.map P).src_eq
    have htgt : ∀ ζ : Edge A A', (SSet.yonedaEquiv.symm (ζ.map P).edge).app _
        (stdSimplex.obj₀Equiv.symm 1) = P.app _ A' := fun ζ =>
      (yonedaEquiv_symm_app_one _).trans (ζ.map P).tgt_eq
    refine SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective ?_)
    refine cylinder_hom_ext ?_ ?_ fun s => ?_
    · exact (hpt _ 0).trans ((congrArg (fun x => lift (𝟙 _) (SSet.const x) ≫ (ihom.ev Δ[1]).app _)
        ((hsrc η).trans (hsrc η').symm)).trans (hpt _ 0).symm)
    · exact (hpt _ 1).trans ((congrArg (fun x => lift (𝟙 _) (SSet.const x) ≫ (ihom.ev Δ[1]).app _)
        ((htgt η).trans (htgt η').symm)).trans (hpt _ 1).symm)
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      have key : ∀ ζ : Edge A A', (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (ζ.map P).edge)).app
            _ (((Δ[1] : SSet.{max w v}).σ 0 (stdSimplex.obj₀Equiv.symm i)),
              SSet.yonedaEquiv (𝟙 Δ[1])) =
          ((ζ.map (arrowEnd C i ≫ p)).edge) := fun ζ => by
        rw [MonoidalClosed.uncurry_eq]
        change ((ihom.ev (Δ[1] : SSet.{max w v})).app (nerve D : SSet.{max w v})).app _
            (_, (SSet.yonedaEquiv.symm (ζ.map P).edge).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) =
          p.app _ (((ihom.ev (Δ[1] : SSet.{max w v})).app C).app _ (_, ζ.edge))
        rw [SSet.yonedaEquiv_symm_app_id]
        refine Eq.trans ?_ (congrArg
          (fun ψ : (Δ[1] : SSet.{max w v}) ⊗ F ⟶ (nerve D : SSet.{max w v}) => ψ.app (op ⦋1⦌)
            (((Δ[1] : SSet.{max w v}).σ 0 (stdSimplex.obj₀Equiv.symm i), ζ.edge) :
              ((Δ[1] : SSet.{max w v}) ⊗ F) _⦋1⦌))
          ((ihom.ev (Δ[1] : SSet.{max w v})).naturality p))
        rfl
      rw [key, key]
      fin_cases i
      · exact congrArg Edge.edge hstart
      · exact congrArg Edge.edge hend
  -- the boundary, its base and the lift
  obtain ⟨b, hb⟩ := boundary.exists_desc (X := F) (n := 0)
    ![SSet.yonedaEquiv.symm (Edge.id A').edge, SSet.yonedaEquiv.symm η'.edge,
      SSet.yonedaEquiv.symm η.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | (simp; done)
      | (simp; exact (Edge.id A').src_eq)
      | (simp; exact (Edge.id A').tgt_eq))
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ b) =
      ![(Edge.id A').edge, η'.edge, η.edge] i := fun i => by
    rw [hb]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  let s := Edge.CompStruct.compId (η.map P)
  let w₀ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm t.simplex
  let v₀ : Δ[2] ⟶ (ihom (Δ[1] : SSet.{max w v})).obj (nerve D : SSet.{max w v}) :=
    SSet.yonedaEquiv.symm s.simplex
  have hbw : b ≫ arrowEnd C 0 = ∂Δ[2].ι ≫ w₀ := by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases i
    · exact t.d₀.trans (σ_naturality_apply (arrowEnd C 0) 0 A').symm
    · exact t.d₁
    · exact t.d₂
  have hbv : b ≫ P = ∂Δ[2].ι ≫ v₀ := by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases i
    · exact s.d₀.trans (σ_naturality_apply P 0 A').symm
    · exact s.d₁.trans hP
    · exact s.d₂
  have huc : ∀ {Y : SSet.{max w v}} (g : Y ⟶ F),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ MonoidalClosed.uncurry g =
        g ≫ arrowEnd C 0 := fun {Y} g => by
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, arrowEnd,
      ← Category.assoc g, comp_lift, SSet.comp_const, Category.comp_id]
  have hucD : ∀ {Y : SSet.{max w v}} (g : Y ⟶ (ihom (Δ[1] : SSet.{max w v})).obj
      (nerve D : SSet.{max w v})),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ MonoidalClosed.uncurry g =
        g ≫ arrowEnd _ 0 := fun {Y} g => by
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, arrowEnd,
      ← Category.assoc g, comp_lift, SSet.comp_const, Category.comp_id]
  have hev₀ : ∀ {d : SimplexCategoryᵒᵖ} (x : F.obj d),
      p.app d ((arrowEnd C 0).app d x) = (arrowEnd _ 0).app d (P.app d x) := fun {d} x => by
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (show arrowEnd C 0 ≫ p =
      P ≫ arrowEnd (nerve D : SSet.{max w v}) 0 from ?_) d) x
    rw [arrowEnd, arrowEnd, Category.assoc, ← Category.assoc P, comp_lift, SSet.comp_const,
      Category.comp_id]
    exact (congrArg (_ ≫ ·) ((ihom.ev (Δ[1] : SSet.{max w v})).naturality p).symm).trans
      (lift_whiskerLeft_assoc _ _ _ _)
  obtain ⟨u, hu₁, -, hu⟩ := exists_desc_unionProd (p := p) ∂Δ[2] 0 horn_one_zero_ι
    (MonoidalClosed.uncurry b) w₀ (MonoidalClosed.uncurry v₀) ((huc b).trans hbw)
    (by rw [← MonoidalClosed.uncurry_natural_right, hbv, MonoidalClosed.uncurry_natural_left])
    (by
      rw [hucD]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine eq_of_δ_two_of_δ_zero ?_ ?_
      · rw [← δ_naturality_apply, ← δ_naturality_apply, t.d₂, s.d₂]
        exact hev₀ η.edge
      · rw [← δ_naturality_apply, ← δ_naturality_apply, t.d₀, s.d₀]
        change p.app _ (C.σ 0 ((arrowEnd C 0).app _ A')) =
          (arrowEnd _ 0).app _ (((ihom (Δ[1] : SSet.{max w v})).obj
            (nerve D : SSet.{max w v})).σ 0 (P.app _ A'))
        rw [σ_naturality_apply p, σ_naturality_apply (arrowEnd _ 0), hev₀])
  obtain ⟨l, hl, -⟩ := exists_lift_prism_zero 1 u _ hu (fun n hn => by
    convert hA n hn using 1
    refine (congrArg (fun z => SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (boundaryVertex 1 0)) ≫ z)) hu₁).trans ?_
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.const_comp, ihomEdge]
    refine congrArg (fun x => SSet.yonedaEquiv (lift (𝟙 _) (SSet.const x) ≫ _)) ?_
    have h := boundary_two_src b 2
    rw [hface] at h
    exact h.symm.trans η.src_eq)
  let L : (Δ[2] : SSet.{max w v}) ⟶ F := MonoidalClosed.curry l
  have hL : ∂Δ[2].ι ≫ L = b := by
    rw [← MonoidalClosed.curry_natural_left, ← Subcomplex.unionProd.ι₁_ι_assoc, hl, hu₁,
      MonoidalClosed.curry_uncurry]
  have hd := (boundary_ι_comp_eq_iff b L).1 hL
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id
    (V := (truncation 2).obj F) A').symm)).trans ?_
  exact (TwoCells.nonempty_compStruct_iff η (Edge.id A') η').1
    ⟨Edge.CompStruct.mk (SSet.yonedaEquiv L) ((hd 2).trans (hface 2)) ((hd 0).trans (hface 0))
      ((hd 1).trans (hface 1))⟩

/-- **Arrows along which horns of dimension two and three lift.** -/
theorem liftsArrowMaps_of_liftsInitialHorn [InnerFibration p]
    (A : ((ihom (Δ[1] : SSet.{max w v})).obj C) _⦋0⦌)
    (hA : ∀ n ≤ 1, LiftsInitialHorn p n (ihomEdge A)) : LiftsArrowMaps p (hoObj A) := by
  refine ⟨fun A' => ?_, fun A' => ?_⟩ <;> obtain ⟨A', rfl⟩ : ∃ w, A' = hoObj w := ⟨A'.as.as, rfl⟩
  · exact exists_map_of_liftsInitialHorn (hA 0 (Nat.zero_le 1))
  · exact eq_of_liftsInitialHorn hA

end InfinityCat

end
