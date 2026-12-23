import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Slices spanned by coCartesian edges over the nerve of a category

Let `p : C ⟶ nerve D` be a map from a quasicategory, `a` a vertex of `C` and `P` a set of
vertices of the slice under `a` whose edges out of `a` are `p`-coCartesian.  A map `q` from the
full subcategory on `P` to the nerve of a category `E`, with a faithful functor `U : E ⥤ D` and
a transformation `α` to `U` that recovers the image of the slice, sees everything: boundaries of
dimension at least three fill, edges with one image are homotopic, and every morphism between
images is an image.  For `p` the map `π₀` of animated algebras this is the uniqueness of the
lifts of étale algebras (Lurie, *Higher Algebra*, Theorem 7.5.0.6).

## Main results

* `InfinityCat.altSlice.pointCylinder`: the cylinder of the slice under a vertex.
* `InfinityCat.altSlice.exists_map_of_cylinder`: maps into the slice are cylinders from `a`.
* `InfinityCat.altSlice.exists_fill_boundary`, `InfinityCat.altSlice.homMk_eq_of_image_eq`,
  `InfinityCat.altSlice.exists_edge_of_hom`: the three properties.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.altSlice

section Point

variable {C : SSet.{w}} (a : C _⦋0⦌)

/-- The cylinder on the slice under a vertex `a` that runs from `a` to the apexes. -/
noncomputable def pointCylinder :
    altSlice (SSet.const a : Δ[0] ⟶ C) ⊗ Δ[1] ⟶ C where
  app n := ↾fun (s : (altSlice (SSet.const a : Δ[0] ⟶ C)).obj n × (Δ[1] : SSet.{w}).obj n) =>
    s.1.1.1.app n ((stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop)), s.2)
  naturality n m φ := by
    ext ⟨s, t⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply s.1.1 φ _)
    refine congrArg (s.1.1.app m) (Prod.ext (Prod.ext
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_) rfl)
    exact stdSimplex.objEquiv.injective ((Category.id_comp _).trans (Category.comp_id φ.unop).symm)

/-- The cylinder of the slice starts at `a`. -/
theorem ι₀_pointCylinder : ι₀ ≫ pointCylinder a = SSet.const a := by
  ext n s
  exact (congrArg (fun f : _ ⟶ C => f.app n
    (stdSimplex.const 0 0 n, stdSimplex.objEquiv.symm (𝟙 n.unop))) s.2.1).trans rfl

/-- A cylinder that starts at `a` is the cylinder of a map into the slice under `a`. -/
theorem exists_map_of_cylinder {B : SSet.{w}} (l : B ⊗ Δ[1] ⟶ C)
    (h : ι₀ ≫ l = SSet.const a) :
    ∃ F : B ⟶ altSlice (SSet.const a : Δ[0] ⟶ C), (F ▷ Δ[1]) ≫ pointCylinder a = l := by
  refine ⟨lift ((snd Δ[0] B ▷ Δ[1]) ≫ l) (ι₁ ≫ l)
    (by rw [ι₀_comp_assoc, h, comp_const, comp_const]) (by rw [ι₁_comp_assoc]), ?_⟩
  ext n ⟨z, t⟩
  change l.app n (((yonedaEquiv (n := n.unop)).symm z).app n
    (stdSimplex.objEquiv.symm (𝟙 n.unop)), t) = l.app n (z, t)
  rw [yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg (fun x => l.app n (x, t)) (ConcreteCategory.congr_hom (B.map_id n) z)

/-- A map into the slice under `a` is determined by its cylinder. -/
theorem pointCylinder_hom_ext {B : SSet.{w}} {f g : B ⟶ altSlice (SSet.const a : Δ[0] ⟶ C)}
    (h : (f ▷ Δ[1]) ≫ pointCylinder a = (g ▷ Δ[1]) ≫ pointCylinder a) : f = g := by
  have key : ∀ {Z : SSet.{w}} (G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
      (h₀ : ι₀ ≫ G = fst Δ[0] Z ≫ SSet.const a) (h₁ : ι₁ ≫ G = snd Δ[0] Z ≫ v),
      (snd Δ[0] Z ▷ Δ[1]) ≫ (lift G v h₀ h₁ ▷ Δ[1]) ≫ pointCylinder a = G := by
    intro Z G v h₀ h₁
    ext n ⟨⟨c, z⟩, t⟩
    change G.app n ((stdSimplex.const 0 0 n, ((yonedaEquiv (n := n.unop)).symm z).app n
      (stdSimplex.objEquiv.symm (𝟙 n.unop))), t) = G.app n ((c, z), t)
    rw [yonedaEquiv_symm_app_objEquiv_symm]
    exact congrArg (fun x => G.app n (x, t)) (Prod.ext
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
      (ConcreteCategory.congr_hom (Z.map_id n) z))
  obtain ⟨G, v, h₀, h₁, rfl⟩ := exists_lift_eq f
  obtain ⟨G', v', h₀', h₁', rfl⟩ := exists_lift_eq g
  have hG : G = G' := (key G v h₀ h₁).symm.trans
    ((congrArg ((snd Δ[0] B ▷ Δ[1]) ≫ ·) h).trans (key G' v' h₀' h₁'))
  subst hG
  have hv : v = v' := by
    ext n z
    exact congrArg (fun φ : Δ[0] ⊗ B ⟶ C => φ.app n (stdSimplex.const 0 0 n, z))
      (h₁.symm.trans h₁')
  subst hv
  rfl

end Point

variable {D E : Type w} [Category.{v} D] [Category.{v} E] {C : SSet.{max w v}} [Quasicategory C]
  {p : C ⟶ nerve D} {a : C _⦋0⦌} {P : Set ((altSlice (SSet.const a : Δ[0] ⟶ C)) _⦋0⦌)}
  (hP : ∀ s ∈ P, IsCoCartesianEdge p (homotopyEdge (pointCylinder a) s).edge)
  (q : (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}) ⟶ nerve E)
  {X : D} (U : E ⥤ D) (α : (Functor.const E).obj X ⟶ U)
  (hq : (q ▷ Δ[1]) ≫ nerveHomotopy α =
    ((fullSubcomplex _ P).ι ▷ Δ[1]) ≫ pointCylinder a ≫ p)

include hP hq

/-- A map given on a simplicial subset with all the vertices extends over a prescribed image. -/
theorem exists_extension_over_nerve {B : SSet.{max w v}} [Nonempty (B _⦋0⦌)] (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (f : (A : SSet.{max w v}) ⟶
      (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}))
    (u : B ⟶ nerve E) (hfu : f ≫ q = A.ι ≫ u) :
    ∃ F : B ⟶ (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}),
      A.ι ≫ F = f ∧ F ≫ q ≫ nerveMap U = u ≫ nerveMap U := by
  let S := fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P
  have : InnerFibration p := innerFibration_of_quasicategory_nerve p
  let g : Δ[1] ⊗ (A : SSet.{max w v}) ⟶ C :=
    (β_ _ _).hom ≫ ((f ≫ S.ι) ▷ Δ[1]) ≫ pointCylinder a
  let v : Δ[1] ⊗ B ⟶ nerve D := (β_ _ _).hom ≫ (u ▷ Δ[1]) ≫ nerveHomotopy α
  have hswap : ∀ Z : SSet.{max w v},
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (𝟙 Z) ≫ (β_ Δ[1] Z).hom = ι₀ := fun Z => rfl
  let X₀ : (nerve D) _⦋0⦌ := nerveEquiv.symm X
  have hα₀ : ι₀ ≫ nerveHomotopy α = SSet.const X₀ :=
    (ι₀_nerveHomotopy α).trans (nerveMap_const X)
  obtain ⟨b₀⟩ := ‹Nonempty (B _⦋0⦌)›
  have hpa : p.app _ a = X₀ := by
    have h : ι₀ ≫ (q ▷ Δ[1]) ≫ nerveHomotopy α = q ≫ SSet.const X₀ := by
      rw [ι₀_comp_assoc, hα₀]
    rw [hq, ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_pointCylinder, const_comp, comp_const,
      comp_const] at h
    have h' := congrArg (fun φ : (S : SSet.{max w v}) ⟶ nerve D =>
      φ.app _ (f.app _ ⟨b₀, hA b₀⟩)) h
    rwa [const_app_zero, const_app_zero] at h'
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA g (SSet.const a) v
    (by rw [comp_const, ← Category.assoc, hswap, ι₀_comp_assoc, ι₀_pointCylinder, comp_const])
    (by
      have h₁ : ((f ≫ S.ι) ▷ Δ[1]) ≫ pointCylinder a ≫ p =
          (A.ι ▷ Δ[1]) ≫ (u ▷ Δ[1]) ≫ nerveHomotopy α := by
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← hq, ← comp_whiskerRight_assoc,
          hfu, comp_whiskerRight_assoc]
      simp only [g, v, Category.assoc, h₁, BraidedCategory.braiding_naturality_right_assoc])
    (by rw [const_comp, hpa, ← Category.assoc, hswap, ι₀_comp_assoc, hα₀, comp_const])
    (fun n b _ _ => by
      let vA : (A : SSet.{max w v}) _⦋0⦌ :=
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩
      have h := hP _ ((vertex_mem_fullSubcomplex_iff _).1 (f.app _ vA).2)
      have e : CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const vA) ≫ g =
          CartesianMonoidalCategory.lift (SSet.const ((f ≫ S.ι).app _ vA)) (𝟙 Δ[1]) ≫
            pointCylinder a := by
        simp only [g, ← Category.assoc]
        congr 1
        ext d t
        · exact NatTrans.naturality_apply (f ≫ S.ι) _ vA
        · rfl
      refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) h
      exact (component_eq_app_σ (pointCylinder a) _).symm.trans
        (congrArg SSet.yonedaEquiv e.symm))
  obtain ⟨F, hF⟩ := exists_map_of_cylinder a ((β_ B Δ[1]).hom ≫ l) (by
    rw [← Category.assoc]
    exact hl₀)
  have hFA : A.ι ≫ F = f ≫ S.ι := pointCylinder_hom_ext a (by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hF, ← Category.assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc, hlA]
    simp [g])
  have hFS : Subcomplex.range F ≤ S := range_le_fullSubcomplex F fun y => by
    rw [show F.app _ y = (f.app _ ⟨y, hA y⟩).1 from
      congrArg (fun φ : (A : SSet.{max w v}) ⟶ _ => φ.app _ ⟨y, hA y⟩) hFA]
    exact (vertex_mem_fullSubcomplex_iff _).1 (f.app _ ⟨y, hA y⟩).2
  refine ⟨Subcomplex.lift F hFS, ?_, ?_⟩
  · rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, hFA]
  · have key : ((Subcomplex.lift F hFS ≫ q) ▷ Δ[1]) ≫ nerveHomotopy α =
        (u ▷ Δ[1]) ≫ nerveHomotopy α := by
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hq, ← comp_whiskerRight_assoc,
        Subcomplex.lift_ι, ← Category.assoc _ (pointCylinder a), hF, Category.assoc, hlp]
      simp [v]
    have := congrArg (ι₁ ≫ ·) key
    simpa [ι₁_comp_assoc] using this

/-- Boundaries of dimension at least three fill in the full subcategory on `P`. -/
theorem exists_fill_boundary (n : ℕ) (β : (∂Δ[n + 3] : SSet.{max w v}) ⟶
      (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v})) :
    ∃ τ, ∂Δ[n + 3].ι ≫ τ = β := by
  have : Nonempty ((Δ[n + 3] : SSet.{max w v}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
  obtain ⟨u, hu, -⟩ :=
    existsUnique_boundary_extension_of_isCoskeletal (m := n + 3) (by omega) (β ≫ q)
  obtain ⟨F, hF, -⟩ := exists_extension_over_nerve hP q U α hq _
    (fun b => by rw [boundary_obj_eq_univ 0 (n + 3) (by omega)]; trivial) β u hu.symm
  exact ⟨F, hF⟩

/-- Two edges of the full subcategory on `P` with one image have one class. -/
theorem homMk_eq_of_image_eq
    {x y : (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}) _⦋0⦌}
    (e e' : Edge x y) (h : nerve.homEquiv (e.map q) = nerve.homEquiv (e'.map q)) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have : Nonempty ((Δ[2] : SSet.{max w v}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (n := 0)
    (X := (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}))
    ![SSet.yonedaEquiv.symm (Edge.id y).edge, SSet.yonedaEquiv.symm e'.edge,
      SSet.yonedaEquiv.symm e.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [InfinityCat.yonedaEquiv_δ_comp, InfinityCat.yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | exact (Edge.id y).src_eq.trans e'.tgt_eq.symm
      | exact (Edge.id y).src_eq.trans e.tgt_eq.symm
      | exact (Edge.id y).tgt_eq.trans e'.tgt_eq.symm
      | exact e'.src_eq.trans e.src_eq.symm)
  have h₀ : SSet.yonedaEquiv (boundary.ι 0 ≫ σ) = (Edge.id y).edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₁ : SSet.yonedaEquiv (boundary.ι 1 ≫ σ) = e'.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₂ : SSet.yonedaEquiv (boundary.ι 2 ≫ σ) = e.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  let c := Edge.CompStruct.compId (e.map q)
  have hu : ∂Δ[2].ι ≫ SSet.yonedaEquiv.symm c.simplex = σ ≫ q := by
    refine (boundary_ι_comp_eq_iff _ _).2 fun i => ?_
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
    fin_cases i
    · exact c.d₀.trans ((congrArg Edge.edge (Edge.map_id y q)).symm.trans
        (congrArg (q.app _) h₀.symm))
    · exact c.d₁.trans ((congrArg Edge.edge (nerve.homEquiv.injective h)).trans
        (congrArg (q.app _) h₁.symm))
    · exact c.d₂.trans (congrArg (q.app _) h₂.symm)
  obtain ⟨F, hF, -⟩ := exists_extension_over_nerve hP q U α hq _
    (fun b => by rw [boundary_obj_eq_univ 0 2 (by omega)]; trivial) σ _ hu.symm
  have hd := (boundary_ι_comp_eq_iff σ F).1 hF
  have s : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk (SSet.yonedaEquiv F)
    ((hd 2).trans h₂) ((hd 0).trans h₀) ((hd 1).trans h₁)
  have hcomp := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  refine Eq.trans ?_ hcomp
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm

/-- Every morphism between the images of two objects of the full subcategory on `P` is the image
of an edge. -/
theorem exists_edge_of_hom [U.Faithful]
    (x y : (fullSubcomplex (altSlice (SSet.const a : Δ[0] ⟶ C)) P : SSet.{max w v}) _⦋0⦌)
    (g : nerveEquiv (q.app _ x) ⟶ nerveEquiv (q.app _ y)) :
    ∃ e : Edge x y, nerve.homEquiv (e.map q) = g := by
  have : Nonempty ((Δ[1] : SSet.{max w v}) _⦋0⦌) := ⟨stdSimplex.obj₀Equiv.symm 0⟩
  obtain ⟨σ, hx, hy⟩ := exists_boundary_one x y
  let ge : (nerve E).Edge (q.app _ x) (q.app _ y) := nerve.homEquiv.symm g
  have hu : ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm ge.edge = σ ≫ q := by
    refine (boundary_ι_comp_eq_iff _ _).2 fun i => ?_
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex, comp_app, ConcreteCategory.comp_apply]
    fin_cases i
    · exact ge.tgt_eq.trans (congrArg (q.app _) hy.symm)
    · exact ge.src_eq.trans (congrArg (q.app _) hx.symm)
  obtain ⟨F, hF, hFU⟩ := exists_extension_over_nerve hP q U α hq _
    (fun b => by rw [boundary_obj_eq_univ 0 1 (by omega)]; trivial) σ _ hu.symm
  have hd := (boundary_ι_comp_eq_iff σ F).1 hF
  let eF : Edge x y := Edge.mk (SSet.yonedaEquiv F) ((hd 1).trans (by
      rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      exact hx)) ((hd 0).trans (by
      rw [yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      exact hy))
  refine ⟨eF, ?_⟩
  apply nerve.homEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  have hU : (nerveMap U).app _ (q.app _ (SSet.yonedaEquiv F)) = (nerveMap U).app _ ge.edge := by
    have := congrArg SSet.yonedaEquiv hFU
    rwa [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  refine Edge.ext ?_
  let c : ComposableArrows E 1 := q.app _ (SSet.yonedaEquiv F)
  let d : ComposableArrows E 1 := ge.edge
  change c = d
  have e₀ : c.obj 0 = d.obj 0 := congrArg (fun z : ComposableArrows E 0 => z.obj 0)
    ((eF.map q).src_eq.trans ge.src_eq.symm)
  have e₁ : c.obj 1 = d.obj 1 := congrArg (fun z : ComposableArrows E 0 => z.obj 0)
    ((eF.map q).tgt_eq.trans ge.tgt_eq.symm)
  refine ComposableArrows.ext₁ e₀ e₁ (U.map_injective ?_)
  rw [U.map_comp, U.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hU (homOfLE (Fin.zero_le 1))

end InfinityCat.altSlice
