import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.GenerationDetects.Colimits
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Generation detects invertible edges

If the values of a left adjoint generate its target under colimits, then the right adjoint
detects invertible edges.  For an edge `e` of the target, the objects `d` for which composition
with `e` is an equivalence `Map(d, y) ≃ Map(d, x)` contain the values of the left adjoint as soon
as the image of `e` is invertible, and they are closed under colimits; so they are all objects.
Here the condition on `d` is expressed as extension of sections of the slice under `d` over `e`.

## Main results

* `InfinityCat.Adjunction.solvesBoxes_app`: the values of the left adjoint.
* `InfinityCat.Adjunction.isInvertibleEdge_of_map_of_generated_family`: generation implies joint
  detection; `isInvertibleEdge_of_map_of_generated` is the case of one adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

/-- Extension of sections of the slice under a vertex `x` over the image of an edge gives it for
the comma object of `x` and the map. -/
theorem SolvesBoxes.comma_const {C D : SSet.{u}} (x : C _⦋0⦌) (q : D ⟶ C) {e : Δ[1] ⟶ D}
    (h : SolvesBoxes (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (e ≫ q)) :
    SolvesBoxes (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) x) q ≫ snd _ _) e := by
  intro B A a b ha hb hab
  let pr : ∀ W : SSet.{u}, W ⟶ (Δ[0] : SSet.{u}) ⊗ W :=
    fun W => CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
  have hpr : ∀ {W W' : SSet.{u}} (j : W' ⟶ W), j ≫ pr W = pr W' ≫ (Δ[0] : SSet.{u}) ◁ j :=
    fun j => CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [pr])
  have h₀ : ∀ {W : SSet.{u}} (f : W ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q),
      ι₀ ≫ (snd (Δ[0] : SSet.{u}) W ▷ Δ[1]) ≫ commaCylinder f =
        fst _ _ ≫ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := fun f => by
    rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const,
      comp_const]
  have h₁ : ∀ {W : SSet.{u}} (f : W ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q)
      {t : W ⟶ D}, f ≫ comma.toProd _ _ ≫ snd _ _ = t →
      ι₁ ≫ (snd (Δ[0] : SSet.{u}) W ▷ Δ[1]) ≫ commaCylinder f = snd _ _ ≫ t ≫ q :=
    fun {W} f {t} ht => by
      rw [ι₁_comp_assoc, ι₁_commaCylinder, ← ht]
      simp only [Category.assoc]
  obtain ⟨l, hla, hlb, hl⟩ := h A
    (altSlice.lift _ _ (h₀ a) (h₁ a ha)) (altSlice.lift _ _ (h₀ b) (h₁ b hb))
    ((altSlice.lift_forget' _ _ _ _).trans (Category.assoc _ _ _))
    ((altSlice.lift_forget' _ _ _ _).trans (by simp only [Category.assoc])) (by
      rw [altSlice.comp_lift, altSlice.comp_lift]
      congr 1
      rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc,
          ← commaCylinder_comp, hab, commaCylinder_comp, ← comp_whiskerRight_assoc,
          ← whiskerLeft_snd, comp_whiskerRight_assoc])
  obtain ⟨G, v, G₀, G₁, rfl⟩ := altSlice.exists_lift_eq l
  rw [altSlice.lift_forget'] at hl
  subst hl
  rw [altSlice.comp_lift] at hla hlb
  obtain ⟨hGa, -⟩ := altSlice.eq_of_lift_eq hla
  obtain ⟨hGb, -⟩ := altSlice.eq_of_lift_eq hlb
  obtain ⟨f, hf, hfe⟩ := exists_commaCylinder_eq
    (p := SSet.const (X := (Δ[0] : SSet.{u})) x) (q := q) (pr _ ≫ (Δ[0] : SSet.{u}) ◁ (fst _ _ ≫ e))
    ((pr _ ▷ Δ[1]) ≫ G) (by
      rw [ι₀_comp_assoc, G₀, comp_const, comp_const, comp_const, comp_const]) (by
      rw [ι₁_comp_assoc, G₁]
      simp [pr])
  have hsnd : ∀ W : SSet.{u}, pr W ≫ snd _ _ = 𝟙 W := fun W => lift_snd _ _
  have key : ∀ {W : SSet.{u}} (j : W ⟶ Δ[1] ⊗ B)
      (g : W ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q),
      ((Δ[0] : SSet.{u}) ◁ j) ▷ Δ[1] ≫ G = (snd _ _ ▷ Δ[1]) ≫ commaCylinder g →
      g ≫ comma.toProd _ _ ≫ snd _ _ = j ≫ fst _ _ ≫ e → j ≫ f = g := fun j g hG hg => by
    refine comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · rw [commaCylinder_comp, hf, ← comp_whiskerRight_assoc, hpr, comp_whiskerRight_assoc, hG,
        ← comp_whiskerRight_assoc, hsnd, MonoidalCategory.id_whiskerRight, Category.id_comp]
    · simp only [Category.assoc, hg, hfe]
      simp [pr]
  refine ⟨f, key _ _ hGa ?_, key _ _ hGb ?_, ?_⟩
  · rw [ha, whiskerLeft_fst_assoc]
  · exact hb
  · rw [reassoc_of% hfe]
    simp [pr]

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] Adjunction.quasicategory_obj

/-- Over an edge whose image under the right adjoint is invertible, the slices under the values
of the left adjoint have extensions of sections. -/
theorem Adjunction.solvesBoxes_app (adj : InfinityCat.Adjunction F G) (x : C.obj _⦋0⦌)
    {e : Δ[1] ⟶ D.obj} (he : C.obj.IsInvertibleEdge (SSet.yonedaEquiv (e ≫ G.hom))) :
    SolvesBoxes (altSlice.forget
      (SSet.const (F.hom.app _ x) : (Δ[0] : SSet.{u}) ⟶ D.obj)) e := by
  obtain ⟨Φ, Ψ, H, -, hΦ, hΨ, ⟨H₀, H₁, hH⟩, -⟩ := adj.exists_comma_equivalence x
  have hA := SolvesBoxes.of_retract (leftFibrations_comma_const_snd _ _) Φ Ψ H
    (by rw [reassoc_of% hΦ]) (by rw [reassoc_of% hΨ]) H₀ H₁ (by rw [reassoc_of% hH])
    (SolvesBoxes.comma_const x G.hom
      (solvesBoxes_of_isInvertibleEdge (altSlice.leftFibrations_forget _) he))
  -- the slice is the comma object along the identity
  let p : (Δ[0] : SSet.{u}) ⟶ D.obj := SSet.const (F.hom.app _ x)
  obtain ⟨G₀, v₀, h₀, h₁, hG₀id⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  obtain rfl : v₀ = altSlice.forget p := by
    rw [← altSlice.lift_forget' G₀ v₀ h₀ h₁, hG₀id, Category.id_comp]
  let pr : altSlice p ⟶ (Δ[0] : SSet.{u}) ⊗ altSlice p :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_commaCylinder_eq (p := p) (q := 𝟙 D.obj)
    (pr ≫ (Δ[0] : SSet.{u}) ◁ altSlice.forget p) ((pr ▷ Δ[1]) ≫ G₀)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, h₁]; simp [pr])
  have hΘπ : Θ ≫ comma.toProd _ _ ≫ snd _ _ = altSlice.forget p := by
    rw [reassoc_of% hΘe]
    simp [pr]
  let Θ' : comma p (𝟙 D.obj) ⟶ altSlice p := altSlice.lift
    ((snd _ _ ▷ Δ[1]) ≫ commaCylinder (𝟙 _)) (comma.toProd _ _ ≫ snd _ _)
    (by rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const,
      comp_const])
    (by rw [ι₁_comp_assoc, ι₁_commaCylinder, Category.comp_id, Category.id_comp])
  have hΘΘ' : Θ ≫ Θ' = 𝟙 _ := by
    refine Eq.trans ?_ hG₀id
    rw [altSlice.comp_lift]
    congr 1
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← commaCylinder_comp,
      Category.comp_id, hΘ, ← comp_whiskerRight_assoc]
    conv_rhs => rw [← Category.id_comp G₀, ← MonoidalCategory.id_whiskerRight]
    congr 2
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [pr])
  exact SolvesBoxes.of_retract (altSlice.leftFibrations_forget _) Θ Θ' (fst _ _) hΘπ
    (altSlice.lift_forget' _ _ _ _) (by rw [ι₀_fst, hΘΘ']) (ι₁_fst _) rfl hA

open Truncated.HomotopyCategory in
/-- **Generation detects invertible edges.**  If every set of objects of `D` that contains the
values of the left adjoints and is closed under colimits of the shapes in `W` contains every
object, then the right adjoints jointly detect invertible edges. -/
theorem Adjunction.isInvertibleEdge_of_map_of_generated_family {ι : Type*}
    {C : ι → SSet.QCat.{u}} {D : SSet.QCat.{u}} {F : ∀ i, C i ⟶ D} {G : ∀ i, D ⟶ C i}
    (adj : ∀ i, InfinityCat.Adjunction (F i) (G i)) (W : Set SSet.{u})
    (hgen : ∀ P : Set (D.obj _⦋0⦌), (∀ i x, (F i).hom.app _ x ∈ P) →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ D.obj) (x : D.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    {x y : D.obj _⦋0⦌} (s : Edge x y) (hs : ∀ i, IsInvertibleEdge (s.map (G i).hom)) :
    IsInvertibleEdge s := by
  have key : ∀ {x y : D.obj _⦋0⦌} (s : Edge x y), (∀ i, IsInvertibleEdge (s.map (G i).hom)) →
      ∃ l : Edge y x, homMk l.toTruncated ≫ homMk s.toTruncated = 𝟙 _ := by
    intro x y s hs
    let e : Δ[1] ⟶ D.obj := SSet.yonedaEquiv.symm s.edge
    have he : ∀ i, (C i).obj.IsInvertibleEdge (SSet.yonedaEquiv (e ≫ (G i).hom)) := fun i => by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (isInvertibleEdge_iff_isIso_class _).1 (hs i) |>
        (SSet.isInvertibleEdge_iff_isIso_homMk _).2
    have hy : SolvesBoxes (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D.obj)) e :=
      hgen {d | SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D.obj)) e}
        (fun i c => (adj i).solvesBoxes_app c (he i))
        (fun K _ c d hc hk => solvesBoxes_of_isColimitCocone hc hk) y
    have hv : ∀ i : Fin 2, ∀ z : D.obj _⦋0⦌, D.obj.map (SimplexCategory.δ i.rev).op s.edge = z →
        e.app _ (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) = z := by
      rintro i z rfl
      refine congrArg (D.obj.map · s.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => ?_))))
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      fin_cases i <;> rfl
    obtain ⟨l, -, hlb, hl⟩ := hy (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
      { app := fun d => ↾fun z => z.2.2.elim
        naturality := fun _ _ _ => by ext z; exact z.2.2.elim }
      (altSlice.lift (SSet.const y) (SSet.const y) (by rw [comp_const, comp_const])
        (by rw [comp_const, comp_const]))
      (by ext d z; exact z.2.2.elim) (by
        rw [altSlice.lift_forget', lift_fst_assoc, const_comp]
        exact congrArg SSet.const (hv 1 y s.tgt_eq).symm)
      (by ext d z; exact z.2.elim)
    obtain ⟨L, w, L₀, L₁, rfl⟩ := altSlice.exists_lift_eq l
    rw [altSlice.lift_forget'] at hl
    subst hl
    rw [altSlice.comp_lift] at hlb
    obtain ⟨hLb, -⟩ := altSlice.eq_of_lift_eq hlb
    let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let i : Δ[1] ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[0])) ⊗ Δ[1] :=
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (SSet.const o)
        (CartesianMonoidalCategory.lift (fst _ _) (SSet.const o))) (snd _ _)
    let pt : ∀ d, (Δ[0] : SSet.{u}).obj d := fun d => (Δ[0] : SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op o
    have bot : ∀ d (ε t : (Δ[1] : SSet.{u}).obj d), t = endSimplex d 0 →
        (i ≫ L).app d (ε, t) = (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D.obj).app d (pt d) := by
      rintro d ε _ rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app L₀ d)
        ((pt d, (ε, pt d)) : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[0]) : SSet.{u}).obj d)
    have top : ∀ d (ε t : (Δ[1] : SSet.{u}).obj d), t = endSimplex d 1 →
        (i ≫ L).app d (ε, t) = e.app d ε := by
      rintro d ε _ rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d)
        ((pt d, (ε, pt d)) : ((Δ[0] : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[0]) : SSet.{u}).obj d)
    have right : ∀ d (ε t : (Δ[1] : SSet.{u}).obj d), ε = endSimplex d 1 →
        (i ≫ L).app d (ε, t) = (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D.obj).app d (pt d) := by
      rintro d _ t rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hLb d)
        (((pt d, pt d), t) : (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u}).obj d)
    exact homMk_comp_homMk_of_square (i ≫ L) s
      ((bot _ _ _ (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans (const_app_vertex y _))
      ((top _ _ _ (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans (hv 0 x s.src_eq))
      ((bot _ _ _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)).trans
        (const_app_edge y _))
      ((right _ _ _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)).trans
        (const_app_edge y _))
      ((top _ _ _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)).trans
        ((congrArg (e.app _) (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)).trans
          (SSet.yonedaEquiv.apply_symm_apply s.edge)))
  obtain ⟨u, hu⟩ := key s hs
  have hGu : ∀ i, IsInvertibleEdge (u.map (G i).hom) := fun i => by
    have hs := hs i
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff u s (Edge.id y)).2
      (hu.trans (homMk_id _).symm)
    rw [isInvertibleEdge_iff_isIso_class] at hs ⊢
    have h1 : homMk (u.map (G i).hom).toTruncated ≫ homMk (s.map (G i).hom).toTruncated = 𝟙 _ :=
      (homMk_comp_homMk (t.map (G i).hom).toTruncated).trans ((congrArg
        (fun r : Edge _ _ => homMk r.toTruncated) (SSet.Edge.map_id y (G i).hom)).trans
          (homMk_id _))
    exact IsIso.of_isIso_fac_right h1
  obtain ⟨w, hw⟩ := key u hGu
  rw [isInvertibleEdge_iff_isIso_class]
  have : IsSplitEpi (homMk u.toTruncated) := ⟨⟨⟨_, hw⟩⟩⟩
  have : IsSplitMono (homMk u.toTruncated) := ⟨⟨⟨_, hu⟩⟩⟩
  have : IsIso (homMk u.toTruncated) := isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_fac_left hu

/-- The case of one adjunction. -/
theorem Adjunction.isInvertibleEdge_of_map_of_generated (adj : InfinityCat.Adjunction F G)
    (W : Set SSet.{u})
    (hgen : ∀ P : Set (D.obj _⦋0⦌), (∀ x, F.hom.app _ x ∈ P) →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ D.obj) (x : D.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    {x y : D.obj _⦋0⦌} (s : Edge x y) (hs : IsInvertibleEdge (s.map G.hom)) :
    IsInvertibleEdge s :=
  Adjunction.isInvertibleEdge_of_map_of_generated_family (ι := PUnit.{1}) (fun _ => adj) W
    (fun P hP hc => hgen P (hP PUnit.unit) hc) s fun _ => hs

end InfinityCat
