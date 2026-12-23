import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Extending a left fibration along a monomorphism

Let `p : E ⟶ A` and `c : C ⟶ B` be left fibrations, `i : A ⟶ B` a monomorphism and `w : E ⟶ C` a
map over `i` that is bijective on the fibres over the vertices of `A`.  Then `p` extends to a left
fibration over `B`, to which maps into `C` lift, relative to prescribed lifts to `E`.

The simplices of `E` with a vertical path in `C` from their image form a trivial fibration over
the part of `C` above `A`; its pushforward is a trivial fibration over `C`, and the extension is a
retract of it, by a homotopy lifted from the end `0`.

## Main results

* `SSet.leftFibrations.exists_extension_along`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty InfinityCat.LeftStraighten SSet.modelCategoryQuillen

namespace SSet.leftFibrations

variable {E A B C : SSet.{u}} {p : E ⟶ A} {c : C ⟶ B}

/-- **Extension of a left fibration along a monomorphism.** -/
theorem exists_extension_along (hp : leftFibrations p) (hc : leftFibrations c) (i : A ⟶ B)
    [Mono i] (w : E ⟶ C) (hw : w ≫ c = p ≫ i)
    (hbij : ∀ (a : A _⦋0⦌) {d : SimplexCategoryᵒᵖ} (s : C.obj d),
      c.app d s = (SSet.const (i.app _ a) : Δ[0] ⟶ B).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) →
        ∃! x : E.obj d, p.app d x = (SSet.const a : Δ[0] ⟶ A).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) ∧ w.app d x = s) :
    ∃ (E' : SSet.{u}) (π : E' ⟶ B) (j : E ⟶ E'), leftFibrations π ∧ j ≫ π = p ≫ i ∧
      (∀ d, Function.Injective (j.app d)) ∧
      (∀ {d} (t : E'.obj d) (a : A.obj d), π.app d t = i.app d a →
        ∃ x, p.app d x = a ∧ j.app d x = t) ∧
      ∀ {K L : SSet.{u}} (k : L ⟶ K) [Mono k] (κ : K ⟶ C) (l₀ : L ⟶ E), l₀ ≫ w = k ≫ κ →
        ∃ l : K ⟶ E', l ≫ π = κ ≫ c ∧ k ≫ l = l₀ ≫ j := by
  classical
  let D : C.Subcomplex := (Subcomplex.range i).preimage c
  let α : (D : SSet.{u}) ⟶ A :=
    Subcomplex.lift (D.ι ≫ c) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ inv (Subcomplex.toRange i)
  have hα : α ≫ i = D.ι ≫ c := by
    conv_lhs => arg 2; rw [← Subcomplex.toRange_ι i]
    simp only [α, Category.assoc, IsIso.inv_hom_id_assoc]
    exact Subcomplex.lift_ι _ _
  let P := pullback w (VerticalPath.source c)
  let pr : P ⟶ E := pullback.fst w (VerticalPath.source c)
  let path : P ⟶ VerticalPath c := pullback.snd w (VerticalPath.source c)
  have hpath : pr ≫ w = path ≫ VerticalPath.source c := pullback.condition
  have hpr : (monomorphisms SSet.{u}).rlp pr :=
    MorphismProperty.pullback_fst _ _ hc.rlp_monomorphisms_source
  have hproj : path ≫ VerticalPath.proj c = pr ≫ p ≫ i := by
    rw [← VerticalPath.source_comp, ← reassoc_of% hpath, hw]
  let q : P ⟶ (D : SSet.{u}) := Subcomplex.lift (path ≫ VerticalPath.target c) (by
    rintro d _ ⟨x, rfl⟩
    refine ⟨p.app d (pr.app d x), ?_⟩
    exact (congrArg (fun φ : P ⟶ B ↦ φ.app d x) (by
      rw [Category.assoc, VerticalPath.target_comp, hproj] :
      (path ≫ VerticalPath.target c) ≫ c = pr ≫ p ≫ i)).symm)
  have hq : q ≫ D.ι = path ≫ VerticalPath.target c := Subcomplex.lift_ι _ _
  have hqα : q ≫ α = pr ≫ p := by
    rw [← cancel_mono i, Category.assoc, hα, reassoc_of% hq, VerticalPath.target_comp, hproj,
      Category.assoc]
  have hqleft : leftFibrations q := by
    intro Z W m hm
    refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hp m hm
    have sq₁ : CommSq (top ≫ pr) m p (bot ≫ α) :=
      ⟨by rw [Category.assoc, ← hqα, reassoc_of% sq.w]⟩
    have := hc.leftFibrations_ends m hm
    have sq₂ : CommSq (top ≫ path) m (VerticalPath.ends c)
        (pullback.lift (sq₁.lift ≫ w) (bot ≫ D.ι) (by
          rw [Category.assoc, hw, reassoc_of% sq₁.fac_right, hα, Category.assoc])) := ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, VerticalPath.ends_fst, Category.assoc, ← hpath, Category.assoc,
          pullback.lift_fst, reassoc_of% sq₁.fac_left]
      · rw [Category.assoc, VerticalPath.ends_snd, Category.assoc, ← hq, Category.assoc,
          pullback.lift_snd, reassoc_of% sq.w]⟩
    have h₂ : sq₂.lift ≫ VerticalPath.source c = sq₁.lift ≫ w := by
      rw [← VerticalPath.ends_fst, reassoc_of% sq₂.fac_right, pullback.lift_fst]
    refine ⟨⟨⟨pullback.lift sq₁.lift sq₂.lift h₂.symm, ?_, ?_⟩⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, sq₁.fac_left]
      · rw [Category.assoc, pullback.lift_snd, sq₂.fac_left]
    · rw [← cancel_mono D.ι, Category.assoc, hq]
      simp only [path, pullback.lift_snd_assoc]
      rw [← VerticalPath.ends_snd, reassoc_of% sq₂.fac_right, pullback.lift_snd]
  have hqtriv : (monomorphisms SSet.{u}).rlp q := by
    refine hqleft.rlp_monomorphisms_of_fibres fun z n u hu ↦ ?_
    let a : A _⦋0⦌ := α.app _ z
    have := hc.rlp_monomorphisms_target ∂Δ[n].ι (monomorphisms.infer_property _)
    have sqv : CommSq (u ≫ path) ∂Δ[n].ι (VerticalPath.target c) (SSet.const z.1) := ⟨by
      rw [Category.assoc, ← hq, reassoc_of% hu, const_comp, comp_const]
      rfl⟩
    let s := sqv.lift ≫ VerticalPath.source c
    have hs : s ≫ c = SSet.const (i.app _ a) := by
      rw [Category.assoc, VerticalPath.source_comp, ← VerticalPath.target_comp,
        reassoc_of% sqv.fac_right, const_comp]
      exact congrArg SSet.const (congrArg (fun φ : (D : SSet.{u}) ⟶ B ↦ φ.app _ z) hα).symm
    have hconst : ∀ {X : SSet.{u}} (x : X _⦋0⦌) {d} (y : (Δ[n] : SSet.{u}).obj d),
        (SSet.const x : Δ[n] ⟶ X).app d y = (SSet.const x : Δ[0] ⟶ X).app d
          (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) :=
      fun {_} x {_} y ↦ rfl
    obtain ⟨x₀, ⟨hx₀, hx₀'⟩, -⟩ := hbij a (yonedaEquiv s) (by
      rw [← yonedaEquiv_comp, hs]; rfl)
    let x : Δ[n] ⟶ E := yonedaEquiv.symm x₀
    have hxw : x ≫ w = s := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx₀'])
    have hxp : x ≫ p = SSet.const a := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx₀]; rfl)
    have hxu : ∂Δ[n].ι ≫ x = u ≫ pr := by
      ext d y
      refine (hbij a (s.app d y.1) ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · exact (congrArg (fun φ : Δ[n] ⟶ B ↦ φ.app d y.1) hs).trans (hconst _ y.1)
      · exact (congrArg (fun φ : Δ[n] ⟶ A ↦ φ.app d y.1) hxp).trans (hconst _ y.1)
      · exact congrArg (fun φ : Δ[n] ⟶ C ↦ φ.app d y.1) hxw
      · refine (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ A ↦ φ.app d y) (?_ :
          (u ≫ pr) ≫ p = ∂Δ[n].ι ≫ SSet.const a)).trans (hconst _ y.1)
        rw [Category.assoc, ← hqα, reassoc_of% hu, const_comp, comp_const]
      · exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ C ↦ φ.app d y) (show (u ≫ pr) ≫ w =
          ∂Δ[n].ι ≫ s by
            rw [Category.assoc, hpath, ← Category.assoc u path, ← sqv.fac_left, Category.assoc])
    refine ⟨pullback.lift x sqv.lift hxw, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hxu]
      · rw [Category.assoc, pullback.lift_snd, sqv.fac_left]
    · rw [← cancel_mono D.ι, Category.assoc, hq, const_comp]
      simp only [path, pullback.lift_snd_assoc]
      exact sqv.fac_right
  let Q := pushforward q
  let j₀ := pushforwardIncl q
  have hQ : (monomorphisms SSet.{u}).rlp Q.proj := rlp_monomorphisms_pushforward hqtriv
  have hQB : leftFibrations (Q.proj ≫ c) := leftHornInclusions.{u}.rlp.comp_mem _ _
    (fun _ _ m hm ↦ hQ m (by obtain ⟨k, hk⟩ := hm; exact monomorphisms.infer_property _)) hc
  -- The section and the vertical deformation onto it.
  let s : E ⟶ P := pullback.lift (𝟙 E) (w ≫ VerticalPath.refl c) (by simp)
  have hs : s ≫ pr = 𝟙 E := pullback.lift_fst _ _ _
  have hsq : s ≫ q ≫ D.ι = w := by
    rw [hq]
    simp only [s, path, pullback.lift_snd_assoc, Category.assoc, VerticalPath.refl_target,
      Category.comp_id]
  obtain ⟨H, hH, hH₀, hH₁, hHs⟩ := exists_contraction_of_section hpr hs
  have hqc : q ≫ D.ι ≫ c = pr ≫ p ≫ i := by
    rw [reassoc_of% hq, VerticalPath.target_comp, hproj]
  obtain ⟨R, hR, hRu, -⟩ := hQB.exists_homotopy_lift (moveDomain q s).ι
    (fst Q.total Δ[1] ≫ Q.proj ≫ c) (move H hHs) (𝟙 _)
    (move_comp (by rw [hqc, reassoc_of% hH]))
    (by rw [Category.id_comp, ι₀_fst_assoc]) (by rw [Category.comp_id, ι₀_move hH₀])
  obtain ⟨r, hr, hre⟩ := exists_retraction_sectionPart hH₁ rfl R hR hRu
  have hrB : r ≫ (sectionPart q s).ι ≫ Q.proj ≫ c = Q.proj ≫ c := by
    rw [reassoc_of% hr, hR, ι₁_fst_assoc]
  have hjπ : sectionIncl q s ≫ (sectionPart q s).ι ≫ Q.proj ≫ c = p ≫ i := by
    rw [sectionIncl_ι_assoc, pushforwardIncl_proj_assoc, hqc, reassoc_of% hs]
  refine ⟨_, (sectionPart q s).ι ≫ Q.proj ≫ c, sectionIncl q s, fun Z W m hm ↦ ?_, hjπ,
    fun d ↦ sectionIncl_injective q s hs d, ?_, ?_⟩
  · refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hQB m hm
    have sq' : CommSq (top ≫ (sectionPart q s).ι) m (Q.proj ≫ c) bot :=
      ⟨by rw [Category.assoc, sq.w]⟩
    exact ⟨⟨⟨sq'.lift ≫ r, by rw [← Category.assoc, sq'.fac_left, Category.assoc, hre,
      Category.comp_id], by rw [Category.assoc, hrB, sq'.fac_right]⟩⟩⟩
  · intro d t a hta
    obtain ⟨x, hx⟩ := exists_sectionIncl_eq q s t ⟨a, hta.symm⟩
    refine ⟨x, (mono_iff_injective (i.app d)).1 inferInstance ?_, hx⟩
    subst hx
    exact (congrArg (fun φ : E ⟶ B ↦ φ.app d x) hjπ).symm.trans hta
  · intro K L k _ κ l₀ hl₀
    obtain ⟨l, hl, hkl, -⟩ := exists_lift_sectionPart hQ hre hrB k κ l₀ (by rw [hsq, hl₀])
    exact ⟨l, hl, hkl⟩

end SSet.leftFibrations
