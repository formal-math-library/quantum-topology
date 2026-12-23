import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.GenerationDetects.Boxes
import Canon.Lemmas.InfinityCat.GenerationDetects.RestrictEnd
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Boxes in slices under diagrams

Sections of the slice under `p : K ⟶ D` over an edge `e` are lifts of maps out of `K ⊗ B` against
the restriction of slices over `e` to slices over its target.  Such lifts exist for all maps
whose vertices lie over a set of objects as soon as they exist in the fibres over these objects,
so the section property for the slices under the values of `p` gives it for the slice under `p`.

## Main results

* `InfinityCat.altSliceOver.exists_lift_of_mem`: lifting from the fibres.
* `InfinityCat.solvesBoxes_of_values`: from the values of a diagram to the diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)
open altSliceOver (restrictEnd endPoint eval)

variable {K B D : SSet.{u}} {e : Δ[1] ⟶ D} {p : K ⟶ D}

/-- Lifts out of `K ⊗ B` over `p` give sections of the slice under `p`. -/
theorem solvesBoxes_of_lifts (h : ∀ ⦃B : SSet.{u}⦄ (A : B.Subcomplex)
      (f : K ⊗ (A : SSet.{u}) ⟶ altSliceOver e) (v : K ⊗ B ⟶ altSliceOver (endPoint e)),
      f ≫ restrictEnd e = K ◁ A.ι ≫ v → v ≫ altSliceOver.forget (endPoint e) = fst _ _ ≫ p →
      ∃ L : K ⊗ B ⟶ altSliceOver e, K ◁ A.ι ≫ L = f ∧ L ≫ restrictEnd e = v) :
    SolvesBoxes (altSlice.forget p) e := by
  intro B A a b ha hb hab
  obtain ⟨Ga, va, a₀, a₁, rfl⟩ := altSlice.exists_lift_eq a
  obtain ⟨Gb, vb, b₀, b₁, rfl⟩ := altSlice.exists_lift_eq b
  rw [altSlice.lift_forget'] at ha hb
  subst ha hb
  rw [altSlice.comp_lift, altSlice.comp_lift] at hab
  obtain ⟨habG, -⟩ := altSlice.eq_of_lift_eq hab
  let σ : ∀ Z : SSet.{u}, ((K ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] ⊗ Z)) ⊗ Δ[1] := fun Z =>
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _)
  let f : K ⊗ (A : SSet.{u}) ⟶ altSliceOver e := altSliceOver.lift (σ _ ≫ Ga) (fst _ _ ≫ p)
    (by
      ext d ⟨⟨k, z⟩, ε⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app a₀ d)
        ((k, (ε, z)) : (K ⊗ (Δ[1] ⊗ (A : SSet.{u}))).obj d))
    (by
      ext d ⟨⟨k, z⟩, ε⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app a₁ d)
        ((k, (ε, z)) : (K ⊗ (Δ[1] ⊗ (A : SSet.{u}))).obj d))
  let v : K ⊗ B ⟶ altSliceOver (endPoint e) :=
    altSliceOver.lift ((fst (K ⊗ B) Δ[0] ▷ Δ[1]) ≫ Gb) (fst _ _ ≫ p)
    (by rw [ι₀_comp_assoc, b₀])
    (by
      rw [ι₁_comp_assoc, b₁]
      ext d ⟨⟨k, z⟩, o⟩
      exact congrArg (e.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hfE : (f ▷ Δ[1] ▷ Δ[1]) ≫ eval e = σ _ ≫ Ga := altSliceOver.lift_eval _ _ _ _
  have hfv : f ≫ restrictEnd e = K ◁ A.ι ≫ v := by
    refine altSliceOver.hom_ext ?_ ?_
    · rw [altSliceOver.comp_restrictEnd_eval, altSliceOver.lift_eval,
        MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, altSliceOver.lift_eval]
      ext d ⟨⟨⟨k, z⟩, o⟩, t⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app habG d)
        (((k, z), t) : ((K ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d))
      exact congrArg (fun ε => Ga.app d ((k, (ε, z)), t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · rw [Category.assoc, altSliceOver.restrictEnd_forget, altSliceOver.lift_forget,
        Category.assoc, altSliceOver.lift_forget, whiskerLeft_fst_assoc]
  obtain ⟨L, hLf, hLv⟩ := h A f v hfv (altSliceOver.lift_forget _ _ _ _)
  have hLp : L ≫ altSliceOver.forget e = fst _ _ ≫ p := by
    rw [← altSliceOver.restrictEnd_forget e, ← Category.assoc, hLv, altSliceOver.lift_forget]
  let τ : (K ⊗ (Δ[1] ⊗ B)) ⊗ Δ[1] ⟶ ((K ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _)
  refine ⟨altSlice.lift (τ ≫ (L ▷ Δ[1] ▷ Δ[1]) ≫ eval e) (fst _ _ ≫ e) ?_ ?_, ?_, ?_,
    altSlice.lift_forget' _ _ _ _⟩
  · ext d ⟨k, ε, y⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₀_eval e) d)
      ((L.app d (k, y), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hLp d) ((k, y) : (K ⊗ B).obj d)
  · ext d ⟨k, ε, y⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₁_eval e) d)
      ((L.app d (k, y), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨k, ε, z⟩, t⟩
    change (eval e).app d ((L.app d (k, z.1), ε), t) = _
    have hz : L.app d ((k, z.1) : (K ⊗ B).obj d) = f.app d (k, z) := ConcreteCategory.congr_hom
      (NatTrans.congr_app hLf d) ((k, z) : (K ⊗ (A : SSet.{u})).obj d)
    rw [hz]
    have key := ConcreteCategory.congr_hom (NatTrans.congr_app hfE d)
      ((((k, z), ε), t) : (((K ⊗ (A : SSet.{u})) ⊗ Δ[1]) ⊗ Δ[1]).obj d)
    exact key
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨k, y⟩, t⟩
    let o : (Δ[0] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
    have key := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun φ => (φ ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)) hLv) d)
      ((((k, y), o), t) : (((K ⊗ B) ⊗ Δ[0]) ⊗ Δ[1]).obj d)
    rw [altSliceOver.comp_restrictEnd_eval, altSliceOver.lift_eval] at key
    refine Eq.trans ?_ key
    exact congrArg (fun ε => ((L ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((k, y), ε), t))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)

/-- Sections of the slice under `p` give lifts out of `K ⊗ B` over `p`. -/
theorem SolvesBoxes.exists_lift (hp : SolvesBoxes (altSlice.forget p) e) (A : B.Subcomplex)
    (f : K ⊗ (A : SSet.{u}) ⟶ altSliceOver e) (v : K ⊗ B ⟶ altSliceOver (endPoint e))
    (hfv : f ≫ restrictEnd e = K ◁ A.ι ≫ v)
    (hv : v ≫ altSliceOver.forget (endPoint e) = fst _ _ ≫ p) :
    ∃ L : K ⊗ B ⟶ altSliceOver e, K ◁ A.ι ≫ L = f ∧ L ≫ restrictEnd e = v := by
  have hf : f ≫ altSliceOver.forget e = fst _ _ ≫ p := by
    rw [← altSliceOver.restrictEnd_forget e, ← Category.assoc, hfv, Category.assoc, hv,
      whiskerLeft_fst_assoc]
  let τ : ∀ Z : SSet.{u}, (K ⊗ (Δ[1] ⊗ Z)) ⊗ Δ[1] ⟶ ((K ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] := fun Z =>
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _)
  let pt : (K ⊗ B) ⊗ Δ[1] ⟶ ((K ⊗ B) ⊗ Δ[0]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1]
  obtain ⟨l, hla, hlb, hlπ⟩ := hp A
    (altSlice.lift (τ _ ≫ (f ▷ Δ[1] ▷ Δ[1]) ≫ eval e) (fst _ _ ≫ e) (by
      ext d ⟨k, ε, z⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₀_eval e) d)
        ((f.app d (k, z), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf d)
        ((k, z) : (K ⊗ (A : SSet.{u})).obj d)) (by
      ext d ⟨k, ε, z⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₁_eval e) d)
        ((f.app d (k, z), ε) : (altSliceOver e ⊗ Δ[1] : SSet.{u}).obj d)))
    (altSlice.lift (pt ≫ (v ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)) (endMap 1 B ≫ fst _ _ ≫ e) (by
      ext d ⟨k, y⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₀_eval (endPoint e)) d)
        ((v.app d (k, y), (stdSimplex.isTerminalObj₀.from (K ⊗ B)).app d (k, y)) :
          (altSliceOver (endPoint e) ⊗ Δ[0] : SSet.{u}).obj d)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hv d) ((k, y) : (K ⊗ B).obj d)) (by
      ext d ⟨k, y⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (altSliceOver.ι₁_eval (endPoint e)) d)
        ((v.app d (k, y), (stdSimplex.isTerminalObj₀.from (K ⊗ B)).app d (k, y)) :
          (altSliceOver (endPoint e) ⊗ Δ[0] : SSet.{u}).obj d)).trans ?_
      exact congrArg (e.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)))
    (altSlice.lift_forget' _ _ _ _) (altSlice.lift_forget' _ _ _ _) (by
      rw [altSlice.comp_lift, altSlice.comp_lift]
      congr 1
      ext d ⟨⟨k, z⟩, t⟩
      have key := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun φ => (φ ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)) hfv) d)
        ((((k, z), (stdSimplex.isTerminalObj₀.from (K ⊗ (A : SSet.{u}))).app d (k, z)), t) :
          (((K ⊗ (A : SSet.{u})) ⊗ Δ[0]) ⊗ Δ[1]).obj d)
      rw [altSliceOver.comp_restrictEnd_eval] at key
      refine Eq.trans ?_ (key.trans ?_)
      · exact congrArg (fun ε => ((f ▷ Δ[1] ▷ Δ[1]) ≫ eval e).app d (((k, z), ε), t))
          (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · exact congrArg (fun o => ((v ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d (((k, z.1), o), t))
          (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))
  obtain ⟨G, w, G₀, G₁, rfl⟩ := altSlice.exists_lift_eq l
  rw [altSlice.lift_forget'] at hlπ
  subst hlπ
  rw [altSlice.comp_lift] at hla hlb
  obtain ⟨hGa, -⟩ := altSlice.eq_of_lift_eq hla
  obtain ⟨hGb, -⟩ := altSlice.eq_of_lift_eq hlb
  let σ : ((K ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ (Δ[1] ⊗ B)) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _)
  refine ⟨altSliceOver.lift (σ ≫ G) (fst _ _ ≫ p) ?_ ?_, ?_, ?_⟩
  · ext d ⟨⟨k, y⟩, ε⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app G₀ d)
      ((k, (ε, y)) : (K ⊗ (Δ[1] ⊗ B)).obj d)
  · ext d ⟨⟨k, y⟩, ε⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app G₁ d)
      ((k, (ε, y)) : (K ⊗ (Δ[1] ⊗ B)).obj d)
  · refine altSliceOver.hom_ext ?_ (by
      rw [Category.assoc, altSliceOver.lift_forget, hf, whiskerLeft_fst_assoc])
    rw [MonoidalCategory.comp_whiskerRight, comp_whiskerRight_assoc, altSliceOver.lift_eval]
    ext d ⟨⟨⟨k, z⟩, ε⟩, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGa d)
      (((k, (ε, z)), t) : ((K ⊗ (Δ[1] ⊗ (A : SSet.{u}))) ⊗ Δ[1]).obj d)
  · refine altSliceOver.hom_ext ?_ (by
      rw [Category.assoc, altSliceOver.restrictEnd_forget, altSliceOver.lift_forget, hv])
    rw [altSliceOver.comp_restrictEnd_eval, altSliceOver.lift_eval]
    ext d ⟨⟨⟨k, y⟩, o⟩, t⟩
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hGb d)
      (((k, y), t) : ((K ⊗ B) ⊗ Δ[1]).obj d)).trans ?_)
    · exact congrArg (fun ε => G.app d ((k, (ε, y)), t)) (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · exact congrArg (fun o => ((v ▷ Δ[0] ▷ Δ[1]) ≫ eval (endPoint e)).app d (((k, y), o), t))
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))

variable [Quasicategory D] {P : Set (D _⦋0⦌)}

/-- Boundaries lift against the restriction to the target over a simplex whose first vertex has
the section property. -/
theorem altSliceOver.exists_lift_boundary {n : ℕ} (f : (∂Δ[n] : SSet.{u}) ⟶ altSliceOver e)
    (v : Δ[n] ⟶ altSliceOver (endPoint e)) (hfv : f ≫ restrictEnd e = ∂Δ[n].ι ≫ v)
    (hd : SolvesBoxes (altSlice.forget (SSet.const (SSet.yonedaEquiv
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ v ≫ altSliceOver.forget (endPoint e))) :
        (Δ[0] : SSet.{u}) ⟶ D)) e) :
    ∃ g : Δ[n] ⟶ altSliceOver e, ∂Δ[n].ι ≫ g = f ∧ g ≫ restrictEnd e = v := by
  let Z : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let H : Δ[1] ⊗ Δ[n] ⟶ altSliceOver (endPoint e) := contraction n ≫ v
  have hH₁ : endMap 1 Δ[n] ≫ H = v := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ v) (endIncl_one_contraction n)).trans (Category.id_comp v))
  have hH₀ : endMap 0 Δ[n] ≫ H = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (endIncl_zero_contraction n))
  -- push the boundary over the first vertex
  let u₀ : Δ[1] ⊗ ((⊥ : (Z : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ altSliceOver e :=
    { app := fun d => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => by ext z; exact z.2.2.elim }
  obtain ⟨L, hL, -, hL₁⟩ := exists_homotopy_lift_one e (⊥ : (Z : SSet.{u}).Subcomplex) u₀
    (Δ[1] ◁ Z.ι ≫ H) f (by ext d z; exact z.2.2.elim)
    (by rw [hfv, ← hH₁, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
      comp_const, Category.comp_id])
    (by ext d z; exact z.2.elim)
  -- fill there
  let v₀ : Δ[n] ⟶ altSliceOver (endPoint e) := endMap 0 Δ[n] ≫ H
  have hv₀ : v₀ ≫ altSliceOver.forget (endPoint e) = SSet.const (SSet.yonedaEquiv
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ v ≫ altSliceOver.forget (endPoint e))) := by
    simp only [v₀, hH₀, const_comp, SSet.yonedaEquiv_const]
    rfl
  let pr : ∀ Y : SSet.{u}, Y ⟶ Δ[0] ⊗ Y := fun Y =>
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Y)
  obtain ⟨g', hg'f, hg'v⟩ := hd.exists_lift Z (snd _ _ ≫ endMap 0 (Z : SSet.{u}) ≫ L)
    (snd _ _ ≫ v₀) (by
      rw [whiskerLeft_snd_assoc, Category.assoc, Category.assoc, hL, lift_whiskerLeft_assoc,
        Category.id_comp]
      simp only [v₀]
      rw [← Category.assoc Z.ι, comp_lift, comp_const, Category.comp_id])
    (by rw [Category.assoc, hv₀, comp_const, comp_const])
  let g₀ : Δ[n] ⟶ altSliceOver e := pr _ ≫ g'
  have hg₀ : Z.ι ≫ g₀ = endMap 0 (Z : SSet.{u}) ≫ L := by
    have : Z.ι ≫ pr Δ[n] = pr _ ≫ Δ[0] ◁ Z.ι :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [pr])
    simp only [g₀]
    rw [reassoc_of% this, hg'f, lift_snd_assoc, Category.id_comp]
  -- move back
  obtain ⟨M, hM, hML, -⟩ := exists_homotopy_lift_zero e Z L H g₀ hL
    (by simp only [g₀]; rw [Category.assoc, hg'v, lift_snd_assoc, Category.id_comp]) hg₀.symm
    fun m z hz => by
      have hz₀ : (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op z =
          stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hz 0
        exact SSet.stdSimplex.ext _ _ fun o => le_antisymm
          (hi ▸ (stdSimplex.asOrderHom z).monotone (Fin.zero_le i)) (Fin.zero_le _)
      refine ⟨SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ v ≫
        altSliceOver.forget (endPoint e)), ?_⟩
      rw [hz₀]
      have : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ contraction n = SSet.const
            (stdSimplex.obj₀Equiv.symm 0) := by
        rw [show CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[n] : SSet.{u}) _⦋0⦌)) =
          CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
            Δ[1] ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) by simp,
          Category.assoc, whiskerLeft_const_contraction, comp_const]
      simp only [H, Category.assoc, reassoc_of% this, const_comp, SSet.yonedaEquiv_const]
      exact yonedaEquiv_const_one _
  refine ⟨endMap 1 Δ[n] ≫ M, ?_, by rw [Category.assoc, hM, hH₁]⟩
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← hL₁, ← hML,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- Restriction to the target lifts against monomorphisms over maps all of whose vertices have
the section property. -/
theorem altSliceOver.exists_lift_of_mem
    (hP : ∀ d ∈ P, SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) e)
    {Y Z : SSet.{u}} (i : Y ⟶ Z) [Mono i] (f : Y ⟶ altSliceOver e)
    (v : Z ⟶ altSliceOver (endPoint e)) (hfv : f ≫ restrictEnd e = i ≫ v)
    (hv : ∀ z, (v ≫ altSliceOver.forget (endPoint e)).app _ z ∈ P) :
    ∃ g : Z ⟶ altSliceOver e, i ≫ g = f ∧ g ≫ restrictEnd e = v := by
  let T : (altSliceOver (endPoint e)).Subcomplex :=
    fullSubcomplex _ ((altSliceOver.forget (endPoint e)).app _ ⁻¹' P)
  let S : (altSliceOver e).Subcomplex := T.preimage (restrictEnd e)
  let q : (S : SSet.{u}) ⟶ T := Subcomplex.lift (S.ι ≫ restrictEnd e) (by
    rintro d _ ⟨z, rfl⟩
    exact z.2)
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {f₀ v₀} sq => ?_⟩
    obtain ⟨g, hgf, hgv⟩ := exists_lift_boundary (f₀ ≫ S.ι) (v₀ ≫ T.ι)
      (by rw [Category.assoc, show S.ι ≫ restrictEnd e = q ≫ T.ι from (Subcomplex.lift_ι _ _).symm,
        reassoc_of% sq.w])
      (hP _ (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        have h := (vertex_mem_fullSubcomplex_iff _).1
          (v₀.app _ (stdSimplex.obj₀Equiv.symm 0)).2
        exact h))
    refine ⟨⟨⟨Subcomplex.lift g ?_, ?_, ?_⟩⟩⟩
    · rintro d _ ⟨z, rfl⟩
      change (g ≫ restrictEnd e).app d z ∈ T.obj d
      rw [hgv]
      exact (v₀.app d z).2
    · rw [← cancel_mono S.ι]
      exact (Category.assoc _ _ _).trans hgf
    · rw [← cancel_mono T.ι]
      exact hgv
  have := hq i (MorphismProperty.monomorphisms.infer_property i)
  have hvT : Subcomplex.range v ≤ T := range_le_fullSubcomplex v hv
  have sq : CommSq (Subcomplex.lift f (by
      rintro d _ ⟨y, rfl⟩
      change (f ≫ restrictEnd e).app d y ∈ T.obj d
      rw [hfv]
      exact hvT d ⟨_, rfl⟩)) i q (Subcomplex.lift v hvT) := ⟨by
    rw [← cancel_mono T.ι]
    exact hfv⟩
  refine ⟨sq.lift ≫ S.ι, ?_, ?_⟩
  · exact congrArg (· ≫ S.ι) sq.fac_left
  · exact congrArg (· ≫ T.ι) sq.fac_right

/-- If the slices under the values of a diagram have the section property over `e`, so does the
slice under the diagram. -/
theorem solvesBoxes_of_values (hp : ∀ k : K _⦋0⦌,
    SolvesBoxes (altSlice.forget (SSet.const (p.app _ k) : (Δ[0] : SSet.{u}) ⟶ D)) e) :
    SolvesBoxes (altSlice.forget p) e :=
  solvesBoxes_of_lifts fun B A f v hfv hv =>
    have := mono_whiskerLeft K A.ι
    altSliceOver.exists_lift_of_mem (P := Set.range (p.app _))
      (by rintro _ ⟨k, rfl⟩; exact hp k) (K ◁ A.ι) f v hfv
      (fun z => ⟨z.1, by rw [hv]; rfl⟩)

end InfinityCat
