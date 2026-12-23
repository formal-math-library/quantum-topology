import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# CoCartesian lifts of homotopies in a module

For a module `(s, r)` over a symmetric monoidal infinity-category `q`, a homotopy in the sets
with a marked point together with one in `q` over it, with coCartesian components, lifts to the
module with coCartesian components from any start, relative to a simplicial subset.  Two lifts of
the same homotopy with naturally equivalent starts have naturally equivalent ends.

## Main definitions and results

* `InfinityCat.algebraOverMarked q ι`: the pullback of `q` to the marked sets.
* `InfinityCat.IsCommutativeModule.exists_homotopy_lift`
* `InfinityCat.IsCommutativeModule.exists_transformation_ends`
* `InfinityCat.IsCommutativeModule.areNaturallyEquivalentOver_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

variable {V M : SSet.{u}}

/-- The pullback of `q` to the sets with marked points. -/
noncomputable abbrev algebraOverMarked (q : V ⟶ NFin.{u}) (ι : Type) : SSet.{u} :=
  pullback q (NMarked.collapse : NMarked.{u} ι ⟶ NFin.{u})

namespace IsCommutativeModule

variable {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

/-- The map of the module to the pullback of the algebra. -/
noncomputable abbrev toAlgebraOver : M ⟶ algebraOverMarked q Unit :=
  pullback.lift r s h.comp_eq

include h

/-- The algebra pulled back to the marked sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_algebraOver (ι : Type) :
    IsCoCartesianFibration (pullback.snd q (NMarked.collapse : NMarked.{u} ι ⟶ NFin.{u})) :=
  IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
    h.isSymmetricMonoidal.isCoCartesianFibration

/-- The composite of the map to the pulled back algebra is the map to the marked sets. -/
theorem toAlgebraOver_snd : h.toAlgebraOver ≫ pullback.snd _ _ = s :=
  pullback.lift_snd _ _ _

/-- The map to the pulled back algebra preserves coCartesian edges. -/
theorem isCoCartesianEdge_toAlgebraOver (e : M _⦋1⦌)
    (he : IsCoCartesianEdge (h.toAlgebraOver ≫ pullback.snd _ _) e) :
    IsCoCartesianEdge (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
      (h.toAlgebraOver.app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  rw [h.toAlgebraOver_snd] at he
  exact (congrArg (fun φ : M ⟶ V => IsCoCartesianEdge q (φ.app _ e))
    (pullback.lift_fst r s h.comp_eq)).mpr (h.isCoCartesianEdge_map e he)

/-- An edge over a coCartesian edge of `q` lifts, from any object over its source, to an edge
that is coCartesian over both bases. -/
theorem exists_edge_lift (y : M _⦋0⦌) (w : (algebraOverMarked q Unit) _⦋1⦌)
    (hy : (algebraOverMarked q Unit).δ 1 w = h.toAlgebraOver.app _ y)
    (hw : IsCoCartesianEdge q ((pullback.fst q NMarked.collapse).app _ w)) :
    ∃ f : M _⦋1⦌, M.δ 1 f = y ∧ h.toAlgebraOver.app _ f = w ∧
      IsCoCartesianEdge h.toAlgebraOver f ∧ IsCoCartesianEdge s f := by
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_isCoCartesianEdge_lift_over h.isIsofibration
    (h.isCoCartesianFibration_algebraOver Unit)
    ((congrArg IsCoCartesianFibration h.toAlgebraOver_snd).mpr h.isCoCartesianFibration)
    h.isCoCartesianEdge_toAlgebraOver y w hy
    (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) hw)
  exact ⟨f, h₁, h₂, h₃,
    (congrArg (IsCoCartesianEdge · f) h.toAlgebraOver_snd).mp h₄⟩

/-- An edge of the module is coCartesian over the marked sets exactly when it is coCartesian over
the pulled back algebra and its image there is coCartesian. -/
theorem isCoCartesianEdge_toAlgebraOver_of_base {e : M _⦋1⦌} (he : IsCoCartesianEdge s e) :
    IsCoCartesianEdge h.toAlgebraOver e :=
  ((isCoCartesianEdge_comp_iff_of_preserves h.isIsofibration h.isCoCartesianEdge_toAlgebraOver e).1
    ((congrArg (IsCoCartesianEdge · e) h.toAlgebraOver_snd).mpr he)).1

/-- CoCartesian lifts of homotopies, relative to a simplicial subset. -/
theorem exists_homotopy_lift_of_mono {A K : SSet.{u}} (i : A ⟶ K) [Mono i] (a : K ⟶ M)
    (S : K ⊗ Δ[1] ⟶ NMarked.{u} Unit) (G : K ⊗ Δ[1] ⟶ V) (hG : G ≫ q = S ≫ NMarked.collapse)
    (hS₀ : ι₀ ≫ S = a ≫ s) (hG₀ : ι₀ ≫ G = a ≫ r)
    (g : A ⊗ Δ[1] ⟶ M) (hgs : g ≫ s = i ▷ Δ[1] ≫ S) (hgr : g ≫ r = i ▷ Δ[1] ≫ G)
    (hg₀ : ι₀ ≫ g = i ≫ a)
    (hgc : ∀ k : A _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))
    (hGc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    ∃ H : K ⊗ Δ[1] ⟶ M, H ≫ s = S ∧ H ≫ r = G ∧ i ▷ Δ[1] ≫ H = g ∧ ι₀ ≫ H = a ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  have := h.isIsofibration.2.2.1
  let φ := h.toAlgebraOver
  let W : K ⊗ Δ[1] ⟶ algebraOverMarked q Unit := pullback.lift G S hG
  have hswap : ∀ T : SSet.{u}, lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫
      lift (snd Δ[1] T) (fst Δ[1] T) = ι₀ := fun T => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_snd, ι₀_fst]
    · rw [Category.assoc, lift_snd, lift_fst, ι₀_snd]
  have hedge : ∀ {T Y : SSet.{u}} (G' : T ⊗ Δ[1] ⟶ Y) (k : T _⦋0⦌),
      lift (𝟙 Δ[1]) (SSet.const k) ≫ lift (snd Δ[1] T) (fst Δ[1] T) ≫ G' =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ G' := fun G' k => by
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
  have hi : Δ[1] ◁ i ≫ lift (snd Δ[1] K) (fst Δ[1] K) =
      lift (snd Δ[1] A) (fst Δ[1] A) ≫ i ▷ Δ[1] :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := exists_coCartesian_lift_homotopy_of_mono (p := φ) i a
    (lift (snd _ _) (fst _ _) ≫ W) (lift (snd _ _) (fst _ _) ≫ g)
    (by
      rw [← Category.assoc, hswap]
      apply pullback.hom_ext
      · simp only [W, φ, Category.assoc, pullback.lift_fst, hG₀]
      · simp only [W, φ, Category.assoc, pullback.lift_snd, hS₀])
    (by
      rw [← Category.assoc (Δ[1] ◁ i), hi, Category.assoc, Category.assoc]
      refine congrArg (lift _ _ ≫ ·) (pullback.hom_ext ?_ ?_)
      · simp only [W, φ, Category.assoc, pullback.lift_fst, hgr]
      · simp only [W, φ, Category.assoc, pullback.lift_snd, hgs])
    (by rw [← Category.assoc, hswap, hg₀])
    (fun k => by
      rw [hedge]
      exact h.isCoCartesianEdge_toAlgebraOver_of_base (hgc k))
    (fun k _ => by
      rw [hedge]
      obtain ⟨f, h₁, h₂, h₃, -⟩ := h.exists_edge_lift (a.app _ k)
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W))
        (by
          have e : ι₀ ≫ W = a ≫ φ := by
            apply pullback.hom_ext
            · simp only [W, φ, Category.assoc, pullback.lift_fst, hG₀]
            · simp only [W, φ, Category.assoc, pullback.lift_snd, hS₀]
          refine Eq.trans ?_ (congrArg (fun ψ : K ⟶ _ => ψ.app _ k) e)
          rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, NatTrans.comp_app,
            NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
          exact congrArg (W.app _) (Prod.ext
            (const_app_zero (X := (Δ[1] : SSet.{u})) (Y := K) k (stdSimplex.obj₀Equiv.symm 0))
            (const_app_zero (X := K) (Y := (Δ[1] : SSet.{u}))
              (stdSimplex.obj₀Equiv.symm 0) k).symm))
        (by
          rw [← SSet.yonedaEquiv_comp, Category.assoc]
          simp only [W, pullback.lift_fst]
          exact hGc k)
      exact ⟨f, h₁, h₃, h₂⟩)
  refine ⟨lift (snd _ _) (fst _ _) ≫ l, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [← h.toAlgebraOver_snd, Category.assoc, reassoc_of% hl₁, ← Category.assoc, comp_lift,
      lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
    exact pullback.lift_snd _ _ _
  · rw [show r = φ ≫ pullback.fst _ _ from (pullback.lift_fst _ _ _).symm, Category.assoc,
      reassoc_of% hl₁, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
    exact pullback.lift_fst _ _ _
  · have e : i ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ i :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% e, hl₂, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hl₃
  · rw [← Category.assoc (lift (SSet.const k) _), comp_lift, lift_snd, lift_fst]
    have hl : IsCoCartesianEdge h.toAlgebraOver
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := hl₄ k
    rw [← h.toAlgebraOver_snd]
    refine IsCoCartesianEdge.comp_of_app hl
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_)
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
      reassoc_of% hl₁, hedge]
    simp only [W, pullback.lift_fst]
    exact hGc k

/-- CoCartesian lifts of homotopies. -/
theorem exists_homotopy_lift {K : SSet.{u}} (a : K ⟶ M)
    (S : K ⊗ Δ[1] ⟶ NMarked.{u} Unit) (G : K ⊗ Δ[1] ⟶ V) (hG : G ≫ q = S ≫ NMarked.collapse)
    (hS₀ : ι₀ ≫ S = a ≫ s) (hG₀ : ι₀ ≫ G = a ≫ r)
    (hGc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    ∃ H : K ⊗ Δ[1] ⟶ M, H ≫ s = S ∧ H ≫ r = G ∧ ι₀ ≫ H = a ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  let e : ∀ (T : SSet.{u}) (f f' : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ T), f = f' :=
    fun T f f' => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim
  let g : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    fst _ _ ≫ SSet.Subcomplex.isInitialBot.to M
  obtain ⟨H, h₁, h₂, -, h₄, h₅⟩ := h.exists_homotopy_lift_of_mono i a S G hG hS₀ hG₀ g
    (e _ _ _) (e _ _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _) (fun k => k.2.elim) hGc
  exact ⟨H, h₁, h₂, h₄, h₅⟩

/-- Two lifts `H`, `H'` with coCartesian components of the same homotopy and a natural
equivalence over the algebra of their starts give one of their ends that makes the components
commute. -/
theorem exists_transformation_ends [Quasicategory M] {K : SSet.{u}} {H H' : K ⊗ Δ[1] ⟶ M}
    (hH : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    (hH' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H')))
    (hs : H ≫ s = H' ≫ s) (hr : H ≫ r = H' ≫ r) {θ : K ⊗ Δ[1] ⟶ M} (hθ₀ : ι₀ ≫ θ = ι₀ ≫ H)
    (hθ₁ : ι₁ ≫ θ = ι₀ ≫ H') (hθ : θ ≫ h.toAlgebraOver = fst _ _ ≫ ι₀ ≫ H ≫ h.toAlgebraOver)
    (hθi : IsInvertibleTransformation θ) :
    ∃ θ' : K ⊗ Δ[1] ⟶ M, ∃ (hθ'₀ : ι₀ ≫ θ' = ι₁ ≫ H) (hθ'₁ : ι₁ ≫ θ' = ι₁ ≫ H'),
      θ' ≫ h.toAlgebraOver = fst _ _ ≫ ι₁ ≫ H ≫ h.toAlgebraOver ∧ IsInvertibleTransformation θ' ∧
      ∀ k : K _⦋0⦌,
        HomotopyCategory.homMk (component H rfl rfl k).toTruncated ≫
            HomotopyCategory.homMk (component θ' hθ'₀ hθ'₁ k).toTruncated =
          HomotopyCategory.homMk (component θ hθ₀ hθ₁ k).toTruncated ≫
            HomotopyCategory.homMk (component H' rfl rfl k).toTruncated := by
  have := h.isIsofibration.1
  have := h.isIsofibration.2.2.1
  have hθs : θ ≫ s = fst K Δ[1] ≫ ι₀ ≫ H ≫ s := by
    rw [← h.toAlgebraOver_snd, reassoc_of% hθ]
  have hθr : θ ≫ r = fst K Δ[1] ≫ ι₀ ≫ H ≫ r := by
    rw [show r = h.toAlgebraOver ≫ pullback.fst _ _ from (pullback.lift_fst _ _ _).symm,
      reassoc_of% hθ]
  let A := cylinderEnds K
  let g : (A : SSet.{u}) ⊗ Δ[1] ⟶ M := cylinderEnds.desc ![H, H']
  have hj : ∀ (j : Fin 2) {T : SSet.{u}}, cylinderEnds.incl K j ▷ T ≫ A.ι ▷ T ≫
      fst K Δ[1] ▷ T = 𝟙 (K ⊗ T) := fun j T => by
    rw [← comp_whiskerRight, ← comp_whiskerRight, cylinderEnds.incl_ι_assoc, lift_fst,
      id_whiskerRight]
  obtain ⟨L, hL₁, hL₂, hL₃, hL₄, hL₅⟩ := h.exists_homotopy_lift_of_mono A.ι θ
    (fst K Δ[1] ▷ Δ[1] ≫ H ≫ s) (fst K Δ[1] ▷ Δ[1] ≫ H ≫ r)
    (by simp only [Category.assoc, h.comp_eq]) (by rw [ι₀_comp_assoc, hθs])
    (by rw [ι₀_comp_assoc, hθr]) g
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, reassoc_of% hj j]
      fin_cases j
      · rfl
      · exact hs.symm)
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, reassoc_of% hj j]
      fin_cases j
      · rfl
      · exact hr.symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      rw [cylinderEnds.eq_incl z]
      generalize stdSimplex.asOrderHom z.1.2 0 = j
      refine Eq.trans (congrArg (fun ψ : K ⟶ M => ψ.app d z.1.1)
        (show cylinderEnds.incl K j ≫ ι₀ ≫ g = cylinderEnds.incl K j ≫ A.ι ≫ θ from ?_)) rfl
      rw [← ι₀_comp_assoc, cylinderEnds.incl_desc, cylinderEnds.incl_ι_assoc]
      fin_cases j
      · exact hθ₀.symm
      · exact hθ₁.symm)
    (fun k => by
      rw [cylinderEnds.eq_incl k]
      generalize stdSimplex.asOrderHom k.1.2 0 = j
      rw [← const_comp, ← lift_whiskerRight_assoc, cylinderEnds.incl_desc]
      fin_cases j
      · exact hH _
      · exact hH' _)
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact h.isCoCartesianEdge_map _ (hH _))
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ L =
      ι₁ ≫ ![H, H'] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hL₃, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  refine ⟨ι₁ ≫ L, hend 0, hend 1, ?_, fun k => ?_, fun k => ?_⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, hL₂, ι₁_comp_assoc]
    · simp only [Category.assoc, pullback.lift_snd, hL₁, ι₁_comp_assoc]
  · -- the component is coCartesian over a degenerate edge
    have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
    have hqs := h.isCoCartesianFibration.1
    let e : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
    have h₁ : IsCoCartesianEdge s ((ι₁ ≫ L).app _ e) := by
      refine isCoCartesianEdge_app_end hqs L e ?_ hL₅
      rw [hL₄]
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hθi k)
      have ht := isCoCartesianEdge_of_isInvertibleEdge hqs
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ)))
        ⟨I.ofEq rfl⟩
      exact (congrArg (IsCoCartesianEdge s) (SSet.yonedaEquiv_comp _ _)).mp ht
    have h₂ : s.app _ ((ι₁ ≫ L).app _ e) =
        (NMarked.{u} Unit).σ 0 ((ι₁ ≫ H ≫ s).app _ k) := by
      rw [← component_fst_comp (ι₁ ≫ H ≫ s) k, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        Category.assoc]
      refine congrArg (fun ψ : K ⊗ Δ[1] ⟶ _ => SSet.yonedaEquiv (lift (SSet.const k) _ ≫ ψ)) ?_
      rw [Category.assoc, hL₁, ι₁_comp_assoc]
    have := h.isCoCartesianFibration.1
    obtain ⟨I⟩ := h₁.invStruct_of_degenerate h₂
    have e' : (ι₁ ≫ L).app _ e =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₁ ≫ L) :=
      (SSet.yonedaEquiv_comp _ _).symm
    exact e' ▸ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · -- the square is the edge of the cylinder at `k`
    let ek : Edge (X := K ⊗ Δ[1]) (k, stdSimplex.obj₀Equiv.symm 0)
        (k, stdSimplex.obj₀Equiv.symm 1) :=
      pairEdge (Edge.id k) (Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl))
    have he : ∀ φ : K ⊗ Δ[1] ⟶ M,
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ) = φ.app _ ek.edge := fun φ => by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (φ.app _) (Prod.ext
        (const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 _))) rfl)
    have hk : ∀ j : Fin 2, SSet.yonedaEquiv
        (lift (SSet.const ((k, stdSimplex.obj₀Equiv.symm j) : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
          (𝟙 Δ[1]) ≫ L) = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ![H, H'] j) :=
      fun j => congrArg SSet.yonedaEquiv (by
        rw [← cylinderEnds.incl_desc ![H, H'] j]
        refine Eq.trans ?_ (congrArg
          (fun ψ => lift (SSet.const k) (𝟙 Δ[1]) ≫ cylinderEnds.incl K j ▷ Δ[1] ≫ ψ) hL₃)
        rw [← comp_whiskerRight_assoc, cylinderEnds.incl_ι, lift_whiskerRight_assoc, comp_lift,
          comp_const, Category.comp_id]
        rfl)
    refine homMk_comp_eq_of_edge_eq ((homMk_component_square L rfl rfl ek).trans rfl) ?_ ?_ ?_ ?_
    · exact (hk 0).symm
    · exact he (ι₁ ≫ L)
    · exact (he θ).trans (congrArg (fun ψ : K ⊗ Δ[1] ⟶ M => ψ.app _ ek.edge) hL₄.symm)
    · exact (hk 1).symm

/-- Two lifts with coCartesian components of the same homotopy have naturally equivalent ends
over the algebra if their starts are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_ends {K : SSet.{u}} {H H' : K ⊗ Δ[1] ⟶ M}
    (hH : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    (hH' : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H')))
    (hs : H ≫ s = H' ≫ s) (hr : H ≫ r = H' ≫ r)
    (h₀ : AreNaturallyEquivalentOver h.toAlgebraOver (ι₀ ≫ H) (ι₀ ≫ H')) :
    AreNaturallyEquivalentOver h.toAlgebraOver (ι₁ ≫ H) (ι₁ ≫ H') := by
  have := h.isIsofibration.2.2.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have : Quasicategory M := quasicategory_of_innerFibration s
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθi⟩ := h₀.exists_invertibleTransformation
  obtain ⟨θ', h₀', h₁', hθ', hθ'i, -⟩ :=
    h.exists_transformation_ends hH hH' hs hr hθ₀ hθ₁ (by simpa using hθ) hθi
  exact areNaturallyEquivalentOver_of_transformation θ' h₀' h₁' (by simpa using hθ') hθ'i

end IsCommutativeModule

end InfinityCat
