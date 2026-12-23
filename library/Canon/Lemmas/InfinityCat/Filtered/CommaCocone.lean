import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.HomSpaceEdge

/-!
# Cocones in the comma object over a vertex

Let `G : D ⟶ Y` be a map into a quasicategory and `x` a vertex of `Y`. A diagram in the comma
object `G ↓ x` is a diagram `q` in `D` with a cocone of `q ≫ G` with apex `x`. If `q` has a
colimit cocone that `G` carries to a colimit cocone, the universal property gives an arrow to `x`
from the image of the apex, and with it a cocone of the diagram in `G ↓ x`.

## Main results

* `SSet.exists_prism_of_isColimitCocone`: two cocones, the first a colimit, span a prism.
* `SSet.nonempty_coconeSpace_comma`: the diagram in `G ↓ x` has a cocone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits InfinityCat

namespace SSet

variable {K Y : SSet.{u}}

/-- A colimit cocone, followed by the arrow between the apices that the universal property gives,
bounds a prism with any other cocone. -/
theorem exists_prism_of_isColimitCocone [Quasicategory Y] {r : K ⟶ Y}
    {c d : (coconeSpace r) _⦋0⦌} (hc : IsColimitCocone c) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ Y,
      e.app _ (stdSimplex.obj₀Equiv.symm 0) = coconeApex c ∧
      e.app _ (stdSimplex.obj₀Equiv.symm 1) = coconeApex d ∧
      ∃ σ : K ⊗ Δ[2] ⟶ Y, (K ◁ stdSimplex.δ 2) ≫ σ = coconeCylinder c ∧
        (K ◁ stdSimplex.δ 0) ≫ σ = snd K Δ[1] ≫ e ∧
        (K ◁ stdSimplex.δ 1) ≫ σ = coconeCylinder d := by
  have := (hc d) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (homSpace (coconeSpace r) c d))
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit _) :=
    ⟨Subsingleton.elim _ _⟩
  let E := yonedaEquiv.symm (homSpaceEdge (yonedaEquiv sq.lift)).edge
  let Φ := coconeSpaceCylinder E
  have hE₀ : const (stdSimplex.obj₀Equiv.symm 0) ≫ E = yonedaEquiv.symm c := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_zero _)).trans (yonedaEquiv_symm_zero c).symm
  have hE₁ : const (stdSimplex.obj₀Equiv.symm 1) ≫ E = yonedaEquiv.symm d := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_one _)).trans (yonedaEquiv_symm_zero d).symm
  have side : ∀ (i : Fin 2) (b : (coconeSpace r) _⦋0⦌) (j : K ⟶ K ⊗ Δ[1]),
      j = lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm i)) →
      const (stdSimplex.obj₀Equiv.symm i) ≫ E = yonedaEquiv.symm b →
      j ▷ Δ[1] ≫ Φ = coconeCylinder b := by
    intro i b j hj hb
    have h := coconeSpaceCylinder_comp (p := r)
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) E
    rw [hb, coconeSpaceCylinder_yonedaEquiv_symm] at h
    have h' := congrArg
      (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]) ▷ Δ[1] ≫ ·) h
    simp only [← comp_whiskerRight_assoc, lift_fst, MonoidalCategory.id_whiskerRight,
      Category.id_comp, lift_whiskerLeft, const_comp] at h'
    rw [h', hj]
    congr 2
  have side₀ := side 0 c ι₀ rfl hE₀
  have side₁ := side 1 d ι₁ rfl hE₁
  refine ⟨E ≫ pullback.snd _ _, ?_, ?_, ?_⟩
  · exact congrArg (fun z => (pullback.snd _ _ : coconeSpace r ⟶ Y).app _ z)
      (Edge.yonedaEquiv_symm_app_zero _)
  · exact congrArg (fun z => (pullback.snd _ _ : coconeSpace r ⟶ Y).app _ z)
      (Edge.yonedaEquiv_symm_app_one _)
  have b₀ : ι₀ ≫ (snd K Δ[1] ≫ E ≫ pullback.snd _ _) = const (coconeApex c) := by
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg (fun z => const ((pullback.snd _ _ : coconeSpace r ⟶ Y).app _ z))
      (Edge.yonedaEquiv_symm_app_zero _)
  have b₁ : ι₁ ≫ (snd K Δ[1] ≫ E ≫ pullback.snd _ _) = const (coconeApex d) := by
    rw [ι₁_snd_assoc, const_comp]
    exact congrArg (fun z => const ((pullback.snd _ _ : coconeSpace r ⟶ Y).app _ z))
      (Edge.yonedaEquiv_symm_app_one _)
  have h := MapEdge.cls_square Φ (fst K Δ[1] ≫ r) (coconeCylinder d) (coconeCylinder c)
    (snd K Δ[1] ≫ E ≫ pullback.snd _ _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (ι₀_coconeCylinder d) (ι₁_coconeCylinder d) (ι₀_coconeCylinder c) (ι₁_coconeCylinder c)
    b₀ b₁ (ι₀_coconeSpaceCylinder E) side₁ side₀ (ι₁_coconeSpaceCylinder E)
  rw [MapEdge.cls_fst, Category.id_comp] at h
  exact (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h.symm

/-- The map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` equal to the second coordinate at the vertex `0` of the first
factor and constant at `2` at its vertex `1`. -/
def commaSquareToTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun z => stdSimplex.objMk
    ⟨fun i => if stdSimplex.asOrderHom z.1 i = 1 then 2 else
      (stdSimplex.asOrderHom z.2 i).castSucc, fun i j h => by
      have h₁ := (stdSimplex.asOrderHom z.1).monotone h
      have h₂ := (stdSimplex.asOrderHom z.2).monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact absurd (le_antisymm (Fin.le_last _) (by rw [hi] at h₁; exact h₁)) hj
      · exact Fin.le_last _
      · exact Fin.castSucc_le_castSucc_iff.2 h₂⟩
  naturality _ _ _ := rfl

/-- A diagram in the comma object of `G : D ⟶ Y` over a vertex has a cocone when `G` carries a
colimit cocone of its image in `D` to a colimit cocone. -/
theorem nonempty_coconeSpace_comma [Quasicategory Y] {D : SSet.{u}} (G : D ⟶ Y) (x : Y _⦋0⦌)
    (p : K ⟶ comma G (const (X := (Δ[0] : SSet.{u})) x))
    {c : (coconeSpace (p ≫ comma.toProd _ _ ≫ fst _ _)) _⦋0⦌} (hc : MapsToColimit G c) :
    Nonempty ((coconeSpace p) _⦋0⦌) := by
  let H := uncurry (p ≫ comma.toArrow G (const (X := (Δ[0] : SSet.{u})) x))
  obtain ⟨hp₀, hp₁⟩ := comma_ends G (const (X := (Δ[0] : SSet.{u})) x) p
  let r := (p ≫ comma.toProd G (const (X := (Δ[0] : SSet.{u})) x) ≫ fst _ _) ≫ G
  obtain ⟨d, hd, hdx⟩ := exists_coconeCylinder_eq (p := r)
    (lift (snd K Δ[1]) (fst K Δ[1]) ≫ H) x
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H)
      (show ι₀ ≫ lift (snd K Δ[1]) (fst K Δ[1]) =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) by ext n z <;> rfl)).trans
      (hp₀.trans (by simp [r]))))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H)
      (show ι₁ ≫ lift (snd K Δ[1]) (fst K Δ[1]) =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) by ext n z <;> rfl)).trans
      (hp₁.trans (by rw [comp_const, comp_const, comp_const]))))
  obtain ⟨e, he₀, he₁, σ, hσ₂, hσ₀, hσ₁⟩ := exists_prism_of_isColimitCocone
    (d := d) ((mapsToColimit_iff G c).1 hc)
  rw [coconeCylinder_coconeSpaceMap] at hσ₂
  rw [hd] at hσ₁
  rw [hdx] at he₁
  rw [coconeApex_coconeSpaceMap] at he₀
  let b : K ⊗ Δ[1] ⟶ D ⊗ Δ[0] := lift (coconeCylinder c) (stdSimplex.isTerminalObj₀.from _)
  let Q : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ Y :=
    lift (snd _ _ ≫ fst K Δ[1]) (Δ[1] ◁ snd K Δ[1] ≫ commaSquareToTriangle) ≫ σ
  have Q₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[1])) ≫ Q =
      b ≫ fst _ _ ≫ G := by
    rw [show b ≫ fst _ _ ≫ G = coconeCylinder c ≫ G by simp [b], ← hσ₂]
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_))
    exact (Fin.succAbove_last_apply _).symm
  have Q₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (K ⊗ Δ[1])) ≫ Q =
      b ≫ snd _ _ ≫ const x := by
    have hx' : b ≫ snd _ _ ≫ (const x : (Δ[0] : SSet.{u}) ⟶ Y) =
        fst K Δ[1] ≫ ι₁ ≫ (K ◁ stdSimplex.δ 0) ≫ σ := by
      rw [hσ₀]
      simp only [ι₁_snd_assoc, comp_const, const_comp, he₁]
    rw [hx']
    ext n z
    exact congrArg (σ.app n) (Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl))
  obtain ⟨l, hl, hlb⟩ := exists_commaLift G (const (X := (Δ[0] : SSet.{u})) x) b Q Q₀ Q₁
  have ext' : ∀ {W : SSet.{u}} (f g : W ⟶ comma G (const (X := (Δ[0] : SSet.{u})) x)),
      uncurry (f ≫ comma.toArrow _ _) = uncurry (g ≫ comma.toArrow _ _) →
      f ≫ comma.toProd _ _ = g ≫ comma.toProd _ _ → f = g :=
    fun f g h h' => pullback.hom_ext (uncurry_injective h) h'
  obtain ⟨m, hm, hmb⟩ := exists_commaLift G (const (X := (Δ[0] : SSet.{u})) x)
    (lift (const (coconeApex c)) (stdSimplex.isTerminalObj₀.from _))
    (fst (Δ[1] : SSet.{u}) Δ[0] ≫ e)
    (by
      rw [lift_fst_assoc, const_comp, he₀, lift_fst_assoc, const_comp])
    (by
      rw [lift_fst_assoc, const_comp, he₁, lift_snd_assoc, comp_const])
  suffices ∃ z : (coconeSpace p) _⦋0⦌, coconeCylinder z = l ∧
      coconeApex z = m.app _ (stdSimplex.obj₀Equiv.symm 0) from ⟨this.choose⟩
  have nat : ∀ (f : K ⟶ K ⊗ Δ[1]),
      uncurry ((f ≫ l) ≫ comma.toArrow G (const (X := (Δ[0] : SSet.{u})) x)) = Δ[1] ◁ f ≫ Q :=
    fun f => (congrArg uncurry (Category.assoc _ _ _)).trans
      ((uncurry_natural_left _ _).trans (congrArg (Δ[1] ◁ f ≫ ·) hl))
  refine exists_coconeCylinder_eq l _ (ext' _ _ ((nat _).trans ?_) ?_)
    (ext' _ _ ((nat _).trans ?_) ?_)
  · have h₁ : Δ[1] ◁ (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ Q =
        lift (snd Δ[1] K) (fst Δ[1] K) ≫ (K ◁ stdSimplex.δ 1) ≫ σ := by
      ext n z
      refine congrArg (σ.app n) (Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_))
      change (if stdSimplex.asOrderHom z.1 i = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) =
        (1 : Fin 3).succAbove (stdSimplex.asOrderHom z.1 i)
      generalize stdSimplex.asOrderHom z.1 i = t
      fin_cases t <;> rfl
    rw [h₁, hσ₁]
    ext n z
    rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hlb).trans
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [b, ι₀_coconeCylinder])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  · have hm' : uncurry ((const (m.app _ (stdSimplex.obj₀Equiv.symm 0)) : K ⟶ _) ≫
        comma.toArrow G (const (X := (Δ[0] : SSet.{u})) x)) = fst Δ[1] K ≫ e := by
      rw [show (const (m.app _ (stdSimplex.obj₀Equiv.symm 0)) : K ⟶ _) =
        const (stdSimplex.obj₀Equiv.symm 0) ≫ m from (const_comp _ _).symm]
      exact (congrArg uncurry (Category.assoc _ _ _)).trans
        ((uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) hm).trans (whiskerLeft_fst_assoc _ _ _)))
    have h₁ : Δ[1] ◁ (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ Q =
        lift (snd Δ[1] K) (fst Δ[1] K) ≫ (K ◁ stdSimplex.δ 0) ≫ σ := by
      ext n z
      refine congrArg (σ.app n) (Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_))
      change (if stdSimplex.asOrderHom z.1 i = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) =
        (0 : Fin 3).succAbove (stdSimplex.asOrderHom z.1 i)
      generalize stdSimplex.asOrderHom z.1 i = t
      fin_cases t <;> rfl
    rw [hm', h₁, hσ₀, lift_snd_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hlb).trans ?_)
    have hm' : (const (m.app _ (stdSimplex.obj₀Equiv.symm 0)) : K ⟶ _) =
        const (stdSimplex.obj₀Equiv.symm 0) ≫ m := (const_comp _ _).symm
    rw [hm', Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hmb).symm
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [b, ι₁_coconeCylinder])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

end SSet
