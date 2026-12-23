import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Fibrewise initial arrows into values of a map are initial over their sources

For a map `G : X ⟶ S` into a quasicategory consider the arrows of `S` into values of `G`, over
`S` by their sources.  A strongly initial object of `a / G` is initial over the source among all
of these arrows (the dual of `InfinityCat.arrowsFrom.isFinalOver_π`).

A boundary of arrows over a simplex of `S` that starts at `a` is composed with the arrows from `a`
to the vertices of the simplex, filled in `a / G`, and factored again through these arrows, which
is possible as the identity is initial under `a`.

## Main results

* `InfinityCat.isInitialOver_source_of_isStronglyInitial`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {S X : SSet.{u}}

/-- The arrows into values of `G` out of `a`, among all arrows into values of `G`. -/
noncomputable abbrev underToArrowsInto (G : X ⟶ S) (a : S _⦋0⦌) :
    underObjects G a ⟶ pullback G (arrowTarget S) :=
  pullback.lift (underObjects.base G a) (pullback.fst _ _) (by
    have h := (pullback.condition (f := lift (arrowEnd S 0) (arrowEnd S 1))
      (g := lift (SSet.const a) G)) =≫ snd S S
    simp only [Category.assoc, lift_snd] at h
    exact h.symm)

/-- The minimum of the two coordinates of a square. -/
private def minPair : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩

/-- **Fibrewise initial arrows are initial over their sources.** -/
theorem isInitialOver_source_of_isStronglyInitial [Quasicategory S] (G : X ⟶ S) {a : S _⦋0⦌}
    {u : (underObjects G a) _⦋0⦌} (hu : IsStronglyInitial u) :
    IsInitialOver (pullback.snd G (arrowTarget S) ≫ arrowSource S)
      ((underToArrowsInto G a).app _ u) := by
  intro n σ τ hστ h0
  let swap : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (snd _ _) (fst _ _)
  let x : (∂Δ[n + 1] : SSet.{u}) ⟶ X := σ ≫ pullback.fst _ _
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ S := swap ≫ uncurry (σ ≫ pullback.snd _ _)
  have hcurry : curry (lift (snd _ _) (fst _ _) ≫ H) = σ ≫ pullback.snd _ _ := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
      curry_uncurry]
  have hH₀ : ι₀ ≫ H = ∂Δ[n + 1].ι ≫ τ := by
    refine (arrowsFrom.comp_arrowEnd H 0).symm.trans ?_
    rw [hcurry, Category.assoc]
    exact hστ
  have hH₁ : ι₁ ≫ H = x ≫ G := by
    refine (arrowsFrom.comp_arrowEnd H 1).symm.trans ?_
    rw [hcurry, Category.assoc]
    exact (congrArg (σ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm
  -- the boundary vertex `0`
  let c0 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.const (boundaryVertex n 0)
  have : Mono c0 := stdSimplex.isTerminalObj₀.mono_from c0
  let û : (Δ[0] : SSet.{u}) ⟶ underObjects G a := SSet.const u
  have hc0σ : c0 ≫ σ = û ≫ underToArrowsInto G a := by rw [const_comp, h0, const_comp]
  have hc0H : (c0 ▷ Δ[1]) ≫ H = underObjects.homotopy û := by
    have e : c0 ≫ σ ≫ pullback.snd _ _ =
        û ≫ pullback.fst (lift (arrowEnd S 0) (arrowEnd S 1)) (lift (SSet.const a) G) := by
      rw [← Category.assoc, hc0σ, Category.assoc]
      exact congrArg (û ≫ ·) (pullback.lift_snd _ _ _)
    rw [underObjects.homotopy, ← e, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    rfl
  have hc0x : c0 ≫ x = û ≫ underObjects.base G a := by
    rw [← Category.assoc, hc0σ, Category.assoc]
    exact congrArg (û ≫ ·) (pullback.lift_fst _ _ _)
  have hτ0 : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
    have h := congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (((ι₀_comp_assoc c0 H).symm.trans (congrArg (ι₀ ≫ ·) hc0H)).trans
        (underObjects.homotopy_ends û).1)
    refine Eq.trans ?_ (h.trans (const_app_vertex _ _))
    exact (congrArg (fun f => f.app (op ⦋0⦌) (boundaryVertex n 0)) hH₀).symm
  -- the arrows out of `a` to the vertices of `τ`
  let col : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    mapOfPair ⟨fun p => if p.2 = 0 then 0 else p.1, fun p q h => by
      dsimp only
      split_ifs with hp hq hq
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.2.trans hq.le) (Fin.zero_le _)) hp
      · exact h.1⟩
  let τU : Δ[n + 1] ⟶ underObjects (𝟙 S) a := underObjects.mk τ (col ≫ τ)
    (by
      rw [← Category.assoc, show ι₀ ≫ col = SSet.const (stdSimplex.obj₀Equiv.symm 0) from by
        ext ⟨⟨q⟩⟩ y i
        rfl, const_comp, hτ0])
    (by
      rw [← Category.assoc, show ι₁ ≫ col = 𝟙 _ from by
        ext ⟨⟨q⟩⟩ y i
        rfl, Category.id_comp, Category.comp_id])
  let idU : (Δ[0] : SSet.{u}) ⟶ underObjects (𝟙 S) a :=
    underObjects.mk (SSet.const a) (SSet.const a) (comp_const _ _)
      ((comp_const _ _).trans (Category.comp_id _).symm)
  have hc0τU : c0 ≫ ∂Δ[n + 1].ι ≫ τU = idU := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, underObjects.mk_base, underObjects.mk_base,
        ← Category.assoc, const_comp, const_comp]
      exact congrArg SSet.const hτ0
    · rw [← Category.assoc, underObjects.homotopy_comp, underObjects.homotopy_mk,
        underObjects.homotopy_mk, ← Category.assoc, show
          ((c0 ≫ ∂Δ[n + 1].ι) ▷ Δ[1]) ≫ col = SSet.const (stdSimplex.obj₀Equiv.symm 0) from by
        ext ⟨⟨q⟩⟩ y i
        change ((if y.2 i = 0 then (0 : Fin (n + 2)) else 0 : Fin (n + 2)) : ℕ) = 0
        split_ifs <;> rfl, const_comp, hτ0]
  -- the boundary composed with these arrows
  let g₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S := underObjects.homotopy û
  let sq : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[0] ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minPair)
  let k : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ underObjects (𝟙 S) a :=
    underObjects.mk g₀ (sq ≫ g₀)
      (by
        rw [← Category.assoc, show ι₀ ≫ sq = fst _ _ ≫ ι₀ from by
          ext ⟨⟨q⟩⟩ y i
          exact congrArg Fin.val (min_eq_right (Fin.zero_le _)),
          Category.assoc, (underObjects.homotopy_ends û).1, comp_const])
      (by
        rw [← Category.assoc, show ι₁ ≫ sq = 𝟙 _ from by
          ext ⟨⟨q⟩⟩ y i
          exact congrArg Fin.val (min_eq_left (Fin.le_last _)),
          Category.id_comp, Category.comp_id])
  have hk₀ : ι₀ ≫ k = idU := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base,
        (underObjects.homotopy_ends û).1]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk,
        ← Category.assoc, show (ι₀ ▷ Δ[1]) ≫ sq = fst _ _ ≫ ι₀ from by
          ext ⟨⟨q⟩⟩ y i
          exact congrArg Fin.val (min_eq_left (Fin.zero_le _)),
        Category.assoc, (underObjects.homotopy_ends û).1, comp_const]
  obtain ⟨L, hLb, hLk, hL₀⟩ := (underObjects.leftFibrations_base (𝟙 S) a).exists_homotopy_lift c0
    H k (∂Δ[n + 1].ι ≫ τU) (by rw [underObjects.mk_base, hc0H])
    (by rw [Category.assoc, underObjects.mk_base, hH₀]) (hc0τU.trans hk₀.symm)
  have hL₁b : (ι₁ ≫ L) ≫ underObjects.base (𝟙 S) a = x ≫ G := by rw [Category.assoc, hLb, hH₁]
  let σ₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ underObjects G a :=
    underObjects.mk x (underObjects.homotopy (ι₁ ≫ L)) (underObjects.homotopy_ends _).1
      (by rw [(underObjects.homotopy_ends _).2, Category.comp_id, hL₁b])
  have hσ₀ : c0 ≫ σ₀ = û := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hc0x]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
        ← ι₁_comp_assoc, hLk, underObjects.homotopy_comp, underObjects.homotopy_mk,
        ← Category.assoc, show (ι₁ ▷ Δ[1]) ≫ sq = 𝟙 _ from by
          ext ⟨⟨q⟩⟩ y i
          exact congrArg Fin.val (min_eq_right (Fin.le_last _)),
        Category.id_comp]
  -- fill under `a` and factor through the arrows to the vertices
  obtain ⟨l₀, hl₀⟩ := hu n σ₀ (by
    have h := congrArg (fun f => f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hσ₀
    simpa [c0, û] using h)
  let y : Δ[n + 1] ⟶ X := l₀ ≫ underObjects.base G a
  let lU : Δ[n + 1] ⟶ underObjects (𝟙 S) a :=
    underObjects.mk (y ≫ G) (underObjects.homotopy l₀) (underObjects.homotopy_ends _).1
      (by rw [(underObjects.homotopy_ends _).2, Category.comp_id])
  have hlU : ∂Δ[n + 1].ι ≫ lU = ι₁ ≫ L := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hL₁b, ← Category.assoc, ← Category.assoc, hl₀,
        underObjects.mk_base]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
        hl₀, underObjects.homotopy_mk]
  have hid : IsInitialOver (stdSimplex.isTerminalObj₀.from (underObjects (𝟙 S) a))
      (SSet.yonedaEquiv idU) := fun m b _ _ hb => by
    obtain ⟨t, ht⟩ := underObjects.isStronglyInitial_mk_const a m b hb
    exact ⟨t, ht, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨M, hM, hM₀, hM₁, -⟩ := IsInitialOver.exists_cylinder_lift ∂Δ[n + 1] L hL₀ hlU.symm
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b hb => by
      have hb0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op b =
          (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨i, hi⟩ := hs 0
        exact asOrderHom_injective fun _ => le_antisymm
          (((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
      refine (congrArg (IsInitialOver _) ?_).mpr hid
      rw [hb0, ← hc0τU, SSet.yonedaEquiv_comp]
      exact congrArg (fun z => τU.app (op ⦋0⦌) ((∂Δ[n + 1] : Subcomplex.{u} _).ι.app _ z))
        (yonedaEquiv_const (boundaryVertex.{u} n 0)).symm
  let Hb : Δ[n + 1] ⊗ Δ[1] ⟶ S := M ≫ underObjects.base (𝟙 S) a
  have hHb : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ Hb = H := by rw [← Category.assoc, hM, hLb]
  have hHb₀ : ι₀ ≫ Hb = τ := by rw [← Category.assoc, hM₀, underObjects.mk_base]
  have hHb₁ : ι₁ ≫ Hb = y ≫ G := by rw [← Category.assoc, hM₁, underObjects.mk_base]
  refine ⟨pullback.lift y (curry (lift (snd _ _) (fst _ _) ≫ Hb))
    (hHb₁.symm.trans (arrowsFrom.comp_arrowEnd Hb 1).symm), pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hl₀, underObjects.mk_base]
  · rw [Category.assoc, pullback.lift_snd, ← hcurry, ← hHb, ← curry_natural_left]
    congr 1
  · rw [pullback.lift_snd_assoc]
    exact (arrowsFrom.comp_arrowEnd Hb 0).trans hHb₀

end InfinityCat
