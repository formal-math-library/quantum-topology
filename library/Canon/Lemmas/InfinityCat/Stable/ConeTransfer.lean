import Canon.Lemmas.InfinityCat.ColimitFamily
import Canon.Lemmas.InfinityCat.Stable.InitialTransfer

/-!
# Colimit cocones are stable under equivalence of cones

Over a quasicategory a cone is a colimit cocone exactly when it is initial over the diagrams.
Taking the diagram of a cone is an inner fibration of quasicategories, so colimit cocones are
stable under invertible edges of cones, the diagram moving along.

## Main results

* `InfinityCat.relativeCones.isColimitCocone_of_isInitialOver`: the converse comparison.
* `InfinityCat.relativeCones.isColimitCocone_of_invertible`: the transfer.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {L C : SSet.{u}} [SSet.Quasicategory C]

/-- The diagrams over the point form a quasicategory. -/
theorem quasicategory_relativeDiagrams_terminalFrom :
    SSet.Quasicategory (relativeDiagrams (terminal.from C) L) where
  hornFilling' n i σ h0 hn := by
    obtain ⟨a, ha⟩ := Quasicategory.hornFilling h0 hn (σ ≫ pullback.fst _ _)
    obtain ⟨d, hd, -⟩ := relativeDiagrams.exists_hom (p := terminal.from C)
      (MonoidalClosed.uncurry a) (terminal.from _) (terminal.hom_ext _ _)
    refine ⟨d, relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)⟩
    rw [relativeDiagrams.diagram_natural, hd, ← MonoidalClosed.uncurry_natural_left, ← ha]

/-- Taking the diagram of a cone over the point is an inner fibration. -/
theorem innerFibration_toDiagrams_terminalFrom :
    InnerFibration (relativeCones.toDiagrams (terminal.from C) L) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨e, he⟩ := Quasicategory.hornFilling h0 hn (relativeCones.apex σ)
  let Λ : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
  let S : (L ⊗ Δ[n + 2] : SSet.{u}).Subcomplex := (⊥ : L.Subcomplex).unionProd Λ
  have hS : ∀ {d} (b : (S : SSet.{u}).obj d), b.1.2 ∈ Λ.obj d := fun b =>
    ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2).elim id fun h => h.elim
  let r : (S : SSet.{u}) ⟶ L ⊗ (Λ : SSet.{u}) :=
    lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨b, rfl⟩
      exact hS b))
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S (r ▷ Δ[1] ≫ relativeCones.cone σ)
    (relativeDiagrams.diagram τ) (snd _ _ ≫ e)
    (by
      rw [ι₀_comp_assoc, ← relativeCones.diagram_comp_toDiagrams, sq.w,
        relativeDiagrams.diagram_natural]
      ext d b
      rfl)
    (by
      rw [ι₁_comp_assoc, relativeCones.ι₁_cone, he]
      ext d b
      rfl)
  obtain ⟨F, hF⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S _
    (innerAnodyneExtensions_unionProd_ι ⊥ Λ
      (fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions h0 hn)))) f
  have hval : ∀ d (y : (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj d),
      F.app d y.1 = f.app d y := fun d y => congrArg (fun φ => φ.app d y) hF
  have hend : ∀ (k : Fin 2) d (b : (L ⊗ Δ[n + 2] : SSet.{u}).obj d),
      ((b, endSimplex d k) : ((L ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).obj d) ∈
        (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun k d b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨c, hc, hce⟩ := relativeCones.exists_hom (p := terminal.from C) F e
    (by
      ext d b
      exact (hval d ⟨_, hend 1 d b⟩).trans (hf₁ d _ rfl))
    (terminal.hom_ext _ _)
  refine ⟨⟨⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)⟩⟩⟩
  · rw [relativeCones.cone_natural, hc]
    ext d ⟨⟨l, y⟩, t⟩
    have hm : ((l, y.1) : (L ⊗ Δ[n + 2] : SSet.{u}).obj d) ∈ S.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2)
    exact (hval d ⟨((l, y.1), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm)⟩).trans
      (hfG d _ hm)
  · rw [he, ← hce]
    exact Category.assoc _ _ _
  · rw [relativeCones.diagram_comp_toDiagrams, hc]
    ext d b
    exact (hval d ⟨_, hend 0 d b⟩).trans (hf₀ d _ rfl)

omit [SSet.Quasicategory C] in
/-- A cone initial over its diagram, over the point, is a colimit cocone. -/
theorem relativeCones.isColimitCocone_of_isInitialOver
    {z : (relativeCones (terminal.from C) L) _⦋0⦌}
    (h : IsInitialOver (relativeCones.toDiagrams (terminal.from C) L) z) :
    IsColimitCocone (relativeCones.coneAt z) (relativeCones.apexAt z) := by
  have hx : ι₁ ≫ relativeCones.coneAt z = const (relativeCones.apexAt z) := by
    rw [relativeCones.coneAt, ι₁_comp_assoc, relativeCones.ι₁_cone, lift_snd_assoc, const_comp]
    rfl
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨c, hc, hcv⟩ := relativeCones.exists_hom (p := terminal.from C) G v h₁
    (terminal.hom_ext _ _)
  obtain ⟨τ, hτ, -⟩ := relativeDiagrams.exists_hom (p := terminal.from C)
    (fst L Δ[n + 1] ≫ ι₀ ≫ relativeCones.coneAt z) (terminal.from _) (terminal.hom_ext _ _)
  have hd : c ≫ relativeCones.toDiagrams (terminal.from C) L = ∂Δ[n + 1].ι ≫ τ := by
    refine relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)
    rw [relativeCones.diagram_comp_toDiagrams, hc, h₀, relativeDiagrams.diagram_natural, hτ,
      whiskerLeft_fst_assoc]
  have hv : c.app _ (boundaryVertex n 0) = z := by
    refine relativeCones.vertex_ext ?_ ?_
    · rw [relativeCones.coneAt_app, hc]
      have e := congrArg (fun s => lift (𝟙 L) (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0])
        ▷ Δ[1] ≫ s.1.1) hσ
      refine Eq.trans ?_ (e.trans ?_)
      · change _ = lift (𝟙 L) _ ▷ Δ[1] ≫ (L ◁ SSet.yonedaEquiv.symm _) ▷ Δ[1] ≫ G
        rw [← comp_whiskerRight_assoc, lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, comp_const]
      · change lift (𝟙 L) _ ▷ Δ[1] ≫ (fst L Δ[0] ▷ Δ[1]) ≫ _ = _
        rw [← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
    · have e := congrArg (fun s => s.1.2) hσ
      refine (congrArg (fun φ => φ.app _ (boundaryVertex n 0)) hcv).trans ?_
      have e' : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (boundaryVertex n 0) ≫ v) =
          SSet.yonedaEquiv (const (relativeCones.apexAt z) : (Δ[0] : SSet.{u}) ⟶ C) :=
        congrArg SSet.yonedaEquiv e
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at e'
  obtain ⟨l, hl, hlτ⟩ := h n c τ hd hv
  refine ⟨altSlice.lift (relativeCones.cone l) (relativeCones.apex l) ?_
    (relativeCones.ι₁_cone l), ?_⟩
  · rw [← relativeCones.diagram_comp_toDiagrams, hlτ, hτ]
  · rw [altSlice.comp_lift]
    have e₁ : (L ◁ ∂Δ[n + 1].ι) ▷ Δ[1] ≫ relativeCones.cone l = G := by
      rw [← relativeCones.cone_natural, hl, hc]
    have e₂ : ∂Δ[n + 1].ι ≫ relativeCones.apex l = v := by
      rw [← hcv, ← hl]
      exact (Category.assoc _ _ _).symm
    simp only [e₁, e₂]

/-- A cone with an invertible edge to a colimit cone is a colimit cone. -/
theorem relativeCones.isColimitCocone_of_invertible
    (e : (relativeCones (terminal.from C) L) _⦋1⦌)
    (he : (relativeCones (terminal.from C) L).IsInvertibleEdge e)
    (h : IsColimitCocone
      (relativeCones.coneAt ((relativeCones (terminal.from C) L).δ 0 e))
      (relativeCones.apexAt ((relativeCones (terminal.from C) L).δ 0 e))) :
    IsColimitCocone (relativeCones.coneAt ((relativeCones (terminal.from C) L).δ 1 e))
      (relativeCones.apexAt ((relativeCones (terminal.from C) L).δ 1 e)) := by
  have := quasicategory_relativeDiagrams_terminalFrom (L := L) (C := C)
  have := innerFibration_toDiagrams_terminalFrom (L := L) (C := C)
  have : SSet.Quasicategory (relativeCones (terminal.from C) L) :=
    quasicategory_of_innerFibration (relativeCones.toDiagrams (terminal.from C) L)
  exact isColimitCocone_of_isInitialOver
    ((isInitialOver_toDiagrams_terminalFrom h).of_invertible e he)

end InfinityCat
