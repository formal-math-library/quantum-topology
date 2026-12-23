import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Families of cones and of diagrams over a base

For an inner fibration over a quasicategory the diagrams over the base form a quasicategory, and
taking the diagram of a cone is an inner fibration (Lurie, *Higher topos theory*,
Proposition 2.1.2.1).

## Main results

* `InfinityCat.quasicategory_relativeDiagrams`, `InfinityCat.innerFibration_toDiagrams`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {L X S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]

/-- The diagrams over the simplices of a quasicategory form a quasicategory. -/
theorem quasicategory_relativeDiagrams [SSet.Quasicategory S] :
    SSet.Quasicategory (relativeDiagrams p L) where
  hornFilling' n i σ h0 hn := by
    obtain ⟨v, hv⟩ := Quasicategory.hornFilling h0 hn (relativeDiagrams.base σ)
    let Λ : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
    let T : (L ⊗ Δ[n + 2] : SSet.{u}).Subcomplex := (⊥ : L.Subcomplex).unionProd Λ
    let ε : (T : SSet.{u}) ⟶ L ⊗ (Λ : SSet.{u}) :=
      lift (T.ι ≫ fst _ _) (Subcomplex.lift (T.ι ≫ snd _ _) (by
        rintro d _ ⟨b, rfl⟩
        exact ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2).elim id fun h => h.elim))
    have := innerAnodyneExtensions_unionProd_ι (⊥ : L.Subcomplex) Λ
      (fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions h0 hn)) _ (mem_innerFibrations p)
    have sq : CommSq (ε ≫ relativeDiagrams.diagram σ) T.ι p (snd _ _ ≫ v) := ⟨by
      rw [Category.assoc, relativeDiagrams.diagram_comp, hv]
      ext d b
      rfl⟩
    obtain ⟨d, hd, hdb⟩ := relativeDiagrams.exists_hom (p := p) sq.lift v sq.fac_right
    refine ⟨d, relativeDiagrams.hom_ext ?_ ?_⟩
    · rw [relativeDiagrams.diagram_natural, hd]
      ext m ⟨l, y⟩
      exact (congrArg (fun φ : (T : SSet.{u}) ⟶ X => φ.app m
        ⟨(l, y.1), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2)⟩) sq.fac_left).symm
    · exact hv.trans ((congrArg (Λ.ι ≫ ·) hdb.symm).trans (Category.assoc _ _ _).symm)

/-- Taking the diagram of a cone over the base is an inner fibration. -/
theorem innerFibration_toDiagrams : InnerFibration (relativeCones.toDiagrams p L) := by
  rw [innerFibration_iff]
  rintro A B j @⟨n, i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  let Λ : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
  let v : Δ[n + 2] ⟶ S := relativeDiagrams.base τ
  have hσv : relativeCones.apex σ ≫ p = Λ.ι ≫ v := by
    rw [← relativeCones.base_comp_toDiagrams, sq.w]
    exact Category.assoc _ _ _
  have := mem_innerFibrations p _
    (horn_ι_mem_innerHornInclusions h0 hn)
  have sqe : CommSq (relativeCones.apex σ) Λ.ι p v := ⟨hσv⟩
  let T : (L ⊗ Δ[n + 2] : SSet.{u}).Subcomplex := (⊥ : L.Subcomplex).unionProd Λ
  let ε : (T : SSet.{u}) ⟶ L ⊗ (Λ : SSet.{u}) :=
    lift (T.ι ≫ fst _ _) (Subcomplex.lift (T.ι ≫ snd _ _) (by
      rintro d _ ⟨b, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2).elim id fun h => h.elim))
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds T (ε ▷ Δ[1] ≫ relativeCones.cone σ)
    (relativeDiagrams.diagram τ) (snd _ _ ≫ sqe.lift)
    (by
      rw [ι₀_comp_assoc, ← relativeCones.diagram_comp_toDiagrams, sq.w,
        relativeDiagrams.diagram_natural]
      ext d b
      rfl)
    (by
      rw [ι₁_comp_assoc, relativeCones.ι₁_cone]
      ext d b
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sqe.fac_left d) (ε.app d b).2).symm)
  let U : ((L ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have := innerAnodyneExtensions_unionProd_ι' T (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions_unionProd_ι ⊥ Λ
      (fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions h0 hn))) _ (mem_innerFibrations p)
  have hf : f ≫ p = U.ι ≫ fst _ _ ≫ snd L _ ≫ v := by
    ext d ⟨⟨b, t⟩, hbt⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with h | h
    · obtain ⟨k, hk⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases k
      · exact (congrArg (p.app d) (hf₀ d ⟨(b, t), hbt⟩ hk)).trans
          (congrArg (fun φ : L ⊗ Δ[n + 2] ⟶ S => φ.app d b) (relativeDiagrams.diagram_comp τ))
      · exact (congrArg (p.app d) (hf₁ d ⟨(b, t), hbt⟩ hk)).trans
          (congrArg (fun φ : Δ[n + 2] ⟶ S => φ.app d b.2) sqe.fac_right)
    · refine (congrArg (p.app d) (hfG d ⟨(b, t), hbt⟩ h)).trans ?_
      exact (congrArg (fun φ : (L ⊗ (Λ : SSet.{u})) ⊗ Δ[1] ⟶ S =>
          φ.app d ((ε.app d ⟨b, h⟩), t)) (relativeCones.cone_comp σ)).trans
        (congrArg (fun φ : (Λ : SSet.{u}) ⟶ S => φ.app d (ε.app d ⟨b, h⟩).2) hσv)
  have sqF : CommSq f U.ι p (fst _ _ ≫ snd L _ ≫ v) := ⟨hf⟩
  have hval : ∀ d (y : (U : SSet.{u}).obj d), sqF.lift.app d y.1 = f.app d y := fun d y =>
    congrArg (fun φ => φ.app d y) sqF.fac_left
  have hend : ∀ (k : Fin 2) d (b : (L ⊗ Δ[n + 2] : SSet.{u}).obj d),
      ((b, endSimplex d k) : ((L ⊗ Δ[n + 2]) ⊗ Δ[1] : SSet.{u}).obj d) ∈ U.obj d := fun k d b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨c, hc, hce⟩ := relativeCones.exists_hom (p := p) sqF.lift sqe.lift
    (by
      ext d b
      exact (hval d ⟨_, hend 1 d b⟩).trans (hf₁ d _ rfl))
    (by rw [sqF.fac_right, sqe.fac_right])
  refine ⟨⟨⟨c, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ ?_⟩⟩⟩
  · rw [relativeCones.cone_natural, hc]
    ext d ⟨⟨l, y⟩, t⟩
    have hm : ((l, y.1) : (L ⊗ Δ[n + 2] : SSet.{u}).obj d) ∈ T.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2)
    exact (hval d ⟨((l, y.1), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm)⟩).trans
      (hfG d _ hm)
  · rw [relativeCones.apex, Category.assoc]
    exact (congrArg (Λ.ι ≫ ·) hce).trans sqe.fac_left
  · rw [relativeCones.diagram_comp_toDiagrams, hc]
    ext d b
    exact (hval d ⟨_, hend 0 d b⟩).trans (hf₀ d _ rfl)
  · rw [relativeCones.base_comp_toDiagrams, hce, sqe.fac_right]

end InfinityCat
