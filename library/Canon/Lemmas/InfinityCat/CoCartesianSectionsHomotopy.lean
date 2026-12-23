import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# CoCartesian sections do not change along homotopy equivalences over the base

Let `q : X ⟶ B` be an inner fibration and `g : K ⊗ T ⟶ B`.  A homotopy `Φ` of maps `K ⟶ K`
along which `g` is constant acts on the coCartesian sections over `g`: the component at a section
is its composite with `Φ`, whose values are coCartesian edges over degenerate edges, hence
invertible.  So restriction along a map with an inverse up to such homotopies is an equivalence,
also over `T`.

## Main results

* `InfinityCat.exists_transformation_of_homotopy`: the transformation.
* `InfinityCat.isEquivalence_of_homotopyEquivalence_over`: restriction is an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite MorphismProperty
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

variable {X B T K K' : SSet.{u}}

/-- The action of a homotopy of maps `K ⟶ K` on the maps out of `K`. -/
noncomputable def homotopyPrecomp (Φ : K ⊗ Δ[1] ⟶ K) (X : SSet.{u}) :
    (ihom K).obj X ⊗ Δ[1] ⟶ (ihom K).obj X :=
  curry (lift (K ◁ snd _ _ ≫ Φ) (snd _ _ ≫ fst _ _) ≫ (ihom.ev K).app X)

/-- The two ends of the action of a homotopy are restrictions along its ends. -/
theorem ι_homotopyPrecomp (Φ : K ⊗ Δ[1] ⟶ K) {c : K ⟶ K} {v : (Δ[1] : SSet.{u}) _⦋0⦌}
    (hc : lift (𝟙 K) (SSet.const v) ≫ Φ = c) (X : SSet.{u}) :
    lift (𝟙 _) (SSet.const v) ≫ homotopyPrecomp Φ X = (pre c).app X := by
  rw [homotopyPrecomp, ← curry_natural_left]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pre, ← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd,
      whiskerRight_fst, ← hc, ← Category.assoc (fst K _)]
    congr 1
  · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst, Category.comp_id,
      whiskerRight_snd]

/-- The action of a homotopy commutes with composition. -/
theorem homotopyPrecomp_natural (Φ : K ⊗ Δ[1] ⟶ K) (q : X ⟶ B) :
    homotopyPrecomp Φ X ≫ (ihom K).map q = (ihom K).map q ▷ Δ[1] ≫ homotopyPrecomp Φ B := by
  rw [homotopyPrecomp, homotopyPrecomp, ← curry_natural_right, ← curry_natural_left]
  congr 1

/-- A homotopy along which a family is constant fixes the family. -/
theorem curry_homotopyPrecomp (Φ : K ⊗ Δ[1] ⟶ K) {g : K ⊗ T ⟶ B}
    (hΦ : Φ ▷ T ≫ g = fst K Δ[1] ▷ T ≫ g) :
    curry g ▷ Δ[1] ≫ homotopyPrecomp Φ B = fst T Δ[1] ≫ curry g := by
  rw [homotopyPrecomp, ← curry_natural_left, ← curry_natural_left]
  congr 1
  let w : K ⊗ T ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ T := lift (K ◁ snd _ _) (snd _ _ ≫ fst _ _)
  have h₁ : K ◁ curry g ▷ Δ[1] ≫ lift (K ◁ snd _ _ ≫ Φ) (snd _ _ ≫ fst _ _) =
      w ≫ Φ ▷ T ≫ K ◁ curry g :=
    CartesianMonoidalCategory.hom_ext _ _
      (by simp [w, ← MonoidalCategory.whiskerLeft_comp_assoc]) (by simp [w])
  have h₂ : w ≫ fst K Δ[1] ▷ T = K ◁ fst T Δ[1] :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [w]) (by simp [w])
  rw [reassoc_of% h₁]
  change w ≫ Φ ▷ T ≫ (K ◁ curry g ≫ (ihom.ev K).app B) = _
  rw [← uncurry_eq, uncurry_curry, hΦ, reassoc_of% h₂]

/-- At a vertex of the maps out of `K` the action of a homotopy is composition with it. -/
theorem component_homotopyPrecomp (Φ : K ⊗ Δ[1] ⟶ K) (w : ((ihom K).obj X) _⦋0⦌) :
    lift (SSet.const w) (𝟙 Δ[1]) ≫ homotopyPrecomp Φ X =
      curry (Φ ≫ (homVertexEquiv K X).symm w) := by
  rw [homotopyPrecomp, ← curry_natural_left, homVertexEquiv_symm_eq_lift_ev]
  congr 1

/-- The product with a simplicial set preserves inner fibrations. -/
theorem innerFibration_whiskerRight {E F : SSet.{u}} (p : E ⟶ F) [InnerFibration p]
    (T : SSet.{u}) : InnerFibration (p ▷ T) := by
  refine ⟨fun {A A'} j hj => ⟨fun {top bot} sq => ?_⟩⟩
  have := mem_innerFibrations p j hj
  have sq' : CommSq (top ≫ fst E T) j p (bot ≫ fst F T) := ⟨by
    rw [Category.assoc, ← whiskerRight_fst, sq.w_assoc]⟩
  refine ⟨⟨⟨lift sq'.lift (bot ≫ snd F T), ?_, ?_⟩⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, ← sq.w_assoc, whiskerRight_snd]
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- A homotopy of maps `K ⟶ K` along which `g` is constant gives an invertible transformation
over the parameters between the restrictions along its ends. -/
theorem exists_transformation_of_homotopy (q : X ⟶ B) [InnerFibration q] [SSet.Quasicategory X]
    (g : K ⊗ T ⟶ B) (Φ : K ⊗ Δ[1] ⟶ K) (hΦ : Φ ▷ T ≫ g = fst K Δ[1] ▷ T ≫ g)
    (r₀ r₁ : (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q g)
    (h₀ : r₀ ≫ (coCartesianSections q g).ι =
      (coCartesianSections q g).ι ≫ (pre (ι₀ ≫ Φ)).app X ▷ T)
    (h₁ : r₁ ≫ (coCartesianSections q g).ι =
      (coCartesianSections q g).ι ≫ (pre (ι₁ ≫ Φ)).app X ▷ T) :
    ∃ h : (coCartesianSections q g : SSet.{u}) ⊗ Δ[1] ⟶ coCartesianSections q g,
      ι₀ ≫ h = r₀ ∧ ι₁ ≫ h = r₁ ∧
        h ≫ coCartesianSectionsProj q g = fst _ _ ≫ coCartesianSectionsProj q g ∧
        IsInvertibleTransformation h := by
  let S := coCartesianSections q g
  let Ω : (S : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj X ⊗ T :=
    lift ((S.ι ≫ fst _ _) ▷ Δ[1] ≫ homotopyPrecomp Φ X) (fst _ _ ≫ coCartesianSectionsProj q g)
  have hend : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, lift (𝟙 (S : SSet.{u})) (SSet.const v) ≫ Ω =
      S.ι ≫ (pre (lift (𝟙 K) (SSet.const v) ≫ Φ)).app X ▷ T := fun v => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, whiskerRight_fst,
        ← ι_homotopyPrecomp Φ (v := v) rfl X, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    · rw [Category.assoc, Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp,
        whiskerRight_snd]
  have hΩq : Ω ≫ fst _ _ ≫ (ihom K).map q = Ω ≫ snd _ _ ≫ curry g := by
    rw [lift_fst_assoc, lift_snd_assoc, Category.assoc, homotopyPrecomp_natural,
      ← comp_whiskerRight_assoc, Category.assoc, coCartesianSectionsFamily_comp,
      comp_whiskerRight_assoc, curry_homotopyPrecomp Φ hΦ, whiskerRight_fst_assoc]
    simp [S]
  have hΩv : ∀ z : ((S : SSet.{u}) ⊗ Δ[1]) _⦋0⦌, (Ω ≫ fst _ T).app _ z ∈
      {w : ((ihom K).obj X) _⦋0⦌ |
        ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm w).app _ e)} := fun z e => by
    obtain ⟨s, ε⟩ := z
    have h := congrArg (fun φ : (S : SSet.{u}) ⟶ (ihom K).obj X ⊗ T =>
      (φ ≫ fst _ T).app _ s) (hend ε)
    simp only [Category.assoc, whiskerRight_fst] at h
    have hε : (lift (𝟙 (S : SSet.{u})) (SSet.const ε)).app (op ⦋0⦌) s =
        ((s, ε) : ((S : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) := by
      refine Prod.ext rfl ?_
      change (Δ[1] : SSet.{u}).map _ ε = ε
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [NatTrans.comp_app_apply, hε] at h
    rw [h]
    exact (vertex_mem_fullSubcomplex_iff _).1 s.2.2 _
  have hr : Subcomplex.range Ω ≤ S := by
    intro Δ z hz
    obtain ⟨x, rfl⟩ := hz
    refine ⟨?_, ?_⟩
    · have hq' := ConcreteCategory.congr_hom (NatTrans.congr_app hΩq Δ) x
      rw [NatTrans.comp_app_apply Ω, NatTrans.comp_app_apply Ω] at hq'
      exact hq'
    · rw [← NatTrans.comp_app_apply Ω (fst _ T)]
      exact range_le_fullSubcomplex (Ω ≫ fst _ T) hΩv Δ
        (Set.mem_range_self (f := fun y => (Ω ≫ fst _ T).app Δ y) x)
  let h : (S : SSet.{u}) ⊗ Δ[1] ⟶ S := Subcomplex.lift Ω hr
  have hΩ : h ≫ coCartesianSectionsProj q g = fst _ _ ≫ coCartesianSectionsProj q g := by
    rw [Subcomplex.lift_ι_assoc, lift_snd]
  refine ⟨h, ?_, ?_, hΩ, fun s => ?_⟩
  · rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, h₀]
    exact hend _
  · rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, h₁]
    exact hend _
  · let e := Edge.mk' (yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h))
    let t : T _⦋0⦌ := (coCartesianSectionsProj q g).app _ s
    let σ : K ⟶ X := (homVertexEquiv K X).symm ((S.ι ≫ fst _ T).app _ s)
    have hσ : σ ≫ q = lift (𝟙 K) (SSet.const t) ≫ g := by
      rw [← homVertexEquiv_symm_map_app, ← NatTrans.comp_app_apply, Category.assoc,
        coCartesianSectionsFamily_comp, NatTrans.comp_app_apply, homVertexEquiv_symm_eq_lift_ev]
      conv_rhs => rw [← uncurry_curry g, uncurry_eq, lift_whiskerLeft_assoc, const_comp]
    have hcomp : lift (SSet.const s) (𝟙 Δ[1]) ≫ Ω = lift (curry (Φ ≫ σ)) (SSet.const t) := by
      rw [comp_lift]
      congr 1
    have he₂ : e.edge.1 = (yonedaEquiv (curry (Φ ≫ σ)), T.σ 0 t) := by
      change S.ι.app _ (yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι, hcomp]
      exact Prod.ext rfl (const_app_one (A := Δ[1]) t _)
    have hinv : ((ihom K).obj X).IsInvertibleEdge (yonedaEquiv (curry (Φ ≫ σ))) := by
      refine isInvertibleEdge_curry_of_components _ fun k => ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hk : (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ) ≫ σ ≫ q =
          SSet.const (g.app _ ((k, t) : (K ⊗ T : SSet.{u}) _⦋0⦌)) := by
        rw [hσ, comp_lift_assoc, Category.comp_id, comp_const]
        have : lift (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ) (SSet.const t) =
            lift (lift (SSet.const k) (𝟙 Δ[1])) (SSet.const t) ≫ Φ ▷ T := by
          rw [lift_whiskerRight]
        rw [this, Category.assoc, hΦ, lift_whiskerRight_assoc, lift_fst]
        ext n x
        exact NatTrans.naturality_apply g _ ((k, t) : (K ⊗ T : SSet.{u}) _⦋0⦌)
      have hcc : IsCoCartesianEdge q (σ.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ))) :=
        (vertex_mem_fullSubcomplex_iff _).1 s.2.2 _
      obtain ⟨I⟩ := hcc.invStruct_of_degenerate (s := g.app _ ((k, t) : (K ⊗ T : SSet.{u}) _⦋0⦌))
        (by
          rw [← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp, hk]
          exact const_app_one (A := Δ[1]) _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      exact ⟨I.ofEq rfl⟩
    have he : IsInvertibleEdge (e.map S.ι) := by
      refine isInvertibleEdge_of_edge_eq (f := pairEdge
        (Edge.mk' (yonedaEquiv (curry (Φ ≫ σ)))) (Edge.id t)) he₂.symm ?_
      exact isInvertibleEdge_tensor ((isInvertibleEdge_iff_edge _).2 hinv) (isInvertibleEdge_id t)
    have := innerFibration_whiskerRight ((ihom K).map q) T
    refine isInvertibleEdge_subcomplex ((ihom K).map q ▷ T) S e
      (s := ((curry g).app _ t, t)) ?_ (fun {n} a ha hv => ?_) he
    · have h' := e.edge.2.1
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
      refine Prod.ext (h'.trans ?_) ((congrArg (fun z : ((ihom K).obj X ⊗ T) _⦋1⦌ => z.2) he₂ :))
      change (curry g).app _ e.edge.1.2 = _
      rw [he₂]
      exact σ_naturality_apply (curry g) 0 t
    · have h₁ : ((ihom K).map q).app _ a.1 = _ :=
        congrArg (fun z : ((ihom K).obj B ⊗ T) _⦋n⦌ => z.1) ha
      have h₂ : a.2 = _ := congrArg (fun z : ((ihom K).obj B ⊗ T) _⦋n⦌ => z.2) ha
      refine ⟨?_, fun v => ?_⟩
      · change ((ihom K).map q).app _ a.1 = (curry g).app _ a.2
        rw [h₁, h₂]
        exact (NatTrans.naturality_apply (curry g) _ t).symm
      · change ((ihom K).obj X).map v.op a.1 ∈ _
        have hS : ∀ z : (S : SSet.{u}) _⦋0⦌,
            z.1.1 ∈ {w : ((ihom K).obj X) _⦋0⦌ | ∀ e : K _⦋1⦌,
              IsCoCartesianEdge q (((homVertexEquiv K X).symm w).app _ e)} := fun z =>
          (vertex_mem_fullSubcomplex_iff _).1 z.2.2
        rcases hv v with hv | hv
        all_goals
          rw [show ((ihom K).obj X).map v.op a.1 = _ from
            congrArg (fun z : ((ihom K).obj X ⊗ T) _⦋0⦌ => z.1) hv]
          exact hS _

/-- Restriction of coCartesian sections along a map with an inverse up to homotopies along which
the family is constant is an equivalence, also over the parameters. -/
theorem isEquivalence_of_homotopyEquivalence_over (q : X ⟶ B) [InnerFibration q]
    [SSet.Quasicategory X] [SSet.Quasicategory T] {g : K ⊗ T ⟶ B} {g' : K' ⊗ T ⟶ B} {a : K' ⟶ K}
    {b : K ⟶ K'} (hb : b ▷ T ≫ g' = g)
    (Φ : K ⊗ Δ[1] ⟶ K) (hΦ₀ : ι₀ ≫ Φ = 𝟙 K) (hΦ₁ : ι₁ ≫ Φ = b ≫ a)
    (hΦ : Φ ▷ T ≫ g = fst K Δ[1] ▷ T ≫ g)
    (Ψ : K' ⊗ Δ[1] ⟶ K') (hΨ₀ : ι₀ ≫ Ψ = a ≫ b) (hΨ₁ : ι₁ ≫ Ψ = 𝟙 K')
    (hΨ : Ψ ▷ T ≫ g' = fst K' Δ[1] ▷ T ≫ g')
    (F : (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q g')
    (hF : F ≫ (coCartesianSections q g').ι =
      (coCartesianSections q g).ι ≫ (pre a).app X ▷ T) :
    IsEquivalence F ∧
      IsEquivalenceOver (coCartesianSectionsProj q g) (coCartesianSectionsProj q g') F := by
  let G : (coCartesianSections q g' : SSet.{u}) ⟶ coCartesianSections q g :=
    coCartesianSectionsRestrict q g' b ≫ Subcomplex.homOfLE (le_of_eq (by rw [hb]))
  have hG : G ≫ (coCartesianSections q g).ι =
      (coCartesianSections q g').ι ≫ (pre b).app X ▷ T := by
    simp [G, coCartesianSectionsRestrict]
  have hFp : F ≫ coCartesianSectionsProj q g' = coCartesianSectionsProj q g := by
    rw [reassoc_of% hF, whiskerRight_snd]
  have hGp : G ≫ coCartesianSectionsProj q g = coCartesianSectionsProj q g' := by
    rw [reassoc_of% hG, whiskerRight_snd]
  obtain ⟨h, h₀, h₁, hp, hh⟩ := exists_transformation_of_homotopy q g Φ hΦ (𝟙 _) (F ≫ G)
    (by rw [hΦ₀, pre_id, NatTrans.id_app, id_whiskerRight]; simp)
    (by rw [Category.assoc, hG, reassoc_of% hF, hΦ₁, pre_map, NatTrans.comp_app,
      comp_whiskerRight])
  obtain ⟨h', h'₀, h'₁, hp', hh'⟩ := exists_transformation_of_homotopy q g' Ψ hΨ (G ≫ F) (𝟙 _)
    (by rw [Category.assoc, hF, reassoc_of% hG, hΨ₀, pre_map, NatTrans.comp_app,
      comp_whiskerRight])
    (by rw [hΨ₁, pre_id, NatTrans.id_app, id_whiskerRight]; simp)
  have hI : InnerFibration (coCartesianSectionsProj q g) :=
    innerFibration_familiesProj inferInstance
  have hI' : InnerFibration (coCartesianSectionsProj q g') :=
    innerFibration_familiesProj inferInstance
  refine ⟨⟨quasicategory_coCartesianSections_of_innerFibration q g,
    quasicategory_coCartesianSections_of_innerFibration q g', G, ⟨h, h₀, h₁, hh⟩,
    ⟨h', h'₀, h'₁, hh'⟩⟩, hFp, G, hGp, ?_, ?_⟩
  · exact areNaturallyEquivalentOver_of_transformation h h₀ h₁ (by rw [hp, Category.id_comp]) hh
  · exact areNaturallyEquivalentOver_of_transformation h' h'₀ h'₁
      (by rw [hp', Category.assoc G, hFp, hGp]) hh'

end InfinityCat
