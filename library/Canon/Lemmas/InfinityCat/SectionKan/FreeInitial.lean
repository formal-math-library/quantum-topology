import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SectionKan.FreeFamily
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Free sections are initial over their value at the point

A family of sections over the stage of the maps that keep the last vertex whose edges at time
`0` are coCartesian over the base change and whose edges along the counit are coCartesian is,
member by member, initial over evaluation at the point: first along the deformation of the maps
that keep the last vertex onto the point, then along that of the stage onto its part at time `0`
(Lurie, *Higher topos theory*, Proposition 4.3.2.15, and *Higher algebra*, Proposition 4.2.4.2).

## Main results

* `InfinityCat.SectionKan.isInitialOver_freeFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SectionKan

open LastVertexStage

variable {A M C : SSet.{u}} {r : M ⟶ A}

/-- The deformation onto the point is constant there. -/
theorem point_fromPoint_homotopy :
    nerveMap ((Functor.const Bot.{u}).obj point.{u}) ▷ Δ[1] ≫ nerveHomotopy fromPoint.{u} =
      SSet.const (nerveEquiv.symm point.{u}) := by
  refine (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans ?_
  refine (nerveHomotopy_of_app_eq (F := (Functor.const Bot.{u}).obj point ⋙
      (Functor.const Bot.{u}).obj point)
    (F' := (Functor.const Bot.{u}).obj point ⋙ 𝟭 _) rfl _
      fun _ => Subsingleton.elim (α := point ⟶ point) _ _).trans ?_
  exact (congrArg (fst _ _ ≫ ·) (nerveMap_const (J := Bot.{u}) point)).trans (comp_const _ _)

/-- Evaluation at a vertex of a family of maps. -/
theorem comp_evalVertex {K X T : SSet.{u}} (g : T ⟶ (ihom K).obj X) (k : K _⦋0⦌) :
    g ≫ evalVertex X k = lift (SSet.const k) (𝟙 T) ≫ MonoidalClosed.uncurry g := by
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, MonoidalClosed.uncurry_eq,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- **Free sections are initial over evaluation at the point.** -/
theorem isInitialOver_freeFamily [InnerFibration r] (α : NDelta.{u} 1 ⟶ A)
    (L : nerve Cyl.{u} ⊗ C ⟶ M)
    (hcounit : ∀ (a : Cyl.{u}) (x : C _⦋0⦌),
      IsCoCartesianEdge r (L.app _ ((nerve.edgeMk (counit.app a)).edge, C.σ 0 x)))
    (G : nerve Bot.{u} ⊗ C ⟶ pullback r (nerveMap base.{u} ≫ α))
    (hGs : G ≫ pullback.snd r (nerveMap base.{u} ≫ α) = fst _ _)
    (hGL : G ≫ pullback.fst r (nerveMap base.{u} ≫ α) = nerveMap incl ▷ C ≫ L)
    (hG : ∀ (e : (nerve Bot.{u}) _⦋1⦌) (x : C _⦋0⦌),
      IsCoCartesianEdge (pullback.snd r (nerveMap base.{u} ≫ α)) (G.app _ (e, C.σ 0 x)))
    (Q : Set (((ihom (nerve Cyl.{u})).obj M) _⦋0⦌))
    (ρ : (fullSections r (nerveMap (Stage.proj _ _) ≫ α) Q : SSet.{u}) ⟶
      (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}))
    (hρ : ρ ≫ (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))).ι =
      (fullSections r (nerveMap (Stage.proj _ _) ≫ α) Q).ι ≫
        evalVertex M (nerveEquiv.symm (incl.obj point.{u})))
    (x : C _⦋0⦌)
    (m : (fullSections r (nerveMap (Stage.proj _ _) ≫ α) Q : SSet.{u}) _⦋0⦌)
    (hm : (homVertexEquiv (nerve Cyl.{u}) M).symm m.1 = lift (𝟙 _) (SSet.const x) ≫ L) :
    IsInitialOver ρ m := by
  intro n σ τ hστ hσ
  let u : nerve Cyl.{u} ⟶ A := nerveMap (Stage.proj _ _) ≫ α
  let St := fullSections r u Q
  let α₀ : A _⦋0⦌ := α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  let v₀ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  let pB : (nerve Bot.{u}) _⦋0⦌ := nerveEquiv.symm point.{u}
  let pC : (nerve Cyl.{u}) _⦋0⦌ := nerveEquiv.symm (incl.obj point.{u})
  let P : nerve Cyl.{u} ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ M := MonoidalClosed.uncurry (σ ≫ St.ι)
  have hPr : P ≫ r = fst _ _ ≫ u := by
    have h := uncurry_sections_comp (π := r) (u := u)
      (σ ≫ Subcomplex.homOfLE (inf_le_left : St ≤ sections r u))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at h
  have hP₀ : lift (𝟙 _) (SSet.const v₀) ≫ P = lift (𝟙 _) (SSet.const x) ≫ L := by
    rw [← hm, ← hσ]
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (σ ≫ St.ι) v₀).symm
  have hPτ : lift (SSet.const pC) (𝟙 _) ≫ P = ∂Δ[n + 1].ι ≫ τ ≫ (fibre r α₀).ι := by
    rw [← comp_evalVertex, Category.assoc, ← hρ, reassoc_of% hστ]
  -- the part at time `0`
  let j : nerve Bot.{u} ⟶ A := nerveMap base ≫ α
  let Q₁ : (nerve Bot.{u}).Subcomplex := Subcomplex.range (SSet.const pB : (Δ[0] : SSet.{u}) ⟶ _)
  have hQ₁ : Q₁.ι = SSet.const pB := by
    ext d ⟨_, t, rfl⟩
    rfl
  let f₁ : nerve Bot.{u} ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ pullback r j :=
    pullback.lift (nerveMap incl ▷ _ ≫ P) (fst _ _)
      (by rw [Category.assoc, hPr, whiskerRight_fst_assoc]; rfl)
  let f₂ : (Q₁ : SSet.{u}) ⊗ Δ[n + 1] ⟶ pullback r j :=
    pullback.lift (snd _ _ ≫ τ ≫ (fibre r α₀).ι) (fst _ _ ≫ Q₁.ι) (by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, Category.assoc,
        hQ₁, const_comp, comp_const]
      rfl)
  have hf : Q₁.ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ f₁ = (Q₁ : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ f₂ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        whiskerLeft_snd_assoc, ← hPτ, ← comp_whiskerRight_assoc, hQ₁, const_comp,
        ← Category.assoc (snd _ _)]
      exact congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [comp_const]; rfl) (by simp))
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        whiskerRight_fst, whiskerLeft_fst_assoc]
  let w₁ := (Subcomplex.unionProd.isPushout Q₁
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).desc f₁ f₂ hf
  have hw₁ : Subcomplex.unionProd.ι₁ Q₁ ∂Δ[n + 1] ≫ w₁ = f₁ := IsPushout.inl_desc _ _ _ _
  have hw₁' : Subcomplex.unionProd.ι₂ Q₁ ∂Δ[n + 1] ≫ w₁ = f₂ := IsPushout.inr_desc _ _ _ _
  let d₁ : Δ[1] ⊗ nerve Bot.{u} ⟶ nerve Bot.{u} :=
    (β_ _ _).hom ≫ nerveHomotopy fromPoint.{u}
  have hGv : lift (𝟙 _) (SSet.const v₀) ≫ f₁ = lift (𝟙 _) (SSet.const x) ≫ G := by
    refine pullback.hom_ext ?_ ?_
    · have e : ∀ (Y : SSet.{u}) (y : Y _⦋0⦌), lift (𝟙 (nerve Bot.{u})) (SSet.const y) ≫
          nerveMap incl.{u} ▷ Y = nerveMap incl ≫ lift (𝟙 _) (SSet.const y) := fun Y y => by
        rw [lift_whiskerRight, comp_lift, comp_const, Category.id_comp, Category.comp_id]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, hGL, reassoc_of% e, reassoc_of% e,
        hP₀]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hGs, lift_fst, lift_fst]
  have : InnerFibration (pullback.snd r j) := Straightening.innerFibration_of_isPullback
    (IsPullback.of_hasPullback r j) ‹InnerFibration r›
  obtain ⟨F₁, hF₁, hF₁s⟩ := Monadicity.exists_extension_of_deformation
    (p := pullback.snd r j) Q₁ d₁
    (by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (ι₁_nerveHomotopy fromPoint.{u}))
      exact congrArg (· ≫ nerveHomotopy fromPoint.{u}) (by ext d y <;> rfl))
    (by
      rintro d _ ⟨y, rfl⟩
      refine ⟨stdSimplex.isTerminalObj₀.from (nerve Bot.{u}) |>.app d y, ?_⟩
      exact (congrArg (fun φ : nerve Bot.{u} ⟶ nerve Bot.{u} => φ.app d y)
        ((ι₀_nerveHomotopy fromPoint.{u}).trans (nerveMap_const point))).symm)
    (by
      rintro d t _ ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      have h := congrArg (fun φ : nerve Bot.{u} ⊗ Δ[1] ⟶ nerve Bot.{u} =>
        φ.app d ((SSet.const pB : (Δ[0] : SSet.{u}) ⟶ _).app d y, t))
        point_fromPoint_homotopy.{u}
      exact h.symm.trans (congrArg (fun z => (nerveHomotopy fromPoint.{u}).app d (z, t))
        (congrArg (fun φ : nerve Bot.{u} ⟶ nerve Bot.{u} => φ.app d _) (nerveMap_const point))))
    n w₁ (fst _ _) (by
      refine (Subcomplex.unionProd.isPushout Q₁
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).hom_ext ?_ ?_
      · rw [reassoc_of% hw₁, pullback.lift_snd, Subcomplex.unionProd.ι₁_ι_assoc,
          whiskerLeft_fst]
      · rw [reassoc_of% hw₁', pullback.lift_snd, Subcomplex.unionProd.ι₂_ι_assoc,
          whiskerRight_fst])
    (fun k => by
      rw [hw₁, show lift (lift (𝟙 Δ[1]) (SSet.const k) ≫ d₁) (SSet.const v₀) =
        (lift (𝟙 Δ[1]) (SSet.const k) ≫ d₁) ≫ lift (𝟙 _) (SSet.const v₀) by
          rw [comp_lift, Category.comp_id, comp_const], Category.assoc, hGv, ← Category.assoc,
        comp_lift, Category.comp_id, comp_const]
      refine (congrArg (IsCoCartesianEdge (pullback.snd r j)) ?_).mpr
        (hG (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ d₁)) x)
      rw [← yonedaEquiv_lift_symm_const, Equiv.symm_apply_apply])
  let F₀ : nerve Bot.{u} ⊗ Δ[n + 1] ⟶ M := F₁ ≫ pullback.fst r j
  have hF₀r : F₀ ≫ r = fst _ _ ≫ j := by
    rw [Category.assoc, pullback.condition, reassoc_of% hF₁s]
  have hF₀P : nerve Bot.{u} ◁ ∂Δ[n + 1].ι ≫ F₀ = nerveMap incl ▷ _ ≫ P := by
    rw [← Subcomplex.unionProd.ι₁_ι Q₁, Category.assoc, reassoc_of% hF₁, reassoc_of% hw₁,
      pullback.lift_fst]
  have hF₀τ : lift (SSet.const pB) (𝟙 _) ≫ F₀ = τ ≫ (fibre r α₀).ι := by
    let c : (Δ[n + 1] : SSet.{u}) ⟶ (Q₁ : SSet.{u}) := SSet.const ⟨pB, _, const_app_zero pB
      (stdSimplex.obj₀Equiv.symm 0)⟩
    rw [show lift (SSet.const pB) (𝟙 Δ[n + 1]) = lift c (𝟙 _) ≫ Q₁.ι ▷ _ by
      rw [lift_whiskerRight, show c ≫ Q₁.ι = SSet.const pB from const_comp _ _], Category.assoc,
      ← Subcomplex.unionProd.ι₂_ι Q₁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex),
      Category.assoc, reassoc_of% hF₁, reassoc_of% hw₁', pullback.lift_fst, lift_snd_assoc,
      Category.id_comp]
  -- the stage
  let Q₂ : (nerve Cyl.{u}).Subcomplex := Subcomplex.range (nerveMap incl.{u})
  let t₂ : nerve Bot.{u} ⟶ (Q₂ : SSet.{u}) := Subcomplex.toRange _
  have ht₂ : t₂ ≫ Q₂.ι = nerveMap incl := Subcomplex.toRange_ι _
  have : Mono (nerveMap incl.{u}) := mono_of_mono_fac (h := 𝟙 (nerve Bot.{u}))
    (show nerveMap incl.{u} ≫ nerveMap coreflection = 𝟙 _ by
      change nerveMap (incl ⋙ coreflection) = _
      rw [incl_coreflection]
      rfl)
  have : IsIso t₂ := inferInstance
  let g₂ : (Q₂ : SSet.{u}) ⊗ Δ[n + 1] ⟶ M := inv t₂ ▷ _ ≫ F₀
  have hg : Q₂.ι ▷ (∂Δ[n + 1] : SSet.{u}) ≫ P = (Q₂ : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ g₂ := by
    rw [whisker_exchange_assoc, hF₀P, ← comp_whiskerRight_assoc]
    exact congrArg (fun φ => φ ▷ _ ≫ P) ((IsIso.eq_inv_comp t₂).2 ht₂)
  let w₂ := (Subcomplex.unionProd.isPushout Q₂
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).desc P g₂ hg
  have hw₂ : Subcomplex.unionProd.ι₁ Q₂ ∂Δ[n + 1] ≫ w₂ = P := IsPushout.inl_desc _ _ _ _
  have hw₂' : Subcomplex.unionProd.ι₂ Q₂ ∂Δ[n + 1] ≫ w₂ = g₂ := IsPushout.inr_desc _ _ _ _
  let d₂ : Δ[1] ⊗ nerve Cyl.{u} ⟶ nerve Cyl.{u} := (β_ _ _).hom ≫ nerveHomotopy counit.{u}
  obtain ⟨F, hF, hFr⟩ := Monadicity.exists_extension_of_deformation (p := r) Q₂ d₂
    (by
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (ι₁_nerveHomotopy counit.{u}))
      exact congrArg (· ≫ nerveHomotopy counit.{u}) (by ext d y <;> rfl))
    (by
      rintro d _ ⟨y, rfl⟩
      refine ⟨(nerveMap coreflection).app d y, ?_⟩
      exact (congrArg (fun φ : nerve Cyl.{u} ⟶ nerve Cyl.{u} => φ.app d y)
        (ι₀_nerveHomotopy counit.{u})).symm)
    (by
      rintro d t _ ⟨y, rfl⟩
      exact ⟨y, (congrArg (fun φ : nerve Bot.{u} ⊗ Δ[1] ⟶ nerve Cyl.{u} => φ.app d (y, t))
        incl_counit_homotopy.{u}).symm⟩)
    n w₂ (fst _ _ ≫ u) (by
      refine (Subcomplex.unionProd.isPushout Q₂
        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).hom_ext ?_ ?_
      · rw [reassoc_of% hw₂, hPr, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
      · rw [reassoc_of% hw₂', Subcomplex.unionProd.ι₂_ι_assoc, Category.assoc, hF₀r,
          whiskerRight_fst_assoc, whiskerRight_fst_assoc]
        refine congrArg (fst _ _ ≫ ·) ?_
        rw [← cancel_epi t₂, IsIso.hom_inv_id_assoc, reassoc_of% ht₂]
        rfl)
    (fun k => by
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
      rw [hw₂, show lift (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm b)) ≫ d₂) (SSet.const v₀) =
        (lift (𝟙 Δ[1]) (SSet.const (nerveEquiv.symm b)) ≫ d₂) ≫ lift (𝟙 _) (SSet.const v₀) by
          rw [comp_lift, Category.comp_id, comp_const], Category.assoc, hP₀, ← Category.assoc,
        comp_lift, Category.comp_id, comp_const]
      refine (congrArg (IsCoCartesianEdge r) ?_).mpr (hcounit b x)
      rw [← yonedaEquiv_lift_symm_const]
      refine congrArg SSet.yonedaEquiv (congrArg (lift · _ ≫ L) ?_)
      refine SSet.yonedaEquiv.injective ?_
      rw [Equiv.apply_symm_apply, nerve.edgeMk_edge, ← component_nerveHomotopy counit b,
        ← Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (φ ≫ nerveHomotopy counit.{u}))
        (by ext d y <;> rfl))
  obtain ⟨g, hgF⟩ := exists_hom_sections F hFr
  have hFP : nerve Cyl.{u} ◁ ∂Δ[n + 1].ι ≫ F = P := by
    rw [← Subcomplex.unionProd.ι₁_ι Q₂, Category.assoc, hF, hw₂]
  have hgσ : ∂Δ[n + 1].ι ≫ g ≫ (sections r u).ι = σ ≫ St.ι := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hgF, hFP]
  have hle : Subcomplex.range (g ≫ (sections r u).ι) ≤ St := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y ↦ ?_)
    · rintro d _ ⟨y, rfl⟩
      exact (g.app d y).2
    · have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
        exact Set.mem_univ _
      rw [show (g ≫ (sections r u).ι).app _ y = (σ.app _ ⟨y, hy⟩).1 from
        congrArg (fun φ => φ.app _ ⟨y, hy⟩) hgσ]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2.2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono St.ι, Category.assoc, Subcomplex.lift_ι, hgσ]
  · rw [← cancel_mono (fibre r α₀).ι, Category.assoc, hρ, reassoc_of% (Subcomplex.lift_ι _ hle),
      ← Category.assoc g]
    refine (comp_evalVertex (g ≫ (sections r u).ι) pC).trans ?_
    rw [hgF, ← hF₀τ,
      show lift (SSet.const pC) (𝟙 Δ[n + 1]) = lift (SSet.const pB) (𝟙 _) ≫ t₂ ▷ _ ≫ Q₂.ι ▷ _ by
        rw [← comp_whiskerRight, ht₂, lift_whiskerRight, const_comp]; rfl,
      Category.assoc, Category.assoc,
      ← Subcomplex.unionProd.ι₂_ι Q₂ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex),
      Category.assoc, hF, hw₂', ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]

end InfinityCat.SectionKan
