import Canon.Lemmas.FoundationalLemmas.CoherentProduct.Overs
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration

/-!
# Boundaries ending at a relatively terminal object

An object of a simplicial category is relatively terminal for a functor constant on edges when
every mapping object into it has one simplex in each dimension over each morphism.  A boundary in
the coherent nerve whose last vertex is such an object fills over every simplex of the nerve.

## Main results

* `FoundationalLemmas.CoherentNerve.eq_of_last`
* `FoundationalLemmas.CoherentNerve.exists_fill_boundary_of_terminal`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

/-- Two simplices of a nerve that agree on the inner horn at `1` are equal. -/
theorem nerve_eq_of_horn_one {D : Type u} [Category.{v} D] {q : ℕ}
    (x y : (Δ[q + 2] : SSet.{max u v}) ⟶ nerve D)
    (h : Λ[q + 2, 1].ι ≫ x = Λ[q + 2, 1].ι ≫ y) : x = y := by
  have hev : ∀ {r : ℕ} (f : ⦋r⦌ ⟶ ⦋q + 2⦌) (c : Fin (q + 3)), c ≠ 1 →
      (∀ l, f.toOrderHom l ≠ c) →
      (nerve D).map f.op (SSet.yonedaEquiv x) = (nerve D).map f.op (SSet.yonedaEquiv y) := by
    intro r f c hc hf
    rw [← app_objEquiv_symm, ← app_objEquiv_symm]
    exact congrArg (fun φ : (Λ[q + 2, 1] : SSet.{max u v}) ⟶ nerve D =>
      φ.app (op ⦋r⦌) (hornSimplex 1 f c hc hf)) h
  have hedge : ∀ j : Fin (q + 2), ∃ c : Fin (q + 3), c ≠ 1 ∧ c ≠ j.castSucc ∧ c ≠ j.succ := by
    intro j
    by_cases h₂ : j.val = 0
    · refine ⟨Fin.last _, ?_, ?_, ?_⟩ <;>
        simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_castSucc, Fin.val_succ,
          Fin.val_last] <;> omega
    · refine ⟨0, ?_, ?_, ?_⟩ <;>
        simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_castSucc,
          Fin.val_succ] <;> omega
  apply SSet.yonedaEquiv.injective
  have hobj : ∀ a : Fin (q + 3),
      (SSet.yonedaEquiv x : ComposableArrows D (q + 2)).obj a =
        (SSet.yonedaEquiv y : ComposableArrows D (q + 2)).obj a := by
    intro a
    obtain ⟨c, hc1, hca⟩ : ∃ c : Fin (q + 3), c ≠ 1 ∧ c ≠ a := by
      by_cases h0 : a = 0
      · exact ⟨Fin.last _, by simp [Fin.ext_iff], by simp [h0]⟩
      · exact ⟨0, by simp, Ne.symm h0⟩
    exact congrArg (fun F : ComposableArrows D 0 => F.obj 0)
      (hev (SimplexCategory.const ⦋0⦌ ⦋q + 2⦌ a) c hc1 fun _ => Ne.symm hca)
  refine ComposableArrows.ext hobj fun j hj => ?_
  obtain ⟨c, hc1, hcs, hct⟩ := hedge ⟨j, hj⟩
  have h1 := hev (SimplexCategory.mkOfLe (⟨j, hj⟩ : Fin (q + 2)).castSucc
    (⟨j, hj⟩ : Fin (q + 2)).succ (Fin.castSucc_le_succ _)) c hc1 (fun l => by
      fin_cases l
      · exact Ne.symm hcs
      · exact Ne.symm hct)
  exact Functor.congr_hom h1 (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

variable {C : Type (max u w)} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v w)} [Category.{w} D]
  (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
  (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
    pG.app d S = toNerveApp hG d.unop.len S)
  {X : C} (hterm : ∀ (Z : C) (β : G.obj Z ⟶ G.obj X) (d : SimplexCategoryᵒᵖ),
    ∃! f : (sHom Z X).obj d, Over G β f)

include hG hterm

/-- Two simplices of the coherent nerve with last object a relatively terminal one are equal when
their faces opposite to the last vertex and their images in the nerve are. -/
theorem eq_of_last {q : ℕ}
    (S T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (q + 2)))) C)
    (hS : S.obj ⟨ULift.up (Fin.last (q + 1))⟩ = X) (hT : T.obj ⟨ULift.up (Fin.last (q + 1))⟩ = X)
    (hδ : (SimplicialNerve C).map (SimplexCategory.δ (Fin.last (q + 1))).op S =
      (SimplicialNerve C).map (SimplexCategory.δ (Fin.last (q + 1))).op T)
    (hp : toNerveApp hG (q + 1) S = toNerveApp hG (q + 1) T) : S = T := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨a⟩⟩ := i
  obtain ⟨⟨b⟩⟩ := j
  have hab : (ULift.up a : ULift.{v} (Fin (q + 2))) ≤ ULift.up b := Chains.le_of_chain s
  have hlow : ∀ (x : Fin (q + 2)), x ≠ Fin.last (q + 1) →
      (Fin.last (q + 1)).succAbove ((Fin.last q).predAbove x) = x := by
    intro x hx
    have hv : x.val < q + 1 :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 x.isLt) fun hv => hx (Fin.ext hv)
    rw [Fin.succAbove_last, Fin.predAbove_of_le_castSucc _ _ (by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]
      omega)]
    exact Fin.castSucc_castPred _ _
  by_cases hb : b = Fin.last (q + 1)
  · subst hb
    by_cases ha : a = Fin.last (q + 1)
    · subst ha
      obtain rfl := Chains.eq_id s
      rw [map_app_chainsId, map_app_chainsId, hS.trans hT.symm]
    · have haobj : S.obj ⟨ULift.up a⟩ = T.obj ⟨ULift.up a⟩ := by
        have h := congrArg (fun U : EnrichedFunctor SSet.{v}
          (SimplicialThickening (ULift.{v} (Fin (q + 1)))) C =>
            U.obj ⟨ULift.up ((Fin.last q).predAbove a)⟩) hδ
        refine Eq.trans (congrArg (fun x => S.obj ⟨ULift.up x⟩) (hlow a ha).symm) ?_
        exact h.trans (congrArg (fun x => T.obj ⟨ULift.up x⟩) (hlow a ha))
      have key : ∀ (A A' B B' : C) (_ : A = A') (_ : B = X) (_ : B' = X)
          (f : (sHom A B).obj d) (f' : (sHom A' B').obj d)
          (γ : G.obj A ⟶ G.obj B) (γ' : G.obj A' ⟶ G.obj B'),
          (⟨_, _, γ⟩ : Σ P Q : D, P ⟶ Q) = ⟨_, _, γ'⟩ → Over G γ f → Over G γ' f' →
          (⟨A, B, f⟩ : Σ P Q : C, (sHom P Q).obj d) = ⟨A', B', f'⟩ := by
        rintro A _ B B' rfl rfl rfl f f' γ γ' hγ hf hf'
        obtain rfl := hom_eq_of_sigma_mk_eq hγ
        rw [(hterm A γ d).unique hf hf']
      have hov : ∀ U : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (q + 2)))) C,
          Over G (G.map ((underlying U).map (edgePath _ _ hab)))
            ((U.map ⟨ULift.up a⟩ ⟨ULift.up (Fin.last (q + 1))⟩).app d s) := by
        intro U l
        refine (congrArg (fun v => G.map ((homEquiv' _ _).symm v))
          (NatTrans.naturality_apply (U.map _ _) _ s).symm).trans ?_
        exact map_app_vertex_eq_map_edgePath hG U hab _
      refine key _ _ _ _ haobj hS hT _ _ _ _ ?_ (hov S) (hov T)
      exact congrArg (fun F : ComposableArrows D (q + 1) =>
        (⟨F.obj a, F.obj (Fin.last (q + 1)), F.map (homOfLE hab)⟩ : Σ P Q : D, P ⟶ Q)) hp
  · let r : ULift.{v} (Fin (q + 2)) →o ULift.{v} (Fin (q + 1)) :=
      (SimplexCategory.σ (Fin.last q)).toOrderHom.uliftMap
    have hfix : ∀ l, ∀ x ∈ (s.obj l).I,
        (SimplexCategory.δ (Fin.last (q + 1))).toOrderHom.uliftMap (r x) = x := by
      intro l x hx
      refine ULift.ext _ _ (hlow x.down fun hxl => hb ?_)
      exact le_antisymm (Fin.le_last _) (hxl ▸ (s.obj l).le_right x hx)
    have h : ∀ U : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (q + 2)))) C,
        chainValue ((SimplicialNerve C).map (SimplexCategory.δ (Fin.last (q + 1))).op U) d
          ⟨r (ULift.up a), r (ULift.up b), Chains.push r s⟩ =
        chainValue U d ⟨ULift.up a, ULift.up b, s⟩ := by
      intro U
      rw [chainValue_map]
      refine congrArg (chainValue U d) (Chains.sigma_mk_eq s _ (hfix 0 _ (s.obj 0).left)
        (hfix 0 _ (s.obj 0).right) fun l => ?_)
      rw [Chains.push_obj, Chains.push_obj, Set.image_image]
      exact (Set.image_congr (hfix l)).trans (Set.image_id _)
    exact (h S).symm.trans ((congrArg (fun U => chainValue U d _) hδ).trans (h T))

variable [∀ A B : C, KanComplex (sHom A B)]

include hpG

/-- A boundary over a simplex of the nerve whose last vertex is relatively terminal fills over
that simplex. -/
theorem exists_fill_boundary_of_terminal (k : ℕ)
    (ω₀ : (∂Δ[k + 1] : SSet.{max u v w}) ⟶ SimplicialNerve C) (τ₀ : Δ[k + 1] ⟶ nerve D)
    (hlast : ∀ v : (∂Δ[k + 1] : SSet.{max u v w}) _⦋0⦌,
      v.1 = stdSimplex.obj₀Equiv.symm (Fin.last (k + 1)) →
        ω₀.app _ v = (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X))
    (hω₀ : ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ pG) :
    ∃ ω : Δ[k + 1] ⟶ SimplicialNerve C, ∂Δ[k + 1].ι ≫ ω = ω₀ ∧ ω ≫ pG = τ₀ := by
  cases k with
  | zero =>
    have hpt : ∀ j : Fin 2, (stdSimplex.obj₀Equiv.symm j : (Δ[1] : SSet.{max u v w}) _⦋0⦌) ∈
        (∂Δ[1] : SSet.Subcomplex.{max u v w} _).obj (op ⦋0⦌) := fun j hs => by
      obtain ⟨l, hl⟩ := hs (if j = 0 then 1 else 0)
      fin_cases j <;> fin_cases l <;> exact absurd hl (by decide)
    obtain ⟨x, hx⟩ : ∃ x, x = ω₀.app _ ⟨_, hpt 0⟩ := ⟨_, rfl⟩
    have hZ := eq_ofNerve_zero (x : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin 1))) C)
    let Z : C := EnrichedFunctor.obj x ⟨ULift.up 0⟩
    have hval : ∀ j : Fin 2, pG.app _ (ω₀.app _ ⟨_, hpt j⟩) =
        (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (SSet.yonedaEquiv τ₀) := fun j =>
      (congrArg (fun φ : (∂Δ[1] : SSet.{max u v w}) ⟶ nerve D => φ.app _ ⟨_, hpt j⟩)
        hω₀).symm.trans (app_objEquiv_symm τ₀ _)
    have h₀ : G.obj Z = (SSet.yonedaEquiv τ₀ : ComposableArrows D 1).obj 0 := by
      have h := hval 0
      rw [← hx, hpG] at h
      exact congrArg (fun F : ComposableArrows D 0 => F.obj 0) h
    have h₁ : G.obj X = (SSet.yonedaEquiv τ₀ : ComposableArrows D 1).obj 1 := by
      have h := hval 1
      rw [hlast ⟨stdSimplex.obj₀Equiv.symm 1, hpt 1⟩ rfl, hpG] at h
      exact congrArg (fun F : ComposableArrows D 0 => F.obj 0) h
    obtain ⟨v, hv, -⟩ := hterm Z (eqToHom h₀ ≫
      (SSet.yonedaEquiv τ₀ : ComposableArrows D 1).map (homOfLE (Fin.zero_le 1)) ≫
        eqToHom h₁.symm) (op ⦋0⦌)
    let f : Z ⟶ X := (homEquiv' Z X).symm v
    refine ⟨SSet.yonedaEquiv.symm ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)), ?_, ?_⟩
    · refine boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
      rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_comp]
      refine Eq.trans (NatTrans.naturality_apply (ofNerve C) _ _).symm ?_
      fin_cases j
      · refine Eq.trans ?_ ((hlast _ ?_).symm)
        · exact congrArg ((ofNerve C).app _) (ComposableArrows.ext₀ rfl)
        · apply stdSimplex.obj₀Equiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
      · refine Eq.trans (congrArg ((ofNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀
          (show _ = (ComposableArrows.mk₀ Z).obj 0 from rfl))) (hZ.symm.trans (hx.trans ?_))
        exact congrArg (ω₀.app _) (Subtype.ext (stdSimplex.obj₀Equiv.injective (by
          rw [Equiv.apply_symm_apply]; rfl)))
    · refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
      refine (hpG (op ⦋1⦌) _).trans ((toNerveApp_ofOrderFunctor hG 1 _).trans ?_)
      exact ComposableArrows.ext₁ h₀ h₁ ((over_zero_iff G _ _).1 hv)
  | succ k =>
    have := CoherentNerve.quasicategory_simplicialNerve (C := C)
    obtain ⟨ω, hω⟩ := Quasicategory.hornFilling (i := (1 : Fin (k + 3))) (by simp)
      (by rw [Fin.lt_def]; simp) (Subcomplex.homOfLE (horn_le_boundary (1 : Fin (k + 3))) ≫ ω₀)
    have hωG : ω ≫ pG = τ₀ := by
      refine nerve_eq_of_horn_one _ _ ?_
      rw [← Category.assoc, ← hω, Category.assoc, ← hω₀, ← Category.assoc]
      rfl
    have hω' : ∀ {r : ℕ} (f : ⦋r⦌ ⟶ ⦋k + 2⦌) (c : Fin (k + 3)), c ≠ 1 →
        (∀ l, f.toOrderHom l ≠ c) →
        ∀ h, ω.app _ (stdSimplex.objEquiv.symm f) =
          ω₀.app _ ⟨stdSimplex.objEquiv.symm f, h⟩ := by
      intro r f c hc hf h
      exact (congrArg (fun φ : (Λ[k + 2, 1] : SSet.{max u v w}) ⟶ SimplicialNerve C =>
        φ.app (op ⦋r⦌) (hornSimplex 1 f c hc hf)) hω).symm
    refine ⟨ω, boundary.hom_ext fun c => ?_, hωG⟩
    rw [boundary.ι_ι_assoc]
    by_cases hc : c = 1
    · subst hc
      apply SSet.yonedaEquiv.injective
      have h10 : (1 : Fin (k + 3)).succAbove (Fin.last (k + 1)) = Fin.last (k + 2) :=
        Fin.succAbove_ne_last_last (by simp [Fin.ext_iff])
      have hvert : ∀ φ : Δ[k + 1] ⟶ SimplicialNerve C,
          φ.app _ (stdSimplex.objEquiv.symm
              (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1)))) =
            (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) →
          (SSet.yonedaEquiv φ : EnrichedFunctor SSet.{v}
            (SimplicialThickening (ULift.{v} (Fin (k + 2)))) C).obj
              ⟨ULift.up (Fin.last (k + 1))⟩ = X := by
        intro φ h
        rw [app_objEquiv_symm] at h
        exact congrArg (fun U : EnrichedFunctor SSet.{v}
          (SimplicialThickening (ULift.{v} (Fin 1))) C => U.obj ⟨ULift.up 0⟩) h
      refine eq_of_last G hG hterm (q := k) _ _ (hvert _ ?_) (hvert _ ?_) ?_ ?_
      · refine Eq.trans ?_ (hlast ⟨stdSimplex.obj₀Equiv.symm (Fin.last (k + 2)), ?_⟩ rfl)
        · refine Eq.trans (congrArg (ω.app _) ?_)
            (hω' (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ (Fin.last (k + 2))) 0
              (by simp) (fun l => by simp [Fin.ext_iff]) _)
          exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun _ => h10)))
        · exact fun hs => by
            obtain ⟨l, hl⟩ := hs 0
            have h0 : k + 2 = 0 := congrArg Fin.val hl
            omega
      · refine hlast ((boundary.ι (1 : Fin (k + 3))).app _ _) ?_
        exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => h10)))
      · refine (app_objEquiv_symm _ _).symm.trans (Eq.trans ?_ (app_objEquiv_symm _ _))
        exact hω' (SimplexCategory.δ (Fin.last (k + 1)) ≫ SimplexCategory.δ 1) (Fin.last (k + 2))
          (by simp [Fin.ext_iff]) (fun l hl => (Fin.succAbove_ne (Fin.last (k + 1)) l
            (Fin.succAbove_right_injective (hl.trans h10.symm)))) _
      · have h : ∀ φ : Δ[k + 1] ⟶ SimplicialNerve C,
            toNerveApp hG (k + 1) (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (φ ≫ pG) := fun φ =>
          (hpG (op ⦋k + 1⦌) _).symm.trans (SSet.yonedaEquiv_comp φ pG).symm
        rw [h, h, Category.assoc, Category.assoc, hωG, ← hω₀, boundary.ι_ι_assoc]
    · have h := congrArg (horn.ι 1 c hc ≫ ·) hω
      simp only [horn.ι_ι_assoc] at h
      rw [← h]
      rfl

end FoundationalLemmas.CoherentNerve
