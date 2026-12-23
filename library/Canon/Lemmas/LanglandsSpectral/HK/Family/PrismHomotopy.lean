import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.ExtendsFixing

/-!
# Homotopies from a map over a prism

Let `v₀` be a section over `C` and `j : Y ⟶ C` a monomorphism such that marked sections on the
prism over `Y` that start at `v₀` and equal it over a part `P` extend from the end and from any
parameters.  Then a homotopy from `v₀` to a marked section on a part `T'` of the parameters
extends to one on the parts over `P`, over `Y` and over `T'`.

## Main results

* `LanglandsSpectral.exists_prism_extension`: the map over the prism.
* `LanglandsSpectral.exists_homotopy_of_prism`: the homotopy.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

/-- An edge of the interval is degenerate or the interval. -/
theorem stdSimplex_one_edge (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    t = stdSimplex.objEquiv.symm (𝟙 _) ∨
      ∃ ε : Fin 2, t = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε) := by
  have h := (stdSimplex.asOrderHom t).monotone (show (0 : Fin 2) ≤ 1 by decide)
  by_cases he : stdSimplex.asOrderHom t 0 = stdSimplex.asOrderHom t 1
  · refine Or.inr ⟨stdSimplex.asOrderHom t 0, stdSimplex.ext _ _ fun k => ?_⟩
    fin_cases k
    · rfl
    · exact he.symm
  · refine Or.inl (stdSimplex.ext _ _ fun k => ?_)
    have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
    fin_cases k
    · exact (key _ _ h he).1
    · exact (key _ _ h he).2

variable {X S C Y T : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S} {v₀ : C ⟶ X} {M : Set (C _⦋1⦌)}
  {V : Set (C _⦋0⦌)} {j : Y ⟶ C} {P : C.Subcomplex} {T' : T.Subcomplex}
  [Quasicategory S] (hp : IsCoCartesianFibration p) (hv₀ : v₀ ≫ p = v)
  (hv₀M : ∀ e ∈ M, IsCoCartesianEdge p (v₀.app _ e)) (hMσ : ∀ k, C.σ 0 k ∈ M)
  {f : (rim (P ⊔ Subcomplex.range j) ⊤ T' : SSet.{u}) ⟶ X} (hf : IsMarkedSection p v M f)
  (hfP : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
    (h : x ∈ (rim (P ⊔ Subcomplex.range j) ⊤ T').obj Δ),
    x.1 ∈ P.obj Δ → f.app Δ ⟨x, h⟩ = v₀.app Δ x.1)
  {c : (Δ[1] : SSet.{u}) ⊗ (C ⊗ (T' : SSet.{u})) ⟶ X}
  (hcp : c ≫ p = snd _ _ ≫ fst _ _ ≫ v) (hc₀ : atTime 0 _ ≫ c = fst _ _ ≫ v₀)
  (hc₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : C.obj Δ) (u : (T' : SSet.{u}).obj Δ),
    c.app Δ ((atTime 1 _).app Δ (x, u)) = f.app Δ ⟨(x, u.1), mem_rim.2 ⟨trivial, Or.inl u.2⟩⟩)
  (hcP : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ (C ⊗ (T' : SSet.{u}))).obj Δ),
    z.2.1 ∈ P.obj Δ → c.app Δ z = v₀.app Δ z.2.1)
  (hcV : ∀ k : (C ⊗ (T' : SSet.{u})) _⦋0⦌, k.1 ∈ V → IsCoCartesianEdge p
    (c.app _ (stdSimplex.objEquiv.symm (𝟙 _), (C ⊗ (T' : SSet.{u})).σ 0 k)))
  {u : Y ⟶ S} {w : Y ⟶ X} (hu : j ≫ v = u) (hw : j ≫ v₀ = w)
  {Y₀ : Y.Subcomplex} (hY₀ : P.preimage j = Y₀) {M₂ : Set ((Y ⊗ (Δ[1] : SSet.{u})) _⦋1⦌)}
  (hM₂ : ∀ e, e ∈ M₂ ↔ (j.app _ e.1 ∈ M ∧ ∃ t, e.2 = (Δ[1] : SSet.{u}).σ 0 t) ∨
    ∃ y, e.1 = Y.σ 0 y ∧ j.app _ y ∈ V)
  (hext : ExtendsFixing p (fst _ _ ≫ u) M₂
    ((Λ[1, 0].preimage (snd _ _) ⊔ Y₀.preimage (fst _ _)).ι ≫ fst _ _ ≫ w)
    (Λ[1, 0].preimage (snd _ _) ⊔ Y₀.preimage (fst _ _) ⊔ Λ[1, 1].preimage (snd _ _)) ⊤)

include hp hv₀ hv₀M hMσ hf hfP hcp hc₀ hc₁ hcP hcV hu hw hY₀ hM₂ hext in
/-- The map over the prism: it starts at `v₀`, ends at the given section and is the given
homotopy on the given parameters. -/
theorem exists_prism_extension :
    ∃ H : (over T (⊤ : (Y ⊗ (Δ[1] : SSet.{u})).Subcomplex) : SSet.{u}) ⟶ X,
      IsMarkedSection p (fst _ _ ≫ j ≫ v) M₂ H ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (y : Y.obj Δ) (t : (Δ[1] : SSet.{u}).obj Δ) (s : T.obj Δ),
        (∀ hs : s ∈ T'.obj Δ,
          H.app Δ ⟨((y, t), s), trivial⟩ = c.app Δ (t, (j.app Δ y, ⟨s, hs⟩))) ∧
        (t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ ∨ j.app Δ y ∈ P.obj Δ →
          H.app Δ ⟨((y, t), s), trivial⟩ = v₀.app Δ (j.app Δ y)) ∧
        (t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ →
          H.app Δ ⟨((y, t), s), trivial⟩ =
            f.app Δ ⟨(j.app Δ y, s), mem_rim.2 ⟨trivial, Or.inr (Or.inr ⟨y, rfl⟩)⟩⟩) := by
  subst hu hw hY₀
  let Z := Y ⊗ (Δ[1] : SSet.{u})
  let B₀ : Z.Subcomplex := Λ[1, 0].preimage (snd _ _) ⊔ (P.preimage j).preimage (fst _ _)
  let RT : (Z ⊗ T).Subcomplex := T'.preimage (snd _ _)
  let R₀ : (Z ⊗ T).Subcomplex := B₀.preimage (fst _ _)
  let R₁ : (Z ⊗ T).Subcomplex := Λ[1, 1].preimage (fst _ _ ≫ snd _ _)
  let gT : (RT : SSet.{u}) ⟶ X :=
    lift (RT.ι ≫ fst _ _ ≫ snd _ _) (lift (RT.ι ≫ fst _ _ ≫ fst _ _ ≫ j)
      (Subcomplex.lift (RT.ι ≫ snd _ _) (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2))) ≫ c
  let g₁ : (R₁ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (lift (R₁.ι ≫ fst _ _ ≫ fst _ _ ≫ j) (R₁.ι ≫ snd _ _)) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact mem_rim.2 ⟨trivial, Or.inr (Or.inr ⟨z.1.1.1, rfl⟩)⟩) ≫ f
  obtain ⟨g₀₁, hg₀, hg₁⟩ := exists_desc_sup R₀ R₁ (R₀.ι ≫ fst _ _ ≫ fst _ _ ≫ j ≫ v₀) g₁
    fun Δ z h h' => by
      rcases h with h | h
      · exact absurd (((mem_horn_one_iff _ 0).1 h 0).symm.trans ((mem_horn_one_iff _ 1).1 h' 0))
          (by decide)
      · exact (hfP Δ (j.app Δ z.1.1, z.2) _ h).symm
  have hend : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (Z ⊗ T).obj Δ) (h : z.2 ∈ T'.obj Δ) (ε : Fin 2),
      z.1.2 ∈ (Λ[1, ε] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ →
      c.app Δ (z.1.2, (j.app Δ z.1.1, ⟨z.2, h⟩)) =
        c.app Δ ((atTime ε _).app Δ (j.app Δ z.1.1, ⟨z.2, h⟩)) := fun Δ z h ε hε =>
    (congrArg (c.app Δ) (eq_atTime_of_mem (z := (z.1.2, (j.app Δ z.1.1, ⟨z.2, h⟩))) hε)).symm
  obtain ⟨gZ, hgT, hg₀₁⟩ := exists_desc_sup RT (R₀ ⊔ R₁) gT g₀₁ fun Δ z h h' => by
    rcases h' with h' | h'
    · refine Eq.trans ?_ (hg₀ Δ z h').symm
      rcases h' with h' | h'
      · exact (hend Δ z h 0 h').trans (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ Δ)
          ((j.app Δ z.1.1, ⟨z.2, h⟩) : (C ⊗ (T' : SSet.{u})).obj Δ))
      · exact hcP Δ _ h'
    · exact ((hend Δ z h 1 h').trans (hc₁ Δ _ _)).trans (hg₁ Δ z h').symm
  have hle : rim (B₀ ⊔ Λ[1, 1].preimage (snd _ _)) ⊤ T' ≤ RT ⊔ (R₀ ⊔ R₁) :=
    fun Δ z hz => (mem_rim.1 hz).2.imp id fun h => h.imp id id
  obtain ⟨H, hH, hHf⟩ := hext.extend T T' (Subcomplex.homOfLE hle ≫ gZ) ⟨by
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
      rcases hle _ hz with h | h | h
      · exact (congrArg (p.app Δ) (hgT Δ z h)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hcp Δ)
            ((z.1.2, (j.app Δ z.1.1, ⟨z.2, h⟩)) :
              ((Δ[1] : SSet.{u}) ⊗ (C ⊗ (T' : SSet.{u}))).obj Δ))
      · exact (congrArg (p.app Δ) ((hg₀₁ Δ z (Or.inl h)).trans (hg₀ Δ z h))).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hv₀ Δ) (j.app Δ z.1.1))
      · exact (congrArg (p.app Δ) ((hg₀₁ Δ z (Or.inr h)).trans (hg₁ Δ z h))).trans (hf.app_eq _),
    fun z hM hz₂ => by
      obtain ⟨z, hz⟩ := z
      obtain ⟨s, hs⟩ := hz₂
      change IsCoCartesianEdge p (gZ.app _ ⟨z, hle _ hz⟩)
      rcases (hM₂ _).1 hM with ⟨hy, t, ht⟩ | ⟨y, hy, hyV⟩
      · obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        have htε : ∀ k, stdSimplex.asOrderHom z.1.2 k = ε := fun k =>
          congrArg (fun t => stdSimplex.asOrderHom t k) ht
        by_cases h0 : ε = 0
        · have h : z ∈ R₀.obj _ := Or.inl ((mem_horn_one_iff _ 0).2 fun k => (htε k).trans h0)
          rw [hg₀₁ _ z (Or.inl h), hg₀ _ z h]
          exact hv₀M _ hy
        · have h : z ∈ R₁.obj _ := (mem_horn_one_iff _ 1).2 fun k =>
            (htε k).trans ((by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ h0)
          rw [hg₀₁ _ z (Or.inr h), hg₁ _ z h]
          exact hf.edge _ hy ⟨s, hs⟩
      · have hjy : j.app _ z.1.1 = C.σ 0 (j.app _ y) :=
          (congrArg (j.app _) hy).trans (σ_naturality_apply j 0 y)
        rcases hle _ hz with h | h | h
        · rw [hgT _ z h]
          have hs' : s ∈ T'.obj _ := by
            have h₁ : T.map (SimplexCategory.δ 1).op z.2 ∈ T'.obj _ :=
              T'.map (SimplexCategory.δ 1).op h
            rw [show z.2 = T.σ 0 s from hs] at h₁
            exact (congrArg (· ∈ T'.obj _) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s)).mp h₁
          rcases stdSimplex_one_edge z.1.2 with ht | ⟨ε, ht⟩
          · refine (congrArg (fun w => IsCoCartesianEdge p (c.app _ w)) ?_).mpr
              (hcV (j.app _ y, ⟨s, hs'⟩) hyV)
            exact Prod.ext ht (Prod.ext hjy (Subtype.ext hs))
          · refine (congrArg (fun w => IsCoCartesianEdge p (c.app _ w)) ?_).mpr
              (isCoCartesianEdge_app_σ hp.1 c
                (stdSimplex.obj₀Equiv.symm ε, (j.app _ y, ⟨s, hs'⟩)))
            exact Prod.ext ht (Prod.ext hjy (Subtype.ext hs))
        · rw [hg₀₁ _ z (Or.inl h), hg₀ _ z h]
          exact (congrArg (fun w => IsCoCartesianEdge p (v₀.app _ w)) hjy).mpr
            (hv₀M _ (hMσ _))
        · rw [hg₀₁ _ z (Or.inr h), hg₁ _ z h]
          exact hf.edge _ ((congrArg (· ∈ M) hjy).mpr (hMσ _)) ⟨s, hs⟩⟩
    fun Δ z h₀ => (hg₀₁ Δ z.1 (Or.inl h₀)).trans (hg₀ Δ z.1 h₀)
  refine ⟨H, hH, fun Δ y t s => ⟨fun hs => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have hm : ((y, t), s) ∈ (rim (B₀ ⊔ Λ[1, 1].preimage (snd _ _)) ⊤ T').obj Δ :=
      mem_rim.2 ⟨trivial, Or.inl hs⟩
    exact (hHf Δ _ hm).trans (hgT Δ _ hs)
  · have hm : ((y, t), s) ∈ (rim (B₀ ⊔ Λ[1, 1].preimage (snd _ _)) ⊤ T').obj Δ :=
      mem_rim.2 ⟨trivial, Or.inr (Or.inl h)⟩
    exact (hHf Δ _ hm).trans ((hg₀₁ Δ _ (Or.inl h)).trans (hg₀ Δ _ h))
  · have hm : ((y, t), s) ∈ (rim (B₀ ⊔ Λ[1, 1].preimage (snd _ _)) ⊤ T').obj Δ :=
      mem_rim.2 ⟨trivial, Or.inr (Or.inr h)⟩
    exact (hHf Δ _ hm).trans ((hg₀₁ Δ _ (Or.inr h)).trans (hg₁ Δ _ h))

variable [Mono j]

include hp hv₀ hv₀M hMσ hf hfP hcp hc₀ hc₁ hcP hcV hu hw hY₀ hM₂ hext in
/-- **The homotopy** from `v₀` to the given section on its whole domain, with coCartesian
components at the vertices in `V`. -/
theorem exists_homotopy_of_prism :
    ∃ g : (cylinder (rim (P ⊔ Subcomplex.range j) ⊤ T') : SSet.{u}) ⟶ X,
      g ≫ p = (cylinder _).ι ≫ snd _ _ ≫ fst _ _ ≫ v ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
        (h : x ∈ (rim (P ⊔ Subcomplex.range j) ⊤ T').obj Δ),
        g.app Δ ⟨(atTime 0 _).app Δ x, h⟩ = v₀.app Δ x.1 ∧
          g.app Δ ⟨(atTime 1 _).app Δ x, h⟩ = f.app Δ ⟨x, h⟩) ∧
      ∀ k : (rim (P ⊔ Subcomplex.range j) ⊤ T' : SSet.{u}) _⦋0⦌, k.1.1 ∈ V →
        IsCoCartesianEdge p (g.app _ (cylinderEdge k)) := by
  obtain ⟨H, hH, hHval⟩ :=
    exists_prism_extension hp hv₀ hv₀M hMσ hf hfP hcp hc₀ hc₁ hcP hcV hu hw hY₀ hM₂ hext
  let back : (Subcomplex.range j : SSet.{u}) ⟶ Y := inv (Subfunctor.toRange j)
  have hjback : back ≫ j = (Subcomplex.range j).ι :=
    (IsIso.inv_comp_eq _).2 (Subfunctor.toRange_ι j).symm
  have hjback' : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (Subcomplex.range j : SSet.{u}).obj Δ),
      j.app Δ (back.app Δ x) = x.1 := fun {Δ} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hjback Δ) x
  let N₀ : (C ⊗ T).Subcomplex := P.preimage (fst _ _)
  let N₁ : (C ⊗ T).Subcomplex := (Subcomplex.range j).preimage (fst _ _)
  let NT : (C ⊗ T).Subcomplex := T'.preimage (snd _ _)
  let g₁ : (cylinder N₁ : SSet.{u}) ⟶ X :=
    Subcomplex.lift (lift (lift
        (Subcomplex.lift ((cylinder N₁).ι ≫ snd _ _ ≫ fst _ _)
          (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2) ≫ back)
        ((cylinder N₁).ι ≫ fst _ _)) ((cylinder N₁).ι ≫ snd _ _ ≫ snd _ _))
      (B := over T (⊤ : (Y ⊗ (Δ[1] : SSet.{u})).Subcomplex)) (fun Δ _ _ => trivial) ≫ H
  let gT : (cylinder NT : SSet.{u}) ⟶ X :=
    lift ((cylinder NT).ι ≫ fst _ _) (lift ((cylinder NT).ι ≫ snd _ _ ≫ fst _ _)
      (Subcomplex.lift ((cylinder NT).ι ≫ snd _ _ ≫ snd _ _)
        (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2))) ≫ c
  obtain ⟨g₀₁, hg₀, hg₁⟩ := exists_desc_sup (cylinder N₀) (cylinder N₁)
    ((cylinder N₀).ι ≫ snd _ _ ≫ fst _ _ ≫ v₀) g₁ fun Δ z h h' => by
      refine Eq.trans ?_ ((hHval Δ (back.app Δ ⟨z.2.1, h'⟩) z.1 z.2.2).2.1
        (Or.inr ((congrArg (· ∈ P.obj Δ) (hjback' ⟨z.2.1, h'⟩)).mpr h))).symm
      exact congrArg (v₀.app Δ) (hjback' ⟨z.2.1, h'⟩).symm
  obtain ⟨g, hg, hgT⟩ := exists_desc_sup (cylinder N₀ ⊔ cylinder N₁) (cylinder NT) g₀₁ gT
    fun Δ z h h' => by
      rcases h with h | h
      · exact (hg₀ Δ z h).trans (hcP Δ (z.1, (z.2.1, ⟨z.2.2, h'⟩)) h).symm
      · refine (hg₁ Δ z h).trans (((hHval Δ _ z.1 z.2.2).1 h').trans ?_)
        exact congrArg (fun y => c.app Δ (z.1, (y, ⟨z.2.2, h'⟩))) (hjback' ⟨z.2.1, h⟩)
  have hle : cylinder (rim (P ⊔ Subcomplex.range j) ⊤ T') ≤
      cylinder N₀ ⊔ cylinder N₁ ⊔ cylinder NT := fun Δ z hz => (mem_rim.1 hz).2.symm
  refine ⟨Subcomplex.homOfLE hle ≫ g, ?_, fun Δ x hx => ?_, fun k hk => ?_⟩
  · refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
    rcases hle _ hz with (h | h) | h
    · exact (congrArg (p.app Δ) ((hg Δ z (Or.inl h)).trans (hg₀ Δ z h))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hv₀ Δ) z.2.1)
    · exact (congrArg (p.app Δ) ((hg Δ z (Or.inr h)).trans (hg₁ Δ z h))).trans
        ((hH.app_eq _).trans (congrArg (v.app Δ) (hjback' ⟨z.2.1, h⟩)))
    · exact (congrArg (p.app Δ) (hgT Δ z h)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcp Δ)
          ((z.1, (z.2.1, ⟨z.2.2, h⟩)) : ((Δ[1] : SSet.{u}) ⊗ (C ⊗ (T' : SSet.{u}))).obj Δ))
  · change g.app Δ ⟨_, hle _ hx⟩ = _ ∧ g.app Δ ⟨_, hle _ hx⟩ = _
    rcases (mem_rim.1 hx).2 with h | h | h
    · rw [hgT Δ ((atTime 0 _).app Δ x) h, hgT Δ ((atTime 1 _).app Δ x) h]
      exact ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ Δ)
        ((x.1, ⟨x.2, h⟩) : (C ⊗ (T' : SSet.{u})).obj Δ), hc₁ Δ x.1 ⟨x.2, h⟩⟩
    · rw [hg Δ ((atTime 0 _).app Δ x) (Or.inl h), hg₀ Δ ((atTime 0 _).app Δ x) h,
        hg Δ ((atTime 1 _).app Δ x) (Or.inl h), hg₀ Δ ((atTime 1 _).app Δ x) h]
      exact ⟨rfl, (hfP Δ x hx h).symm⟩
    · rw [hg Δ ((atTime 0 _).app Δ x) (Or.inr h), hg₁ Δ ((atTime 0 _).app Δ x) h,
        hg Δ ((atTime 1 _).app Δ x) (Or.inr h), hg₁ Δ ((atTime 1 _).app Δ x) h]
      refine ⟨((hHval Δ _ _ x.2).2.1 (Or.inl ((mem_horn_one_iff _ 0).2 fun _ => rfl))).trans
        (congrArg (v₀.app Δ) (hjback' ⟨x.1, h⟩)), ?_⟩
      refine ((hHval Δ _ _ x.2).2.2 ((mem_horn_one_iff _ 1).2 fun _ => rfl)).trans ?_
      exact congrArg (f.app Δ) (Subtype.ext (Prod.ext (hjback' ⟨x.1, h⟩) rfl))
  · obtain ⟨⟨z, s⟩, hz⟩ := k
    change IsCoCartesianEdge p (g.app _ ⟨_, hle _ (Subfunctor.map _ _ hz)⟩)
    rcases (mem_rim.1 hz).2 with h | h | h
    · rw [hgT _ _ (Subfunctor.map _ _ h)]
      exact hcV (z, ⟨s, h⟩) hk
    · rw [hg _ _ (Or.inl (Subfunctor.map _ _ h)), hg₀ _ _ (Subfunctor.map _ _ h)]
      exact isCoCartesianEdge_app_σ hp.1 (fst C T ≫ v₀) (z, s)
    · rw [hg _ _ (Or.inr (Subfunctor.map _ _ h)), hg₁ _ _ (Subfunctor.map _ _ h)]
      refine hH.edge _ ((hM₂ _).2 (Or.inr ⟨back.app _ ⟨z, h⟩, ?_, ?_⟩)) ⟨s, rfl⟩
      · exact σ_naturality_apply back (n := 0) 0 ⟨z, h⟩
      · exact (congrArg (· ∈ V) (hjback' ⟨z, h⟩)).mpr hk

end LanglandsSpectral
