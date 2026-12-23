import Canon.Lemmas.InfinityCat.MarkedFamilies
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Families with a prescribed part

Let `q : X ⟶ B` be a coCartesian fibration over a quasicategory, `g : K ⊗ D ⟶ B` a map, `A` a
simplicial subset of `K` and `φ : A ⊗ D ⟶ X` a map over `g` that sends the edges of `D`, at each
vertex of `A`, to coCartesian edges.  The simplicial set over `D` whose simplices over `σ` are the
maps from `K ⊗ Δ[n]` to `X` over `g` along `σ` that agree with `φ` on `A` and send every edge of
`Δ[n]`, at each vertex of `K`, to a coCartesian edge is a left fibration.  So is its part on a set
of vertices that is closed under edges.

See more: Lurie, *Higher topos theory*, Propositions 3.1.2.1 and 3.1.3.3.

## Main definitions and results

* `InfinityCat.relativeFamilies`: the simplicial set over `D`.
* `InfinityCat.exists_hom_relativeFamilies`, `InfinityCat.relativeFamilies_hom_ext`: maps into it.
* `InfinityCat.leftFibrations_relativeFamiliesProj`: it is a left fibration over `D`.
* `InfinityCat.leftFibrations_fullSubcomplex_comp`: parts closed under edges are left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K D X B L : SSet.{u}} {q : X ⟶ B} {g : K ⊗ D ⟶ B} {A : K.Subcomplex}
  {φ : (A : SSet.{u}) ⊗ D ⟶ X}

/-- The simplices over `D` of families on `K` over `g` with the prescribed part `φ` on `A`, all of
whose edges are families of coCartesian edges. -/
noncomputable def relativeFamilies (q : X ⟶ B) (g : K ⊗ D ⟶ B) (A : K.Subcomplex)
    (φ : (A : SSet.{u}) ⊗ D ⟶ X) : ((ihom K).obj X ⊗ D).Subcomplex :=
  Subfunctor.equalizer
    (((markedHom q (∅ : Set (K _⦋1⦌))).preimage (fst _ D)).ι ≫
      fst _ _ ≫ lift ((ihom K).map q) ((MonoidalClosed.pre A.ι).app X))
    (((markedHom q (∅ : Set (K _⦋1⦌))).preimage (fst _ D)).ι ≫
      snd _ _ ≫ lift (MonoidalClosed.curry g) (MonoidalClosed.curry φ))

/-- The projection of the families to `D`. -/
noncomputable abbrev relativeFamiliesProj (q : X ⟶ B) (g : K ⊗ D ⟶ B) (A : K.Subcomplex)
    (φ : (A : SSet.{u}) ⊗ D ⟶ X) : (relativeFamilies q g A φ : SSet.{u}) ⟶ D :=
  (relativeFamilies q g A φ).ι ≫ snd _ _

/-- The family of a map to the families. -/
noncomputable abbrev relativeFamiliesMap (h : L ⟶ (relativeFamilies q g A φ : SSet.{u})) :
    K ⊗ L ⟶ X :=
  MonoidalClosed.uncurry (h ≫ (relativeFamilies q g A φ).ι ≫ fst _ _)

/-- The families lie over `g` and have the prescribed part. -/
theorem relativeFamilies_condition :
    (relativeFamilies q g A φ).ι ≫ fst _ _ ≫
        lift ((ihom K).map q) ((MonoidalClosed.pre A.ι).app X) =
      relativeFamiliesProj q g A φ ≫ lift (MonoidalClosed.curry g) (MonoidalClosed.curry φ) :=
  Subfunctor.equalizer.condition
    (((markedHom q (∅ : Set (K _⦋1⦌))).preimage (fst _ D)).ι ≫
      fst _ _ ≫ lift ((ihom K).map q) ((MonoidalClosed.pre A.ι).app X))
    (((markedHom q (∅ : Set (K _⦋1⦌))).preimage (fst _ D)).ι ≫
      snd _ _ ≫ lift (MonoidalClosed.curry g) (MonoidalClosed.curry φ))

/-- The family of a map to the families lies over `g`. -/
theorem relativeFamiliesMap_comp (h : L ⟶ (relativeFamilies q g A φ : SSet.{u})) :
    relativeFamiliesMap h ≫ q = K ◁ (h ≫ relativeFamiliesProj q g A φ) ≫ g := by
  have hh := h ≫= relativeFamilies_condition (q := q) (g := g) (A := A) (φ := φ) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at hh
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc, hh,
    ← Category.assoc h, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc]

/-- The family of a map to the families has the prescribed part. -/
theorem whiskerRight_comp_relativeFamiliesMap
    (h : L ⟶ (relativeFamilies q g A φ : SSet.{u})) :
    A.ι ▷ L ≫ relativeFamiliesMap h =
      (A : SSet.{u}) ◁ (h ≫ relativeFamiliesProj q g A φ) ≫ φ := by
  have hh := h ≫= relativeFamilies_condition (q := q) (g := g) (A := A) (φ := φ) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at hh
  rw [← MonoidalClosed.uncurry_pre_app, Category.assoc, Category.assoc, hh,
    ← Category.assoc h, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, Category.assoc]

/-- The family of a map to the families sends every edge of the domain, at each vertex of `K`, to a
coCartesian edge. -/
theorem isCoCartesianEdge_relativeFamiliesMap (h : L ⟶ (relativeFamilies q g A φ : SSet.{u}))
    (c : K _⦋0⦌) (e : L _⦋1⦌) :
    IsCoCartesianEdge q ((relativeFamiliesMap h).app _ (K.σ 0 c, e)) :=
  (range_le_markedHom_iff q (∅ : Set (K _⦋1⦌)) _).1
    (by
      rintro Δ _ ⟨x, rfl⟩
      obtain ⟨hx, -⟩ := (h.app Δ x).2
      exact hx) (K.σ 0 c, e) (Or.inr ⟨Set.mem_univ _, c, rfl⟩)

/-- A family over `g` with the prescribed part and coCartesian transition maps is a map to the
families. -/
theorem exists_hom_relativeFamilies (F : K ⊗ L ⟶ X) (c : L ⟶ D) (hF : F ≫ q = K ◁ c ≫ g)
    (hA : A.ι ▷ L ≫ F = (A : SSet.{u}) ◁ c ≫ φ)
    (hM : ∀ (z : K _⦋0⦌) (e : L _⦋1⦌), IsCoCartesianEdge q (F.app _ (K.σ 0 z, e))) :
    ∃ h : L ⟶ (relativeFamilies q g A φ : SSet.{u}),
      relativeFamiliesMap h = F ∧ h ≫ relativeFamiliesProj q g A φ = c := by
  have hc : MonoidalClosed.curry F ≫ (ihom K).map q = c ≫ MonoidalClosed.curry g := by
    rw [← MonoidalClosed.curry_natural_right, hF, ← MonoidalClosed.curry_natural_left]
  have hp : MonoidalClosed.curry F ≫ (MonoidalClosed.pre A.ι).app X =
      c ≫ MonoidalClosed.curry φ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, hA,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hm := (range_le_markedHom_iff q (∅ : Set (K _⦋1⦌)) (MonoidalClosed.curry F)).2 (by
    rintro ⟨t, e⟩ (h | ⟨-, b, rfl⟩)
    · exact absurd h.1 (Set.notMem_empty _)
    · rw [MonoidalClosed.uncurry_curry]
      exact hM b e)
  let M := (markedHom q (∅ : Set (K _⦋1⦌))).preimage (fst ((ihom K).obj X) D)
  let G : L ⟶ M.toFunctor := Subfunctor.lift (lift (MonoidalClosed.curry F) c) (by
    rintro Δ _ ⟨x, rfl⟩
    exact hm _ ⟨x, rfl⟩)
  have hG₁ : G ≫ M.ι ≫ fst _ _ = MonoidalClosed.curry F := lift_fst (MonoidalClosed.curry F) c
  have hG₂ : G ≫ M.ι ≫ snd _ _ = c := lift_snd (MonoidalClosed.curry F) c
  refine ⟨Subfunctor.equalizer.lift _ _ G ?_, ?_, ?_⟩
  · change G ≫ M.ι ≫ fst _ _ ≫ _ = G ≫ M.ι ≫ snd _ _ ≫ _
    rw [reassoc_of% hG₁, reassoc_of% hG₂, comp_lift, comp_lift, hc, hp]
  · exact (congrArg MonoidalClosed.uncurry hG₁).trans (MonoidalClosed.uncurry_curry _)
  · exact hG₂

/-- Maps to the families are determined by their families and their projections. -/
theorem relativeFamilies_hom_ext {h h' : L ⟶ (relativeFamilies q g A φ : SSet.{u})}
    (e₁ : relativeFamiliesMap h = relativeFamiliesMap h')
    (e₂ : h ≫ relativeFamiliesProj q g A φ = h' ≫ relativeFamiliesProj q g A φ) : h = h' := by
  rw [← cancel_mono (relativeFamilies q g A φ).ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact MonoidalClosed.uncurry_injective e₁
  · rw [Category.assoc, Category.assoc]
    exact e₂

/-- The family of a composite. -/
theorem relativeFamiliesMap_whiskerLeft {L' : SSet.{u}} (a : L' ⟶ L)
    (h : L ⟶ (relativeFamilies q g A φ : SSet.{u})) :
    relativeFamiliesMap (a ≫ h) = K ◁ a ≫ relativeFamiliesMap h := by
  rw [relativeFamiliesMap, Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- A family of horns whose initial edges are coCartesian has a family of fillers that extends given
fillers on a simplicial subset. -/
theorem IsCoCartesianFibration.exists_relative_family_horn_filler {P X S : SSet.{u}}
    [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q) {n : ℕ} (A : P.Subcomplex)
    (σ₀ : (A.unionProd (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
    (τ : P ⊗ Δ[n + 2] ⟶ S) (hσ₀ : σ₀ ≫ q = (A.unionProd Λ[n + 2, 0]).ι ≫ τ)
    (hedge : ∀ k : P _⦋0⦌, IsCoCartesianEdge q (σ₀.app _ ⟨(P.σ 0 k, (hornInitialEdge n).1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hornInitialEdge n).2)⟩)) :
    ∃ σ : P ⊗ Δ[n + 2] ⟶ X, (A.unionProd Λ[n + 2, 0]).ι ≫ σ = σ₀ ∧ σ ≫ q = τ := by
  have := hq.1
  let U := A.unionProd (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let r : Δ[1] ⊗ (P ⊗ Δ[n + 2]) ⟶ P ⊗ Δ[n + 2] :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ initialRetraction n)
  let r₀ : P ⊗ Δ[n + 2] ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (lift (SSet.const z) (𝟙 _) ≫ r) (by
      rintro d _ ⟨⟨k, y⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (initialRetraction_zero_mem_horn n _ (fun _ => rfl) y)))
  let R : Δ[1] ⊗ (U : SSet.{u}) ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ U.ι ≫ r) (by
      rintro d _ ⟨⟨t, x⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        (((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).imp_left (initialRetraction_mem_horn n t)))
  have hτ : ∀ d (x : (U : SSet.{u}).obj d), q.app d (σ₀.app d x) = τ.app d x.1 := fun d x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ d) x
  obtain ⟨l, hlq, hli, -, -⟩ := hq.exists_transport_of_mono U.ι (r₀ ≫ σ₀) (r ≫ τ) (R ≫ σ₀)
    (by ext d x; exact (hτ d (r₀.app d x)).symm)
    (by ext d x; exact hτ d (R.app d x))
    (by ext d x; rfl)
    (fun a => by
      have key : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (U : SSet.{u})) a) ≫ R ≫ σ₀) =
          σ₀.app _ (R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (U : SSet.{u}).σ 0 a)) :=
        congrArg (fun w => σ₀.app _ (R.app _ (_, w)))
          (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (U : SSet.{u}).map r.op a) (Subsingleton.elim _ _))
      rw [key]
      by_cases h1 : stdSimplex.asOrderHom a.1.2 0 = 1
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (U : SSet.{u}).σ 0 a) =
            ⟨(P.σ 0 a.1.1, (hornInitialEdge n).1),
              (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hornInitialEdge n).2)⟩ := by
          refine Subtype.ext (Prod.ext rfl (CoCartesianCancel.edge_ext ?_ ?_)) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans ?_
          · exact if_pos ⟨rfl, h1⟩
          · exact (if_neg fun h => (show (1 : Fin 2) ≠ 0 by decide) h.1).trans h1
        rw [e]
        exact hedge a.1.1
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (U : SSet.{u}).σ 0 a) =
            (U : SSet.{u}).σ 0 a := by
          refine Subtype.ext (Prod.ext rfl (CoCartesianCancel.edge_ext ?_ ?_)) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun h => h1 h.2)
        rw [e]
        exact (σ_naturality_apply σ₀ 0 a).symm ▸ isCoCartesianEdge_σ hq.1 _)
  let γ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun j => if j = 0 then 0 else 1, fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.trans hb.le) (Fin.zero_le _)) ha
      · exact le_rfl⟩)
  have hs : ∀ d (y : (Δ[n + 2] : SSet.{u}).obj d),
      (initialRetraction n).app d (γ.app d y, y) = y := fun d y =>
    stdSimplex.ext _ _ fun m => by
      change stdSimplex.asOrderHom _ m = stdSimplex.asOrderHom y m
      refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun ⟨h₁, h₂⟩ => ?_)
      have h : stdSimplex.asOrderHom (γ.app d y) m =
          if stdSimplex.asOrderHom y m = 0 then 0 else 1 := rfl
      rw [h, h₂, if_neg (by simp)] at h₁
      simp [Fin.ext_iff] at h₁
  refine ⟨lift (snd _ _ ≫ γ) (𝟙 _) ≫ l, ?_, ?_⟩
  · ext d x
    refine (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ X => φ.app d (γ.app d x.1.2, x)) hli).trans ?_
    exact congrArg (σ₀.app d) (Subtype.ext (Prod.ext rfl (hs d x.1.2)))
  · rw [Category.assoc, hlq]
    ext d ⟨k, y⟩
    exact congrArg (fun w => τ.app d (k, w)) (hs d y)

/-- **Families with a prescribed part form a left fibration over `D`.** -/
theorem leftFibrations_relativeFamiliesProj [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hφ : φ ≫ q = A.ι ▷ D ≫ g)
    (hφM : ∀ (a : (A : SSet.{u}) _⦋0⦌) (e : D _⦋1⦌),
      IsCoCartesianEdge q (φ.app _ ((A : SSet.{u}).σ 0 a, e))) :
    leftFibrations (relativeFamiliesProj q g A φ) := by
  suffices key : ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
      HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
        (relativeFamiliesProj q g A φ) by
    rintro _ _ _ ⟨i, hi⟩
    exact key _ i hi
  intro n i hi
  refine ⟨fun {a b} w => ?_⟩
  have := hq.1
  let Λ := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  let U := A.unionProd Λ
  -- the family given on the horn and on `A`
  let F₀ : (U : SSet.{u}) ⟶ X := (Subcomplex.unionProd.isPushout A Λ).desc
    (relativeFamiliesMap a) ((A : SSet.{u}) ◁ b ≫ φ) (by
      rw [whiskerRight_comp_relativeFamiliesMap, w.w, MonoidalCategory.whiskerLeft_comp_assoc])
  have hF₁ : Subcomplex.unionProd.ι₁ A Λ ≫ F₀ = relativeFamiliesMap a := IsPushout.inl_desc _ _ _ _
  have hF₂ : Subcomplex.unionProd.ι₂ A Λ ≫ F₀ = (A : SSet.{u}) ◁ b ≫ φ :=
    IsPushout.inr_desc _ _ _ _
  have hF₀ : F₀ ≫ q = U.ι ≫ K ◁ b ≫ g := by
    refine (Subcomplex.unionProd.isPushout A Λ).hom_ext ?_ ?_
    · rw [reassoc_of% hF₁, relativeFamiliesMap_comp, w.w, Subcomplex.unionProd.ι₁_ι_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc]
    · rw [reassoc_of% hF₂, hφ, Subcomplex.unionProd.ι₂_ι_assoc, whisker_exchange_assoc]
  have hF₀M : ∀ (c : K _⦋0⦌) (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌) (he : (K.σ 0 c, e) ∈ U.obj _),
      IsCoCartesianEdge q (F₀.app _ ⟨(K.σ 0 c, e), he⟩) := fun c e he => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 he with he' | hc
    · exact (congrArg (fun ψ : K ⊗ (Λ : SSet.{u}) ⟶ X => IsCoCartesianEdge q
        (ψ.app _ (K.σ 0 c, ⟨e, he'⟩))) hF₁).mpr (isCoCartesianEdge_relativeFamiliesMap a c _)
    · have hc' : c ∈ A.obj _ := by
        have h := A.map (SimplexCategory.δ (0 : Fin 2)).op hc
        exact (δ_comp_σ_self_apply (S := K) 0 c).symm ▸ h
      exact (congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[n + 1] ⟶ X => IsCoCartesianEdge q
        (ψ.app _ (⟨K.σ 0 c, hc⟩, e))) hF₂).mpr (hφM ⟨c, hc'⟩ (b.app _ e))
  suffices h : ∃ F : K ⊗ Δ[n + 1] ⟶ X, U.ι ≫ F = F₀ ∧ F ≫ q = K ◁ b ≫ g ∧
      ∀ (c : K _⦋0⦌) (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌),
        IsCoCartesianEdge q (F.app _ (K.σ 0 c, e)) by
    obtain ⟨F, hF, hFq, hFM⟩ := h
    obtain ⟨l, hl, hlp⟩ := exists_hom_relativeFamilies (A := A) (φ := φ) F b hFq (by
      rw [← hF₂, ← hF, Subcomplex.unionProd.ι₂_ι_assoc]) hFM
    refine ⟨⟨⟨l, relativeFamilies_hom_ext ?_ ?_, hlp⟩⟩⟩
    · rw [relativeFamiliesMap_whiskerLeft, hl, ← hF₁, ← hF, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [Category.assoc, hlp, w.w]
  rcases n with _ | n
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hz : Λ = Subcomplex.ofSimplex z := by
      refine le_antisymm (fun d y hy => ?_)
        ((Subcomplex.ofSimplex_le_iff _ _).2 hornZeroVertex.2)
      exact (congrArg (· ∈ (Subcomplex.ofSimplex z).obj d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app horn_one_zero_ι d) ⟨y, hy⟩)).mpr
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
    have hU : U = A.unionProd (Subcomplex.ofSimplex z) := congrArg A.unionProd hz
    obtain ⟨F, hF, hFq, hFM⟩ := exists_transport_from_vertex_zero hq 1 A ∅ (K ◁ b ≫ g)
      (Subcomplex.homOfLE hU.ge ≫ F₀) (by rw [Category.assoc, hF₀]; rfl) (by
        rintro ⟨⟨x, e⟩, he⟩ (h | ⟨-, c, rfl⟩)
        · exact absurd h.1 (Set.notMem_empty _)
        · exact hF₀M c e _)
    refine ⟨F, ?_, hFq, fun c e => hFM _ (Or.inr ⟨Set.mem_univ _, c, rfl⟩)⟩
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨x.1, hU.le d x.2⟩
  · obtain ⟨F, hF, hFq⟩ : ∃ F : K ⊗ Δ[n + 2] ⟶ X, U.ι ≫ F = F₀ ∧ F ≫ q = K ◁ b ≫ g := by
      rcases eq_or_ne i 0 with rfl | h0
      · exact hq.exists_relative_family_horn_filler A F₀ _ hF₀ fun k => hF₀M k _ _
      · have hh : HasLiftingProperty U.ι q := innerAnodyneExtensions_unionProd_ι A Λ
          (innerAnodyneExtensions.horn_ι (Fin.pos_iff_ne_zero.2 h0) hi) _ hq.1.mem
        have sq : CommSq F₀ U.ι q (K ◁ b ≫ g) := ⟨hF₀⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    refine ⟨F, hF, hFq, fun c e => ?_⟩
    have hψ : ∀ e, (lift (SSet.const c) (𝟙 Δ[n + 2]) ≫ F).app _ e = F.app _ (K.σ 0 c, e) :=
      fun e => congrArg (fun w => F.app _ (w, e)) (const_app_one (A := Δ[n + 2]) c e)
    rw [← hψ]
    refine isCoCartesianEdge_of_horn hq.1 hi _ (fun e he => ?_) e
    rw [hψ]
    exact (congrArg (fun ψ : (U : SSet.{u}) ⟶ X => IsCoCartesianEdge q (ψ.app _ ⟨(K.σ 0 c, e),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl he)⟩)) hF).mpr (hF₀M c e _)

/-- **The part of a left fibration on vertices closed under edges is a left fibration.** -/
theorem leftFibrations_fullSubcomplex_comp {E : SSet.{u}} {p : E ⟶ D} (hp : leftFibrations p)
    {P : Set (E _⦋0⦌)} (hP : ∀ {x y : E _⦋0⦌}, Edge x y → x ∈ P → y ∈ P) :
    leftFibrations ((fullSubcomplex E P).ι ≫ p) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι P fun _ _ => hP) hp

end InfinityCat
