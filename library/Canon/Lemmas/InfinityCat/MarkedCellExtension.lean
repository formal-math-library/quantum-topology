import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension

/-!
# Elementary extendable pairs

A simplicial subset into which a simplicial set is deformed makes an extendable pair with it: the
deformation is lifted by transport from its start. Extendable pairs that meet only in the smaller
member can be attached at once, and a pair that extends over every map to the base gives one on
the product with an interval, relative to its ends.

## Main results

* `InfinityCat.MarkedPair.Extends.of_deformation`.
* `InfinityCat.MarkedPair.Extends.sup_iSup`.
* `InfinityCat.MarkedPair.Extends.prod_interval`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MarkedPair.Extends

variable {X S C : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S}

/-- If a homotopy that preserves `A` runs from a map into `A` to the identity, coCartesian
sections extend from `A`. -/
theorem of_deformation [Quasicategory S] (hp : IsCoCartesianFibration p) (A : C.Subcomplex)
    (H : Δ[1] ⊗ C ⟶ C)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ H = 𝟙 C)
    (h₀ : Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ H) ≤ A)
    (hA : Subcomplex.range (Δ[1] ◁ A.ι ≫ H) ≤ A) :
    Extends p v A ⊤ := by
  rw [extends_iff_isStablyExtendable]
  intro T T' f hf hfM
  let N := A.unionProd T'
  let h : Δ[1] ⊗ (C ⊗ T) ⟶ C ⊗ T := lift (Δ[1] ◁ fst C T ≫ H) (snd _ _ ≫ snd C T)
  let hN : Δ[1] ⊗ (N : SSet.{u}) ⟶ (N : SSet.{u}) :=
    Subcomplex.lift (Δ[1] ◁ N.ι ≫ h) (by
      rintro Δ _ ⟨x, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.2.2 with hx | hx
      · exact Or.inl hx
      · exact Or.inr (hA _ ⟨(x.1, ⟨x.2.1.1, hx⟩), rfl⟩))
  let a : C ⊗ T ⟶ X := Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h)
    (by
      rintro Δ _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (h₀ _ ⟨x.1, rfl⟩))) ≫ f
  obtain ⟨l, hlp, hlN, hl₀, hlE⟩ := hp.exists_transport_of_mono N.ι a (h ≫ fst C T ≫ v)
    (hN ≫ f) (by rw [Category.assoc, hf]; rfl) (by rw [Category.assoc, hf]; rfl) rfl
    (fun q => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hfM _ (Or.inl ⟨Set.mem_univ _, q.1.2, rfl⟩))
  let F : C ⊗ T ⟶ X := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l
  refine ⟨F, ?_, ?_, fun e he => ?_⟩
  · ext Δ x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hlN Δ)
      ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (N : SSet.{u}))).app Δ x)).trans ?_
    exact congrArg (fun w => f.app Δ w)
      (Subtype.ext (Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x.1.1) rfl))
  · rw [Category.assoc, hlp]
    ext Δ x
    exact congrArg (v.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x.1)
  · have hb : IsCoCartesianEdge p
        (l.app _ ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), e)) := by
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e
      have he' : IsCoCartesianEdge p (a.app _ e) := by
        refine hfM _ ?_
        rcases he with ⟨-, t, ht⟩ | he
        · exact Or.inl ⟨Set.mem_univ _, t, ht⟩
        · exact absurd he.1 (Set.notMem_empty _)
      refine (congrArg (IsCoCartesianEdge p) ?_).mp he'
      refine h0.symm.trans (congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl))
      exact const_app_one (A := C ⊗ T) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
    have hv' := isCoCartesianEdge_end_one hp.1 l e (fun i => by
      have h0 := hlE ((C ⊗ T).δ i e)
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h0
      exact h0) hb
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp hv'
    exact (const_app_one (A := C ⊗ T) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm

/-- Extendable pairs with a common smaller member that meet pairwise in it are attached at once. -/
theorem sup_iSup {ι : Type*} {P : C.Subcomplex} {R : ι → C.Subcomplex}
    (h : ∀ i, Extends p v P (P ⊔ R i)) (hR : ∀ i j, i ≠ j → R i ⊓ R j ≤ P) :
    Extends p v P (P ⊔ ⨆ i, R i) := by
  refine ⟨le_sup_left, fun T T' f hf => ?_⟩
  have hle : ∀ i, rim P (P ⊔ R i) T' ≤ rim P (P ⊔ ⨆ i, R i) T' := fun i _ _ hx =>
    ⟨(sup_le_sup_left (le_iSup R i) P) _ hx.1, hx.2⟩
  have hext : ∀ i, ∃ F : (over T (P ⊔ R i) : SSet.{u}) ⟶ X, IsMarkedOver p v F ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (hx : x ∈ (rim P (P ⊔ R i) T').obj Δ),
        F.app Δ ⟨x, hx.1⟩ = f.app Δ ⟨x, hle i _ hx⟩ := fun i => (h i).2 T T' _ (hf.of_le (hle i))
  choose F hF hFf using hext
  -- the given map and the extensions, indexed by `Option ι`
  let W : Option ι → (C ⊗ T).Subcomplex :=
    fun o => o.elim (rim P (P ⊔ ⨆ i, R i) T') fun i => over T (P ⊔ R i)
  let g : ∀ o, (W o : SSet.{u}) ⟶ X := fun o => match o with
    | none => f
    | some i => F i
  have hagree₀ : ∀ (i : ι) (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
      (h₁ : x ∈ (over T (P ⊔ R i)).obj Δ) (h₂ : x ∈ (rim P (P ⊔ ⨆ i, R i) T').obj Δ),
      (F i).app Δ ⟨x, h₁⟩ = f.app Δ ⟨x, h₂⟩ := fun i Δ x h₁ h₂ =>
    hFf i Δ x (mem_rim.2 ⟨h₁, (mem_rim.1 h₂).2⟩)
  obtain ⟨k, hk⟩ := exists_desc_iSup W g fun o o' Δ x ho ho' => by
    rcases o with _ | i <;> rcases o' with _ | j
    · rfl
    · exact (hagree₀ j Δ x ho' ho).symm
    · exact hagree₀ i Δ x ho ho'
    · rcases eq_or_ne i j with rfl | hij
      · rfl
      · have hP : x.1 ∈ P.obj Δ := by
          rcases (ho : x.1 ∈ P.obj Δ ∨ x.1 ∈ (R i).obj Δ) with hx | hx
          · exact hx
          · rcases (ho' : x.1 ∈ P.obj Δ ∨ x.1 ∈ (R j).obj Δ) with hy | hy
            · exact hy
            · exact hR i j hij _ ⟨hx, hy⟩
        have hPx : x ∈ (rim P (P ⊔ ⨆ i, R i) T').obj Δ := mem_rim.2 ⟨Or.inl hP, Or.inr hP⟩
        exact (hagree₀ i Δ x ho hPx).trans (hagree₀ j Δ x ho' hPx).symm
  have hmem : ∀ {Δ} (x : (C ⊗ T).obj Δ), x ∈ (over T (P ⊔ ⨆ i, R i)).obj Δ →
      ∃ o, x ∈ (W o).obj Δ := fun {Δ} x hx => by
    rcases (hx : x.1 ∈ P.obj Δ ∨ x.1 ∈ (⨆ i, R i : C.Subcomplex).obj Δ) with hP | hR'
    · exact ⟨none, mem_rim.2 ⟨Or.inl hP, Or.inr hP⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, x.1 ∈ (R i).obj Δ :=
        Set.mem_iUnion.1 ((Subfunctor.iSup_obj R Δ) ▸ hR')
      exact ⟨some i, Or.inr hi⟩
  have hle' : over T (P ⊔ ⨆ i, R i) ≤ ⨆ o, W o := fun Δ x hx => by
    rw [Subfunctor.iSup_obj]
    exact Set.mem_iUnion.2 (hmem x hx)
  have hval : ∀ (o : Option ι) (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ)
      (hx : x ∈ (over T (P ⊔ ⨆ i, R i)).obj Δ) (ho : x ∈ (W o).obj Δ),
      (Subcomplex.homOfLE hle' ≫ k).app Δ ⟨x, hx⟩ = (g o).app Δ ⟨x, ho⟩ :=
    fun o Δ x _ ho => hk o Δ x ho _
  have hg : ∀ o, IsMarkedOver p v (g o) := fun o => by
    rcases o with _ | i
    · exact hf
    · exact hF i
  refine ⟨Subcomplex.homOfLE hle' ≫ k, ⟨?_, fun e he => ?_⟩, fun Δ x hx => hval none Δ x hx.1 hx⟩
  · ext Δ ⟨x, hx⟩
    obtain ⟨o, ho⟩ := hmem x hx
    exact (congrArg (p.app Δ) (hval o Δ x hx ho)).trans ((hg o).app_eq ⟨x, ho⟩)
  · obtain ⟨o, ho⟩ := hmem e.1 e.2
    exact (congrArg (IsCoCartesianEdge p) (hval o _ e.1 e.2 ho)).mpr ((hg o).edge ⟨e.1, ho⟩ he)

/-- If coCartesian sections extend from `A` over every map to the base, those on the product with
an interval extend from the union of the ends and the product of `A`. -/
theorem prod_interval [Quasicategory S] (hp : IsCoCartesianFibration p) (A : C.Subcomplex)
    (hA : ∀ v : C ⟶ S, Extends p v A ⊤) (g : C ⊗ Δ[1] ⟶ S) :
    Extends p g (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) ⊤ := by
  rw [extends_iff_isStablyExtendable]
  intro T T' f hf hfM
  let M : Set (((C ⊗ T) ⊗ Δ[1]) _⦋1⦌) :=
    markProd (markProd Set.univ (∅ : Set (T _⦋1⦌))) (Set.univ : Set ((Δ[1] : SSet.{u}) _⦋1⦌))
  let φ : (C ⊗ Δ[1]) ⊗ T ⟶ (C ⊗ T) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst C _) (snd _ _)) (fst _ _ ≫ snd C _)
  let ψ : (C ⊗ T) ⊗ Δ[1] ⟶ (C ⊗ Δ[1]) ⊗ T :=
    lift (lift (fst _ _ ≫ fst C T) (snd _ _)) (fst _ _ ≫ snd C T)
  have hext : HasMarkedExtensions p ((A.unionProd ∂Δ[1]).unionProd T')
      {e | φ.app _ e ∈ M} (fst _ T ≫ g) := by
    refine HasMarkedExtensions.of_inverse φ ψ ?_ ?_ ?_ (fun e => Iff.rfl) ?_
      (hasMarkedExtensions_unionProd_boundary hp 0 (A.unionProd T')
        (markProd Set.univ (∅ : Set (T _⦋1⦌))) (ψ ≫ fst _ T ≫ g) fun y => ?_)
    · ext <;> rfl
    · ext <;> rfl
    · ext Δ ⟨⟨c, i⟩, t⟩
      refine (Subcomplex.mem_unionProd_iff (A.unionProd ∂Δ[1]) T' ((c, i), t)).trans ?_
      refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff (A.unionProd T') ∂Δ[1] ((c, t), i)).symm
      refine (or_congr Iff.rfl (Subcomplex.mem_unionProd_iff A ∂Δ[1] (c, i))).trans ?_
      refine Iff.trans ?_ (or_congr Iff.rfl (Subcomplex.mem_unionProd_iff A T' (c, t))).symm
      exact or_left_comm
    · rfl
    · exact (by ext; rfl : lift (𝟙 (C ⊗ T)) (const y) ≫ ψ ≫ fst _ T ≫ g =
        fst C T ≫ lift (𝟙 C) (const y) ≫ g) ▸
          ((extends_iff_isStablyExtendable.1 (hA (lift (𝟙 C) (const y) ≫ g))).unionProd T')
  have hsub : ∀ e : ((C ⊗ Δ[1]) ⊗ T) _⦋1⦌, φ.app _ e ∈ M → ∃ t, e.2 = T.σ 0 t := by
    rintro ⟨⟨c, i⟩, t⟩ (⟨⟨-, h⟩ | h, -⟩ | ⟨-, ⟨b, hb⟩⟩)
    · exact h
    · exact absurd h.1 (Set.notMem_empty _)
    · exact ⟨b.2, congrArg Prod.snd hb⟩
  obtain ⟨F, hFf, hFp, hFM⟩ := hext f hf fun e he =>
    hfM e (Or.inl ⟨Set.mem_univ _, hsub e.1 he⟩)
  refine ⟨F, hFf, hFp, fun e he => ?_⟩
  rcases he with ⟨-, t, ht⟩ | he
  swap
  · exact absurd he.1 (Set.notMem_empty _)
  obtain ⟨⟨c, i⟩, t'⟩ := e
  subst ht
  -- the edge is the composite of one along the interval and one at its target
  let τ : ((C ⊗ Δ[1]) ⊗ T) _⦋2⦌ := ((C.σ 0 c, (Δ[1] : SSet.{u}).σ 1 i), T.σ 1 (T.σ 0 t))
  have h2 : IsCoCartesianEdge p (((C ⊗ Δ[1]) ⊗ T).δ 2 τ |> F.app _) := by
    refine hFM _ (Or.inr ⟨Set.mem_univ _, (C.δ 1 c, t), ?_⟩)
    refine Prod.ext ?_ ?_
    · exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) c
    · exact δ_comp_σ_succ_apply (i := 1) _
  have h0 : IsCoCartesianEdge p (((C ⊗ Δ[1]) ⊗ T).δ 0 τ |> F.app _) := by
    refine hFM _ (Or.inl ⟨Or.inl ⟨Set.mem_univ _, T.δ 0 (T.σ 0 t), ?_⟩, (Δ[1] : SSet.{u}).δ 0 i,
      ?_⟩)
    · exact δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _
    · exact δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl i
  have h := IsCoCartesianEdge.long_of_triangle hp.1 (F.app _ τ)
    ((congrArg (IsCoCartesianEdge p) (δ_naturality_apply F (2 : Fin 3) _)).mp h2)
    ((congrArg (IsCoCartesianEdge p) (δ_naturality_apply F (0 : Fin 3) _)).mp h0)
  replace h := (congrArg (IsCoCartesianEdge p) (δ_naturality_apply F (1 : Fin 3) _)).mpr h
  refine (congrArg (fun w => IsCoCartesianEdge p (F.app _ w))
    (Prod.ext (Prod.ext ?_ ?_) ?_)).mp h
  · exact δ_comp_σ_succ_apply (i := 0) c
  · exact δ_comp_σ_self_apply (i := 1) i
  · exact δ_comp_σ_self_apply (i := 1) _

end InfinityCat.MarkedPair.Extends
