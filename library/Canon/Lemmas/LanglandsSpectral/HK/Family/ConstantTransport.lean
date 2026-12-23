import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# Transports along homotopies that are constant in the base

Let two homotopies over a constant base start at the same map and have, for the second, coCartesian
components.  Transporting the first along the second gives a homotopy from the end of the second
to the end of the first, constant where both are.

## Main results

* `LanglandsSpectral.isCoCartesianEdge_end`: marked edges are carried along transports.
* `LanglandsSpectral.exists_reverse_homotopy`: the reversal.
* `LanglandsSpectral.exists_transport_cylinder`: transport between simplicial subsets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace LanglandsSpectral

variable {X S : SSet.{u}} {p : X ⟶ S} {K : SSet.{u}}

/-- The inclusion at a time. -/
noncomputable abbrev atTime (ε : Fin 2) (K : SSet.{u}) : K ⟶ (Δ[1] : SSet.{u}) ⊗ K :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 K)

/-- The simplices of the interval at one end. -/
theorem mem_horn_one_iff {Δ : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj Δ) (ε : Fin 2) :
    t ∈ (Λ[1, ε] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ ↔
      ∀ k, stdSimplex.asOrderHom t k = ε := by
  rw [mem_horn_iff]
  refine ⟨fun h k => by_contra fun hk => h (Set.eq_univ_of_forall fun i => ?_), fun h he => ?_⟩
  · by_cases hi : i = ε
    · exact Or.inr hi
    · exact Or.inl ⟨k, show stdSimplex.asOrderHom t k = i by omega⟩
  · have hrev : ∀ i : Fin 2, Fin.rev i ≠ i := by decide
    rcases he.ge (Set.mem_univ (Fin.rev ε)) with ⟨k, hk⟩ | h'
    · exact hrev ε (hk.symm.trans (h k))
    · exact hrev ε (Set.mem_singleton_iff.1 h')

/-- A simplex at an end of the interval is the inclusion at that time. -/
theorem eq_atTime_of_mem {Δ : SimplexCategoryᵒᵖ} {z : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ} {ε : Fin 2}
    (h : z.1 ∈ (Λ[1, ε] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ) : (atTime ε K).app Δ z.2 = z :=
  Prod.ext (stdSimplex.ext _ _ fun k => ((mem_horn_one_iff _ ε).1 h k).symm) rfl

/-- A map transported with coCartesian components sends to a coCartesian edge an edge that it
sent to one at the start. -/
theorem isCoCartesianEdge_end [Quasicategory S] (hp : InnerFibration p)
    (l : (Δ[1] : SSet.{u}) ⊗ K ⟶ X)
    (hl : ∀ k, IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)))
    {e : K _⦋1⦌} (h : IsCoCartesianEdge p ((atTime 0 K ≫ l).app _ e)) :
    IsCoCartesianEdge p ((atTime 1 K ≫ l).app _ e) := by
  have h₀ : ∀ ε : Fin 2, (atTime ε K).app _ e =
      ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε), e) := fun ε =>
    Prod.ext (const_app_one (A := K) (stdSimplex.obj₀Equiv.symm ε) e) rfl
  refine (congrArg (fun z => IsCoCartesianEdge p (l.app _ z)) (h₀ 1)).mpr ?_
  exact isCoCartesianEdge_end_one hp l e (fun i => hl _)
    ((congrArg (fun z => IsCoCartesianEdge p (l.app _ z)) (h₀ 0)).mp h)

/-- **Reversal of a homotopy.** For two homotopies over a constant base with the same start, the
second with coCartesian components and both constant on `N`, a homotopy from the end of the
second to the end of the first, constant on `N`, with coCartesian components where the first has
them. -/
theorem exists_reverse_homotopy [Quasicategory S] (hp : IsCoCartesianFibration p)
    (N : K.Subcomplex) (w : K ⟶ S) (a b : (Δ[1] : SSet.{u}) ⊗ K ⟶ X)
    (ha : a ≫ p = snd _ _ ≫ w) (hb : b ≫ p = snd _ _ ≫ w) (h₀ : atTime 0 K ≫ a = atTime 0 K ≫ b)
    (hbE : ∀ k, IsCoCartesianEdge p (b.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)))
    (haN : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ), z.2 ∈ N.obj Δ →
      a.app Δ z = (atTime 0 K ≫ a).app Δ z.2)
    (hbN : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ), z.2 ∈ N.obj Δ →
      b.app Δ z = (atTime 0 K ≫ b).app Δ z.2) :
    ∃ c : (Δ[1] : SSet.{u}) ⊗ K ⟶ X, c ≫ p = snd _ _ ≫ w ∧ atTime 0 K ≫ c = atTime 1 K ≫ b ∧
      atTime 1 K ≫ c = atTime 1 K ≫ a ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ), z.2 ∈ N.obj Δ →
        c.app Δ z = (atTime 0 K ≫ a).app Δ z.2) ∧
      ∀ k, IsCoCartesianEdge p (a.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)) →
        IsCoCartesianEdge p (c.app _ (stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k)) := by
  let K' : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ K
  let R₀ : ((Δ[1] : SSet.{u}) ⊗ K').Subcomplex := Λ[1, 0].preimage (snd _ _ ≫ fst _ _)
  let R₁ : ((Δ[1] : SSet.{u}) ⊗ K').Subcomplex := Λ[1, 1].preimage (snd _ _ ≫ fst _ _)
  let R₂ : ((Δ[1] : SSet.{u}) ⊗ K').Subcomplex := N.preimage (snd _ _ ≫ snd _ _)
  let g₀ : (Δ[1] : SSet.{u}) ⊗ K' ⟶ X := (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ b
  let g₁ : (Δ[1] : SSet.{u}) ⊗ K' ⟶ X := snd _ _ ≫ snd _ _ ≫ atTime 1 K ≫ a
  let g₂ : (Δ[1] : SSet.{u}) ⊗ K' ⟶ X := snd _ _ ≫ snd _ _ ≫ atTime 0 K ≫ a
  obtain ⟨G', hG'₀, hG'₁⟩ := exists_desc_sup R₀ R₁ (R₀.ι ≫ g₀) (R₁.ι ≫ g₁) fun Δ z h h' => by
    exact absurd (((mem_horn_one_iff _ 0).1 h 0).symm.trans ((mem_horn_one_iff _ 1).1 h' 0))
      (by decide)
  obtain ⟨G, hG', hG₂⟩ := exists_desc_sup (R₀ ⊔ R₁) R₂ G' (R₂.ι ≫ g₂) fun Δ z h h' => by
    rcases h with h | h
    · refine (hG'₀ Δ z h).trans ?_
      exact (hbN Δ (z.1, z.2.2) h').trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀.symm Δ) z.2.2)
    · refine (hG'₁ Δ z h).trans ?_
      exact haN Δ _ h'
  let A : K'.Subcomplex :=
    (Λ[1, 0].preimage (fst _ _) ⊔ Λ[1, 1].preimage (fst _ _)) ⊔ N.preimage (snd _ _)
  let g : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ A.ι)
      (fun Δ _ hz => by
        obtain ⟨⟨u, z, hz'⟩, rfl⟩ := hz
        exact hz') ≫ G
  have hg : ∀ (Δ : SimplexCategoryᵒᵖ) (u : (Δ[1] : SSet.{u}).obj Δ) (z : (A : SSet.{u}).obj Δ),
      (z.1.1 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ →
        g.app Δ (u, z) = b.app Δ (u, z.1.2)) ∧
      (z.1.1 ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ →
        g.app Δ (u, z) = (atTime 1 K ≫ a).app Δ z.1.2) ∧
      (z.1.2 ∈ N.obj Δ → g.app Δ (u, z) = (atTime 0 K ≫ a).app Δ z.1.2) := fun Δ u z =>
    ⟨fun h => (hG' Δ (u, z.1) (Or.inl h)).trans (hG'₀ Δ (u, z.1) h),
      fun h => (hG' Δ (u, z.1) (Or.inr h)).trans (hG'₁ Δ (u, z.1) h),
      fun h => hG₂ Δ (u, z.1) h⟩
  obtain ⟨l, hlp, hlA, hl₀, hlE⟩ := hp.exists_transport_of_mono A.ι a (snd _ _ ≫ snd _ _ ≫ w) g
    (by rw [lift_snd_assoc, Category.id_comp, ha])
    (by
      ext Δ ⟨u, z⟩
      change p.app Δ (g.app Δ (u, z)) = w.app Δ z.1.2
      rcases z.2 with (h | h) | h
      · rw [(hg Δ u z).1 h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hb Δ)
          ((u, z.1.2) : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ)
      · rw [(hg Δ u z).2.1 h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ) _
      · rw [(hg Δ u z).2.2 h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ) _)
    (by
      ext Δ z
      change g.app Δ ((atTime 0 (A : SSet.{u})).app Δ z) = a.app Δ z.1
      rcases z.2 with (h | h) | h
      · refine ((hg Δ _ z).1 h).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀.symm Δ) z.1.2).trans ?_
        exact congrArg (a.app Δ) (eq_atTime_of_mem h)
      · exact ((hg Δ _ z).2.1 h).trans (congrArg (a.app Δ) (eq_atTime_of_mem h))
      · exact ((hg Δ _ z).2.2 h).trans (haN Δ z.1 h).symm)
    (fun z => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      rcases z.2 with (h | h) | h
      · rw [(hg _ _ ((A : SSet.{u}).σ 0 z)).1 (Subfunctor.map _ _ h)]
        exact hbE z.1.2
      · rw [(hg _ _ ((A : SSet.{u}).σ 0 z)).2.1 (Subfunctor.map _ _ h)]
        exact isCoCartesianEdge_app_σ hp.1 (atTime 1 K ≫ a) z.1.2
      · rw [(hg _ _ ((A : SSet.{u}).σ 0 z)).2.2 (Subfunctor.map _ _ h)]
        exact isCoCartesianEdge_app_σ hp.1 (atTime 0 K ≫ a) z.1.2)
  have hlA' : ∀ {Δ : SimplexCategoryᵒᵖ} (u : (Δ[1] : SSet.{u}).obj Δ) (z : (A : SSet.{u}).obj Δ),
      l.app Δ (u, z.1) = g.app Δ (u, z) := fun u z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hlA _)
      ((u, z) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj _)
  have hl : ∀ k, IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), K'.σ 0 k)) :=
    fun k => by
      have h := hlE k
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h
      exact h
  refine ⟨atTime 1 K' ≫ l, ?_, ?_, ?_, fun Δ z h => ?_, fun k hk => ?_⟩
  · rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp]
  · ext Δ k
    let z : (A : SSet.{u}).obj Δ :=
      ⟨(atTime 0 K).app Δ k, Or.inl (Or.inl ((mem_horn_one_iff _ 0).2 fun _ => rfl))⟩
    exact (hlA' _ z).trans (((hg Δ _ z).1 ((mem_horn_one_iff _ 0).2 fun _ => rfl)).trans rfl)
  · ext Δ k
    let z : (A : SSet.{u}).obj Δ :=
      ⟨(atTime 1 K).app Δ k, Or.inl (Or.inr ((mem_horn_one_iff _ 1).2 fun _ => rfl))⟩
    exact (hlA' _ z).trans (((hg Δ _ z).2.1 ((mem_horn_one_iff _ 1).2 fun _ => rfl)).trans rfl)
  · exact (hlA' _ ⟨z, Or.inr h⟩).trans ((hg Δ _ ⟨z, Or.inr h⟩).2.2 h)
  · refine isCoCartesianEdge_end hp.1 l hl ?_
    rw [hl₀]
    exact hk

/-- The simplices of the cylinder over a simplicial subset. -/
abbrev cylinder (A : K.Subcomplex) : ((Δ[1] : SSet.{u}) ⊗ K).Subcomplex :=
  A.preimage (snd _ _)

/-- The component of a family on a cylinder at a vertex. -/
noncomputable abbrev cylinderEdge {A : K.Subcomplex} (k : (A : SSet.{u}) _⦋0⦌) :
    (cylinder A : SSet.{u}) _⦋1⦌ :=
  ⟨(stdSimplex.objEquiv.symm (𝟙 _), K.σ 0 k.1), A.map _ k.2⟩

/-- **Transport between simplicial subsets.** A family over a constant base on the cylinder of a
simplicial subset, with coCartesian components and starting at a map defined on a larger one,
extends to the cylinder of the larger one by transport. -/
theorem exists_transport_cylinder [Quasicategory S] (hp : IsCoCartesianFibration p)
    {A Q : K.Subcomplex} (hAQ : A ≤ Q) (w : K ⟶ S) (a : (Q : SSet.{u}) ⟶ X)
    (g : (cylinder A : SSet.{u}) ⟶ X) (ha : a ≫ p = Q.ι ≫ w)
    (hg : g ≫ p = (cylinder A).ι ≫ snd _ _ ≫ w)
    (hg₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (z : K.obj Δ) (h : z ∈ A.obj Δ),
      g.app Δ ⟨(atTime 0 K).app Δ z, h⟩ = a.app Δ ⟨z, hAQ _ h⟩)
    (hgE : ∀ k : (A : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (g.app _ (cylinderEdge k))) :
    ∃ l : (cylinder Q : SSet.{u}) ⟶ X, l ≫ p = (cylinder Q).ι ≫ snd _ _ ≫ w ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ K).obj Δ) (h : z.2 ∈ A.obj Δ),
        l.app Δ ⟨z, hAQ _ h⟩ = g.app Δ ⟨z, h⟩) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (z : K.obj Δ) (h : z ∈ Q.obj Δ),
        l.app Δ ⟨(atTime 0 K).app Δ z, h⟩ = a.app Δ ⟨z, h⟩) ∧
      (∀ k : (Q : SSet.{u}) _⦋0⦌, IsCoCartesianEdge p (l.app _ (cylinderEdge k))) ∧
      ∀ e : (Q : SSet.{u}) _⦋1⦌, IsCoCartesianEdge p (a.app _ e) →
        IsCoCartesianEdge p (l.app _ ⟨(atTime 1 K).app _ e.1, e.2⟩) := by
  let toA : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ (cylinder A : SSet.{u}) :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ A.ι) (fun Δ _ hz => by
      obtain ⟨⟨t, z, hz'⟩, rfl⟩ := hz
      exact hz')
  let ofQ : (cylinder Q : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Q : SSet.{u}) :=
    lift ((cylinder Q).ι ≫ fst _ _)
      (Subcomplex.lift ((cylinder Q).ι ≫ snd _ _) (fun Δ _ hz => by
        obtain ⟨z, rfl⟩ := hz
        exact z.2))
  obtain ⟨l, hlp, hlA, hl₀, hlE⟩ := hp.exists_transport_of_mono (Subcomplex.homOfLE hAQ) a
    (snd _ _ ≫ Q.ι ≫ w) (toA ≫ g) (by rw [lift_snd_assoc, Category.id_comp, ha])
    (by rw [Category.assoc, hg]; rfl) (by ext Δ z; exact hg₀ Δ z.1 z.2)
    (fun k => by
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
      exact hgE k)
  have hl : ∀ k, IsCoCartesianEdge p
      (l.app _ (stdSimplex.objEquiv.symm (𝟙 _), (Q : SSet.{u}).σ 0 k)) := fun k => by
    have h := hlE k
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h
    exact h
  refine ⟨ofQ ≫ l, by rw [Category.assoc, hlp]; rfl, fun Δ z h => ?_, fun Δ z h => ?_, hl,
    fun e he => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hlA Δ)
      ((z.1, ⟨z.2, h⟩) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj Δ)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ Δ) ⟨z, h⟩
  · exact isCoCartesianEdge_end hp.1 l hl (e := e) (by rw [hl₀]; exact he)

end LanglandsSpectral
