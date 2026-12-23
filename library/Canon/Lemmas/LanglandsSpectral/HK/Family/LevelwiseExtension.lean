import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.ExtendsFixing

/-!
# Extension along a homotopy, by levels

Let the simplices of `C` have their first vertices in one of two parts `L₁`, `L₂`, those starting
in `L₂` lying in it.  A homotopy over a constant base from a section `v₀` to a marked section on a
part, with coCartesian components over `L₁`, extends to a marked section everywhere: by transport
over `L₁`, by an extension property over `L₂`, and by lifting on the remaining simplices.

## Main results

* `LanglandsSpectral.exists_homotopy_last`: the homotopy over `L₂`.
* `LanglandsSpectral.exists_extension_of_homotopy`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {X S C T : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S} {v₀ : C ⟶ X} {M : Set (C _⦋1⦌)}
  {P L₁ L₂ : C.Subcomplex} {T' : T.Subcomplex}
  (hv₀ : v₀ ≫ p = v) (hv₀M : ∀ e ∈ M, IsCoCartesianEdge p (v₀.app _ e))
  (hL₂ : ExtendsFixing p v M (SSet.Subcomplex.isInitialBot.to X) (P ⊓ L₂) L₂)
  {f : (rim P ⊤ T' : SSet.{u}) ⟶ X} (hf : IsMarkedSection p v M f)
  {g : (cylinder (rim P ⊤ T') : SSet.{u}) ⟶ X}
  (hgp : g ≫ p = (cylinder _).ι ≫ snd _ _ ≫ fst _ _ ≫ v)
  (hg : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (h : x ∈ (rim P ⊤ T').obj Δ),
    g.app Δ ⟨(atTime 0 _).app Δ x, h⟩ = v₀.app Δ x.1 ∧
      g.app Δ ⟨(atTime 1 _).app Δ x, h⟩ = f.app Δ ⟨x, h⟩)

include hv₀ hv₀M hL₂ hf hgp hg in
/-- The homotopy over the second part: from `v₀`, agreeing with the given one and marked at its
end. -/
theorem exists_homotopy_last :
    ∃ g₂ : (cylinder (over T L₂) : SSet.{u}) ⟶ X,
      g₂ ≫ p = (cylinder _).ι ≫ snd _ _ ≫ fst _ _ ≫ v ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (h : x ∈ (over T L₂).obj Δ),
        g₂.app Δ ⟨(atTime 0 _).app Δ x, h⟩ = v₀.app Δ x.1) ∧
      (∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ (C ⊗ T)).obj Δ)
        (h : z.2 ∈ (over T L₂).obj Δ) (h' : z.2 ∈ (rim P ⊤ T').obj Δ),
        g₂.app Δ ⟨z, h⟩ = g.app Δ ⟨z, h'⟩) ∧
      ∀ e : (over T L₂ : SSet.{u}) _⦋1⦌, e.1.1 ∈ M → (∃ t, e.1.2 = T.σ 0 t) →
        IsCoCartesianEdge p (g₂.app _ ⟨(atTime 1 _).app _ e.1, e.2⟩) := by
  let U := (Δ[1] : SSet.{u}) ⊗ T
  let U' : U.Subcomplex := Λ[1, 0].preimage (fst _ _) ⊔ T'.preimage (snd _ _)
  let sw : C ⊗ U ⟶ (Δ[1] : SSet.{u}) ⊗ (C ⊗ T) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let R₀ : (C ⊗ U).Subcomplex := (cylinder (rim P ⊤ T')).preimage sw
  let R₁ : (C ⊗ U).Subcomplex := Λ[1, 0].preimage (sw ≫ fst _ _)
  obtain ⟨g', hg'₀, hg'₁⟩ := exists_desc_sup R₀ R₁
    (Subcomplex.lift (R₀.ι ≫ sw) (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2) ≫ g)
    (R₁.ι ≫ fst _ _ ≫ v₀) fun Δ z h h' => by
      refine Eq.trans ?_ (hg Δ (z.1, z.2.2) h).1
      exact congrArg (g.app Δ) (Subtype.ext (eq_atTime_of_mem (z := sw.app Δ z) h').symm)
  have hR : rim (P ⊓ L₂) L₂ U' ≤ R₀ ⊔ R₁ := fun Δ z hz => by
    rcases (mem_rim.1 hz).2 with (h | h) | h
    · exact Or.inr h
    · exact Or.inl (mem_rim.2 ⟨trivial, Or.inl h⟩)
    · exact Or.inl (mem_rim.2 ⟨trivial, Or.inr h.1⟩)
  obtain ⟨G, hG, hGf⟩ := hL₂.extend U U' (Subcomplex.homOfLE hR ≫ g') ⟨by
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
      rcases hR _ hz with h | h
      · exact (congrArg (p.app Δ) (hg'₀ Δ z h)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hgp Δ) ⟨sw.app Δ z, h⟩)
      · exact (congrArg (p.app Δ) (hg'₁ Δ z h)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hv₀ Δ) z.1),
    fun z hM ht => by
      obtain ⟨⟨y, t, s⟩, hz⟩ := z
      obtain ⟨⟨t₀, s₀⟩, hts⟩ := ht
      obtain rfl : t = (Δ[1] : SSet.{u}).σ 0 t₀ := congrArg Prod.fst hts
      obtain rfl : s = T.σ 0 s₀ := congrArg Prod.snd hts
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t₀
      change IsCoCartesianEdge p (g'.app _ ⟨_, hR _ hz⟩)
      by_cases h0 : ε = 0
      · have hε : (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε) ∈
            (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj _ :=
          (mem_horn_one_iff _ 0).2 fun _ => h0
        have hz₁ : (y, ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε), T.σ 0 s₀)) ∈
            R₁.obj (op ⦋1⦌) := hε
        exact (congrArg (IsCoCartesianEdge p) (hg'₁ _ _ hz₁)).mpr (hv₀M _ hM)
      · obtain rfl : ε = 1 := (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ h0
        rcases hR _ hz with h | h
        · rw [hg'₀ _ _ h]
          refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hf.edge ⟨(y, T.σ 0 s₀), h⟩ hM ⟨s₀, rfl⟩)
          refine Eq.trans ?_ (hg _ (y, T.σ 0 s₀) h).2
          exact congrArg (g.app _) (Subtype.ext
            (Prod.ext (stdSimplex.ext _ _ fun _ => rfl) rfl))
        · exact absurd ((mem_horn_one_iff _ 0).1 h 0) (show ¬ ((1 : Fin 2) = 0) by decide)⟩
    fun _ _ h₀ => h₀.elim
  refine ⟨Subcomplex.lift (lift ((cylinder _).ι ≫ snd _ _ ≫ fst _ _)
      (lift ((cylinder _).ι ≫ fst _ _) ((cylinder _).ι ≫ snd _ _ ≫ snd _ _)))
      (fun Δ _ hz => by obtain ⟨z, rfl⟩ := hz; exact z.2) ≫ G,
    ?_, fun Δ x h => ?_, fun Δ z h h' => ?_, fun e hM he => ?_⟩
  · rw [Category.assoc, hG.comp]
    rfl
  · have h0 : ((atTime 0 (C ⊗ T)).app Δ x).1 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ :=
      (mem_horn_one_iff _ 0).2 fun _ => rfl
    have hm : (x.1, (((atTime 0 (C ⊗ T)).app Δ x).1, x.2)) ∈ (rim (P ⊓ L₂) L₂ U').obj Δ :=
      mem_rim.2 ⟨h, Or.inl (Or.inl h0)⟩
    exact (hGf Δ _ hm).trans (hg'₁ Δ _ h0)
  · have hm : (z.2.1, (z.1, z.2.2)) ∈ (rim (P ⊓ L₂) L₂ U').obj Δ :=
      mem_rim.2 ⟨h, (mem_rim.1 h').2.imp Or.inr fun hP => ⟨hP, h⟩⟩
    exact (hGf Δ _ hm).trans (hg'₀ Δ (z.2.1, (z.1, z.2.2)) h')
  · obtain ⟨s₀, hs⟩ := he
    exact hG.edge _ hM ⟨(stdSimplex.obj₀Equiv.symm 1, s₀),
      Prod.ext (stdSimplex.ext _ _ fun _ => rfl) hs⟩

variable [Quasicategory S] (hp : IsCoCartesianFibration p)
  (hgE : ∀ k : (rim P ⊤ T' : SSet.{u}) _⦋0⦌, k.1.1 ∈ L₁.obj (op ⦋0⦌) →
    IsCoCartesianEdge p (g.app _ (cylinderEdge k)))
  (hvert : ∀ y : C _⦋0⦌, y ∈ L₁.obj (op ⦋0⦌) ∨ y ∈ L₂.obj (op ⦋0⦌))
  (hdisj : L₁ ⊓ L₂ = ⊥)
  (hfirst : ∀ (n : ℕ) (b : C _⦋n⦌),
    C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op b ∈ L₂.obj (op ⦋0⦌) → b ∈ L₂.obj (op ⦋n⦌))
  (hM : ∀ e ∈ M, e ∈ L₁.obj (op ⦋1⦌) ∨ e ∈ L₂.obj (op ⦋1⦌))

include hv₀ hv₀M hL₂ hf hgp hg hp hgE hvert hdisj hfirst hM in
/-- **The extension.** -/
theorem exists_extension_of_homotopy :
    ∃ F : (over T (⊤ : C.Subcomplex) : SSet.{u}) ⟶ X, IsMarkedSection p v M F ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (C ⊗ T).obj Δ) (h : x ∈ (rim P ⊤ T').obj Δ),
        F.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩ := by
  obtain ⟨g₂, hg₂p, hg₂₀, hg₂g, hg₂M⟩ := exists_homotopy_last hv₀ hv₀M hL₂ hf hgp hg
  let N := rim P ⊤ T'
  let Q₁ : (C ⊗ T).Subcomplex := over T L₁
  let incl : (cylinder (N ⊓ Q₁) : SSet.{u}) ⟶ (cylinder N : SSet.{u}) :=
    Subcomplex.homOfLE fun _ _ h => h.1
  obtain ⟨l₁, hl₁p, hl₁g, hl₁₀, hl₁E, hl₁M⟩ := exists_transport_cylinder hp
    (inf_le_right : N ⊓ Q₁ ≤ Q₁) (fst C T ≫ v) (Q₁.ι ≫ fst _ _ ≫ v₀) (incl ≫ g)
    (by rw [Category.assoc, Category.assoc, hv₀])
    (by rw [Category.assoc, hgp]; rfl)
    (fun Δ z h => (hg Δ z h.1).1)
    (fun k => hgE ⟨k.1, k.2.1⟩ k.2.2)
  have hne : ∀ {Δ : SimplexCategoryᵒᵖ} {y : C.obj Δ}, y ∈ L₁.obj Δ → y ∈ L₂.obj Δ → False :=
    fun {Δ y} h₁ h₂ => Set.notMem_empty y
      ((congrArg (fun A : C.Subcomplex => y ∈ A.obj Δ) hdisj).mp ⟨h₁, h₂⟩)
  obtain ⟨g₁, hg₁N, hg₁Q⟩ := exists_desc_sup (cylinder N) (cylinder Q₁) g l₁
    fun Δ z h h' => (hl₁g Δ z ⟨h, h'⟩).symm
  obtain ⟨gA, hgA₁, hgA₂⟩ := exists_desc_sup (cylinder N ⊔ cylinder Q₁) (cylinder (over T L₂))
    g₁ g₂ fun Δ z h h' => by
      rcases h with h | h
      · exact (hg₁N Δ z h).trans (hg₂g Δ z h' h).symm
      · exact (hne h h').elim
  let A : (C ⊗ T).Subcomplex := N ⊔ Q₁ ⊔ over T L₂
  have hA : ∀ z : (C ⊗ T) _⦋0⦌, z ∈ A.obj (op ⦋0⦌) := fun z =>
    (hvert z.1).elim (fun h => Or.inl (Or.inr h)) Or.inr
  have hAv : ∀ (Δ : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{u}) ⊗ (C ⊗ T)).obj Δ)
      (h : z.2 ∈ A.obj Δ), p.app Δ (gA.app Δ ⟨z, h⟩) = v.app Δ z.2.1 := fun Δ z h => by
    rcases h with (h | h) | h
    · rw [hgA₁ Δ z (Or.inl h), hg₁N Δ z h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hgp Δ) ⟨z, h⟩
    · rw [hgA₁ Δ z (Or.inr h), hg₁Q Δ z h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁p Δ) ⟨z, h⟩
    · rw [hgA₂ Δ z h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₂p Δ) ⟨z, h⟩
  have := hp.1
  let gA' : (Δ[1] : SSet.{u}) ⊗ (A : SSet.{u}) ⟶ X :=
    Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ A.ι) (fun Δ _ hz => by
      obtain ⟨z, rfl⟩ := hz
      exact z.2.2) ≫ gA
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA gA'
    (fst C T ≫ v₀) (snd _ _ ≫ fst C T ≫ v)
    (by
      refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨z, (h | h) | h⟩
      · exact ((hgA₁ Δ _ (Or.inl h)).trans (hg₁N Δ _ h)).trans (hg Δ z h).1
      · exact ((hgA₁ Δ _ (Or.inr h)).trans (hg₁Q Δ _ h)).trans (hl₁₀ Δ z h)
      · exact (hgA₂ Δ ((atTime 0 _).app Δ z) h).trans (hg₂₀ Δ z h))
    (SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => hAv Δ (z.1, z.2.1) z.2.2)
    (by rw [Category.assoc, hv₀, lift_snd_assoc, Category.id_comp])
    (fun n b _ hbA => by
      rw [SSet.yonedaEquiv_comp]
      let k := (C ⊗ T).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b
      refine (congrArg (fun e => IsCoCartesianEdge p (gA'.app _ e))
        (yonedaEquiv_lift_id_const (K := (A : SSet.{u})) ⟨k, hA _⟩)).mpr ?_
      have hk : k ∈ Q₁.obj _ :=
        (hvert k.1).resolve_right fun h => hbA (Or.inr (hfirst (n + 1) b.1 h))
      exact (congrArg (IsCoCartesianEdge p) ((hgA₁ _ _ (Or.inr (Q₁.map _ hk))).trans
        (hg₁Q _ _ (Q₁.map _ hk)))).mpr (hl₁E ⟨k, hk⟩))
  have hl : ∀ {Δ : SimplexCategoryᵒᵖ} (z : ((Δ[1] : SSet.{u}) ⊗ (C ⊗ T)).obj Δ)
      (h : z.2 ∈ A.obj Δ), l.app Δ z = gA.app Δ ⟨z, h⟩ := fun {Δ} z h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hlA Δ)
      ((z.1, ⟨z.2, h⟩) : ((Δ[1] : SSet.{u}) ⊗ (A : SSet.{u})).obj Δ)
  refine ⟨(over T ⊤).ι ≫ atTime 1 _ ≫ l,
    ⟨by rw [Category.assoc, Category.assoc, hlp, lift_snd_assoc, Category.id_comp],
      fun e he ht => ?_⟩,
    fun Δ z hz => ?_⟩
  · change IsCoCartesianEdge p (l.app _ ((atTime 1 _).app _ e.1))
    let z := (atTime 1 (C ⊗ T)).app _ e.1
    rcases hM _ he with h | h
    · have hz : z.2 ∈ Q₁.obj _ := h
      rw [hl z (Or.inl (Or.inr hz)), hgA₁ _ z (Or.inr hz), hg₁Q _ z hz]
      exact hl₁M ⟨_, h⟩ (hv₀M _ he)
    · have hz : z.2 ∈ (over T L₂).obj _ := h
      rw [hl z (Or.inr hz), hgA₂ _ z hz]
      exact hg₂M ⟨e.1, h⟩ he ht
  · exact (((hl ((atTime 1 _).app Δ z) (Or.inl (Or.inl hz))).trans
      ((hgA₁ Δ _ (Or.inl hz)).trans (hg₁N Δ _ hz)))).trans (hg Δ z hz).2

end LanglandsSpectral
