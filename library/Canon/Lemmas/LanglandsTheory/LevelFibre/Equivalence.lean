import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.LanglandsTheory.LevelFibre.LevelExtension
import Canon.Lemmas.LanglandsTheory.LevelFibre.MiddleSpace

/-!
# The fibre of a family on correspondences over a tuple

The coCartesian sections over the points over a tuple are equivalent to the fibre of the family on
correspondences over the tuple.  Restriction from the sections over the chains of triples to the
fibre fills boundaries, since marked sections extend from the increasing chains and the proper
faces, and the sections over the chains are equivalent to those over the tuple.

## Main results

* `LanglandsTheory.LevelFibre.rlp_toTupleFibre`
* `LanglandsTheory.LevelFibre.isEquivalence_toFibre`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat MorphismProperty modelCategoryQuillen
open LanglandsSpectral (LevelTriple tripleMap constantChain vertexBase simplexOf vertexSections
  tupleFibre sectionSimplex)

noncomputable section

namespace LanglandsTheory.LevelFibre

/-- Maps out of the sources of a family of maps that agree on equal images give a map on the union
of the images. -/
theorem exists_desc_range {C X : SSet.{w}} {J : Type*} {A : J → SSet.{w}} (φ : ∀ i, A i ⟶ C)
    (g : ∀ i, A i ⟶ X)
    (h : ∀ (i j : J) (d : SimplexCategoryᵒᵖ) (a : (A i).obj d) (b : (A j).obj d),
      (φ i).app d a = (φ j).app d b → (g i).app d a = (g j).app d b) :
    ∃ k : ((⨆ i, Subcomplex.range (φ i) : C.Subcomplex) : SSet.{w}) ⟶ X,
      ∀ (i : J) (d : SimplexCategoryᵒᵖ) (a : (A i).obj d)
        (ha : (φ i).app d a ∈ (⨆ i, Subcomplex.range (φ i) : C.Subcomplex).obj d),
        k.app d ⟨(φ i).app d a, ha⟩ = (g i).app d a := by
  have hmem : ∀ {d} (x : ((⨆ i, Subcomplex.range (φ i) : C.Subcomplex) : SSet.{w}).obj d),
      ∃ (i : J) (a : (A i).obj d), (φ i).app d a = x.1 := fun {d} x => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show x.1 ∈ ⋃ i, (Subcomplex.range (φ i)).obj d by
      simpa [Subfunctor.iSup_obj] using x.2)
    exact ⟨i, hi⟩
  choose idx pre hpre using @hmem
  refine ⟨{ app := fun d => ↾fun x => (g (idx x)).app d (pre x), naturality := ?_ },
    fun i d a ha => h _ _ _ _ _ (hpre ⟨_, ha⟩)⟩
  intro d d' θ
  ext x
  refine (h _ (idx x) d' _ ((A (idx x)).map θ (pre x)) ?_).trans
    (NatTrans.naturality_apply (g (idx x)) θ (pre x))
  exact (hpre _).trans ((congrArg (C.map θ) (hpre x)).symm.trans
    (NatTrans.naturality_apply (φ (idx x)) θ (pre x)).symm)

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0) {n m : ℕ} [Quasicategory (B ⊗ NFin.{w})]

/-- **Restriction to the fibre fills boundaries.** -/
theorem hasLiftingProperty_toTupleFibre (hp : IsCoCartesianFibration p) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι (toTupleFibre ω β p σ₀) := by
  refine ⟨fun {f τ} sq => ?_⟩
  let K := partPoints ω (constantChain σ₀ 0)
  obtain ⟨s, hs, hs'⟩ := LanglandsSpectral.exists_sectionSimplex_eq (SSet.yonedaEquiv τ)
  let val : ∀ {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)),
      simplexOf θ ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋m⦌) →
      (chainSections ω β p σ₀).obj (op ⦋m⦌) := fun θ hA => f.app _ ⟨simplexOf θ, hA⟩
  have hval : ∀ {m j : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (μ : Fin (j + 1) →o Fin (m + 1)) hA hA',
      (val (θ.comp μ) hA').1 = K ◁ mapChains μ ≫ (val θ hA).1 := fun θ μ hA hA' =>
    congrArg Subtype.val
      (NatTrans.naturality_apply f (SimplexCategory.mkHom μ).op ⟨simplexOf θ, hA⟩)
  have hface : ∀ {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) hA,
      intoChains ω σ₀ m ≫ (val θ hA).1 = partPoints.restrict ω (constantChain σ₀ n) θ ≫ s := by
    intro m θ hA
    have h : IsCorrespondenceSection ω β p (constantChain σ₀ m)
        (LanglandsSpectral.partsMap ω σ₀ (tripleMap θ) ≫ s) :=
      LanglandsSpectral.isCorrespondenceSection_partsMap ω β p σ₀ hs _
        fun _ _ e => congrArg θ e
    rw [LanglandsSpectral.restrict_eq_partsMap]
    refine LanglandsSpectral.sectionSimplex_inj (hs := (val θ hA).2.isCorrespondenceSection)
      (hs' := h) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋m⦌)) ⟨simplexOf θ, hA⟩).trans ?_
    refine Eq.trans ?_ (LanglandsSpectral.map_sectionSimplex hs (SimplexCategory.mkHom θ) h)
    rw [hs']
    refine Eq.trans ?_ (NatTrans.naturality_apply τ (SimplexCategory.mkHom θ).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
    exact congrArg (fun y => τ.app _ y) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  -- the data on the increasing chains and the proper faces
  let J := Σ m, {θ : Fin (m + 1) →o Fin (n + 1) //
    Function.Injective θ ∧ simplexOf θ ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋m⦌)}
  let A : Option J → SSet.{w} := fun i =>
    i.elim (partPoints ω (constantChain σ₀ n)) fun i => chainSpace K i.1
  let φ : ∀ i, A i ⟶ chainSpace K n := fun i =>
    match i with
    | none => intoChains ω σ₀ n
    | some i => K ◁ mapChains i.2.1
  let g : ∀ i, A i ⟶ E := fun i =>
    match i with
    | none => s
    | some i => (val i.2.1 i.2.2.2).1
  have hnone : ∀ (i : J) (d : SimplexCategoryᵒᵖ) (z : (partPoints ω (constantChain σ₀ n)).obj d)
      (a : (chainSpace K i.1).obj d), (intoChains ω σ₀ n).app d z = (K ◁ mapChains i.2.1).app d a →
        s.app d z = (val i.2.1 i.2.2.2).1.app d a := by
    intro i d z a h
    obtain ⟨z', rfl⟩ := exists_intoChains_eq ω σ₀ (x := a) fun l l' hl =>
      le_of_tripleMap_le i.2.2.1 ((congrArg Prod.snd h ▸ intoChains_mem_ascending ω σ₀ z :
        ((K ◁ mapChains i.2.1).app d a).2 ∈ (ascending n).obj d) hl)
    have e : z = (partPoints.restrict ω (constantChain σ₀ n) i.2.1).app d z' :=
      intoChains_app_injective ω σ₀ d (h.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (restrict_intoChains ω σ₀ i.2.1) d) z').symm)
    rw [e]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hface i.2.1 i.2.2.2) d) z').symm
  have hsome : ∀ (i i' : J) (d : SimplexCategoryᵒᵖ) (a : (chainSpace K i.1).obj d)
      (a' : (chainSpace K i'.1).obj d),
      (K ◁ mapChains i.2.1).app d a = (K ◁ mapChains i'.2.1).app d a' →
        (val i.2.1 i.2.2.2).1.app d a = (val i'.2.1 i'.2.2.2).1.app d a' := by
    intro i i' d a a' h
    let x := (K ◁ mapChains i.2.1).app d a
    have hwith : ∀ (i : J) (a : (chainSpace K i.1).obj d),
        ((K ◁ mapChains i.2.1).app d a).2 ∈
          (chainsWithin n (Finset.univ.image i.2.1)).obj d := fun i a => by
      refine mapChains_mem_chainsWithin.2 fun l => ?_
      have hmem : ∀ c, c ∈ Finset.univ.filter fun c => i.2.1 c ∈ Finset.univ.image i.2.1 := fun c =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact ⟨hmem _, hmem _, hmem _⟩
    let L := Finset.univ.image i.2.1 ∩ Finset.univ.image i'.2.1
    have hx : x.2 ∈ (chainsWithin n L).obj d :=
      mem_chainsWithin_inter (hwith i a) ((congrArg Prod.snd h).symm ▸ hwith i' a')
    obtain ⟨j, ψ, hψ, hr⟩ :=
      LanglandsSpectral.exists_orderHom_range_eq (S := L) ⟨_, (hx 0).1⟩
    obtain ⟨e, he⟩ := exists_mapChains_eq hψ hr.ge hx
    have hψA : simplexOf ψ ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋j⦌) := by
      obtain ⟨μ, rfl⟩ := LanglandsSpectral.exists_factor_of_range_subset i.2.1 hψ fun l hl =>
        (Finset.mem_image.1 (Finset.inter_subset_left (hr.le hl))).imp fun _ h => h.2
      exact (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).map (SimplexCategory.mkHom μ).op i.2.2.2
    have key : ∀ (i : J) (a : (chainSpace K i.1).obj d), L ⊆ Finset.univ.image i.2.1 →
        (K ◁ mapChains i.2.1).app d a = x → (val i.2.1 i.2.2.2).1.app d a =
          (val ψ hψA).1.app d (x.1, e) := by
      intro i a hL ha
      obtain ⟨μ, hμ⟩ := LanglandsSpectral.exists_factor_of_range_subset i.2.1 hψ fun l hl =>
        (Finset.mem_image.1 (hL (hr.le hl))).imp fun _ h => h.2
      have ea : a = (x.1, (mapChains μ).app d e) :=
        Prod.ext (congrArg (fun z => z.1) ha :) (mapChains_app_injective i.2.2.1 d
          ((congrArg (fun z => z.2) ha :).trans (he.symm.trans (by subst hμ; rfl))))
      subst hμ
      rw [hval i.2.1 μ i.2.2.2 hψA, ea]
      rfl
    exact (key i a Finset.inter_subset_left rfl).trans
      (key i' a' Finset.inter_subset_right h.symm).symm
  obtain ⟨k, hk⟩ := exists_desc_range φ g fun i i' d a a' h =>
    match i, i' with
    | none, none => congrArg (fun z => s.app d z) (intoChains_app_injective ω σ₀ d h)
    | none, some i' => hnone i' d a a' h
    | some i, none => (hnone i d a' a h.symm).symm
    | some i, some i' => hsome i i' d a a' h
  have hle : increasing K n ⊔ faces K n (properSets n) ≤ ⨆ i, Subcomplex.range (φ i) := by
    refine sup_le (fun d x hx => ?_) fun d x hx => ?_
    · obtain ⟨z, hz⟩ := exists_intoChains_eq ω σ₀ (x := x) hx
      exact le_iSup (fun i => Subcomplex.range (φ i)) none d ⟨z, hz⟩
    · obtain ⟨L, ⟨hne, hcard⟩, hx⟩ := hx
      obtain ⟨j, ψ, hψ, hr⟩ := LanglandsSpectral.exists_orderHom_range_eq hne
      have hψA : simplexOf ψ ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋j⦌) := by
        intro hsurj
        have h : Finset.univ ⊆ L := fun l _ => by
          obtain ⟨c, hc⟩ := hsurj l
          exact Finset.mem_coe.1 (hr.le ⟨c, hc⟩)
        have := Finset.card_le_card h
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨e, he⟩ := exists_mapChains_eq hψ hr.ge hx
      exact le_iSup (fun i => Subcomplex.range (φ i)) (some ⟨j, ψ, hψ, hψA⟩) d
        ⟨(x.1, e), Prod.ext rfl he⟩
  let f₁ := Subcomplex.homOfLE hle ≫ k
  have hg : ∀ i, g i ≫ p = φ i ≫ chainBase (vertexBase ω β σ₀) n := fun i =>
    match i with
    | none => by
        refine hs.1.trans ?_
        change _ = intoChains ω σ₀ n ≫ fst _ _ ≫ vertexBase ω β σ₀
        rw [intoChains, lift_fst_assoc, LanglandsSpectral.collapse_base]
    | some i => (val i.2.1 i.2.2.2).2.1.trans (whiskerLeft_fst_assoc _ _ _).symm
  have hmem : ∀ {d : SimplexCategoryᵒᵖ}
      (x : ((increasing K n ⊔ faces K n (properSets n) : (chainSpace K n).Subcomplex) :
        SSet.{w}).obj d), ∃ i a, (φ i).app d a = x.1 ∧ f₁.app d x = (g i).app d a := fun {d} x => by
    obtain ⟨i, a, ha⟩ : ∃ i a, (φ i).app d a = x.1 := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (show x.1 ∈ ⋃ i, (Subcomplex.range (φ i)).obj d by
        simpa [Subfunctor.iSup_obj] using hle d x.2)
      exact ⟨i, hi⟩
    obtain ⟨x, hx⟩ := x
    obtain rfl := ha
    exact ⟨i, a, rfl, hk i d a _⟩
  have hf₁ : f₁ ≫ p =
      (increasing K n ⊔ faces K n (properSets n)).ι ≫ chainBase (vertexBase ω β σ₀) n := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨i, a, ha, ha'⟩ := hmem x
    refine (congrArg (p.app d) ha').trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hg i) d) a).trans ?_)
    exact congrArg ((chainBase (vertexBase ω β σ₀) n).app d) ha
  have hf₁e : ∀ e, e.1 ∈ constantEdges K n → IsCoCartesianEdge p (f₁.app (op ⦋1⦌) e) := by
    intro e he
    obtain ⟨i, a, ha, ha'⟩ := hmem e
    rw [← ha] at he
    refine (congrArg (IsCoCartesianEdge p) ha').mpr ?_
    rcases i with _ | i
    · exact hs.2 a he
    · exact (val i.2.1 i.2.2.2).2.2 a (i.2.2.1 he)
  obtain ⟨F, hF, hFp, hFe⟩ := LanglandsSpectral.ExtendsFixing.exists_extension
    (extendsFixing_levelChains (vertexBase ω β σ₀) hp n) f₁ hf₁ hf₁e
  have hFv : ∀ (i : Option J) (d : SimplexCategoryᵒᵖ) (a : (A i).obj d)
      (_ : (φ i).app d a ∈ (increasing K n ⊔ faces K n (properSets n)).obj d),
      F.app d ((φ i).app d a) = (g i).app d a := fun i d a ha =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨_, ha⟩).trans (hk i d a (hle d ha))
  let U : (chainSections ω β p σ₀).obj (op ⦋n⦌) := ⟨F, hFp, hFe⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm U, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine SSet.hom_ext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    obtain ⟨η, rfl⟩ : ∃ η, x = simplexOf η :=
      ⟨stdSimplex.asOrderHom x, SSet.stdSimplex.ext _ _ fun _ => rfl⟩
    refine Subtype.ext ?_
    change K ◁ mapChains η ≫ F = (val η hx).1
    obtain ⟨j, ψ, hψ, hr⟩ := LanglandsSpectral.exists_orderHom_range_eq
      (S := Finset.univ.image η) (Finset.univ_nonempty.image η)
    have hlt : ∀ {a b}, ψ a ≤ ψ b → a ≤ b :=
      fun {_ _} => (ψ.monotone.strictMono_of_injective hψ).le_iff_le.1
    choose μ hμ using fun c => hr.ge (Finset.mem_image_of_mem η (Finset.mem_univ c))
    obtain ⟨μ', rfl⟩ : ∃ μ' : Fin (m + 1) →o Fin (j + 1), η = ψ.comp μ' :=
      ⟨⟨μ, fun a b h => hlt (by rw [hμ, hμ]; exact η.monotone h)⟩,
        OrderHom.ext _ _ (funext fun c => (hμ c).symm)⟩
    have hψA : simplexOf ψ ∈ (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).obj (op ⦋j⦌) := by
      intro hsurj
      refine hx fun l => ?_
      obtain ⟨c, hc⟩ := hsurj l
      obtain ⟨c', -, hc'⟩ := Finset.mem_image.1 (hr.le ⟨c, rfl⟩)
      exact ⟨c', hc'.trans hc⟩
    rw [hval ψ _ hψA hx, ← mapChains_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
    refine hFv (some ⟨j, ψ, hψ, hψA⟩) d a (Or.inr ⟨Finset.univ.image ψ,
      ⟨Finset.univ_nonempty.image ψ, ?_⟩, mapChains_mem_chainsWithin.2 fun l => ?_⟩)
    · by_contra hcard
      refine hψA fun l => ?_
      have h : Finset.univ.image ψ = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm
        (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega))
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (h.ge (Finset.mem_univ l))
      exact ⟨c, hc⟩
    · have hmem : ∀ c, c ∈ Finset.univ.filter fun c => ψ c ∈ Finset.univ.image ψ := fun c =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact ⟨hmem _, hmem _, hmem _⟩
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hs']
    refine LanglandsSpectral.sectionSimplex_congr _ hs (SSet.hom_ext fun d =>
      ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact hFv none d z (Or.inl (intoChains_mem_ascending ω σ₀ z))

/-- **Restriction to the fibre is a trivial fibration.** -/
theorem rlp_toTupleFibre (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (toTupleFibre ω β p σ₀) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_toTupleFibre ω β p σ₀ hp n

/-- **The coCartesian sections over a tuple are equivalent to the fibre of the family on
correspondences over it.** -/
theorem isEquivalence_toFibre [Quasicategory (tupleFibre ω β p σ₀)]
    (hp : IsCoCartesianFibration p) : IsEquivalence (LanglandsSpectral.toFibre ω β p σ₀) := by
  have := hp.1
  have : Quasicategory (chainSections ω β p σ₀) :=
    { hornFilling' := fun n i σ h0 hn => by
        obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ ≫ toTupleFibre ω β p σ₀)
        have := rlp_toTupleFibre ω β p σ₀ hp _
          (MorphismProperty.monomorphisms.infer_property Λ[n + 2, i].ι)
        have sq : CommSq σ Λ[n + 2, i].ι (toTupleFibre ω β p σ₀) τ := ⟨hτ⟩
        exact ⟨sq.lift, sq.fac_left.symm⟩ }
  rw [← fromVertexSections_toTupleFibre]
  exact (isEquivalence_fromVertexSections ω β p σ₀).comp
    (isEquivalence_of_trivialFibration _ (hasLiftingProperty_toTupleFibre ω β p σ₀ hp))

end LanglandsTheory.LevelFibre

end
