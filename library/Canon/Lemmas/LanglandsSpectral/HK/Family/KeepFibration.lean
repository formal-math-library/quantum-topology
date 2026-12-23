import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartPointsFaces

/-!
# Restriction to kept colours is an inner fibration

Restriction of a family on correspondences to kept colours, along an injective map of points,
together with the projection to the operators, is an inner fibration as soon as sections extend
from the parts over inner horns, both for the chains and for their values: a section on those
parts and on all kept parts extends by cancellation.

## Main results

* `LanglandsSpectral.extendsFixing_keep`: sections extend from the parts over `A` and the kept
  parts.
* `LanglandsSpectral.innerFibration_keep`: the map to the base change of the family of kept
  colours is an inner fibration.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} {n : ℕ} (ι : PositionEmbedding Φ π π')
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ : ComposableArrows O n)

/-- Distinct kept parts are distinct parts. -/
theorem subOperation_keep_obj_injective :
    Function.Injective (SubOperation.keep ι σ).obj := by
  rintro ⟨f, l, la, h₁, h₂, r⟩ ⟨f', l', la', h₁', h₂', r'⟩ h
  obtain rfl : f = f' := congrArg SubOperation.first h
  obtain rfl : l = l' := congrArg SubOperation.level h
  obtain rfl : la = la' := congrArg SubOperation.last h
  obtain rfl : r = r' :=
    (ι.strictMono _).injective (eq_of_heq (congr_arg_heq SubOperation.root h))
  rfl

/-- Kept parts form an ordered set, so their inclusion is faithful. -/
instance faithful_subOperation_keep : (SubOperation.keep ι σ).Faithful :=
  ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩

/-- The part at a vertex of a kept point is the kept part. -/
theorem partAt_keep {d : SimplexCategoryᵒᵖ} (b : (partPoints ω' (σ ⋙ Φ)).obj d)
    (k : Fin (d.unop.len + 1)) :
    partAt ω σ ((partPoints.keep ι α hω σ).app d b) k =
      (SubOperation.keep ι σ).obj (partAt ω' (σ ⋙ Φ) b k) :=
  congrArg (fun F => F.obj k)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst ι α hω σ) d) b)

/-- Over an injective map of points the inclusion of the kept points is injective. -/
theorem keep_app_injective [Mono α] (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((partPoints.keep ι α hω σ).app d) := by
  intro b b' h
  have e₁ : ∀ x, _ = _ := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst ι α hω σ) d) x
  have e₂ : ∀ x, _ = _ := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_snd ι α hω σ) d) x
  have hK : (partPoints.toKept ι σ).app d b = (partPoints.toKept ι σ).app d b' :=
    (mono_iff_injective (α.app d)).1 inferInstance
      ((e₂ b).symm.trans ((congrArg _ h).trans (e₂ b')))
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · exact nerveMap_app_injective _ (subOperation_keep_obj_injective ι σ) d
      ((e₁ b).symm.trans ((congrArg _ h).trans (e₁ b')))
  · have e₃ : partPoints.toKept ι σ ≫ pullback.snd (nerveMap (KeptOperation.toKept ι)) ω' =
        pullback.snd _ _ := pullback.lift_snd _ _ _
    have e₃' := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app e₃ d) x
    exact (e₃' b).symm.trans ((congrArg _ hK).trans (e₃' b'))

/-- A kept point has the levels of its part. -/
theorem levelsOf_keep {d : SimplexCategoryᵒᵖ} (b : (partPoints ω' (σ ⋙ Φ)).obj d) :
    levelsOf ω σ ((partPoints.keep ι α hω σ).app d b) = levelsOf ω' (σ ⋙ Φ) b := by
  change Finset.univ.biUnion (fun k => ({(partAt ω σ _ k).first, (partAt ω σ _ k).level,
    (partAt ω σ _ k).last} : Finset (Fin (n + 1)))) = _
  simp only [partAt_keep]
  rfl

/-- A kept point lies over `A` exactly when its part does. -/
theorem keep_mem_partsOver_iff (A : (Δ[n] : SSet.{w}).Subcomplex) {d : SimplexCategoryᵒᵖ}
    (b : (partPoints ω' (σ ⋙ Φ)).obj d) :
    (partPoints.keep ι α hω σ).app d b ∈ (partsOver ω σ A).obj d ↔
      b ∈ (partsOver ω' (σ ⋙ Φ) A).obj d := by
  simp only [partsOver, Set.mem_ofPred_eq, levelsOf_keep]

/-- Kept edges of constant level are those of constant level. -/
theorem keep_mem_levelEdges_iff (e : (partPoints ω' (σ ⋙ Φ)) _⦋1⦌) :
    (partPoints.keep ι α hω σ).app _ e ∈ levelEdges ω σ ↔ e ∈ levelEdges ω' (σ ⋙ Φ) := by
  change (partAt ω σ _ 0).level = (partAt ω σ _ 1).level ↔ _
  rw [partAt_keep, partAt_keep]
  rfl

include hβ in
/-- **Sections extend from the parts over `A` and the kept parts** when they extend from the
parts over `A` for the chain and for its value. -/
theorem extendsFixing_keep [Quasicategory (B ⊗ NFin.{w})] [Mono α]
    (hp : IsCoCartesianFibration p) {A : (Δ[n] : SSet.{w}).Subcomplex}
    (h : ExtendsFromParts ω β p σ A) (h' : ExtendsFromParts ω' β' p (σ ⋙ Φ) A) :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ)
      (SSet.Subcomplex.isInitialBot.to E)
      (partsOver ω σ A ⊔ Subcomplex.range (partPoints.keep ι α hω σ)) ⊤ := by
  refine ExtendsFixing.cancel hp ?_ h le_top
  refine ExtendsFixing.image (partPoints.keep ι α hω σ) (P' := partsOver ω' (σ ⋙ Φ) A) (Q' := ⊤)
    (by rw [Subcomplex.image_top]) ?_ ?_ ?_ bot_le (d' := SSet.Subcomplex.isInitialBot.to E)
    (fun d x hx => hx.elim) (fun e => (keep_mem_levelEdges_iff ι α hω σ e).symm) ?_
  · exact fun d x hx => (keep_mem_partsOver_iff ι α hω σ A x).1 hx.2
  · exact fun d x hx => (keep_mem_partsOver_iff ι α hω σ A x).2 hx
  · exact fun d x y _ _ e _ => keep_app_injective ι α hω σ d e
  · rw [partPoints.keep_base ι α hω hβ]
    exact h'

/-- **The restriction to kept colours is an inner fibration** over the base change of the family
of kept colours when sections extend from the parts over inner horns. -/
theorem innerFibration_keep [Quasicategory (B ⊗ NFin.{w})] [Mono α]
    (hp : IsCoCartesianFibration p)
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O (n + 2), ExtendsFromParts ω β p σ Λ[n + 2, i])
    (h' : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      ∀ σ : ComposableArrows O' (n + 2), ExtendsFromParts ω' β' p σ Λ[n + 2, i]) :
    InnerFibration (pullback.lift (correspondenceFamily.keep ι p α hω hβ)
      (correspondenceFamily.proj ω β p) (correspondenceFamily.keep_proj ι p α hω hβ)) := by
  refine ⟨fun _ _ _ hι => ?_⟩
  obtain @⟨m, i, h0, hn⟩ := hι
  refine ⟨fun {f τ} sq => ?_⟩
  -- the simplex of the base and its kept section
  let x₁ : CorrespondenceSimplex ω' β' p (op ⦋m + 2⦌) :=
    SSet.yonedaEquiv (τ ≫ pullback.fst _ _)
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows O (m + 2),
      τ ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm σ :=
    ⟨_, (SSet.yonedaEquiv.symm_apply_apply _).symm⟩
  obtain ⟨σ', t, htp⟩ : ∃ σ' t, x₁ = ⟨σ', t⟩ := ⟨x₁.1, x₁.2, rfl⟩
  obtain rfl : σ' = σ ⋙ Φ := by
    have e := congrArg SSet.yonedaEquiv (congrArg (τ ≫ ·)
      (pullback.condition (f := correspondenceFamily.proj ω' β' p) (g := nerveMap Φ)))
    simp only [← Category.assoc, hσ, SSet.yonedaEquiv_comp] at e
    exact ((congrArg Sigma.fst htp).symm.trans e)
  have hfK : f ≫ correspondenceFamily.keep ι p α hω hβ =
      Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm
        (⟨σ ⋙ Φ, t⟩ : (correspondenceFamily ω' β' p).obj (op ⦋m + 2⦌)) := by
    have e := congrArg (· ≫ pullback.fst _ _) sq.w
    simp only [Category.assoc, pullback.lift_fst] at e
    rw [e, ← htp]
    exact congrArg _ (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hf : f ≫ correspondenceFamily.proj ω β p = Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm σ := by
    have e := congrArg (· ≫ pullback.snd _ _) sq.w
    simp only [Category.assoc, pullback.lift_snd, hσ] at e
    exact e
  obtain ⟨k, hkp, hkM, hk⟩ := exists_section_partsOver ω β p σ hf
  -- the section on the kept parts
  let φ := partPoints.keep ι α hω σ
  have hφ : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι α hω σ d)
  let g : (Subcomplex.range φ : SSet.{w}) ⟶ E := inv (Subfunctor.toRange φ) ≫ t.1
  have hg : ∀ (d : SimplexCategoryᵒᵖ) (b : _) (hb : φ.app d b ∈ (Subcomplex.range φ).obj d),
      g.app d ⟨φ.app d b, hb⟩ = t.1.app d b := fun d b hb => by
    have e : Subfunctor.toRange φ ≫ g = t.1 := IsIso.hom_inv_id_assoc _ _
    rw [← e]
    rfl
  obtain ⟨G, hG₁, hG₂⟩ := exists_desc_sup _ _ k g fun d z hz hz' => by
    obtain ⟨b, rfl⟩ := hz'
    obtain ⟨j, ψ, c, hψ, hψA, hr, hc⟩ := exists_restrict_levels ω σ hz
    obtain ⟨b', rfl⟩ := exists_restrict_eq ω' (σ ⋙ Φ) hψ (z := b)
      (by rw [hr, levelsOf_keep])
    have hc' : c = (partPoints.keep ι α hω (σ.whiskerLeft ψ.monotone.functor)).app d b' := by
      refine restrict_app_injective ω σ hψ d (hc.trans ?_)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (partPoints.restrict_keep ι α hω σ ψ) d) b').symm
    obtain ⟨s, hs⟩ := exists_value ω β p σ hf ψ hψA
    refine Eq.trans ?_ (hg d _ ⟨_, rfl⟩).symm
    refine (congrArg (fun y => k.app d y) (Subtype.ext hc.symm)).trans
      ((hk _ ψ hψ hψA s hs d c).trans ?_)
    have e := (ConcreteCategory.congr_hom (NatTrans.congr_app hfK (op ⦋j⦌))
      ⟨simplexOf ψ, hψA⟩).symm.trans
        (congrArg ((correspondenceFamily.keep ι p α hω hβ).app _) hs)
    have e' : partPoints.restrict ω' (σ ⋙ Φ) ψ ≫ t.1 = partPoints.keep ι α hω _ ≫ s.1 :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    rw [hc']
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e' d) b').symm
  obtain ⟨F, hF, hFp, hFM⟩ := (extendsFixing_keep ι p α hω hβ σ hp
    (h m i h0 hn σ) (h' m i h0 hn (σ ⋙ Φ))).exists_extension G
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
      rcases hz with hz | hz
      · exact (congrArg (p.app d) (hG₁ d z hz)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hkp d) ⟨z, hz⟩)
      · obtain ⟨b, rfl⟩ := hz
        refine (congrArg (p.app d) ((hG₂ d _ ⟨b, rfl⟩).trans (hg d b _))).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app t.2.1 d) b).trans ?_
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (partPoints.keep_base ι α hω hβ σ) d) b).symm)
    (by
      rintro ⟨z, hz | hz⟩ he
      · exact (congrArg (IsCoCartesianEdge p) (hG₁ _ z hz)).mpr (hkM ⟨z, hz⟩ he)
      · obtain ⟨b, rfl⟩ := hz
        exact (congrArg (IsCoCartesianEdge p) ((hG₂ _ _ ⟨b, rfl⟩).trans (hg _ b _))).mpr
          (t.2.2 b ((keep_mem_levelEdges_iff ι α hω σ b).1 he)))
  have hFk : (partsOver ω σ Λ[m + 2, i]).ι ≫ F = k := by
    ext d z
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨z.1, Or.inl z.2⟩).trans
      (hG₁ d z.1 z.2)
  let x : (correspondenceFamily ω β p).obj (op ⦋m + 2⦌) := ⟨σ, F, hFp, hFM⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x,
    horn_ι_comp_eq ω β p hf hk ⟨F, hFp, hFM⟩ hFk, ?_⟩⟩⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans (Eq.trans ?_ htp.symm)
    refine congrArg (Sigma.mk _) (Subtype.ext ?_)
    ext d b
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF d)
      ⟨φ.app d b, Or.inr ⟨b, rfl⟩⟩).trans ((hG₂ d _ ⟨b, rfl⟩).trans (hg d b _))
  · rw [Category.assoc, pullback.lift_snd, hσ]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply x)).trans ?_
    exact (Equiv.apply_symm_apply
      (SSet.yonedaEquiv (X := nerve O) (n := ⦋m + 2⦌)) σ).symm

end LanglandsSpectral
