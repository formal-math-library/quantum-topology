import Canon.Bridge.Proofs.InfinityCat.RestrictionEquivalence
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianSections
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.KanFibre
import Canon.Lemmas.InfinityCat.LMLinear.SectionValues

/-!
# Restriction of functors into a right Kan extended family

Let `q` be a coCartesian fibration over the nerve of a category `O` and `G : P ⥤ O` a functor, such
that for every object `o` the coCartesian sections of `q` over the objects under `o` are those over
the arrows from `o` to values of `G`.  Then the functors over `O` from a coCartesian fibration `p`
to `q` that keep coCartesian edges are the functors over `P` of the base changes that do so.

The arrows from objects of `O` to values of `G` are fibred over `O`.  Transport along them embeds
`q` into the family of sections over these arrows, and its image are the coCartesian sections.  A
functor on the part of `p` over `P` gives such sections, by transport in `p` along the arrows.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13 and Proposition 4.3.2.15.

## Main results

* `InfinityCat.KanRestriction.exists_extension`: extension of families of functors from `P` to `O`.
* `InfinityCat.KanRestriction.areNaturallyEquivalentOver_of_restriction`: uniqueness.
* `InfinityCat.KanRestriction.isEquivalence_restrict`: restriction is an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory

noncomputable section

namespace InfinityCat.KanRestriction

/-- A functor that takes coCartesian edges to coCartesian edges. -/
def KeepsCoCartesian {A B S T : SSet.{u}} (p : A ⟶ S) (q : B ⟶ T) (F : A ⟶ B) : Prop :=
  ∀ e : A _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)

/-- The ends of a homotopy with coCartesian components over a constant one are equivalent. -/
theorem areNaturallyEquivalentOver_of_constant {A X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) (H : A ⊗ Δ[1] ⟶ X) {b : A ⟶ S} (hH : H ≫ q = fst _ _ ≫ b)
    (hc : ∀ k : A _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) :
    AreNaturallyEquivalentOver q (ι₀ ≫ H) (ι₁ ≫ H) :=
  (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨H, ⟨by rw [Category.assoc, hH, ι₀_fst_assoc], hc⟩, rfl, rfl⟩

section Family

variable {A K S T X Y : SSet.{u}} {p : X ⟶ K} {q : Y ⟶ S} {F : X ⊗ T ⟶ Y}

/-- A family of functors that keep coCartesian edges takes the components of a homotopy of objects
to coCartesian edges if they are coCartesian. -/
theorem isCoCartesianEdge_component (hF : ∀ x : T _⦋0⦌, KeepsCoCartesian p q
      (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const x) ≫ F)) {V : A ⊗ Δ[1] ⟶ X} {k : A _⦋0⦌}
    (hV : IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ V)))
    (x : A ⟶ T) : IsCoCartesianEdge q (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫
        CartesianMonoidalCategory.lift V (fst _ _ ≫ x) ≫ F)) := by
  have e : CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫
      CartesianMonoidalCategory.lift V (fst _ _ ≫ x) ≫ F =
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ V) ≫
        CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (x.app _ k)) ≫ F := by
    rw [comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, const_comp, comp_const,
      Category.comp_id]
  rw [e, SSet.yonedaEquiv_comp]
  exact hF _ _ hV

/-- A family of functors that keep coCartesian edges takes equivalent objects over the base to
equivalent objects. -/
theorem areNaturallyEquivalentOver_lift_comp [Quasicategory S] [Quasicategory K]
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {γ : K ⟶ S}
    (hF : F ≫ q = fst _ _ ≫ p ≫ γ) (hFc : ∀ x : T _⦋0⦌, KeepsCoCartesian p q
      (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const x) ≫ F)) {f f' : A ⟶ X}
    (h : AreNaturallyEquivalentOver p f f') (x : A ⟶ T) :
    AreNaturallyEquivalentOver q (CartesianMonoidalCategory.lift f x ≫ F)
      (CartesianMonoidalCategory.lift f' x ≫ F) := by
  obtain ⟨V, hV, rfl, rfl⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  have key := areNaturallyEquivalentOver_of_constant hq
    (CartesianMonoidalCategory.lift V (fst _ _ ≫ x) ≫ F) (b := (ι₀ ≫ V) ≫ p ≫ γ)
    (by rw [Category.assoc, hF, lift_fst_assoc, reassoc_of% hV.comp_eq]; simp)
    fun k => isCoCartesianEdge_component hFc (hV.component k) x
  simpa only [comp_lift_assoc, ι₀_fst_assoc, ι₁_fst_assoc] using key

end Family

variable {O P : Type u} [Category.{0} O] [Category.{0} P] (G : P ⥤ O)

/-- The start of an arrow from an object of `O` to a value of `G`. -/
abbrev start : Comma (𝟭 O) G ⥤ O := Comma.fst _ _

/-- The end of an arrow from an object of `O` to a value of `G`. -/
abbrev finish : Comma (𝟭 O) G ⥤ O := Comma.snd _ _ ⋙ G

/-- The arrows, as a transformation. -/
abbrev arrow : start G ⟶ finish G := Comma.natTrans (𝟭 O) G

/-- The identity arrows of the values of `G`. -/
abbrev identities : P ⥤ Comma (𝟭 O) G where
  obj k := ⟨G.obj k, k, 𝟙 _⟩
  map f := ⟨G.map f, f, by simp⟩

/-- Over the identity arrows the transformation is constant. -/
theorem whiskerRight_identities_comp :
    nerveMap (identities G) ▷ Δ[1] ≫ nerveHomotopy (arrow G) = fst _ _ ≫ nerveMap G :=
  (whiskerRight_nerveMap_comp_nerveHomotopy (identities G) (arrow G)).trans (nerveHomotopy_id G)

variable {G} {M M' N E : SSet.{u}} {p : M ⟶ nerve O} {q : N ⟶ nerve O} {i : M' ⟶ M}
  {p' : M' ⟶ nerve P}

/-- Transport along the identity arrows does not change an object. -/
theorem areNaturallyEquivalentOver_identities {A K : SSet.{u}} (hq : IsCoCartesianFibration q)
    {H : K ⊗ Δ[1] ⟶ N} {d : K ⟶ nerve (Comma (𝟭 O) G)}
    (hH : H ≫ q = d ▷ Δ[1] ≫ nerveHomotopy (arrow G))
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) (c : A ⟶ K) (e : A ⟶ nerve P)
    (hd : c ≫ d = e ≫ nerveMap (identities G)) :
    AreNaturallyEquivalentOver q (c ≫ ι₀ ≫ H) (c ≫ ι₁ ≫ H) := by
  rw [← ι₀_comp_assoc, ← ι₁_comp_assoc]
  refine areNaturallyEquivalentOver_of_constant hq _ (b := e ≫ nerveMap G) ?_ fun k => ?_
  · rw [Category.assoc, hH, ← comp_whiskerRight_assoc, hd, comp_whiskerRight_assoc,
      whiskerRight_identities_comp, whiskerRight_fst_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _

/-- **Transport along the arrows** to the part of a family over `P`. -/
theorem exists_transport_to_part (hp : IsCoCartesianFibration p)
    (sq : IsPullback i p' p (nerveMap G)) {K : SSet.{u}} (m : K ⟶ M)
    (d : K ⟶ nerve (Comma (𝟭 O) G)) (h : m ≫ p = d ≫ nerveMap (start G)) :
    ∃ (H : K ⊗ Δ[1] ⟶ M) (r : K ⟶ M'), H ≫ p = d ▷ Δ[1] ≫ nerveHomotopy (arrow G) ∧ ι₀ ≫ H = m ∧
      ι₁ ≫ H = r ≫ i ∧ r ≫ p' = d ≫ nerveMap (Comma.snd _ _) ∧
      (∀ k, IsCoCartesianEdge p (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ z, IsCoCartesianEdge p (m.app _ z) → IsCoCartesianEdge p' (r.app _ z) := by
  obtain ⟨H, hH, hH₀, hH₁, hHc, hk⟩ := exists_transport_along hp (arrow G) m d h
  have h₁ : (ι₁ ≫ H) ≫ p = (d ≫ nerveMap (Comma.snd _ _)) ≫ nerveMap G := hH₁
  have hr := sq.lift_fst _ _ h₁
  refine ⟨H, sq.lift _ _ h₁, hH, hH₀, hr.symm, sq.lift_snd _ _ _, hHc, fun z hz => ?_⟩
  refine .of_isPullback sq ?_
  have := hk z hz
  rwa [← hr] at this

open SectionFamily

/-- **The embedding into the sections over the arrows.**  Transport along the arrows is a map from
`q` to the family of sections of its base change to the ends of the arrows.  It keeps coCartesian
edges, it is fully faithful on the fibres, and coCartesian sections lie in its image. -/
theorem exists_embedding (hq : IsCoCartesianFibration q)
    (h : ∀ o : O, MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (StructuredArrow.toUnder o G))) :
    ∃ (g : (matchedPairs q (nerveMap (start G)) : SSet.{u}) ⟶ pullback q (nerveMap (finish G)))
      (hg : g ≫ pullback.snd _ _ = (matchedPairs q (nerveMap (start G))).ι ≫ snd _ _)
      (H : (matchedPairs q (nerveMap (start G)) : SSet.{u}) ⊗ Δ[1] ⟶ N),
      H ≫ q = ((matchedPairs q (nerveMap (start G))).ι ≫ snd _ _) ▷ Δ[1] ≫
        nerveHomotopy (arrow G) ∧
      ι₀ ≫ H = (matchedPairs q (nerveMap (start G))).ι ≫ fst _ _ ∧
      ι₁ ≫ H = g ≫ pullback.fst _ _ ∧
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      (∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge (proj _ _) ((lift g hg).app _ e)) ∧
      (∀ s, IsFullyFaithful (fibreMap (lift g hg) (lift_proj g hg) s)) ∧
      ∀ x : (SatakeTheory.sectionFamily (nerveMap (start G)) (pullback.snd q _)) _⦋0⦌,
        (∀ (y : (nerve (Comma (𝟭 O) G)) _⦋1⦌) (hy : (nerveMap (start G)).app _ y =
          (proj _ _).app _ ((SatakeTheory.sectionFamily _ _).σ 0 x)),
          IsCoCartesianEdge (pullback.snd q _) (eval ((SatakeTheory.sectionFamily _ _).σ 0 x) y hy)) →
        x ∈ fibrewiseImage (proj (nerveMap (start G)) (pullback.snd q _)) (lift g hg) := by
  have sq := IsPullback.of_hasPullback q (nerveMap (finish G))
  obtain ⟨g, H, hg, hH, hH₀, hH₁, hHc, hgc⟩ := SectionFamily.exists_transport hq (arrow G) sq
  refine ⟨g, hg, H, hH, hH₀, hH₁, hHc, fun e he => isCoCartesianEdge_lift (hq.of_isPullback sq) g
    hg e fun f h _ => hgc ⟨(e, ComposableArrows.mk₁ f), h⟩ he, fun s => ?_, fun x hx => ?_⟩
  · obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective s
    exact isFullyFaithful_fibreMap_lift hq sq hg hH hH₀ hH₁ hHc o (h o)
  · obtain ⟨o, ho⟩ := nerveEquiv.symm.surjective ((proj _ _).app _ x)
    exact mem_fibrewiseImage_lift hq sq hg hH hH₀ hH₁ hHc o (h o) x ho.symm hx

/-- **Extension.**  Every family of functors over `P` that keep coCartesian edges extends to such a
family over `O`, up to equivalence over the base. -/
theorem exists_extension (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (sq : IsPullback i p' p (nerveMap G))
    (h : ∀ o : O, MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (StructuredArrow.toUnder o G))) {T : SSet.{u}} (F : M' ⊗ T ⟶ N)
    (hF : F ≫ q = fst _ _ ≫ p' ≫ nerveMap G)
    (hFc : ∀ x : T _⦋0⦌, KeepsCoCartesian p' q
      (CartesianMonoidalCategory.lift (𝟙 M') (SSet.const x) ≫ F)) :
    ∃ Φ : M ⊗ T ⟶ N, Φ ≫ q = fst _ _ ≫ p ∧ (∀ x : T _⦋0⦌, KeepsCoCartesian p q
      (CartesianMonoidalCategory.lift (𝟙 M) (SSet.const x) ≫ Φ)) ∧
      AreNaturallyEquivalentOver q (i ▷ T ≫ Φ) F := by
  obtain ⟨g, hg, H, hH, hH₀, hH₁, hHc, hτ, hff, him⟩ := exists_embedding hq h
  have sqE := IsPullback.of_hasPullback q (nerveMap (finish G))
  have hpE := hq.of_isPullback sqE
  -- the values on the arrows out of an object
  let Z := matchedPairs (fst M T ≫ p) (nerveMap (start G))
  let d : (Z : SSet.{u}) ⟶ nerve (Comma (𝟭 O) G) := Z.ι ≫ snd _ _
  have hd : (Z.ι ≫ fst _ _ ≫ fst _ _) ≫ p = d ≫ nerveMap (start G) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2
  obtain ⟨H', r, hH', hH₀', hr, hrp, hHc', hrc⟩ := exists_transport_to_part hp sq _ d hd
  have hrF : (CartesianMonoidalCategory.lift r (Z.ι ≫ fst _ _ ≫ snd _ _) ≫ F) ≫ q =
      d ≫ nerveMap (finish G) := by
    rw [Category.assoc, hF, lift_fst_assoc, reassoc_of% hrp]
    rfl
  let g' := sqE.lift _ _ hrF
  have hg' : g' ≫ pullback.snd q _ = Z.ι ≫ snd _ _ := sqE.lift_snd _ _ _
  have hg'a : g' ≫ pullback.fst q _ =
    CartesianMonoidalCategory.lift r (Z.ι ≫ fst _ _ ≫ snd _ _) ≫ F := sqE.lift_fst _ _ _
  have hrg : ∀ (z : (Z : SSet.{u}) _⦋1⦌) (x : T _⦋0⦌), IsCoCartesianEdge p z.1.1.1 →
      z.1.1.2 = T.σ 0 x →
      IsCoCartesianEdge (pullback.snd q (nerveMap (finish G))) (g'.app _ z) := by
    intro z x hz hx
    refine .of_isPullback sqE ((congrArg (IsCoCartesianEdge q) ?_).mp (hFc x _ (hrc z hz)))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hg'a (op ⦋1⦌)) z).symm
    exact congrArg (fun y => F.app (op ⦋1⦌) (r.app _ z, y)) ((const_app_one _ _).trans hx.symm)
  -- they are coCartesian sections, so they come from a functor to `q`
  obtain ⟨Φ, hΦ, hΦτ, hΦc⟩ := Tori.exists_map_through_fibrewiseImage (a := lift g' hg')
    (lift_proj g hg) (isCoCartesianFibration_proj (π := start G) hpE) hq hτ hff
    (isIsofibration_of_isCoCartesianFibration hq) (lift_proj g hg) (Category.comp_id _)
    fun v => him _ fun y hy => by
      have e := σ_naturality_apply (lift g' hg') 0 v
      have hy' := hy.trans (congrArg ((proj _ _).app _) e.symm)
      exact (congrArg (IsCoCartesianEdge _) ((eval_congr e.symm rfl hy hy').trans
        (eval_lift g' hg' _ y hy' hy'.symm))).mpr (hrg ⟨((M ⊗ T : SSet.{u}).σ 0 v, y), hy'.symm⟩
          v.2 (isCoCartesianEdge_σ hp.1 v.1) rfl)
  refine ⟨Φ, hΦ, fun x e he => ?_, ?_⟩
  · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hΦc (e, T.σ 0 x)
      (isCoCartesianEdge_lift hpE g' hg' _ fun f h _ => hrg ⟨_, h⟩ x he rfl))
    exact congrArg (fun y => Φ.app (op ⦋1⦌) (e, y)) (const_app_one _ _).symm
  -- the values at the identity arrows
  have hc := CatTransfer.areNaturallyEquivalentOver_comp_left (i ▷ T) hΦτ
  rw [← Category.assoc] at hc
  let y : M' ⊗ T ⟶ nerve (Comma (𝟭 O) G) := fst _ _ ≫ p' ≫ nerveMap (identities G)
  have hy : i ▷ T ≫ fst M T ≫ p = y ≫ nerveMap (start G) := by
    rw [whiskerRight_fst_assoc, sq.w]
    rfl
  have hy₁ : ((i ▷ T ≫ Φ) ≫ lift g hg) ≫ proj _ _ = y ≫ nerveMap (start G) := by
    rw [Category.assoc, Category.assoc, lift_proj, hΦ, lift_proj, hy]
  have := hq.1
  have hv := (areNaturallyEquivalentOver_valueMap hpE.1 hc y hy₁ hy).comp_of_comm
    (q := q) (pullback.fst _ _) (nerveMap (finish G)) sqE.w
  obtain ⟨c₁, hc₁, hc₁g⟩ := exists_comp_eq_valueMap hg (i ▷ T ≫ Φ) y hy₁
  obtain ⟨c₂, hc₂, hc₂g⟩ := exists_comp_eq_valueMap hg' (i ▷ T) y hy
  have h₁ := areNaturallyEquivalentOver_identities hq hH hHc c₁ (fst _ _ ≫ p')
    (by rw [reassoc_of% hc₁, lift_snd]; rfl)
  have h₂ := areNaturallyEquivalentOver_identities hp hH' hHc' c₂ (fst _ _ ≫ p')
    (by rw [reassoc_of% hc₂, lift_snd]; rfl)
  rw [← hc₁g, ← hc₂g, Category.assoc, Category.assoc, hg'a] at hv
  rw [hH₀, hH₁, reassoc_of% hc₁, lift_fst] at h₁
  rw [hH₀', hr, reassoc_of% hc₂, lift_fst_assoc, whiskerRight_fst, ← Category.assoc c₂] at h₂
  have hd₂ : c₂ ≫ Z.ι ≫ snd _ _ = y := by rw [reassoc_of% hc₂, lift_snd]
  have h₃ := areNaturallyEquivalentOver_lift_comp (hp.of_isPullback sq) hq hF hFc
    (areNaturallyEquivalentOver_of_isPullback sq hp (by
      rw [Category.assoc, hrp, ← Category.assoc c₂]
      exact (congrArg (· ≫ nerveMap (Comma.snd (𝟭 O) G)) hd₂).symm) h₂) (snd _ _)
  have e : c₂ ≫ CartesianMonoidalCategory.lift r (Z.ι ≫ fst _ _ ≫ snd _ _) ≫ F =
      CartesianMonoidalCategory.lift (c₂ ≫ r) (snd _ _) ≫ F := by
    rw [comp_lift_assoc, reassoc_of% hc₂, lift_fst_assoc, whiskerRight_snd]
  rw [lift_fst_snd, Category.id_comp] at h₃
  rw [e] at hv
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hq hv
      (CatTransfer.areNaturallyEquivalentOver_symm hq h₃))

/-- **Uniqueness.**  Families of functors over `O` that keep coCartesian edges are equivalent if
their restrictions to `P` are. -/
theorem areNaturallyEquivalentOver_of_restriction (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (sq : IsPullback i p' p (nerveMap G))
    (h : ∀ o : O, MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (StructuredArrow.toUnder o G))) {T : SSet.{u}} {Φ Φ' : M ⊗ T ⟶ N}
    (hΦ : Φ ≫ q = fst _ _ ≫ p) (hΦ' : Φ' ≫ q = fst _ _ ≫ p)
    (hc : ∀ x : T _⦋0⦌, KeepsCoCartesian p q
      (CartesianMonoidalCategory.lift (𝟙 M) (SSet.const x) ≫ Φ))
    (hc' : ∀ x : T _⦋0⦌, KeepsCoCartesian p q
      (CartesianMonoidalCategory.lift (𝟙 M) (SSet.const x) ≫ Φ'))
    (hres : AreNaturallyEquivalentOver q (i ▷ T ≫ Φ) (i ▷ T ≫ Φ')) :
    AreNaturallyEquivalentOver q Φ Φ' := by
  obtain ⟨g, hg, H, hH, hH₀, hH₁, hHc, hτ, hff, -⟩ := exists_embedding hq h
  have sqE := IsPullback.of_hasPullback q (nerveMap (finish G))
  have hpE := hq.of_isPullback sqE
  refine areNaturallyEquivalentOver_of_fibrewise (lift_proj g hg)
    (isCoCartesianFibration_proj (π := start G) hpE) hq hτ hff ?_
  let Z := matchedPairs (fst M T ≫ p) (nerveMap (start G))
  obtain ⟨H', r, hH', hH₀', hr, -, hHc', -⟩ := exists_transport_to_part hp sq
    (Z.ι ≫ fst _ _ ≫ fst _ _) (Z.ι ≫ snd _ _)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2)
  -- the sections of a functor are its values on the part over `P`
  have key : ∀ (Ψ : M ⊗ T ⟶ N) (hΨ : Ψ ≫ q = fst _ _ ≫ p) (hΨc : ∀ x : T _⦋0⦌,
      KeepsCoCartesian p q (CartesianMonoidalCategory.lift (𝟙 M) (SSet.const x) ≫ Ψ)),
      ∃ (g' : (Z : SSet.{u}) ⟶ pullback q (nerveMap (finish G))) (hg' : g' ≫ pullback.snd q _ =
        Z.ι ≫ snd _ _), Ψ ≫ lift g hg = lift g' hg' ∧ AreNaturallyEquivalentOver q
          (g' ≫ pullback.fst q _)
          (CartesianMonoidalCategory.lift r (Z.ι ≫ fst _ _ ≫ snd _ _) ≫ i ▷ T ≫ Ψ) := by
    intro Ψ hΨ hΨc
    have hz {n : SimplexCategoryᵒᵖ} (v : (M ⊗ T : SSet.{u}).obj n) :
        q.app n (Ψ.app n v) = (fst M T ≫ p).app n v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hΨ n) v
    let c : (Z : SSet.{u}) ⟶ (matchedPairs q (nerveMap (start G)) : SSet.{u}) :=
      Subcomplex.lift (Z.ι ≫ Ψ ▷ _) (by
        rintro n _ ⟨x, rfl⟩
        exact (hz x.1.1).trans x.2)
    have hc : c ≫ (matchedPairs q (nerveMap (start G))).ι = Z.ι ≫ Ψ ▷ _ := rfl
    have hcg : (c ≫ g) ≫ pullback.snd q _ = Z.ι ≫ snd _ _ := by
      rw [Category.assoc, hg, reassoc_of% hc, whiskerRight_snd]
    have hcH : ι₀ ≫ CartesianMonoidalCategory.lift H' (fst _ _ ≫ Z.ι ≫ fst _ _ ≫ snd _ _) ≫ Ψ =
        ι₀ ≫ c ▷ Δ[1] ≫ H := by
      rw [comp_lift_assoc, ι₀_fst_assoc, hH₀', ι₀_comp_assoc, hH₀, reassoc_of% hc,
        whiskerRight_fst, ← comp_lift_assoc, ← comp_lift, lift_fst_snd, Category.comp_id]
    have := hq.1
    have key := hq.areNaturallyEquivalentOver_ends (c ▷ Δ[1] ≫ H)
      (CartesianMonoidalCategory.lift H' (fst _ _ ≫ Z.ι ≫ fst _ _ ≫ snd _ _) ≫ Ψ)
      (by
        rw [Category.assoc, hH, Category.assoc, hΨ, lift_fst_assoc, hH', ← comp_whiskerRight_assoc,
          reassoc_of% hc, whiskerRight_snd])
      (fun k => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hHc _)
      (fun k => isCoCartesianEdge_component hΨc (hHc' k) _)
      (hcH ▸ CatTransfer.areNaturallyEquivalentOver_rfl _)
    rw [ι₁_comp_assoc, hH₁, comp_lift_assoc, ι₁_fst_assoc, hr] at key
    refine ⟨c ≫ g, hcg, hom_ext hΨ fun {n} v y h₁ h₂ => ?_, ?_⟩
    · exact (eval_lift g hg (Ψ.app n v) y h₁ h₁.symm).trans
        (eval_lift (c ≫ g) hcg v y h₂ h₂.symm).symm
    · rwa [Category.assoc, lift_whiskerRight_assoc]
  obtain ⟨g₁, hg₁, e₁, h₁⟩ := key Φ hΦ hc
  obtain ⟨g₂, hg₂, e₂, h₂⟩ := key Φ' hΦ' hc'
  rw [e₁, e₂]
  refine areNaturallyEquivalentOver_lift hg₁ hg₂ hpE
    (areNaturallyEquivalentOver_of_isPullback sqE hq (hg₁.trans hg₂.symm) ?_)
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h₁
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ hres)
      (CatTransfer.areNaturallyEquivalentOver_symm hq h₂))

/-- **Restriction along a functor of the bases** is an equivalence between the functors that keep
coCartesian edges, into a family that is right Kan extended along it. -/
theorem isEquivalence_restrict (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (sq : IsPullback i p' p (nerveMap G))
    (h : ∀ o : O, MarkedPair.Descends q (nerveMap (Under.forget o))
      (nerveMap (StructuredArrow.toUnder o G)))
    (hi : ∀ F : M ⟶ N, F ≫ q = p → KeepsCoCartesian p q F → KeepsCoCartesian p' q (i ≫ F)) :
    IsEquivalence (sectionsPrecomposition (P := KeepsCoCartesian p' q)
      (Q := KeepsCoCartesian p q) (E := N) sq.w hi) := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  have key : ∀ {m : M' ⟶ nerve O} (hm : i ≫ p = m) (_ : m = p' ≫ nerveMap G),
      IsEquivalence (sectionsPrecomposition (P := KeepsCoCartesian p' q)
        (Q := KeepsCoCartesian p q) (E := N) hm hi) := by
    rintro _ rfl hm
    let T := sectionsWith q (i ≫ p) (KeepsCoCartesian p' q)
    have hTF : MonoidalClosed.uncurry T.ι ≫ q = fst _ _ ≫ p' ≫ nerveMap G := by
      rw [← hm]
      exact uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : T ≤ sections q _))
    have hTc : ∀ x : (T : SSet.{u}) _⦋0⦌, KeepsCoCartesian p' q (CartesianMonoidalCategory.lift
        (𝟙 M') (SSet.const x) ≫ MonoidalClosed.uncurry T.ι) := fun x => by
      rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (sectionsWith_vertex x).2
    obtain ⟨Φ, hΦ, hΦc, hΦr⟩ := exists_extension hp hq sq h _ hTF hTc
    have hP (F : M ⟶ N) : homVertexEquiv M N F ∈
        {x | KeepsCoCartesian p q ((homVertexEquiv M N).symm x)} ↔ KeepsCoCartesian p q F := by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_of_extension i p
      {x | KeepsCoCartesian p q ((homVertexEquiv M N).symm x)}
      {x | KeepsCoCartesian p' q ((homVertexEquiv M' N).symm x)}
      (fun φ hφ hφc => by
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
        exact hi φ hφ ((hP φ).1 hφc)) Φ hΦ (fun t => (hP _).2 (hΦc t)) hΦr
      fun G₁ G₂ h₁ h₂ hc₁ hc₂ => areNaturallyEquivalentOver_of_restriction hp hq sq h h₁ h₂
        (fun x => (hP _).1 (hc₁ x)) fun x => (hP _).1 (hc₂ x)
    have e : R = sectionsPrecomposition (P := KeepsCoCartesian p' q)
        (Q := KeepsCoCartesian p q) (E := N) rfl hi :=
      (cancel_mono (sectionsWith q (i ≫ p) (KeepsCoCartesian p' q)).ι).1 hR
    exact e ▸ hRe
  exact key sq.w rfl

end InfinityCat.KanRestriction

end
