import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# Sections below a level

Marked sections over a chain extend from a class of sets of levels that contains those up to `k`
to all parts of level at most `k`, and an edge between parts of level at most `k` goes to a
coCartesian edge when those between parts with all levels up to `k` do.

## Main results

* `LanglandsSpectral.extendsFixing_lowParts`
* `LanglandsSpectral.isCoCartesianEdge_of_lowParts`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (σ : ComposableArrows O n)
  {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B] (hW : leftFibrations (lift ω β))
  (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p) {k : Fin (n + 1)}

include hW hp hpart

/-- **Extension to the parts of low level.** Sections over a chain extend from the parts with
levels in a class split below `k` to all parts of level at most `k`. -/
theorem extendsFixing_lowParts {𝒮 : LowerSet (Finset (Fin (n + 1)))} (h𝒮 : IsSplitBelow k 𝒮)
    {P₀ : (partPoints ω σ).Subcomplex} (d : (P₀ : SSet.{w}) ⟶ E)
    (hP₀ : P₀ ≤ (levelsIn σ 𝒮).preimage (pullback.fst _ ω)) :
    ExtendsFixing p (partPoints.base ω β σ) (levelEdges ω σ) d
      ((levelsIn σ 𝒮).preimage (pullback.fst _ ω))
      ((levelsIn σ 𝒮).preimage (pullback.fst _ ω) ⊔
        (partsIn σ (lowParts k)).preimage (pullback.fst _ ω)) := by
  let P : (partPoints ω σ).Subcomplex := (levelsIn σ 𝒮).preimage (pullback.fst _ ω)
  let Q : (partPoints ω σ).Subcomplex :=
    P ⊔ (partsIn σ (lowParts k)).preimage (pullback.fst _ ω)
  refine ⟨hP₀, le_sup_left, fun T T' f hf _ => ?_⟩
  -- the points over the target, with the lifts of the moves
  let q₀ := toPartsBase ω β σ T
  let C : SSet.{w} := (over T Q : SSet.{w})
  let q : C ⟶ nerve (SubOperation π σ) ⊗ (B ⊗ T) := (over T Q).ι ≫ q₀
  let D : Set ((B ⊗ T) _⦋1⦌) := {e | ∃ t, e.2 = T.σ 0 t}
  let incl : ∀ b : Fin (π.obj (σ.obj k)).card, (pointsOverParts q (throughPosition b) : SSet.{w}) ⟶
      (pointsOverParts q₀ (throughPosition b) : SSet.{w}) := fun b =>
    Subcomplex.lift ((pointsOverParts q (throughPosition b)).ι ≫ (over T Q).ι) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)
  choose H₀ hH₀ using fun b : Fin (π.obj (σ.obj k)).card => exists_lift_move q₀
    (leftFibrations_toPartsBase ω β σ T hW) (isMove_throughMap (b := b))
  let H : ∀ b : Fin (π.obj (σ.obj k)).card,
      (pointsOverParts q (throughPosition b) : SSet.{w}) ⊗ Δ[1] ⟶ C := fun b =>
    Subcomplex.lift (incl b ▷ Δ[1] ≫ H₀ b) (by
      rintro Δ _ ⟨x, rfl⟩
      exact Or.inr ((hH₀ b).mem_pointsOverParts ((incl b ▷ Δ[1]).app Δ x)
        (fun y _ => (throughMap_level y).le.trans y.2.1) fun i => (x.1.2 i).1))
  have hH : ∀ b, IsMoveLift q isMove_throughMap (H b) := fun b =>
    ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hH₀ b).start Δ) ((incl b).app Δ x))),
    NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      (hH₀ b).over_app ((incl b ▷ Δ[1]).app Δ x))⟩
  let R := splitRegion q 𝒮 ∅ (T'.preimage (snd B T))
  let toRim : (R : SSet.{w}) ⟶ (rim P Q T' : SSet.{w}) :=
    Subcomplex.lift (R.ι ≫ (over T Q).ι) (by
      rintro Δ _ ⟨⟨x, hx⟩, rfl⟩
      refine mem_rim.2 ⟨x.2, ?_⟩
      rcases hx with (h | h) | h
      · exact Or.inr h
      · exact (h 0).elim
      · exact Or.inl h)
  have hf' : IsPartsSection q (fst B T) p D (toRim ≫ f) :=
    ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
      (hf.app_eq (toRim.app Δ x)).trans rfl),
      fun e he => hf.edge (toRim.app _ e) he.1 he.2⟩
  obtain ⟨F₁, hF₁, hF₁f⟩ := hf'.exists_lowExtension H hH hp hpart h𝒮 (fun _ _ _ h => h.elim)
    (fun t => (⟨t.2, rfl⟩ : ∃ s, ((B ⊗ T).σ 0 t).2 = T.σ 0 s))
  let P' : (C : SSet.{w}).Subcomplex := (over T P).preimage (over T Q).ι
  obtain ⟨F₂, hF₂f, hF₂l⟩ := exists_desc_sup P' (pointsOverParts q (lowParts k))
    (Subcomplex.lift (P'.ι ≫ (over T Q).ι) (by
      rintro Δ _ ⟨⟨x, hx⟩, rfl⟩
      exact mem_rim.2 ⟨x.2, Or.inr hx⟩) ≫ f) F₁
    fun Δ x h h' => (hF₁f Δ x h' (Or.inl (Or.inl h))).symm
  have hcover : ∀ {Δ : SimplexCategoryᵒᵖ} (x : C.obj Δ),
      x ∈ (P' ⊔ pointsOverParts q (lowParts k)).obj Δ := fun x => x.2
  let F : C ⟶ E := Subcomplex.lift (𝟙 C) (fun Δ x _ => hcover x) ≫ F₂
  refine ⟨F, ⟨NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_),
    fun e hM he => ?_⟩, fun Δ x hx => ?_⟩
  · change p.app Δ (F₂.app Δ ⟨x, hcover x⟩) = (partPoints.base ω β σ).app Δ x.1.1
    rcases hcover x with h | h
    · exact (congrArg (p.app Δ) (hF₂f Δ x h)).trans (hf.app_eq _)
    · exact (congrArg (p.app Δ) (hF₂l Δ x h)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hF₁.comp Δ) ⟨x, h⟩)
  · change IsCoCartesianEdge p (F₂.app _ ⟨e, hcover e⟩)
    rcases hcover e with h | h
    · exact (congrArg (IsCoCartesianEdge p) (hF₂f _ e h)).mpr
        (hf.edge ⟨e.1, mem_rim.2 ⟨e.2, Or.inr h⟩⟩ hM he)
    · exact (congrArg (IsCoCartesianEdge p) (hF₂l _ e h)).mpr (hF₁.edge ⟨e, h⟩ ⟨hM, he⟩)
  · change F₂.app Δ ⟨⟨x, hx.1⟩, _⟩ = _
    rcases hcover (⟨x, hx.1⟩ : C.obj Δ) with h | h
    · exact hF₂f Δ _ h
    · refine (hF₂l Δ _ h).trans (hF₁f Δ ⟨x, hx.1⟩ h ?_)
      exact (mem_rim.1 hx).2.elim Or.inr fun h' => Or.inl (Or.inl h')

/-- **Edges of low level.** An edge between parts of level at most `k` goes to a coCartesian edge
under a section that sends those between parts with all levels up to `k` to coCartesian ones. -/
theorem isCoCartesianEdge_of_lowParts {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s)
    (hlow : ∀ e : (partPoints ω σ) _⦋1⦌, levelsOf ω σ e ⊆ Finset.Iic k →
      IsCoCartesianEdge p (s.app _ e))
    (e : (partPoints ω σ) _⦋1⦌) (he : ∀ i, (partAt ω σ e i).level ≤ k) :
    IsCoCartesianEdge p (s.app _ e) := by
  by_cases hlev : levelsOf ω σ e ⊆ Finset.Iic k
  · exact hlow e hlev
  let q := toPartsBase ω β σ Δ[0]
  let D : Set ((B ⊗ Δ[0]) _⦋1⦌) := Set.univ
  choose H hH using fun b : Fin (π.obj (σ.obj k)).card => exists_lift_move q
    (leftFibrations_toPartsBase ω β σ Δ[0] hW) (isMove_throughMap (b := b))
  let 𝒮 : LowerSet (Finset (Fin (n + 1))) := LowerSet.Iic (Finset.Iic k)
  have h𝒮 : IsSplitBelow k 𝒮 :=
    ⟨subset_refl (Finset.Iic k), fun S hS =>
    Finset.insert_subset (Finset.mem_Iic.2 le_rfl) hS⟩
  let e' : (lowPoints q k) _⦋1⦌ := ⟨(e, stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)), he⟩
  have hx : e'.1 ∉ (splitRegion q 𝒮 (∅ : Set (SubOperation π σ))
      (⊥ : (B ⊗ Δ[0]).Subcomplex)).obj _ := by
    rintro ((h | h) | h)
    · exact hlev h
    · exact h 0
    · exact h
  have := quasicategory_tensor_NFin B
  let Φ : branches q k ⟶ E := branchMap H hH ≫ fst _ _ ≫ s
  have hΦ : Φ ≫ p = branchMap H hH ≫ partsBase q (fst B Δ[0]) := by
    rw [Category.assoc, Category.assoc, hs.1]
    rfl
  have hσ : ∀ z : (lowPoints q k) _⦋0⦌, ((lowPoints q k).σ 0 z).1 ∈ levelMarking q D :=
    fun z => ⟨by
      change ((q.app _ ((partPoints ω σ ⊗ Δ[0]).σ 0 z.1)).1.obj 0).level =
        ((q.app _ ((partPoints ω σ ⊗ Δ[0]).σ 0 z.1)).1.obj 1).level
      rw [σ_naturality_apply q]
      rfl, trivial⟩
  refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_centre hp _
    (isStablyExtendable_cell (ρ := fst B Δ[0]) H hH hpart e' (last_throughPosition h𝒮 e' hx))
    (cellMap e' ≫ Φ) (by rw [Category.assoc, hΦ]) (fun i t => ?_) fun i => ?_)
  · change s.app _ ((fst _ _ : partPoints ω σ ⊗ Δ[0] ⟶ _).app _ ((branchMap H hH).app _ _)) = _
    let y := (cellMap e').app _
      ((InfinityCat.Star.{w} _).σ 0 (Star.centre _), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    change s.app _ ((branchMap H hH).app _ y).1 = _
    rw [show (branchMap H hH).app _ y = y.1.1.1 from branchValue_of_none H y (by
      refine (vertexAt_starEmbedding _ _ _).trans ?_
      rfl)]
    exact congrArg (fun z : (lowPoints q k) _⦋1⦌ => s.app _ z.1.1) (yonedaEquiv_symm_app_id e')
  · let y := (cellMap e').app _ ((Star.rayEdge i).edge, (Δ[1] : SSet.{w}).σ 0 t)
    refine hs.2 _ (branchMap_mem_levelMarking (D := D) H hH y (b := cellPosition e' i) ?_ ?_).1
    · refine (vertexAt_starEmbedding _ _ _).trans ?_
      rfl
    · change ((SSet.yonedaEquiv.symm e').app _ ((Δ[1] : SSet.{w}).σ 0 t)).1 ∈ _
      rw [σ_naturality_apply (SSet.yonedaEquiv.symm e') 0 t]
      exact hσ _
  · let y := (cellMap e').app _
      ((InfinityCat.Star.{w} _).σ 0 (Star.leaf i), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hy : y.1.2 ∈ (Star.points Star.leaf).obj _ := by
      have hy₂ : y.1.2 = (InfinityCat.Star.{w} _).σ 0 (Star.leaf (cellPosition e' i)) := by
        refine (σ_naturality_apply (starEmbedding (cellPosition e')) 0 _).trans ?_
        rw [starEmbedding_leaf]
      rw [hy₂]
      exact (le_iSup (fun b => Subcomplex.ofSimplex (Star.leaf b)) (cellPosition e' i)) _
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
    have h := branchMap_mem_splitRegion (L := ∅) (B₀ := (⊥ : (B ⊗ Δ[0]).Subcomplex)) H hH h𝒮
      (fun _ _ _ h => h.elim) y (Or.inr hy)
    refine hlow _ ?_
    rcases h with (h | h) | h
    · exact h
    · exact (h 0).elim
    · exact h.elim

end LanglandsSpectral
