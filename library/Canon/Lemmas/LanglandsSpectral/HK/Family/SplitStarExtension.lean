import Canon.Lemmas.InfinityCat.MarkedCylinderSkeleton
import Canon.Lemmas.LanglandsSpectral.HK.Family.AttachCells
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitCells

/-!
# Extension over the parts below a level

Sections over the points of a region split at a level `k`, coCartesian where the level stays,
extend to the points over the parts of level at most `k`: on the branches they extend cell by cell
from the ends, which lie in the region.

## Main definitions and results

* `LanglandsSpectral.IsPartsSection`
* `LanglandsSpectral.IsPartsSection.exists_lowExtension`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
variable {B B' C E : SSet.{w}} (q : C ⟶ nerve (SubOperation π σ) ⊗ B') (ρ : B' ⟶ B)
  (p : E ⟶ B ⊗ NFin.{w}) (D : Set (B' _⦋1⦌))

/-- A map on points over the parts that lies over their base and sends the edges along which the
level stays, with image in `D`, to coCartesian edges. -/
structure IsPartsSection {R : C.Subcomplex} (f : (R : SSet.{w}) ⟶ E) : Prop where
  /-- The map lies over the base. -/
  comp : f ≫ p = R.ι ≫ partsBase q ρ
  /-- The edges along which the level stays go to coCartesian edges. -/
  edge : ∀ e : (R : SSet.{w}) _⦋1⦌, e.1 ∈ levelMarking q D → IsCoCartesianEdge p (f.app _ e)

variable {k : Fin (n + 1)} {q ρ p D}
variable (H : ∀ b : Fin (π.obj (σ.obj k)).card,
  (pointsOverParts q (throughPosition b) : SSet.{w}) ⊗ Δ[1] ⟶ C)
  (hH : ∀ b, IsMoveLift q isMove_throughMap (H b))

/-- The branches over a simplicial set of low points, with all ends. -/
abbrev branchOver (R : (lowPoints q k).Subcomplex) : (branches q k).Subcomplex :=
  (R.unionProd (Star.points Star.leaf)).preimage (branchPart q k).ι

/-- A level edge with image in `D` has branches with the same property. -/
theorem branchMap_mem_levelMarking (y : (branches q k) _⦋1⦌) {b : Fin (π.obj (σ.obj k)).card}
    (hy : Star.vertexAt y.1.2 (Fin.last 1) = some ⟨b⟩)
    (he : y.1.1.1 ∈ levelMarking q D) : (branchMap H hH).app _ y ∈ levelMarking q D := by
  have hlev : ∀ i, ((q.app _ ((branchMap H hH).app _ y)).1.obj i).level =
      ((q.app _ y.1.1.1).1.obj i).level := fun i => by
    rw [obj_branchMap H hH y (mem_pointsOverParts_of_last y hy) (Or.inr hy) i, moveObj]
    split_ifs
    · rfl
    · exact throughMap_level _
  refine ⟨(hlev 0).trans (Eq.trans he.1 (hlev 1).symm), ?_⟩
  rw [snd_branchMap]
  exact he.2

variable {𝒮 : LowerSet (Finset (Fin (n + 1)))} {L : Set (SubOperation π σ)} {B₀ : B'.Subcomplex}
variable (f : (splitRegion q 𝒮 L B₀ : SSet.{w}) ⟶ E) (p)

/-- A map on branches over the base of their values, coCartesian along the rays and prescribed by
`f` over the region and at the ends. -/
structure IsBranchSection {R : (lowPoints q k).Subcomplex}
    (F : (branchOver R : SSet.{w}) ⟶ E) : Prop where
  /-- The map lies over the base. -/
  comp : F ≫ p = (branchOver R).ι ≫ branchMap H hH ≫ partsBase q ρ
  /-- The rays go to coCartesian edges. -/
  ray : ∀ (y : (branchOver R : SSet.{w}) _⦋1⦌) (z : (lowPoints q k) _⦋0⦌)
    (b : Fin (π.obj (σ.obj k)).card), y.1.1.1 = (lowPoints q k).σ 0 z →
      y.1.1.2 = (Star.rayEdge b).edge → IsCoCartesianEdge p (F.app _ y)
  /-- Over the region and at the ends the values are those of `f`. -/
  agree : ∀ (d : SimplexCategoryᵒᵖ) (y : (branchOver R : SSet.{w}).obj d),
    (y.1.1.1.1 ∈ (splitRegion q 𝒮 L B₀).obj d ∨ y.1.1.2 ∈ (Star.points Star.leaf).obj d) →
      ∀ hy : (branchMap H hH).app d y.1 ∈ (splitRegion q 𝒮 L B₀).obj d,
        F.app d y = f.app d ⟨_, hy⟩

variable {f p}

/-- The part of the low points in the region. -/
abbrev lowRegion (q : C ⟶ nerve (SubOperation π σ) ⊗ B') (k : Fin (n + 1))
    (𝒮 : LowerSet (Finset (Fin (n + 1)))) (L : Set (SubOperation π σ)) (B₀ : B'.Subcomplex) :
    (lowPoints q k).Subcomplex :=
  (splitRegion q 𝒮 L B₀).preimage (pointsOverParts q (lowParts k)).ι

/-- The values of `f` on the branches over the region. -/
theorem exists_branchSection_lowRegion (h𝒮 : IsSplitBelow k 𝒮)
    (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L) (hD : ∀ t, B'.σ 0 t ∈ D)
    (hf : IsPartsSection q ρ p D f) :
    ∃ F : (branchOver (lowRegion q k 𝒮 L B₀) : SSet.{w}) ⟶ E,
      IsBranchSection (ρ := ρ) p H hH f F := by
  let toU : (branchOver (lowRegion q k 𝒮 L B₀) : SSet.{w}) ⟶ (splitRegion q 𝒮 L B₀ : SSet.{w}) :=
    Subcomplex.lift ((branchOver (lowRegion q k 𝒮 L B₀)).ι ≫ branchMap H hH) (by
      rintro d _ ⟨x, rfl⟩
      exact branchMap_mem_splitRegion H hH h𝒮 hL x.1
        ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).symm)
  refine ⟨toU ≫ f, ⟨?_, fun y z b hz hb => ?_, fun d y _ _ => rfl⟩⟩
  · rw [Category.assoc, hf.comp]
    rfl
  · refine hf.edge (toU.app _ y) (branchMap_mem_levelMarking H hH y.1 (b := b)
      (by rw [hb, vertexAt_rayEdge]; rfl) ?_)
    rw [hz]
    change C.σ 0 z.1 ∈ _
    refine ⟨?_, ?_⟩
    · change ((q.app _ (C.σ 0 z.1)).1.obj 0).level = ((q.app _ (C.σ 0 z.1)).1.obj 1).level
      rw [σ_naturality_apply q]
      rfl
    · rw [σ_naturality_apply q]
      exact hD _

variable [Quasicategory B]

/-- The branches extend over the next skeleton of the low points. -/
theorem IsBranchSection.exists_step (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (h𝒮 : IsSplitBelow k 𝒮) {m : ℕ}
    {R : (lowPoints q k).Subcomplex} (hR₀ : lowRegion q k 𝒮 L B₀ ≤ R)
    (hR : (lowPoints q k).skeleton m ≤ R) {F : (branchOver R : SSet.{w}) ⟶ E}
    (hF : IsBranchSection (ρ := ρ) p H hH f F) :
    ∃ F' : (branchOver (R ⊔ (lowPoints q k).skeleton (m + 1)) : SSet.{w}) ⟶ E,
      IsBranchSection (ρ := ρ) p H hH f F' ∧ ∀ (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d)
        (hy : y ∈ (branchOver R).obj d)
        (hy' : y ∈ (branchOver (R ⊔ (lowPoints q k).skeleton (m + 1))).obj d),
          F'.app d ⟨y, hy'⟩ = F.app d ⟨y, hy⟩ := by
  have := quasicategory_tensor_NFin B
  have := hp.1
  let ι : Type w := {x : (lowPoints q k).nonDegenerate m // x.1 ∉ R.obj _}
  let A : ∀ x : ι, (InfinityCat.Star.{w} (cellPositions x.1.1).card ⊗ Δ[m]).Subcomplex :=
    fun x => (Star.points Star.leaf).unionProd ∂Δ[m]
  -- the rim of a cell lies where the map is given
  have hrim : ∀ (x : ι) {d : SimplexCategoryᵒᵖ}
      (z : (InfinityCat.Star.{w} (cellPositions x.1.1).card ⊗ Δ[m]).obj d),
      z ∈ (A x).obj d → (cellMap x.1.1).app d z ∈ (branchOver R).obj d := by
    intro x d z hz
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
    · exact Or.inr (hR _ ((MappingFamily.app_mem_skeleton_iff x.1 z.2).2 h))
    · refine Or.inl ?_
      simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at h ⊢
      obtain ⟨i, hi⟩ := h
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hi
      refine ⟨cellPosition x.1.1 i, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨θ, ?_⟩⟩
      change _ = (starEmbedding (cellPosition x.1.1)).app d z.1
      rw [← hθ, ← starEmbedding_leaf (cellPosition x.1.1) i]
      exact (NatTrans.naturality_apply (starEmbedding (cellPosition x.1.1)) θ.op _).symm
  let toR : ∀ x : ι, (A x : SSet.{w}) ⟶ (branchOver R : SSet.{w}) := fun x =>
    Subcomplex.lift ((A x).ι ≫ cellMap x.1.1) (by rintro d _ ⟨z, rfl⟩; exact hrim x z.1 z.2)
  have hcell : ∀ x : ι, ∃ G : InfinityCat.Star.{w} (cellPositions x.1.1).card ⊗ Δ[m] ⟶ E,
      (A x).ι ≫ G = toR x ≫ F ∧ G ≫ p = cellMap x.1.1 ≫ branchMap H hH ≫ partsBase q ρ ∧
      ∀ e ∈ markProd Set.univ (∅ : Set ((Δ[m] : SSet.{w}) _⦋1⦌)),
        IsCoCartesianEdge p (G.app _ e) := by
    intro x
    have hst := isStablyExtendable_cell (ρ := ρ) H hH hpart x.1.1
      (last_throughPosition h𝒮 x.1.1 fun h => x.2 (hR₀ _ h))
    have hmarks : ∀ e : (A x : SSet.{w}) _⦋1⦌,
        e.1 ∈ markProd Set.univ (∅ : Set ((Δ[m] : SSet.{w}) _⦋1⦌)) →
        IsCoCartesianEdge p ((toR x ≫ F).app _ e) := by
      rintro ⟨⟨s, t⟩, h⟩ (⟨-, t₀, ht⟩ | he)
      swap
      · exact absurd he.1 (Set.notMem_empty _)
      obtain rfl : t = _ := ht
      rcases Star.edge_cases s with ⟨v, rfl⟩ | ⟨i, rfl⟩
      · have hv : (v, t₀) ∈ (A x).obj (op ⦋0⦌) := by
          have := (A x).map (SimplexCategory.δ 0).op h
          exact (congrArg (· ∈ (A x).obj (op ⦋0⦌)) (show
            ((InfinityCat.Star.{w} _ ⊗ Δ[m]).δ 0 ((InfinityCat.Star.{w} _ ⊗ Δ[m]).σ 0 (v, t₀))) =
              (v, t₀) from
              δ_comp_σ_self_apply (i := 0) _)).mp this
        exact isCoCartesianEdge_app_σ hp.1 (toR x ≫ F) ⟨(v, t₀), hv⟩
      · refine hF.ray _ ((SSet.yonedaEquiv.symm x.1.1).app _ t₀) (cellPosition x.1.1 i) ?_ ?_
        · exact σ_naturality_apply (SSet.yonedaEquiv.symm x.1.1) 0 t₀
        · exact starEmbedding_ray (cellPosition x.1.1) i _
    have hcomp : (toR x ≫ F) ≫ p = (A x).ι ≫ cellMap x.1.1 ≫ branchMap H hH ≫ partsBase q ρ := by
      rw [Category.assoc, hF.comp]
      rfl
    cases m with
    | zero =>
      obtain ⟨G, hG, hGp, hGM⟩ := hst Δ[0] ∂Δ[0] (toR x ≫ F) (by
        rw [hcomp, ← Category.assoc (fst _ (Δ[0] : SSet.{w}))]
        have h : fst (InfinityCat.Star.{w} (cellPositions x.1.1).card) Δ[0] ≫
            lift (𝟙 _) (SSet.const (lastPoint 0)) = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
        rw [h, Category.id_comp]) hmarks
      refine ⟨G, hG, ?_, hGM⟩
      rw [hGp, ← Category.assoc]
      have h : fst (InfinityCat.Star.{w} (cellPositions x.1.1).card) Δ[0] ≫
          lift (𝟙 _) (SSet.const (lastPoint 0)) = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [h, Category.id_comp]
    | succ m =>
      exact hasMarkedExtensions_unionProd_boundary_of_last hp _ hst (toR x ≫ F) hcomp hmarks
  choose G hG hGp hGM using hcell
  -- outside the boundary a cell avoids the part already covered
  have hout : ∀ (x : ι) {d : SimplexCategoryᵒᵖ}
      (z : (InfinityCat.Star.{w} (cellPositions x.1.1).card ⊗ Δ[m]).obj d),
      (cellMap x.1.1).app d z ∈ (branchOver R).obj d → z ∈ (A x).obj d := by
    intro x d z hz
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
    · refine Or.inr ?_
      change (starEmbedding (cellPosition x.1.1)).app d z.1 ∈ _ at h
      simp only [Star.points, Subfunctor.iSup_obj, Set.mem_iUnion] at h ⊢
      obtain ⟨b, hb⟩ := h
      obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hb
      have hall : ∀ l, Star.vertexAt ((starEmbedding (cellPosition x.1.1)).app d z.1) l =
          some ⟨b⟩ := fun l => by rw [← hθ]; rfl
      obtain ⟨i, hi⟩ : ∃ i, Star.vertexAt z.1 (Fin.last _) = some ⟨i⟩ := by
        have h' := (vertexAt_starEmbedding (cellPosition x.1.1) z.1 (Fin.last _)).symm.trans
          (hall (Fin.last _))
        rcases hv : Star.vertexAt z.1 (Fin.last _) with _ | ⟨⟨i⟩⟩
        · rw [hv] at h'; exact absurd h' nofun
        · exact ⟨i, rfl⟩
      refine ⟨i, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const d.unop ⦋0⦌ 0, Star.simplex_ext fun l => ?_⟩⟩
      change (some ⟨i⟩ : Option (ULift.{w} (Fin _))) = Star.vertexAt z.1 l
      rcases hl : Star.vertexAt z.1 l with _ | ⟨⟨a⟩⟩
      · have h' := (vertexAt_starEmbedding (cellPosition x.1.1) z.1 l).symm.trans (hall l)
        rw [hl] at h'
        exact absurd h' nofun
      · have f : Star.vertexAt z.1 l ⟶ Star.vertexAt z.1 (Fin.last _) :=
          (z.1 : ComposableArrows _ _).map (homOfLE (Fin.le_last l))
        rw [hl] at f
        exact hi.symm.trans (Star.eq_some_of_hom f)
    · refine Or.inl (not_not.1 fun hn => x.2 ?_)
      obtain ⟨θ, hθ⟩ := stdSimplex.objEquiv.symm.surjective z.2
      rw [← hθ] at hn
      have hepi : Epi θ := SimplexCategory.epi_iff_surjective.2 (not_not.1 hn)
      have := isSplitEpi_of_epi θ
      have hx : (lowPoints q k).map θ.op x.1.1 ∈ R.obj d := by
        change (SSet.yonedaEquiv.symm x.1.1).app d z.2 ∈ R.obj d at h
        rw [← hθ] at h
        exact h
      have hsec : (lowPoints q k).map (section_ θ).op ((lowPoints q k).map θ.op x.1.1) ∈
          R.obj _ := R.map (section_ θ).op hx
      rwa [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id, Functor.map_id_apply]
        at hsec
  obtain ⟨K, hKR, hKcell⟩ := exists_desc_attach (branchOver R) (fun x : ι => cellMap x.1.1) F G
    (fun x d z hz => (ConcreteCategory.congr_hom (NatTrans.congr_app (hG x) d) ⟨z, hout x z hz⟩))
    (fun x x' d z z' hzz hz => by
      have hz₂ : z.2 ∉ (∂Δ[m] : (Δ[m] : SSet.{w}).Subcomplex).obj d := fun h =>
        hz (hrim x z ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)))
      obtain ⟨hxx, h₂⟩ := MappingFamily.eq_of_app_eq x.1 x'.1 z.2 z'.2
        (congrArg (fun y => y.1.1) hzz) hz₂
      obtain rfl : x = x' := Subtype.ext hxx
      obtain rfl : z = z' := Prod.ext (starEmbedding_app_injective
        ((cellPositions x.1.1).orderEmbOfFin rfl).injective d (congrArg (fun y => y.1.2) hzz)) h₂
      rfl)
  have hle : branchOver (R ⊔ (lowPoints q k).skeleton (m + 1)) ≤
      branchOver R ⊔ ⨆ x : ι, Subcomplex.range (cellMap x.1.1) := by
    intro d y hy
    by_cases hyR : y ∈ (branchOver R).obj d
    · exact Or.inl hyR
    refine Or.inr ?_
    have hy₁ : y.1.1 ∈ ((lowPoints q k).skeleton (m + 1)).obj d := by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h | h
      · exact absurd ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)) hyR
      · exact absurd ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)) hyR
      · exact h
    induction d using Opposite.rec with | _ d
    induction d using SimplexCategory.rec with | _ l
    obtain ⟨j, θ, hθ, z, hz⟩ := (lowPoints q k).exists_nonDegenerate y.1.1
    have hj : j < m + 1 := by
      have := isSplitEpi_of_epi θ
      have h : (lowPoints q k).map (section_ θ).op y.1.1 ∈
          ((lowPoints q k).skeleton (m + 1)).obj _ :=
        ((lowPoints q k).skeleton (m + 1)).map (section_ θ).op hy₁
      rw [hz, ← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
        Functor.map_id_apply] at h
      exact ((lowPoints q k).mem_skeleton_obj_iff_of_nonDegenerate z (m + 1)).1 h
    have hzR : z.1 ∉ R.obj _ := fun h => hyR ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (hz ▸ R.map θ.op h)))
    obtain rfl : j = m := le_antisymm (Nat.lt_succ_iff.1 hj) (not_lt.1 fun hlt =>
      hzR (hR _ ((lowPoints q k).mem_skeleton z.1 hlt)))
    obtain ⟨s, hs⟩ := mem_range_cellMap z.1 y (stdSimplex.objEquiv.symm θ) hz.symm
      (le_antisymm (Fin.le_last _) (by
        obtain ⟨a, ha⟩ := SimplexCategory.epi_iff_surjective.1 hθ (Fin.last j)
        exact ha.symm.le.trans (θ.toOrderHom.monotone (Fin.le_last a))))
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨⟨z, hzR⟩, (s, stdSimplex.objEquiv.symm θ), hs⟩
  refine ⟨Subcomplex.homOfLE hle ≫ K, ⟨?_, fun y z b hz hb => ?_, fun d y h hy => ?_⟩,
    fun d y hy hy' => hKR d y hy _⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    rcases hle d y.2 with h | h
    · exact (congrArg (p.app d) (hKR d y.1 h _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hF.comp d) ⟨y.1, h⟩)
    · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
      obtain ⟨x, s, hs⟩ := h
      have hmem : (cellMap x.1.1).app d s ∈
          (branchOver R ⊔ ⨆ x : ι, Subcomplex.range (cellMap x.1.1)).obj d := hs ▸ hle d y.2
      refine (congrArg (p.app d) ((congrArg (fun w => K.app d w)
        (Subtype.ext hs.symm : (⟨y.1, hle d y.2⟩ : {y // y ∈ _}) = ⟨_, hmem⟩)).trans
          (hKcell x d s hmem))).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hGp x) d) s).trans ?_
      exact congrArg (fun w => (branchMap H hH ≫ partsBase q ρ).app d w) hs
  · change IsCoCartesianEdge p (K.app _ ⟨y.1, hle _ y.2⟩)
    rcases hle _ y.2 with h | h
    · exact (congrArg (IsCoCartesianEdge p) (hKR _ y.1 h _)).mpr (hF.ray ⟨y.1, h⟩ z b hz hb)
    · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
      obtain ⟨x, ⟨s, t⟩, hs⟩ := h
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hs₂ : Star.vertexAt y.1.1.2 (Fin.last 1) = some ⟨b⟩ := by
          rw [hb, vertexAt_rayEdge]; rfl
        obtain ⟨t₀, ht⟩ : ∃ t₀, t = (Δ[0] : SSet.{w}).σ 0 t₀ :=
          ⟨stdSimplex.obj₀Equiv.symm 0,
            SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
        have hmem : (cellMap x.1.1).app _ (s, t) ∈
            (branchOver R ⊔ ⨆ x : ι, Subcomplex.range (cellMap x.1.1)).obj _ := hs ▸ hle _ y.2
        rw [(congrArg (fun w => K.app _ w)
          (Subtype.ext hs.symm : (⟨y.1, hle _ y.2⟩ : {y // y ∈ _}) = ⟨_, hmem⟩)).trans
            (hKcell x _ (s, t) hmem)]
        exact hGM x _ (Or.inl ⟨Set.mem_univ _, t₀, ht⟩)
      · have hR' : y.1 ∈ (branchOver R).obj _ := (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr (hz ▸ R.map (SimplexCategory.σ 0).op
            (hR _ ((lowPoints q k).mem_skeleton z hm))))
        exact (congrArg (IsCoCartesianEdge p) (hKR _ y.1 hR' _)).mpr
          (hF.ray ⟨y.1, hR'⟩ z b hz hb)
  · have h' : y.1 ∈ (branchOver R).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (h.symm.imp id fun hu => hR₀ _ hu)
    exact (hKR d y.1 h' _).trans (hF.agree d ⟨y.1, h'⟩ h hy)

/-- The centre of the branches. -/
def toCentre : lowPoints q k ⟶ branches q k :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (Star.centre _))) (by
    rintro d _ ⟨x, rfl⟩ i b h
    exact absurd h nofun)

/-- The value of the branches at the centre is the point. -/
theorem toCentre_branchMap :
    toCentre ≫ branchMap H hH = (pointsOverParts q (lowParts k)).ι :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    branchValue_of_none H _ rfl)

/-- Marked sections on the branches extend from the region and the ends to all branches. -/
theorem exists_branchExtension (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (h𝒮 : IsSplitBelow k 𝒮)
    (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L) (hD : ∀ t, B'.σ 0 t ∈ D)
    (hf : IsPartsSection q ρ p D f) :
    ∃ Φ : branches q k ⟶ E, Φ ≫ p = branchMap H hH ≫ partsBase q ρ ∧
      (∀ (y : (branches q k) _⦋1⦌) (z : (lowPoints q k) _⦋0⦌)
        (b : Fin (π.obj (σ.obj k)).card), y.1.1 = (lowPoints q k).σ 0 z →
        y.1.2 = (Star.rayEdge b).edge → IsCoCartesianEdge p (Φ.app _ y)) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d),
        (y.1.1.1 ∈ (splitRegion q 𝒮 L B₀).obj d ∨ y.1.2 ∈ (Star.points Star.leaf).obj d) →
        ∀ hy : (branchMap H hH).app d y ∈ (splitRegion q 𝒮 L B₀).obj d,
          Φ.app d y = f.app d ⟨_, hy⟩ := by
  let R : ℕ → (lowPoints q k).Subcomplex := fun m =>
    lowRegion q k 𝒮 L B₀ ⊔ (lowPoints q k).skeleton m
  have hR : Monotone R := fun a b hab =>
    sup_le_sup_left ((lowPoints q k).skeleton.monotone hab) _
  obtain ⟨F₀, hF₀⟩ := exists_branchSection_lowRegion H hH h𝒮 hL hD hf
  have hzero : R 0 ≤ lowRegion q k 𝒮 L B₀ := sup_le le_rfl (by
    change (⨆ (i : Fin 0) (x : (lowPoints q k).nonDegenerate i), Subcomplex.ofSimplex x.1) ≤ _
    exact iSup_le fun i => i.elim0)
  let Good := fun m => {F : (branchOver (R m) : SSet.{w}) ⟶ E //
    IsBranchSection (ρ := ρ) p H hH f F}
  have hmap : ∀ {a b : (lowPoints q k).Subcomplex}, a ≤ b → branchOver a ≤ branchOver b :=
    fun hab d y hy => (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).imp id fun h => hab _ h)
  have step : ∀ m (F : Good m), ∃ F' : Good (m + 1),
      ∀ (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d) (hy : y ∈ (branchOver (R m)).obj d),
        F'.1.app d ⟨y, hmap (hR (Nat.le_succ m)) _ hy⟩ = F.1.app d ⟨y, hy⟩ := by
    intro m F
    obtain ⟨F', hF', hF'F⟩ := F.2.exists_step H hH hp hpart h𝒮 (m := m) le_sup_left le_sup_right
    have hle : R (m + 1) ≤ R m ⊔ (lowPoints q k).skeleton (m + 1) :=
      sup_le (le_sup_left.trans le_sup_left) le_sup_right
    refine ⟨⟨Subcomplex.homOfLE (hmap hle) ≫ F', ⟨?_, fun y z b hz hb => ?_, fun d y h hy => ?_⟩⟩,
      fun d y hy => hF'F d y hy _⟩
    · rw [Category.assoc, hF'.comp]
      rfl
    · exact hF'.ray ⟨y.1, hmap hle _ y.2⟩ z b hz hb
    · exact hF'.agree d ⟨y.1, hmap hle _ y.2⟩ h hy
  choose next hnext using step
  let base : Good 0 := ⟨Subcomplex.homOfLE (hmap hzero) ≫ F₀,
    by rw [Category.assoc, hF₀.comp]; rfl,
    fun y z b hz hb => hF₀.ray ⟨y.1, hmap hzero _ y.2⟩ z b hz hb,
    fun d y h hy => hF₀.agree d ⟨y.1, hmap hzero _ y.2⟩ h hy⟩
  let seq : ∀ m, Good m := fun m => Nat.rec base next m
  have hseq : ∀ (a b : ℕ) (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d)
      (ha : y ∈ (branchOver (R a)).obj d) (hb : y ∈ (branchOver (R b)).obj d),
      (seq a).1.app d ⟨y, ha⟩ = (seq b).1.app d ⟨y, hb⟩ := by
    suffices hh : ∀ a b, a ≤ b → ∀ (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d)
        (ha : y ∈ (branchOver (R a)).obj d) (hb : y ∈ (branchOver (R b)).obj d),
        (seq a).1.app d ⟨y, ha⟩ = (seq b).1.app d ⟨y, hb⟩ by
      intro a b d y ha hb
      rcases le_total a b with hab | hab
      · exact hh a b hab d y ha hb
      · exact (hh b a hab d y hb ha).symm
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intros; rfl
    | succ b hab ih =>
      intro d y ha hb
      have hb' := hmap (hR hab) _ ha
      exact (ih d y ha hb').trans (hnext b (seq b) d y hb').symm
  obtain ⟨K, hK⟩ := exists_desc_iSup (fun m => branchOver (R m)) (fun m => (seq m).1)
    hseq
  have hmem : ∀ {d : SimplexCategoryᵒᵖ} (y : (branches q k).obj d),
      y ∈ (branchOver (R (d.unop.len + 1))).obj d := fun {d} y => by
    induction d using Opposite.rec with | _ d
    induction d using SimplexCategory.rec with | _ l
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (Or.inr ((lowPoints q k).mem_skeleton y.1.1 (Nat.lt_succ_self l))))
  let Φ : branches q k ⟶ E := Subcomplex.lift (𝟙 _) (fun d y _ => by
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨_, hmem y⟩) ≫ K
  have hΦ : ∀ (m : ℕ) (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d)
      (hy : y ∈ (branchOver (R m)).obj d), Φ.app d y = (seq m).1.app d ⟨y, hy⟩ :=
    fun m d y hy => hK m d y hy _
  refine ⟨Φ, ?_, fun y z b hz hb => ?_, fun d y h hy => ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    exact (congrArg (p.app d) (hΦ _ d y (hmem y))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (seq _).2.comp d) ⟨y, hmem y⟩)
  · exact (congrArg (IsCoCartesianEdge p) (hΦ _ _ y (hmem y))).mpr
      ((seq _).2.ray ⟨y, hmem y⟩ z b hz hb)
  · exact (hΦ _ d y (hmem y)).trans ((seq _).2.agree d ⟨y, hmem y⟩ h hy)

include hH in
/-- A level edge of low points outside the region has a coCartesian centre in an extension to the
branches. -/
theorem isCoCartesianEdge_toCentre (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (h𝒮 : IsSplitBelow k 𝒮)
    (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L)
    (hf : IsPartsSection q ρ p D f) (Φ : branches q k ⟶ E)
    (hΦp : Φ ≫ p = branchMap H hH ≫ partsBase q ρ)
    (hΦr : ∀ (y : (branches q k) _⦋1⦌) (z : (lowPoints q k) _⦋0⦌)
      (b : Fin (π.obj (σ.obj k)).card), y.1.1 = (lowPoints q k).σ 0 z →
      y.1.2 = (Star.rayEdge b).edge → IsCoCartesianEdge p (Φ.app _ y))
    (hΦf : ∀ (d : SimplexCategoryᵒᵖ) (y : (branches q k).obj d),
      (y.1.1.1 ∈ (splitRegion q 𝒮 L B₀).obj d ∨ y.1.2 ∈ (Star.points Star.leaf).obj d) →
      ∀ hy : (branchMap H hH).app d y ∈ (splitRegion q 𝒮 L B₀).obj d,
        Φ.app d y = f.app d ⟨_, hy⟩)
    (e : (lowPoints q k) _⦋1⦌) (heU : e.1 ∉ (splitRegion q 𝒮 L B₀).obj _)
    (he : e.1 ∈ levelMarking q D) : IsCoCartesianEdge p ((toCentre ≫ Φ).app _ e) := by
  have := quasicategory_tensor_NFin B
  have h := isCoCartesianEdge_centre hp _
    (isStablyExtendable_cell (ρ := ρ) H hH hpart e (last_throughPosition h𝒮 e heU))
    (cellMap e ≫ Φ) (by rw [Category.assoc, hΦp]) (fun i t => by
      refine hΦr _ ((SSet.yonedaEquiv.symm e).app _ t) (cellPosition e i) ?_ ?_
      · exact σ_naturality_apply (SSet.yonedaEquiv.symm e) 0 t
      · exact starEmbedding_ray (cellPosition e) i _)
    (fun i => ?_)
  · refine (congrArg (IsCoCartesianEdge p) ?_).mp h
    refine congrArg (fun w => Φ.app _ w) (Subtype.ext (Prod.ext ?_ ?_))
    · exact yonedaEquiv_symm_app_id e
    · refine (σ_naturality_apply (starEmbedding (cellPosition e)) 0 _).trans ?_
      rw [starEmbedding_centre]
      exact (const_app_one (A := lowPoints q k) (Star.centre.{w} _) e).symm
  · let y := (cellMap e).app _
      ((InfinityCat.Star.{w} _).σ 0 (Star.leaf i), stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hy₂ : y.1.2 = (InfinityCat.Star.{w} _).σ 0 (Star.leaf (cellPosition e i)) := by
      refine (σ_naturality_apply (starEmbedding (cellPosition e)) 0 _).trans ?_
      rw [starEmbedding_leaf]
    have hleaf : y.1.2 ∈ (Star.points Star.leaf).obj _ := by
      rw [hy₂]
      exact (le_iSup (fun b => Subcomplex.ofSimplex (Star.leaf b)) (cellPosition e i)) _
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
    have hy₁ : y.1.1 = e := yonedaEquiv_symm_app_id e
    change IsCoCartesianEdge p (Φ.app _ y)
    rw [hΦf _ y (Or.inr hleaf) (branchMap_mem_splitRegion H hH h𝒮 hL y (Or.inr hleaf))]
    refine hf.edge _ (branchMap_mem_levelMarking H hH y (b := cellPosition e i) ?_ ?_)
    · rw [hy₂]; rfl
    · rw [hy₁]; exact he

include H hH in
/-- **Extension over the parts of level at most `k`.** A section on a region split at `k` has an
extension to the points over the parts of level at most `k`. -/
theorem IsPartsSection.exists_lowExtension (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (h𝒮 : IsSplitBelow k 𝒮)
    (hL : ∀ y z : SubOperation π σ, (y ⟶ z) → y ∈ L → z ∈ L) (hD : ∀ t, B'.σ 0 t ∈ D)
    (hf : IsPartsSection q ρ p D f) :
    ∃ F : (pointsOverParts q (lowParts k) : SSet.{w}) ⟶ E, IsPartsSection q ρ p D F ∧
      ∀ (d : SimplexCategoryᵒᵖ) (x : C.obj d) (hx : x ∈ (pointsOverParts q (lowParts k)).obj d)
        (hx' : x ∈ (splitRegion q 𝒮 L B₀).obj d),
          F.app d ⟨x, hx⟩ = f.app d ⟨x, hx'⟩ := by
  have := quasicategory_tensor_NFin B
  have := hp.1
  obtain ⟨Φ, hΦp, hΦr, hΦf⟩ := exists_branchExtension H hH hp hpart h𝒮 hL hD hf
  have hcv : ∀ {d : SimplexCategoryᵒᵖ} (x : (lowPoints q k).obj d),
      (branchMap H hH).app d (toCentre.app d x) = x.1 := fun {d} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (toCentre_branchMap H hH) d) x
  have hagree : ∀ (d : SimplexCategoryᵒᵖ) (x : C.obj d)
      (hx : x ∈ (pointsOverParts q (lowParts k)).obj d)
      (hx' : x ∈ (splitRegion q 𝒮 L B₀).obj d),
      (toCentre ≫ Φ).app d ⟨x, hx⟩ = f.app d ⟨x, hx'⟩ := fun d x hx hx' => by
    let y : (branches q k).obj d := toCentre.app d ⟨x, hx⟩
    have hy : (branchMap H hH).app d y = x := hcv ⟨x, hx⟩
    have hmem : (branchMap H hH).app d y ∈ (splitRegion q 𝒮 L B₀).obj d := hy ▸ hx'
    exact (hΦf d y (Or.inl hx') hmem).trans
      (congrArg (fun w => f.app d w) (Subtype.ext hy : (⟨_, hmem⟩ : {z // z ∈ _}) = ⟨x, hx'⟩))
  refine ⟨toCentre ≫ Φ, ⟨?_, fun e he => ?_⟩, hagree⟩
  · rw [Category.assoc, hΦp, ← Category.assoc, toCentre_branchMap]
  · by_cases heU : e.1 ∈ (splitRegion q 𝒮 L B₀).obj _
    · exact (congrArg (IsCoCartesianEdge p) (hagree _ e.1 e.2 heU)).mpr (hf.edge ⟨_, heU⟩ he)
    by_cases hnd : e ∈ (lowPoints q k).nonDegenerate 1
    swap
    · obtain ⟨i, z, rfl⟩ : ∃ i z, e = (lowPoints q k).σ i z := by
        rw [← SSet.mem_degenerate_iff_notMem_nonDegenerate, SSet.degenerate_eq_iUnion_range_σ]
          at hnd
        simp only [Set.mem_iUnion, Set.mem_range] at hnd
        obtain ⟨i, z, hz⟩ := hnd
        exact ⟨i, z, hz.symm⟩
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact isCoCartesianEdge_app_σ hp.1 (toCentre ≫ Φ) z
    exact isCoCartesianEdge_toCentre H hH hp hpart h𝒮 hL hf Φ hΦp hΦr hΦf e heU he

end LanglandsSpectral
