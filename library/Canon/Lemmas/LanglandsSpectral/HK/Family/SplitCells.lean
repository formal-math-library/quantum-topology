import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.LastVertexExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartitionExtensions
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitBranches

/-!
# The cells of the branches

The branches over a simplex of points below a level are a product of the simplex with the star of
the positions through which its last part passes.  When the simplex is not in a region split at the
level, these positions cut those of the last part into an inert partition, so marked maps extend
from the leaves over the last vertex.

## Main definitions and results

* `LanglandsSpectral.cellPositions`, `LanglandsSpectral.cellMap`
* `LanglandsSpectral.isStablyExtendable_cell`
* `LanglandsSpectral.mem_range_cellMap`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- An edge of parts is given by its map. -/
theorem chain_eq_mk₁ {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ}
    {σ : ComposableArrows O n} {c : ComposableArrows (SubOperation π σ) 1}
    {x y : SubOperation π σ} (f : x ⟶ y) (h₀ : c.obj 0 = x) (h₁ : c.obj 1 = y) :
    c = ComposableArrows.mk₁ f :=
  chain_ext fun i => by fin_cases i <;> assumption

/-- The level of a star is `0` at the centre of a ray and `1` at its end. -/
theorem vertexAt_rayEdge {N : ℕ} (i : Fin N) (l : Fin 2) :
    Star.vertexAt ((Star.rayEdge.{w} i).edge) l = if l = 0 then none else some ⟨i⟩ :=
  rfl

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
variable {B' C : SSet.{w}} {q : C ⟶ nerve (SubOperation π σ) ⊗ B'} {k : Fin (n + 1)} {m : ℕ}

/-- The part at the last vertex of a simplex of points. -/
abbrev lastPart (x : (lowPoints q k) _⦋m⦌) : SubOperation π σ :=
  (q.app _ x.1).1.obj (Fin.last m)

open scoped Classical in
/-- The positions at `k` through which the last part of a simplex passes. -/
def cellPositions (x : (lowPoints q k) _⦋m⦌) : Finset (Fin (π.obj (σ.obj k)).card) :=
  {b | lastPart x ∈ throughPosition b}

theorem mem_cellPositions {x : (lowPoints q k) _⦋m⦌} {b : Fin (π.obj (σ.obj k)).card} :
    b ∈ cellPositions x ↔ lastPart x ∈ throughPosition b := by
  simp [cellPositions]

/-- The position of a ray of the cell of a simplex. -/
abbrev cellPosition (x : (lowPoints q k) _⦋m⦌) (i : Fin (cellPositions x).card) :
    Fin (π.obj (σ.obj k)).card :=
  (cellPositions x).orderEmbOfFin rfl i

/-- The parts at the vertices of a face of a simplex. -/
theorem obj_app_simplex (x : (lowPoints q k) _⦋m⦌) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[m] : SSet.{w}).obj d) (i : Fin (d.unop.len + 1)) :
    (q.app d ((SSet.yonedaEquiv.symm x).app d t).1).1.obj i =
      (q.app _ x.1).1.obj (stdSimplex.asOrderHom t i) := by
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  exact obj_map q θ.op x.1 i

/-- The branches over a simplex. -/
def cellMap (x : (lowPoints q k) _⦋m⦌) :
    Star.{w} (cellPositions x).card ⊗ Δ[m] ⟶ branches q k :=
  Subcomplex.lift
    (lift (snd _ _ ≫ SSet.yonedaEquiv.symm x) (fst _ _ ≫ starEmbedding (cellPosition x))) (by
      rintro d _ ⟨⟨s, t⟩, rfl⟩ i b h
      change Star.vertexAt ((starEmbedding (cellPosition x)).app d s) i = some ⟨b⟩ at h
      rw [vertexAt_starEmbedding, Option.map_eq_some_iff] at h
      obtain ⟨a, -, ha⟩ := h
      obtain rfl : cellPosition x a.down = b := congrArg ULift.down ha
      change (q.app d ((SSet.yonedaEquiv.symm x).app d t).1).1.obj i ∈ _
      rw [obj_app_simplex]
      exact mem_throughPosition_of_hom ((q.app _ x.1).1.map (homOfLE (Fin.le_last _)))
        (mem_cellPositions.1 ((cellPositions x).orderEmbOfFin_mem rfl a.down)))

/-- The point under a simplex of a cell. -/
theorem fst_cellMap (x : (lowPoints q k) _⦋m⦌) {d : SimplexCategoryᵒᵖ}
    (z : (Star.{w} (cellPositions x).card ⊗ Δ[m]).obj d) :
    ((cellMap x).app d z).1.1 = (SSet.yonedaEquiv.symm x).app d z.2 :=
  rfl

/-- The rays of a simplex of a cell. -/
theorem snd_cellMap (x : (lowPoints q k) _⦋m⦌) {d : SimplexCategoryᵒᵖ}
    (z : (Star.{w} (cellPositions x).card ⊗ Δ[m]).obj d) :
    ((cellMap x).app d z).1.2 = (starEmbedding (cellPosition x)).app d z.1 :=
  rfl

/-- A simplex of the branches whose point is a simplex of `x` that reaches its last vertex lies in
the cell of `x`. -/
theorem mem_range_cellMap (x : (lowPoints q k) _⦋m⦌) {d : SimplexCategoryᵒᵖ}
    (y : (branches q k).obj d) (t : (Δ[m] : SSet.{w}).obj d)
    (hy : (SSet.yonedaEquiv.symm x).app d t = y.1.1)
    (hlast : stdSimplex.asOrderHom t (Fin.last _) = Fin.last m) :
    ∃ s, (cellMap x).app d (s, t) = y := by
  rcases hs : Star.vertexAt y.1.2 (Fin.last _) with _ | ⟨⟨b⟩⟩
  · refine ⟨(SSet.const (Star.centre _) : (Δ[m] : SSet.{w}) ⟶ _).app d t,
      Subtype.ext (Prod.ext hy ?_)⟩
    rw [Star.eq_const_of_last y.1.2 hs]
    exact Star.simplex_ext fun l => (vertexAt_starEmbedding (cellPosition x) _ l).trans rfl
  · have hb : b ∈ cellPositions x := by
      have h := y.2 _ b hs
      rw [← hy, obj_app_simplex, hlast] at h
      exact mem_cellPositions.2 h
    obtain ⟨i, hi⟩ : ∃ i, cellPosition x i = b := by
      have h : b ∈ Set.range ((cellPositions x).orderEmbOfFin rfl) := by
        rw [(cellPositions x).range_orderEmbOfFin rfl]; exact hb
      exact h
    refine ⟨(Star.ray i).app d ((Star.level _).app d y.1.2), Subtype.ext (Prod.ext hy ?_)⟩
    refine (starEmbedding_ray _ i _).trans ?_
    rw [hi]
    exact (Star.eq_ray_of_last y.1.2 hs).symm

section Stable

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {ρ : B' ⟶ B}
variable (H : ∀ b : Fin (π.obj (σ.obj k)).card,
  (pointsOverParts q (throughPosition b) : SSet.{w}) ⊗ Δ[1] ⟶ C)
  (hH : ∀ b, IsMoveLift q isMove_throughMap (H b))

/-- A simplex of low points that is not in a region split at `k` ends in a part which ends above
`k` or passes through a position of `k`. -/
theorem last_throughPosition {𝒮 : LowerSet (Finset (Fin (n + 1)))} (h𝒮 : IsSplitBelow k 𝒮)
    {L : Set (SubOperation π σ)} {B₀ : B'.Subcomplex} (x : (lowPoints q k) _⦋m⦌)
    (hx : x.1 ∉ (splitRegion q 𝒮 L B₀).obj _) :
    k < (lastPart x).last ∨ ∃ b : Fin (π.obj (σ.obj k)).card, lastPart x ∈ throughPosition b := by
  by_contra hne
  rw [not_or, not_exists, not_lt] at hne
  refine hx (Or.inl (Or.inl (𝒮.lower (fun l hl => Finset.mem_Iic.2 ?_) h𝒮.iic)))
  obtain ⟨i, hi⟩ := mem_levels.1 hl
  let y := (q.app _ x.1).1.obj i
  have hy : y.level ≤ k := x.2 i
  have hlast : y.last ≤ k := by
    by_contra hlt
    let f : y ⟶ lastPart x := (q.app _ x.1).1.map (homOfLE (Fin.le_last i))
    have h := f.map_root
    rw [positionMap_map_map hne.1 (not_le.1 hlt).le] at h
    rcases hb : positionMap π (σ.map (homOfLE hne.1)) (lastPart x).root with _ | b
    · rw [hb, Option.bind_none] at h
      exact absurd h nofun
    · exact hne.2 b ⟨x.2 (Fin.last m), Or.inr ⟨hne.1, hb⟩⟩
  rcases hi with rfl | rfl | rfl
  exacts [y.first_le.trans hy, hy, hlast]

/-- **Extension over the last vertex of a cell.** -/
theorem isStablyExtendable_cell (hpart : HasPartitionExtensions p) (x : (lowPoints q k) _⦋m⦌)
    (hx : k < (lastPart x).last ∨ ∃ b : Fin (π.obj (σ.obj k)).card, lastPart x ∈
      throughPosition b) :
    IsStablyExtendable p (Star.points Star.leaf) Set.univ
      (lift (𝟙 (Star.{w} (cellPositions x).card)) (SSet.const (lastPoint m)) ≫
        cellMap x ≫ branchMap H hH ≫ partsBase q ρ) := by
  let G := lift (𝟙 (Star.{w} (cellPositions x).card)) (SSet.const (lastPoint m)) ≫
    cellMap x ≫ branchMap H hH
  -- the point and the part under a simplex of the star
  let x₀ : (lowPoints q k) _⦋0⦌ := (SSet.yonedaEquiv.symm x).app _ (lastPoint m)
  let b₀ : B _⦋0⦌ := ρ.app _ (q.app _ x₀.1).2
  have hpt : ∀ {d : SimplexCategoryᵒᵖ} (s : (Star.{w} (cellPositions x).card).obj d) (i),
      (q.app d ((cellMap x).app d ((lift (𝟙 _) (SSet.const (lastPoint m))).app d
        s)).1.1.1).1.obj i =
        lastPart x := fun s i => obj_app_simplex x _ i
  let w := G ≫ q ≫ fst _ _ ≫ (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w})
  have hG : G ≫ partsBase q ρ = lift (SSet.const b₀) w := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [partsBase, Category.assoc, lift_fst]
      refine Eq.trans ?_ (lift_fst (SSet.const b₀) w).symm
      ext d s
      change ρ.app d (q.app d ((branchMap H hH).app d _)).2 = _
      rw [snd_branchMap]
      refine Eq.trans ?_ (congrArg (fun φ : Star.{w} (cellPositions x).card ⟶ B => φ.app d s)
        (const_comp (y := lastPoint m)
          (g := SSet.yonedaEquiv.symm x ≫ (pointsOverParts q (lowParts k)).ι ≫ q ≫ snd _ _ ≫ ρ)))
      rfl
    · rw [partsBase, Category.assoc, lift_snd]
      exact (lift_snd (SSet.const b₀) w).symm
  have key : IsStablyExtendable p (Star.points Star.leaf) Set.univ (lift (SSet.const b₀) w) := by
    have hmem : ∀ i, lastPart x ∈ throughPosition (cellPosition x i) := fun i =>
      mem_cellPositions.1 ((cellPositions x).orderEmbOfFin_mem rfl i)
    let η i := (isMove_throughMap.unit ⟨lastPart x, hmem i⟩).some
    -- the branches over the last vertex
    have hbranch : ∀ {d : SimplexCategoryᵒᵖ} (s : (Star.{w} (cellPositions x).card).obj d) (i),
        (Star.vertexAt s (Fin.last _) = none ∨ Star.vertexAt s (Fin.last _) = some ⟨i⟩) → ∀ l,
        (q.app d (G.app d s)).1.obj l = moveObj throughMap ⟨lastPart x, hmem i⟩
          (Option.elim (Star.vertexAt s l) 0 fun _ => 1) := by
      intro d s i hs l
      let y := (cellMap x).app d ((lift (𝟙 _) (SSet.const (lastPoint m))).app d s)
      have hz : y.1.1.1 ∈ (pointsOverParts q (throughPosition (cellPosition x i))).obj d :=
        fun l => (hpt s l).symm ▸ hmem i
      have hv : ∀ l, Star.vertexAt y.1.2 l =
          (Star.vertexAt s l).map fun b => ULift.up (cellPosition x b.down) :=
        fun l => vertexAt_starEmbedding _ _ l
      refine (obj_branchMap H hH y hz ?_ l).trans ?_
      · rcases hs with hs | hs <;> rw [hv, hs]
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hv]
        have e : (⟨(q.app d y.1.1.1).1.obj l, hz l⟩ : throughPosition (cellPosition x i)) =
            ⟨lastPart x, hmem i⟩ := Subtype.ext (hpt s l)
        rw [e]
        rcases Star.vertexAt s l with _ | b <;> rfl
    have hcentre : ∀ {d : SimplexCategoryᵒᵖ} (s : (Star.{w} (cellPositions x).card).obj d),
        Star.vertexAt s (Fin.last _) = none → ∀ l, (q.app d (G.app d s)).1.obj l = lastPart x := by
      intro d s hs l
      let y := (cellMap x).app d ((lift (𝟙 _) (SSet.const (lastPoint m))).app d s)
      have hv : Star.vertexAt y.1.2 (Fin.last _) = none :=
        (vertexAt_starEmbedding (cellPosition x) s (Fin.last _)).trans (by rw [hs]; rfl)
      exact (congrArg (fun z => (q.app d z).1.obj l) (branchValue_of_none H y hv)).trans (hpt s l)
    refine hpart b₀ (m := (lastPart x).leaves.card)
      (fun i => (throughMap ⟨lastPart x, hmem i⟩).leaves.card)
      (fun i => (SubOperation.toFinPtd σ).map (η i)) w
      (fun i => isInert_leavesMap (η i) (throughMap_level _).symm) (fun a => ?_) ?_ (fun i => ?_)
      fun i => ?_
    · obtain ⟨b, ⟨hb, hne⟩, hu⟩ := existsUnique_leg (x.2 (Fin.last m)) hx a
      obtain ⟨i, rfl⟩ : ∃ i, cellPosition x i = b := by
        have h : b ∈ Set.range ((cellPositions x).orderEmbOfFin rfl) := by
          rw [(cellPositions x).range_orderEmbOfFin rfl]; exact mem_cellPositions.2 hb
        exact h
      exact ⟨i, hne, fun i' hi' =>
        ((cellPositions x).orderEmbOfFin rfl).injective (hu _ ⟨hmem i', hi'⟩)⟩
    · refine ComposableArrows.ext₀ ?_
      change (SubOperation.toFinPtd σ).obj ((q.app _ (G.app _ (Star.centre _))).1.obj 0) = _
      rw [hcentre _ rfl 0]
      rfl
    · refine ComposableArrows.ext₀ ?_
      change (SubOperation.toFinPtd σ).obj ((q.app _ (G.app _ (Star.leaf i))).1.obj 0) = _
      rw [hbranch _ i (Or.inr rfl) 0]
      change (SubOperation.toFinPtd σ).obj (moveObj throughMap _ 1) = _
      rw [moveObj_one]
      rfl
    · change (nerveMap (SubOperation.toFinPtd σ)).app _
        (q.app _ (G.app _ (Star.rayEdge i).edge)).1 = _
      refine (congrArg ((nerveMap (SubOperation.toFinPtd σ)).app _)
        (chain_eq_mk₁ (c := (q.app _ (G.app _ (Star.rayEdge i).edge)).1) (η i)
          ((hbranch (Star.rayEdge i).edge i (Or.inr rfl) 0).trans (moveObj_zero _))
          ((hbranch (Star.rayEdge i).edge i (Or.inr rfl) 1).trans (moveObj_one _)))).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun φ => IsStablyExtendable p (Star.points Star.leaf) Set.univ φ)
    (show lift (SSet.const b₀) w = _ from hG.symm.trans (by simp only [G, Category.assoc]))).mp key

end Stable

end LanglandsSpectral
