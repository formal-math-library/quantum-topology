import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Checks.HigherBord.ClosedDouble
import Canon.Lemmas.FurtherNotions.FilledBordism.FacePad
import Canon.Lemmas.FurtherNotions.FilledBordism.FaceSlice
import Canon.Lemmas.FurtherNotions.FilledBordism.ShrinkIntervals

/-!
# The place of a filling does not matter

Two closed 3-morphisms of the bordisms with coloured boundary whose slices are the same oriented
3-manifold are isomorphic.

## Main results

* `FurtherNotions.nonempty_iso_obj_of_isFace`: the statement.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Edge

variable {n d : ℕ} {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {K : Fin d → SimplexCategory}

/-- A family of bordisms with coloured boundary as an edge between its ends. -/
def spatialEdge (γ : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋1⦌)
    {p q : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (hp : StableBdryTuple.spatial (fun _ : Fin (0 + 1) => 0) γ = p)
    (hq : StableBdryTuple.spatial (fun _ : Fin (0 + 1) => 1) γ = q) : SSet.Edge p q where
  edge := γ
  src_eq := (congrArg (StableBdryTuple.spatial · γ) (funext fun i => by
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl)).trans hp
  tgt_eq := (congrArg (StableBdryTuple.spatial · γ) (funext fun i => by
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl)).trans hq

end Edge

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- The intervals of a closed cell. -/
abbrev cellLen (i : Fin (3 + 1)) : ℕ := (loopIndex 3 (zeroIndex 1) i).len

theorem cellLen_castSucc (i : Fin 3) : cellLen i.castSucc = 1 := by fin_cases i <;> rfl

/-- A family that lies strictly between its intervals avoids them. -/
theorem avoidsIntervals_of_between {l : ℕ}
    {γ : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋l⦌}
    (h : ∀ z ∈ γ.1.2 0, ∀ i : Fin 3, (γ.1.1 i.castSucc).b 0 z.1.1.2.2 < z.1.1.2.1 i.castSucc ∧
      z.1.1.2.1 i.castSucc < (γ.1.1 i.castSucc).a (Fin.last _) z.1.1.2.2) :
    AvoidsIntervals (k := 3) γ := by
  intro z hz i hi j hj
  obtain ⟨i, rfl⟩ : ∃ i' : Fin 3, i'.castSucc = i := ⟨⟨i, hi⟩, rfl⟩
  have h₁ := h z hz i
  have hj₁ : (j : ℕ) < cellLen i.castSucc + 1 := j.2
  rw [cellLen_castSucc] at hj₁
  obtain rfl | rfl : j = 0 ∨ j = Fin.last _ := j.val.eq_zero_or_pos.imp (fun h => Fin.ext h)
    fun h => Fin.ext ((by omega : (j : ℕ) = 1).trans (cellLen_castSucc i).symm)
  exacts [hj.2.not_gt h₁.1, hj.1.not_gt h₁.2]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {H : Type} [TopologicalSpace H] [ChartedSpace (EuclideanHalfSpace 3) H] [IsManifold (𝓡∂ 3) ∞ H]
  {o : Manifold.Orientation (𝓡∂ 3) H}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- The positive frames of a closed 3-morphism in terms of its cell. -/
theorem mem_positiveFrames_obj
    (hp : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p) {s t : ℝ} {w : Ambient × (Fin 4 → Ambient)} :
    w ∈ positiveFrames hφ (ClosedCells.obj hp) s t ↔
      w.1.2 3 ∈ Icc (height p 0 s) (height p (Fin.last _) t) ∧
      ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 :=
  mem_positiveFrames_iff (closedCells.toCell_ofCell 3 _ (zeroIndex 1) p hp)

/-- Every closed 3-morphism is isomorphic to one with the same slice that lies strictly between its
intervals. -/
theorem exists_isFace_between
    (hp : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p) {r : ℕ} {j : H → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (h : IsFace (positiveFrames hφ (ClosedCells.obj hp) (1 / 2) (1 / 2)) univ (fun v => v.2 3) o
      j) :
    ∃ (q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1) q),
      IsFace (positiveFrames hφ (ClosedCells.obj hq) (1 / 2) (1 / 2)) univ (fun v => v.2 3) o j ∧
      (∀ z ∈ q.1.2 0, ∀ i : Fin 3,
        (q.1.1 i.castSucc).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 i.castSucc ∧
        z.1.1.2.1 i.castSucc < (q.1.1 i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      Nonempty ((hoCat.mk (ClosedCells.obj hp) : hoCat (closedCells 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4))) ≅
          hoCat.mk (ClosedCells.obj hq)) := by
  obtain ⟨q, hq, hqp, hbtw, ⟨e⟩⟩ := exists_between (k := 3) hp
  have hG : q.1.2 = p.1.2 := (congrArg Prod.snd hqp :)
  have hI : q.1.1 3 = p.1.1 3 :=
    (congrFun (congrArg Prod.fst hqp :) 3).trans (shrink_eq_self _ rfl)
  refine ⟨q, hq, ?_, fun z hz i => hbtw z hz i.castSucc i.2 ((cellLen_castSucc i).trans_ne
    one_ne_zero), ⟨e.symm⟩⟩
  refine (congrArg (fun F => IsFace F univ (fun v => v.2 3) o j) (Set.ext fun w => ?_)).mp h
  refine (mem_positiveFrames_obj hφ hp).trans (Iff.trans ?_ (mem_positiveFrames_obj hφ hq).symm)
  unfold height
  rw [hG, hI]

/-- A closed 3-morphism is isomorphic to the product of its slice with an interval. -/
theorem exists_isStructuredPlace [CompactSpace H]
    (hp : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p) {r : ℕ} {j : H → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (h : IsFace (positiveFrames hφ (ClosedCells.obj hp) (1 / 2) (1 / 2)) univ (fun v => v.2 3) o
      j) :
    ∃ R₀, ∀ R ≥ R₀, ∃ (I : ∀ i : Fin (3 + 1), IntSimplex (cellLen i) 0)
      (J : H → (Fin (R + 1) → ℝ) × (Fin 3 → ℝ)) (g : H → X)
      (B : ∀ w, ((Fin (R + 1) → ℝ) × (Fin 3 → ℝ)) × ℝ →ₗ[ℝ] E (g w))
      (q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1) q),
      IsStructuredPlace (m := 3) φ o I J g B ∧ q.1 = (I, fun _ => heightGraph (m := 3) I J g B) ∧
      Nonempty ((hoCat.mk (ClosedCells.obj hp) : hoCat (closedCells 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4))) ≅
          hoCat.mk (ClosedCells.obj hq)) := by
  obtain ⟨p₀, hp₀, h, hbtw, ⟨e₀⟩⟩ := exists_isFace_between hφ hp h
  obtain ⟨q₀, hqI, htr, hqG⟩ := p₀.2
  obtain ⟨r₀, hr₀⟩ := q₀.2.1
  obtain ⟨σ₀, hσI₀, hσG₀⟩ := hr₀ 0
  refine ⟨max r r₀, fun R hR => ?_⟩
  obtain ⟨σ, hσI, hσG⟩ := σ₀.exists_graphInf_eq (r' := R + 1) (by omega)
  replace hσI : σ.I = p₀.1.1 := hσI.trans (hσI₀.trans hqI)
  replace hσG : σ.graphInf = q₀.1.2 0 := hσG.trans hσG₀
  have hσ : p₀.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 := (hqG 0).trans (by rw [hσG])
  have hs := IsFace.isHalfSlice hφ (closedCells.toCell_ofCell 3 _ (zeroIndex 1) p₀ hp₀)
    (h.pad (r' := R + 1) (by omega)) hσ
  have hc := (p₀.1.1 3).lt 0 (ExtSimplex.vertex 0)
  obtain ⟨g, B, γ, hJ, h₀, h₁, hγ⟩ := hs.exists_edge (by rw [hσI, hσG]; exact htr 0) rfl
    (by
      rw [hσI]
      unfold height
      constructor
      · change (p₀.1.1 3).a 0 _ < _
        linarith
      · change _ < (p₀.1.1 3).b 0 _
        linarith)
    fun z hz hz₀ i => by
      rw [hσI]
      exact hbtw z (hσ.ge ⟨hz, hz₀⟩) i
  have hγ' := avoidsIntervals_of_between hγ
  have hq : AvoidsIntervals (k := 3) (γ.spatial fun _ : Fin (0 + 1) => 1) :=
    fun z hz i hi j => hγ' (GraphInf.map _ z) hz i hi j
  obtain ⟨e⟩ := nonempty_iso_of_avoidsIntervals (k := 3) hp₀ hq.hasUnitFaces
    (spatialEdge γ (Subtype.ext (h₀.trans (Prod.ext hσI (funext fun a => by
      obtain rfl := Fin.eq_zero a
      exact hσ.symm)))) rfl) hγ'
  exact ⟨σ.I, _, g, B, _, hq.hasUnitFaces, hJ, h₁, ⟨e₀ ≪≫ e⟩⟩

/-- **The place of a 3-manifold does not matter**: closed 3-morphisms whose slices are one oriented
3-manifold are isomorphic. -/
theorem nonempty_iso_obj_of_isFace [T2Space H] [CompactSpace H]
    {p' : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p)
    (hp' : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) p') {r r' : ℕ} {j : H → (Fin r → ℝ) × (Fin 4 → ℝ)}
    {j' : H → (Fin r' → ℝ) × (Fin 4 → ℝ)}
    (h : IsFace (positiveFrames hφ (ClosedCells.obj hp) (1 / 2) (1 / 2)) univ (fun v => v.2 3) o j)
    (h' : IsFace (positiveFrames hφ (ClosedCells.obj hp') (1 / 2) (1 / 2)) univ (fun v => v.2 3) o
      j') :
    Nonempty ((hoCat.mk (ClosedCells.obj hp) : hoCat ((filledBord E).obj (1 : ℕ))) ≅
      hoCat.mk (ClosedCells.obj hp')) := by
  obtain ⟨R, hR⟩ := exists_isStructuredPlace hφ hp h
  obtain ⟨R', hR'⟩ := exists_isStructuredPlace hφ hp' h'
  obtain ⟨I, J, g, B, q, hq, hJ, hq₁, ⟨e⟩⟩ := hR (max R R') (le_max_left _ _)
  obtain ⟨I', J', g', B', q', hq', hJ', hq₁', ⟨e'⟩⟩ := hR' (max R R') (le_max_right _ _)
  obtain ⟨N, i, f, ρ, hρ, hi, hinj, hio, hf, hif, -⟩ :=
    Checks.BoundedManifold.exists_closed_half_retraction o
  obtain ⟨γ, h₀, h₁, hγ⟩ := exists_edge_heightGraph (m := 3) hφ hi hinj hio hf hif hρ
    cellLen_castSucc hJ hJ'
  obtain ⟨ε⟩ := nonempty_iso_of_avoidsIntervals (k := 3) hq hq'
    (spatialEdge γ (Subtype.ext (h₀.trans hq₁.symm)) (Subtype.ext (h₁.trans hq₁'.symm)))
    (avoidsIntervals_of_between hγ)
  exact ⟨e ≪≫ ε ≪≫ e'.symm⟩

end FurtherNotions
