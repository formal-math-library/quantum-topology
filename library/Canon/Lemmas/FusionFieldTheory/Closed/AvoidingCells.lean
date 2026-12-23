/-
Bordisms that avoid the intervals of the first directions as closed cells and paths of them.
-/
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Bordisms that avoid intervals

A simplex of bordisms whose points lie, in each of the first `k` directions, outside every
interval of that direction has empty faces there. So a vertex of this kind is a closed cell of
dimension `k`, and an edge is a path of closed cells between those on its ends.

## Main results

* `FusionFieldTheory.map_eq_map_unit_of_avoids`: the faces.
* `FusionFieldTheory.hasUnitFaces_of_avoids`: a vertex is a closed cell.
* `FusionFieldTheory.AvoidsIntervals.hasUnitFaceFamily`: the family of cells.
* `FusionFieldTheory.exists_closedPath_of_avoids`: an edge is a path of closed cells.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n k m : ℕ} {K : Fin m → SimplexCategory}

/-- The points of a simplex lie outside all the intervals of the first `k` directions. -/
def AvoidsIntervals {l : ℕ} (p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj
    (op (loopIndex k K))) _⦋l⦌) : Prop :=
  ∀ y ∈ GraphInf.support F E (p.1.2 0), ∀ i : Fin (m + k), (i : ℕ) < k → ∀ j,
    y.2.1 i ≤ (p.1.1 i).a j y.2.2 ∨ (p.1.1 i).b j y.2.2 ≤ y.2.1 i

/-- A simplex avoiding the intervals has, at every structure map constant in one of the first `k`
directions, the image of the empty bordism over its intervals. -/
theorem map_eq_map_unit_of_avoids {l : ℕ} {p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj
      (op (loopIndex k K))) _⦋l⦌} (hp : AvoidsIntervals p)
    (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k))
    (hi : (i : ℕ) < k) (hφ : ∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) :
    (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋l⦌) p =
      (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋l⦌)
        ((((PBordStrGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app
          (op (loopIndex k K))).app (op ⦋l⦌)
          ((((PBordStrGamma F E n (m + k)).map (SegalGamma.zeroHom (1 : ℕ))).app
            (op (loopIndex k K))).app (op ⦋l⦌) p)) := by
  have hz : (((PBordStrGamma F E n (m + k)).map (SegalGamma.zeroHom (1 : ℕ))).app
      (op (loopIndex k K))).app (op ⦋l⦌) p = StableStrTuple.empty F E n 0 p.1.1 :=
    StableStrTuple.gamma_eq_empty _ p
  rw [hz]
  refine (StableStrTuple.eq_empty_of_eq_empty _ ?_).trans (Eq.symm ?_)
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨h1, h2⟩ := hz
    have hbox := h2 i
    have ha : (p.1.1 i).a ((φ i).toOrderHom 0) z.1.1.2.2 < z.1.1.2.1 i := hbox.1
    have hb : z.1.1.2.1 i < (p.1.1 i).b ((φ i).toOrderHom 0) z.1.1.2.2 :=
      lt_of_lt_of_eq hbox.2 (congrArg (fun c => (p.1.1 i).b c z.1.1.2.2) (hφ (Fin.last _) 0))
    rcases hp _ ⟨z, h1, rfl⟩ i hi ((φ i).toOrderHom 0) with h | h
    · exact not_lt.2 h ha
    · exact not_lt.2 h hb
  · refine (congrArg (StableStrTuple.reindex fun i => (φ i).toOrderHom)
      (StableStrTuple.empty_gamma n p.1.1 _)).trans ?_
    exact StableStrTuple.empty_reindex n 1 p.1.1 _

/-- A vertex avoiding the intervals is a closed cell. -/
theorem hasUnitFaces_of_avoids {p : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj
      (op (loopIndex k K))) _⦋0⦌} (hp : AvoidsIntervals p) :
    closedCells.HasUnitFaces k (PBordStrGamma F E n (m + k)) K p :=
  fun L φ i hi hφ => map_eq_map_unit_of_avoids hp L φ i hi hφ

/-- A simplex avoiding the intervals is a family of cells with unit faces. -/
theorem AvoidsIntervals.hasUnitFaceFamily {l : ℕ} {σ : (((PBordStrGamma F E n (m + k)).obj
      (1 : ℕ)).obj (op (loopIndex k K))) _⦋l⦌} (hσ : AvoidsIntervals σ) :
    HasUnitFaceFamily k (PBordStrGamma F E n (m + k)) K (SSet.yonedaEquiv.symm σ) :=
  fun L φ i hi hφ => by
    refine SSet.yonedaEquiv.injective ?_
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact map_eq_map_unit_of_avoids hσ L φ i hi hφ

/-- **An edge of bordisms avoiding the intervals is a path of closed cells** between the closed
cells on its ends. -/
theorem exists_closedPath_of_avoids {σ : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj
      (op (loopIndex k K))) _⦋1⦌} (hσ : AvoidsIntervals σ)
    {p q : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrGamma F E n (m + k)) K p)
    (hq : closedCells.HasUnitFaces k (PBordStrGamma F E n (m + k)) K q)
    (h₀ : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))).δ 1 σ = p)
    (h₁ : (((PBordStrGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))).δ 0 σ = q) :
    ∃ γ : Δ[1] ⟶ (closedCells k (PBordStrGamma F E n (m + k))).obj (op K),
      γ ≫ closedCells.toCell k _ K = SSet.yonedaEquiv.symm σ ∧
      (∀ h : HasUnitFaceFamily k (PBordStrGamma F E n (m + k)) K (SSet.yonedaEquiv.symm σ),
        γ = familyLift k (PBordStrGamma F E n (m + k)) K (SSet.yonedaEquiv.symm σ) h) ∧
      intervalVertex 0 ≫ γ = SSet.const (closedCells.ofCell k _ K p hp) ∧
      intervalVertex 1 ≫ γ = SSet.const (closedCells.ofCell k _ K q hq) := by
  let A := PBordStrGamma F E n (m + k)
  let γ₀ : Δ[1] ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)) := SSet.yonedaEquiv.symm σ
  have hu : HasUnitFaceFamily k A K γ₀ := hσ.hasUnitFaceFamily
  have key : ∀ (i : Fin 2) (r : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
      (hr : closedCells.HasUnitFaces k A K r), intervalVertex i ≫ γ₀ = SSet.const r →
        intervalVertex i ≫ familyLift k A K γ₀ hu = SSet.const (closedCells.ofCell k A K r hr) := by
    intro i r hr hi
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    refine familyLift_app_vertex k A K γ₀ hu _ r ?_ hr
    rw [← SSet.yonedaEquiv_comp, hi, SSet.yonedaEquiv_const]
  have hv₀ : intervalVertex 0 ≫ γ₀ = SSet.const p := by
    rw [← h₀, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hv₁ : intervalVertex 1 ≫ γ₀ = SSet.const q := by
    rw [← h₁, intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  exact ⟨familyLift k A K γ₀ hu, familyLift_comp_toCell k A K γ₀ hu, fun _ => rfl,
    key 0 p hp hv₀, key 1 q hq hv₁⟩

end FusionFieldTheory
