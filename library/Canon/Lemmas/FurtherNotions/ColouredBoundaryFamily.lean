import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Families of bordisms with coloured boundary and empty faces

A family of bordisms with coloured boundary without points on the faces in the first `k` directions
has unit faces there, so it is a family of closed cells.

## Main results

* `FurtherNotions.hasUnitFaceFamily_of_eq_empty`: the statement.
* `FurtherNotions.eq_empty_of_hasUnitFaces`, `FurtherNotions.notMem_Ioo_of_hasUnitFaces`: conversely, a cell
  with unit faces has no points there.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle HigherBord
  FusionFieldTheory Set

namespace FurtherNotions

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n k m : ℕ} {K : Fin m → SimplexCategory} {l : ℕ}

/-- The unit cell under a family of bordisms has no points. -/
theorem map_unitHom_map_zeroHom_eq_empty {L : Fin (m + k) → SimplexCategory}
    (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op L)) _⦋l⦌) :
    ((((PBordStrBdryGamma F E n (m + k)).map (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋l⦌)
      ((((PBordStrBdryGamma F E n (m + k)).map (SegalGamma.zeroHom (1 : ℕ))).app (op L)).app
        (op ⦋l⦌) p)).1 = (p.1.1, fun _ => ∅) :=
  Prod.ext rfl (funext fun _ => Set.eq_empty_of_forall_notMem fun _ hz => by
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
    exact β.elim0)

/-- A family of bordisms with coloured boundary that has no points on its faces in the first `k`
directions has unit faces there. -/
theorem hasUnitFaceFamily_of_eq_empty
    (p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋l⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (ψ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (ψ i).toOrderHom a = (ψ i).toOrderHom b) →
        ((((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).map ψ.op).app (op ⦋l⦌) p).1.2 0 = ∅) :
    HasUnitFaceFamily k (PBordStrBdryGamma F E n (m + k)) K (SSet.yonedaEquiv.symm p) := by
  intro L ψ i hi hψ
  refine SSet.yonedaEquiv.injective ?_
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
  · exact congrArg (fun q i => (q.1 i).reindex (ψ i).toOrderHom)
      (map_unitHom_map_zeroHom_eq_empty p).symm
  · obtain rfl : β = 0 := Fin.eq_zero β
    refine (hp L ψ i hi hψ).trans (Eq.symm (eq_empty_of_subset_empty ?_))
    exact inter_subset_left.trans
      (congrFun (congrArg Prod.snd (map_unitHom_map_zeroHom_eq_empty p)) 0).le

/-- A cell with unit faces in the first `k` directions has no points on these faces. -/
theorem eq_empty_of_hasUnitFaces
    {p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (m + k)) K p)
    {L : Fin (m + k) → SimplexCategory} (ψ : L ⟶ loopIndex k K) {i : Fin (m + k)}
    (hi : (i : ℕ) < k) (hψ : ∀ a b, (ψ i).toOrderHom a = (ψ i).toOrderHom b) :
    ((((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) p).1.2 0 = ∅ := by
  refine (congrArg (fun q => q.1.2 0) (hp L ψ i hi hψ)).trans (eq_empty_of_subset_empty ?_)
  exact inter_subset_left.trans
    (congrFun (congrArg Prod.snd (map_unitHom_map_zeroHom_eq_empty p)) 0).le

/-- A cell with unit faces in the first `k` directions has no points over its intervals there. -/
theorem notMem_Ioo_of_hasUnitFaces
    {p : (((PBordStrBdryGamma F E n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (m + k)) K p)
    {z : GraphInf F E (m + k) 0} (hz : z ∈ p.1.2 0) {i : Fin (m + k)} (hi : (i : ℕ) < k)
    (j : Fin ((loopIndex k K i).len + 1)) :
    z.1.1.2.1 i ∉ Ioo ((p.1.1 i).a j z.1.1.2.2) ((p.1.1 i).b j z.1.1.2.2) := by
  classical
  intro hj
  let ψ : loopIndex k K ⟶ loopIndex k K :=
    Function.update (fun i => 𝟙 (loopIndex k K i)) i (SimplexCategory.const _ _ j)
  have hψ : ψ i = SimplexCategory.const _ _ j := Function.update_self ..
  refine notMem_empty z ((eq_empty_of_hasUnitFaces hp ψ hi fun a b => by rw [hψ]; rfl).subset
    ⟨hz, fun i' => ?_⟩)
  have key : ∀ f : loopIndex k K i' ⟶ loopIndex k K i', ψ i' = f →
      z.1.1.2.1 i' ∈ Ioo ((p.1.1 i').a (f.toOrderHom 0) z.1.1.2.2)
        ((p.1.1 i').b (f.toOrderHom (Fin.last _)) z.1.1.2.2) →
      z.1.1.2.1 i' ∈ Ioo ((p.1.1 i').a ((ψ i').toOrderHom 0) z.1.1.2.2)
        ((p.1.1 i').b ((ψ i').toOrderHom (Fin.last _)) z.1.1.2.2) := by
    rintro _ rfl h
    exact h
  by_cases h : i' = i
  · subst h
    exact key _ hψ hj
  · exact key _ (Function.update_of_ne h ..) (p.subset_box 0 hz i')

end FurtherNotions
