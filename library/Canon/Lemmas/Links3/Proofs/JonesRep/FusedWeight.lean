import Canon.Lemmas.Links3.FaceModel.JonesFusion
import Canon.Lemmas.Links3.Proofs.JonesRep.FaceModel

/-!
# Cables of strands and fused face models

`JonesRep.Cable` treats the crossings of cables of `m` strands in the path model of the Jones
representation, in a basis of vectors that a vertex at the end of every cable determines.  The path
model is the face model on the line graph, and for `m ≠ 0` the crossings of the cables are those of
the face model that arises from it by fusion of `m` steps into one.

* `lastBlock_eq_fusedWeight`: the weights of the fused model.
* `reindex_cgen`: the crossings of neighbouring cables.
-/

open Matrix JonesRep JonesRep.Cable

namespace Published3.Links.FusedWeight

variable {r m : ℕ}

/-- The function of a walk of two steps of the fused model is the vector of its middle vertex. -/
theorem join_jonesEdges (hm : m ≠ 0) {a x d : Fin r} (h₁ : Adm r m a x) (h₂ : Adm r m x d) :
    (FaceModel.jonesEdges r hm).join a x d =
      midVecC r m a d x ∘ (FaceModel.walkOfSeg h₁.1.ne').symm := by
  funext p
  obtain ⟨s, rfl⟩ := (FaceModel.walkOfSeg h₁.1.ne').surjective p
  rw [Function.comp_apply, Equiv.symm_apply_apply, midVecC, FaceModel.FusedEdges.join]
  have hv : s.vertex m = (s.1 ⟨m, by omega⟩ : ℕ) := s.vertex_eq (by omega)
  split_ifs with h
  · have hx : s.vertex m = x := hv.trans (congrArg Fin.val h)
    have e₁ : ∀ h', (⟨fun j => s.1 ⟨j, by omega⟩, h'⟩ :
        FaceModel.Walk (FaceModel.lineAdj r) m a x) =
          FaceModel.walkOfSeg h₁.1.ne' (s.take x hx) := fun h' =>
      Subtype.ext (funext fun j => Fin.ext ((s.vertex_eq (by omega)).symm.trans
        ((s.vertex_take x hx (by omega)).symm.trans ((s.take x hx).vertex_eq j.2))))
    have e₂ : ∀ h', (⟨fun j => s.1 ⟨m + j, by omega⟩, h'⟩ :
        FaceModel.Walk (FaceModel.lineAdj r) m x d) =
          FaceModel.walkOfSeg h₂.1.ne' (s.drop x hx) := fun h' =>
      Subtype.ext (funext fun j => Fin.ext ((s.vertex_eq (by omega)).symm.trans
        ((s.vertex_drop x hx (by omega)).symm.trans ((s.drop x hx).vertex_eq j.2))))
    have hs := midVec_append (s.take x hx) (s.drop x hx)
    rw [s.append_take_drop x hx, Real.sqrt_mul (segNorm_nonneg _ _ _ _), ← div_mul_div_comm] at hs
    rw [hs, Complex.ofReal_mul, ← FaceModel.jonesEdges_vec_apply hm h₁,
      ← FaceModel.jonesEdges_vec_apply hm h₂, ← e₁, ← e₂]
    rfl
  · rw [midVec_of_ne s fun h' => h (Fin.ext (hv.symm.trans h')), Complex.ofReal_zero]

/-- The crossing of two cables on the walks of two cables. -/
theorem braidRep_blockCrossing {a d : Fin r} (ha : (a : ℕ) ≠ 0) :
    (FaceModel.braidRep (FaceModel.forall_isUnitaryBraided_jonesWeight r (m + m) a d)
        (Braid.blockCrossing m m) : Matrix _ _ ℂ) =
      reindex (FaceModel.walkOfSeg ha) (FaceModel.walkOfSeg ha) (segCross r m a d) := by
  change (unitaryGroup _ ℂ).subtype.comp
    (FaceModel.braidRep (FaceModel.forall_isUnitaryBraided_jonesWeight r (m + m) a d)) _ =
      reindexAlgEquiv ℂ ℂ (FaceModel.walkOfSeg ha) _
  rw [Braid.blockCrossing, segCross, crossProd, map_list_prod, map_list_prod,
    ← List.map_coe_finRange_eq_range (n := m), List.map_map, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, map_list_prod, map_list_prod,
    List.range'_eq_map_range, ← List.map_coe_finRange_eq_range (n := m)]
  simp only [← List.map_reverse, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact (congrArg Subtype.val (Braid.BraidGroup.lift_σ _ _ _ _)).trans
    (FaceModel.generator_jonesWeight_eq_segGen ha ⟨j + i, by omega⟩)

/-- **The fused weights.** -/
theorem lastBlock_eq_fusedWeight (hm : m ≠ 0) {a d x y : Fin r} (hx₁ : Adm r m a x)
    (hx₂ : Adm r m x d) (hy₁ : Adm r m a y) (hy₂ : Adm r m y d) :
    lastBlock r m a d x y =
      FaceModel.fusedWeight (FaceModel.forall_isUnitaryBraided_jonesWeight r (m + m))
        (FaceModel.jonesEdges r hm) a y d x := by
  rw [FaceModel.fusedWeight, join_jonesEdges hm hx₁ hx₂, join_jonesEdges hm hy₁ hy₂,
    braidRep_blockCrossing hx₁.1.ne', reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, dotProduct,
    ← (FaceModel.walkOfSeg hx₁.1.ne').sum_comp]
  simp only [Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply, lastBlock, mulVec,
    dotProduct, midVecC, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]

/-- **The crossings of neighbouring cables.** -/
theorem reindex_cgen (hm : m ≠ 0) (h₁ : 1 < r) {n : ℕ} {l : Fin r} (i : Fin (n - 1)) :
    reindex (FaceModel.walkEquiv h₁) (FaceModel.walkEquiv h₁) (cgen r m n l i) =
      FaceModel.generator (FaceModel.adj r (Adm r m))
        (FaceModel.fusedWeight (FaceModel.forall_isUnitaryBraided_jonesWeight r (m + m))
          (FaceModel.jonesEdges r hm)) n ⟨1, h₁⟩ l i := by
  rw [cgen_eq_gen (by omega), FaceModel.reindex_gen]
  ext1 p q
  unfold FaceModel.generator
  rw [of_apply, of_apply]
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  have e₀ := h ⟨i, by omega⟩ (by simp)
  have e₂ := h ⟨i + 2, by omega⟩ (by simp)
  exact lastBlock_eq_fusedWeight hm (e₀ ▸ p.2.2.2 ⟨i, by omega⟩) (e₂ ▸ p.2.2.2 ⟨i + 1, by omega⟩)
    (q.2.2.2 ⟨i, by omega⟩) (q.2.2.2 ⟨i + 1, by omega⟩)

end Published3.Links.FusedWeight
