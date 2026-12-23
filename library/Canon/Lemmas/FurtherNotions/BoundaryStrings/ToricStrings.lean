/-
The operators of open strings in the toric code.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.LaidIsometry
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor
import Canon.Lemmas.FurtherNotions.BoundaryStrings.ToricFlips
import Canon.Lemmas.FurtherNotions.BoundaryStrings.ViolatedEnds

/-!
# The operators of open strings in the toric code

The source makes a pair of vertex defects of the toric code with the product of the operators `σ^x`
of the edges along a path that connects them. This is the operator of the string that is laid along
the path, and it commutes with the Hamiltonian except at the two defects.

## Main definitions

* `FurtherNotions.BoundaryStrings.pathSign`: the labels of a string along a path.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.op_toric_apply`: the operator of an open string of the
  toric code is the product of the operators `σ^x` of its edges.
* `FurtherNotions.BoundaryStrings.commutesExceptAt_edgeFlip_iff`: when such a product commutes with the
  Hamiltonian except at two vertices.
* `FurtherNotions.BoundaryStrings.StringPath.sum_norm_endOp`: laying an open string preserves norms.
* `FurtherNotions.BoundaryStrings.StringPath.exists_createsExcitations_op_iff`: the open paths are those
  whose strings make pairs of excitations.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures SignModel FurtherTheorems.WalkerWang
  FurtherNotions.WalkerWang

open scoped ComplexOrder

namespace FurtherNotions.BoundaryStrings

section Toric

variable {D V E F Q : Type} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {K : PlaquetteCurves Γ Q}

open scoped Classical in
/-- The labels of a string with label `s` along a path. -/
noncomputable def pathSign (C : StringPath K) (s : ℤˣ) (e : E) : ℤˣ :=
  if ∃ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false ∧ Γ.edge x.1 = e then s else 1

variable {C : StringPath K}

/-- The edges along which a path runs are those at which its visits start and its last one ends. -/
theorem exists_edge_eq_iff (e : E) :
    (∃ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false ∧ Γ.edge x.1 = e) ↔
      ∃ i : Fin (C.visitCount + 1), Γ.edge (C.entryPoint i).1 = e := by
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Fin.last _, by rw [Fin.val_last, C.entryPoint_visitCount]⟩
    · have hx' : x ∈ C.entries := List.mem_filter.2 ⟨hx, by simp [hx0]⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
      exact ⟨⟨i, Nat.lt_succ_of_lt hi⟩, by rw [C.entryPoint_of_lt hi]⟩
  · rintro ⟨i, rfl⟩
    rcases (Nat.lt_succ_iff.1 i.isLt).lt_or_eq with hi | hi
    · exact ⟨_, List.mem_cons_of_mem _ (C.entryPoint_mem hi), C.entryPoint_side _, rfl⟩
    · exact ⟨C.stop, List.mem_cons_self, C.ends_mid.2, by rw [hi, C.entryPoint_visitCount]⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} {s : ℤˣ}

/-- A string of the toric code or of the semion model multiplies the labels along its path by its
own label. -/
theorem eq_signConfig_of_layOp_ne_zero (hC : C.stop ≠ C.start) {w : Bool}
    {ψ' ψ : Σ a b c, (signTheory w).V a b c} {l : E → ℤˣ}
    {c' : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x}
    (h : C.layOp (signTheory w) (signBraiding w) b s ψ' ψ
      (EuclideanSpace.single (signConfig w l) 1) c' ≠ 0) :
    c' = signConfig w (pathSign C s * l) := by
  rw [StringPath.layOp_eq_tensorNetwork hC, tensorNetwork, EuclideanSpace.single,
    ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at h
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hsome, hnone⟩ := StringPath.bonds_of_prod_tensor_ne_zero hg
  have key d := StringPath.labels_of_tensor_ne_zero
    (Finset.prod_ne_zero_iff.1 hg (Γ.vert d) (Finset.mem_univ _)) ⟨d, rfl⟩
  have hl' : ∀ l' : E → ℤˣ, ∀ e, (signTheory w).dartLabel Γ (signConfig w l') (b.1 e) = l' e :=
    fun l' e => congrArg l' (b.2.1 e)
  refine config_ext (b := b) fun e => ?_
  rw [hl', Pi.mul_apply, pathSign]
  split_ifs with he
  · obtain ⟨d, rfl, hd⟩ : ∃ d, Γ.edge d = e ∧ Γ.vert d ∈ C.vertices := by
      obtain ⟨x, hx, hx0, rfl⟩ := he
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨y, hy, hyv⟩ := C.exists_vert_flip_eq (y := C.stop) (by simp) hx0
        exact ⟨_, Γ.edge_flip_apply _, hyv ▸ StringPath.vert_mem_vertices hy⟩
      · exact ⟨_, rfl, StringPath.vert_mem_vertices hx⟩
    obtain ⟨i, hi⟩ := (exists_edge_eq_iff _).1 he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hi ▸ hsome i)
    obtain ⟨h₁, h₂⟩ := (key d).2 j hj
    obtain ⟨h₃, h₄⟩ := h₂ hd
    rw [← h₃, ← hl' l]
    exact h₁.trans ((junctionNew_eq_mul _ j).trans (congrArg _ h₄.symm))
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    rw [one_mul, ← hl' l]
    exact (key d).1 (hnone _ fun i hi => he ((exists_edge_eq_iff _).2 ⟨i, hi⟩))

/-- The entries of a string of the toric code are not negative. -/
theorem layOp_toric_nonneg (ψ' ψ : Σ a b c, (signTheory false).V a b c)
    (c' c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x) :
    0 ≤ C.layOp (signTheory false) (signBraiding false) b s ψ' ψ
      (EuclideanSpace.single c 1) c' := by
  have hT U Z : 0 ≤ C.transferMatrix (signTheory false) (signBraiding false) b s U Z := by
    refine list_prod_apply_nonneg (fun K hK => ?_) _ _
    rw [List.mem_reverse, List.mem_map] at hK
    obtain ⟨(d | ⟨d, top, back⟩) | _, -, rfl⟩ := hK
    · intro Y X
      rw [StringPath.stepMatrix, Matrix.of_apply]
      split_ifs
      exacts [slideMatrix_toric_nonneg s d _ _, le_rfl, le_rfl]
    · intro Y X
      rw [StringPath.stepMatrix, Matrix.of_apply]
      split_ifs
      exacts [crossMatrix_toric_nonneg s d top back _ _, le_rfl]
    · intro Y X
      rw [StringPath.stepMatrix, Matrix.one_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
  rw [StringPath.layOp_apply]
  refine Finset.sum_nonneg fun c₁ _ => Finset.sum_nonneg fun X' _ => Finset.sum_nonneg fun X _ => ?_
  split_ifs
  · refine mul_nonneg (hT _ _) ?_
    rw [PiLp.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  · exact le_rfl

/-- On a configuration without defects at the vertices of its path an open string of the toric code
multiplies the labels of the edges by its own label. -/
theorem op_toric_single (hC : C.stop ≠ C.start) {l : E → ℤˣ}
    (hl : ∀ v ∈ C.vertices, ∏ d with Γ.vert d = v, l (Γ.edge d) = 1) :
    C.op (signTheory false) (signBraiding false) b s
        (EuclideanSpace.single (signConfig false l) 1) =
      EuclideanSpace.single (signConfig false (pathSign C s * l)) 1 := by
  have hl' e : (signTheory false).dartLabel Γ (signConfig false l) (b.1 e) = l e :=
    congrArg l (b.2.1 e)
  let lay (ψ' ψ : Σ a b c, (signTheory false).V a b c) := C.layOp (signTheory false)
    (signBraiding false) b s ψ' ψ (EuclideanSpace.single (signConfig false l) 1)
  -- the string and the old labels determine the junctions at both ends
  have hlab {ψ' ψ} (h : lay ψ' ψ ≠ 0) :
      (ψ.1 = s ∧ junctionOld (runsAlong Γ b true C.start.1) ψ = l (Γ.edge C.start.1)) ∧
        ψ'.1 = s ∧ junctionOld (runsAlong Γ b true C.stop.1) ψ' = l (Γ.edge C.stop.1) := by
    obtain ⟨c', h⟩ := not_forall.1 fun h' => h (PiLp.ext h')
    obtain ⟨c, hc, -, -, ⟨h₁, h₂, -⟩, h₃, h₄, -⟩ := StringPath.exists_of_layOp_apply_ne_zero hC h
    obtain rfl : c = signConfig false l :=
      not_not.1 fun hne => hc (by rw [PiLp.single_apply, if_neg hne])
    have hj {x} hx j := StringPath.labels_junction (K := K) (T := signTheory false) (b := b)
      (x := x) hx j
    obtain ⟨h₅, h₆, -⟩ := hj C.ends_mid.1 ψ
    obtain ⟨h₇, h₈, -⟩ := hj C.ends_mid.2 ψ'
    rw [hl'] at h₂ h₄
    exact ⟨⟨h₅.symm.trans h₁, h₆.symm.trans h₂⟩, h₇.symm.trans h₃, h₈.symm.trans h₄⟩
  obtain ⟨ψ, h₁, h₂⟩ := StringPath.exists_junctionOld_eq (signTheory false)
    (runsAlong Γ b true C.start.1) s (l (Γ.edge C.start.1))
  obtain ⟨h₃, h₄, -⟩ := StringPath.labels_junction (T := signTheory false) (b := b) C.ends_mid.1 ψ
  have hiso : ∑ ψ', inner ℂ (lay ψ' ψ) (lay ψ' ψ) = 1 := by
    refine (StringPath.sum_inner_layOp hC (fun v hv => (isAdmissibleAt_signConfig_iff false
      K.trivalent b l v).2 (hl v hv)) (h₃.trans h₁) (h₄.trans (h₂.trans (hl' _).symm)) ψ _).trans ?_
    rw [if_pos rfl, PiLp.single_apply, if_pos rfl]
  obtain ⟨ψ', -, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hiso.trans_ne one_ne_zero)
  replace hψ := hlab (ψ' := ψ') (ψ := ψ) fun h => hψ (by rw [h, inner_zero_left])
  have huniq {j' j} (hj : ¬ (j' = ψ' ∧ j = ψ)) : lay j' j = 0 := by
    by_contra h
    obtain ⟨⟨h₃, h₄⟩, h₅, h₆⟩ := hlab h
    exact hj ⟨eq_of_junctionOld_eq (h₅.trans hψ.2.1.symm) (h₆.trans hψ.2.2.symm),
      eq_of_junctionOld_eq (h₃.trans hψ.1.1.symm) (h₄.trans hψ.1.2.symm)⟩
  -- so one entry remains, which is not negative and has norm one
  rw [Finset.sum_eq_single ψ' (fun j _ hj => by rw [huniq fun h => hj h.1, inner_zero_left])
    (by simp)] at hiso
  have hop : C.op (signTheory false) (signBraiding false) b s
      (EuclideanSpace.single (signConfig false l) 1) = lay ψ' ψ := by
    rw [StringPath.op_eq_sum_layOp, if_neg hC]
    simp only [sum_apply]
    refine (Finset.sum_eq_single ψ' (fun j' _ hj => Finset.sum_eq_zero fun j _ =>
      huniq fun h => hj h.1) (by simp)).trans (Finset.sum_eq_single ψ (fun j _ hj =>
        huniq fun h => hj h.2) (by simp))
  have hu : lay ψ' ψ = EuclideanSpace.single (signConfig false (pathSign C s * l))
      (lay ψ' ψ (signConfig false (pathSign C s * l))) := PiLp.ext fun c' => by
    rw [PiLp.single_apply]
    split_ifs with h
    · rw [h]
    · exact not_not.1 (mt (eq_signConfig_of_layOp_ne_zero hC) h)
  have h0 : 0 ≤ lay ψ' ψ (signConfig false (pathSign C s * l)) := layOp_toric_nonneg _ _ _ _
  have h1 : ‖lay ψ' ψ (signConfig false (pathSign C s * l))‖ = 1 := by
    refine ((congrArg norm hu).trans (PiLp.norm_single 2 _ _ _)).symm.trans
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hiso, RCLike.one_re]
  rw [hop, hu, Complex.eq_coe_norm_of_nonneg h0, h1, Complex.ofReal_one]

/-- **The string operators of the toric code**: on the states without defects at the vertices of its
path an open string with the label `-1` is the product of the operators `σ^x` of its edges. -/
theorem StringPath.op_toric_apply (hC : C.stop ≠ C.start)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory false).SiteBasis Γ x)}
    (hx : ∀ v ∈ C.vertices, (signTheory false).vertexProj Γ b v x = x) :
    C.op (signTheory false) (signBraiding false) b s x = edgeFlip false (pathSign C s) x := by
  rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨l, rfl⟩ := exists_eq_signConfig false c
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_smul, map_smul]
  by_cases hl : x (signConfig false l) = 0
  · rw [hl, zero_smul, zero_smul]
  rw [op_toric_single hC fun v hv =>
    (vertexProj_eq_self_iff false K.trivalent b v).1 (hx v hv) l hl]
  refine congrArg _ (ext_signConfig false fun m => ?_)
  rw [edgeFlip_apply_signConfig, PiLp.single_apply, PiLp.single_apply]
  have hinj := (signConfigEquiv (V := V) (Γ := Γ) false).injective
  refine if_congr ?_ rfl rfl
  refine hinj.eq_iff.trans (Iff.trans ?_ hinj.eq_iff.symm)
  have h1 (y : E → ℤˣ) : pathSign C s * (pathSign C s * y) = y := by
    funext e
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, Int.units_mul_self, one_mul]
  constructor <;> rintro rfl <;> rw [h1]

/-- **The product of the operators `σ^x` of some edges commutes with the Hamiltonian of the toric
code except at two vertices** if and only if an even number of these edges meets each other
vertex. -/
theorem commutesExceptAt_edgeFlip_iff {P : Type} {L : PlaquetteCurves Γ P}
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) {ε : E → ℤˣ} {u v : V} :
    CommutesExceptAt L (signTheory false) (signBraiding false) b (edgeFlip false ε) u v ↔
      ∀ w, w ≠ u → w ≠ v → ∏ d with Γ.vert d = w, ε (Γ.edge d) = 1 := by
  refine ⟨fun h w hu hv => ?_, fun h => ⟨fun w hu hv =>
    commute_edgeFlip_vertexProj false L.trivalent b (h w hu hv), fun p hu hv =>
      commute_edgeFlip_plaquetteOp once b p fun w hw =>
        h w (ne_of_mem_of_not_mem hw hu) (ne_of_mem_of_not_mem hw hv)⟩⟩
  -- the state in which all labels are `1`
  obtain ⟨x, hx0, hx⟩ : ∃ x, x ≠ 0 ∧ (signTheory false).vertexProj Γ b w x = x := by
    refine ⟨EuclideanSpace.single (signConfig false 1) 1,
      (PiLp.single_eq_zero_iff ..).not.2 one_ne_zero,
      (vertexProj_eq_self_iff false L.trivalent b w).2 fun l hl => ?_⟩
    rw [PiLp.single_apply, ite_ne_right_iff] at hl
    rw [(signConfigEquiv (V := V) (Γ := Γ) false).injective hl.1]
    exact Finset.prod_const_one
  by_contra hw
  have h₁ := (vertexProj_edgeFlip false ε L.trivalent b hx).trans (if_neg hw)
  have h₂ := DFunLike.congr_fun (h.vertexProj w hu hv).eq x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hx, h₁] at h₂
  exact hx0 ((edgeFlip_eq_zero_iff false ε).1 h₂)

end Toric

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

/-- **Laying an open string preserves norms**: the parts of its operator in which the junction at
the start fits the old label of the edge there, summed over the junctions at the end. -/
theorem StringPath.sum_norm_endOp {C : StringPath K} (hC : C.stop ≠ C.start)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w)
    {ψ : Junction T s} (hψ : junctionOld (runsAlong Γ b true C.start.1) ⟨s, ψ⟩ =
      T.dartLabel Γ c (b.1 (Γ.edge C.start.1))) :
    ∑ ψ', ‖C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1)‖ ^ 2 = 1 := by
  obtain ⟨h₁, h₂, -⟩ := labels_junction (T := T) (b := b) C.ends_mid.1 ⟨s, ψ⟩
  have h := sum_inner_layOp (B := B) hC hc h₁ (h₂.trans hψ) ⟨s, ψ⟩ (EuclideanSpace.single c 1)
  rw [if_pos rfl, PiLp.single_apply, if_pos rfl] at h
  refine (sum_junction (f := fun ψ' => ‖C.layOp T B b s ψ' ⟨s, ψ⟩ (EuclideanSpace.single c 1)‖ ^ 2)
    fun ψ' hψ' => ?_).trans ?_
  · simp [layOp_eq_zero fun h => hψ' h.1]
  · simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), ← map_sum, h, RCLike.one_re]

/-- **The open paths are those whose strings make pairs of excitations**, in a lattice with a ground
state, for every label other than the unit. -/
theorem StringPath.exists_createsExcitations_op_iff (C : StringPath K)
    (hK : ∃ f, IsSubsystem i L K f) (hL : ∀ d, L.HasPassage d)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (h0 : Ω ≠ 0) (hs : s ≠ T.one) :
    (∃ u v, CreatesExcitations L T B b (C.op T B b s) u v) ↔ C.IsOpenPath := by
  refine ⟨?_, fun hC => ⟨_, _, C.createsExcitations_op hK hL once hC hs⟩⟩
  rintro ⟨u, v, h⟩
  have hv w := h.vertexProj_ne_iff hΩ h0 w
  have hne : u ≠ v := by
    obtain ⟨⟨_, _, _, C', _, _, -, hC', he, -⟩, -⟩ := h
    rintro rfl
    exact hC'.2 (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 rfl))
  obtain ⟨h₁, h₂, -⟩ := C.ends_of_vertexProj_op_ne (vertexProj_of_mem_groundSpace hΩ) hne
    fun w => (hv w).2
  exact ⟨h₁, h₂⟩

end FurtherNotions.BoundaryStrings
