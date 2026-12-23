/-
The vertex terms of the half space commute with the plaquette terms.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.LatticeEnds
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# Vertex terms and plaquette terms commute

A plaquette term joins only configurations that are admissible at the nodes of its loop, and it
leaves the labels of the legs of these nodes as they are.

## Main results

* `HigherFusion.WalkerWang.flowLabel_leg_eq_of_ne_zero`: the legs keep their labels.
* `HigherFusion.WalkerWang.commute_vertexTerm_plaquetteTerm`: the terms commute.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures Quantum.Lattice

set_option synthInstance.maxSize 2000

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette}

/-- The state at an edge is determined by the label read forwards along the splitting. -/
theorem apply_eq_of_flowLabel_eq {X : Finset Site} {c c' : ∀ y : X, Fin (localDim T y)} {e : Edge}
    (h : Sum.inl e ∈ X) (he : flowLabel S T c e = flowLabel S T c' e) :
    c ⟨_, h⟩ = c' ⟨_, h⟩ := by
  have hs : stateOn T c (Sum.inl e) h = stateOn T c' (Sum.inl e) h := by
    rw [flowLabel, flowLabel, dif_pos h, dif_pos h] at he
    have key : ∀ a b : M, (if S.forward e then a else T.dual a) =
        (if S.forward e then b else T.dual b) → a = b := fun a b hab => by
      cases hf : S.forward e <;> simp only [hf, if_true, if_false, Bool.false_eq_true] at hab
      · simpa only [T.dual_dual] using congrArg T.dual hab
      · exact hab
    exact key _ _ he
  exact (Fintype.equivFin _).symm.injective hs

/-- Admissibility at a node only depends on the sites of the node. -/
theorem isAdmissibleAt_congr {X Y : Finset Site} {x : Node} (hX : nodeSites S x ⊆ X)
    (hY : nodeSites S x ⊆ Y) {c : ∀ y : X, Fin (localDim T y)} {d : ∀ y : Y, Fin (localDim T y)}
    (h : ∀ s (hs : s ∈ nodeSites S x), c ⟨s, hX hs⟩ = d ⟨s, hY hs⟩) :
    IsAdmissibleAt S T c x ↔ IsAdmissibleAt S T d x := by
  have hx : Sum.inr x ∈ nodeSites S x := Finset.mem_insert_self _ _
  have hn : nodeState T c x = nodeState T d x := by
    rw [nodeState, nodeState, dif_pos (hX hx), dif_pos (hY hx), stateOn, stateOn, h _ hx]
  have hl : ∀ a ∈ S.ends x, flowLabel S T c (endEdge x a) = flowLabel S T d (endEdge x a) :=
    fun a ha => by
      have hs : Sum.inl (endEdge x a) ∈ nodeSites S x :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
      rw [flowLabel, flowLabel, dif_pos (hX hs), dif_pos (hY hs), stateOn, stateOn, h _ hs]
  constructor <;> rintro ⟨s, hs, hs'⟩
  · refine ⟨s, hn.symm.trans hs, fun r a b hr ha hb h₁ h₂ h₃ => ?_⟩
    simpa only [hl r hr, hl a ha, hl b hb] using hs' r a b hr ha hb h₁ h₂ h₃
  · refine ⟨s, hn.trans hs, fun r a b hr ha hb h₁ h₂ h₃ => ?_⟩
    simpa only [hl r hr, hl a ha, hl b hb] using hs' r a b hr ha hb h₁ h₂ h₃

/-- An entry of a plaquette term that does not vanish joins configurations that are admissible at
the nodes of the loop. -/
theorem isAdmissibleAt_of_ne_zero {c c' : ∀ y : plaquetteSites S P, Fin (localDim T y)}
    (h : opMatrix (plaquetteTerm S T B P) c' c ≠ 0) (i : Fin (loopLength S P)) :
    IsAdmissibleAt S T c' (visit S P i).node ∧ IsAdmissibleAt S T c (visit S P i).node := by
  classical
  by_contra hi
  refine h ?_
  rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  exact if_neg fun h' => hi (h' i)

/-- An entry of a plaquette term that does not vanish keeps the labels of the legs. -/
theorem flowLabel_leg_eq_of_ne_zero {c c' : ∀ y : plaquetteSites S P, Fin (localDim T y)}
    (h : opMatrix (plaquetteTerm S T B P) c' c ≠ 0) (i : Fin (loopLength S P)) :
    flowLabel S T c' (endEdge (visit S P i).node (S.leg (visit S P i))) =
      flowLabel S T c (endEdge (visit S P i).node (S.leg (visit S P i))) := by
  classical
  rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply] at h
  split_ifs at h with hadm
  · by_contra hne
    refine h ?_
    suffices hs : ∀ s, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        ((plaquetteLoop S P).loopOp T (mirrorBraiding B) (patchBranching S P) () s)
        (patchConfig S T P c') (patchConfig S T P c) = 0 by
      simp only [PlaquetteCurves.plaquetteOp, map_smul, map_sum]
      erw [Matrix.smul_apply, Matrix.sum_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
      exact mul_eq_zero_of_right _ (hs s)
    intro s
    rw [PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply]
    erw [Matrix.of_apply, if_neg]
    rintro ⟨hoff, -⟩
    refine hne ?_
    have hrung := hoff (Sum.inr i) fun x _ hx he => by
      obtain ⟨-, hon⟩ :=
        Patch.onSide_point (visitOri S P) (fun i => S.route (visit S P i)) x
      obtain ⟨⟨s', j', k⟩, c₀, t, l⟩ := x
      obtain rfl : c₀ = false := hx
      simp only [Patch.onSide, Bool.and_eq_true, decide_eq_true_eq] at hon
      fin_cases k <;> simp [Patch.prism, Patch.edgeOf] at he hon
    have hdir := (patchBranching S P).2.1 (Sum.inr i)
    simp only [FusionTheory.dartLabel, patchConfig] at hrung
    simpa [hdir, patchLabel] using hrung
  · exact absurd rfl h

/-- An entry of a plaquette term that does not vanish keeps the states that a node off the loop
shares with the plaquette. -/
theorem apply_eq_of_ne_zero {c c' : ∀ y : plaquetteSites S P, Fin (localDim T y)}
    (h : opMatrix (plaquetteTerm S T B P) c' c ≠ 0) {x : Node}
    (hx : ∀ i, x ≠ (visit S P i).node) {s : Site} (hs : s ∈ nodeSites S x)
    (hP : s ∈ plaquetteSites S P) : c' ⟨s, hP⟩ = c ⟨s, hP⟩ := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hP
  rcases Finset.mem_insert.1 hs with rfl | hs'
  · rcases Finset.mem_insert.1 hi with h' | h'
    · exact absurd (Sum.inr_injective h') (hx i)
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h'
      exact nomatch ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs'
  rcases Finset.mem_insert.1 hi with h' | h'
  · exact nomatch h'
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 h'
  replace hae := Sum.inl_injective hae
  have hloop : ∀ j, endEdge x e ≠ endEdge (visit S P j).node (visit S P j).forth := fun j hj => by
    rcases eq_visit_of_endEdge_eq P he hj with ⟨hn, -⟩ | ⟨hn, -⟩ <;> exact hx _ hn
  have hf : a ≠ (visit S P i).forth := fun h' => hloop i (h' ▸ hae.symm)
  have hb : a ≠ (visit S P i).back := fun h' => by
    have hj := (joins_visit (S := S) P ((finRotate _).symm i)).1
    rw [Equiv.apply_symm_apply] at hj
    exact hloop _ ((h' ▸ hae.symm).trans hj.symm)
  refine apply_eq_of_flowLabel_eq (S := S) hP ?_
  rw [← hae, (S.leg_iff P i a).2 ⟨ha, hb, hf⟩]
  exact flowLabel_leg_eq_of_ne_zero h i

set_option maxHeartbeats 800000 in
-- unfolding membership in the sites of a plaquette is slow
/-- An entry of a plaquette term, in a volume, that does not vanish keeps admissibility at every
node. -/
theorem isAdmissibleAt_iff_of_ne_zero {x : Node} {Λ : Finset Site} (hx : nodeSites S x ⊆ Λ)
    (hP : plaquetteSites S P ⊆ Λ) {u v : ∀ y : Λ, Fin (localDim T y)}
    (hoff : ∀ y : Λ, (y : Site) ∉ plaquetteSites S P → u y = v y)
    (h : opMatrix (plaquetteTerm S T B P) (fun y => u ⟨y, hP y.2⟩) (fun y => v ⟨y, hP y.2⟩) ≠ 0) :
    IsAdmissibleAt S T u x ↔ IsAdmissibleAt S T v x := by
  by_cases hloop : ∃ i, x = (visit S P i).node
  · obtain ⟨i, rfl⟩ := hloop
    have hi : nodeSites S (visit S P i).node ⊆ plaquetteSites S P := fun s hs =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩
    obtain ⟨h₁, h₂⟩ := isAdmissibleAt_of_ne_zero h i
    refine iff_of_true ?_ ?_
    · refine (isAdmissibleAt_congr hi hx ?_).1 h₁
      intro s hs
      rfl
    · refine (isAdmissibleAt_congr hi hx ?_).1 h₂
      intro s hs
      rfl
  · push Not at hloop
    refine isAdmissibleAt_congr hx hx fun s hs => ?_
    by_cases hs' : s ∈ plaquetteSites S P
    · exact apply_eq_of_ne_zero h hloop hs hs'
    · exact hoff ⟨s, hx hs⟩ hs'

/-- In every volume that contains both, a vertex term commutes with a plaquette term. -/
theorem commute_vertexTerm_plaquetteTerm {x : Node} {Λ : Finset Site}
    (hx : nodeSites S x ⊆ Λ) (hP : plaquetteSites S P ⊆ Λ) :
    Commute (includeOp hx (vertexTerm S T x)) (includeOp hP (plaquetteTerm S T B P)) := by
  classical
  have hV : opMatrix (includeOp hx (vertexTerm S T x)) =
      Matrix.diagonal fun u => if IsAdmissibleAt S T u x then 1 else 0 := by
    ext u v
    rw [opMatrix_includeOp, vertexTerm, opMatrix, StarAlgEquiv.symm_apply_apply]
    by_cases huv : u = v
    · subst huv
      rw [if_pos (fun _ _ => rfl), Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact if_congr (isAdmissibleAt_congr subset_rfl hx fun _ _ => rfl) rfl rfl
    · rw [Matrix.diagonal_apply_ne _ huv]
      refine ite_eq_right_iff.2 fun hoff => Matrix.diagonal_apply_ne _ fun h' => huv ?_
      refine funext fun y => ?_
      by_cases hy : (y : Site) ∈ nodeSites S x
      · exact congrFun h' ⟨y, hy⟩
      · exact hoff y hy
  have hmul : ∀ a b : VolumeOp (localDim T) Λ, opMatrix (a * b) = opMatrix a * opMatrix b :=
    fun a b => map_mul _ a b
  refine opMatrix_injective ?_
  rw [hmul, hmul, hV]
  ext u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  by_cases h : opMatrix (includeOp hP (plaquetteTerm S T B P)) u v = 0
  · rw [h, zero_mul, zero_mul]
  · congr 1
    rw [opMatrix_includeOp] at h
    split_ifs at h with hoff
    · exact if_congr (isAdmissibleAt_iff_of_ne_zero hx hP hoff h) rfl rfl
    · exact absurd rfl h

end HigherFusion.WalkerWang
