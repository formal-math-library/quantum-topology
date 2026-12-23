import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.Basic

/-!
# The path model of the Jones projections as a string algebra

## Main statements

* `Published2.Links.PathModel.levelEquiv`: the algebras of the path model are the levels of the
  official string algebra of the half-line on which the model lives.
* `Published2.Links.PathModel.levelEquiv_incl`: their inclusions correspond.
* `Published2.Links.PathModel.levelEquiv_jonesProj`: their Jones projections correspond.
-/

open Matrix

namespace Published2.Links.PathModel

open Canon.PathModel Published2.Paragroup

variable {δ : ℝ}

/-- The half-line on which the path model lives: one edge joins consecutive vertices. -/
noncomputable def halfLine (δ : ℝ) : BipartiteMultigraph (Vertex δ) where
  adj i j := if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
  adj_comm i j := by simp only [or_comm]
  side i := i.1.bodd
  side_ne i j h := by obtain h | h := (ite_ne_right_iff.1 h).1 <;> simp [← h]

theorem adj_halfLine {j : Vertex δ} (i : Step j) : (halfLine δ).adj i.1 j = 1 := if_pos i.2

/-- The edges at a vertex of the half-line are its neighbours. -/
noncomputable def edgeEquiv (j : Vertex δ) : EdgeTo (halfLine δ) j ≃ Step j where
  toFun e := ⟨e.source, (ite_ne_right_iff.1 e.index.pos.ne').1⟩
  invFun i := ⟨i.1, 0, by rw [adj_halfLine]; exact one_pos⟩
  left_inv e := by
    have : Subsingleton (Fin ((halfLine δ).adj e.source j)) := by
      rw [adj_halfLine ⟨e.source, (ite_ne_right_iff.1 e.index.pos.ne').1⟩]
      infer_instance
    exact congrArg (EdgeTo.mk e.source) (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The half-line as a graph of the official string algebras: one edge leads from outside to its
first vertex. -/
noncomputable def stringGraph (hδ : IsAdmissible δ) : StringGraph (Vertex δ) where
  graph := halfLine δ
  Start v := {_x : Unit // v.1 = 0}
  finite_start := by
    refine .of_injective (fun _ => ()) fun ⟨v, ⟨_, hv⟩⟩ ⟨w, ⟨_, hw⟩⟩ _ => ?_
    obtain rfl : v = w := Subtype.ext (hv.trans hw.symm)
    rfl
  nonempty_start := ⟨⟨⟨0, fun i hi => by simp [Nat.le_zero.1 hi, weight]⟩, ⟨(), rfl⟩⟩⟩
  finite_edge j := .of_equiv _ (edgeEquiv j).symm
  weight v := v.weight
  weight_pos v := v.weight_pos
  eigenvalue := δ
  eigenvalue_pos := hδ.pos
  sum_weight j := by
    rw [← finsum_comp_equiv (edgeEquiv j).symm, finsum_eq_sum_of_fintype]
    exact sum_step_weight hδ j

/-- The walks of the path model are the official paths. -/
noncomputable def pathEquiv (hδ : IsAdmissible δ) :
    ∀ (n : ℕ) (j : Vertex δ), (stringGraph hδ).Path n j ≃ Walk n j
  | 0, _ => ⟨fun | .start s => s, fun s => .start s, fun | .start _ => rfl, fun _ => rfl⟩
  | n + 1, j => ((stringGraph hδ).pathSuccEquiv n j).trans
      (Equiv.sigmaCongr (edgeEquiv j) fun e => pathEquiv hδ n e.source)

/-- **The algebras of the path model.** They are the levels of the official string algebra of the
half-line. -/
noncomputable def levelEquiv (hδ : IsAdmissible δ) (n : ℕ) :
    (stringGraph hδ).Level n ≃⋆ₐ[ℂ] Canon.PathModel.Level δ n where
  toFun x j := (x j).submatrix (pathEquiv hδ n j).symm (pathEquiv hδ n j).symm
  invFun y j := (y j).submatrix (pathEquiv hδ n j) (pathEquiv hδ n j)
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := funext fun j => by simp only [Pi.mul_apply, submatrix_mul_equiv]
  map_add' x y := rfl
  map_smul' r x := rfl
  map_star' x := rfl

theorem levelEquiv_apply (hδ : IsAdmissible δ) {n : ℕ} (x : (stringGraph hδ).Level n)
    {j : Vertex δ} (p q : (stringGraph hδ).Path n j) :
    levelEquiv hδ n x j (pathEquiv hδ n j p) (pathEquiv hδ n j q) = x j p q := by
  change x j ((pathEquiv hδ n j).symm _) ((pathEquiv hδ n j).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **The inclusions of the path model.** A matrix acts on the initial parts of longer walks as the
official inclusion of its level in the next one says. -/
theorem levelEquiv_incl (hδ : IsAdmissible δ) (n : ℕ) (x : (stringGraph hδ).Level n) :
    levelEquiv hδ (n + 1) ((stringGraph hδ).incl n x) = up (levelEquiv hδ n x) := by
  ext j u v
  obtain ⟨p, rfl⟩ := (pathEquiv hδ (n + 1) j).surjective u
  obtain ⟨q, rfl⟩ := (pathEquiv hδ (n + 1) j).surjective v
  rw [levelEquiv_apply]
  cases p with | snoc e p
  cases q with | snoc f q
  obtain rfl | h := eq_or_ne e f
  · rw [StringGraph.incl_apply]
    exact (levelEquiv_apply hδ x p q).symm.trans (up_apply_same _ (edgeEquiv j e) _ _).symm
  · rw [StringGraph.incl_apply_of_ne _ h]
    exact (up_apply_ne _ ((edgeEquiv j).injective.ne h) _ _).symm

theorem cup_eq_excursion (hδ : IsAdmissible δ) {k : ℕ} {j : Vertex δ}
    (x : (stringGraph hδ).Path (k + 2) j) (p : (stringGraph hδ).Path k j) :
    (stringGraph hδ).cup k j x p =
      excursion k j (pathEquiv hδ (k + 2) j x) (pathEquiv hδ k j p) := by
  by_cases h : ∃ e, x = p.detour e
  · obtain ⟨e, rfl⟩ := h
    refine Eq.trans ?_ (excursion_back (edgeEquiv j e) _).symm
    rw [StringGraph.cup, of_apply, Finset.sum_eq_single e, if_pos rfl]
    · exact congrArg Complex.ofReal (Real.sqrt_div e.source.weight_pos.le _).symm
    · exact fun f _ hf => if_neg fun h => hf (StringGraph.Path.detour_inj.1 h).2.symm
    · exact fun h => absurd (Finset.mem_univ e) h
  · rw [excursion_eq_zero fun i hi => h ⟨(edgeEquiv j).symm i, ?_⟩, StringGraph.cup, of_apply]
    · exact Finset.sum_eq_zero fun e _ => if_neg fun he => h ⟨e, he⟩
    · exact (pathEquiv hδ (k + 2) j).injective hi

/-- **The Jones projections of the path model.** They are the official ones of the half-line. -/
theorem levelEquiv_jonesProj (hδ : IsAdmissible δ) (k : ℕ) :
    levelEquiv hδ (k + 2) ((stringGraph hδ).jonesProj k) = proj k := by
  ext j u v
  obtain ⟨p, rfl⟩ := (pathEquiv hδ (k + 2) j).surjective u
  obtain ⟨q, rfl⟩ := (pathEquiv hδ (k + 2) j).surjective v
  rw [levelEquiv_apply, StringGraph.jonesProj_eq, proj, mul_apply, mul_apply,
    ← Equiv.sum_comp (pathEquiv hδ k j)]
  simp only [conjTranspose_apply, cup_eq_excursion]

end Published2.Links.PathModel
