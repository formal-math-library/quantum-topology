/-
The strings on a multiple edge and the tensor powers of a matrix algebra.
-/
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.Links2.Paragroup.MatrixUnits
import Canon.Lemmas.Links2.Paragroup.RowTrace

/-!
# Strings on a multiple edge

The algebras of strings on the graph with two vertices and `d` edges are the tensor powers of the
algebra of `d × d` matrices. The trace and the Jones projections correspond to those of the
λ-lattice of the tensor powers.

* `Published2.Paragroup.MultiEdge.hom`: the homomorphisms onto the tensor powers.
-/

open Matrix TensorTower

namespace Published2.Paragroup

/-- The graph with two vertices that are joined by `d` edges. -/
def multiEdge (d : ℕ) : BipartiteMultigraph Bool where
  adj a b := if a = b then 0 else d
  adj_comm a b := by simp only [eq_comm]
  side := id
  side_ne a b h := fun hab => h (if_pos hab)

variable (d : ℕ) [NeZero d]

theorem isPerronFrobenius_multiEdge : (multiEdge d).IsPerronFrobenius d fun _ => 1 :=
  ⟨Nat.cast_pos.2 (NeZero.pos d), fun _ => one_pos, fun v => by cases v <;> simp [multiEdge]⟩

/-- The strings that start at one of the two vertices. -/
noncomputable def multiEdgeStrings : StringGraph Bool :=
  .ofPerronFrobenius (multiEdge d) (isPerronFrobenius_multiEdge d) false

namespace MultiEdge

variable {d}

theorem source_ne {w : Bool} (e : EdgeTo (multiEdgeStrings d).graph w) : e.source ≠ w := fun h =>
  e.index.pos.ne' (if_pos h)

/-- The edges at a vertex are numbered. -/
noncomputable def label {w : Bool} (e : EdgeTo (multiEdgeStrings d).graph w) : Fin d :=
  e.index.cast (if_neg (source_ne e))

/-- The edges at a vertex are numbered. -/
noncomputable def labelEquiv (w : Bool) : EdgeTo (multiEdgeStrings d).graph w ≃ Fin d where
  toFun := label
  invFun k := ⟨!w, k.cast (if_neg (by cases w <;> decide)).symm⟩
  left_inv e := by
    obtain ⟨v, k⟩ := e
    have h : v = !w := by
      have := source_ne (⟨v, k⟩ : EdgeTo (multiEdgeStrings d).graph w)
      cases v <;> cases w <;> simp_all
    subst h
    rfl
  right_inv k := rfl

theorem label_rev {w : Bool} (e : EdgeTo (multiEdgeStrings d).graph w) : label e.rev = label e :=
  rfl

/-- The products of matrix units that belong to two paths of the same length. -/
noncomputable def pathUnit (i : ℕ) : ∀ {n : ℕ} {v w : Bool}, (multiEdgeStrings d).Path n v →
    (multiEdgeStrings d).Path n w → TensorTower d
  | _, _, _, .start _, .start _ => 1
  | n + 1, _, _, .snoc e p, .snoc f q => pathUnit i p q * siteUnit (i + n) (label e) (label f)

variable {i n : ℕ} {v w : Bool}

theorem pathUnit_mem (p : (multiEdgeStrings d).Path n v) (q : (multiEdgeStrings d).Path n w) :
    pathUnit i p q ∈ interval d i (i + n) := by
  induction p generalizing w with
  | start _ => cases q; exact one_mem _
  | @snoc n _ e p ih =>
    cases q with | snoc f q
    refine mul_mem (interval_mono i (i + n) i _ le_rfl (by omega) (ih q)) ?_
    exact loc_mono (by simp) (siteUnit_mem_loc (i + n) (label e) (label f))

theorem siteUnit_mul_pathUnit (k l : Fin d) (p : (multiEdgeStrings d).Path n v)
    (q : (multiEdgeStrings d).Path n w) :
    siteUnit (i + n) k l * pathUnit i p q = pathUnit i p q * siteUnit (i + n) k l :=
  siteUnit_commute (by simp) k l (pathUnit_mem p q)

theorem star_pathUnit (p : (multiEdgeStrings d).Path n v) (q : (multiEdgeStrings d).Path n w) :
    star (pathUnit i p q) = pathUnit i q p := by
  induction p generalizing w with
  | start _ => cases q; exact star_one _
  | @snoc n _ e p ih =>
    cases q with | snoc f q
    rw [pathUnit, star_mul, ih, star_siteUnit, siteUnit_mul_pathUnit, pathUnit]

theorem snoc_eq_snoc_iff (e : EdgeTo (multiEdgeStrings d).graph v)
    (f : EdgeTo (multiEdgeStrings d).graph w)
    (p : (multiEdgeStrings d).Path n e.source) (q : (multiEdgeStrings d).Path n f.source) :
    (⟨v, .snoc e p⟩ : Σ v, (multiEdgeStrings d).Path (n + 1) v) = ⟨w, .snoc f q⟩ ↔
      (⟨e.source, p⟩ : Σ v, (multiEdgeStrings d).Path n v) = ⟨f.source, q⟩ ∧ label e = label f := by
  constructor
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, h⟩ := StringGraph.Path.snoc.inj (eq_of_heq h)
    exact ⟨Sigma.ext rfl h, rfl⟩
  · rintro ⟨h1, h2⟩
    have h : v = w := by
      have h3 := source_ne e
      have h4 := source_ne f
      have h5 : e.source = f.source := congrArg Sigma.fst h1
      rw [h5] at h3
      cases v <;> cases w <;> simp_all
    subst h
    obtain rfl := (labelEquiv v).injective h2
    obtain rfl := eq_of_heq (Sigma.mk.inj h1).2
    rfl

open Classical in
theorem pathUnit_mul {v' w' : Bool} (p : (multiEdgeStrings d).Path n v)
    (q : (multiEdgeStrings d).Path n w) (p' : (multiEdgeStrings d).Path n v')
    (q' : (multiEdgeStrings d).Path n w') : pathUnit i p q * pathUnit i p' q' =
      if (⟨w, q⟩ : Σ v, (multiEdgeStrings d).Path n v) = ⟨v', p'⟩ then pathUnit i p q' else 0 := by
  induction p generalizing w v' w' with
  | start _ =>
    cases q with | start s
    cases p' with | start t
    cases q' with | start _
    obtain ⟨rfl⟩ := s
    obtain ⟨rfl⟩ := t
    rw [if_pos rfl]
    exact one_mul 1
  | @snoc n _ e p ih =>
    cases q with | snoc f q
    cases p' with | snoc e' p'
    cases q' with | snoc f' q'
    rw [pathUnit, pathUnit, pathUnit, mul_assoc, ← mul_assoc (siteUnit _ _ _),
      siteUnit_mul_pathUnit, mul_assoc, ← mul_assoc, ih, siteUnit_mul_siteUnit]
    simp only [snoc_eq_snoc_iff, ite_and]
    split_ifs <;> simp

theorem sum_siteUnit (j : ℕ) (v : Bool) :
    ∑ e : EdgeTo (multiEdgeStrings d).graph v, siteUnit j (label e) (label e) = 1 := by
  rw [← sum_siteUnit_diag j]
  exact Fintype.sum_equiv (labelEquiv v) _ _ fun e => rfl

theorem sum_pathUnit_snoc (p q : (multiEdgeStrings d).Path n v) :
    ∑ e : EdgeTo (multiEdgeStrings d).graph v, pathUnit i (.snoc e.rev p) (.snoc e.rev q) =
      pathUnit i p q := by
  simp only [pathUnit, label_rev]
  rw [← Finset.mul_sum, sum_siteUnit, mul_one]

theorem isUnits_pathUnit (i n : ℕ) :
    StringGraph.IsUnits fun v (p q : (multiEdgeStrings d).Path n v) => pathUnit i p q where
  star_eq v p q := star_pathUnit p q
  mul_eq v p q r := by rw [pathUnit_mul, if_pos rfl]
  mul_eq_zero v w p q p' q' h := by rw [pathUnit_mul, if_neg h]
  sum_eq := by
    induction n with
    | zero =>
      rw [Finset.sum_eq_single ⟨false, .start ⟨rfl⟩⟩]
      · rfl
      · rintro ⟨v, p⟩ _ h
        cases p with | start s
        obtain ⟨rfl⟩ := s
        exact absurd rfl h
      · exact fun h => absurd (Finset.mem_univ _) h
    | succ n ih =>
      rw [← ih, ← ((multiEdgeStrings d).pathEdgeEquiv n).symm.sum_comp, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun p _ => sum_pathUnit_snoc p.2 p.2

/-- The strings of length `n`, as elements of the tensor power at the sites `i, …, i + n - 1`. -/
noncomputable def hom (d : ℕ) [NeZero d] (i n : ℕ) :
    (multiEdgeStrings d).Level n →⋆ₐ[ℂ] TensorTower d :=
  StringGraph.ofUnits _ (isUnits_pathUnit i n)

theorem hom_string (p q : (multiEdgeStrings d).Path n v) :
    hom d i n (StringGraph.string p q) = pathUnit i p q :=
  StringGraph.ofUnits_string _ _ p q

theorem hom_incl (i n : ℕ) (x : (multiEdgeStrings d).Level n) :
    hom d i (n + 1) ((multiEdgeStrings d).incl n x) = hom d i n x := by
  refine DFunLike.congr_fun (StringGraph.hom_ext
    (f := (hom d i (n + 1)).comp ((multiEdgeStrings d).incl n)) fun v p q => ?_) x
  rw [StarAlgHom.comp_apply, StringGraph.incl_string, map_sum, hom_string, ← sum_pathUnit_snoc]
  exact Finset.sum_congr rfl fun e _ => hom_string _ _

theorem range_hom (i n : ℕ) : (hom d i n).range = interval d i (i + n) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change hom d i n x ∈ _
    rw [← StringGraph.sum_sigma_smul_string x, map_sum]
    refine sum_mem fun p _ => ?_
    rw [map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, hom_string]
    exact SMulMemClass.smul_mem _ (pathUnit_mem _ _)
  · induction n with
    | zero => exact (interval_eq_bot i (i + 0) le_rfl).trans_le bot_le
    | succ n ih =>
      intro x hx
      have he : (Finset.Ico i (i + (n + 1))).erase (i + n) = Finset.Ico i (i + n) := by
        ext; simp; omega
      obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit (a := i + n) (by simp) hx
      refine sum_mem fun k _ => sum_mem fun l _ => mul_mem ?_ ?_
      · obtain ⟨z, hz⟩ := ih (he ▸ hy k l)
        exact ⟨(multiEdgeStrings d).incl n z, (hom_incl i n z).trans hz⟩
      · have h : siteUnit (i + n) k l = ∑ p : Σ v, (multiEdgeStrings d).Path n v,
            hom d i (n + 1) (StringGraph.string (v := !p.1)
              (.snoc ((labelEquiv p.1).symm k).rev p.2)
              (.snoc ((labelEquiv p.1).symm l).rev p.2)) := by
          rw [← one_mul (siteUnit (i + n) k l), ← (isUnits_pathUnit i n).sum_eq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by rw [hom_string]; rfl
        rw [h]
        exact sum_mem fun p _ => ⟨_, rfl⟩

theorem hom_jonesProj (i n : ℕ) :
    hom d i (n + 2) ((multiEdgeStrings d).jonesProj n) = jones d (i + (n + 1)) := by
  have h (p : Σ v, (multiEdgeStrings d).Path n v) :
      ∑ e : EdgeTo (multiEdgeStrings d).graph p.1, ∑ f : EdgeTo (multiEdgeStrings d).graph p.1,
        (d : ℂ)⁻¹ • pathUnit i (p.2.detour e) (p.2.detour f) =
          pathUnit i p.2 p.2 * jones d (i + (n + 1)) := by
    rw [jones_of_pos (by omega), jonesAt, pairSum, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (labelEquiv p.1) _ _ fun e => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (labelEquiv p.1) _ _ fun f => ?_
    exact congrArg _ (mul_assoc (pathUnit i p.2 p.2) _ _)
  have hc (v : Bool) (e f : EdgeTo (multiEdgeStrings d).graph v) :
      ((√((multiEdgeStrings d).weight e.source * (multiEdgeStrings d).weight f.source) /
        ((multiEdgeStrings d).eigenvalue * (multiEdgeStrings d).weight v) : ℝ) : ℂ) =
          (d : ℂ)⁻¹ := by
    simp [multiEdgeStrings, StringGraph.ofPerronFrobenius]
  rw [StringGraph.jonesProj_eq_sum_string]
  simp only [map_sum, map_smul, hom_string, hc, h]
  rw [← Finset.sum_mul, (isUnits_pathUnit i n).sum_eq, one_mul]

theorem tr_hom (i n : ℕ) (x : (multiEdgeStrings d).Level n) :
    TensorTower.tr (hom d i n x) = (multiEdgeStrings d).levelTrace n x := by
  refine StringGraph.tr_eq_levelTrace (L := LambdaLattice.tensorLattice d) (hom d i) ?_
    (fun n => (range_hom i n).le) (hom_incl i) (hom_jonesProj i) n x
  refine StringGraph.injective_of_string_ne_zero _ fun v p h => ?_
  cases p
  rw [hom_string] at h
  exact one_ne_zero ((tr_one (n := d)).symm.trans ((congrArg tr h).trans (map_zero _)))

theorem injective_hom (i n : ℕ) : Function.Injective (hom d i n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, h1, -, h2⟩ := (multiEdgeStrings d).levelTrace_star_mul_self x
  refine h2 (Complex.ofReal_eq_zero.1 (h1.symm.trans ?_))
  rw [← tr_hom i, map_mul, hx, mul_zero, map_zero]

end MultiEdge

end Published2.Paragroup
