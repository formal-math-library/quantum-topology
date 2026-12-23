/-
The frontier of a glued region.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.AloneInFibre
import Canon.Lemmas.FurtherTheorems.WalkerWang.GluedRegion

/-!
# The frontier of a glued region

Let the cells round some of the last vertices be left out of a space glued from tetrahedra, and let
the rest be a compact domain in three-space. The triangles round such a vertex then lie in the
frontier of the domain, and different points of them stay different. So if the frontier is a
connected surface, it is the surface of the triangles round one vertex, and no other cell is left
out.

## Main results

* `FurtherTheorems.WalkerWang.injective_domainBase`: different points stay different.
-/

open Function LatticeConjectures LatticeConjectures.SimplexGluing Set Topology

namespace FurtherTheorems.WalkerWang

variable {Φ : Type*} {c : Fin 4 → Φ → Φ} {O : Set Φ}

/-- Points of triangles with equal images have equal coordinates. -/
theorem eq_of_coneSimplex_eq {u v : stdSimplex ℝ (Fin 3)}
    (h : coneSimplex v 0 (left_mem_Icc.2 zero_le_one) =
      coneSimplex u 0 (left_mem_Icc.2 zero_le_one)) : v = u := by
  refine Subtype.ext (funext fun i => ?_)
  have := congrArg (fun t => t.1 i.castSucc) h
  simpa only [coneSimplex_castSucc, sub_zero, one_mul] using this

/-- A point inside a triangle, with a flag that is left out on one side only, is on no other
triangle of such flags. -/
theorem eq_of_mk_coneSimplex_eq (h3 : Involutive (c 3)) (hO : ∀ f ∈ O, c 3 f ∉ O) {f g : Φ}
    (hf : f ∈ O) (hg : g ∈ O) {u v : stdSimplex ℝ (Fin 3)} (hu : ∀ i, 0 < u.1 i)
    (h : mk c g (coneSimplex v 0 (left_mem_Icc.2 zero_le_one)) =
      mk c f (coneSimplex u 0 (left_mem_Icc.2 zero_le_one))) : g = f ∧ v = u := by
  obtain ⟨hvu, hgf⟩ := (mk_eq_iff c _ _ _ _).1 h
  obtain rfl := eq_of_coneSimplex_eq hvu
  have hS : ∀ i, (coneSimplex v 0 (left_mem_Icc.2 zero_le_one)).1 i = 0 → i = 3 := fun i =>
    Fin.lastCases (motive := fun i => (coneSimplex v 0 _).1 i = 0 → i = 3) (fun _ => rfl)
      (fun j hj => by
        rw [coneSimplex_castSucc, sub_zero, one_mul] at hj
        exact absurd hj (hu j).ne') i
  refine ⟨?_, rfl⟩
  rcases eq_or_eq_of_changeSetoid h3 hS hgf with rfl | rfl
  · rfl
  · exact absurd hf (hO g hg)

variable {K : Quotient (changeSetoid c {i | i ≠ 3})}

/-- Near a point that is on no corner of a triangle different points stay different. -/
theorem exists_injOn_linkBase (hinv : ∀ i, Involutive (c i)) (hO : ∀ f ∈ O, c 3 f ∉ O)
    (hK : ∀ f, Quotient.mk _ f = K → f ∈ O) {x : Link c K} {k : Fin 3}
    (hx : ∀ i ≠ k, 0 < coordinate i x) : ∃ N ∈ 𝓝 x, InjOn (linkBase K) N := by
  classical
  let d := classChange c {i | i ≠ 3} K Fin.castSucc castSucc_ne_three
  obtain ⟨f, u, rfl⟩ := exists_mk_eq d x
  have hd : Involutive (d k) := fun g => Subtype.ext (hinv _ g.1)
  let M : Finset (Fin 3) := Finset.univ.erase k
  have hM : ∀ i, i ∉ M ↔ i = k := fun i => by simp [M]
  refine ⟨{z | 0 < cellCoordinate d M (Quotient.mk _ f) z},
    (isOpen_lt continuous_const (continuous_cellCoordinate d _ _)).mem_nhds ?_, ?_⟩
  · change 0 < cellCoordinate d M _ (mk d f u)
    rw [cellCoordinate_mk, if_pos rfl]
    exact Finset.prod_pos fun i hi => hx i (fun e => (hM i).2 e hi)
  · have key : ∀ g (v : stdSimplex ℝ (Fin 3)), 0 < cellCoordinate d M (Quotient.mk _ f) (mk d g v) →
        (g = f ∨ g = d k f) ∧ ∀ i ≠ k, 0 < v.1 i := fun g v hv => by
      rw [cellCoordinate_mk] at hv
      split_ifs at hv with hg
      · refine ⟨eq_or_eq_of_changeSetoid hd (fun i hi => (hM i).1 hi) (Quotient.exact hg.symm),
          fun i hi => (v.2.1 i).lt_of_ne' ?_⟩
        exact Finset.prod_ne_zero_iff.1 hv.ne' i (by_contra fun h => hi ((hM i).1 h))
      · exact absurd hv (lt_irrefl 0)
    intro z hz z' hz' h
    obtain ⟨g, v, rfl⟩ := exists_mk_eq d z
    obtain ⟨g', v', rfl⟩ := exists_mk_eq d z'
    obtain ⟨hg, hv⟩ := key g v hz
    obtain ⟨hg', -⟩ := key g' v' hz'
    rw [linkBase_mk, linkBase_mk] at h
    by_cases hk : 0 < v.1 k
    · obtain ⟨hgg, rfl⟩ := eq_of_mk_coneSimplex_eq (hinv 3) hO (hK _ g.2) (hK _ g'.2)
        (u := v) (fun i => if hi : i = k then hi ▸ hk else hv i hi) h.symm
      rw [Subtype.ext hgg]
    · have hk0 : v.1 k = 0 := le_antisymm (not_lt.1 hk) (v.2.1 k)
      obtain rfl := eq_of_coneSimplex_eq ((mk_eq_iff c _ _ _ _).1 h).1
      have hmk : ∀ g, g = f ∨ g = d k f → mk d g v = mk d f v := by
        rintro g (rfl | rfl)
        · rfl
        · exact ((mk_eq_iff d _ _ _ _).2 ⟨rfl, changeSetoid_change d hk0 f⟩).symm
      rw [hmk g hg, hmk g' hg']

section Frontier

variable (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) (hinv : ∀ i, Involutive (c i))
  (hK : ∀ f, Quotient.mk _ f = K → f ∈ O)

section Space

variable {E : Type*} [TopologicalSpace E] {A : Set E} (e : keptPart c O ≃ₜ A)

/-- The triangles round a last vertex, in the domain. -/
def domainBase (K : Quotient (changeSetoid c {i | i ≠ 3})) (z : Link c K) : A :=
  e ⟨linkBase K z, linkBase_mem_keptPart K z⟩

/-- They lie there continuously. -/
theorem continuous_domainBase : Continuous (domainBase e K) :=
  e.continuous.comp ((continuous_linkBase K).subtype_mk _)

/-- Points have one image in the domain exactly if they have one image in the glued space. -/
theorem domainBase_eq_iff {K' : Quotient (changeSetoid c {i | i ≠ 3})} {z : Link c K}
    {z' : Link c K'} : domainBase e K z = domainBase e K' z' ↔ linkBase K z = linkBase K' z' :=
  e.injective.eq_iff.trans Subtype.mk_eq_mk

end Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 3) {A : Set E} (hA : IsClosed A) (hcl : A ⊆ closure (interior A))
  (e : keptPart c O ≃ₜ A)

include hO hinv hE hA hK in
/-- If the cell round the vertex is left out, they lie in the frontier. -/
theorem domainBase_mem_frontier (z : Link c K) : (domainBase e K z : E) ∈ frontier A := by
  have hclosed : IsClosed {z | (domainBase e K z : E) ∈ frontier A} :=
    isClosed_frontier.preimage (continuous_subtype_val.comp (continuous_domainBase e))
  refine hclosed.closure_subset_iff.2 (fun z hz => ?_) (dense_coordinate_pos _ z)
  obtain ⟨f, u, rfl⟩ := exists_mk_eq _ z
  have hu : ∀ i : Fin 3, 0 < (coneSimplex u 0 (left_mem_Icc.2 zero_le_one)).1 i.castSucc :=
    fun i => by
      rw [coneSimplex_castSucc, sub_zero, one_mul]
      exact hz i
  exact apply_mem_frontier hO (hinv 3) hE hA e (hK _ f.2) (coneSimplex_last _ _ _) (hu 0) (hu 1)
    (hu 2) _

include hO hinv hE hA hcl hK in
/-- **Different points of the triangles round a vertex stay different**, if the cell round the
vertex is left out and the frontier of the domain is a surface. -/
theorem injective_domainBase (hS : ∀ z : Link c K, Surface.IsPlanarAt z)
    (hT : ∀ y : frontier A, Surface.IsPlanarAt y) : Injective (domainBase e K) := by
  have hside : ∀ f ∈ O, c 3 f ∉ O := fun f hf =>
    change_three_notMem hO (hinv 3) hE hA e hcl hf
  let ψ : Link c K → frontier A := fun z =>
    ⟨domainBase e K z, domainBase_mem_frontier hO hinv hK hE hA e z⟩
  have hψ : Continuous ψ := (continuous_subtype_val.comp (continuous_domainBase e)).subtype_mk _
  have hψb : ∀ z z', ψ z = ψ z' ↔ linkBase K z = linkBase K z' := fun z z' =>
    Subtype.mk_eq_mk.trans (Subtype.val_inj.trans (domainBase_eq_iff e))
  have halone : ∀ a ∈ {z : Link c K | ∀ i, 0 < coordinate i z}, ∀ x, ψ x = ψ a → x = a := by
    intro a ha x h
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ a
    obtain ⟨g, v, rfl⟩ := exists_mk_eq _ x
    obtain ⟨hgf, rfl⟩ := eq_of_mk_coneSimplex_eq (hinv 3) hside (hK _ f.2) (hK _ g.2) ha
      ((hψb _ _).1 h)
    rw [Subtype.ext hgf]
  have hloc : ∀ {x x' : Link c K}, (∃ N ∈ 𝓝 x, InjOn (linkBase K) N) → ψ x' = ψ x → x' = x :=
    fun {x x'} ⟨N, hN, hinj⟩ h => eq_of_apply_eq hS hT hψ (dense_coordinate_pos _) halone
      ⟨N, hN, fun a ha b hb hab => hinj ha hb ((hψb _ _).1 hab)⟩ h
  have hedge : ∀ {x x' : Link c K}, (∃ k, ∀ i ≠ k, 0 < coordinate i x) → ψ x' = ψ x → x' = x :=
    fun ⟨k, hk⟩ => hloc (exists_injOn_linkBase hinv hside hK hk)
  have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l ≠ k, l = i ∨ l = j := by decide
  let d := classChange c {i | i ≠ 3} K Fin.castSucc castSucc_ne_three
  intro z' z h
  have h' : ψ z' = ψ z := (hψb _ _).2 ((domainBase_eq_iff e).1 h)
  obtain ⟨f, u, rfl⟩ := exists_mk_eq d z
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := u.1) (by rw [u.2.2]; simp)
  refine hloc ⟨{w | 0 < cellCoordinate d {i} (Quotient.mk _ f) w},
    (isOpen_lt continuous_const (continuous_cellCoordinate d _ _)).mem_nhds ?_, ?_⟩ h'
  · change 0 < cellCoordinate d {i} _ (mk d f u)
    rw [cellCoordinate_mk, if_pos rfl, Finset.prod_singleton]
    exact hi
  · intro w hw w' hw' hww
    obtain ⟨g, v, rfl⟩ := exists_mk_eq d w
    obtain ⟨g', v', rfl⟩ := exists_mk_eq d w'
    obtain rfl := eq_of_coneSimplex_eq ((mk_eq_iff c _ _ _ _).1 hww).1
    simp only [mem_ofPred_eq, cellCoordinate_mk, Finset.prod_singleton] at hw hw'
    split_ifs at hw hw' with hg hg'
    · by_cases hj : ∃ j, i ≠ j ∧ 0 < v.1 j
      · obtain ⟨j, hij, hj⟩ := hj
        obtain ⟨k, hk⟩ := hthird i j hij
        refine (hedge ⟨k, fun l hl => ?_⟩ ((hψb _ _).2 hww.symm)).symm
        obtain rfl | rfl := hk l hl
        · exact hw
        · exact hj
      · refine (mk_eq_iff d _ _ _ _).2 ⟨rfl, changeSetoid_mono d (fun l hl => ?_)
          (Quotient.exact (hg.trans hg'.symm))⟩
        by_contra h0
        exact hj ⟨l, fun e => hl (Finset.mem_singleton.2 e.symm), (v.2.1 l).lt_of_ne' h0⟩
    all_goals exact absurd ‹(0 : ℝ) < 0› (lt_irrefl 0)

end Frontier

end FurtherTheorems.WalkerWang
