/-
The homology of a tensor product of factors as the homology of a complex of states.
-/
import Canon.Lemmas.FoamCategories.Comparison.TotalTransport
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The complex of the states of a tensor product

The homology of the factorizations of a tensor product of factors splits by the tuples of states
of the factors, a state being a property of the basis that `d` keeps.  A cochain complex whose
terms are these pieces and whose differential is induced by `δ` has the homology of the tensor
product.

* `FoamCat.ColouredKR.homologyPart`: the homology of `d` in a parity and degrees.
* `FoamCat.ColouredKR.nonempty_homology_equiv_totalHomology`: a complex with these terms.
* `FoamCat.ColouredKR.homologyPartEquiv`: the splitting by states.
* `FoamCat.ColouredKR.nonempty_stateHomology_equiv_totalHomology`: a complex with terms by states.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial CategoryTheory

variable {k σ : Type} [CommRing k] {m : ℕ} (F : Fin m → Factor k σ) (wt : σ → ℤ)

/-- The cycles of the factorizations in a parity and degrees. -/
abbrev cyclePart (ε : ZMod 2) (i j : ℤ) : Submodule k (Total F) :=
  totalPiece F wt ε i j ⊓ LinearMap.ker ((totalD F).restrictScalars k)

/-- The boundaries of the factorizations. -/
abbrev boundaryPart : Submodule k (Total F) :=
  LinearMap.range ((totalD F).restrictScalars k)

/-- The homology of the factorizations of a tensor product in a parity and degrees. -/
abbrev homologyPart (ε : ZMod 2) (i j : ℤ) : Submodule k (Total F ⧸ boundaryPart F) :=
  (cyclePart F wt ε i j).map (boundaryPart F).mkQ

/-- **A complex whose terms are the homology of the factorizations, with the differential induced
by `δ`, has the homology of the tensor product.** -/
theorem nonempty_homology_equiv_totalHomology (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (ε : ZMod 2) (j : ℤ) (e : ∀ i, K.X i ≃ₗ[k] homologyPart F wt ε i j)
    (he : ∀ i i', i + 1 = i' → ∀ (y : K.X i), ∀ x ∈ cyclePart F wt ε i j,
      (e i y : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk x →
        (e i' (K.d i i' y) : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk (totalDelta F x))
    (i : ℤ) : Nonempty (K.homology i ≃ₗ[k] totalHomology F wt ε i j) := by
  let B := coboundaries F wt ε i j
  let Φ : K.X i →ₗ[k] Total F ⧸ B :=
    Submodule.factor (le_sup_left : boundaryPart F ≤ B) ∘ₗ (Submodule.subtype _) ∘ₗ
      (e i).toLinearMap
  have hΦ : ∀ y x, (e i y : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk x →
      Φ y = Submodule.Quotient.mk x := fun y x h => by
    show Submodule.factor (le_sup_left : boundaryPart F ≤ B)
      (e i y : Total F ⧸ boundaryPart F) = _
    rw [h]
    rfl
  let S := K.sc' (i - 1) i (i + 1)
  let f : S.X₁ →ₗ[k] S.X₂ := S.f.hom
  let g : S.X₂ →ₗ[k] S.X₃ := S.g.hom
  have hg : ∀ y ∈ LinearMap.ker g, Φ y ∈ (cocycles F wt ε i j).map B.mkQ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (e i y).2
    refine ⟨x, ⟨hx, ?_⟩, (hΦ y x hxy.symm).symm⟩
    have h := he i (i + 1) rfl y x hx hxy.symm
    rw [show K.d i (i + 1) y = 0 from hy, map_zero, Submodule.coe_zero] at h
    exact (Submodule.Quotient.mk_eq_zero (boundaryPart F)).1 h.symm
  let ψ : LinearMap.ker S.g.hom →ₗ[k] totalHomology F wt ε i j :=
    (Φ ∘ₗ (LinearMap.ker S.g.hom).subtype).codRestrict _ fun y => hg y y.2
  have hsurj : Function.Surjective ψ := by
    rintro ⟨_, x, ⟨hx, hxδ⟩, rfl⟩
    let y := (e i).symm ⟨_, x, hx, rfl⟩
    have hy : (e i y : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨⟨y, LinearMap.mem_ker.2 ((e (i + 1)).injective (Subtype.ext ?_))⟩,
      Subtype.ext (hΦ y x hy)⟩
    refine ((he i (i + 1) rfl y x hx hy).trans ((Submodule.Quotient.mk_eq_zero _).2 hxδ)).trans ?_
    exact (congrArg Subtype.val (map_zero (e (i + 1)))).symm
  have hker : LinearMap.ker ψ = (LinearMap.range f).comap (LinearMap.ker S.g.hom).subtype := by
    ext ⟨y, hy⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, hx, hxy⟩ := (e i y).2
      have h0 : Φ y = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 h)
      rw [hΦ y x hxy.symm, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨u, hu, _, ⟨z, hz, rfl⟩, huz⟩ := Submodule.mem_sup.1 h0
      refine ⟨(e (i - 1)).symm ⟨_, z, hz, rfl⟩, (e i).injective (Subtype.ext ?_)⟩
      refine (he (i - 1) i (sub_add_cancel i 1) _ z hz ?_).trans ?_
      · rw [LinearEquiv.apply_symm_apply]
        rfl
      · refine Eq.trans ?_ hxy
        refine ((Submodule.Quotient.eq (boundaryPart F)).2 ?_).symm
        rw [← huz]
        simpa using hu
    · rintro ⟨y', rfl⟩
      obtain ⟨z, hz, hzy⟩ := (e (i - 1) y').2
      refine LinearMap.mem_ker.2 (Subtype.ext ((hΦ _ _
        (he (i - 1) i (sub_add_cancel i 1) y' z hz hzy.symm)).trans ?_))
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ⟨z, hz, rfl⟩)
  have hrange : (LinearMap.range f).comap (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.moduleCatToCycles := by
    ext y
    exact ⟨fun ⟨y', h⟩ => ⟨y', Subtype.ext h⟩, fun ⟨y', h⟩ => ⟨y', congrArg Subtype.val h⟩⟩
  exact ⟨(((K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).trans
    S.moduleCatHomologyIso).toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ (hrange.symm.trans hker.symm))).trans
        (ψ.quotKerEquivOfSurjective hsurj)⟩

/-- The members of a factor with a property. -/
def Factor.restrict (G : Factor k σ) (p : G.Gen → Prop) : Factor k σ :=
  ⟨Subtype p, fun g => ((G.2 g).1, (G.d g).subtypeDomain p, 0)⟩

variable {S : Fin m → Type} (st : ∀ i, (F i).Gen → S i)

/-- The factors at a tuple of states. -/
abbrev stateFamily (s : ∀ i, S i) : Fin m → Factor k σ :=
  fun i => (F i).restrict fun g => st i g = s i

/-- A tuple of states among all tuples of the basis. -/
def stateGen (s : ∀ i, S i) (g : ∀ i, (stateFamily F st s i).Gen) : ∀ i, (F i).Gen :=
  fun i => (g i).1

/-- Different members of a tuple of states are different. -/
theorem stateGen_injective (s : ∀ i, S i) : Function.Injective (stateGen F st s) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

/-- A tuple of states included. -/
def stateIncl (s : ∀ i, S i) : Total (stateFamily F st s) →ₗ[MvPolynomial σ k] Total F :=
  Finsupp.lmapDomain _ _ (stateGen F st s)

/-- The part at a tuple of states. -/
def stateProj (s : ∀ i, S i) : Total F →ₗ[MvPolynomial σ k] Total (stateFamily F st s) :=
  Finsupp.lcomapDomain _ (stateGen_injective F st s)

variable {F wt st}

/-- The part at the states of an included element is the element. -/
theorem stateProj_stateIncl (s : ∀ i, S i) (x : Total (stateFamily F st s)) :
    stateProj F st s (stateIncl F st s x) = x :=
  Finsupp.comapDomain_mapDomain _ (stateGen_injective F st s) x

/-- Different states do not meet. -/
theorem stateProj_stateIncl_of_ne {s s' : ∀ i, S i} (h : s ≠ s')
    (x : Total (stateFamily F st s)) : stateProj F st s' (stateIncl F st s x) = 0 := by
  ext1 g
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨g', e⟩
  refine h (funext fun i => ?_)
  rw [← (g i).2, ← (g' i).2]
  exact congrArg (st i) (congrFun e i)

/-- An element is the sum of its parts. -/
theorem sum_stateIncl_stateProj [Fintype (∀ i, S i)] (x : Total F) :
    ∑ s, stateIncl F st s (stateProj F st s x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | single g c =>
    let g' : ∀ i, (stateFamily F st (fun l => st l (g l)) i).Gen := fun i => ⟨g i, rfl⟩
    have e : Finsupp.single g c =
        stateIncl F st (fun l => st l (g l)) (Finsupp.single g' c) := by
      rw [stateIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    rw [Finset.sum_eq_single fun l => st l (g l)]
    · rw [e, stateProj_stateIncl]
    · intro s _ hs
      rw [e, stateProj_stateIncl_of_ne hs.symm, map_zero]
    · simp

variable (hst : ∀ i g h, (F i).d g h ≠ 0 → st i h = st i g)
include hst

/-- Inclusion commutes with the differential of the factorizations. -/
theorem stateIncl_totalD (s : ∀ i, S i) (x : Total (stateFamily F st s)) :
    stateIncl F st s (totalD (stateFamily F st s) x) = totalD F (stateIncl F st s x) := by
  classical
  refine LinearMap.congr_fun (f := stateIncl F st s ∘ₗ totalD (stateFamily F st s))
    (g := totalD F ∘ₗ stateIncl F st s) (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_) x
  let v : ∀ l, {u : (F l).Gen // st l u = s l} → (F l).Gen := fun l => Subtype.val
  have e : ∀ l, Finsupp.mapDomain (v l)
      (((F l).d (g l).1).subtypeDomain fun u => st l u = s l) = (F l).d (g l).1 := fun l => by
    refine Finsupp.ext fun h => ?_
    by_cases hh : st l h = s l
    · exact Finsupp.mapDomain_apply Subtype.val_injective _
        (⟨h, hh⟩ : {u : (F l).Gen // st l u = s l})
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => hh (hu ▸ u.2)]
      exact (not_not.1 fun h0 => hh ((hst l _ h h0).trans (g l).2)).symm
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, totalD, stateIncl,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single, one_smul,
    Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finsupp.mapDomain_smul]
  refine congrArg _ (Eq.trans ?_ (congrArg (Finsupp.mapDomain _) (e l)))
  refine Finsupp.mapDomain_comp.symm.trans (Eq.trans ?_ Finsupp.mapDomain_comp)
  congr 1
  funext u l'
  by_cases h : l' = l
  · subst h
    show (Function.update g l' u l').1 = Function.update (stateGen F st s g) l' u.1 l'
    rw [Function.update_self, Function.update_self]
  · show (Function.update g l u l').1 = Function.update (stateGen F st s g) l u.1 l'
    rw [Function.update_of_ne h, Function.update_of_ne h]
    rfl

variable [Fintype (∀ i, S i)]

/-- The parts commute with the differential of the factorizations. -/
theorem stateProj_totalD (s : ∀ i, S i) (x : Total F) :
    stateProj F st s (totalD F x) = totalD (stateFamily F st s) (stateProj F st s x) := by
  classical
  conv_lhs => rw [← sum_stateIncl_stateProj (st := st) x]
  simp only [map_sum, ← stateIncl_totalD hst]
  rw [Finset.sum_eq_single s]
  · exact stateProj_stateIncl s _
  · exact fun s' _ h => stateProj_stateIncl_of_ne h _
  · simp

omit hst [Fintype (∀ i, S i)] in
/-- The parts of a homogeneous element are homogeneous. -/
theorem stateProj_mem_totalPiece (s : ∀ i, S i) {ε : ZMod 2} {i j : ℤ} {x : Total F}
    (hx : x ∈ totalPiece F wt ε i j) :
    stateProj F st s x ∈ totalPiece (stateFamily F st s) wt ε i j :=
  fun g => hx (stateGen F st s g)

omit hst [Fintype (∀ i, S i)] in
/-- An included homogeneous element is homogeneous. -/
theorem stateIncl_mem_totalPiece (s : ∀ i, S i) {ε : ZMod 2} {i j : ℤ}
    {x : Total (stateFamily F st s)} (hx : x ∈ totalPiece (stateFamily F st s) wt ε i j) :
    stateIncl F st s x ∈ totalPiece F wt ε i j := by
  intro g
  by_cases hg : g ∈ Set.range (stateGen F st s)
  · obtain ⟨g', rfl⟩ := hg
    rw [stateIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply (stateGen_injective F st s)]
    exact hx g'
  · rw [stateIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ hg]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k wt _⟩

omit [Fintype (∀ i, S i)] in
/-- An included cycle is a cycle. -/
theorem stateIncl_mem_cyclePart (s : ∀ i, S i) {ε : ZMod 2} {i j : ℤ}
    {x : Total (stateFamily F st s)} (hx : x ∈ cyclePart (stateFamily F st s) wt ε i j) :
    stateIncl F st s x ∈ cyclePart F wt ε i j :=
  ⟨stateIncl_mem_totalPiece s hx.1, LinearMap.mem_ker.2 <| by
    rw [LinearMap.restrictScalars_apply, ← stateIncl_totalD hst,
      show totalD (stateFamily F st s) x = 0 from hx.2, map_zero]⟩

/-- The parts of a cycle are cycles. -/
theorem stateProj_mem_cyclePart (s : ∀ i, S i) {ε : ZMod 2} {i j : ℤ} {x : Total F}
    (hx : x ∈ cyclePart F wt ε i j) :
    stateProj F st s x ∈ cyclePart (stateFamily F st s) wt ε i j :=
  ⟨stateProj_mem_totalPiece s hx.1, LinearMap.mem_ker.2 <| by
    rw [LinearMap.restrictScalars_apply, ← stateProj_totalD hst,
      show totalD F x = 0 from hx.2, map_zero]⟩

/-- **The homology of the factorizations splits by the states.** -/
def homologyPartEquiv (ε : ZMod 2) (i j : ℤ) :
    homologyPart F wt ε i j ≃ₗ[k] ∀ s, homologyPart (stateFamily F st s) wt ε i j :=
  let P : ∀ s, Total F ⧸ boundaryPart F →ₗ[k]
      Total (stateFamily F st s) ⧸ boundaryPart (stateFamily F st s) := fun s =>
    (boundaryPart F).mapQ _ ((stateProj F st s).restrictScalars k) <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨stateProj F st s u, (stateProj_totalD hst s u).symm⟩
  let I : ∀ s, Total (stateFamily F st s) ⧸ boundaryPart (stateFamily F st s) →ₗ[k]
      Total F ⧸ boundaryPart F := fun s =>
    (boundaryPart (stateFamily F st s)).mapQ _ ((stateIncl F st s).restrictScalars k) <| by
      rintro _ ⟨u, rfl⟩
      exact ⟨stateIncl F st s u, (stateIncl_totalD hst s u).symm⟩
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun s => ((P s).comp (Submodule.subtype _)).codRestrict _ fun q => by
      obtain ⟨x, hx, e⟩ := q.2
      exact ⟨_, stateProj_mem_cyclePart hst s hx, by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, ← e]
        rfl⟩)
    ((∑ s, (I s).comp ((Submodule.subtype _).comp (LinearMap.proj s))).codRestrict _ fun q => by
      simp only [LinearMap.sum_apply]
      refine sum_mem fun s _ => ?_
      obtain ⟨x, hx, e⟩ := (q s).2
      exact ⟨_, stateIncl_mem_cyclePart hst s hx, by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          Submodule.subtype_apply, ← e]
        rfl⟩)
    (LinearMap.ext fun q => funext fun s => Subtype.ext <| by
      classical
      choose x hx e using fun s' => (q s').2
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.codRestrict_apply,
        Submodule.subtype_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum,
        LinearMap.proj_apply, ← e]
      rw [Finset.sum_eq_single s]
      · exact congrArg Submodule.Quotient.mk (stateProj_stateIncl s (x s))
      · intro s' _ h
        exact (congrArg Submodule.Quotient.mk (stateProj_stateIncl_of_ne h (x s'))).trans
          (map_zero (boundaryPart (stateFamily F st s)).mkQ)
      · simp)
    (LinearMap.ext fun q => Subtype.ext <| by
      obtain ⟨x, hx, e⟩ := q.2
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.codRestrict_apply,
        Submodule.subtype_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        ← e]
      exact (map_sum (boundaryPart F).mkQ _ _).symm.trans
        (congrArg _ (sum_stateIncl_stateProj x)))

/-- The part at a tuple of states of the class of a cycle is the class of its part. -/
theorem homologyPartEquiv_apply {ε : ZMod 2} {i j : ℤ} (q : homologyPart F wt ε i j)
    {x : Total F} (hq : (q : Total F ⧸ boundaryPart F) = Submodule.Quotient.mk x) (s : ∀ i, S i) :
    (homologyPartEquiv hst ε i j q s :
        Total (stateFamily F st s) ⧸ boundaryPart (stateFamily F st s)) =
      Submodule.Quotient.mk (stateProj F st s x) := by
  have hle : boundaryPart F ≤ (boundaryPart (stateFamily F st s)).comap
      ((stateProj F st s).restrictScalars k) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨stateProj F st s u, (stateProj_totalD hst s u).symm⟩
  exact (congrArg ((boundaryPart F).mapQ _ ((stateProj F st s).restrictScalars k) hle) hq).trans
    rfl

/-- **A complex with terms by states, with the differential induced by `δ`, has the homology of
the tensor product.** -/
theorem nonempty_stateHomology_equiv_totalHomology (K : CochainComplex (ModuleCat.{0} k) ℤ)
    (ε : ZMod 2) (j : ℤ) (e : ∀ i, K.X i ≃ₗ[k] ∀ s, homologyPart (stateFamily F st s) wt ε i j)
    (he : ∀ i i', i + 1 = i' → ∀ (y : K.X i) (x : ∀ s, Total (stateFamily F st s)),
      (∀ s, x s ∈ cyclePart (stateFamily F st s) wt ε i j) →
      (∀ s, (e i y s : Total (stateFamily F st s) ⧸ boundaryPart (stateFamily F st s)) =
        Submodule.Quotient.mk (x s)) →
      ∀ s', (e i' (K.d i i' y) s' :
          Total (stateFamily F st s') ⧸ boundaryPart (stateFamily F st s')) = Submodule.Quotient.mk
        (∑ s, stateProj F st s' (totalDelta F (stateIncl F st s (x s)))))
    (hδ : ∀ i, ∀ x ∈ cyclePart F wt ε i j, totalDelta F x ∈ cyclePart F wt ε (i + 1) j)
    (i : ℤ) : Nonempty (K.homology i ≃ₗ[k] totalHomology F wt ε i j) := by
  refine nonempty_homology_equiv_totalHomology F wt K ε j
    (fun i => (e i).trans (homologyPartEquiv hst ε i j).symm) ?_ i
  intro i i' hii' y x hx hy
  subst hii'
  have h := he i (i + 1) rfl y (fun s => stateProj F st s x)
    (fun s => stateProj_mem_cyclePart hst s hx) fun s => by
      have := homologyPartEquiv_apply hst ((homologyPartEquiv hst ε i j).symm (e i y)) hy s
      rwa [LinearEquiv.apply_symm_apply] at this
  let q : homologyPart F wt ε (i + 1) j :=
    ⟨Submodule.Quotient.mk (totalDelta F x), _, hδ i x hx, rfl⟩
  refine congrArg Subtype.val (a₂ := q) ((homologyPartEquiv hst ε (i + 1) j).symm_apply_eq.2
    (funext fun s' => Subtype.ext ?_))
  refine (h s').trans
    (Eq.trans ?_ (homologyPartEquiv_apply hst q (x := totalDelta F x) rfl s').symm)
  congr 1
  rw [← map_sum (stateProj F st s'), ← map_sum (totalDelta F), sum_stateIncl_stateProj]

end FoamCat.ColouredKR

end
