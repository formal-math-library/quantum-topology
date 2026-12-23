/-
The differential and the hat Floer group at the vertex on the diagram of the two waves.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Counts
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# The Floer complex at the vertex on the two waves

With `a`, `b`, `c` the three crossings and the basepoint in the lens from `b` to `a`, the
differential sends `[b, i]` to `[c, i]` plus the count of that lens times `[a, i - 1]` and
vanishes on `a` and `c`.  So for the hat flavour it is `b ↦ c`, and the group is `F₂`, spanned
by `a`.

## Main results

* `FloerTheory.GenusOneExample.levelCount_vertex`: the counts.
* `FloerTheory.GenusOneExample.chainDifferential_middle_apply`: the arrow from `b` to `c`.
* `FloerTheory.GenusOneExample.chainDifferential_outer`: `a` and `c` are cycles.
* `FloerTheory.GenusOneExample.chainDifferential_hat`: the differential of the hat flavour.
* `FloerTheory.GenusOneExample.nonempty_addEquiv_floerGroup_hat`: the hat group is `F₂`.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer
open FurtherTheory

noncomputable section

namespace FloerTheory.GenusOneExample

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

variable (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier)

/-- The three generators of the vertex. -/
def spinGenerator (i : Fin 3) : (vertex f s).diagram.spinGenerators s :=
  ⟨generator i, (Set.ext_iff.1 (spinGenerators_eq_univ s) (generator i)).2 trivial⟩

/-- They are all of them. -/
theorem spinGenerator_bijective : Function.Bijective (spinGenerator f s) :=
  ⟨fun _ _ h => generator_bijective.1 (congrArg Subtype.val h), fun x =>
    (generator_bijective.2 x.1).imp fun _ hi => Subtype.ext hi⟩

/-- The vertex has finitely many generators. -/
theorem finite_spinGenerators : Finite ((vertex f s).diagram.spinGenerators s) :=
  Finite.of_surjective _ (spinGenerator_bijective f s).2

/-- The count between two crossings at a multiplicity of the basepoint. -/
def count (i j : Fin 3) (n : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ (vertex f s).diagram.lower)
    (range ∘ (vertex f s).diagram.upper) (vertex f s).diagram.basepoint (vertex f s).path
    (spinGenerator f s i).1.1 (spinGenerator f s j).1.1 n

/-- All the counts: one for the free lens and the unknown count of the lens of the basepoint. -/
theorem levelCount_vertex (i j : Fin 3) (n : ℤ) : count f s i j n =
    if i = 1 ∧ j = 2 ∧ n = 0 then 1
    else if i = 1 ∧ j = 0 ∧ n = 1 then count f s 1 0 1 else 0 := by
  split_ifs with h h'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact levelCount_free (path_odd f s)
  · obtain ⟨rfl, rfl, rfl⟩ := h'
    rfl
  · refine levelCount_eq_zero _ ?_
    by_contra hne
    push Not at hne
    revert h h' hne
    fin_cases i <;> fin_cases j <;> simp [TrefoilDiagram.height] <;> omega

/-- A basis element of the chains. -/
def chain (i : Fin 3) (k : f.levels) : (vertex f s).Chains :=
  (Finsupp.single (spinGenerator f s i, k) (1 : ZMod 2) :
    (vertex f s).diagram.spinGenerators s × f.levels →₀ ZMod 2)

/-- A coordinate of the chains. -/
def coord (j : Fin 3) (l : f.levels) : (vertex f s).Chains →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lapply (spinGenerator f s j, l)

/-- The coordinates determine a chain. -/
theorem chain_ext {v w : (vertex f s).Chains} (h : ∀ j l, coord f s j l v = coord f s j l w) :
    v = w := by
  refine Finsupp.ext fun ⟨y, l⟩ => ?_
  obtain ⟨j, rfl⟩ := (spinGenerator_bijective f s).2 y
  exact h j l

/-- The coordinates of a basis element. -/
theorem coord_chain (i j : Fin 3) (k l : f.levels) :
    coord f s j l (chain f s i k) = if i = j ∧ k = l then 1 else 0 := by
  classical
  show (Finsupp.single (spinGenerator f s i, k) (1 : ZMod 2)) (spinGenerator f s j, l) = _
  rw [Finsupp.single_apply]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff]
  exact and_congr_left' (spinGenerator_bijective f s).1.eq_iff

/-- A coefficient of the differential. -/
theorem chainDifferential_chain_apply (i j : Fin 3) (k l : f.levels) :
    coord f s j l ((vertex f s).chainDifferential (chain f s i k)) =
      count f s i j ((k : ℤ) - l) := by
  have := finite_spinGenerators f s
  let c : (vertex f s).diagram.spinGenerators s → (vertex f s).diagram.spinGenerators s →
      ℤ → ZMod 2 := fun x y =>
    levelCount SymmetricProductSpace.mk (range ∘ (vertex f s).diagram.lower)
      (range ∘ (vertex f s).diagram.upper) (vertex f s).diagram.basepoint (vertex f s).path
      x.1.1 y.1.1
  have key := levelDifferential_single_apply (c := c) (L := f.levels)
    (fun x y i' _ =>
      finite_of_finite (c := c) (fun x y => ?_) f.levels x y i')
    (spinGenerator f s i) k 1 (spinGenerator f s j) l
  · exact key.trans (one_mul _)
  obtain ⟨p, rfl⟩ := (spinGenerator_bijective f s).2 x
  obtain ⟨q, rfl⟩ := (spinGenerator_bijective f s).2 y
  refine (finite_Icc (0 : ℤ) 1).subset fun n (hn : count f s p q n ≠ 0) => ?_
  rw [levelCount_vertex] at hn
  split_ifs at hn with h h'
  · exact mem_Icc.2 ⟨h.2.2 ▸ le_rfl, h.2.2 ▸ zero_le_one⟩
  · exact mem_Icc.2 ⟨h'.2.2 ▸ zero_le_one, h'.2.2 ▸ le_rfl⟩
  · exact absurd rfl hn

/-- For every flavour `c` occurs in the differential of `b` at the same level. -/
theorem chainDifferential_middle_apply (k : f.levels) :
    coord f s 2 k ((vertex f s).chainDifferential (chain f s 1 k)) = 1 := by
  rw [chainDifferential_chain_apply, sub_self]
  exact levelCount_free (path_odd f s)

/-- For every flavour the differential is not zero. -/
theorem chainDifferential_ne_zero (k : f.levels) : (vertex f s).chainDifferential ≠ 0 := by
  intro h
  have := chainDifferential_middle_apply f s k
  rw [h, LinearMap.zero_apply, map_zero] at this
  exact zero_ne_one this

/-- For every flavour `a` and `c` are cycles. -/
theorem chainDifferential_outer {i : Fin 3} (hi : i ≠ 1) (k : f.levels) :
    (vertex f s).chainDifferential (chain f s i k) = 0 := by
  refine chain_ext f s fun j l => ?_
  rw [chainDifferential_chain_apply, levelCount_vertex, if_neg (fun h => hi h.1),
    if_neg (fun h => hi h.1), map_zero]

/-- For every flavour `U` carries the arrow from `b` to `c` a level down. -/
theorem chainDifferential_lower {k : f.levels} (hk : (k : ℤ) - 1 ∈ f.levels) :
    coord f s 2 ⟨(k : ℤ) - 1, hk⟩
      ((vertex f s).chainDifferential ((vertex f s).chainU (chain f s 1 k))) = 1 := by
  have h : (vertex f s).chainU (chain f s 1 k) = chain f s 1 ⟨(k : ℤ) - 1, hk⟩ := by
    show lowerLevel (ZMod 2) _ f.levels (Finsupp.single (spinGenerator f s 1, k) 1) = _
    rw [lowerLevel, Finsupp.linearCombination_single, dif_pos hk, one_smul]
    rfl
  rw [h, chainDifferential_middle_apply]

section Hat

/-- The level of the hat flavour. -/
def hatLevel : Flavour.hat.levels := ⟨0, rfl⟩

/-- The hat flavour has one level. -/
theorem eq_hatLevel (l : Flavour.hat.levels) : l = hatLevel := Subtype.ext l.2

/-- **For the hat flavour the differential sends `b` to `c` and kills `a` and `c`.** -/
theorem chainDifferential_hat (i : Fin 3) :
    (vertex Flavour.hat s).chainDifferential (chain Flavour.hat s i hatLevel) =
      if i = 1 then chain Flavour.hat s 2 hatLevel else 0 := by
  split_ifs with h
  · subst h
    refine chain_ext _ _ fun j l => ?_
    obtain rfl := eq_hatLevel l
    rw [chainDifferential_chain_apply, levelCount_vertex, coord_chain]
    simp [hatLevel, eq_comm]
  · exact chainDifferential_outer Flavour.hat s h hatLevel

/-- The three coordinates of the differential of a hat chain. -/
theorem chainDifferential_hat_apply (v : (vertex Flavour.hat s).Chains) (j : Fin 3) :
    coord _ s j hatLevel ((vertex Flavour.hat s).chainDifferential v) =
      if j = 2 then coord Flavour.hat s 1 hatLevel v else 0 := by
  have hv : v = ∑ i, coord Flavour.hat s i hatLevel v • chain Flavour.hat s i hatLevel := by
    refine chain_ext _ _ fun j l => ?_
    obtain rfl := eq_hatLevel l
    simp [coord_chain]
  have h := fun i => congrArg (coord Flavour.hat s j hatLevel) (chainDifferential_hat s i)
  conv_lhs => rw [hv]
  simp only [Fin.sum_univ_three, map_add, map_smul] at h ⊢
  rw [h, h, h]
  fin_cases j <;> simp [coord_chain]

/-- For the hat flavour every power series in `U` acts by its constant term. -/
theorem aeval_hat (v : (vertex Flavour.hat s).Chains) (P : (ZMod 2)[X]) :
    (Module.AEval'.of (vertex Flavour.hat s).chainU).symm
      (P • Module.AEval'.of (vertex Flavour.hat s).chainU v) = P.coeff 0 • v := by
  have hU : (vertex Flavour.hat s).chainU = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    have hp : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := by
      have h0 : (p.2 : ℤ) = 0 := p.2.2
      show ¬ (p.2 : ℤ) - 1 = 0
      omega
    show lowerLevel (ZMod 2) _ Flavour.hat.levels (Finsupp.single p r) = 0
    rw [lowerLevel, Finsupp.linearCombination_single, dif_neg hp, smul_zero]
  rw [Module.AEval.of_symm_smul, LinearEquiv.symm_apply_apply, hU, Polynomial.aeval_def,
    Polynomial.eval₂_at_zero, Module.End.smul_def, Module.algebraMap_end_apply]

/-- The coefficient at `a` of a stable cycle of the hat flavour. -/
def coefficient : stableCycles (vertex Flavour.hat s).chainU
    (vertex Flavour.hat s).chainDifferential →+ ZMod 2 :=
  ((coord Flavour.hat s 0 hatLevel).toAddMonoidHom.comp
    (Module.AEval'.of (vertex Flavour.hat s).chainU).symm.toLinearMap.toAddMonoidHom).comp
    (stableCycles (vertex Flavour.hat s).chainU
      (vertex Flavour.hat s).chainDifferential).subtype.toAddMonoidHom

/-- A cycle with no `a` in it is a boundary. -/
theorem mem_range_of_cycle {v : (vertex Flavour.hat s).Chains}
    (hv : (vertex Flavour.hat s).chainDifferential v = 0)
    (ha : coord Flavour.hat s 0 hatLevel v = 0) :
    v ∈ LinearMap.range (vertex Flavour.hat s).chainDifferential := by
  have hb : coord Flavour.hat s 1 hatLevel v = 0 := by
    have := chainDifferential_hat_apply s v 2
    rw [hv, if_pos rfl, map_zero] at this
    exact this.symm
  refine ⟨coord Flavour.hat s 2 hatLevel v • chain Flavour.hat s 1 hatLevel, ?_⟩
  rw [map_smul, chainDifferential_hat, if_pos rfl]
  refine chain_ext _ _ fun j l => ?_
  obtain rfl := eq_hatLevel l
  fin_cases j <;> simp [coord_chain, ha, hb]

/-- **The hat group is `F₂`**, spanned by the class of `a`. -/
theorem nonempty_addEquiv_floerGroup_hat :
    Nonempty ((vertex Flavour.hat s).floerGroup ≃+ ZMod 2) := by
  classical
  let n := vertex Flavour.hat s
  let B := (Submodule.span (ZMod 2)[X] (Module.AEval'.of n.chainU ''
    (LinearMap.range n.chainDifferential : Set n.Chains))).submoduleOf
      (stableCycles n.chainU n.chainDifferential)
  have hbd : B.toAddSubgroup ≤ (coefficient s).ker := by
    rintro ⟨v, hv⟩ hvB
    suffices ∀ w ∈ Submodule.span (ZMod 2)[X] (Module.AEval'.of n.chainU ''
        (LinearMap.range n.chainDifferential : Set n.Chains)),
        coord Flavour.hat s 0 hatLevel ((Module.AEval'.of n.chainU).symm w) = 0 from this v hvB
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨-, ⟨u, rfl⟩, rfl⟩ := hx
      rw [LinearEquiv.symm_apply_apply]
      simpa using chainDifferential_hat_apply s u 0
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul P x _ hx =>
      obtain ⟨u, rfl⟩ := (Module.AEval'.of n.chainU).surjective x
      rw [LinearEquiv.symm_apply_apply] at hx
      rw [aeval_hat, map_smul, hx, smul_zero]
  have hker : (coefficient s).ker ≤ B.toAddSubgroup := by
    rintro ⟨v, hv⟩ hva
    obtain ⟨u, rfl⟩ := (Module.AEval'.of n.chainU).surjective v
    change Module.AEval'.of n.chainU u ∈ Submodule.span (ZMod 2)[X] _
    refine Submodule.subset_span ⟨u, mem_range_of_cycle s ?_ ?_, rfl⟩
    · have h1 := hv 1
      rw [one_smul] at h1
      exact (congrArg _ (LinearEquiv.symm_apply_apply _ u)).symm.trans h1
    · have h0 : coord Flavour.hat s 0 hatLevel ((Module.AEval'.of n.chainU).symm
          (Module.AEval'.of n.chainU u)) = 0 := hva
      rwa [LinearEquiv.symm_apply_apply] at h0
  have hsurj : Function.Surjective (coefficient s) := by
    intro r
    have hcyc : Module.AEval'.of n.chainU (r • chain Flavour.hat s 0 hatLevel) ∈
        stableCycles n.chainU n.chainDifferential := fun P => by
      rw [aeval_hat, map_smul, map_smul, chainDifferential_hat]
      simp
    refine ⟨⟨_, hcyc⟩, ?_⟩
    simp [coefficient, coord_chain, n]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (le_antisymm hbd hker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj)⟩

end Hat

end FloerTheory.GenusOneExample
