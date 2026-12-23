/-
Null homotopic loops in the symmetric product of a closed surface, and the existence of Whitney
disks with given boundary arcs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.HomologyByCircleMaps
import Canon.Lemmas.Surface.FirstHomology

/-!
# Whitney disks with given boundary arcs

A map of a surface to the circle gives a map of its symmetric product to the circle, the product
of its values at the points of a tuple.  On a closed surface these maps detect the loops of the
symmetric product with two or more entries: the fundamental group there is the abelianised
fundamental group of the surface.  So two paths in the tori with the same ends are the boundary
arcs of a Whitney disk as soon as none of these maps tells them apart.

## Main results

* `FloerAnalysis.ClassExistence.eq_refl_of_forall_productMap`: the null homotopic loops.
* `FloerAnalysis.ClassExistence.exists_isWhitneyDisk`: the disk with given boundary arcs.
-/

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

namespace ClassExistence

open Set Topology SymmetricProductSpace HeegaardFloer
open scoped unitInterval

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The product of the values of a map to the circle at the points of an unordered tuple. -/
def productMap (u : C(S, Circle)) : C(SymmetricProductSpace S d, Circle) where
  toFun s := ((points s).map u).prod
  continuous_toFun := by
    refine isQuotientMap_mk.continuous_iff.2 ?_
    refine Continuous.congr
      (continuous_finsetProd Finset.univ fun k _ => u.continuous.comp (continuous_apply k))
      fun p => ?_
    simp [points_mk, List.prod_ofFn]

/-- On the class of a tuple it is the product over the entries. -/
theorem productMap_mk (u : C(S, Circle)) (p : Fin d → S) :
    productMap u (SymmetricProductSpace.mk p) = ∏ k, u (p k) := by
  simp [productMap, points_mk, List.prod_ofFn]

/-- A loop of one entry, followed by the product map, is the loop followed by the map, up to a
rotation of the circle. -/
theorem map_eq_one_of_entryHom [NeZero d] (o : S) (u : C(S, Circle)) (a : FundamentalGroup S o)
    (h : (FundamentalGroup.toPath (LoopLift.entryHom (d := d) o a)).map (productMap u) =
      Path.Homotopic.Quotient.refl _) :
    FundamentalGroup.map u o a = 1 := by
  classical
  obtain ⟨L, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  set P : Fin d → Path o o := Function.update (fun _ => Path.refl o) 0 L with hP
  have hval : ∀ t k, P k t = Function.update (fun _ : Fin d => o) 0 (L t) k := by
    intro t k
    rcases eq_or_ne k 0 with rfl | hk <;> simp [P, *]
  have he : (fun k => FundamentalGroup.toPath
      (Pi.mulSingle (M := fun _ : Fin d => FundamentalGroup S o) 0 (.mk L) k)) =
      fun k => Path.Homotopic.Quotient.mk (P k) := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk <;> simp [P, *]
    all_goals rfl
  change ((Path.Homotopic.pi fun k => FundamentalGroup.toPath
    (Pi.mulSingle (M := fun _ : Fin d => FundamentalGroup S o) 0 (.mk L) k)).map
      (SymmetricProductSpace.mk (S := S) (d := d))).map (productMap u) = _ at h
  rw [he, Path.Homotopic.pi_lift, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl] at h
  set C : Circle := ∏ k ∈ Finset.univ.erase (0 : Fin d), u o
  have h' := (Path.Homotopic.Quotient.exact h).map
    ⟨fun z : Circle => z * C⁻¹, continuous_mul_const _⟩
  have hpt : ∀ t, productMap u (SymmetricProductSpace.mk fun k => P k t) * C⁻¹ = u (L t) := by
    intro t
    rw [productMap_mk, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin d)), hval t 0,
      Function.update_self, Finset.prod_congr rfl (g := fun _ => u o)
        (fun k hk => by rw [hval, Function.update_of_ne (Finset.ne_of_mem_erase hk)])]
    exact mul_inv_cancel_right _ _
  have hb : u o = productMap u (SymmetricProductSpace.mk (LoopLift.diag d o)) * C⁻¹ := by
    have := hpt 0
    simp only [Path.source] at this
    exact this.symm
  refine (Path.Homotopic.Quotient.eq (p := L.map u.continuous) (q := Path.refl (u o))).2 ?_
  obtain ⟨H⟩ := h'
  exact ⟨{ toContinuousMap := H.toContinuousMap
           map_zero_left := fun t => (H.apply_zero t).trans (hpt t)
           map_one_left := fun t => (H.apply_one t).trans hb.symm
           prop' := fun s t ht => (H.eq_fst s ht).trans (hpt t) }⟩

section Closed

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ}

/-- On a closed surface a loop at a tuple of equal entries that the product maps do not see is
null homotopic. -/
theorem eq_one_of_forall_productMap (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d) (o : S)
    (G : FundamentalGroup (SymmetricProductSpace S d)
      (SymmetricProductSpace.mk (LoopLift.diag d o)))
    (h : ∀ u : C(S, Circle), (FundamentalGroup.toPath G).map (productMap u) =
      Path.Homotopic.Quotient.refl _) :
    G = 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, rfl⟩ := LoopLift.surjective_entryHom o G
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed o
  have h0 : Additive.ofMul (Abelianization.of a) =
      (0 : Additive (Abelianization (FundamentalGroup S o))) := by
    refine AddCommGroup.eq_zero_of_forall_pairing_eq_zero e (Bruschlinsky.loopPairing o)
      (Bruschlinsky.eq_zero_of_loopPairing_eq_zero o) (hS.finrank_H1.2.2 rfl).ge fun c => ?_
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective c
    rw [Bruschlinsky.loopPairing_cls, map_eq_one_of_entryHom o u a (h u), map_one]
    rfl
  have ha : a ∈ commutator (FundamentalGroup S o) := by
    rw [← Abelianization.ker_of]
    exact MonoidHom.mem_ker.2 (congrArg Additive.toMul h0)
  have hle : commutator (FundamentalGroup S o) ≤ (LoopLift.entryHom (d := d) o).ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact LoopLift.mul_comm_fundamentalGroup o hd _ _
  exact MonoidHom.mem_ker.1 (hle ha)

/-- On a closed surface a loop of the symmetric product with two or more entries is null
homotopic when no product map sees it. -/
theorem eq_refl_of_forall_productMap (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d)
    {x : SymmetricProductSpace S d} (γ : Path.Homotopic.Quotient x x)
    (h : ∀ u : C(S, Circle), γ.map (productMap u) = Path.Homotopic.Quotient.refl _) :
    γ = Path.Homotopic.Quotient.refl x := by
  have := hS.pathConnectedSpace
  obtain ⟨o⟩ := ‹Nonempty S›
  have : PathConnectedSpace (SymmetricProductSpace S d) :=
    mk_surjective.pathConnectedSpace SymmetricProductSpace.mk.continuous
  obtain ⟨c⟩ := PathConnectedSpace.joined (SymmetricProductSpace.mk (LoopLift.diag d o)) x
  set c' := Path.Homotopic.Quotient.mk c
  have key := eq_one_of_forall_productMap hS hd o
    (FundamentalGroup.fromPath ((c'.trans γ).trans c'.symm)) fun u => ?_
  · have key' : (c'.trans γ).trans c'.symm = Path.Homotopic.Quotient.refl _ := key
    calc γ = ((c'.symm.trans c').trans γ).trans (c'.symm.trans c') := by
          simp
      _ = (c'.symm.trans ((c'.trans γ).trans c'.symm)).trans c' := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.refl x := by
          rw [key']; simp
  · change ((c'.trans γ).trans c'.symm).map (productMap u) = _
    obtain ⟨γ₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    simp only [c', ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
    have h1 := h u
    rw [← Path.Homotopic.Quotient.mk_map] at h1
    simp [← Path.map_symm, h1]

/-- Two paths in the tori of a closed surface with the same ends, which no product map tells
apart, are the boundary arcs of a Whitney disk. -/
theorem exists_isWhitneyDisk (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d)
    {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
    (pa pb : Path x y) (ha : ∀ t, pa t ∈ Tα) (hb : ∀ t, pb t ∈ Tβ)
    (h : ∀ u : C(S, Circle), (pa.map (productMap (d := d) u).continuous).Homotopic
      (pb.map (productMap (d := d) u).continuous)) :
    ∃ u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Tα Tβ x y u ∧
        ∀ t, u (WhitneyPath.strip (t, 1)) = pa t ∧ u (WhitneyPath.strip (t, 0)) = pb t := by
  have hloop := eq_refl_of_forall_productMap hS hd
    ((Path.Homotopic.Quotient.mk pb).trans (Path.Homotopic.Quotient.mk pa).symm) fun u => by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.eq.2 (h u)]
      simp
  have hba : Path.Homotopic.Quotient.mk pb = Path.Homotopic.Quotient.mk pa := by
    have := congrArg (fun q => Path.Homotopic.Quotient.trans q (Path.Homotopic.Quotient.mk pa))
      hloop
    simpa using this
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hba
  obtain ⟨u, hu, hbd, -⟩ := exists_isWhitneyDisk_of_homotopic ha hb H
  exact ⟨u, hu, hbd⟩

end Closed

end ClassExistence

end FurtherProofs.RationalSurgery.FloerAnalysis
