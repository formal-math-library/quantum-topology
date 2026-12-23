/-
The groups of the edges of a union: large subgroups and elements that commute.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClosedSeifert
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.EdgeGroups

/-!
# Large subgroups of the groups of the edges

In the group of a closed orientable surface two elements commute if both commute with a third one
that is not trivial, and an element commutes with another one if it keeps its class of powers.  So
the elements that keep a class commute, and a subgroup in which the commutators of squares commute
is commutative.  The groups of the edges of a union are groups of closed surfaces, so the same is
true for them.

## Main results

* `UniversalPairing.isLarge_of_adj`: subgroups that fix the ends of an edge are commutative or
  large.
* `UniversalPairing.commute_of_adj`: the elements that fix the ends of an edge and keep the class of
  one of them commute.
-/

open BordismB Function MulAction Set Topology FieldTheoryResults.UniversalPairing
open Canon (Piece)
open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement

namespace UniversalPairing

section SurfaceGroup

variable {m : ℕ} {x y : PresentedGroup {orientableWord m}}

/-- In a surface group, two elements commute if both commute with a third one. -/
theorem commute_of_commute_surfaceGroup {u : PresentedGroup {orientableWord m}} (hu : u ≠ 1)
    (hx : Commute x u) (hy : Commute y u) : Commute x y := by
  by_cases hm : 2 ≤ m
  · obtain ⟨i, hi, j, e⟩ := exists_zpow_eq_surfaceGroup hm hu hx
    refine (commute_of_conj_zpow_surfaceGroup (i := i) (j := i) hi ?_).symm
    rw [e, (hy.zpow_right j).eq, mul_inv_cancel_right]
  · have := isMulCommutative_surfaceGroup (m := m) (by omega)
    exact this.is_comm.comm x y

/-- The elements of a surface group that keep a class of powers commute. -/
theorem commute_of_mem_stabilizer_surfaceGroup {c : PowerClass (PresentedGroup {orientableWord m})}
    (hc : c ≠ .mk 1) (hx : x ∈ stabilizer _ c) (hy : y ∈ stabilizer _ c) : Commute x y := by
  obtain ⟨u, rfl⟩ := PowerClass.mk_surjective c
  have key : ∀ k ∈ stabilizer _ (PowerClass.mk u), Commute k u := fun k hk => by
    obtain ⟨i, j, hi, -, e⟩ := PowerClass.mem_stabilizer_mk.1 hk
    exact commute_of_conj_zpow_surfaceGroup hi e
  exact commute_of_commute_surfaceGroup (fun h => hc (h ▸ rfl)) (key x hx) (key y hy)

/-- **Subgroups of surface groups** are commutative or large. -/
theorem isLarge_of_surfaceGroup {K : Subgroup (PresentedGroup {orientableWord m})} (hx : x ∈ K)
    (hy : y ∈ K) (hxy : ¬ Commute x y) : IsLarge K := by
  have hm : 2 ≤ m := by
    by_contra hm
    have := isMulCommutative_surfaceGroup (m := m) (by omega)
    exact hxy (this.is_comm.comm x y)
  have hsq : ∀ {a b : PresentedGroup {orientableWord m}}, Commute a (b ^ 2) → Commute a b :=
    fun h => (commute_of_conj_zpow_surfaceGroup (i := 2) (j := 2) two_ne_zero
      (mul_inv_eq_iff_eq_mul.2 (by exact_mod_cast h.eq)))
  by_contra hK
  simp only [IsLarge, not_exists, not_and, not_not] at hK
  have hd : ⁅x ^ 2, y ^ 2⁆ ≠ 1 := fun h =>
    hxy (hsq (hsq (commutatorElement_eq_one_iff_commute.1 h).symm).symm)
  have key : ∀ k ∈ K, Commute k ⁅x ^ 2, y ^ 2⁆ := fun k hk => by
    have h : Commute (k * ⁅x ^ 2, y ^ 2⁆ * k⁻¹) ⁅x ^ 2, y ^ 2⁆ := by
      rw [conjugate_commutatorElement, ← conj_pow, ← conj_pow]
      exact hK _ (mul_mem (mul_mem hk hx) (inv_mem hk)) _ (mul_mem (mul_mem hk hy) (inv_mem hk))
        x hx y hy
    obtain ⟨i, hi, j, e⟩ := exists_zpow_eq_surfaceGroup hm hd h
    exact commute_of_conj_zpow_surfaceGroup hi (by rw [← conj_zpow, e])
  exact hxy (commute_of_commute_surfaceGroup hd (key x hx) (key y hy))

end SurfaceGroup

/-- The groups of the components of a surface are surface groups. -/
theorem exists_surfaceGroup_range_eq {S : ClosedOrientedManifold 2} {s : S.carrier} {Γ : Type*}
    [Group Γ] {f : FundamentalGroup S.carrier s →* Γ} (hf : Injective f) :
    ∃ (m : ℕ) (g : PresentedGroup {orientableWord m} →* Γ), Injective g ∧ g.range = f.range := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : CompactSpace (connectedComponent s) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent s) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨m, -, hπ⟩ := (isOrientableManifold_component s).exists_surfaceGroup
    (manifoldInterior_component s)
  obtain ⟨d⟩ := hπ (componentPoint s)
  let e := d.symm.trans (componentEquiv s)
  refine ⟨m, f.comp e.toMonoidHom, hf.comp e.injective, ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]

section Union

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  [ConnectedSpace X.carrier] (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
  (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {x₀ : X.carrier}
  {v w : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
  (hvw : (seamGraph (range i) (range j) x₀).Adj v w) {x y : FundamentalGroup X.carrier x₀}
include h hSA hSB hvw

/-- **Subgroups of the group of an edge** are commutative or large. -/
theorem isLarge_of_adj {K : Subgroup (FundamentalGroup X.carrier x₀)} (hv : K ≤ stabilizer _ v)
    (hw : K ≤ stabilizer _ w) (hx : x ∈ K) (hy : y ∈ K) (hxy : ¬ Commute x y) : IsLarge K := by
  obtain ⟨s, f, hf, hr⟩ := exists_range_eq_inf_stabilizer h hSA hSB hvw
  obtain ⟨m, g, hg, hgr⟩ := exists_surfaceGroup_range_eq hf
  have hK : K ≤ g.range := by rw [hgr, hr]; exact le_inf hv hw
  obtain ⟨x, rfl⟩ := hK hx
  obtain ⟨y, rfl⟩ := hK hy
  rw [← inf_eq_right.2 hK, ← Subgroup.map_comap_eq, isLarge_map_iff hg]
  exact isLarge_of_surfaceGroup (K := K.comap g) hx hy fun h => hxy (h.map g)

/-- **What keeps a class of the group of an edge** is commutative on the edge. -/
theorem commute_of_adj {c : PowerClass (FundamentalGroup X.carrier x₀)} (hc : c ≠ .mk 1)
    (hm : c.Meets (stabilizer _ v ⊓ stabilizer _ w)) (hx : x ∈ stabilizer _ c)
    (hy : y ∈ stabilizer _ c) (hxv : x • v = v) (hxw : x • w = w) (hyv : y • v = v)
    (hyw : y • w = w) : Commute x y := by
  obtain ⟨s, f, hf, hr⟩ := exists_range_eq_inf_stabilizer h hSA hSB hvw
  obtain ⟨m, g, hg, hgr⟩ := exists_surfaceGroup_range_eq hf
  rw [← hr, ← hgr, PowerClass.meets_range] at hm
  obtain ⟨c, rfl⟩ := hm
  obtain ⟨x, rfl⟩ : x ∈ g.range := by rw [hgr, hr]; exact ⟨hxv, hxw⟩
  obtain ⟨y, rfl⟩ : y ∈ g.range := by rw [hgr, hr]; exact ⟨hyv, hyw⟩
  refine (commute_of_mem_stabilizer_surfaceGroup (c := c) ?_ ?_ ?_).map g
  · rintro rfl
    exact hc (congrArg PowerClass.mk (map_one g))
  · exact PowerClass.map_injective hg ((PowerClass.map_smul g x c).trans hx)
  · exact PowerClass.map_injective hg ((PowerClass.map_smul g y c).trans hy)

end Union

end UniversalPairing
