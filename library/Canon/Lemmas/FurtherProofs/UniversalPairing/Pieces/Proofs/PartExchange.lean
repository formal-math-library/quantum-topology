/-
Exceptional fibres and framed tori of two unions with a common part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.PartTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTree

/-!
# Fibres and tori of a common part

Two unions of three-manifolds along a surface have the same second part, and the pieces of the first
parts at the surface are the same, too.  Then the exceptional fibres and the framed tori near the
second part correspond: they are the same homomorphisms to the group of the common part.

## Main definitions

* `UniversalPairing.IsCommonPart`: a common part of two unions.

## Main results

* `UniversalPairing.IsCommonPart.isExceptionalMarking`,
  `UniversalPairing.IsCommonPart.isTorusMarking`: the fibres and tori near the second part.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V W : Type*} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V}
  {F : SimpleGraph W} {a b : V} {v : W}

section Kinds

variable (hG : IsPartTree G T a b F v)
include hG

/-- An exceptional fibre fixes a vertex, or its class is horizontal. -/
theorem IsPartTree.exists_or_of_exceptional (θ : Multiplicative ℤ →* G) :
    (∃ x : V, θ.range ≤ stabilizer G x) ∨ (PowerClass.mk (θ (.ofAdd 1))).IsHorizontal V ∨
      (PowerClass.mk (θ (.ofAdd 1))).IsHorizontal V := by
  by_contra! hne
  obtain ⟨hno, h, -⟩ := hne
  simp only [PowerClass.IsHorizontal, not_forall, not_not] at h
  obtain ⟨x, h⟩ := h
  obtain ⟨i, hi, h⟩ := PowerClass.meets_mk.1 h
  obtain ⟨w, hw⟩ :=
    exists_smul_eq_of_zpow hG.tied.isTree hG.tied.adj_smul hG.surface.noInversion hi h
  exact hno w fun k hk => (Subgroup.zpowers_le.2 hw) (mem_zpowers_of_mem_range hk)

/-- A framed torus fixes a vertex, or one of its classes is horizontal. -/
theorem IsPartTree.exists_or_of_torus {τ : Multiplicative (ℤ × ℤ) →* G} {m n : ℤ}
    (hτ : IsTorusMarking {c : PowerClass G | IsFibreClass c} τ m n) :
    (∃ x : V, τ.range ≤ stabilizer G x) ∨ (PowerClass.mk (τ (.ofAdd (1, 0)))).IsHorizontal V ∨
      (PowerClass.mk (τ (.ofAdd (m, n)))).IsHorizontal V := by
  have hT := hG.tied.isTree
  have hadj := hG.tied.adj_smul
  by_contra! hne
  obtain ⟨hno, h1, h2⟩ := hne
  simp only [PowerClass.IsHorizontal, not_forall, not_not] at h1 h2
  obtain ⟨x, h1⟩ := h1
  obtain ⟨y, h2⟩ := h2
  obtain ⟨i, hi, h1⟩ := PowerClass.meets_mk.1 h1
  obtain ⟨j, hj, h2⟩ := PowerClass.meets_mk.1 h2
  obtain ⟨z, hz, hz'⟩ := exists_smul_eq_of_commute hT hadj hG.surface.noInversion
    (((Commute.all (.ofAdd (1, 0)) (.ofAdd (m, n))).map τ).zpow_zpow i j)
    (mem_stabilizer_iff.1 h1) (mem_stabilizer_iff.1 h2)
  have hn : n ≠ 0 := by
    rintro rfl
    have e : τ (.ofAdd (m, 0)) = τ (.ofAdd (1, 0)) ^ m := by
      rw [IsTorusMarking.map_ofAdd, zpow_zero, mul_one]
    rcases eq_or_ne m 0 with rfl | hm
    · exact hτ.right.ne_one (congrArg PowerClass.mk (e.trans (zpow_zero _)))
    · exact hτ.ne (by rw [e, PowerClass.mk_zpow _ hm])
  -- the second vector of the basis fixes a vertex, too
  have e : (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) ^ (n * i * j) =
      (.ofAdd (m, n) ^ j) ^ i * (.ofAdd (1, 0) ^ i) ^ (-(m * j)) := by
    simp only [← ofAdd_zsmul, ← ofAdd_add]
    refine congrArg _ (Prod.ext ?_ ?_) <;> simp <;> ring
  have h3 : τ (.ofAdd (0, 1)) ^ (n * i * j) • z = z := by
    rw [← map_zpow, e, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
    exact mul_mem (s := stabilizer G z) (zpow_mem hz' i) (zpow_mem hz _)
  obtain ⟨w, hw⟩ := exists_smul_eq_of_zpow hT hadj hG.surface.noInversion
    (mul_ne_zero (mul_ne_zero hn hi) hj) h3
  obtain ⟨w', hw'⟩ := exists_smul_eq_of_zpow hT hadj hG.surface.noInversion hi h1
  obtain ⟨u, hu, hu'⟩ := exists_smul_eq_of_commute hT hadj hG.surface.noInversion
    ((Commute.all (.ofAdd (1, 0)) (.ofAdd (0, 1))).map τ) hw' hw
  refine hno u ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨⟨r, s⟩, rfl⟩ := Multiplicative.ofAdd.surjective k
  rw [IsTorusMarking.map_ofAdd]
  exact mul_mem (zpow_mem hu r) (zpow_mem hu' s)

end Kinds

variable {G' V' W' H Λ E : Type*} [Group G'] [MulAction G' V'] [MulAction G' W']
  {T' : SimpleGraph V'} {F' : SimpleGraph W'} {a' b' : V'} {v' : W'} [Group H] [Group Λ]
  [MulAction Λ E]

/-- **A common part of two unions**: the groups of `v` and `v'` are identified with `H`, those of
`b` and `b'` with `Λ`, and the edges at `b` and `b'` with `E`. -/
structure IsCommonPart (T : SimpleGraph V) (b : V) (v : W) (T' : SimpleGraph V') (b' : V') (v' : W')
    (k : Λ →* H) (f : H →* G) (f' : H →* G') (ε : E → V) (ε' : E → V') : Prop where
  left : IsVertexModel T b (f.comp k) ε
  right : IsVertexModel T' b' (f'.comp k) ε'
  injective : Injective f
  injective' : Injective f'
  range_eq : f.range = stabilizer G v
  range_eq' : f'.range = stabilizer G' v'
  /-- The elements of fibre classes in the group of `b`. -/
  isFibreClass_iff (l : Λ) :
    IsFibreClass (PowerClass.mk (f (k l))) ↔ IsFibreClass (PowerClass.mk (f' (k l)))

namespace IsCommonPart

variable {k : Λ →* H} {f : H →* G} {f' : H →* G'} {ε : E → V} {ε' : E → V'}
  (hH : IsCommonPart T b v T' b' v' k f f' ε ε')
include hH

theorem symm : IsCommonPart T' b' v' T b v k f' f ε' ε :=
  ⟨hH.right, hH.left, hH.injective', hH.injective, hH.range_eq', hH.range_eq,
    fun l => (hH.isFibreClass_iff l).symm⟩

/-- The elements of the second part. -/
theorem mem_stabilizer_iff {h : H} : f' h ∈ stabilizer G' b' ↔ f h ∈ stabilizer G b := by
  rw [← hH.left.range_eq, ← hH.right.range_eq, MonoidHom.range_comp, MonoidHom.range_comp,
    Subgroup.mem_map_iff_mem hH.injective, Subgroup.mem_map_iff_mem hH.injective']

variable (hG : IsPartTree G T a b F v) (hG' : IsPartTree G' T' a' b' F' v')
include hG hG'

/-- **Fibre classes that live at the second part** are the same in both unions. -/
theorem livesAt {h : H} (hc : IsFibreClass (PowerClass.mk (f h)))
    (hb : (PowerClass.mk (f h)).LivesAt T b) :
    (IsFibreClass (PowerClass.mk (f' h)) ∧ (PowerClass.mk (f' h)).LivesAt T' b') ∧
      ((PowerClass.mk (f h)).IsHorizontal V → (PowerClass.mk (f' h)).IsHorizontal V') := by
  by_cases hm : (PowerClass.mk (f h)).Meets (stabilizer G b)
  · refine ⟨?_, fun h' => (h' b hm).elim⟩
    obtain ⟨m, hm, h1⟩ := PowerClass.meets_mk.1 hm
    have h2 := h1
    rw [← map_zpow, ← hH.mem_stabilizer_iff] at h2
    rw [← hH.left.range_eq] at h1
    obtain ⟨l, hl⟩ := h1
    have hl' : k l = h ^ m := hH.injective (hl.trans (map_zpow f h m).symm)
    have e : PowerClass.mk (f' h) = PowerClass.mk (f' (k l)) := by
      rw [hl', map_zpow, PowerClass.mk_zpow _ hm]
    refine ⟨?_, PowerClass.Meets.livesAt ⟨_, h2, ?_⟩⟩
    · rw [e, ← hH.isFibreClass_iff, hl', map_zpow, PowerClass.mk_zpow _ hm]
      exact hc
    · rw [map_zpow, PowerClass.mk_zpow _ hm]
  · have hh : (PowerClass.mk (f h)).IsHorizontal V := fun x hx =>
      hm (hb.meets hG.tied.isTree hG.tied.adj_smul hx)
    obtain ⟨x, y, hx, hy, hxy, hcx, hcy, -⟩ := hh.exists_adj hG.tied.isTree hG.tied.adj_smul hb
    obtain ⟨h1, h2, h3⟩ := hG.tied.axisFixer_eq hc hh hx hy hxy hb hcx hcy
    obtain ⟨x, rfl⟩ := hH.left.adj_iff.1 hx
    obtain ⟨y, rfl⟩ := hH.left.adj_iff.1 hy
    rw [← h1, ← hH.left.map_inf_stabilizer] at h2 h3
    have h2' : IsLarge ((stabilizer Λ x ⊓ stabilizer Λ y).map (f'.comp k)) :=
      (isLarge_map_iff hH.right.injective).2 ((isLarge_map_iff hH.left.injective).1 h2)
    have h3' : (stabilizer Λ x ⊓ stabilizer Λ y).map (f'.comp k) ≤
        stabilizer G' (PowerClass.mk (f' h)) := by
      rintro _ ⟨l, hl, rfl⟩
      have h4 : k l • PowerClass.mk h = .mk h := PowerClass.map_injective hH.injective
        ((PowerClass.map_smul f (k l) (.mk h)).trans (h3 ⟨l, hl, rfl⟩))
      exact (PowerClass.map_smul f' (k l) (.mk h)).symm.trans (congrArg _ h4)
    have hc' : IsFibreClass (PowerClass.mk (f' h)) := ⟨fun e => hc.ne_one (by
      have h5 : PowerClass.mk h = .mk 1 := PowerClass.map_injective hH.injective' (by
        rw [PowerClass.map_mk, PowerClass.map_mk, map_one, e])
      exact (congrArg (PowerClass.map f) h5).trans (congrArg _ (map_one f))), h2'.mono h3'⟩
    have e := hH.right.map_inf_stabilizer x y
    obtain ⟨d, hd, hd', hdb, -, -, hle⟩ := hG'.tied.exists_isFibreClass (hH.right.adj x)
      (hH.right.adj y) (hH.right.injective_edge.ne fun e => hxy (congrArg ε e)) (e ▸ h2')
    rw [← e] at hle
    rw [hG'.tied.eq_of_isLarge hc' hd (h2'.mono (le_inf h3' hle))]
    exact ⟨⟨hd, hdb⟩, fun _ => hd'⟩

section Near

variable {Q : Type*} [Group Q] {η : Q →* H} {p q : Q}

/-- **Pieces near the second part** are so in both unions. -/
theorem isNear (hp : IsFibreClass (PowerClass.mk (f (η p))))
    (hq : IsFibreClass (PowerClass.mk (f (η q)))) (h : IsNear T b (f.comp η) p q) :
    IsNear T' b' (f'.comp η) p q := by
  have h1 := hH.livesAt hG hG' hp h.left
  have h2 := hH.livesAt hG hG' hq h.right
  refine ⟨h1.1.2, h2.1.2, h.le_or.imp ?_ (.imp h1.2 h2.2)⟩
  rintro h' _ ⟨x, rfl⟩
  exact hH.mem_stabilizer_iff.2 (h' ⟨x, rfl⟩)

end Near

/-- **Exceptional fibres near the second part** are so in both unions. -/
theorem isExceptionalMarking {θ : Multiplicative ℤ →* H}
    (hθ : IsExceptionalMarking {c : PowerClass G | IsFibreClass c} (f.comp θ))
    (h : (PowerClass.mk (f (θ (.ofAdd 1)))).LivesAt T b) :
    IsExceptionalMarking {c : PowerClass G' | IsFibreClass c} (f'.comp θ) :=
  (isExceptionalMarking_comp_iff hG'.commutative hG'.not_isCyclic hH.injective' hH.range_eq').2
    ⟨(hH.livesAt hG hG' hθ.mem h).1.1, ((isExceptionalMarking_comp_iff hG.commutative
      hG.not_isCyclic hH.injective hH.range_eq).1 hθ).centralizer_eq⟩

/-- **Framed tori near the second part** are so in both unions. -/
theorem isTorusMarking {τ : Multiplicative (ℤ × ℤ) →* H} {m n : ℤ}
    (hτ : IsTorusMarking {c : PowerClass G | IsFibreClass c} (f.comp τ) m n)
    (h : IsNear T b (f.comp τ) (.ofAdd (1, 0)) (.ofAdd (m, n))) :
    IsTorusMarking {c : PowerClass G' | IsFibreClass c} (f'.comp τ) m n := by
  have h1 := (isTorusMarking_comp_iff_of_le hH.injective
    ((hG.inf_stabilizer_le_of_isNear h hτ.left hτ.right hτ.ne).trans hH.range_eq.ge)).1 hτ
  have hl := (hH.livesAt hG hG' hτ.left h.left).1.1
  have hr := (hH.livesAt hG hG' hτ.right h.right).1.1
  have hne := (PowerClass.map_injective hH.injective').ne h1.ne
  exact (isTorusMarking_comp_iff_of_le hH.injective' ((hG'.inf_stabilizer_le_of_isNear
    (hH.isNear hG hG' hτ.left hτ.right h) hl hr hne).trans hH.range_eq'.ge)).2
      ⟨h1.injective, hl, hr, h1.ne, h1.range_eq⟩

end IsCommonPart

end UniversalPairing
