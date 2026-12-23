import Canon.Lemmas.Links2.Proofs.SingularHomology.Classes
import Canon.Lemmas.Port.Manifold.FundamentalCycle.ClassTransport
import Canon.Lemmas.Port.Manifold.FundamentalCycle.Existence
import Canon.Lemmas.Port.Manifold.FundamentalCycle.HomologyClass

/-!
# Chains with the local orientation classes and fundamental classes at a set

For an oriented manifold `M` of dimension `n` and a subset `A`, `Port.HasLocalClassesOn o A c` says
that the boundary of the chain `c` misses `A` and that `c` has the local class of the orientation
`o` at every point of `A`. The official `TopCat.IsFundamentalClassAt ℤ M n A` says that a class of
`H_n(M, M - A)` goes to a generator of `H_n(M, M - x)` at every point `x` of `A`, and knows no
orientation.

## Main results

* `Published2.Links.LocalClasses.isFundamentalClassAt_relClass_iff`: the class of a chain is a
  fundamental class at `A` exactly if the chain has, at each point of `A`, the local class of the
  orientation or of its opposite.
* `Published2.Links.LocalClasses.isFundamentalClassAt_iff_exists`: at a connected set the
  fundamental classes are the classes of the chains with the local classes of `o` and of those with
  the local classes of `-o`.
-/

noncomputable section

open CategoryTheory Filter Module Set
open scoped Manifold Topology

namespace Published2.Links.LocalClasses

open Port SingularChains

section Space

variable {m : ℕ} {M : Type} [TopologicalSpace M] {A : Set M} {c : Port.singularChains M (m + 1)}

/-- A chain is a relative cycle of the pair `(M, M - A)` exactly if its boundary misses `A`. -/
theorem isRelativeCycle_compl_iff : IsRelativeCycle Aᶜ c ↔ IsCycleAway A c :=
  isRelativeCycle_succ

/-- The class in the official relative homology of `(M, M - A)` vanishes exactly for the chains
that are boundaries up to a chain missing `A`. -/
theorem relClass_compl_eq_zero_iff (hc : IsCycleAway A c) :
    relClass Aᶜ (m + 1) c = 0 ↔ IsNullAway A c :=
  relClass_eq_zero_iff (isRelativeCycle_compl_iff.2 hc)

/-- The combinations of two chains have the combinations of the classes. -/
theorem relClass_compl_sub_zsmul {c' : Port.singularChains M (m + 1)} (hc : IsCycleAway A c)
    (hc' : IsCycleAway A c') (k : ℤ) : relClass Aᶜ (m + 1) (c - k • c') =
      relClass Aᶜ (m + 1) c - k • relClass Aᶜ (m + 1) c' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_zsmul, ← neg_zsmul,
    ← relClass_zsmul (isRelativeCycle_compl_iff.2 hc')]
  exact relClass_add (isRelativeCycle_compl_iff.2 hc) (isRelativeCycle_compl_iff.2 (hc'.zsmul _))

end Space

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
  {o : Port.ManifoldOrientation (𝓡 (m + 1)) M} {A : Set M} {x : M}
  {c w : Port.singularChains M (m + 1)}

/-- A chain with the local orientation class at a point generates the cycles modulo the chains
missing the point. -/
theorem exists_zsmul_isNullAway_sub (h : HasLocalOrientationClass o x c) (hc : IsCycleAway {x} c)
    (hw : IsCycleAway {x} w) : ∃ k : ℤ, IsNullAway {x} (w - k • c) := by
  obtain ⟨K, hK, γ, hγ, hgen⟩ := exists_nhds_generator (m := m) x
  obtain ⟨b, hb⟩ := hgen x (mem_of_mem_nhds hK) c hc
  obtain ⟨j, hj⟩ := hgen x (mem_of_mem_nhds hK) w hw
  obtain ⟨σ, s, hσ, hcl⟩ := h
  have hbs : b ∣ s := hσ.dvd_of_isNullAway_sub (n := s) (p := b)
    (hγ.mono (singleton_subset_iff.2 (mem_of_mem_nhds hK))) (by
      have := hb.sub hcl
      rwa [sub_sub_sub_cancel_left] at this)
  have hb2 : b * b = 1 := by
    have hb1 : IsUnit b := isUnit_of_dvd_unit hbs (by
      obtain ⟨-, -, -, -, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hσ <;> simp [hs])
    rcases Int.isUnit_iff.1 hb1 with rfl | rfl <;> norm_num
  refine ⟨j * b, ?_⟩
  have := hj.sub (hb.zsmul (j * b))
  rwa [zsmul_sub, ← mul_zsmul, mul_assoc, hb2, mul_one, sub_sub_sub_cancel_right] at this

/-- No multiple of a chain with the local orientation class is null away from the point. -/
theorem eq_zero_of_isNullAway_zsmul (h : HasLocalOrientationClass o x c) {k : ℤ}
    (hk : IsNullAway {x} (k • c)) : k = 0 := by
  obtain ⟨σ, s, hσ, hcl⟩ := h
  have h1 := hk.sub (hcl.zsmul k)
  rw [zsmul_sub, sub_sub_cancel, ← mul_zsmul] at h1
  have h2 : (0 : ℤ) ∣ k * s := hσ.dvd_of_isNullAway_sub (z := 0)
    (by simp [IsCycleAway, zero_mem]) (by simpa using h1)
  rcases Int.mul_eq_zero.1 (zero_dvd_iff.1 h2) with h' | h'
  · exact h'
  · obtain ⟨-, -, -, -, -, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hσ <;> omega

/-- The class of a chain freely generates the official local homology at a point exactly if the
chain has the local class of the orientation or of its opposite. -/
theorem bijective_toSpanSingleton_relClass_iff (o : Port.ManifoldOrientation (𝓡 (m + 1)) M)
    (hc : IsCycleAway {x} c) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (relClass {x}ᶜ (m + 1) c)) ↔
      HasLocalOrientationClass o x c ∨ HasLocalOrientationClass (-o) x c := by
  have key (k : ℤ) : LinearMap.toSpanSingleton ℤ _ (relClass {x}ᶜ (m + 1) c) k =
      k • relClass {x}ᶜ (m + 1) c := int_smul_eq_zsmul _ _ _
  have hgen {o' : Port.ManifoldOrientation (𝓡 (m + 1)) M} (h : HasLocalOrientationClass o' x c) :
      Function.Bijective (LinearMap.toSpanSingleton ℤ _ (relClass {x}ᶜ (m + 1) c)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun k hk => ?_, fun z => ?_⟩
    · rw [key, ← relClass_zsmul (isRelativeCycle_compl_iff.2 hc),
        relClass_compl_eq_zero_iff (hc.zsmul k)] at hk
      exact eq_zero_of_isNullAway_zsmul h hk
    · obtain ⟨w, hw, rfl⟩ := exists_relClass z
      obtain ⟨k, hk⟩ := exists_zsmul_isNullAway_sub h hc (isRelativeCycle_compl_iff.1 hw)
      refine ⟨k, ?_⟩
      rw [key, eq_comm, ← sub_eq_zero,
        ← relClass_compl_sub_zsmul (isRelativeCycle_compl_iff.1 hw) hc]
      exact (relClass_compl_eq_zero_iff
        ((isRelativeCycle_compl_iff.1 hw).sub (hc.zsmul k))).2 hk
  refine ⟨fun h => ?_, fun h => h.elim hgen hgen⟩
  obtain ⟨W, hW, -, g, hgW, hgo⟩ := exists_hasLocalClassesOn_nhds o x
  have hgx := hgo x (mem_of_mem_nhds hW)
  have hg : IsCycleAway {x} g := hgW.mono (singleton_subset_iff.2 (mem_of_mem_nhds hW))
  obtain ⟨k, hk⟩ := exists_zsmul_isNullAway_sub hgx hg hc
  obtain ⟨j, hj⟩ := h.2 (relClass {x}ᶜ (m + 1) g)
  have hkc : relClass {x}ᶜ (m + 1) c = k • relClass {x}ᶜ (m + 1) g := by
    rw [← sub_eq_zero, ← relClass_compl_sub_zsmul hc hg]
    exact (relClass_compl_eq_zero_iff (hc.sub (hg.zsmul k))).2 hk
  have hkj : k * j = 1 := h.1 (by rw [key, key, one_zsmul, mul_zsmul, ← key, hj, ← hkc])
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hkj) with rfl | rfl
  · exact Or.inl (hgx.congr (by simpa using hk))
  · exact Or.inr (hgx.neg.congr (by simpa using hk))

/-- The class of a chain whose boundary misses `A` is a fundamental class at `A` exactly if the
chain has, at each point of `A`, the local class of the orientation or of its opposite. -/
theorem isFundamentalClassAt_relClass_iff (o : Port.ManifoldOrientation (𝓡 (m + 1)) M)
    (hc : IsCycleAway A c) :
    TopCat.IsFundamentalClassAt ℤ (TopCat.of M) (m + 1) A (relClass Aᶜ (m + 1) c) ↔
      ∀ x ∈ A, HasLocalOrientationClass o x c ∨ HasLocalOrientationClass (-o) x c := by
  refine forall₂_congr fun x hx => ?_
  rw [← bijective_toSpanSingleton_relClass_iff o (hc.mono (singleton_subset_iff.2 hx)),
    ← map_pairRestrict_relClass (compl_subset_compl.2 (singleton_subset_iff.2 hx))
      (isRelativeCycle_compl_iff.2 hc)]

/-- The points where a chain has the local orientation class form an open set. -/
theorem isOpen_setOf_hasLocalOrientationClass (o : Port.ManifoldOrientation (𝓡 (m + 1)) M)
    (c : Port.singularChains M (m + 1)) : IsOpen {x | HasLocalOrientationClass o x c} := by
  refine isOpen_iff_mem_nhds.2 fun x (hx : HasLocalOrientationClass o x c) => ?_
  obtain ⟨W, hW, -, g, -, hg⟩ := exists_hasLocalClassesOn_nhds o x
  obtain ⟨a, ha⟩ := hx.isNullAway_sub BoundarylessManifold.isInteriorPoint
    (hg x (mem_of_mem_nhds hW))
  obtain ⟨C, hC, hxC, haC⟩ := exists_isCompact_chainsWithin ha
  filter_upwards [hW, hC.isClosed.isOpen_compl.mem_nhds fun h => hxC h rfl] with y hyW hyC
  exact (hg y hyW).congr ⟨a, chainsWithin_mono
    (subset_compl_singleton_iff.2 hyC) haC⟩

/-- A chain has at a point the local class of at most one of two opposite orientations. -/
theorem not_hasLocalOrientationClass_neg (h : HasLocalOrientationClass o x c) :
    ¬ HasLocalOrientationClass (-o) x c := fun h' => by
  have h1 := h'.neg
  rw [neg_neg] at h1
  have h2 := h.isNullAway_sub BoundarylessManifold.isInteriorPoint h1
  rw [sub_neg_eq_add, ← two_zsmul] at h2
  exact two_ne_zero (eq_zero_of_isNullAway_zsmul h h2)

/-- The class of a chain whose boundary misses a connected set `A` is a fundamental class at `A`
exactly if the chain has the local classes of the orientation at all points of `A`, or those of the
opposite orientation. -/
theorem isFundamentalClassAt_relClass_iff_of_isPreconnected
    (o : Port.ManifoldOrientation (𝓡 (m + 1)) M) (hA : IsPreconnected A) (hc : IsCycleAway A c) :
    TopCat.IsFundamentalClassAt ℤ (TopCat.of M) (m + 1) A (relClass Aᶜ (m + 1) c) ↔
      HasLocalClassesOn o A c ∨ HasLocalClassesOn (-o) A c := by
  rw [isFundamentalClassAt_relClass_iff o hc]
  refine ⟨fun h => ?_, fun h x hx => h.imp (fun h => h.2 x hx) fun h => h.2 x hx⟩
  exact (hA.subset_or_subset (isOpen_setOf_hasLocalOrientationClass o c)
    (isOpen_setOf_hasLocalOrientationClass (-o) c)
    (disjoint_left.2 fun _ => not_hasLocalOrientationClass_neg) h).imp (fun h => ⟨hc, h⟩)
      fun h => ⟨hc, h⟩

/-- At a connected set `A` the official fundamental classes are exactly the classes of the chains
with the local classes of the orientation along `A` and of those with the local classes of the
opposite orientation. -/
theorem isFundamentalClassAt_iff_exists (o : Port.ManifoldOrientation (𝓡 (m + 1)) M)
    (hA : IsPreconnected A) (z : (TopCat.relativeSingularHomologyFunctor ℤ ((m + 1 : ℕ) : ℤ)).obj
      (TopCat.pair (TopCat.of M) Aᶜ)) :
    TopCat.IsFundamentalClassAt ℤ (TopCat.of M) (m + 1) A z ↔
      ∃ c, (HasLocalClassesOn o A c ∨ HasLocalClassesOn (-o) A c) ∧ relClass Aᶜ (m + 1) c = z := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := exists_relClass z
    exact ⟨c, (isFundamentalClassAt_relClass_iff_of_isPreconnected o hA
      (isRelativeCycle_compl_iff.1 hc)).1 h, rfl⟩
  · rintro ⟨c, h, rfl⟩
    exact (isFundamentalClassAt_relClass_iff_of_isPreconnected o hA
      (h.elim (fun h => h.1) fun h => h.1)).2 h

end Published2.Links.LocalClasses

end
