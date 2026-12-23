/-
Linking numbers at the two ends of a slab, from disjoint chains in the slab.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex
import Canon.Lemmas.Knot.Blanchfield.SpaceIndex
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Disjoint chains in a slab and linking numbers at its ends

Let two disjoint 2-chains `A`, `B` of `E × ℝ`, `E` a normed space over the 3-sphere, lie in the
slab `E × [0, 1]` and have the boundaries `a₁ × 1 - a₀ × 0` and `b₁ × 1 - b₀ × 0`.  Then the
intersection number of `a₀` with a filling of `b₀` in `E` is that of `a₁` with a filling of `b₁`.

The product `A × B` misses the diagonal of `(E × ℝ)²`, which is covered, off the diagonal, by the
pairs with different spatial parts or the first height above the second, and by those with
different spatial parts or the first height below the second.  Cutting the product into small
simplices turns its boundary into a chain of pairs with different spatial parts whose boundary
is the difference of `a₀ × b₀` and `a₁ × b₁`.

## Main results

* `Knot.exists_boundary_eq_edgeEdge_sub_of_slab`: the chain in `E × E` off the diagonal.
* `Knot.crossingIndex_eq_of_slab`: the equality of the intersection numbers.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology SingularSubdivision

noncomputable section

namespace AlgebraicTopology

/-- In a normed space every 3-cycle bounds: the space contracts to a point and the constant
3-simplex bounds the constant 4-simplex. -/
theorem exists_boundary_eq_of_normedSpace_three {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {γ : singularChain V 3} (hγ : singularChainBoundary V 3 γ = 0) :
    ∃ Γ : singularChain V 4, singularChainBoundary V 4 Γ = γ := by
  let H : (ContinuousMap.const V (0 : V)).Homotopy (ContinuousMap.id V) :=
    { toFun := fun p => (p.1 : ℝ) • p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H γ hγ
  obtain ⟨m, hm⟩ := exists_singularChainPush_const_eq (0 : V) 3 γ
  have hid : singularChainPush 3 (ContinuousMap.id V) γ = γ := by
    rw [singularChainPush, Finsupp.lmapDomain_apply, show singularSimplexMap 3
      (ContinuousMap.id V) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  change singularChainBoundary V 4 w = singularChainPush 3 (ContinuousMap.id V) γ -
    singularChainPush 3 (ContinuousMap.const V 0) γ at hw
  rw [hid, hm] at hw
  refine ⟨w + Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ (0 : V))) m, ?_⟩
  have hc : singularChainBoundary V 4
      (Finsupp.single (SingularSimplex.ofMap
        (ContinuousMap.const (stdSimplex ℝ (Fin 5)) (0 : V))) m) =
      Finsupp.single (SingularSimplex.ofMap
        (ContinuousMap.const (stdSimplex ℝ (Fin 4)) (0 : V))) m := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_five]
    have hδ : ∀ i : Fin 5, (TopCat.toSSet.obj (TopCat.of V)).δ i
        (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 5)) (0 : V))) =
        SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 4)) (0 : V)) :=
      fun i => rfl
    simp only [hδ]
    norm_num
  rw [map_add, hw, hc, sub_add_cancel]

/-- **Cutting along a cover by two open sets.**  A chain carried by a closed set `K` covered by
the open sets `U`, `V`, whose boundary is a sum of a chain of `K ∩ U` and a chain of `K ∩ V`,
shows that the boundary of the first summand bounds in `U ∩ V`. -/
theorem exists_boundary_eq_of_split {Z : Type} [TopologicalSpace Z] {K U V : Set Z}
    (hK : IsClosed K) (hU : IsOpen U) (hV : IsOpen V) (hcover : K ⊆ U ∪ V)
    {T : singularChain Z 4} {Wp Wm : singularChain Z 3}
    (hT : T ∈ singularChainsIn Z K 4)
    (hWp : Wp ∈ singularChainsIn Z (K ∩ U) 3) (hWm : Wm ∈ singularChainsIn Z (K ∩ V) 3)
    (hd : singularChainBoundary Z 4 T = Wp + Wm) :
    ∃ R ∈ singularChainsIn Z (U ∩ V) 3,
      singularChainBoundary Z 3 R = singularChainBoundary Z 3 Wp := by
  classical
  set 𝒰 : Set (Set Z) := {U, V, Kᶜ} with h𝒰d
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ K
    · rcases hcover hz with h | h
      · exact mem_biUnion (Or.inl rfl) (by rwa [hU.interior_eq])
      · exact mem_biUnion (Or.inr (Or.inl rfl)) (by rwa [hV.interior_eq])
    · exact mem_biUnion (Or.inr (Or.inr rfl)) (by rwa [hK.isOpen_compl.interior_eq])
  set D := fun k => singHop (X := TopCat.of Z) 𝒰 k
  set b : singularChain Z 4 := singularChainBoundary Z 5 (D 4 T) with hb
  set v : singularChain Z 4 := D 3 (singularChainBoundary Z 4 T) with hv
  set T' := T - b - v with hT'
  have mDp : D 3 Wp ∈ singularChainsIn Z (K ∩ U) 4 := singHop_mem_singularChainsIn 𝒰 hWp
  have mDm : D 3 Wm ∈ singularChainsIn Z (K ∩ V) 4 := singHop_mem_singularChainsIn 𝒰 hWm
  have hv' : v = D 3 Wp + D 3 Wm := by rw [hv, hd]; exact map_add _ _ _
  have mb : b ∈ singularChainsIn Z K 4 := by
    have h1 : D 4 T ∈ singularChainsIn Z K 5 := singHop_mem_singularChainsIn 𝒰 hT
    exact singularChainBoundary_mem_singularChainsIn (n := 5) h1
  have mv : v ∈ singularChainsIn Z K 4 := by
    rw [hv']
    exact Submodule.add_mem _ (singularChainsIn_mono inter_subset_left _ mDp)
      (singularChainsIn_mono inter_subset_left _ mDm)
  have mT' : T' ∈ singularChainsIn Z K 4 := (singularChainsIn Z K 4).sub_mem
    ((singularChainsIn Z K 4).sub_mem hT mb) mv
  set Qp := T'.filter fun σ => ∀ t, SingularSimplex.toMap σ t ∈ U with hQp
  set Qm := T'.filter fun σ => ¬ ∀ t, SingularSimplex.toMap σ t ∈ U with hQm
  have hsum : Qp + Qm = T' := Finsupp.filter_add_filter_not _ _
  have mQp : Qp ∈ singularChainsIn Z (K ∩ U) 4 := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    rw [hQp, Finsupp.support_filter, Finset.mem_filter] at hσ
    exact ⟨(mem_singularChainsIn_iff _).1 mT' σ hσ.1 t, hσ.2 t⟩
  have mQm : Qm ∈ singularChainsIn Z (K ∩ V) 4 := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    rw [hQm, Finsupp.support_filter, Finset.mem_filter] at hσ
    refine ⟨(mem_singularChainsIn_iff _).1 mT' σ hσ.1 t, ?_⟩
    obtain ⟨S, hS, hσS⟩ := exists_mem_of_mem_support_sub_singHop (n := 3) h𝒰 (c := T) (b := b)
      (v := v) rfl rfl hσ.1
    rcases hS with rfl | rfl | rfl
    · exact absurd hσS hσ.2
    · exact hσS t
    · exact absurd ((mem_singularChainsIn_iff _).1 mT' σ hσ.1 t) (hσS t)
  set R := Wp - singularChainBoundary Z 4 (D 3 Wp) - singularChainBoundary Z 4 Qp
    with hR
  have hR' : R = singularChainBoundary Z 4 Qm -
      (Wm - singularChainBoundary Z 4 (D 3 Wm)) := by
    have h1 : singularChainBoundary Z 4 Qp + singularChainBoundary Z 4 Qm =
        Wp + Wm - (singularChainBoundary Z 4 (D 3 Wp) +
          singularChainBoundary Z 4 (D 3 Wm)) := by
      rw [← map_add, hsum, hT', map_sub, map_sub, hd, hb,
        singularChainBoundary_singularChainBoundary_succ, sub_zero, hv', map_add]
    rw [hR, eq_sub_of_add_eq' h1]
    abel
  have mR₁ : R ∈ singularChainsIn Z (K ∩ U) 3 :=
    (singularChainsIn Z (K ∩ U) 3).sub_mem ((singularChainsIn Z (K ∩ U) 3).sub_mem hWp
      (singularChainBoundary_mem_singularChainsIn (n := 4) mDp))
      (singularChainBoundary_mem_singularChainsIn (n := 4) mQp)
  have mR₂ : R ∈ singularChainsIn Z (K ∩ V) 3 := by
    rw [hR']
    exact (singularChainsIn Z (K ∩ V) 3).sub_mem
      (singularChainBoundary_mem_singularChainsIn (n := 4) mQm)
      ((singularChainsIn Z (K ∩ V) 3).sub_mem hWm
        (singularChainBoundary_mem_singularChainsIn (n := 4) mDm))
  refine ⟨R, (mem_singularChainsIn_iff _).2 fun σ hσ t =>
    ⟨((mem_singularChainsIn_iff _).1 mR₁ σ hσ t).2,
      ((mem_singularChainsIn_iff _).1 mR₂ σ hσ t).2⟩, ?_⟩
  rw [hR, map_sub, map_sub, singularChainBoundary_singularChainBoundary_succ,
    singularChainBoundary_singularChainBoundary_succ, sub_zero, sub_zero]

/-- Two chains whose boundaries miss the zero set of a chart and differ, up to a chain missing the
zero set, by a boundary have the same index. -/
theorem ZeroSetChart.chainIndex_eq_of_boundary_eq_sub {X : Type} [TopologicalSpace X]
    (c : ZeroSetChart X (Fin 3 → ℝ)) {P₀ P₁ Q : singularChain X 3} {Γ : singularChain X 4}
    (h₀ : singularChainBoundary X 3 P₀ ∈ singularChainsIn X c.zeroSetᶜ 2)
    (h₁ : singularChainBoundary X 3 P₁ ∈ singularChainsIn X c.zeroSetᶜ 2)
    (hQ : Q ∈ singularChainsIn X c.zeroSetᶜ 3)
    (hΓ : singularChainBoundary X 4 Γ = P₁ - P₀ - Q) : c.chainIndex P₀ = c.chainIndex P₁ := by
  have h := c.chainIndex_boundary Γ
  have hQs : -Q ∈ singularChainsIn X c.zeroSetᶜ 3 := Submodule.neg_mem _ hQ
  have h₀' : singularChainBoundary X 3 ((-1 : ℤ) • P₀) ∈ singularChainsIn X c.zeroSetᶜ 2 := by
    rw [map_zsmul]; exact Submodule.smul_mem _ _ h₀
  have h₁₀ : singularChainBoundary X 3 (P₁ + (-1 : ℤ) • P₀) ∈ singularChainsIn X c.zeroSetᶜ 2 := by
    rw [map_add]; exact Submodule.add_mem _ h₁ h₀'
  have he : singularChainBoundary X 4 Γ = P₁ + (-1 : ℤ) • P₀ + -Q := by
    rw [hΓ, neg_one_zsmul, sub_eq_add_neg, sub_eq_add_neg]
  have hidx : c.chainIndex (P₁ + (-1 : ℤ) • P₀ + -Q) = 0 := (congrArg c.chainIndex he.symm).trans h
  have e₁ := c.chainIndex_add h₁₀ (singularChainBoundary_mem_singularChainsIn (n := 3) hQs)
  have e₂ := c.chainIndex_add h₁ h₀'
  have e₃ := c.chainIndex_zsmul h₀ (-1)
  have e₄ := c.chainIndex_eq_zero_of_mem hQs
  linarith

end AlgebraicTopology

namespace Knot

/-- The horizontal embedding of `E` in `E × ℝ` at the height `c`. -/
def atHeight (E : Type) [TopologicalSpace E] (c : ℝ) : C(E, E × ℝ) :=
  ⟨fun x => (x, c), by fun_prop⟩

variable {E : Type} [TopologicalSpace E] [T2Space E]

/-- The pairs of points of `E × ℝ` with different spatial parts or the first above the second. -/
def pairsAbove (E : Type) : Set ((E × ℝ) × (E × ℝ)) := {z | z.1.1 ≠ z.2.1 ∨ z.2.2 < z.1.2}

/-- The pairs of points of `E × ℝ` with different spatial parts or the first below the second. -/
def pairsBelow (E : Type) : Set ((E × ℝ) × (E × ℝ)) := {z | z.1.1 ≠ z.2.1 ∨ z.1.2 < z.2.2}

/-- The pairs with the first above the second form an open set. -/
theorem isOpen_pairsAbove : IsOpen (pairsAbove E) := by
  show IsOpen (({z | z.1.1 ≠ z.2.1} : Set ((E × ℝ) × (E × ℝ))) ∪ {z | z.2.2 < z.1.2})
  refine IsOpen.union (isOpen_ne_fun ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop

/-- The pairs with the first below the second form an open set. -/
theorem isOpen_pairsBelow : IsOpen (pairsBelow E) := by
  show IsOpen (({z | z.1.1 ≠ z.2.1} : Set ((E × ℝ) × (E × ℝ))) ∪ {z | z.1.2 < z.2.2})
  refine IsOpen.union (isOpen_ne_fun ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop

omit [TopologicalSpace E] [T2Space E] in
/-- A pair of different points is above or below. -/
theorem mem_pairsAbove_or_mem_pairsBelow {z : (E × ℝ) × (E × ℝ)} (h : z.1 ≠ z.2) :
    z ∈ pairsAbove E ∨ z ∈ pairsBelow E := by
  by_cases hx : z.1.1 = z.2.1
  · rcases lt_trichotomy z.1.2 z.2.2 with h' | h' | h'
    · exact Or.inr (Or.inr h')
    · exact absurd (Prod.ext hx h') h
    · exact Or.inl (Or.inr h')
  · exact Or.inl (Or.inl hx)

omit [TopologicalSpace E] [T2Space E] in
/-- A pair both above and below has different spatial parts. -/
theorem ne_of_mem_pairsAbove_of_mem_pairsBelow {z : (E × ℝ) × (E × ℝ)}
    (h : z ∈ pairsAbove E) (h' : z ∈ pairsBelow E) : z.1.1 ≠ z.2.1 :=
  h.elim id fun h1 => h'.elim id fun h2 => absurd h1 h2.not_gt

/-- **Disjoint chains of a slab.**  If disjoint 2-chains of `E × [0, 1]` are bounded by
`a₁ × 1 - a₀ × 0` and `b₁ × 1 - b₀ × 0`, then `a₀ × b₀ - a₁ × b₁` bounds in `E × E` off the
diagonal. -/
theorem exists_boundary_eq_edgeEdge_sub_of_slab {A B : singularChain (E × ℝ) 2}
    {a₀ a₁ b₀ b₁ : singularChain E 1} {SA SB : Set (E × ℝ)} (hSA : IsClosed SA)
    (hSB : IsClosed SB) (hdisj : Disjoint SA SB)
    (hSA01 : ∀ p ∈ SA, p.2 ∈ Icc (0 : ℝ) 1) (hSB01 : ∀ p ∈ SB, p.2 ∈ Icc (0 : ℝ) 1)
    (hA : A ∈ singularChainsIn (E × ℝ) SA 2) (hB : B ∈ singularChainsIn (E × ℝ) SB 2)
    (ha₀ : a₀ ∈ singularChainsIn E (atHeight E 0 ⁻¹' SA) 1)
    (ha₁ : a₁ ∈ singularChainsIn E (atHeight E 1 ⁻¹' SA) 1)
    (hb₀ : b₀ ∈ singularChainsIn E (atHeight E 0 ⁻¹' SB) 1)
    (hb₁ : b₁ ∈ singularChainsIn E (atHeight E 1 ⁻¹' SB) 1)
    (hda₀ : singularChainBoundary E 1 a₀ = 0) (hda₁ : singularChainBoundary E 1 a₁ = 0)
    (hdb₀ : singularChainBoundary E 1 b₀ = 0) (hdb₁ : singularChainBoundary E 1 b₁ = 0)
    (hdA : singularChainBoundary (E × ℝ) 2 A =
      singularChainPush 1 (atHeight E 1) a₁ - singularChainPush 1 (atHeight E 0) a₀)
    (hdB : singularChainBoundary (E × ℝ) 2 B =
      singularChainPush 1 (atHeight E 1) b₁ - singularChainPush 1 (atHeight E 0) b₀) :
    ∃ Q ∈ singularChainsIn (E × E) (diagonal E)ᶜ 3,
      singularChainBoundary (E × E) 3 Q = edgeEdge a₀ b₀ - edgeEdge a₁ b₁ := by
  classical
  set J₀ := atHeight E 0 with hJ₀
  set J₁ := atHeight E 1 with hJ₁
  set A₀ := singularChainPush 1 J₀ a₀ with hA₀
  set A₁ := singularChainPush 1 J₁ a₁ with hA₁
  set B₀ := singularChainPush 1 J₀ b₀ with hB₀
  set B₁ := singularChainPush 1 J₁ b₁ with hB₁
  have hz : ∀ (c : ℝ) {a : singularChain E 1}, singularChainBoundary E 1 a = 0 →
      singularChainBoundary (E × ℝ) 1 (singularChainPush 1 (atHeight E c) a) = 0 := by
    intro c a ha
    rw [singularChainBoundary_singularChainPush, ha, map_zero]
  have dA₀ : singularChainBoundary (E × ℝ) 1 A₀ = 0 := hz 0 hda₀
  have dA₁ : singularChainBoundary (E × ℝ) 1 A₁ = 0 := hz 1 hda₁
  have dB₀ : singularChainBoundary (E × ℝ) 1 B₀ = 0 := hz 0 hdb₀
  have dB₁ : singularChainBoundary (E × ℝ) 1 B₁ = 0 := hz 1 hdb₁
  -- the product and the two halves of its boundary
  set K : Set ((E × ℝ) × (E × ℝ)) := SA ×ˢ SB with hK
  have hKc : IsClosed K := hSA.prod hSB
  have hKne : ∀ z ∈ K, z.1 ≠ z.2 := fun z hz h =>
    disjoint_left.1 hdisj hz.1 (by rw [h]; exact hz.2)
  set T := triangleTriangle A B with hT
  set Wp := edgeTriangle A₁ B - triangleEdge A B₀ with hWp
  set Wm := triangleEdge A B₁ - edgeTriangle A₀ B with hWm
  have hdT : singularChainBoundary _ 4 T = Wp + Wm := by
    rw [hT, singularChainBoundary_triangleTriangle, hdA, hdB, map_sub, LinearMap.sub_apply,
      map_sub, hWp, hWm]
    abel
  -- where they lie
  have mem_push : ∀ (c : ℝ) {a : singularChain E 1} {S : Set (E × ℝ)},
      a ∈ singularChainsIn E (atHeight E c ⁻¹' S) 1 →
        singularChainPush 1 (atHeight E c) a ∈ singularChainsIn (E × ℝ) (S ∩ {p | p.2 = c}) 1 :=
    fun c a S ha => singularChainPush_mem_singularChainsIn 1 _
      (S := atHeight E c ⁻¹' S) (T := S ∩ {p | p.2 = c}) (fun x hx => ⟨hx, rfl⟩) ha
  have mA₀ := mem_push 0 ha₀
  have mA₁ := mem_push 1 ha₁
  have mB₀ := mem_push 0 hb₀
  have mB₁ := mem_push 1 hb₁
  have mem_prod : ∀ {p q k : ℕ}
      (Z : TupleComplex.Chain (SingularSubdivision.Splx p × SingularSubdivision.Splx q) (k + 1))
      {c : singularChain (E × ℝ) p} {d : singularChain (E × ℝ) q} {S S' : Set (E × ℝ)}
      {U : Set ((E × ℝ) × (E × ℝ))},
      c ∈ singularChainsIn _ S p → d ∈ singularChainsIn _ S' q →
      (∀ x ∈ S, ∀ y ∈ S', (x, y) ∈ U) → chainProduct Z c d ∈ singularChainsIn _ U k := by
    intro p q k Z c d S S' U hc hd h
    exact chainProduct_mem Z fun σ hσ τ hτ x y =>
      h _ ((mem_singularChainsIn_iff c).1 hc σ hσ x) _ ((mem_singularChainsIn_iff d).1 hd τ hτ y)
  have habove : ∀ {x y : E × ℝ}, x ∈ SA → y ∈ SB → y.2 ≤ x.2 → (x, y) ∈ K ∩ pairsAbove E := by
    intro x y hx hy hle
    refine ⟨⟨hx, hy⟩, ?_⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inr h
    · exact Or.inl fun h1 => hKne (x, y) ⟨hx, hy⟩ (Prod.ext h1 h.symm)
  have hbelow : ∀ {x y : E × ℝ}, x ∈ SA → y ∈ SB → x.2 ≤ y.2 → (x, y) ∈ K ∩ pairsBelow E := by
    intro x y hx hy hle
    refine ⟨⟨hx, hy⟩, ?_⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inr h
    · exact Or.inl fun h1 => hKne (x, y) ⟨hx, hy⟩ (Prod.ext h1 h)
  have mWp : Wp ∈ singularChainsIn _ (K ∩ pairsAbove E) 3 := by
    refine Submodule.sub_mem _ (mem_prod _ mA₁ hB fun x hx y hy => habove hx.1 hy ?_)
      (mem_prod _ hA mB₀ fun x hx y hy => habove hx hy.1 ?_)
    · rw [show x.2 = 1 from hx.2]; exact (hSB01 y hy).2
    · rw [show y.2 = 0 from hy.2]; exact (hSA01 x hx).1
  have mWm : Wm ∈ singularChainsIn _ (K ∩ pairsBelow E) 3 := by
    refine Submodule.sub_mem _ (mem_prod _ hA mB₁ fun x hx y hy => hbelow hx hy.1 ?_)
      (mem_prod _ mA₀ hB fun x hx y hy => hbelow hx.1 hy ?_)
    · rw [show y.2 = 1 from hy.2]; exact (hSA01 x hx).2
    · rw [show x.2 = 0 from hx.2]; exact (hSB01 y hy).1
  have mT : T ∈ singularChainsIn _ K 4 := mem_prod _ hA hB fun x hx y hy => ⟨hx, hy⟩
  obtain ⟨R, mR', hdR'⟩ := exists_boundary_eq_of_split hKc isOpen_pairsAbove isOpen_pairsBelow
    (fun z hz => mem_pairsAbove_or_mem_pairsBelow (hKne z hz)) mT mWp mWm hdT
  have mR : R ∈ singularChainsIn _ (Prod.map Prod.fst Prod.fst ⁻¹' (diagonal E)ᶜ) 3 :=
    singularChainsIn_mono (fun z hz => ne_of_mem_pairsAbove_of_mem_pairsBelow hz.1 hz.2) 3 mR'
  have hdR : singularChainBoundary _ 3 R = edgeEdge A₀ B₀ - edgeEdge A₁ B₁ := by
    rw [hdR', hWp, map_sub, singularChainBoundary_edgeTriangle, singularChainBoundary_triangleEdge,
      dA₁, dB₀, hdA, hdB]
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_sub, map_sub, LinearMap.sub_apply]
    abel
  -- forget the heights
  let fst' : C(E × ℝ, E) := ⟨Prod.fst, continuous_fst⟩
  refine ⟨singularChainPush 3 (fst'.prodMap fst') R,
    singularChainPush_mem_singularChainsIn 3 _ (fun z hz => hz) mR, ?_⟩
  have hback : ∀ (c : ℝ) (a : singularChain E 1),
      singularChainPush 1 fst' (singularChainPush 1 (atHeight E c) a) = a := by
    intro c a
    rw [← singularChainPush_comp, singularChainPush, Finsupp.lmapDomain_apply,
      show singularSimplexMap 1 (fst'.comp (atHeight E c)) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  have hnat : ∀ (α β : singularChain (E × ℝ) 1),
      singularChainPush 2 (fst'.prodMap fst') (edgeEdge α β) =
        edgeEdge (singularChainPush 1 fst' α) (singularChainPush 1 fst' β) :=
    fun α β => singularChainPush_chainProduct fst' fst' _ α β
  refine ((singularChainBoundary_singularChainPush 3 _ R).trans
    (congrArg (singularChainPush 2 (fst'.prodMap fst')) hdR)).trans ?_
  rw [map_sub, hnat, hnat, hA₀, hA₁, hB₀, hB₁, hJ₀, hJ₁, hback, hback, hback, hback]

section Index

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (ι : C(V, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hι : IsLocallyInjective ι)

/-- **Linking at the two ends of a slab.**  If disjoint 2-chains of the slab are bounded by
`a₁ × 1 - a₀ × 0` and `b₁ × 1 - b₀ × 0`, the intersection numbers of `a₀` with a filling of `b₀`
and of `a₁` with a filling of `b₁` agree. -/
theorem crossingIndex_eq_of_slab {A B : singularChain (V × ℝ) 2}
    {a₀ a₁ b₀ b₁ : singularChain V 1} {σ₀ σ₁ : singularChain V 2} {SA SB : Set (V × ℝ)}
    (hSA : IsClosed SA) (hSB : IsClosed SB) (hdisj : Disjoint SA SB)
    (hSA01 : ∀ p ∈ SA, p.2 ∈ Icc (0 : ℝ) 1) (hSB01 : ∀ p ∈ SB, p.2 ∈ Icc (0 : ℝ) 1)
    (hA : A ∈ singularChainsIn (V × ℝ) SA 2) (hB : B ∈ singularChainsIn (V × ℝ) SB 2)
    (ha₀ : a₀ ∈ singularChainsIn V (atHeight V 0 ⁻¹' SA) 1)
    (ha₁ : a₁ ∈ singularChainsIn V (atHeight V 1 ⁻¹' SA) 1)
    (hb₀ : b₀ ∈ singularChainsIn V (atHeight V 0 ⁻¹' SB) 1)
    (hb₁ : b₁ ∈ singularChainsIn V (atHeight V 1 ⁻¹' SB) 1)
    (hda₀ : singularChainBoundary V 1 a₀ = 0) (hda₁ : singularChainBoundary V 1 a₁ = 0)
    (hσ₀ : singularChainBoundary V 2 σ₀ = b₀) (hσ₁ : singularChainBoundary V 2 σ₁ = b₁)
    (hdA : singularChainBoundary (V × ℝ) 2 A =
      singularChainPush 1 (atHeight V 1) a₁ - singularChainPush 1 (atHeight V 0) a₀)
    (hdB : singularChainBoundary (V × ℝ) 2 B =
      singularChainPush 1 (atHeight V 1) b₁ - singularChainPush 1 (atHeight V 0) b₀) :
    crossingIndex ι hι a₀ σ₀ = crossingIndex ι hι a₁ σ₁ := by
  obtain ⟨Q, hQ, hdQ⟩ := exists_boundary_eq_edgeEdge_sub_of_slab hSA hSB hdisj hSA01 hSB01 hA hB
    ha₀ ha₁ hb₀ hb₁ hda₀ hda₁
    (by rw [← hσ₀]; exact singularChainBoundary_singularChainBoundary_succ 1 σ₀)
    (by rw [← hσ₁]; exact singularChainBoundary_singularChainBoundary_succ 1 σ₁) hdA hdB
  set C := crossingChart ι hι
  have hd₀ : ChainsDisjoint a₀ b₀ :=
    ChainsDisjoint.of_mem ha₀ hb₀ (hdisj.preimage _)
  have hd₁ : ChainsDisjoint a₁ b₁ :=
    ChainsDisjoint.of_mem ha₁ hb₁ (hdisj.preimage _)
  set P₀ := edgeTriangle a₀ σ₀
  set P₁ := edgeTriangle a₁ σ₁
  have hm₀ : singularChainBoundary (V × V) 3 P₀ ∈ singularChainsIn _ C.zeroSetᶜ 2 :=
    boundary_edgeTriangle_mem ι hι (by rw [hda₀]; exact ChainsDisjoint.zero_left)
      (by rw [hσ₀]; exact hd₀)
  have hm₁ : singularChainBoundary (V × V) 3 P₁ ∈ singularChainsIn _ C.zeroSetᶜ 2 :=
    boundary_edgeTriangle_mem ι hι (by rw [hda₁]; exact ChainsDisjoint.zero_left)
      (by rw [hσ₁]; exact hd₁)
  have hQ' : Q ∈ singularChainsIn (V × V) C.zeroSetᶜ 3 := by rwa [zeroSet_crossingChart]
  have hcyc : singularChainBoundary (V × V) 3 (P₁ - P₀ - Q) = 0 := by
    simp only [map_sub, P₀, P₁, singularChainBoundary_edgeTriangle,
      hda₀, hda₁, hσ₀, hσ₁, hdQ, map_zero, LinearMap.zero_apply, zero_sub]
    abel
  obtain ⟨Γ, hΓ⟩ := exists_boundary_eq_of_normedSpace_three hcyc
  exact C.chainIndex_eq_of_boundary_eq_sub hm₀ hm₁ hQ' hΓ

end Index

end Knot
