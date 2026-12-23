/-
The fibre classes of the groups of closed Seifert fibred manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.ClosedSeifert
import Canon.Lemmas.GroupTheory.SurfaceCommuting
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.LatticeExtension

/-!
# Closed Seifert fibred manifolds have one fibre class

The fundamental group of a closed Seifert fibred manifold maps to the group of the base with the
powers of the fibre for kernel, and the group of the base contains the group of an orientable
surface with finite index.  When this surface is a sphere or a torus, the group of the manifold lies
over a lattice of rank at most two; otherwise elements of the group of the surface that conjugate
powers of one element commute with it and have a common power with it.  In both cases the class of
the fibre is the only possible fibre class.

## Main results

* `UniversalPairing.commute_of_conj_zpow_surfaceGroup`: conjugate powers in surface groups.
* `UniversalPairing.IsFibreClass.eq_mk_of_seifertGroup`: Seifert groups.
* `UniversalPairing.subsingleton_fibreClass_of_seifertFibration`: closed Seifert fibred manifolds.
-/

open Function Subgroup MulAction NormalSurfaces.SeifertClass
open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement Manifold

namespace UniversalPairing

variable {m : ℕ}

/-- Surface groups have unique roots. -/
theorem isMulTorsionFree_surfaceGroup : IsMulTorsionFree (PresentedGroup {orientableWord m}) :=
  Canon.isMulTorsionFree_of_residuallyFree fun _ hw =>
    Canon.SurfaceWord.exists_hom_freeGroup_orientableWord m hw

/-- The groups of the sphere and of the torus are commutative. -/
theorem isMulCommutative_surfaceGroup (hm : m ≤ 1) :
    IsMulCommutative (PresentedGroup {orientableWord m}) := by
  have h : ∀ x y : Fin m × Fin 2, Commute (PresentedGroup.of x : PresentedGroup {orientableWord m})
      (PresentedGroup.of y) := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain rfl : m = 1 := by have := i.isLt; omega
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h1 : Commute (PresentedGroup.of (0, 0) : PresentedGroup {orientableWord 1})
        (PresentedGroup.of (0, 1)) := by
      refine commutatorElement_eq_one_iff_commute.1 (Eq.trans ?_
        (PresentedGroup.one_of_mem (Set.mem_singleton (orientableWord 1))))
      rw [PresentedGroup.of, PresentedGroup.of, ← map_commutatorElement]
      exact congrArg _ (by simp [orientableWord])
    fin_cases a <;> fin_cases b
    exacts [Commute.refl _, h1, h1.symm, Commute.refl _]
  have h1 := Subgroup.isMulCommutative_closure (k := Set.range (PresentedGroup.of :
    Fin m × Fin 2 → PresentedGroup {orientableWord m})) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact h x y)
  rw [PresentedGroup.closure_range_of] at h1
  exact ⟨⟨fun x y => congrArg Subtype.val (h1.is_comm.comm ⟨x, trivial⟩ ⟨y, trivial⟩)⟩⟩

/-- Over a surface of higher genus commuting elements have a common power. -/
theorem exists_zpow_eq_surfaceGroup (hm : 2 ≤ m) {x u : PresentedGroup {orientableWord m}}
    (hu : u ≠ 1) (h : Commute x u) : ∃ i : ℤ, i ≠ 0 ∧ ∃ j : ℤ, x ^ i = u ^ j := by
  have := isMulTorsionFree_surfaceGroup (m := m)
  obtain ⟨i, j, hij, e⟩ := SurfaceDegree.exists_zpow_mul_zpow_eq_one
    (PresentedGroup.mk {orientableWord m}) hm (PresentedGroup.mk_surjective _)
    (QuotientGroup.ker_mk' _) h
  refine ⟨i, fun hi => ?_, -j, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left e⟩
  subst hi
  rw [zpow_zero, one_mul, IsMulTorsionFree.zpow_eq_one_iff_right hu] at e
  simp [e] at hij

/-- An element that conjugates two powers of another element commutes with it. -/
theorem commute_of_conj_zpow_surfaceGroup {x u : PresentedGroup {orientableWord m}} {i j : ℤ}
    (hi : i ≠ 0) (h : x * u ^ i * x⁻¹ = u ^ j) : Commute x u := by
  have := isMulTorsionFree_surfaceGroup (m := m)
  by_contra hxu
  have hinj := Canon.noncommutingPairsFree_of_residuallyFree
    Canon.noncommutingPairsFree_of_isFreeGroup
    (fun _ hw => Canon.SurfaceWord.exists_hom_freeGroup_orientableWord m hw) x u hxu
  have h1 := hinj (a₁ := .of 0 * .of 1 ^ i * (.of 0)⁻¹) (a₂ := .of 1 ^ j) (by simpa using h)
  have h2 := congrArg (FreeGroup.lift ![1, Multiplicative.ofAdd (1 : ℤ)]) h1
  obtain rfl : i = j := by simpa using congrArg Multiplicative.toAdd h2
  rw [← conj_zpow] at h
  exact hxu (mul_inv_eq_iff_eq_mul.1 (zpow_left_injective hi h))

open scoped IsMulCommutative in
/-- The groups of the sphere and of the torus have rank at most two. -/
theorem exists_zpow_eq_mul_surfaceGroup (hm : m ≤ 1) (x y : PresentedGroup {orientableWord m})
    {u : PresentedGroup {orientableWord m}} (hu : u ≠ 1) :
    ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0) ∧ x ^ i = y ^ j * u ^ k := by
  have := isMulCommutative_surfaceGroup hm
  have := isMulTorsionFree_surfaceGroup (m := m)
  obtain ⟨E⟩ := Canon.SurfaceWord.nonempty_addEquiv_abelianization_orientableWord m
  let F : Additive (PresentedGroup {orientableWord m}) ≃+ (Fin m × Fin 2 → ℤ) :=
    (Abelianization.equivOfComm.toAdditive).trans E
  have h : ¬ LinearIndependent ℤ ![F (.ofMul x), F (.ofMul y), F (.ofMul u)] := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.1 h
  simp only [Fin.sum_univ_three] at hg
  have h1 : x ^ g 0 * y ^ g 1 * u ^ g 2 = 1 := Additive.ofMul.injective (F.injective (by
    simpa using hg))
  refine ⟨g 0, - g 1, - g 2, ?_, ?_⟩
  · by_contra! h0
    obtain ⟨h0, h2⟩ := h0
    rw [neg_eq_zero] at h2
    rw [h0, h2, zpow_zero, zpow_zero, one_mul, one_mul,
      IsMulTorsionFree.zpow_eq_one_iff_right hu] at h1
    obtain ⟨i, hi⟩ := hne
    fin_cases i <;> simp_all
  · rw [zpow_neg, zpow_neg, ← mul_inv, ← mul_inv_eq_one, inv_inv, ← mul_assoc, h1]

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- **Fibre classes of Seifert groups.** -/
theorem IsFibreClass.eq_mk_of_seifertGroup
    (htf : ∀ x : SeifertGroup ε g α β b, IsOfFinOrder x → x = 1)
    (H : Subgroup (OrbifoldGroup ε g α)) [H.FiniteIndex] (hsign : ∀ q ∈ H, orbifoldSign ε g α q = 1)
    (e : H ≃* PresentedGroup {orientableWord m}) {c : PowerClass (SeifertGroup ε g α β b)}
    (hc : IsFibreClass c) : c = .mk (PresentedGroup.of none) := by
  set τ := toOrbifold ε g α β b
  have hker : ∀ x, τ x = 1 → x ∈ zpowers (PresentedGroup.of none : SeifertGroup ε g α β b) :=
    fun x hx => ker_toOrbifold.le hx
  have hnorm : ∀ x : SeifertGroup ε g α β b,
      x * PresentedGroup.of none * x⁻¹ = PresentedGroup.of none ∨
        x * PresentedGroup.of none * x⁻¹ = (PresentedGroup.of none)⁻¹ := fun x => by
    rw [conj_fibre]
    rcases Int.units_eq_one_or (orbifoldSign ε g α (τ x)) with h | h
    · exact .inl (by rw [h]; simp)
    · exact .inr (by rw [h]; simp)
  let N : Subgroup (OrbifoldGroup ε g α) := H.normalCore
  let ι : N →* PresentedGroup {orientableWord m} := e.toMonoidHom.comp (inclusion H.normalCore_le)
  have hι : Injective ι := e.injective.comp (inclusion_injective _)
  have := isMulTorsionFree_surfaceGroup (m := m)
  have : IsMulTorsionFree N := hι.isMulTorsionFree ι
  rcases le_or_gt m 1 with hm | hm
  · have := isMulCommutative_surfaceGroup hm
    have : IsMulCommutative N := ⟨⟨fun x y => hι (by rw [map_mul, map_mul, mul_comm'])⟩⟩
    refine hc.eq_mk_of_lattice htf τ hker hnorm (N := N) fun x y u hu => ?_
    obtain ⟨i, j, k, hij, h⟩ := exists_zpow_eq_mul_surfaceGroup hm (ι x) (ι y)
      ((map_ne_one_iff ι hι).2 hu)
    exact ⟨i, j, k, hij, hι (by simpa using h)⟩
  · by_contra hne
    have : (N.comap τ).FiniteIndex := ⟨by
      rw [index_comap_of_surjective _ toOrbifold_surjective]
      exact FiniteIndex.index_ne_zero⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hc.isLarge.exists_not_commute
    refine hab (commute_sq_of_mem_stabilizer htf (ι.comp (τ.subgroupComap N))
      (fun x hx => hker x (congrArg Subtype.val ((map_eq_one_iff ι hι).1 hx))) (fun x hx => ?_)
      hnorm (fun x u hu i j hi _ h => exists_zpow_eq_surfaceGroup hm hu
        (commute_of_conj_zpow_surfaceGroup hi h)) (fun x y i hi h => ?_) hc.ne_one hne ha hb)
    · have h := conj_fibre x
      rw [hsign _ (H.normalCore_le hx), Units.val_one, zpow_one] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    · have h1 : (y * x * y⁻¹) ^ i = x ^ i := by rw [conj_zpow, ← h.eq, mul_inv_cancel_right]
      exact (mul_inv_eq_iff_eq_mul.1 (zpow_left_injective hi h1)).symm

/-- Over a cyclic subgroup of finite index there is only one power class besides that of `1`. -/
theorem PowerClass.eq_mk_of_finiteIndex {G : Type*} [Group G] {t : G} [(zpowers t).FiniteIndex]
    {c : PowerClass G} (hc : c ≠ .mk 1) : c = .mk t := by
  obtain ⟨h, rfl⟩ := mk_surjective c
  obtain ⟨n, hn, -, l, hl⟩ :=
    (zpowers t).exists_pow_mem_of_index_ne_zero FiniteIndex.index_ne_zero h
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mk_eq_mk.2 ⟨n, l, hn', fun h0 => hc (mk_eq_mk_one.2 ⟨n, hn', ?_⟩), ?_⟩
  · rw [zpow_natCast, ← hl, h0]
    exact zpow_zero t
  · rw [zpow_natCast]
    exact hl.symm

/-- **The group of a closed Seifert fibred manifold has at most one fibre class.** -/
theorem subsingleton_fibreClass_of_seifertFibration {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CompactSpace M]
    [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M) (S : Manifold3.SeifertFibration M)
    (x : M) (htf : ∀ g : FundamentalGroup M x, IsOfFinOrder g → g = 1) :
    Subsingleton (FibreClass (FundamentalGroup M x)) := by
  have := S.t2Space
  obtain ⟨o⟩ := hor
  obtain ⟨I, ⟨hnorm, hinv⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨r, α, β, hpairs, ⟨P⟩⟩ := exists_markedPresentation hinv
  have htwo := two_le_of_pairs hnorm hpairs
  have hcross := genus_ne_zero_of_hasInvariants hinv
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := P.presentation.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (P.basePoint : M) x))
  suffices h : ∀ c : PowerClass (SeifertGroup I.orientableBase I.genus α β I.b), IsFibreClass c →
      c = .mk (PresentedGroup.of none) from
    ⟨fun c d => Subtype.ext (PowerClass.map_injective (f := e.symm.toMonoidHom) e.symm.injective
      ((h _ ((isFibreClass_map_equiv_iff e.symm).2 c.2)).trans
        (h _ ((isFibreClass_map_equiv_iff e.symm).2 d.2)).symm))⟩
  intro c hc
  rcases finite_or_exists_not_isOfFinOrder_orbifold htwo hcross with hfin | ⟨q, hq⟩
  · have : (zpowers (PresentedGroup.of none :
        SeifertGroup I.orientableBase I.genus α β I.b)).FiniteIndex := by
      rw [← ker_toOrbifold]
      exact ⟨by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 toOrbifold_surjective, card_top]
        exact Nat.card_pos.ne'⟩
    exact PowerClass.eq_mk_of_finiteIndex hc.ne_one
  have : Infinite (OrbifoldGroup I.orientableBase I.genus α) :=
    not_finite_iff_infinite.1 fun _ => hq (isOfFinOrder_of_finite q)
  have hsphere : I.orientableBase = true → I.genus = 0 → 3 ≤ r := by
    intro h1 h2
    by_contra hr
    have : Finite (OrbifoldGroup I.orientableBase I.genus α) := by
      rw [h1, h2]
      exact finite_orbifold_sphere htwo (by omega) fun h => absurd h (by omega)
    exact not_finite (OrbifoldGroup I.orientableBase I.genus α)
  have hord := orderOf_orbifold_cone htwo hcross hsphere
  have hα : ∀ i, α i ≠ 0 := fun i => by have := htwo i; omega
  obtain ⟨Γ, -, hΓ, hΓtf, hsign⟩ := exists_torsionFree_finiteIndex htwo hcross hsphere
  obtain ⟨C, -⟩ := exists_fibreCover P hα hord
  obtain ⟨H, hH, hHi, m, ⟨f⟩⟩ := C.exists_finiteIndex_mulEquiv_orientableWord Γ hΓtf
  exact hc.eq_mk_of_seifertGroup (fun g hg => e.injective
    ((htf _ (e.toMonoidHom.isOfFinOrder hg)).trans (map_one e).symm)) H
    (fun q hq => hsign q (hH hq)) f

end UniversalPairing
