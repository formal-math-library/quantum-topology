/-
Cycles of the nilpotent quotients of a free group and labels of the edges of a space.
-/
import Canon.Lemmas.GroupHomology.SingularTwo
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.Lifting

/-!
# Cycles of nilpotent quotients and labels of edges

Let `s` choose an element of every coset of a group `F` modulo the term `F_n` of its lower central
series.  The products `s(g) s(h) s(gh)⁻¹` define a homomorphism from the second homology of
`F / F_n` to `F_n / F_{n+1}`, which does not depend on `s` (Stallings).  If `p : F → π = π₁(M)`
induces an isomorphism `F / F_n ≅ π / π_n`, then the image of a singular cycle of `M` in the
homology of `F / F_n` goes to the value of the homomorphism that is given by labels of the edges of
`M`.

## Main results

* `FurtherTheorems.TreeLevel.apply_eq_zero_of_mem_boundaries₂`,
  `FurtherTheorems.TreeLevel.apply_eq_of_mem_cycles₂`: the map of Stallings is well defined.
* `FurtherTheorems.TreeLevel.apply_single_sub_single`: its values at commuting pairs.
* `FurtherTheorems.TreeLevel.singularClass_edgeLabel_eq`,
  `FurtherTheorems.TreeLevel.singularClass_eq_of_cycleClass_eq`: the class of a singular cycle in the
  homology of the fundamental group is well defined.
* `FurtherTheorems.TreeLevel.exists_cycle_eq`: the image of a singular cycle.
-/

open CategoryTheory Simplicial AlgebraicTopology groupHomology Hurewicz
open FurtherTheorems.EdgeLabel
open scoped commutatorElement

namespace FurtherTheorems.TreeLevel

section Stallings

variable {F : Type} [Group F] {k : ℕ}
  {s s' : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F}
  {K K' : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
    (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}

/-- The product of the elements of two cosets differs from the element of their product by an
element of the piece. -/
theorem mk_defect_mem (hs : ∀ g, QuotientGroup.mk (s g) = g)
    (g h : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) :
    (QuotientGroup.mk (s g * s h * (s (g * h))⁻¹) :
      F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) ∈ Group.lowerCentralPiece F k := by
  refine (Group.mk_mem_lowerCentralPiece_iff k _).2 ((QuotientGroup.eq_one_iff _).1 ?_)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs, mul_inv_cancel]

/-- The defects of a section vanish on boundaries. -/
theorem apply_eq_zero_of_mem_boundaries₂ (hs : ∀ g, QuotientGroup.mk (s g) = g)
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    {c : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ}
    (hc : c ∈ boundaries₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)) :
    K c = 0 := by
  obtain ⟨t, rfl⟩ := hc
  let _ : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
    { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
      add_comm := piece_add_comm k }
  suffices h : K.comp (d₃₂ (Rep.trivial ℤ
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)).hom.toAddMonoidHom = 0 from
    DFunLike.congr_fun h t
  refine chainHom_ext fun σ => ?_
  obtain ⟨g, h, j⟩ := σ
  change K (d₃₂ (Rep.trivial ℤ _ ℤ) (Finsupp.single (g, h, j) 1)) = 0
  erw [d₃₂_trivial_single]
  rw [map_sub, map_add, map_sub, sub_eq_zero, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  refine Subtype.ext ?_
  change (K (Finsupp.single (h, j) 1)).toMul.1 * (K (Finsupp.single (g, h * j) 1)).toMul.1 =
    (K (Finsupp.single (g, h) 1)).toMul.1 * (K (Finsupp.single (g * h, j) 1)).toMul.1
  rw [hK, hK, hK, hK]
  have hz := Subgroup.mem_center_iff.1
    (Group.lowerCentralPiece_le_center k (mk_defect_mem hs h j)) (QuotientGroup.mk (s g))
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at hz ⊢
  rw [mul_assoc (s g), ← mul_assoc _ (s g), QuotientGroup.mk_mul, ← hz, ← QuotientGroup.mk_mul,
    mul_assoc g h j]
  congr 1
  group

/-- The defects on cycles do not depend on the section. -/
theorem apply_eq_of_mem_cycles₂ (hs : ∀ g, QuotientGroup.mk (s g) = g)
    (hs' : ∀ g, QuotientGroup.mk (s' g) = g)
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (hK' : ∀ g h, (K' (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s' g * s' h * (s' (g * h))⁻¹))
    {c : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ}
    (hc : c ∈ cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)) :
    K' c = K c := by
  have hmem : ∀ g, (QuotientGroup.mk (s' g * (s g)⁻¹) :
      F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) ∈ Group.lowerCentralPiece F k := fun g => by
    refine (Group.mk_mem_lowerCentralPiece_iff k _).2 ((QuotientGroup.eq_one_iff _).1 ?_)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs', mul_inv_cancel]
  obtain ⟨B, hB⟩ := exists_hom_of_mem hmem
  let _ : AddCommGroup (Additive (Group.lowerCentralPiece F k)) :=
    { (inferInstance : AddGroup (Additive (Group.lowerCentralPiece F k))) with
      add_comm := piece_add_comm k }
  have h : K' = B.comp (d₂₁ (Rep.trivial ℤ
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)).hom.toAddMonoidHom + K := by
    refine chainHom_ext fun σ => ?_
    obtain ⟨g, h⟩ := σ
    change K' (Finsupp.single (g, h) 1) =
      B (d₂₁ (Rep.trivial ℤ _ ℤ) (Finsupp.single (g, h) 1)) + K (Finsupp.single (g, h) 1)
    erw [d₂₁_single_trivial]
    rw [map_add, map_sub, sub_add_eq_add_sub, add_comm (B _)]
    refine Subtype.ext ?_
    change (K' (Finsupp.single (g, h) 1)).toMul.1 =
      (B (Finsupp.single g 1)).toMul.1 * (B (Finsupp.single h 1)).toMul.1 /
        (B (Finsupp.single (g * h) 1)).toMul.1 * (K (Finsupp.single (g, h) 1)).toMul.1
    have hz : ∀ a ∈ Group.lowerCentralPiece F k, ∀ e, e * a = a * e := fun a ha =>
      Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center k ha)
    have key := defect_gauge (g₀ := 1) (g₁ := 1) (g₂ := 1) (hz _ (inv_mem (hmem (g * h))))
      (hz _ (hmem h)) (b₀ := QuotientGroup.mk (s' g * (s g)⁻¹)) (e₀ := QuotientGroup.mk (s g))
      (e₁ := QuotientGroup.mk (s (g * h))) (e₂ := QuotientGroup.mk (s h))
      (hz _ (mk_defect_mem hs g h))
    rw [hK', hK, hB, hB, hB, div_eq_mul_inv]
    refine Eq.trans ?_ key
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul]
    simp only [QuotientGroup.mk_inv]
    group
  refine (DFunLike.congr_fun h c).trans ?_
  have hc' : (d₂₁ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ)).hom c = 0 := hc
  exact (congrArg (B · + K c) hc').trans (by rw [map_zero, zero_add])

/-- If `f` and `g` commute up to an element of `F_n`, then the defects on `[f | g] - [g | f]` are
their commutator. -/
theorem apply_single_sub_single (hs : ∀ g, QuotientGroup.mk (s g) = g)
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    {f g : F} (h : ⁅f, g⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries k) :
    (K (Finsupp.single (QuotientGroup.mk f, QuotientGroup.mk g) 1 -
      Finsupp.single (QuotientGroup.mk g, QuotientGroup.mk f) 1)).toMul.1 =
        QuotientGroup.mk ⁅f, g⁆ := by
  have hfg : (QuotientGroup.mk f * QuotientGroup.mk g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) =
      QuotientGroup.mk g * QuotientGroup.mk f := by
    rw [← commutatorElement_eq_one_iff_mul_comm]
    exact (QuotientGroup.eq_one_iff _).2 h
  have hz : ∀ g : F, ∃ z ∈ Subgroup.center (F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)),
      QuotientGroup.mk (s (QuotientGroup.mk g)) = z * QuotientGroup.mk g := fun g =>
    ⟨_, Group.lowerCentralPiece_le_center k ((Group.mk_mem_lowerCentralPiece_iff k _).2
      ((QuotientGroup.eq_one_iff (_ * g⁻¹)).1 (by
        rw [QuotientGroup.mk_mul, hs, QuotientGroup.mk_inv, mul_inv_cancel]))),
      by rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]⟩
  rw [map_sub]
  change (K (Finsupp.single _ 1)).toMul.1 / (K (Finsupp.single _ 1)).toMul.1 = _
  obtain ⟨u, hu, hfu⟩ := hz f
  obtain ⟨v, hv, hgv⟩ := hz g
  rw [Subgroup.mem_center_iff] at hu hv
  rw [hK, hK, hfg]
  simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hfu, hgv]
  generalize (QuotientGroup.mk f : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) = a
  generalize (QuotientGroup.mk g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries (k + 1)) = b
  have h1 : ∀ a b, u * a * (v * b) = a * b * (u * v) := fun a b => by
    rw [← hu, ← hv, mul_assoc, ← mul_assoc u, ← hu b]
    simp only [mul_assoc]
  have h2 : v * b * (u * a) = b * a * (u * v) := by
    rw [← hu, ← hv, mul_assoc, ← mul_assoc v, ← hv a, ← hu v]
    simp only [mul_assoc]
  rw [h1, h2, div_eq_mul_inv]
  group

end Stallings

section Hopf

variable {M : Type} [TopologicalSpace M] {x : M}

/-- Loops closed up along two families of paths are conjugate by loops at the end points. -/
theorem closeUp_mul_eq (q q' : ∀ a, Path x a) {a b : M} (γ : Path a b) :
    FundamentalGroup.closeUp q' γ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q a).trans (q' a).symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q b).trans (q' b).symm)) *
        FundamentalGroup.closeUp q γ := by
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _)
    (Path.Homotopic.Quotient.mk _) = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _)
      (Path.Homotopic.Quotient.mk _)
  have e : ∀ {a b c : M} (u : Path.Homotopic.Quotient a b) (w : Path.Homotopic.Quotient b c),
      u.symm.trans (u.trans w) = w := fun u w => by
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, e]

/-- The class of a singular cycle in the fundamental group does not depend on the paths. -/
theorem singularClass_edgeLabel_eq (q q' : ∀ a, Path x a)
    (c : LinearMap.ker (singularChainBoundary M 2)) :
    singularClass (FundamentalGroup.edgeLabel q') (FundamentalGroup.isEdgeLabel_edgeLabel q') c =
      singularClass (FundamentalGroup.edgeLabel q) (FundamentalGroup.isEdgeLabel_edgeLabel q) c :=
  singularClass_eq_of_conj _ _ (fun v => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q (TopCat.toSSetObj₀Equiv v)).trans (q' (TopCat.toSSetObj₀Equiv v)).symm)))
    (fun σ => closeUp_mul_eq q q' (simplexPath σ)) c

/-- Homologous singular cycles have the same class in a group. -/
theorem singularClass_eq_of_cycleClass_eq {G : Type} [Group G]
    {e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → G} (he : IsEdgeLabel e)
    {c d : LinearMap.ker (singularChainBoundary M 2)}
    (h : cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c) =
      cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm d)) :
    singularClass e he c = singularClass e he d := by
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ _ c.2 d.2).1 h
  rw [← sub_eq_zero, ← map_sub]
  exact singularClass_boundary _ _ ha

end Hopf

section Image

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k : ℕ}

/-- An isomorphism of groups induces an injective map of homology. -/
theorem map_trivialResHom_injective {G G' : Type} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Bijective f) (n : ℕ) :
    Function.Injective (groupHomology.map f (trivialResHom f) n) := by
  let e := MulEquiv.ofBijective f hf
  have h : e.symm.toMonoidHom.comp f = MonoidHom.id G := MonoidHom.ext e.symm_apply_apply
  refine Function.LeftInverse.injective
    (g := groupHomology.map e.symm.toMonoidHom (trivialResHom _) n) fun z => ?_
  rw [← ModuleCat.comp_apply, ← map_trivialResHom_comp, h, map_trivialResHom_id]
  rfl

/-- **The image of a singular cycle.**  For a section `s` with the products `K`, the class of a
singular cycle in the homology of `π / π_n` is that of a cycle `d` of `F / F_n`, and `K d` is given
by labels of the edges. -/
theorem exists_cycle_eq [PathConnectedSpace M]
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {θ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k)}
    (hθ : ∀ ℓ, IsLifting p k ℓ → ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
      (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
        QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
        ∀ c, singularChainBoundary M 2 c = 0 →
          θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {s : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k → F} (hs : ∀ g, QuotientGroup.mk (s g) = g)
    {K : ((F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
      (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) →₀ ℤ) →+ Additive (Group.lowerCentralPiece F k)}
    (hK : ∀ g h, (K (Finsupp.single (g, h) 1)).toMul.1 =
      QuotientGroup.mk (s g * s h * (s (g * h))⁻¹))
    (q : ∀ a, Path x a) (c : LinearMap.ker (singularChainBoundary M 2)) :
    ∃ d : cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      groupHomology.map
          (QuotientGroup.mk' ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
          (trivialResHom _) 2 (singularClass (FundamentalGroup.edgeLabel q)
            (FundamentalGroup.isEdgeLabel_edgeLabel q) c) =
        groupHomology.map (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap _ k))
          (trivialResHom _) 2 (H2π _ d) ∧
      K d.1 = θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) := by
  classical
  let q₀ : ∀ b, Path x b := fun b =>
    if h : b = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x b
  have hq : q₀ x = Path.refl x := dif_pos rfl
  let P := MulEquiv.ofBijective _ hp
  let e := QuotientGroup.mk' ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k) ∘
    FundamentalGroup.edgeLabel q₀
  have he : IsEdgeLabel e := (FundamentalGroup.isEdgeLabel_edgeLabel q₀).comp _
  have hPe : ∀ σ, QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)
      (P.symm (e σ)) = e σ := fun σ => P.apply_symm_apply (e σ)
  refine ⟨barCycle (P.symm.toMonoidHom ∘ e) (he.comp _) c, ?_, ?_⟩
  · change _ = groupHomology.map _ _ 2 (singularClass _ (he.comp _) c)
    rw [singularClass_edgeLabel_eq q₀ q, map_singularClass, map_singularClass]
    simp only [show _ ∘ P.symm.toMonoidHom ∘ e = e from funext hPe]
    rfl
  · refine (hθ (fun σ => s (P.symm (e σ))) ⟨fun γ => ?_, fun τ => ?_⟩
      (K.comp (barChain (P.symm.toMonoidHom ∘ e)).toAddMonoidHom) (fun τ => ?_) c.1 c.2).symm
    · refine ((congrArg (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))
        (hs _)).trans (hPe _)).trans (congrArg QuotientGroup.mk ?_)
      rw [FundamentalGroup.edgeLabel_pathSimplex, FundamentalGroup.closeUp_loop q₀ hq]
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hs, hs, hs, he τ, map_mul, mul_inv_cancel]
    · refine (congrArg (fun d => (K d).toMul.1) (barChain_single _ τ 1)).trans ((hK _ _).trans ?_)
      rw [he τ, map_mul]
      rfl

end Image

end FurtherTheorems.TreeLevel
